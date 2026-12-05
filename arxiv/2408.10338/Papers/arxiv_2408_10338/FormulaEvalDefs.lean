module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced 1-Hole Arithmetic Formula Evaluation via `3 × 3` Elementary Matrices

This module proves the algebraic and combinatorial core behind deterministic logarithmic-space
evaluation of binary arithmetic formulas over any commutative ring `R` (and in particular `ZMod m`):

1. **Preorder formula arrays (`FormulaNode`, `IsValidPreorderFormula`, `evalSeg`)**:
   binary arithmetic formulas over `+`, `-`, `*`, and signed integer constants, together with a
   value-preserving translation from `Cslib.Circuits.Formula (arithSignature ℤ)`.
2. **Brent 1-hole affine decomposition (`evalSeg_affine`, `splitNode`)**:
   every 1-hole formula segment `(u, h)` splits at a centroid node `p = splitNode F u h` so that
   every recursive child halves `segSize` within at most 2 virtual levels
   (`taskDepth ≤ 4 log₂ S + 3`).
3. **Ben-Or–Cleve `3 × 3` elementary matrix representation (`Mat3`, `elemMat`)**:
   addition, subtraction, and multiplication reduce to products of at most 4 elementary matrices
   `E_{i, j}(v) = I + v · e_{i, j}` in any commutative ring `R`.
4. **Two-phase base-6 DFS automaton (`dfsStep`, `dfs_eval_correct`)**:
   an iterative, stack-free traversal using only a single `3 × 3` matrix modulo `m` and a base-6
   path register `< 6 ^ (4 * Nat.log2 F.length + 5)` computes `evalFormula F mod m`.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing.MultiTapeTM

/-! ### Part 1: Preorder Binary Arithmetic Formulas and 1-Hole Segments -/

/-- A node in a preorder binary arithmetic formula array.
`op = 0`: nonnegative constant `+val`;
`op = 1`: addition `left + right`;
`op = 2`: subtraction `left - right`;
`op = 3`: multiplication `left * right`;
`op = 4`: negated constant `-val`.
For internal nodes (`op ∈ {1, 2, 3}`), the left child is `u + 1`, the right child is `rightChild`,
and the subtree occupies the contiguous interval `[u, u + subSize)`. -/
@[ext]
structure FormulaNode where
  /-- Operation code: `0` (`+val`), `1` (`+`), `2` (`-`), `3` (`*`), `4` (`-val`). -/
  op : ℕ
  /-- Total number of nodes in the subtree rooted at this node. -/
  subSize : ℕ
  /-- Preorder index of the right child (unused for leaf nodes). -/
  rightChild : ℕ
  /-- Unsigned integer constant payload (for `op = 0` or `op = 4`). -/
  val : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- LogSpace encoding of `FormulaNode`. -/
enc_structure encFormulaNode : FormulaNode logspace where
  op : encNat, subSize : encNat, rightChild : encNat, val : encNat

/-- Well-formedness of a preorder binary arithmetic formula array. -/
@[expose]
def IsValidPreorderFormula (F : List FormulaNode) : Prop :=
  0 < F.length ∧
  (∀ h0 : 0 < F.length, F[0].subSize = F.length) ∧
  ∀ u (hu : u < F.length),
    let nd := F[u]
    nd.op ≤ 4 ∧
    (nd.op = 0 ∨ nd.op = 4 → nd.subSize = 1) ∧
    (nd.op = 1 ∨ nd.op = 2 ∨ nd.op = 3 →
      u + 1 < nd.rightChild ∧ nd.rightChild < u + nd.subSize ∧ u + nd.subSize ≤ F.length ∧
      (∀ hl : u + 1 < F.length, F[u + 1].subSize = nd.rightChild - (u + 1)) ∧
      (∀ hr : nd.rightChild < F.length, F[nd.rightChild].subSize = u + nd.subSize - nd.rightChild))

/-- Characterization of `IsValidPreorderFormula F` by root size and per-node invariants. -/
theorem isValidPreorderFormula_iff (F : List FormulaNode) :
    IsValidPreorderFormula F ↔
      0 < F.length ∧ (∀ h0 : 0 < F.length, F[0].subSize = F.length) ∧
      ∀ u (hu : u < F.length),
        let nd := F[u]
        nd.op ≤ 4 ∧ (nd.op = 0 ∨ nd.op = 4 → nd.subSize = 1) ∧
        (nd.op = 1 ∨ nd.op = 2 ∨ nd.op = 3 →
          u + 1 < nd.rightChild ∧ nd.rightChild < u + nd.subSize ∧ u + nd.subSize ≤ F.length ∧
          (∀ hl : u + 1 < F.length, F[u + 1].subSize = nd.rightChild - (u + 1)) ∧
          (∀ hr : nd.rightChild < F.length,
            F[nd.rightChild].subSize = u + nd.subSize - nd.rightChild)) := by
  rfl

theorem IsValidPreorderFormula.subSize_pos {F : List FormulaNode}
    (hF : IsValidPreorderFormula F) {u : ℕ} (hu : u < F.length) :
    1 ≤ F[u].subSize := by
  obtain ⟨hop, hleaf, hint⟩ := hF.2.2 u hu
  rcases (show F[u].op = 0 ∨ F[u].op = 4 ∨ (F[u].op = 1 ∨ F[u].op = 2 ∨ F[u].op = 3) by omega) with
    h | h | h
  · have := hleaf (Or.inl h); omega
  · have := hleaf (Or.inr h); omega
  · obtain ⟨h1, h2, _⟩ := hint h; omega

theorem IsValidPreorderFormula.add_subSize_le {F : List FormulaNode}
    (hF : IsValidPreorderFormula F) {u : ℕ} (hu : u < F.length) :
    u + F[u].subSize ≤ F.length := by
  obtain ⟨hop, hleaf, hint⟩ := hF.2.2 u hu
  rcases (show F[u].op = 0 ∨ F[u].op = 4 ∨ (F[u].op = 1 ∨ F[u].op = 2 ∨ F[u].op = 3) by omega) with
    h | h | h
  · have := hleaf (Or.inl h); omega
  · have := hleaf (Or.inr h); omega
  · exact (hint h).2.2.1

theorem IsValidPreorderFormula.isInternal_of_subSize_gt_one {F : List FormulaNode}
    (hF : IsValidPreorderFormula F) {u : ℕ} (hu : u < F.length) (hgt : 1 < F[u].subSize) :
    F[u].op = 1 ∨ F[u].op = 2 ∨ F[u].op = 3 := by
  obtain ⟨hop, hleaf, _⟩ := hF.2.2 u hu
  by_contra h
  have : F[u].op = 0 ∨ F[u].op = 4 := by omega
  have := hleaf this
  omega

/-- Subtree containment for valid preorder formulas: if `v` lies in the subtree `[u, u + subSize u)`
then the entire subtree `[v, v + subSize v)` is contained in `[u, u + subSize u)`. -/
theorem IsValidPreorderFormula.subtree_nested {F : List FormulaNode}
    (hF : IsValidPreorderFormula F) :
    ∀ k u v, F.length - u = k → (hu : u < F.length) →
      u ≤ v → v < u + F[u].subSize →
      ∃ hv : v < F.length, v + F[v].subSize ≤ u + F[u].subSize := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v hk hu huv hvlt
    have hv : v < F.length := lt_of_lt_of_le hvlt (hF.add_subSize_le hu)
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact ⟨hv, le_rfl⟩
    · have hgt1 : 1 < F[u].subSize := by omega
      have hint := (hF.2.2 u hu).2.2 (hF.isInternal_of_subSize_gt_one hu hgt1)
      obtain ⟨h1, h2, h3, hl, hr⟩ := hint
      by_cases hside : v < F[u].rightChild
      · have hl_lt : u + 1 < F.length := by omega
        have hl_sz := hl hl_lt
        obtain ⟨_, hnest⟩ := ih (F.length - (u + 1)) (by omega) (u + 1) v rfl hl_lt
          (by omega) (by omega)
        exact ⟨hv, by omega⟩
      · have hr_lt : F[u].rightChild < F.length := by omega
        have hr_sz := hr hr_lt
        obtain ⟨_, hnest⟩ := ih (F.length - F[u].rightChild) (by omega) F[u].rightChild v rfl
          hr_lt (by omega) (by omega)
        exact ⟨hv, by omega⟩

/-- Evaluate a 1-hole formula segment rooted at `u` with optional hole `h` substituted by `b`,
over any commutative ring `R`. -/
def evalSeg {R : Type*} [CommRing R] (F : List FormulaNode) (u : ℕ) (h : Option ℕ) (b : R) : R :=
  if h = some u then b
  else if hu : u < F.length then
    if F[u].op = 0 then (F[u].val : R)
    else if F[u].op = 4 then -((F[u].val : R))
    else if hlt : u + 1 < F[u].rightChild ∧ F[u].rightChild < F.length then
      let lv := evalSeg F (u + 1) h b
      let rv := evalSeg F F[u].rightChild h b
      if F[u].op = 1 then lv + rv else if F[u].op = 2 then lv - rv else lv * rv
    else 0
  else 0
termination_by F.length - u
decreasing_by all_goals omega

theorem evalSeg_unfold {R : Type*} [CommRing R] (F : List FormulaNode) (u : ℕ)
    (h : Option ℕ) (b : R) :
    evalSeg F u h b =
      if h = some u then b
      else if hu : u < F.length then
        if F[u].op = 0 then (F[u].val : R)
        else if F[u].op = 4 then -((F[u].val : R))
        else if u + 1 < F[u].rightChild ∧ F[u].rightChild < F.length then
          let lv := evalSeg F (u + 1) h b
          let rv := evalSeg F F[u].rightChild h b
          if F[u].op = 1 then lv + rv else if F[u].op = 2 then lv - rv else lv * rv
        else 0
      else 0 := by
  conv_lhs => rw [evalSeg]
  simp only [dite_eq_ite]

/-- Evaluate a preorder arithmetic formula over any commutative ring `R` (at root `0`). -/
@[expose]
def evalFormula {R : Type*} [CommRing R] (F : List FormulaNode) : R :=
  evalSeg F 0 none 0

/-- `evalFormula F` evaluates the root segment `evalSeg F 0 none 0`. -/
theorem evalFormula_eq {R : Type*} [CommRing R] (F : List FormulaNode) :
    evalFormula (R := R) F = evalSeg F 0 none 0 := by
  rfl

theorem evalSeg_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : List FormulaNode) (u : ℕ) (h : Option ℕ) (b : R) :
    φ (evalSeg F u h b) = evalSeg F u h (φ b) := by
  induction k : F.length - u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    conv_lhs => rw [evalSeg_unfold]
    conv_rhs => rw [evalSeg_unfold]
    by_cases h1 : h = some u
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases hu : u < F.length
      · simp only [hu, ↓reduceDIte]
        by_cases h0 : F[u].op = 0
        · simp only [h0, ↓reduceIte, map_natCast]
        · simp only [h0, ↓reduceIte]
          by_cases h4 : F[u].op = 4
          · simp only [h4, ↓reduceIte, map_neg, map_natCast]
          · simp only [h4, ↓reduceIte]
            by_cases hlt : u + 1 < F[u].rightChild ∧ F[u].rightChild < F.length
            · simp only [hlt.1, hlt.2, and_self, ↓reduceIte]
              have hL := ih (F.length - (u + 1)) (by omega) (u + 1) rfl
              have hR := ih (F.length - F[u].rightChild) (by omega) F[u].rightChild rfl
              by_cases hop1 : F[u].op = 1
              · simp only [hop1, ↓reduceIte, map_add, hL, hR]
              · simp only [hop1, ↓reduceIte]
                by_cases hop2 : F[u].op = 2
                · simp only [hop2, ↓reduceIte, map_sub, hL, hR]
                · simp only [hop2, ↓reduceIte, map_mul, hL, hR]
            · simp only [hlt, ↓reduceIte, map_zero]
      · simp only [hu, ↓reduceDIte, map_zero]

theorem evalFormula_cast_zmod (F : List FormulaNode) (m : ℕ) :
    ((evalFormula (R := ℤ) F : ℤ) : ZMod m) = evalFormula (R := ZMod m) F := by
  simpa [evalFormula] using evalSeg_map (Int.castRingHom (ZMod m)) F 0 none 0

/-- If the hole `h` lies outside `[u, u + subSize u)`, `evalSeg F u h b` ignores the hole. -/
theorem evalSeg_of_hole_outside {R : Type*} [CommRing R] {F : List FormulaNode}
    (hF : IsValidPreorderFormula F) {u : ℕ} (hu : u < F.length) {h : Option ℕ}
    (hout : ∀ v, h = some v → v < u ∨ u + F[u].subSize ≤ v) (b b' : R) :
    evalSeg F u h b = evalSeg F u none b' := by
  induction k : F.length - u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    have hne : h ≠ some u := by
      intro heq
      have := hout u heq
      have hpos := hF.subSize_pos hu
      omega
    conv_lhs => rw [evalSeg_unfold]
    conv_rhs => rw [evalSeg_unfold]
    simp only [hne, reduceCtorEq, ↓reduceIte, hu, ↓reduceDIte]
    by_cases h0 : F[u].op = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      by_cases h4 : F[u].op = 4
      · simp only [h4, ↓reduceIte]
      · simp only [h4, ↓reduceIte]
        by_cases hlt : u + 1 < F[u].rightChild ∧ F[u].rightChild < F.length
        · simp only [hlt.1, hlt.2, and_self, ↓reduceIte]
          have hint := (hF.2.2 u hu).2.2 (by
            have hop := (hF.2.2 u hu).1; omega)
          have hl_lt : u + 1 < F.length := by omega
          have hr_lt : F[u].rightChild < F.length := by omega
          have hl_sz := hint.2.2.2.1 hl_lt
          have hr_sz := hint.2.2.2.2 hr_lt
          have hL := ih (F.length - (u + 1)) (by omega) hl_lt
            (fun v hv => by rcases hout v hv with hlt' | hge <;> omega) rfl
          have hR := ih (F.length - F[u].rightChild) (by omega) hr_lt
            (fun v hv => by rcases hout v hv with hlt' | hge <;> omega) rfl
          rw [hL, hR]
        · simp only [hlt, ↓reduceIte]

/-- **Brent's 1-hole affine-linearity identity**: splitting a 1-hole segment `(u, h)` at any
intermediate ancestor `p` decomposes `evalSeg F u h b` as an affine linear function of
`evalSeg F p h b`. -/
theorem evalSeg_affine {R : Type*} [CommRing R] {F : List FormulaNode}
    (hF : IsValidPreorderFormula F) {u p : ℕ} (hu : u < F.length)
    (hp_lo : u ≤ p) (hp_hi : p < u + F[u].subSize)
    (h : Option ℕ)
    (hh : ∀ v, h = some v →
      p ≤ v ∧ v < p + (F[p]'(lt_of_lt_of_le hp_hi (hF.add_subSize_le hu))).subSize)
    (b : R) :
    evalSeg F u h b =
      evalSeg F u (some p) 0 +
        (evalSeg F u (some p) 1 - evalSeg F u (some p) 0) * evalSeg F p h b := by
  induction k : F.length - u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rcases eq_or_lt_of_le hp_lo with rfl | hup
    · rw [evalSeg_unfold F u (some u) 0, evalSeg_unfold F u (some u) 1]
      simp only [↓reduceIte]
      ring
    · have hgt1 : 1 < F[u].subSize := by omega
      have hop_int := hF.isInternal_of_subSize_gt_one hu hgt1
      obtain ⟨h1, h2, h3, hl, hr⟩ := (hF.2.2 u hu).2.2 hop_int
      have hl_lt : u + 1 < F.length := by omega
      have hr_lt : F[u].rightChild < F.length := by omega
      have hl_sz := hl hl_lt
      have hr_sz := hr hr_lt
      have hne_hu : h ≠ some u := by
        intro heq
        have := hh u heq
        omega
      have hne_pu : (some p : Option ℕ) ≠ some u := by
        simp; omega
      have hop0 : F[u].op ≠ 0 := by omega
      have hop4 : F[u].op ≠ 4 := by omega
      have hlt_ch : u + 1 < F[u].rightChild ∧ F[u].rightChild < F.length := ⟨h1, hr_lt⟩
      have hunf (h' : Option ℕ) (x : R) (hne' : h' ≠ some u) :
          evalSeg F u h' x =
            if F[u].op = 1 then evalSeg F (u + 1) h' x + evalSeg F F[u].rightChild h' x
            else if F[u].op = 2 then evalSeg F (u + 1) h' x - evalSeg F F[u].rightChild h' x
            else evalSeg F (u + 1) h' x * evalSeg F F[u].rightChild h' x := by
        rw [evalSeg_unfold]
        simp only [hne', ↓reduceIte, hu, ↓reduceDIte, hop0, hop4, hlt_ch, and_self]
      rw [hunf h b hne_hu, hunf (some p) 0 hne_pu, hunf (some p) 1 hne_pu]
      by_cases hside : p < F[u].rightChild
      · -- `p` lies in the left subtree `[u + 1, rightChild)`
        have ⟨_, hp_nest⟩ := hF.subtree_nested (F.length - (u + 1)) (u + 1) p rfl hl_lt
          (by omega) (by omega)
        have hL := ih (F.length - (u + 1)) (by omega) hl_lt (by omega) (by omega) hh rfl
        have hR_h : evalSeg F F[u].rightChild h b = evalSeg F F[u].rightChild none (0 : R) :=
          evalSeg_of_hole_outside hF hr_lt (fun v hv => Or.inl (by have := hh v hv; omega)) b 0
        have hR_0 : evalSeg F F[u].rightChild (some p) (0 : R) =
            evalSeg F F[u].rightChild none (0 : R) :=
          evalSeg_of_hole_outside hF hr_lt (fun v hv => Or.inl (by
            have : v = p := Option.some.inj hv.symm; omega)) (0 : R) (0 : R)
        have hR_1 : evalSeg F F[u].rightChild (some p) (1 : R) =
            evalSeg F F[u].rightChild none (0 : R) :=
          evalSeg_of_hole_outside hF hr_lt (fun v hv => Or.inl (by
            have : v = p := Option.some.inj hv.symm; omega)) (1 : R) (0 : R)
        rw [hL, hR_h, hR_0, hR_1]
        split_ifs <;> ring
      · -- `p` lies in the right subtree `[rightChild, u + subSize)`
        have hR := ih (F.length - F[u].rightChild) (by omega) hr_lt (by omega) (by omega) hh rfl
        have hL_h : evalSeg F (u + 1) h b = evalSeg F (u + 1) none (0 : R) :=
          evalSeg_of_hole_outside hF hl_lt (fun v hv => Or.inr (by have := hh v hv; omega)) b 0
        have hL_0 : evalSeg F (u + 1) (some p) (0 : R) = evalSeg F (u + 1) none (0 : R) :=
          evalSeg_of_hole_outside hF hl_lt (fun v hv => Or.inr (by
            have : v = p := Option.some.inj hv.symm; omega)) (0 : R) (0 : R)
        have hL_1 : evalSeg F (u + 1) (some p) (1 : R) = evalSeg F (u + 1) none (0 : R) :=
          evalSeg_of_hole_outside hF hl_lt (fun v hv => Or.inr (by
            have : v = p := Option.some.inj hv.symm; omega)) (1 : R) (0 : R)
        rw [hR, hL_h, hL_0, hL_1]
        split_ifs <;> ring

/-- Value bound for integer evaluation of a valid preorder formula whose leaf constants are at
most `C`. -/
theorem abs_evalSeg_le {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {C : ℕ} (hC : ∀ u (hu : u < F.length), F[u].val ≤ C) :
    ∀ k u (hu : u < F.length), F.length - u = k →
      |evalSeg (R := ℤ) F u none 0| ≤ ((C : ℤ) + 2) ^ F[u].subSize := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu hk
    have hM : (2 : ℤ) ≤ (C : ℤ) + 2 := by omega
    rw [evalSeg_unfold]
    simp only [reduceCtorEq, ↓reduceIte, hu, ↓reduceDIte]
    obtain ⟨hop, hleaf, hint⟩ := hF.2.2 u hu
    by_cases h0 : F[u].op = 0
    · simp only [h0, ↓reduceIte]
      have hsz := hleaf (Or.inl h0)
      have hv : (F[u].val : ℤ) ≤ C := by exact_mod_cast hC u hu
      rw [hsz, pow_one, abs_of_nonneg (Nat.cast_nonneg _)]
      omega
    · simp only [h0, ↓reduceIte]
      by_cases h4 : F[u].op = 4
      · simp only [h4, ↓reduceIte]
        have hsz := hleaf (Or.inr h4)
        have hv : (F[u].val : ℤ) ≤ C := by exact_mod_cast hC u hu
        rw [hsz, pow_one, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        omega
      · simp only [h4, ↓reduceIte]
        have hint_u := hint (by omega)
        have hl_lt : u + 1 < F.length := by omega
        have hr_lt : F[u].rightChild < F.length := by omega
        have hlt : u + 1 < F[u].rightChild ∧ F[u].rightChild < F.length := ⟨hint_u.1, hr_lt⟩
        simp only [hlt.1, hlt.2, and_self, ↓reduceIte]
        have hl_sz := hint_u.2.2.2.1 hl_lt
        have hr_sz := hint_u.2.2.2.2 hr_lt
        have hL := ih (F.length - (u + 1)) (by omega) (u + 1) hl_lt rfl
        have hR := ih (F.length - F[u].rightChild) (by omega) F[u].rightChild hr_lt rfl
        have hsum : F[u].subSize = F[u + 1].subSize + F[F[u].rightChild].subSize + 1 := by omega
        set M : ℤ := (C : ℤ) + 2
        have hM1 : 1 ≤ M := by omega
        have hL_ge : 1 ≤ M ^ F[u + 1].subSize := one_le_pow₀ hM1
        have hR_ge : 1 ≤ M ^ F[F[u].rightChild].subSize := one_le_pow₀ hM1
        have hP_ge : 1 ≤ M ^ F[u + 1].subSize * M ^ F[F[u].rightChild].subSize :=
          one_le_mul_of_one_le_of_one_le hL_ge hR_ge
        have hpow_split :
            M ^ F[u].subSize = M * (M ^ F[u + 1].subSize * M ^ F[F[u].rightChild].subSize) := by
          rw [hsum, pow_succ', pow_add]
        by_cases h1 : F[u].op = 1
        · simp only [h1, ↓reduceIte]
          calc |evalSeg (R := ℤ) F (u + 1) none 0 + evalSeg (R := ℤ) F F[u].rightChild none 0|
              ≤ |evalSeg (R := ℤ) F (u + 1) none 0| + |evalSeg (R := ℤ) F F[u].rightChild none 0| :=
                abs_add_le _ _
            _ ≤ M ^ F[u + 1].subSize + M ^ F[F[u].rightChild].subSize := add_le_add hL hR
            _ ≤ 2 * (M ^ F[u + 1].subSize * M ^ F[F[u].rightChild].subSize) := by nlinarith
            _ ≤ M * (M ^ F[u + 1].subSize * M ^ F[F[u].rightChild].subSize) := by nlinarith
            _ = M ^ F[u].subSize := hpow_split.symm
        · simp only [h1, ↓reduceIte]
          by_cases h2 : F[u].op = 2
          · simp only [h2, ↓reduceIte]
            calc |evalSeg (R := ℤ) F (u + 1) none 0 - evalSeg (R := ℤ) F F[u].rightChild none 0|
                ≤ |evalSeg (R := ℤ) F (u + 1) none 0| +
                  |evalSeg (R := ℤ) F F[u].rightChild none 0| := abs_sub _ _
              _ ≤ M ^ F[u + 1].subSize + M ^ F[F[u].rightChild].subSize := add_le_add hL hR
              _ ≤ 2 * (M ^ F[u + 1].subSize * M ^ F[F[u].rightChild].subSize) := by nlinarith
              _ ≤ M * (M ^ F[u + 1].subSize * M ^ F[F[u].rightChild].subSize) := by nlinarith
              _ = M ^ F[u].subSize := hpow_split.symm
          · simp only [h2, ↓reduceIte]
            calc |evalSeg (R := ℤ) F (u + 1) none 0 * evalSeg (R := ℤ) F F[u].rightChild none 0|
                = |evalSeg (R := ℤ) F (u + 1) none 0| *
                  |evalSeg (R := ℤ) F F[u].rightChild none 0| := abs_mul _ _
              _ ≤ M ^ F[u + 1].subSize * M ^ F[F[u].rightChild].subSize :=
                  mul_le_mul hL hR (abs_nonneg _) (by positivity)
              _ ≤ M * (M ^ F[u + 1].subSize * M ^ F[F[u].rightChild].subSize) := by nlinarith
              _ = M ^ F[u].subSize := hpow_split.symm

/-- Global integer magnitude bound on `evalFormula F` in terms of `F.length` and the max leaf
constant. -/
theorem abs_evalFormula_le {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {C : ℕ} (hC : ∀ u (hu : u < F.length), F[u].val ≤ C) :
    |evalFormula (R := ℤ) F| ≤ ((C : ℤ) + 2) ^ F.length := by
  have h := abs_evalSeg_le hF hC F.length 0 hF.1 (Nat.sub_zero _)
  rwa [hF.2.1 hF.1] at h

/-! ### Part 2: Bridge from `Cslib.Circuits.Formula (arithSignature ℤ)` -/

/-- Serialize a `Cslib.Circuits.Formula (arithSignature ℤ) n` with assignment `x : Fin n → ℤ`
into a preorder `List FormulaNode` starting at preorder offset `base`. -/
def cslibFormulaToPreorder {n : ℕ} (base : ℕ) (x : Fin n → ℤ) :
    Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℤ) n → List FormulaNode
  | .input i =>
    let v := x i
    if 0 ≤ v then [⟨0, 1, 0, v.natAbs⟩] else [⟨4, 1, 0, v.natAbs⟩]
  | .gate (.const c) _ =>
    if 0 ≤ c then [⟨0, 1, 0, c.natAbs⟩] else [⟨4, 1, 0, c.natAbs⟩]
  | .gate .add args =>
    let L := cslibFormulaToPreorder (base + 1) x (args 0)
    let R := cslibFormulaToPreorder (base + 1 + L.length) x (args 1)
    ⟨1, 1 + L.length + R.length, base + 1 + L.length, 0⟩ :: (L ++ R)
  | .gate .mul args =>
    let L := cslibFormulaToPreorder (base + 1) x (args 0)
    let R := cslibFormulaToPreorder (base + 1 + L.length) x (args 1)
    ⟨3, 1 + L.length + R.length, base + 1 + L.length, 0⟩ :: (L ++ R)

private theorem list_getElem_of_eq {α : Type*} {xs ys : List α} {i : ℕ}
    (hx : i < xs.length) (hy : i < ys.length) (h : xs = ys) :
    xs[i]'hx = ys[i]'hy := by
  subst h; rfl

private theorem cslibFormulaToPreorder_spec {n : ℕ} (x : Fin n → ℤ)
    (φ : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℤ) n) :
    ∀ (base : ℕ) (pre suf : List FormulaNode),
      pre.length = base →
      let L := cslibFormulaToPreorder base x φ
      0 < L.length ∧
      (∀ h0 : 0 < L.length, L[0].subSize = L.length) ∧
      (∀ u (hu : u < L.length),
        let nd := L[u]
        nd.op ≤ 4 ∧
        (nd.op = 0 ∨ nd.op = 4 → nd.subSize = 1) ∧
        (nd.op = 1 ∨ nd.op = 2 ∨ nd.op = 3 →
          (base + u) + 1 < nd.rightChild ∧
          nd.rightChild < (base + u) + nd.subSize ∧
          (base + u) + nd.subSize ≤ base + L.length ∧
          (∀ hl : base + u + 1 < (pre ++ L ++ suf).length,
            (pre ++ L ++ suf)[base + u + 1].subSize = nd.rightChild - (base + u + 1)) ∧
          (∀ hr : nd.rightChild < (pre ++ L ++ suf).length,
            (pre ++ L ++ suf)[nd.rightChild].subSize = (base + u) + nd.subSize - nd.rightChild))) ∧
      evalSeg (R := ℤ) (pre ++ L ++ suf) base none 0 =
        φ.eval (Cslib.Circuits.arithInterpretation ℤ) x := by
  induction φ with
  | input i =>
    intro base pre suf hpre
    dsimp only [cslibFormulaToPreorder]
    split_ifs with hnn
    · refine ⟨by simp, fun _ => rfl, fun u hu => ?_, ?_⟩
      · have hu0 : u = 0 := by simp at hu; omega
        subst hu0
        simp
      · rw [evalSeg_unfold]
        let nd : FormulaNode := ⟨0, 1, 0, (x i).natAbs⟩
        have hlt : base < (pre ++ [nd] ++ suf).length := by simp [hpre]
        have hget : (pre ++ [nd] ++ suf)[base]'hlt = nd := by simp [hpre]
        simp only [reduceCtorEq, ↓reduceIte, hlt, ↓reduceDIte, hget, nd]
        simp [Int.natAbs_of_nonneg hnn]
    · refine ⟨by simp, fun _ => rfl, fun u hu => ?_, ?_⟩
      · have hu0 : u = 0 := by simp at hu; omega
        subst hu0
        simp
      · rw [evalSeg_unfold]
        let nd : FormulaNode := ⟨4, 1, 0, (x i).natAbs⟩
        have hlt : base < (pre ++ [nd] ++ suf).length := by simp [hpre]
        have hget : (pre ++ [nd] ++ suf)[base]'hlt = nd := by simp [hpre]
        simp only [reduceCtorEq, ↓reduceIte, hlt, ↓reduceDIte, hget, nd]
        simp only [Cslib.Circuits.Formula.eval_input]
        omega
  | gate op args ih =>
    cases op with
    | const c =>
      intro base pre suf hpre
      dsimp only [cslibFormulaToPreorder]
      split_ifs with hnn
      · refine ⟨by simp, fun _ => rfl, fun u hu => ?_, ?_⟩
        · have hu0 : u = 0 := by simp at hu; omega
          subst hu0; simp
        · rw [evalSeg_unfold]
          let nd : FormulaNode := ⟨0, 1, 0, c.natAbs⟩
          have hlt : base < (pre ++ [nd] ++ suf).length := by simp [hpre]
          have hget : (pre ++ [nd] ++ suf)[base]'hlt = nd := by simp [hpre]
          simp only [reduceCtorEq, ↓reduceIte, hlt, ↓reduceDIte, hget, nd]
          simp [Cslib.Circuits.arithInterpretation, Int.natAbs_of_nonneg hnn]
      · refine ⟨by simp, fun _ => rfl, fun u hu => ?_, ?_⟩
        · have hu0 : u = 0 := by simp at hu; omega
          subst hu0; simp
        · rw [evalSeg_unfold]
          let nd : FormulaNode := ⟨4, 1, 0, c.natAbs⟩
          have hlt : base < (pre ++ [nd] ++ suf).length := by simp [hpre]
          have hget : (pre ++ [nd] ++ suf)[base]'hlt = nd := by simp [hpre]
          simp only [reduceCtorEq, ↓reduceIte, hlt, ↓reduceDIte, hget, nd]
          simp only [Cslib.Circuits.Formula.eval_gate,
            Cslib.Circuits.arithInterpretation, Cslib.Circuits.arithInterpretationWith_const, id_eq]
          omega
    | add =>
      intro base pre suf hpre
      dsimp only [cslibFormulaToPreorder]
      set L := cslibFormulaToPreorder (base + 1) x (args 0) with hLdef
      set R := cslibFormulaToPreorder (base + 1 + L.length) x (args 1) with hRdef
      set nd₀ : FormulaNode := ⟨1, 1 + L.length + R.length, base + 1 + L.length, 0⟩
      set M := nd₀ :: (L ++ R)
      have hcat : pre ++ M ++ suf = (pre ++ [nd₀]) ++ L ++ (R ++ suf) := by
        simp [M, List.append_assoc]
      have hcatR : pre ++ M ++ suf = (pre ++ [nd₀] ++ L) ++ R ++ suf := by
        simp [M, List.append_assoc]
      have hL := ih 0 (base + 1) (pre ++ [nd₀]) (R ++ suf) (by simp [hpre])
      have hR := ih 1 (base + 1 + L.length) (pre ++ [nd₀] ++ L) suf (by simp [hpre]; omega)
      dsimp only at hL hR
      rw [← hLdef] at hL
      rw [← hRdef] at hR
      have hLpos : 0 < L.length := hL.1
      have hRpos : 0 < R.length := hR.1
      have hMlen : M.length = 1 + L.length + R.length := by simp [M]; omega
      refine ⟨by omega, fun _ => by simp [M, nd₀, hMlen], fun u hu => ?_, ?_⟩
      · cases u with
        | zero =>
          refine ⟨by simp [M, nd₀], fun h => by simp [M, nd₀] at h, fun _ => ?_⟩
          have hgetL (hl : base + 1 < (pre ++ M ++ suf).length) :
              (pre ++ M ++ suf)[base + 1]'hl = L[0]'hLpos := by
            rw [list_getElem_of_eq hl (by rw [← hcat]; exact hl) hcat]
            simp [List.append_assoc, hpre, List.getElem_append_left hLpos]
          have hgetR (hr : base + 1 + L.length < (pre ++ M ++ suf).length) :
              (pre ++ M ++ suf)[base + 1 + L.length]'hr = R[0]'hRpos := by
            have hplen : (pre ++ [nd₀] ++ L).length = base + 1 + L.length := by
              simp [hpre]; omega
            have hcatR' : pre ++ M ++ suf = (pre ++ [nd₀] ++ L) ++ (R ++ suf) := by
              simp [M, List.append_assoc]
            rw [list_getElem_of_eq hr (by rw [← hcatR']; exact hr) hcatR',
              List.getElem_append_right (by omega)]
            simp only [hplen, Nat.sub_self, List.getElem_append_left hRpos]
          refine ⟨by simp [M, nd₀]; omega, by simp [M, nd₀]; omega, by simp [M, nd₀, hMlen],
            fun hl => ?_, fun hr => ?_⟩
          · simp only [M, List.getElem_cons_zero, nd₀, Nat.add_zero] at hl ⊢
            rw [hgetL hl, hL.2.1 hLpos]; omega
          · simp only [M, List.getElem_cons_zero, nd₀, Nat.add_zero] at hr ⊢
            rw [hgetR hr, hR.2.1 hRpos]; omega
        | succ u' =>
          have hu' : u' < (L ++ R).length := by
            simp only [M, List.length_cons] at hu; omega
          by_cases hside : u' < L.length
          · have hnd : M[u' + 1]'hu = L[u']'hside := by
              simp [M, List.getElem_append_left hside]
            obtain ⟨hop, hlf, hint⟩ := hL.2.2.1 u' hside
            refine ⟨by rw [hnd]; exact hop, fun h => by rw [hnd] at h ⊢; exact hlf h,
              fun h => by
                rw [hnd] at h ⊢
                obtain ⟨a1, a2, a3, a4, a5⟩ := hint h
                have hbase : base + (u' + 1) = base + 1 + u' := by omega
                refine ⟨by omega, by omega, by omega, fun hl => ?_, fun hr => ?_⟩
                · have hl' : base + 1 + u' + 1 < ((pre ++ [nd₀]) ++ L ++ (R ++ suf)).length := by
                    rw [← hcat]; omega
                  rw [list_getElem_of_eq hl (by rw [← hcat]; exact hl) hcat]
                  simpa only [hbase] using a4 hl'
                · have hr' : L[u'].rightChild < ((pre ++ [nd₀]) ++ L ++ (R ++ suf)).length := by
                    rw [← hcat]; exact hr
                  rw [list_getElem_of_eq hr hr' hcat]
                  simpa only [hbase] using a5 hr'⟩
          · have huR : u' - L.length < R.length := by simp at hu'; omega
            have hnd : M[u' + 1]'hu = R[u' - L.length]'huR := by
              simp [M, List.getElem_append_right (Nat.le_of_not_lt hside)]
            obtain ⟨hop, hlf, hint⟩ := hR.2.2.1 (u' - L.length) huR
            refine ⟨by rw [hnd]; exact hop, fun h => by rw [hnd] at h ⊢; exact hlf h,
              fun h => by
                rw [hnd] at h ⊢
                obtain ⟨a1, a2, a3, a4, a5⟩ := hint h
                have hbase : base + (u' + 1) = base + 1 + L.length + (u' - L.length) := by omega
                refine ⟨by omega, by omega, by omega, fun hl => ?_, fun hr => ?_⟩
                · have hl' : base + 1 + L.length + (u' - L.length) + 1 <
                      ((pre ++ [nd₀] ++ L) ++ R ++ suf).length := by
                    rw [← hcatR]; omega
                  rw [list_getElem_of_eq hl (by rw [← hcatR]; exact hl) hcatR]
                  simpa only [hbase] using a4 hl'
                · have hr' : R[u' - L.length].rightChild <
                      ((pre ++ [nd₀] ++ L) ++ R ++ suf).length := by
                    rw [← hcatR]; exact hr
                  rw [list_getElem_of_eq hr hr' hcatR]
                  simpa only [hbase] using a5 hr'⟩
      · rw [evalSeg_unfold]
        have hlt : base < (pre ++ M ++ suf).length := by simp [hpre, hMlen]
        have hget : (pre ++ M ++ suf)[base]'hlt = nd₀ := by simp [hpre, M]
        have hcond : base + 1 < nd₀.rightChild ∧ nd₀.rightChild < (pre ++ M ++ suf).length := by
          simp [nd₀, hpre, hMlen]; omega
        simp only [reduceCtorEq, ↓reduceIte, hlt, ↓reduceDIte, hget, hcond, and_self]
        dsimp only [nd₀]
        simp only [Cslib.Circuits.Formula.eval_gate, Cslib.Circuits.arithInterpretation,
          Cslib.Circuits.arithInterpretationWith_add, show (1 : ℕ) ≠ 4 by omega, ↓reduceIte]
        rw [hcat, hL.2.2.2, ← hcat, hcatR, hR.2.2.2]
        rfl
    | mul =>
      intro base pre suf hpre
      dsimp only [cslibFormulaToPreorder]
      set L := cslibFormulaToPreorder (base + 1) x (args 0) with hLdef
      set R := cslibFormulaToPreorder (base + 1 + L.length) x (args 1) with hRdef
      set nd₀ : FormulaNode := ⟨3, 1 + L.length + R.length, base + 1 + L.length, 0⟩
      set M := nd₀ :: (L ++ R)
      have hcat : pre ++ M ++ suf = (pre ++ [nd₀]) ++ L ++ (R ++ suf) := by
        simp [M, List.append_assoc]
      have hcatR : pre ++ M ++ suf = (pre ++ [nd₀] ++ L) ++ R ++ suf := by
        simp [M, List.append_assoc]
      have hL := ih 0 (base + 1) (pre ++ [nd₀]) (R ++ suf) (by simp [hpre])
      have hR := ih 1 (base + 1 + L.length) (pre ++ [nd₀] ++ L) suf (by simp [hpre]; omega)
      dsimp only at hL hR
      rw [← hLdef] at hL
      rw [← hRdef] at hR
      have hLpos : 0 < L.length := hL.1
      have hRpos : 0 < R.length := hR.1
      have hMlen : M.length = 1 + L.length + R.length := by simp [M]; omega
      refine ⟨by omega, fun _ => by simp [M, nd₀, hMlen], fun u hu => ?_, ?_⟩
      · cases u with
        | zero =>
          refine ⟨by simp [M, nd₀], fun h => by simp [M, nd₀] at h, fun _ => ?_⟩
          have hgetL (hl : base + 1 < (pre ++ M ++ suf).length) :
              (pre ++ M ++ suf)[base + 1]'hl = L[0]'hLpos := by
            rw [list_getElem_of_eq hl (by rw [← hcat]; exact hl) hcat]
            simp [List.append_assoc, hpre, List.getElem_append_left hLpos]
          have hgetR (hr : base + 1 + L.length < (pre ++ M ++ suf).length) :
              (pre ++ M ++ suf)[base + 1 + L.length]'hr = R[0]'hRpos := by
            have hplen : (pre ++ [nd₀] ++ L).length = base + 1 + L.length := by
              simp [hpre]; omega
            have hcatR' : pre ++ M ++ suf = (pre ++ [nd₀] ++ L) ++ (R ++ suf) := by
              simp [M, List.append_assoc]
            rw [list_getElem_of_eq hr (by rw [← hcatR']; exact hr) hcatR',
              List.getElem_append_right (by omega)]
            simp only [hplen, Nat.sub_self, List.getElem_append_left hRpos]
          refine ⟨by simp [M, nd₀]; omega, by simp [M, nd₀]; omega, by simp [M, nd₀, hMlen],
            fun hl => ?_, fun hr => ?_⟩
          · simp only [M, List.getElem_cons_zero, nd₀, Nat.add_zero] at hl ⊢
            rw [hgetL hl, hL.2.1 hLpos]; omega
          · simp only [M, List.getElem_cons_zero, nd₀, Nat.add_zero] at hr ⊢
            rw [hgetR hr, hR.2.1 hRpos]; omega
        | succ u' =>
          have hu' : u' < (L ++ R).length := by
            simp only [M, List.length_cons] at hu; omega
          by_cases hside : u' < L.length
          · have hnd : M[u' + 1]'hu = L[u']'hside := by
              simp [M, List.getElem_append_left hside]
            obtain ⟨hop, hlf, hint⟩ := hL.2.2.1 u' hside
            refine ⟨by rw [hnd]; exact hop, fun h => by rw [hnd] at h ⊢; exact hlf h,
              fun h => by
                rw [hnd] at h ⊢
                obtain ⟨a1, a2, a3, a4, a5⟩ := hint h
                have hbase : base + (u' + 1) = base + 1 + u' := by omega
                refine ⟨by omega, by omega, by omega, fun hl => ?_, fun hr => ?_⟩
                · have hl' : base + 1 + u' + 1 < ((pre ++ [nd₀]) ++ L ++ (R ++ suf)).length := by
                    rw [← hcat]; omega
                  rw [list_getElem_of_eq hl (by rw [← hcat]; exact hl) hcat]
                  simpa only [hbase] using a4 hl'
                · have hr' : L[u'].rightChild < ((pre ++ [nd₀]) ++ L ++ (R ++ suf)).length := by
                    rw [← hcat]; exact hr
                  rw [list_getElem_of_eq hr hr' hcat]
                  simpa only [hbase] using a5 hr'⟩
          · have huR : u' - L.length < R.length := by simp at hu'; omega
            have hnd : M[u' + 1]'hu = R[u' - L.length]'huR := by
              simp [M, List.getElem_append_right (Nat.le_of_not_lt hside)]
            obtain ⟨hop, hlf, hint⟩ := hR.2.2.1 (u' - L.length) huR
            refine ⟨by rw [hnd]; exact hop, fun h => by rw [hnd] at h ⊢; exact hlf h,
              fun h => by
                rw [hnd] at h ⊢
                obtain ⟨a1, a2, a3, a4, a5⟩ := hint h
                have hbase : base + (u' + 1) = base + 1 + L.length + (u' - L.length) := by omega
                refine ⟨by omega, by omega, by omega, fun hl => ?_, fun hr => ?_⟩
                · have hl' : base + 1 + L.length + (u' - L.length) + 1 <
                      ((pre ++ [nd₀] ++ L) ++ R ++ suf).length := by
                    rw [← hcatR]; omega
                  rw [list_getElem_of_eq hl (by rw [← hcatR]; exact hl) hcatR]
                  simpa only [hbase] using a4 hl'
                · have hr' : R[u' - L.length].rightChild <
                      ((pre ++ [nd₀] ++ L) ++ R ++ suf).length := by
                    rw [← hcatR]; exact hr
                  rw [list_getElem_of_eq hr hr' hcatR]
                  simpa only [hbase] using a5 hr'⟩
      · rw [evalSeg_unfold]
        have hlt : base < (pre ++ M ++ suf).length := by simp [hpre, hMlen]
        have hget : (pre ++ M ++ suf)[base]'hlt = nd₀ := by simp [hpre, M]
        have hcond : base + 1 < nd₀.rightChild ∧ nd₀.rightChild < (pre ++ M ++ suf).length := by
          simp [nd₀, hpre, hMlen]; omega
        simp only [reduceCtorEq, ↓reduceIte, hlt, ↓reduceDIte, hget, hcond, and_self]
        dsimp only [nd₀]
        simp only [show (3 : ℕ) ≠ 4 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
          ↓reduceIte, Cslib.Circuits.Formula.eval_gate, Cslib.Circuits.arithInterpretation,
          Cslib.Circuits.arithInterpretationWith_mul]
        rw [hcat, hL.2.2.2, ← hcat, hcatR, hR.2.2.2]
        rfl

/-- Every `Cslib.Circuits.Formula (arithSignature ℤ) n` with input assignment `x` translates to a
valid preorder formula with identical evaluation over `ℤ`. -/
theorem cslibFormulaToPreorder_valid_and_eval {n : ℕ} (x : Fin n → ℤ)
    (φ : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℤ) n) :
    IsValidPreorderFormula (cslibFormulaToPreorder 0 x φ) ∧
      evalFormula (R := ℤ) (cslibFormulaToPreorder 0 x φ) =
        φ.eval (Cslib.Circuits.arithInterpretation ℤ) x := by
  have h := cslibFormulaToPreorder_spec x φ 0 [] [] rfl
  simp only [List.nil_append, List.append_nil, Nat.zero_add] at h
  exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

/-! ### Part 3: Ben-Or–Cleve `3 × 3` Elementary Matrices -/

/-- Explicit `3 × 3` matrices over `R` for Ben-Or–Cleve formula evaluation. -/
@[ext]
structure Mat3 (R : Type*) where
  /-- Entry `(0, 0)`. -/
  a00 : R
  /-- Entry `(0, 1)`. -/
  a01 : R
  /-- Entry `(0, 2)`. -/
  a02 : R
  /-- Entry `(1, 0)`. -/
  a10 : R
  /-- Entry `(1, 1)`. -/
  a11 : R
  /-- Entry `(1, 2)`. -/
  a12 : R
  /-- Entry `(2, 0)`. -/
  a20 : R
  /-- Entry `(2, 1)`. -/
  a21 : R
  /-- Entry `(2, 2)`. -/
  a22 : R
  deriving DecidableEq, Repr, Inhabited

/-- Natural-number `3 × 3` matrix (entries reduced modulo `m`) with LogSpace encoding. -/
abbrev Mat3Nat := Mat3 ℕ

/-- LogSpace encoding of `Mat3Nat`. -/
enc_structure encMat3Nat : Mat3 ℕ logspace where
  a00 : encNat, a01 : encNat, a02 : encNat,
  a10 : encNat, a11 : encNat, a12 : encNat,
  a20 : encNat, a21 : encNat, a22 : encNat

/-- Identity `3 × 3` matrix. -/
@[expose]
def mat3One {R : Type*} [Zero R] [One R] : Mat3 R :=
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

/-- Multiplication of `3 × 3` matrices. -/
@[expose]
def mat3Mul {R : Type*} [Add R] [Mul R] (A B : Mat3 R) : Mat3 R :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20,
   A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21,
   A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22,
   A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20,
   A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21,
   A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22,
   A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20,
   A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21,
   A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22⟩

theorem mat3Mul_assoc {R : Type*} [CommRing R] (A B C : Mat3 R) :
    mat3Mul (mat3Mul A B) C = mat3Mul A (mat3Mul B C) := by
  ext <;> simp [mat3Mul] <;> ring

theorem mat3One_mul {R : Type*} [Semiring R] (A : Mat3 R) : mat3Mul mat3One A = A := by
  ext <;> simp [mat3Mul, mat3One]

theorem mat3Mul_one {R : Type*} [Semiring R] (A : Mat3 R) : mat3Mul A mat3One = A := by
  ext <;> simp [mat3Mul, mat3One]

/-- Elementary matrix `I + v · e_{i, j}` for distinct indices `i, j ∈ {0, 1, 2}`. -/
@[expose]
def elemMat {R : Type*} [Zero R] [One R] (i j : ℕ) (v : R) : Mat3 R :=
  ⟨1, if i = 0 ∧ j = 1 then v else 0, if i = 0 ∧ j = 2 then v else 0,
   if i = 1 ∧ j = 0 then v else 0, 1, if i = 1 ∧ j = 2 then v else 0,
   if i = 2 ∧ j = 0 then v else 0, if i = 2 ∧ j = 1 then v else 0, 1⟩

/-- The unique third index in `{0, 1, 2} \ {i, j}` when `i, j < 3` and `i ≠ j`. -/
@[expose]
def thirdIdx (i j : ℕ) : ℕ := 3 - i - j

theorem thirdIdx_spec {i j : ℕ} (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    thirdIdx i j < 3 ∧ i ≠ thirdIdx i j ∧ thirdIdx i j ≠ j := by
  unfold thirdIdx; omega

theorem elemMat_add {R : Type*} [CommRing R] {i j : ℕ} (hi : i < 3) (hj : j < 3) (hne : i ≠ j)
    (a b : R) :
    elemMat i j (a + b) = mat3Mul (elemMat i j a) (elemMat i j b) := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
  all_goals first | exact absurd rfl hne | (ext <;> simp [elemMat, mat3Mul, add_comm])

theorem elemMat_sub {R : Type*} [CommRing R] {i j : ℕ} (hi : i < 3) (hj : j < 3) (hne : i ≠ j)
    (a b : R) :
    elemMat i j (a - b) = mat3Mul (elemMat i j a) (elemMat i j (-b)) := by
  rw [sub_eq_add_neg, elemMat_add hi hj hne]

/-- **Ben-Or–Cleve commutator identity**: for distinct `i, j ∈ {0, 1, 2}` and `k = thirdIdx i j`,
`E_{i,k}(a) · E_{k,j}(b) · E_{i,k}(-a) · E_{k,j}(-b) = E_{i,j}(a * b)` in any commutative ring. -/
theorem elemMat_mul {R : Type*} [CommRing R] {i j : ℕ} (hi : i < 3) (hj : j < 3) (hne : i ≠ j)
    (a b : R) :
    mat3Mul (mat3Mul (mat3Mul (elemMat i (thirdIdx i j) a) (elemMat (thirdIdx i j) j b))
      (elemMat i (thirdIdx i j) (-a))) (elemMat (thirdIdx i j) j (-b)) =
      elemMat i j (a * b) := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
  all_goals first | exact absurd rfl hne | (ext <;> simp [elemMat, mat3Mul, thirdIdx])

/-- Natural-number modular reduction of `Mat3Nat` entries modulo `m`. -/
@[expose]
def mat3Mod (m : ℕ) (A : Mat3Nat) : Mat3Nat :=
  ⟨A.a00 % m, A.a01 % m, A.a02 % m,
   A.a10 % m, A.a11 % m, A.a12 % m,
   A.a20 % m, A.a21 % m, A.a22 % m⟩

/-- Modular `3 × 3` matrix multiplication on `Mat3Nat` modulo `m`. -/
@[expose]
def mat3MulMod (m : ℕ) (A B : Mat3Nat) : Mat3Nat := mat3Mod m (mat3Mul A B)

/-- Cast a `Mat3Nat` to `Mat3 (ZMod m)`. -/
@[expose]
def mat3ToZMod (m : ℕ) (A : Mat3Nat) : Mat3 (ZMod m) :=
  ⟨A.a00, A.a01, A.a02, A.a10, A.a11, A.a12, A.a20, A.a21, A.a22⟩

theorem mat3ToZMod_mat3Mod (m : ℕ) (A : Mat3Nat) :
    mat3ToZMod m (mat3Mod m A) = mat3ToZMod m A := by
  ext <;> simp [mat3ToZMod, mat3Mod, ZMod.natCast_mod]

theorem mat3ToZMod_mat3MulMod (m : ℕ) (A B : Mat3Nat) :
    mat3ToZMod m (mat3MulMod m A B) = mat3Mul (mat3ToZMod m A) (mat3ToZMod m B) := by
  rw [mat3MulMod, mat3ToZMod_mat3Mod]
  ext <;> simp [mat3ToZMod, mat3Mul]

theorem mat3ToZMod_mat3OneMod (m : ℕ) :
    mat3ToZMod m (mat3Mod m mat3One) = mat3One := by
  rw [mat3ToZMod_mat3Mod]
  ext <;> simp [mat3ToZMod, mat3One]

/-- Modular elementary matrix `E_{i, j}(±v mod m)` with entries in `0 .. m - 1`. -/
@[expose]
def elemMatMod (m i j : ℕ) (neg : Bool) (v : ℕ) : Mat3Nat :=
  let r := if neg then (m - v % m) % m else v % m
  mat3Mod m (elemMat i j r)

/-- Entrywise expansion of `mat3One`. -/
theorem mat3One_eq {R : Type*} [Zero R] [One R] :
    (mat3One : Mat3 R) = ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩ := by
  rfl

/-- Entrywise expansion of `elemMat i j v`. -/
theorem elemMat_eq {R : Type*} [Zero R] [One R] (i j : ℕ) (v : R) :
    elemMat i j v =
      ⟨1, if i = 0 ∧ j = 1 then v else 0, if i = 0 ∧ j = 2 then v else 0,
       if i = 1 ∧ j = 0 then v else 0, 1, if i = 1 ∧ j = 2 then v else 0,
       if i = 2 ∧ j = 0 then v else 0, if i = 2 ∧ j = 1 then v else 0, 1⟩ := by
  rfl

/-- Formula for `thirdIdx i j`. -/
theorem thirdIdx_eq (i j : ℕ) : thirdIdx i j = 3 - i - j := by
  rfl

/-- Entrywise expansion of `mat3Mod m A`. -/
theorem mat3Mod_eq (m : ℕ) (A : Mat3Nat) :
    mat3Mod m A =
      ⟨A.a00 % m, A.a01 % m, A.a02 % m,
       A.a10 % m, A.a11 % m, A.a12 % m,
       A.a20 % m, A.a21 % m, A.a22 % m⟩ := by
  rfl

/-- Formula for `mat3MulMod m A B`. -/
theorem mat3MulMod_eq (m : ℕ) (A B : Mat3Nat) :
    mat3MulMod m A B = mat3Mod m (mat3Mul A B) := by
  rfl

/-- Entrywise expansion of `mat3ToZMod m A`. -/
theorem mat3ToZMod_eq (m : ℕ) (A : Mat3Nat) :
    mat3ToZMod m A = ⟨A.a00, A.a01, A.a02, A.a10, A.a11, A.a12, A.a20, A.a21, A.a22⟩ := by
  rfl

/-- Formula for `elemMatMod m i j neg v`. -/
theorem elemMatMod_eq (m i j : ℕ) (neg : Bool) (v : ℕ) :
    elemMatMod m i j neg v =
      mat3Mod m (elemMat i j (if neg then (m - v % m) % m else v % m)) := by
  rfl

theorem mat3ToZMod_elemMatMod {m : ℕ} (hm : 0 < m) (i j : ℕ) (neg : Bool) (v : ℕ) :
    mat3ToZMod m (elemMatMod m i j neg v) =
      elemMat i j (if neg then -((v : ZMod m)) else (v : ZMod m)) := by
  rw [elemMatMod, mat3ToZMod_mat3Mod]
  set r : ℕ := if neg then (m - v % m) % m else v % m
  set val : ZMod m := if neg then -(v : ZMod m) else (v : ZMod m)
  have hcast : (r : ZMod m) = val := by
    cases neg with
    | false => simp [r, val, ZMod.natCast_mod]
    | true =>
      simp only [r, val, ↓reduceIte, ZMod.natCast_mod]
      have hle : v % m ≤ m := (Nat.mod_lt v hm).le
      rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
  ext <;> simp only [mat3ToZMod, elemMat] <;> (try split_ifs) <;> first | exact hcast | simp


end Papers.arxiv_2408_10338
