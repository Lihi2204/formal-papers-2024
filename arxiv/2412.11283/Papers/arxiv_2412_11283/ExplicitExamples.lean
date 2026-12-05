module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v1,
   https://arxiv.org/abs/2412.11283v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.LoopClosureAntipode
public import PaperLib.Geometry.Convex.OrthogonalGroup

import PaperLib.LinearAlgebra.TensorCoalgebra.Subcoalgebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Explicit Examples, Degree-7 Generators, and Orthogonal Reynolds Operator

Sections 4–5 (L585–716) of Felix Lotter and Rosa Preiß, *Cyclic polytopes through the lens
of iterated integrals* (`arXiv:2412.11283v1`, Le Matematiche 80(1), 2025, 365–385).

## Main declarations

- `deg6_2d_word`, `deg6_2d_word_eq`, `deg6_2d_word_ne_zero`, `deg6_2d_word_mem_loopClosureInv`:
  20-term degree-6 2D loop-closure invariant (`L659–668`).
- `concatWords`, `altWord`, `signedVol3`, `signedVol4`,
  `signedVol3_mul_signedVol3_mem_plIdeal`, `signedVol3_mul_signedVol3_mem_timeRevInv`:
  concatenation square `vol_3 • vol_3 ∈ I(PL^3_5) ∩ TimeRevInv^3` (`L585–604`).
- `deg7_4d_generators`, `deg7_4d_generators_mem_plIdeal`,
  `deg7_4d_no_nonzero_comb_mem_loopClosureInv`: eight degree-7 elements in `I(PL^4_6)` with no
  nonzero combination in `LoopClosureInv^4` (`L672–690`).
- `orthPolyAct`, `orthogonalReynolds`, `orthogonalReynolds_mem_sigPolyRing`: Haar-averaged
  orthogonal Reynolds operator preserving `sigPolyRing d n` (`L703–716`).

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 585–604 and 659–716.

## Formalization Notes

None for the identities and constructions proved here.
-/

public section

namespace Papers.arxiv_2412_11283

open scoped BigOperators DirectSum Convex TensorProduct
open PathSignature (polygonalSignature pathSignature pathSignatureAlgHom
  pathSignatureAlgHom_apply pathSignatureAlgHom_toShuffle pathSignature_lineMap
  isPiecewiseC1On_lineMap toConv_polygonalSignature_eq_listProd)
open TauCeti (ShuffleTensorWords TensorWords)
open TauCeti.ShuffleTensorWords (ofShuffle_add ofShuffle_smul ofShuffle_mul ofShuffle_neg
  ofShuffle_one ofShuffle_zero ofShuffle_toShuffle ofShuffle_antipode toShuffle
  toShuffle_symm_apply antipode_antipode antipode_mul antipode_toShuffle)
open TauCeti.TensorWords (deconcatenation antipode_of of_tprod_congr)

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Dual (d : ℕ) := StrongDual ℝ (Pt d)
private abbrev TW (d : ℕ) := TensorWords ℝ (Dual d)
private abbrev STW (d : ℕ) := ShuffleTensorWords ℝ (Dual d)

private lemma plSig_eq_polygonalSignature {d m : ℕ} (x : Fin (m + 1) → Pt d) (w : TW d) :
    plSig (by omega : 1 ≤ m + 1) x w = polygonalSignature x w := by
  rw [plSig_def]; exact congrArg (fun f ↦ polygonalSignature f w) (funext fun _ ↦ rfl)

/-! ### 4. Explicit Section 5 examples (`deg6_2d_word`, `vol_3 • vol_3`, `deg7_4d_generators`) -/

section ExplicitExamples

private inductive WTree | leaf : ℤ → WTree | node : WTree → WTree → WTree deriving DecidableEq
private def WTree.zero : ℕ → WTree | 0 => .leaf 0 | k + 1 => .node (WTree.zero k) (WTree.zero k)
private def WTree.add : WTree → WTree → WTree
  | .leaf a, .leaf b => .leaf (a + b) | .node l₁ r₁, .node l₂ r₂ => .node (l₁.add l₂) (r₁.add r₂)
  | _, _ => .leaf 0
private def WTree.ins : Bool → WTree → WTree
  | false, .leaf z => .node (.leaf z) (.leaf 0) | true, .leaf z => .node (.leaf 0) (.leaf z)
  | false, .node l r => .node ((WTree.ins false l).add (.node l r)) (WTree.ins false r)
  | true, .node l r => .node (WTree.ins true l) ((WTree.ins true r).add (.node l r))
private def WTree.ofList : List Bool → ℤ → WTree
  | [], z => .leaf z | false :: xs, z => .node (WTree.ofList xs z) (WTree.zero xs.length)
  | true :: xs, z => .node (WTree.zero xs.length) (WTree.ofList xs z)
private def WTree.insList : List Bool → WTree → WTree
  | [], t => t | b :: bs, t => WTree.insList bs (WTree.ins b t)
private def WTree.isZero : WTree → Bool
  | .leaf z => z == 0 | .node l r => l.isZero && r.isZero
private inductive WTree.WF : ℕ → WTree → Prop
  | leaf (z : ℤ) : WTree.WF 0 (.leaf z)
  | node {k : ℕ} {l r : WTree} : WTree.WF k l → WTree.WF k r → WTree.WF (k + 1) (.node l r)
private lemma wf_zero : ∀ k, WTree.WF k (WTree.zero k)
  | 0 => .leaf 0 | k + 1 => .node (wf_zero k) (wf_zero k)
private lemma wf_add : ∀ {k : ℕ} {t₁ t₂ : WTree},
    WTree.WF k t₁ → WTree.WF k t₂ → WTree.WF k (t₁.add t₂)
  | 0, _, _, .leaf _, .leaf _ => .leaf _
  | _ + 1, _, _, .node l₁ r₁, .node l₂ r₂ => .node (wf_add l₁ l₂) (wf_add r₁ r₂)
private lemma wf_ins : ∀ {k : ℕ} (b : Bool) {t : WTree},
    WTree.WF k t → WTree.WF (k + 1) (WTree.ins b t)
  | 0, false, _, .leaf _ => .node (.leaf _) (.leaf 0)
  | 0, true, _, .leaf _ => .node (.leaf 0) (.leaf _)
  | _ + 1, false, _, .node hl hr => .node (wf_add (wf_ins false hl) (.node hl hr)) (wf_ins false hr)
  | _ + 1, true, _, .node hl hr => .node (wf_ins true hl) (wf_add (wf_ins true hr) (.node hl hr))
private lemma wf_ofList : ∀ (xs : List Bool) (z : ℤ), WTree.WF xs.length (WTree.ofList xs z)
  | [], z => .leaf z | false :: xs, z => .node (wf_ofList xs z) (wf_zero xs.length)
  | true :: xs, z => .node (wf_zero xs.length) (wf_ofList xs z)
private lemma wf_insList : ∀ (bs : List Bool) {k : ℕ} {t : WTree},
    WTree.WF k t → WTree.WF (k + bs.length) (WTree.insList bs t)
  | [], _, _, h => h
  | b :: bs, k, _, h => by
    rw [WTree.insList, List.length_cons, show k + (bs.length + 1) = (k + 1) + bs.length by omega]
    exact wf_insList bs (wf_ins b h)
private lemma wf_cast {a b : ℕ} (h : a = b) {t : WTree} (ht : WTree.WF a t) : WTree.WF b t := h ▸ ht

private def bFin (b : Bool) : Fin 2 := if b then 1 else 0
private def listWord (k : ℕ) (xs : List Bool) : Fin k → Fin 2 := fun i ↦ bFin (xs[i.1]?.getD false)
private noncomputable def prependBit (b : Fin 2) (u : STW 2) : STW 2 :=
  ShuffleTensorWords.toShuffle ℝ _
    (TensorWords.reducedInclusion ℝ _ (TensorWords.prepend ℝ _ (coordDual 2 b) u.ofShuffle))
private lemma prependBit_add (b : Fin 2) (u v : _) :
    prependBit b (u + v) = prependBit b u + prependBit b v := by
  simp only [prependBit, ShuffleTensorWords.ofShuffle_add, map_add]
private lemma prependBit_smul (b : Fin 2) (r : ℝ) (u : _) :
    prependBit b (r • u) = r • prependBit b u := by
  simp only [prependBit, ShuffleTensorWords.ofShuffle_smul, map_smul]
private lemma prependBit_zero (b : Fin 2) : prependBit b 0 = 0 := by
  simp only [prependBit, ShuffleTensorWords.ofShuffle_zero, map_zero]
private lemma prependBit_one (b : Fin 2) : prependBit b 1 = shuffleWord 2 ![b] := by
  apply ShuffleTensorWords.ext; rw [prependBit, ofShuffle_shuffleWord, tensorWord_def,
    ShuffleTensorWords.ofShuffle_toShuffle, ShuffleTensorWords.ofShuffle_one,
    TensorWords.prepend_one, TensorWords.ofLetter_apply_eq_reducedInclusion,
    TensorWords.ofLetter_eq_of_tprod]
  exact TensorWords.of_tprod_congr ℝ _ fun i ↦ by rw [Fin.eq_zero i]; rfl
private lemma prependBit_mul_letter (a b : Fin 2) (u : _) : prependBit a u * shuffleWord 2 ![b] =
    prependBit a (u * shuffleWord 2 ![b]) + prependBit b (prependBit a u) := by
  rw [← prependBit_one b]; apply ShuffleTensorWords.ext
  simp only [ShuffleTensorWords.ofShuffle_mul, ShuffleTensorWords.ofShuffle_add, prependBit,
    ShuffleTensorWords.ofShuffle_toShuffle, ShuffleTensorWords.ofShuffle_one,
    TensorWords.shuffleMul_reducedInclusion_prepend, TensorWords.shuffleMul_one]
private lemma shuffleWord_listWord_congr {k₁ k₂ : ℕ} (h : k₁ = k₂) (xs : List Bool) :
    shuffleWord 2 (listWord k₁ xs) = shuffleWord 2 (listWord k₂ xs) := by subst h; rfl

private noncomputable def evalWTree : WTree → STW 2
  | .leaf z => (z : ℝ) • 1 | .node l r => prependBit 0 (evalWTree l) + prependBit 1 (evalWTree r)
private lemma evalWTree_zero : ∀ k, evalWTree (WTree.zero k) = 0
  | 0 => by simp [WTree.zero, evalWTree]
  | k + 1 => by simp only [WTree.zero, evalWTree, evalWTree_zero k, prependBit_zero, add_zero]
private lemma evalWTree_add : ∀ {k : ℕ} {t₁ t₂ : WTree},
    WTree.WF k t₁ → WTree.WF k t₂ → evalWTree (t₁.add t₂) = evalWTree t₁ + evalWTree t₂
  | 0, _, _, .leaf _, .leaf _ => by simp [WTree.add, evalWTree, ← add_smul]
  | _ + 1, _, _, .node hl₁ hr₁, .node hl₂ hr₂ => by
    simp only [WTree.add, evalWTree, evalWTree_add hl₁ hl₂, evalWTree_add hr₁ hr₂, prependBit_add]
    abel
private lemma evalWTree_isZero : ∀ {t : WTree}, t.isZero = true → evalWTree t = 0
  | .leaf z, hz => by simp [WTree.isZero] at hz; simp [evalWTree, hz]
  | .node l r, hz => by
    simp only [WTree.isZero, Bool.and_eq_true] at hz
    simp only [evalWTree, evalWTree_isZero hz.1, evalWTree_isZero hz.2, prependBit_zero, add_zero]
private lemma prependBit_shuffleWord {k : ℕ} (b : Fin 2) (w : Fin k → Fin 2) :
    prependBit b (shuffleWord 2 w) = shuffleWord 2 (Fin.cons b w) := by
  apply ShuffleTensorWords.ext; rw [prependBit, ShuffleTensorWords.ofShuffle_toShuffle,
    ofShuffle_shuffleWord, ofShuffle_shuffleWord, tensorWord_def, tensorWord_def,
    TensorWords.prepend_of_tprod, TensorWords.reducedInclusion_of]
  exact TensorWords.of_tprod_congr ℝ _ fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
private lemma evalWTree_ofList : ∀ (xs : List Bool) (z : ℤ),
    evalWTree (WTree.ofList xs z) = (z : ℝ) • shuffleWord 2 (listWord xs.length xs)
  | [], z => by
    have h1 : shuffleWord 2 (listWord 0 []) = 1 := ShuffleTensorWords.ext (by
      rw [ofShuffle_shuffleWord, tensorWord_def, ShuffleTensorWords.ofShuffle_one,
        TensorWords.one_eq_of_zero]; exact TensorWords.of_tprod_congr ℝ _ fun i ↦ i.elim0)
    simp [WTree.ofList, evalWTree, h1]
  | b :: xs, z => by
    have hc : Fin.cons (bFin b) (listWord xs.length xs) = listWord (xs.length + 1) (b :: xs) :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    cases b <;> simp only [WTree.ofList, evalWTree, evalWTree_ofList, evalWTree_zero,
      prependBit_zero, add_zero, zero_add, prependBit_smul, prependBit_shuffleWord] <;>
      exact congrArg ((z : ℝ) • shuffleWord 2 ·) hc
private lemma evalWTree_ins : ∀ {k : ℕ} (b : Bool) {t : WTree}, WTree.WF k t →
    evalWTree (WTree.ins b t) = evalWTree t * shuffleWord 2 ![bFin b]
  | 0, b, _, .leaf _ => by
    cases b <;> simp [WTree.ins, evalWTree, prependBit_zero, prependBit_smul, prependBit_one, bFin]
  | _ + 1, false, _, .node hl hr => by simp only [WTree.ins, evalWTree,
    evalWTree_add (wf_ins false hl) (.node hl hr), evalWTree_ins false hl, evalWTree_ins false hr,
    prependBit_add, prependBit_mul_letter, show bFin false = 0 from rfl, add_mul]; abel
  | _ + 1, true, _, .node hl hr => by simp only [WTree.ins, evalWTree,
    evalWTree_add (wf_ins true hr) (.node hl hr), evalWTree_ins true hl, evalWTree_ins true hr,
    prependBit_add, prependBit_mul_letter, show bFin true = 1 from rfl, add_mul]; abel
private lemma prod_map_shuffleWord : ∀ (l : List Bool),
    (l.map fun b ↦ shuffleWord 2 ![bFin b]).prod =
      ∏ r : Fin l.length, shuffleWord 2 ![bFin (l[r.1]?.getD false)]
  | [] => by simp
  | b :: bs => by
    rw [List.map_cons, List.prod_cons, prod_map_shuffleWord bs]
    change _ = ∏ r : Fin (bs.length + 1), shuffleWord 2 ![bFin ((b :: bs)[r.1]?.getD false)]
    rw [Fin.prod_univ_succ]; exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun _ _ ↦ rfl)
private lemma evalWTree_insList : ∀ (bs : List Bool) {k : ℕ} {t : WTree}, WTree.WF k t →
    evalWTree (WTree.insList bs t) = evalWTree t * (bs.map fun b ↦ shuffleWord 2 ![bFin b]).prod
  | [], _, _, _ => by simp [WTree.insList]
  | b :: bs, _, _, ht => by
    rw [WTree.insList, evalWTree_insList bs (wf_ins b ht), evalWTree_ins b ht,
      List.map_cons, List.prod_cons, mul_assoc]
private lemma evalWTree_foldl_add {k : ℕ} {α : Type*} (l : List α) (t : α → WTree)
    (ht : ∀ a ∈ l, WTree.WF k (t a)) (init : WTree) (hi : WTree.WF k init) :
    evalWTree (l.foldl (fun acc a ↦ acc.add (t a)) init) =
      evalWTree init + (l.map fun a ↦ evalWTree (t a)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    have ha := ht a List.mem_cons_self
    rw [List.foldl_cons, ih (fun b hb ↦ ht b (List.mem_cons_of_mem _ hb)) _ (wf_add hi ha),
      evalWTree_add hi ha, List.map_cons, List.sum_cons, add_assoc]

private def deg6Raw : List (List Bool × ℤ) :=
  let f := false; let t := true
  [([f,f,f,t,t,t], 3), ([f,f,t,f,t,t], 5), ([f,f,t,t,f,t], 3), ([f,f,t,t,t,f], -3),
   ([f,t,f,f,t,t], 3), ([f,t,f,t,f,t], 1), ([f,t,f,t,t,f], -5), ([f,t,t,f,f,t], 1),
   ([f,t,t,f,t,f], -5), ([f,t,t,t,f,f], -3), ([t,f,f,f,t,t], -3), ([t,f,f,t,f,t], -5),
   ([t,f,f,t,t,f], 1), ([t,f,t,f,f,t], -5), ([t,f,t,f,t,f], 1), ([t,f,t,t,f,f], 3),
   ([t,t,f,f,f,t], -3), ([t,t,f,f,t,f], 3), ([t,t,f,t,f,f], 5), ([t,t,t,f,f,f], 3)]

/-- Lowest-degree 2D loop-closure invariant independent of signed area (L659–667). -/
noncomputable def deg6_2d_word :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
  (deg6Raw.map fun p ↦ (p.2 : ℝ) • shuffleWord 2 (listWord 6 p.1)).sum

/-- Explicit 20-term expansion of `deg6_2d_word` matching L662–666. -/
theorem deg6_2d_word_eq :
    deg6_2d_word =
      (3 : ℝ) • shuffleWord 2 ![0, 0, 0, 1, 1, 1] +
      (5 : ℝ) • shuffleWord 2 ![0, 0, 1, 0, 1, 1] +
      (3 : ℝ) • shuffleWord 2 ![0, 0, 1, 1, 0, 1] -
      (3 : ℝ) • shuffleWord 2 ![0, 0, 1, 1, 1, 0] +
      (3 : ℝ) • shuffleWord 2 ![0, 1, 0, 0, 1, 1] +
      shuffleWord 2 ![0, 1, 0, 1, 0, 1] -
      (5 : ℝ) • shuffleWord 2 ![0, 1, 0, 1, 1, 0] +
      shuffleWord 2 ![0, 1, 1, 0, 0, 1] -
      (5 : ℝ) • shuffleWord 2 ![0, 1, 1, 0, 1, 0] -
      (3 : ℝ) • shuffleWord 2 ![0, 1, 1, 1, 0, 0] -
      (3 : ℝ) • shuffleWord 2 ![1, 0, 0, 0, 1, 1] -
      (5 : ℝ) • shuffleWord 2 ![1, 0, 0, 1, 0, 1] +
      shuffleWord 2 ![1, 0, 0, 1, 1, 0] -
      (5 : ℝ) • shuffleWord 2 ![1, 0, 1, 0, 0, 1] +
      shuffleWord 2 ![1, 0, 1, 0, 1, 0] +
      (3 : ℝ) • shuffleWord 2 ![1, 0, 1, 1, 0, 0] -
      (3 : ℝ) • shuffleWord 2 ![1, 1, 0, 0, 0, 1] +
      (3 : ℝ) • shuffleWord 2 ![1, 1, 0, 0, 1, 0] +
      (5 : ℝ) • shuffleWord 2 ![1, 1, 0, 1, 0, 0] +
      (3 : ℝ) • shuffleWord 2 ![1, 1, 1, 0, 0, 0] := by
  have heq (xs : List Bool) (w : Fin 6 → Fin 2)
      (h : ∀ i : Fin 6, listWord 6 xs i = w i) :
      shuffleWord 2 (listWord 6 xs) = shuffleWord 2 w :=
    congrArg (shuffleWord 2) (funext h)
  rw [deg6_2d_word, deg6Raw]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [heq [false,false,false,true,true,true] ![0,0,0,1,1,1] (by decide),
    heq [false,false,true,false,true,true] ![0,0,1,0,1,1] (by decide),
    heq [false,false,true,true,false,true] ![0,0,1,1,0,1] (by decide),
    heq [false,false,true,true,true,false] ![0,0,1,1,1,0] (by decide),
    heq [false,true,false,false,true,true] ![0,1,0,0,1,1] (by decide),
    heq [false,true,false,true,false,true] ![0,1,0,1,0,1] (by decide),
    heq [false,true,false,true,true,false] ![0,1,0,1,1,0] (by decide),
    heq [false,true,true,false,false,true] ![0,1,1,0,0,1] (by decide),
    heq [false,true,true,false,true,false] ![0,1,1,0,1,0] (by decide),
    heq [false,true,true,true,false,false] ![0,1,1,1,0,0] (by decide),
    heq [true,false,false,false,true,true] ![1,0,0,0,1,1] (by decide),
    heq [true,false,false,true,false,true] ![1,0,0,1,0,1] (by decide),
    heq [true,false,false,true,true,false] ![1,0,0,1,1,0] (by decide),
    heq [true,false,true,false,false,true] ![1,0,1,0,0,1] (by decide),
    heq [true,false,true,false,true,false] ![1,0,1,0,1,0] (by decide),
    heq [true,false,true,true,false,false] ![1,0,1,1,0,0] (by decide),
    heq [true,true,false,false,false,true] ![1,1,0,0,0,1] (by decide),
    heq [true,true,false,false,true,false] ![1,1,0,0,1,0] (by decide),
    heq [true,true,false,true,false,false] ![1,1,0,1,0,0] (by decide),
    heq [true,true,true,false,false,false] ![1,1,1,0,0,0] (by decide)]
  norm_num; abel

/-- `deg6_2d_word` is nonzero. -/
theorem deg6_2d_word_ne_zero : deg6_2d_word ≠ 0 := by
  intro h0
  have hcomp := congrArg (fun x : STW 2 ↦
    (wordBasis 2 6).repr (TensorWords.component ℝ _ 6 x.ofShuffle) ![0,0,0,1,1,1]) h0
  have hsum (l : List (List Bool × ℤ)) : (wordBasis 2 6).repr (TensorWords.component ℝ _ 6
      ((l.map fun p ↦ (p.2 : ℝ) • shuffleWord 2 (listWord 6 p.1)).sum).ofShuffle) ![0,0,0,1,1,1] =
      ((l.map fun p ↦ if listWord 6 p.1 = ![0,0,0,1,1,1] then p.2 else 0).sum : ℤ) := by
    induction l with
    | nil => simp [ShuffleTensorWords.ofShuffle_zero]
    | cons hd _ ih =>
      simp only [List.map_cons, List.sum_cons, ShuffleTensorWords.ofShuffle_add,
        ShuffleTensorWords.ofShuffle_smul, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofShuffle_shuffleWord, ih, Int.cast_add,
        tensorWord_def, ← wordBasis_apply 2 6 (listWord 6 hd.1), TensorWords.component_of,
        Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
  rw [deg6_2d_word, hsum, ShuffleTensorWords.ofShuffle_zero, map_zero, map_zero, Finsupp.coe_zero,
    Pi.zero_apply, show (deg6Raw.map fun p ↦ if listWord 6 p.1 = ![0,0,0,1,1,1] then p.2
      else 0).sum = 3 by decide] at hcomp; norm_num at hcomp

private lemma deg6AntiZero : (deg6Raw.foldl (fun acc p ↦
    acc.add ((WTree.ofList p.1 p.2).add (WTree.ofList p.1.reverse (-p.2))))
    (WTree.zero 6)).isZero = true := by decide
private lemma deg6CutZero : (List.range 6).all (fun j ↦ (deg6Raw.foldl (fun acc p ↦
    acc.add (WTree.insList (p.1.drop j) (WTree.ofList (p.1.take j) p.2)))
    (WTree.zero 6)).isZero) = true := by decide

/-- `deg6_2d_word` is invariant under the antipode (`∈ timeRevInv 2`). -/
theorem antipode_deg6_2d_word :
    TauCeti.ShuffleTensorWords.antipode ℝ _ deg6_2d_word = deg6_2d_word := by
  have hlen : ∀ p ∈ deg6Raw, p.1.length = 6 := by decide
  have hwf p (hp : p ∈ deg6Raw) :
      WTree.WF 6 ((WTree.ofList p.1 p.2).add (WTree.ofList p.1.reverse (-p.2))) :=
    wf_add (wf_cast (hlen p hp) (wf_ofList _ _)) (wf_cast (by simp [hlen p hp]) (wf_ofList _ _))
  have hz := evalWTree_isZero deg6AntiZero
  rw [evalWTree_foldl_add deg6Raw _ hwf _ (wf_zero 6), evalWTree_zero, zero_add] at hz
  have hterm p (hp : p ∈ deg6Raw) :
      evalWTree ((WTree.ofList p.1 p.2).add (WTree.ofList p.1.reverse (-p.2))) =
        (p.2 : ℝ) • shuffleWord 2 (listWord 6 p.1) -
          ShuffleTensorWords.antipode ℝ _ ((p.2 : ℝ) • shuffleWord 2 (listWord 6 p.1)) := by
    have hp6 := hlen p hp
    have hw_rev : shuffleWord 2 (listWord 6 p.1.reverse) =
        ShuffleTensorWords.antipode ℝ _ (shuffleWord 2 (listWord 6 p.1)) := by
      apply ShuffleTensorWords.ext; rw [ofShuffle_shuffleWord, tensorWord_def,
        ShuffleTensorWords.ofShuffle_antipode, ofShuffle_shuffleWord, tensorWord_def,
        TensorWords.antipode_of, PiTensorProduct.reindex_tprod, show (-1 : ℝ) ^ 6 = 1 by norm_num,
        one_smul]
      refine TensorWords.of_tprod_congr ℝ _ fun i ↦ congrArg (coordDual 2) ?_
      rw [listWord, listWord, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev,
        List.getElem?_eq_getElem (by simp [hp6] : i.1 < p.1.reverse.length),
        List.getElem?_eq_getElem (by omega : 6 - (i.1 + 1) < p.1.length),
        Option.getD_some, Option.getD_some, List.getElem_reverse]; simp [hp6]
    rw [evalWTree_add (wf_cast hp6 (wf_ofList _ _)) (wf_cast (by simp [hp6]) (wf_ofList _ _)),
      evalWTree_ofList, evalWTree_ofList, shuffleWord_listWord_congr (k₂ := 6) hp6 p.1,
      shuffleWord_listWord_congr (k₂ := 6) (by simp [hp6]) p.1.reverse, hw_rev, map_smul,
      Int.cast_neg, neg_smul, sub_eq_add_neg]
  have hsub (l : List (List Bool × ℤ)) : (l.map fun p ↦ (p.2 : ℝ) • shuffleWord 2 (listWord 6 p.1)
      - ShuffleTensorWords.antipode ℝ _ ((p.2 : ℝ) • shuffleWord 2 (listWord 6 p.1))).sum =
      (l.map fun p ↦ (p.2 : ℝ) • shuffleWord 2 (listWord 6 p.1)).sum -
        ShuffleTensorWords.antipode ℝ _
          (l.map fun p ↦ (p.2 : ℝ) • shuffleWord 2 (listWord 6 p.1)).sum := by
    induction l with
    | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, map_add, ih]; abel
  rw [List.map_congr_left hterm, hsub] at hz; exact (sub_eq_zero.mp hz).symm

/-- `deg6_2d_word` lies in `loopClosureInv 2` (L659–667). -/
theorem deg6_2d_word_mem_loopClosureInv : deg6_2d_word ∈ loopClosureInv 2 := by
  rw [mem_loopClosureInv_iff_adjoint]; have hlen : ∀ p ∈ deg6Raw, p.1.length = 6 := by decide
  have hr : rightClosureAdjoint 2 deg6_2d_word = deg6_2d_word := by
    have hterm (j : Fin 6) : (deg6Raw.map fun p ↦ (p.2 : ℝ) •
        (shuffleWord 2 (fun i : Fin j.1 ↦ listWord 6 p.1 (Fin.castLE (by omega) i)) *
          ∏ r : Fin (6 - j.1), shuffleWord 2 ![listWord 6 p.1 ⟨j.1 + r.1, by omega⟩])).sum = 0 := by
      have hwf p (hp : p ∈ deg6Raw) :
          WTree.WF 6 (WTree.insList (p.1.drop j.1) (WTree.ofList (p.1.take j.1) p.2)) :=
        wf_cast (by simp [hlen p hp, Nat.add_sub_cancel' j.isLt.le])
          (wf_insList _ (wf_ofList _ _))
      have hz := evalWTree_isZero (List.all_eq_true.mp deg6CutZero j.1 (List.mem_range.mpr j.isLt))
      rw [evalWTree_foldl_add deg6Raw _ hwf _ (wf_zero 6), evalWTree_zero, zero_add] at hz
      rw [← hz]; congr 1; refine List.map_congr_left fun p hp ↦ ?_
      have hp6 := hlen p hp; have hl1 : (p.1.take j.1).length = j.1 := by simp [hp6]
      have hl2 : (p.1.drop j.1).length = 6 - j.1 := by simp [hp6]
      have hpref : listWord j.1 (p.1.take j.1) =
          fun i : Fin j.1 ↦ listWord 6 p.1 (Fin.castLE (by omega) i) := funext fun i ↦ by
        simp [listWord, Fin.castLE, hp6, i.isLt.trans j.isLt]
      have hsuf : (∏ r : Fin (p.1.drop j.1).length, shuffleWord 2
          ![bFin ((p.1.drop j.1)[r.1]?.getD false)]) = ∏ r : Fin (6 - j.1),
          shuffleWord 2 ![listWord 6 p.1 ⟨j.1 + r.1, by omega⟩] :=
        Fintype.prod_equiv (finCongr hl2) _ _ fun r ↦ by
          simp only [listWord, List.getElem?_eq_getElem r.isLt, Option.getD_some,
            List.getElem_drop, List.getElem?_eq_getElem (by omega : j.1 + r.1 < p.1.length),
            finCongr_apply, Fin.val_cast]
      rw [evalWTree_insList _ (wf_ofList _ _), evalWTree_ofList,
        shuffleWord_listWord_congr (k₂ := j.1) hl1, prod_map_shuffleWord, hpref, hsuf,
        smul_mul_assoc]
    have hsplit (w : Fin 6 → Fin 2) : rightClosureAdjoint 2 (shuffleWord 2 w) =
        shuffleWord 2 w + ∑ j : Fin 6, ((-1 : ℝ) ^ (6 - j.1) * ((6 - j.1).factorial : ℝ)⁻¹) •
          (shuffleWord 2 (fun i : Fin j.1 ↦ w (Fin.castLE (by omega) i)) *
            ∏ r : Fin (6 - j.1), shuffleWord 2 ![w ⟨j.1 + r.1, by omega⟩]) := by
      rw [rightClosureAdjoint_shuffleWord, Fin.sum_univ_castSucc, add_comm]; congr 1
      simp only [show (Fin.last 6).1 = 6 from rfl, Nat.sub_self, pow_zero, Nat.factorial_zero,
        Nat.cast_one, inv_one, mul_one, one_smul]
      rw [Finset.prod_eq_one (fun r _ ↦ absurd r.isLt (by simp)), mul_one]
      exact ShuffleTensorWords.ext (by
        rw [ofShuffle_shuffleWord, ofShuffle_shuffleWord, tensorWord_def, tensorWord_def]
        exact TensorWords.of_tprod_congr ℝ _ fun _ ↦ rfl)
    have hmap (l : List (List Bool × ℤ)) :
        rightClosureAdjoint 2 (l.map fun p ↦ (p.2 : ℝ) • shuffleWord 2 (listWord 6 p.1)).sum =
        (l.map fun p ↦ (p.2 : ℝ) • shuffleWord 2 (listWord 6 p.1)).sum +
          ∑ j : Fin 6, ((-1 : ℝ) ^ (6 - j.1) * ((6 - j.1).factorial : ℝ)⁻¹) •
            (l.map fun p ↦ (p.2 : ℝ) • (shuffleWord 2 (fun i : Fin j.1 ↦
              listWord 6 p.1 (Fin.castLE (by omega) i)) * ∏ r : Fin (6 - j.1),
              shuffleWord 2 ![listWord 6 p.1 ⟨j.1 + r.1, by omega⟩])).sum := by
      induction l with
      | nil => simp
      | cons hd _ ih => simp only [List.map_cons, List.sum_cons, map_add, map_smul, ih, hsplit,
        smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_comm (hd.2 : ℝ)]; abel
    rw [deg6_2d_word, hmap]; simp only [hterm, smul_zero, Finset.sum_const_zero, add_zero]
  exact ⟨hr, by rw [← antipode_deg6_2d_word, ← antipode_rightClosureAdjoint, hr,
    antipode_deg6_2d_word]⟩

/-- Concatenation product on `ShuffleTensorWords` (`•` at L590). -/
noncomputable def concatWords {d : ℕ}
    (u v : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  ShuffleTensorWords.toShuffle ℝ _ (u.ofShuffle * v.ofShuffle)

/-- `ofShuffle` maps `concatWords u v` to the product in `TensorWords`. -/
@[simp] theorem ofShuffle_concatWords {d : ℕ}
    (u v : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    (concatWords u v).ofShuffle = u.ofShuffle * v.ofShuffle :=
  ShuffleTensorWords.ofShuffle_toShuffle _

/-- Antisymmetrized word `∑ σ ∈ S_k, sgn(σ) • a(σ)` in `ShuffleTensorWords`. -/
noncomputable def altWord (d k : ℕ) (a : Fin k → Fin d) :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • shuffleWord d (a ∘ σ)

/-- Signed 3-volume word `vol_3` in dimension 3 (L588). -/
noncomputable def signedVol3 :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) := altWord 3 3 id

/-- Signed 4-volume word `vol_4` in dimension 4 (L680–684). -/
noncomputable def signedVol4 :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) := altWord 4 4 id

private lemma ofShuffle_altWord (d k : ℕ) (a : Fin k → Fin d) : (altWord d k a).ofShuffle =
    ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • tensorWord d (a ∘ σ) := by
  change (ShuffleTensorWords.toShuffle ℝ _).symm _ = _; rw [altWord, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [Units.smul_def, map_zsmul, ShuffleTensorWords.toShuffle_symm_apply, ofShuffle_shuffleWord,
      ← Units.smul_def]
private abbrev AltCut (m p q : ℕ) :=
  { c : Fin (m + 1) → Fin (p + q + 1) // Monotone c ∧ c 0 = 0 ∧ c (Fin.last m) = Fin.last (p + q) }
private lemma altCut_add_lt {m p q : ℕ} (c : AltCut m p q) (i : Fin m)
    (r : Fin ((c.1 i.succ).1 - (c.1 i.castSucc).1)) : (c.1 i.castSucc).1 + r.1 < p + q := by
  have h1 := c.2.1 (Fin.castSucc_le_succ i); have h2 := c.2.1 (Fin.le_last i.succ)
  rw [c.2.2.2] at h2; have := r.isLt; simp only [Fin.le_def, Fin.val_last] at h1 h2; omega
private lemma fin_append_lt {α : Type*} {p q : ℕ} (u : Fin p → α) (v : Fin q → α) {idx : ℕ}
    (h : idx < p + q) : Fin.append u v ⟨idx, h⟩ =
      if hp : idx < p then u ⟨idx, hp⟩ else v ⟨idx - p, by omega⟩ := by
  split_ifs with hp
  · exact Fin.append_left u v ⟨idx, hp⟩
  · rw [show (⟨idx, h⟩ : Fin (p + q)) = Fin.natAdd p ⟨idx - p, by omega⟩ from
      Fin.ext (by simp; omega), Fin.append_right]
private noncomputable def cutStep {d m p q : ℕ} (x : Fin (m + 1) → Pt d) (F : Fin (p + q) → Fin d)
    (c : AltCut m p q) (i : Fin m) : ℝ :=
  (((c.1 i.succ).1 - (c.1 i.castSucc).1).factorial : ℝ)⁻¹ *
    ∏ r : Fin ((c.1 i.succ).1 - (c.1 i.castSucc).1),
      (x i.succ - x i.castSucc) (F ⟨(c.1 i.castSucc).1 + r.1, altCut_add_lt c i r⟩)
private noncomputable def cutTerm {d m p q : ℕ} (x : Fin (m + 1) → Pt d) (f : Fin p → Fin d)
    (g : Fin q → Fin d) (c : AltCut m p q) : ℝ :=
  ∑ σ : Equiv.Perm (Fin p), ∑ τ : Equiv.Perm (Fin q), (Equiv.Perm.sign σ : ℝ) *
    (Equiv.Perm.sign τ : ℝ) * ∏ i : Fin m, cutStep x (Fin.append (f ∘ σ) (g ∘ τ)) c i
private lemma plSig_concatWords_altWord {d m p q : ℕ} (x : Fin (m + 1) → Pt d)
    (f : Fin p → Fin d) (g : Fin q → Fin d) :
    plSig (by omega : 1 ≤ m + 1) x (concatWords (altWord d p f) (altWord d q g)).ofShuffle =
      ∑ c : AltCut m p q, cutTerm x f g c := by
  rw [plSig_eq_polygonalSignature, ofShuffle_concatWords, ofShuffle_altWord, ofShuffle_altWord,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum, Units.smul_def, smul_mul_assoc, mul_smul_comm, map_zsmul,
    zsmul_eq_mul, tensorWord_append, tensorWord_def,
    PathSignature.pathSignature_polygonalPath_apply_eq_sum, coordDual_apply, Finset.mul_sum]
  conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun σ _ ↦
    Finset.sum_congr rfl fun τ _ ↦ by dsimp only [cutStep]; simp_rw [mul_assoc]
private def segL {m p q : ℕ} (c : AltCut m p q) (i : Fin m) : ℕ :=
  min (c.1 i.succ).1 p - min (c.1 i.castSucc).1 p
private def segR {m p q : ℕ} (c : AltCut m p q) (i : Fin m) : ℕ :=
  max (c.1 i.succ).1 p - max (c.1 i.castSucc).1 p
private lemma sum_fin_sub : ∀ {m : ℕ} (h : Fin (m + 1) → ℕ), Monotone h →
    ∑ i : Fin m, (h i.succ - h i.castSucc) = h (Fin.last m) - h 0
  | 0, _, _ => by simp [Fin.last_zero]
  | m + 1, h, hm => by
    rw [Fin.sum_univ_castSucc]; simp_rw [← Fin.castSucc_succ]
    rw [sum_fin_sub (fun i ↦ h i.castSucc) fun _ _ hab ↦ hm (Fin.castSucc_le_castSucc_iff.mpr hab),
      Fin.castSucc_zero, Fin.succ_last, show Fin.last m.succ = Fin.last (m + 1) from rfl]
    have h1 := hm (Fin.zero_le (Fin.last m).castSucc)
    have h2 := hm (Fin.le_last (Fin.last m).castSucc); omega
private lemma sum_segL_eq {m p q : ℕ} (c : AltCut m p q) : ∑ i : Fin m, segL c i = p := by
  have hs := sum_fin_sub (fun j ↦ min (c.1 j).1 p) fun _ _ hij ↦ min_le_min (c.2.1 hij) le_rfl
  simp only [c.2.2.1, c.2.2.2, Fin.val_zero, Fin.val_last] at hs; simp [segL, hs]
private lemma sum_segR_eq {m p q : ℕ} (c : AltCut m p q) : ∑ i : Fin m, segR c i = q := by
  have hs := sum_fin_sub (fun j ↦ max (c.1 j).1 p) fun _ _ hij ↦ max_le_max (c.2.1 hij) le_rfl
  simp only [c.2.2.1, c.2.2.2, Fin.val_zero, Fin.val_last] at hs; simp [segR, hs]
private def swapIdx (a idx : ℕ) : ℕ := if idx = a then a + 1 else if idx = a + 1 then a else idx
private lemma cutProd_swapIdx {d m p q : ℕ} (x : Fin (m + 1) → Pt d) (F₁ F₂ : Fin (p + q) → Fin d)
    (c : AltCut m p q) {i₀ : Fin m} {a : ℕ}
    (ha : (c.1 i₀.castSucc).1 ≤ a ∧ a + 1 < (c.1 i₀.succ).1) (hF : ∀ idx (h : idx < p + q),
      F₂ ⟨idx, h⟩ = F₁ ⟨swapIdx a idx, by dsimp [swapIdx]; split_ifs <;> omega⟩) :
    (∏ i : Fin m, cutStep x F₂ c i) = ∏ i : Fin m, cutStep x F₁ c i := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [cutStep]; congr 1
  by_cases hi : i = i₀
  · subst hi; let d₀ := (c.1 i.castSucc).1
    let r0 : Fin ((c.1 i.succ).1 - d₀) := ⟨a - d₀, by omega⟩
    let r1 : Fin ((c.1 i.succ).1 - d₀) := ⟨a + 1 - d₀, by omega⟩
    refine Fintype.prod_equiv (Equiv.swap r0 r1) _ _ fun r ↦ ?_
    rw [hF]; refine congrArg (fun idx ↦ (x i.succ - x i.castSucc) (F₁ idx)) (Fin.ext ?_)
    dsimp only [swapIdx]; rcases eq_or_ne r r0 with rfl | hr0
    · rw [Equiv.swap_apply_left]; dsimp [r0, r1, d₀]; split_ifs <;> omega
    · rcases eq_or_ne r r1 with rfl | hr1
      · rw [Equiv.swap_apply_right]; dsimp [r0, r1, d₀]; split_ifs <;> omega
      · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr1]
        have hn0 : d₀ + r.1 ≠ a := fun h ↦ hr0 (Fin.ext (by dsimp [r0]; omega))
        have hn1 : d₀ + r.1 ≠ a + 1 := fun h ↦ hr1 (Fin.ext (by dsimp [r1]; omega))
        simp [d₀, hn0, hn1]
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hneq : (c.1 i.castSucc).1 + r.1 ≠ a ∧ (c.1 i.castSucc).1 + r.1 ≠ a + 1 := by
      rcases lt_or_gt_of_ne hi with hlt | hgt <;>
        have hle := c.2.1 (Fin.succ_le_castSucc_iff.mpr (by assumption)) <;>
        have := r.isLt <;> simp only [Fin.le_def] at hle <;> omega
    rw [hF]; exact congrArg (fun idx ↦ (x i.succ - x i.castSucc) (F₁ idx))
      (Fin.ext (by dsimp [swapIdx]; rw [ite_eq_right hneq.1, ite_eq_right hneq.2]))
private lemma sum_perm_swap_mul_eq_zero {α : Type*} [Fintype α] [DecidableEq α] {sw : Equiv.Perm α}
    (hsw : Equiv.Perm.sign sw = -1) (g : Equiv.Perm α → ℝ) (hg : ∀ σ, g (σ * sw) = g σ) :
    ∑ σ, (Equiv.Perm.sign σ : ℝ) * g σ = 0 := by
  have h : ∑ σ, (Equiv.Perm.sign σ : ℝ) * g σ = -∑ σ, (Equiv.Perm.sign σ : ℝ) * g σ := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight sw)]
    simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, hsw, Units.val_neg, Int.cast_neg,
      mul_neg, mul_one, neg_mul, hg, Finset.sum_neg_distrib]
  linarith
private lemma cutTerm_eq_zero_of_two_le_segL {d m p q : ℕ} (x : Fin (m + 1) → Pt d)
    (f : Fin p → Fin d) (g : Fin q → Fin d) {c : AltCut m p q} {i₀ : Fin m}
    (hi₀ : 2 ≤ segL c i₀) : cutTerm x f g c = 0 := by
  dsimp only [segL] at hi₀; let a := (c.1 i₀.castSucc).1
  let sw : Equiv.Perm (Fin p) := Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩
  have hsw : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by simp))
  dsimp only [cutTerm]; rw [Finset.sum_comm]; simp_rw [mul_assoc]
  refine Finset.sum_eq_zero fun τ _ ↦ sum_perm_swap_mul_eq_zero hsw _ fun σ ↦ congrArg _ ?_
  refine cutProd_swapIdx (i₀ := i₀) x (Fin.append (f ∘ σ) (g ∘ τ))
    (Fin.append (f ∘ ⇑(σ * sw)) (g ∘ τ)) c ⟨le_rfl, by omega⟩ fun idx hidx ↦ ?_
  rw [fin_append_lt _ _ hidx, fin_append_lt _ _ (by dsimp [swapIdx]; split_ifs <;> omega)]
  by_cases hlt : idx < p
  · rw [dite_eq_left hlt, dite_eq_left (by dsimp [swapIdx]; split_ifs <;> omega)]
    refine congrArg (fun k ↦ f (σ k)) (Fin.ext ?_); change (sw ⟨idx, hlt⟩).1 = swapIdx a idx
    dsimp [sw, swapIdx]; rw [Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff]
  · rw [dite_eq_right hlt, dite_eq_right (by dsimp [swapIdx]; split_ifs <;> omega)]
    exact congrArg (fun k ↦ g (τ k)) (Fin.ext (by dsimp [swapIdx]; split_ifs <;> omega))
private lemma cutTerm_eq_zero_of_two_le_segR {d m p q : ℕ} (x : Fin (m + 1) → Pt d)
    (f : Fin p → Fin d) (g : Fin q → Fin d) {c : AltCut m p q} {i₀ : Fin m}
    (hi₀ : 2 ≤ segR c i₀) : cutTerm x f g c = 0 := by
  dsimp only [segR] at hi₀; have hmono := c.2.1 (Fin.castSucc_le_succ i₀)
  have hle_b := c.2.1 (Fin.le_last i₀.succ); rw [c.2.2.2] at hle_b
  simp only [Fin.le_def, Fin.val_last] at hmono hle_b; let a := max (c.1 i₀.castSucc).1 p
  have ha2 : a + 1 < (c.1 i₀.succ).1 := by dsimp [a]; by_cases h : (c.1 i₀.succ).1 ≤ p <;> omega
  let sw : Equiv.Perm (Fin q) := Equiv.swap ⟨a - p, by omega⟩ ⟨a + 1 - p, by omega⟩
  have hsw : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by dsimp; omega))
  dsimp only [cutTerm]; simp_rw [mul_assoc, ← Finset.mul_sum]
  refine Finset.sum_eq_zero fun σ _ ↦
    mul_eq_zero_of_right _ (sum_perm_swap_mul_eq_zero hsw _ fun τ ↦ ?_)
  refine cutProd_swapIdx (i₀ := i₀) x (Fin.append (f ∘ σ) (g ∘ τ))
    (Fin.append (f ∘ σ) (g ∘ ⇑(τ * sw))) c ⟨le_max_left _ _, ha2⟩ fun idx hidx ↦ ?_
  rw [fin_append_lt _ _ hidx, fin_append_lt _ _ (by dsimp [swapIdx]; split_ifs <;> omega)]
  by_cases hlt : idx < p
  · rw [dite_eq_left hlt, dite_eq_left (by dsimp [swapIdx]; split_ifs <;> omega)]
    exact congrArg (fun k ↦ f (σ k)) (Fin.ext (by dsimp [swapIdx]; split_ifs <;> omega))
  · rw [dite_eq_right hlt, dite_eq_right (by dsimp [swapIdx]; split_ifs <;> omega)]
    refine congrArg (fun k ↦ g (τ k)) (Fin.ext ?_); change (sw ⟨idx - p, _⟩).1 = swapIdx a idx - p
    dsimp [sw, swapIdx]; rw [Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
private lemma card_SL_SR_le {m p q : ℕ} (c : AltCut m p q) (hL : ∀ i : Fin m, segL c i ≤ 1)
    (hR : ∀ i : Fin m, segR c i ≤ 1) :
    let SL := Finset.univ.filter fun i : Fin m ↦ segL c i = 1
    let SR := Finset.univ.filter fun i : Fin m ↦ segR c i = 1
    SL.card = p ∧ SR.card = q ∧ (∀ i ∈ SL, ∀ j ∈ SR, i ≤ j) ∧
      (SL ∩ SR).card ≤ 1 ∧ (SL ∪ SR).card ≤ m := by
  intro SL SR
  have hcL : SL.card = p := by
    rw [← sum_segL_eq c, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by have := hL i; split_ifs <;> omega
  have hcR : SR.card = q := by
    rw [← sum_segR_eq c, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by have := hR i; split_ifs <;> omega
  have hord : ∀ i ∈ SL, ∀ j ∈ SR, i ≤ j := fun i hi j hj ↦ by
    have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hj).2
    dsimp [segL, segR] at *; by_contra hlt; push Not at hlt
    have hle := c.2.1 (Fin.succ_le_castSucc_iff.mpr hlt); simp only [Fin.le_def] at hle; omega
  exact ⟨hcL, hcR, hord, Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ ↦ le_antisymm
    (hord i₁ (Finset.mem_inter.mp h₁).1 i₂ (Finset.mem_inter.mp h₂).2)
    (hord i₂ (Finset.mem_inter.mp h₂).1 i₁ (Finset.mem_inter.mp h₁).2),
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)⟩
private lemma plSig_concatWords_altWord_eq_zero_of_lt {d m p q : ℕ} (hlt : m + 1 < p + q)
    (x : Fin (m + 1) → Pt d) (f : Fin p → Fin d) (g : Fin q → Fin d) :
    plSig (by omega : 1 ≤ m + 1) x (concatWords (altWord d p f) (altWord d q g)).ofShuffle = 0 := by
  rw [plSig_concatWords_altWord]; refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hL : ∀ i, segL c i ≤ 1
  · by_cases hR : ∀ i, segR c i ≤ 1
    · have ⟨hcL, hcR, _, hin, hun⟩ := card_SL_SR_le c hL hR
      have := Finset.card_union_add_card_inter (Finset.univ.filter fun i : Fin m ↦ segL c i = 1)
        (Finset.univ.filter fun i : Fin m ↦ segR c i = 1); omega
    · push Not at hR; obtain ⟨i₀, hi₀⟩ := hR; exact cutTerm_eq_zero_of_two_le_segR x f g hi₀
  · push Not at hL; obtain ⟨i₀, hi₀⟩ := hL; exact cutTerm_eq_zero_of_two_le_segL x f g hi₀

/-- `signedVol3 • signedVol3` lies in `I(PL^3_5)` (L601–603). -/
theorem signedVol3_mul_signedVol3_mem_plIdeal :
    concatWords signedVol3 signedVol3 ∈ plIdeal 3 5 := by
  rw [mem_plIdeal_iff, sigPolyHom_apply]
  refine (sigPolyLin_unique (by decide : 1 ≤ 5) fun x ↦ ?_).symm; rw [map_zero]
  exact (plSig_concatWords_altWord_eq_zero_of_lt (by decide : 4 + 1 < 3 + 3) x id id).symm

/-- `signedVol3 • signedVol3` is antipode-invariant (`∈ timeRevInv 3`, L594–595). -/
theorem signedVol3_mul_signedVol3_mem_timeRevInv :
    concatWords signedVol3 signedVol3 ∈ timeRevInv 3 := by
  rw [mem_timeRevInv_iff]; apply ShuffleTensorWords.ext
  rw [ShuffleTensorWords.ofShuffle_antipode, ofShuffle_concatWords,
    show signedVol3 = altWord 3 3 id from rfl, ofShuffle_altWord, Finset.sum_mul]
  simp only [Finset.mul_sum, Units.smul_def, map_sum, smul_mul_assoc, mul_smul_comm, map_zsmul]
  have hrev : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 3)) = -1 := by decide
  let e := (Equiv.prodComm (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).trans
    (Equiv.prodCongr (Equiv.mulRight Fin.revPerm) (Equiv.mulRight Fin.revPerm))
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']; refine Fintype.sum_equiv e _ _ fun
      ⟨σ, τ⟩ ↦ ?_
  rw [tensorWord_append, tensorWord_def, TensorWords.antipode_of, PiTensorProduct.reindex_tprod,
    show (-1 : ℝ) ^ (3 + 3) = 1 by norm_num, one_smul, smul_smul, smul_smul, tensorWord_append,
    tensorWord_def]
  refine congrArg₂ (· • ·) ?_ (TensorWords.of_tprod_congr ℝ _ fun i ↦ congrArg (coordDual 3) ?_)
  · change (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ) =
      (Equiv.Perm.sign (σ * Fin.revPerm) : ℤ) * (Equiv.Perm.sign (τ * Fin.revPerm) : ℤ)
    simp only [Equiv.Perm.sign_mul, hrev, Units.val_mul, Units.val_neg, Units.val_one]; ring
  · dsimp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      Equiv.prodCongr_apply, Equiv.coe_mulRight, Fin.revPerm_symm, Fin.revPerm_apply]
    fin_cases i <;> rfl

private def deg7Triples : Fin 4 → Fin 3 → Fin 4
  | 0 => ![0, 1, 2] | 1 => ![0, 1, 3] | 2 => ![0, 2, 3] | 3 => ![1, 2, 3]

/-- The 8 degree-7 generators of `I(PL^4_6)` (L673–686). -/
noncomputable def deg7_4d_generators : Fin 8 →
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 4)))
  | 0 => concatWords signedVol4 (altWord 4 3 (deg7Triples 0))
  | 1 => concatWords signedVol4 (altWord 4 3 (deg7Triples 1))
  | 2 => concatWords signedVol4 (altWord 4 3 (deg7Triples 2))
  | 3 => concatWords signedVol4 (altWord 4 3 (deg7Triples 3))
  | 4 => concatWords (altWord 4 3 (deg7Triples 0)) signedVol4
  | 5 => concatWords (altWord 4 3 (deg7Triples 1)) signedVol4
  | 6 => concatWords (altWord 4 3 (deg7Triples 2)) signedVol4
  | 7 => concatWords (altWord 4 3 (deg7Triples 3)) signedVol4

/-- All 8 generators `deg7_4d_generators r` lie in `plIdeal 4 6` (L673–686). -/
theorem deg7_4d_generators_mem_plIdeal (r : Fin 8) : deg7_4d_generators r ∈ plIdeal 4 6 := by
  rw [mem_plIdeal_iff, sigPolyHom_apply]
  refine (sigPolyLin_unique (by decide : 1 ≤ 6) fun x ↦ ?_).symm; rw [map_zero]
  fin_cases r <;> exact (plSig_concatWords_altWord_eq_zero_of_lt (by decide) x _ _).symm

private def splitCutSucc (p' q' : ℕ) : AltCut (p' + 1 + q') (p' + 1) (q' + 1) :=
  ⟨fun j ↦ if j.1 ≤ p' then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩,
    fun a b hab ↦ by simp only [Fin.le_def] at hab ⊢; split_ifs <;> dsimp <;> omega,
    Fin.ext (by simp),
    Fin.ext (by dsimp only; split_ifs with h <;> simp only [Fin.val_last] at h ⊢ <;> omega)⟩
private lemma cutFactor_one {d m p q : ℕ} (x : Fin (m + 1) → Pt d) (v : Fin (p + q) → Fin d)
    (c : AltCut m p q) (k : Fin m) {a : ℕ} (ha : (c.1 k.castSucc).1 = a)
    (hb : (c.1 k.succ).1 = a + 1) (hlt : a < p + q) :
    cutStep x v c k = (x k.succ - x k.castSucc) (v ⟨a, hlt⟩) := by
  have hd : (c.1 k.succ).1 - (c.1 k.castSucc).1 = 1 := by omega
  dsimp only [cutStep]; rw [← Fintype.prod_equiv (finCongr hd).symm (fun r : Fin 1 ↦
    (x k.succ - x k.castSucc) (v ⟨(c.1 k.castSucc).1 + r.1, by omega⟩)) _ (fun _ ↦ rfl),
    Fin.prod_univ_one, hd, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  exact congrArg (fun idx ↦ (x k.succ - x k.castSucc) (v idx)) (Fin.ext (by simp [ha]))
private lemma cutFactor_two {d m p q : ℕ} (x : Fin (m + 1) → Pt d) (v : Fin (p + q) → Fin d)
    (c : AltCut m p q) (k : Fin m) {a : ℕ} (ha : (c.1 k.castSucc).1 = a)
    (hb : (c.1 k.succ).1 = a + 2) (hlt : a + 1 < p + q) :
    cutStep x v c k = (2 : ℝ)⁻¹ * (x k.succ - x k.castSucc) (v ⟨a, by omega⟩) *
      (x k.succ - x k.castSucc) (v ⟨a + 1, hlt⟩) := by
  have hd : (c.1 k.succ).1 - (c.1 k.castSucc).1 = 2 := by omega
  dsimp only [cutStep]; rw [← Fintype.prod_equiv (finCongr hd).symm (fun r : Fin 2 ↦
    (x k.succ - x k.castSucc) (v ⟨(c.1 k.castSucc).1 + r.1, by omega⟩)) _ (fun _ ↦ rfl),
    Fin.prod_univ_two, hd, show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat, mul_assoc]
  congr 1; refine congrArg₂ (· * ·) ?_ ?_ <;>
    exact congrArg (fun idx ↦ (x k.succ - x k.castSucc) (v idx)) (Fin.ext (by simp [ha]))
private lemma plSig_concatWords_altWord_splitCutSucc {d p' q' : ℕ}
    (x : Fin ((p' + 1) + (q' + 1)) → Pt d) (f : Fin (p' + 1) → Fin d) (g : Fin (q' + 1) → Fin d) :
    plSig (by omega : 1 ≤ (p' + 1) + (q' + 1)) x
        (concatWords (altWord d (p' + 1) f) (altWord d (q' + 1) g)).ofShuffle =
      cutTerm x f g (splitCutSucc p' q') := by
  rw [plSig_concatWords_altWord]
  refine Finset.sum_eq_single (splitCutSucc p' q') ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
  intro c _ hc; by_cases hL : ∀ i, segL c i ≤ 1
  · by_cases hR : ∀ i, segR c i ≤ 1
    · exfalso; apply hc; obtain ⟨hcL, hcR, hord, hin, hun⟩ := card_SL_SR_le c hL hR
      let SL := Finset.univ.filter fun i : Fin (p' + 1 + q') ↦ segL c i = 1
      let SR := Finset.univ.filter fun i : Fin (p' + 1 + q') ↦ segR c i = 1
      change SL.card = p' + 1 at hcL; change SR.card = q' + 1 at hcR
      change (SL ∩ SR).card ≤ 1 at hin; change (SL ∪ SR).card ≤ p' + 1 + q' at hun
      have hsum := Finset.card_union_add_card_inter SL SR
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by omega : (SL ∩ SR).card = 1)
      have hi₀m := Finset.mem_inter.mp (hi₀ ▸ Finset.mem_singleton_self i₀)
      have hSL_sub : SL ⊆ Finset.Iic i₀ := fun i hi ↦ Finset.mem_Iic.mpr (hord i hi i₀ hi₀m.2)
      have hSR_sub : SR ⊆ Finset.Ici i₀ := fun j hj ↦ Finset.mem_Ici.mpr (hord i₀ hi₀m.1 j hj)
      have hle1 := (Finset.card_le_card hSL_sub).trans_eq (Fin.card_Iic i₀)
      have hle2 := (Finset.card_le_card hSR_sub).trans_eq (Fin.card_Ici i₀)
      have hi₀_val : i₀.1 = p' := by omega
      have heqL := Finset.eq_of_subset_of_card_le hSL_sub (by rw [Fin.card_Iic, hcL, hi₀_val])
      have heqR := Finset.eq_of_subset_of_card_le hSR_sub
        (by rw [Fin.card_Ici, hcR, hi₀_val]; omega)
      have hsL (i : Fin (p' + 1 + q')) : segL c i = if i.1 ≤ p' then 1 else 0 := by
        have hm : i ∈ SL ↔ i.1 ≤ p' := by rw [heqL, Finset.mem_Iic, Fin.le_def, hi₀_val]
        have := hL i; split_ifs with h
        · exact (Finset.mem_filter.mp (hm.mpr h)).2
        · by_contra; exact h (hm.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
      have hsR (i : Fin (p' + 1 + q')) : segR c i = if p' ≤ i.1 then 1 else 0 := by
        have hm : i ∈ SR ↔ p' ≤ i.1 := by rw [heqR, Finset.mem_Ici, Fin.le_def, hi₀_val]
        have := hR i; split_ifs with h
        · exact (Finset.mem_filter.mp (hm.mpr h)).2
        · by_contra; exact h (hm.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
      ext j; induction j using Fin.induction with
      | zero => simp [c.2.2.1, splitCutSucc]
      | succ k ih =>
        have hk := c.2.1 (Fin.castSucc_le_succ k); simp only [Fin.le_def] at hk
        rw [Nat.eq_add_of_sub_eq hk (show (c.1 k.succ).1 - (c.1 k.castSucc).1 = segL c k + segR c k
          by dsimp [segL, segR]; omega), ih, hsL, hsR]
        dsimp [splitCutSucc]
        rcases lt_trichotomy k.1 p' with h | h | h <;> split_ifs <;> dsimp <;> omega
    · push Not at hR; obtain ⟨i₀, hi₀⟩ := hR; exact cutTerm_eq_zero_of_two_le_segR _ f g hi₀
  · push Not at hL; obtain ⟨i₀, hi₀⟩ := hL; exact cutTerm_eq_zero_of_two_le_segL _ f g hi₀
private lemma plSig_concatWords_altWord_eq_det_succ {d p' q' : ℕ}
    (x : Fin ((p' + 1) + (q' + 1)) → Pt d) (f : Fin (p' + 1) → Fin d) (g : Fin (q' + 1) → Fin d) :
    plSig (by omega : 1 ≤ (p' + 1) + (q' + 1)) x
        (concatWords (altWord d (p' + 1) f) (altWord d (q' + 1) g)).ofShuffle =
      (2 : ℝ)⁻¹ * (Matrix.of fun i j : Fin (p' + 1) ↦
          (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) (f j)).det *
        (Matrix.of fun i j : Fin (q' + 1) ↦
          (x ⟨p' + i.1 + 1, by omega⟩ - x ⟨p' + i.1, by omega⟩) (g j)).det := by
  have hprod_split (σ : Equiv.Perm (Fin (p' + 1))) (τ : Equiv.Perm (Fin (q' + 1))) :
      (∏ i : Fin (p' + 1 + q'),
        cutStep x (Fin.append (f ∘ σ) (g ∘ τ)) (splitCutSucc p' q') i) = (2 : ℝ)⁻¹ *
        (∏ i : Fin (p' + 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) (f (σ i))) *
        (∏ j : Fin (q' + 1), (x ⟨p' + j.1 + 1, by omega⟩ - x ⟨p' + j.1, by omega⟩) (g (τ j))) := by
    let F := Fin.append (f ∘ σ) (g ∘ τ); let c := splitCutSucc p' q'
    change (∏ i : Fin (p' + 1 + q'), cutStep x F c i) = _
    rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
    have hL : (∏ i : Fin p', cutStep x F c (Fin.castAdd q' i.castSucc)) =
        ∏ i : Fin p', (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) (f (σ i.castSucc)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [cutFactor_one x _ c _ (by simp [c, splitCutSucc, show i.1 ≤ p' by omega])
            (by simp [c, splitCutSucc, show i.1 + 1 ≤ p' by omega])
            (by omega : i.1 < p' + 1 + (q' + 1))]
        dsimp only [F]
        rw [fin_append_lt, dite_eq_left (by omega : i.1 < p' + 1)]; rfl
    have hM : cutStep x F c (Fin.castAdd q' (Fin.last p')) = (2 : ℝ)⁻¹ *
        (x ⟨p' + 1, by omega⟩ - x ⟨p', by omega⟩) (f (σ (Fin.last p'))) *
        (x ⟨p' + 1, by omega⟩ - x ⟨p', by omega⟩) (g (τ 0)) := by
      rw [cutFactor_two x _ c _ (by simp [c, splitCutSucc])
          (by simp [c, splitCutSucc, show ¬ p' + 1 ≤ p' by omega])
          (by omega : p' + 1 < p' + 1 + (q' + 1))]
      dsimp only [F]
      rw [fin_append_lt, fin_append_lt,
        dite_eq_left (by omega : p' < p' + 1), dite_eq_right (by omega : ¬ p' + 1 < p' + 1),
        show (Fin.castAdd q' (Fin.last p')).castSucc = ⟨p', by omega⟩ from Fin.ext (by simp),
        show (Fin.castAdd q' (Fin.last p')).succ = ⟨p' + 1, by omega⟩ from Fin.ext (by simp)]
      congr 1; exact congrArg (fun a ↦ (x ⟨p' + 1, by omega⟩ - x ⟨p', by omega⟩) (g (τ a)))
        (Fin.ext (by simp))
    have hT : (∏ j : Fin q', cutStep x F c (Fin.natAdd (p' + 1) j)) = ∏ j : Fin q',
        (x ⟨p' + j.succ.1 + 1, by omega⟩ - x ⟨p' + j.succ.1, by omega⟩) (g (τ j.succ)) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [cutFactor_one x _ c _
            (by dsimp [c, splitCutSucc]; rw [ite_eq_right (by simp; omega)]; simp; omega)
            (by dsimp [c, splitCutSucc]; rw [ite_eq_right (by simp; omega)]; simp; omega)
            (by omega : p' + j.1 + 2 < p' + 1 + (q' + 1))]
        dsimp only [F]
        rw [fin_append_lt, dite_eq_right (by omega : ¬ p' + j.1 + 2 < p' + 1),
          show (Fin.natAdd (p' + 1) j).castSucc = ⟨p' + j.succ.1, by omega⟩ from
            Fin.ext (by simp; omega),
          show (Fin.natAdd (p' + 1) j).succ = ⟨p' + j.succ.1 + 1, by omega⟩ from
            Fin.ext (by simp; omega)]
        exact congrArg (fun a ↦ (x ⟨p' + j.succ.1 + 1, by omega⟩ -
          x ⟨p' + j.succ.1, by omega⟩) (g (τ a))) (Fin.ext (by dsimp; omega))
    rw [hL, hM, hT]; conv_rhs => arg 1; arg 2; rw [Fin.prod_univ_castSucc]
    conv_rhs => arg 2; rw [Fin.prod_univ_succ]
    simp only [Fin.val_last, Fin.val_castSucc, Fin.val_zero, add_zero]; ring
  have hcut : cutTerm x f g (splitCutSucc p' q') = ∑ σ : Equiv.Perm (Fin (p' + 1)),
      ∑ τ : Equiv.Perm (Fin (q' + 1)), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        ((2 : ℝ)⁻¹ * (∏ i : Fin (p' + 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) (f (σ i))) *
          (∏ j : Fin (q' + 1), (x ⟨p' + j.1 + 1, by omega⟩ - x ⟨p' + j.1, by omega⟩) (g (τ j)))) :=
    Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ congrArg _ (hprod_split σ τ)
  have hdet {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
      (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ i, M i (σ i)) = M.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']; simp
  rw [plSig_concatWords_altWord_splitCutSucc, hcut,
    ← hdet (Matrix.of fun i j : Fin (p' + 1) ↦ (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) (f j)),
    ← hdet (Matrix.of fun i j : Fin (q' + 1) ↦
      (x ⟨p' + i.1 + 1, by omega⟩ - x ⟨p' + i.1, by omega⟩) (g j)), mul_assoc]
  conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
    simp only [Matrix.of_apply]; ring
private noncomputable def loop6OfInc (inc : Fin 5 → Pt 4) : Fin 6 → Pt 4
  | 0 => 0 | 1 => inc 0 | 2 => inc 0 + inc 1 | 3 => inc 0 + inc 1 + inc 2
  | 4 => inc 0 + inc 1 + inc 2 + inc 3 | 5 => inc 0 + inc 1 + inc 2 + inc 3 + inc 4
private noncomputable def closeInc (inc : Fin 5 → Pt 4) (i : Fin 6) : Pt 4 :=
  if h : i.1 < 5 then inc ⟨i.1, h⟩ else -(inc 0 + inc 1 + inc 2 + inc 3 + inc 4)
private lemma snoc_loop6OfInc (inc : Fin 5 → Pt 4) (i : Fin 6) :
    (Fin.snoc (loop6OfInc inc) (loop6OfInc inc 0) : Fin 7 → _) ⟨i.1 + 1, by omega⟩ -
      (Fin.snoc (loop6OfInc inc) (loop6OfInc inc 0) : Fin 7 → _) ⟨i.1, by omega⟩ =
      closeInc inc i := by
  rcases i with ⟨k, hk⟩
  rw [show (⟨k, by omega⟩ : Fin 7) = (⟨k, hk⟩ : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
  by_cases h5 : k < 5
  · rw [show (⟨k + 1, by omega⟩ : Fin 7) = (⟨k + 1, by omega⟩ : Fin 6).castSucc from rfl,
      Fin.snoc_castSucc]; interval_cases k <;> simp [loop6OfInc, closeInc]
  · obtain rfl : k = 5 := by omega
    rw [show (⟨5 + 1, by omega⟩ : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last]
    ext j; simp [loop6OfInc, closeInc]

/-- No nonzero linear combination of the 8 degree-7 generators lies in `loopClosureInv 4` (L688). -/
theorem deg7_4d_no_nonzero_comb_mem_loopClosureInv (c : Fin 8 → ℝ)
    (hc : (∑ r : Fin 8, c r • deg7_4d_generators r) ∈ loopClosureInv 4) : c = 0 := by
  let e : Fin 4 → Pt 4 := fun k ↦ EuclideanSpace.single k 1
  let paths : Fin 8 → Fin 5 → Pt 4
    | 0 => ![e 0, e 1, e 2, e 3, e 2] | 1 => ![e 0, e 2, e 1, e 3, e 1]
    | 2 => ![e 0, e 3, e 1, e 2, e 1] | 3 => ![e 0, e 1, e 2, e 3 + e 0, e 2]
    | 4 => ![e 0, e 1, e 2, e 0, e 3] | 5 => ![e 0, e 1, e 3, e 0, e 2]
    | 6 => ![e 0, e 2, e 3, e 0, e 1] | 7 => ![e 1, e 2, e 3, e 1, e 0]
  have hid : ∑ r : Fin 8, c r • deg7_4d_generators r ∈ plIdeal 4 6 :=
    (plIdeal 4 6).sum_mem fun r _ ↦ by
      rw [Algebra.smul_def]
      exact (plIdeal 4 6).mul_mem_left _ (deg7_4d_generators_mem_plIdeal r)
  have hrow (p : Fin 8) : (∑ r : Fin 8, c r * plSig (by decide : 1 ≤ 7)
      (Fin.snoc (loop6OfInc (paths p)) (loop6OfInc (paths p) 0))
      (deg7_4d_generators r).ofShuffle) = 0 := by
    have hloop := ((mem_loopClosureInv_iff 4 _).mp hc 6 (by decide) (loop6OfInc (paths p))).1
    have hpl : plSig (by decide : 1 ≤ 6) (loop6OfInc (paths p))
        (∑ r : Fin 8, c r • deg7_4d_generators r).ofShuffle = 0 := by
      rw [← aeval_sigPolyHom (by decide : 1 ≤ 6) (loop6OfInc (paths p)),
        (mem_plIdeal_iff 4 6 _).mp hid, map_zero]
    rw [show (⟨0, (by decide : 1 ≤ 6)⟩ : Fin 6) = 0 from rfl, hpl, plSig_def] at hloop
    change polygonalSignature _ ((ShuffleTensorWords.toShuffle ℝ _).symm
      (∑ r : Fin 8, c r • deg7_4d_generators r)) = 0 at hloop
    simpa only [map_sum, map_smul, smul_eq_mul, ShuffleTensorWords.toShuffle_symm_apply,
      plSig_def] using hloop
  have hv43 (inc : Fin 5 → Pt 4) (a : Fin 3 → Fin 4) : plSig (by decide : 1 ≤ 7) (Fin.snoc
      (loop6OfInc inc) (loop6OfInc inc 0)) (signedVol4.ofShuffle * (altWord 4 3 a).ofShuffle) =
      (2 : ℝ)⁻¹ * (Matrix.of fun i j : Fin 4 ↦ closeInc inc ⟨i.1, by omega⟩ j).det *
        (Matrix.of fun i j : Fin 3 ↦ closeInc inc ⟨3 + i.1, by omega⟩ (a j)).det := by
    rw [← ofShuffle_concatWords, show signedVol4 = altWord 4 4 id from rfl,
      plSig_concatWords_altWord_eq_det_succ (p' := 3) (q' := 2)]
    congr 2 <;> congr 1 <;> ext i j
    · exact congrArg (fun v ↦ v j) (snoc_loop6OfInc inc ⟨i.1, by omega⟩)
    · exact congrArg (fun v ↦ v (a j)) (snoc_loop6OfInc inc ⟨3 + i.1, by omega⟩)
  have hv34 (inc : Fin 5 → Pt 4) (a : Fin 3 → Fin 4) : plSig (by decide : 1 ≤ 7) (Fin.snoc
      (loop6OfInc inc) (loop6OfInc inc 0)) ((altWord 4 3 a).ofShuffle * signedVol4.ofShuffle) =
      (2 : ℝ)⁻¹ * (Matrix.of fun i j : Fin 3 ↦ closeInc inc ⟨i.1, by omega⟩ (a j)).det *
        (Matrix.of fun i j : Fin 4 ↦ closeInc inc ⟨2 + i.1, by omega⟩ j).det := by
    rw [← ofShuffle_concatWords, show signedVol4 = altWord 4 4 id from rfl,
      plSig_concatWords_altWord_eq_det_succ (p' := 2) (q' := 3)]
    congr 2 <;> congr 1 <;> ext i j
    · exact congrArg (fun v ↦ v (a j)) (snoc_loop6OfInc inc ⟨i.1, by omega⟩)
    · exact congrArg (fun v ↦ v j) (snoc_loop6OfInc inc ⟨2 + i.1, by omega⟩)
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
  have h4 := hrow 4; have h5 := hrow 5; have h6 := hrow 6; have h7 := hrow 7
  rw [Fin.sum_univ_eight] at h0 h1 h2 h3 h4 h5 h6 h7
  dsimp only [deg7_4d_generators, deg7Triples] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [ofShuffle_concatWords, hv43, hv34] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Matrix.det_fin_four, Matrix.det_fin_three, paths, closeInc, e, Matrix.of_apply]
    at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7; ext r; fin_cases r <;> dsimp <;> linarith

end ExplicitExamples

/-! ### 5. Orthogonal Reynolds projection `orthogonalReynolds` -/

section OrthogonalReynolds

open MvPolynomial (aeval C X)
open MeasureTheory (Integrable integrable_finsetSum integral_const integral_finsetSum
  integral_mul_const integral_mul_right_eq_self probReal_univ)

private lemma mvp_eq_of_aeval_points {d n : ℕ} {P Q : MvPolynomial (Fin n × Fin d) ℝ}
    (h : ∀ x : Fin n → Pt d, aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) P =
      aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) Q) : P = Q :=
  MvPolynomial.funext fun z ↦ by
    simpa only [MvPolynomial.aeval_eq_eval] using h fun i ↦ WithLp.toLp 2 (fun j ↦ z (i, j))
private lemma continuous_orth_entry (d : ℕ) (i j : Fin d) :
    Continuous fun A : Pt d ≃ₗᵢ[ℝ] Pt d ↦ A (EuclideanSpace.single i 1) j :=
  (PiLp.continuous_apply 2 _ j).comp
    (Convex.continuous_linearIsometryEquiv_apply_prod.comp (continuous_id.prodMk continuous_const))
private lemma pt_expand {d : ℕ} (z : Pt d) :
    z = ∑ r : Fin d, z r • EuclideanSpace.single r (1 : ℝ) := by
  ext j; simp [PiLp.ofLp_single, Pi.single_apply]

/-- Action of `A ∈ O_d` on `MvPolynomial (Fin n × Fin d) ℝ`, sending `x_i ↦ A x_i` (L708). -/
noncomputable def orthPolyAct (d n : ℕ)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MvPolynomial (Fin n × Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin n × Fin d) ℝ :=
  aeval fun p : Fin n × Fin d ↦ ∑ r : Fin d, C (A (EuclideanSpace.single r 1) p.2) * X (p.1, r)

/-- Evaluating `orthPolyAct d n A P` at `x` equals evaluating `P` at `i ↦ A (x i)`. -/
@[simp] theorem aeval_orthPolyAct (d n : ℕ)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (P : MvPolynomial (Fin n × Fin d) ℝ) :
    MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) (orthPolyAct d n A P) =
      MvPolynomial.aeval (fun p : Fin n × Fin d ↦ (A (x p.1)) p.2) P := by
  rw [orthPolyAct, ← AlgHom.comp_apply]; congr 1; refine MvPolynomial.algHom_ext fun p ↦ ?_
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  conv_rhs => rw [pt_expand (x p.1), map_sum]; simp [map_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contravariant/associative composition law for `orthPolyAct` in `O_d`. -/
theorem orthPolyAct_mul (d n : ℕ)
    (A B : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : MvPolynomial (Fin n × Fin d) ℝ) :
    orthPolyAct d n B (orthPolyAct d n A P) = orthPolyAct d n (A * B) P :=
  mvp_eq_of_aeval_points fun x ↦ by
    rw [aeval_orthPolyAct d n B x, aeval_orthPolyAct d n A (fun i ↦ B (x i)),
      aeval_orthPolyAct d n (A * B) x]
    simp_rw [LinearIsometryEquiv.coe_mul, Function.comp_apply]

private lemma totalDegree_orthPolyAct_le (d n : ℕ) (A : Pt d ≃ₗᵢ[ℝ] Pt d)
    (P : MvPolynomial (Fin n × Fin d) ℝ) : (orthPolyAct d n A P).totalDegree ≤ P.totalDegree := by
  have hX (a : Fin n × Fin d) : (orthPolyAct d n A (X a)).totalDegree ≤ 1 := by
    simp only [orthPolyAct, MvPolynomial.aeval_X]
    exact MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, map_finsuppProd]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans
    (MvPolynomial.le_totalDegree hm))
  dsimp only; rw [map_pow]; exact (MvPolynomial.totalDegree_pow _ _).trans
    (by simpa only [mul_one] using Nat.mul_le_mul_left (m a) (hX a))
private lemma continuous_orthPolyAct_coeff (d n : ℕ) (P : MvPolynomial (Fin n × Fin d) ℝ)
    (m : Fin n × Fin d →₀ ℕ) :
    Continuous (fun A : Pt d ≃ₗᵢ[ℝ] Pt d ↦ (orthPolyAct d n A P).coeff m) := by
  induction P using MvPolynomial.induction_on generalizing m with
  | C _ => simp [continuous_const]
  | add _ _ hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add]; exact (hp m).add (hq m)
  | mul_X _ a hp =>
    simp only [map_mul, MvPolynomial.coeff_mul]
    refine continuous_finsetSum _ fun x _ ↦ (hp x.1).mul ?_
    simp only [orthPolyAct, MvPolynomial.aeval_X, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    exact continuous_finsetSum _ fun r _ ↦ (continuous_orth_entry d r a.2).mul continuous_const
private noncomputable def boundedDegMonomials (d n D : ℕ) : Finset (Fin n × Fin d →₀ ℕ) :=
  (Finset.univ : Finset (Fin n × Fin d → Fin (D + 1))).image
    fun f ↦ Finsupp.equivFunOnFinite.symm fun q ↦ (f q).1
private lemma mem_boundedDegMonomials {d n D : ℕ} {m : Fin n × Fin d →₀ ℕ}
    (hm : m.sum (fun _ e ↦ e) ≤ D) : m ∈ boundedDegMonomials d n D := by
  refine Finset.mem_image.mpr ⟨fun q ↦ ⟨m q, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, by ext; simp⟩
  have hle := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hm; exact hle.trans hm

/-- Orthogonal Reynolds operator `R(p) = ∫_{O_d} p(A x₁, ..., A xₙ) dμ(A)` (L708–711). -/
noncomputable def orthogonalReynolds (d n : ℕ) (P : MvPolynomial (Fin n × Fin d) ℝ) :
    MvPolynomial (Fin n × Fin d) ℝ :=
  ∑ m ∈ boundedDegMonomials d n P.totalDegree, MvPolynomial.monomial m
    (∫ A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (orthPolyAct d n A P).coeff m ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)))

/-- Monomial coefficients of `orthogonalReynolds d n P` are Haar averages over `O_d`. -/
theorem coeff_orthogonalReynolds (d n : ℕ) (P : MvPolynomial (Fin n × Fin d) ℝ)
    (m : Fin n × Fin d →₀ ℕ) : (orthogonalReynolds d n P).coeff m =
      ∫ A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (orthPolyAct d n A P).coeff m ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) := by
  simp only [orthogonalReynolds, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finset.sum_ite_eq']
  split_ifs with hm; · rfl
  · have hzero (A : Pt d ≃ₗᵢ[ℝ] Pt d) : (orthPolyAct d n A P).coeff m = 0 := by
      by_contra hne; exact hm (mem_boundedDegMonomials ((MvPolynomial.le_totalDegree
        (MvPolynomial.mem_support_iff.mpr hne)).trans (totalDegree_orthPolyAct_le d n A P)))
    simp [hzero]

/-- Evaluating `orthogonalReynolds d n P` at `x` equals the Haar integral of `P(A x)`. -/
@[simp] theorem aeval_orthogonalReynolds (d n : ℕ) (P : MvPolynomial (Fin n × Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) (orthogonalReynolds d n P) =
      ∫ A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        MvPolynomial.aeval (fun p : Fin n × Fin d ↦ (A (x p.1)) p.2) P
          ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) := by
  have hint (m : Fin n × Fin d →₀ ℕ) : Integrable (fun A ↦ (orthPolyAct d n A P).coeff m *
      ∏ q, (x q.1 q.2) ^ m q) (Convex.orthogonalHaarMeasure (Pt d)) :=
    ((continuous_orthPolyAct_coeff d n P m).mul continuous_const).integrable_of_compactSpace
  simp only [orthogonalReynolds, map_sum, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
    RingHom.id_apply, Finsupp.prod_pow, ← integral_mul_const]
  rw [← integral_finsetSum _ fun m _ ↦ hint m]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
  dsimp only; rw [← aeval_orthPolyAct d n A x P]
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff (orthPolyAct d n A P), map_sum]
  simp only [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    Finsupp.prod_pow]
  exact (Finset.sum_subset (fun m hm ↦ mem_boundedDegMonomials ((MvPolynomial.le_totalDegree
    hm).trans (totalDegree_orthPolyAct_le d n A P))) fun m _ hm ↦ by
      simp [MvPolynomial.notMem_support_iff.mp hm]).symm

/-- `orthogonalReynolds d n P` is invariant under every `A ∈ O_d`. -/
theorem orthPolyAct_orthogonalReynolds (d n : ℕ)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : MvPolynomial (Fin n × Fin d) ℝ) :
    orthPolyAct d n A (orthogonalReynolds d n P) = orthogonalReynolds d n P :=
  mvp_eq_of_aeval_points fun x ↦ by
    rw [aeval_orthPolyAct d n A x, aeval_orthogonalReynolds d n P (fun i ↦ A (x i)),
      aeval_orthogonalReynolds d n P x, show (fun B : Pt d ≃ₗᵢ[ℝ] Pt d ↦ aeval (fun p : Fin n ×
        Fin d ↦ (B (A (x p.1))) p.2) P) = fun B ↦ aeval (fun p : Fin n × Fin d ↦ ((B * A)
          (x p.1)) p.2) P from funext fun B ↦ by simp_rw [LinearIsometryEquiv.coe_mul]; rfl]
    exact integral_mul_right_eq_self (μ := Convex.orthogonalHaarMeasure (Pt d))
      (fun B ↦ aeval (fun p : Fin n × Fin d ↦ (B (x p.1)) p.2) P) A

/-- `orthogonalReynolds d n P = P` iff `P` is `O_d`-invariant. -/
theorem orthogonalReynolds_eq_self_iff (d n : ℕ) (P : MvPolynomial (Fin n × Fin d) ℝ) :
    orthogonalReynolds d n P = P ↔
      ∀ A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), orthPolyAct d n A P = P := by
  refine ⟨fun h A ↦ by rw [← h, orthPolyAct_orthogonalReynolds],
    fun h ↦ mvp_eq_of_aeval_points fun x ↦ ?_⟩
  have hconst (A : Pt d ≃ₗᵢ[ℝ] Pt d) : aeval (fun p : Fin n × Fin d ↦ (A (x p.1)) p.2) P =
      aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) P := by rw [← aeval_orthPolyAct, h A]
  simp only [aeval_orthogonalReynolds, hconst, integral_const, probReal_univ, one_smul]

/-- `orthogonalReynolds d n` is idempotent. -/
theorem orthogonalReynolds_idem (d n : ℕ) (P : MvPolynomial (Fin n × Fin d) ℝ) :
    orthogonalReynolds d n (orthogonalReynolds d n P) = orthogonalReynolds d n P :=
  (orthogonalReynolds_eq_self_iff d n _).mpr fun A ↦ orthPolyAct_orthogonalReynolds d n A P

/-- `orthogonalReynolds d n` preserves `sigPolyRing d n` (L710). -/
theorem orthogonalReynolds_mem_sigPolyRing (d n : ℕ) {P : MvPolynomial (Fin n × Fin d) ℝ}
    (hP : P ∈ sigPolyRing d n) : orthogonalReynolds d n P ∈ sigPolyRing d n := by
  obtain ⟨w, rfl⟩ := (mem_sigPolyRing_iff d n P).mp hP; classical
  let μ := Convex.orthogonalHaarMeasure (Pt d); rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (mem_sigPolyRing_iff d 0 _).mpr ⟨w, ?_⟩; ext m; rw [coeff_orthogonalReynolds]
    have hc (A : Pt d ≃ₗᵢ[ℝ] Pt d) : orthPolyAct d 0 A (sigPolyHom d 0 w) = sigPolyHom d 0 w := by
      rw [sigPolyHom_apply, sigPolyLin_zero, orthPolyAct, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
    simp_rw [hc, integral_const, probReal_univ, one_smul]
  · let coeff (A : Pt d ≃ₗᵢ[ℝ] Pt d) (k : ℕ) (u v : Fin k → Fin d) : ℝ :=
      (wordBasis d k).repr (w.ofShuffle k) u * ∏ r : Fin k, A (EuclideanSpace.single (v r) 1) (u r)
    let wAvg : STW d := ∑ k ∈ w.ofShuffle.support, ∑ u : Fin k → Fin d, ∑ v : Fin k → Fin d,
      (∫ A, coeff A k u v ∂μ) • shuffleWord d v
    refine (mem_sigPolyRing_iff d n _).mpr ⟨wAvg, mvp_eq_of_aeval_points fun x ↦ ?_⟩
    rw [aeval_orthogonalReynolds]; obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hn
    let evalV {k : ℕ} (v : Fin k → Fin d) : ℝ :=
      aeval (fun p : Fin (m' + 1) × Fin d ↦ x p.1 p.2) (sigPolyHom d (m' + 1) (shuffleWord d v))
    have hact (A : Pt d ≃ₗᵢ[ℝ] Pt d) : aeval (fun p : Fin (m' + 1) × Fin d ↦ (A (x p.1)) p.2)
        (sigPolyHom d (m' + 1) w) = ∑ k ∈ w.ofShuffle.support, ∑ u : Fin k → Fin d,
          ∑ v : Fin k → Fin d, coeff A k u v * evalV v := by
      rw [aeval_sigPolyHom (by omega : 1 ≤ m' + 1) (fun i ↦ A (x i)) w,
        plSig_eq_polygonalSignature (fun i ↦ A (x i)),
        show (fun i ↦ A (x i)) = ⇑(A : Pt d →L[ℝ] Pt d) ∘ x from rfl,
        PathSignature.polygonalSignature_comp_continuousLinearMap]
      have hmap : TensorWords.map (ContinuousLinearMap.lcomp ℝ (A : Pt d →L[ℝ] Pt d)) w.ofShuffle =
          ∑ k ∈ w.ofShuffle.support, ∑ u : Fin k → Fin d, ∑ v : Fin k → Fin d,
            coeff A k u v • tensorWord d v := by
        conv_lhs => rw [← DirectSum.sum_support_of w.ofShuffle, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hof (z : TensorPower ℝ k (Dual d)) : DirectSum.of (fun n ↦ TensorPower ℝ n _) k z =
            TensorWords.of ℝ _ k z := by rw [TensorWords.of_def, DirectSum.lof_eq_of]
        conv_lhs => rw [← (wordBasis d k).sum_repr (w.ofShuffle k)]
        simp_rw [map_sum, DirectSum.of_smul, hof, map_smul, wordBasis_apply,
          TensorWords.map_of_tprod]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hψ (r : Fin k) :
            ContinuousLinearMap.lcomp ℝ (A : Pt d →L[ℝ] Pt d) (coordDual d (u r)) =
            ∑ j : Fin d, A (EuclideanSpace.single j 1) (u r) • coordDual d j := by
          ext z; simp only [ContinuousLinearMap.lcomp_apply, coordDual_apply, sum_apply, smul_apply,
            smul_eq_mul]
          conv_lhs => rw [pt_expand z, map_sum]; simp only [map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [ContinuousLinearMap.comp_apply, coordDual_apply, mul_comm]; simp
        simp_rw [hψ, (PiTensorProduct.tprod ℝ).map_sum, (PiTensorProduct.tprod ℝ).map_smul_univ,
          map_sum, map_smul, Finset.smul_sum, smul_smul, ← tensorWord_def]; rfl
      rw [hmap, ← plSig_eq_polygonalSignature]; simp_rw [plSig_eq_polygonalSignature, map_sum,
        map_smul, smul_eq_mul, ← plSig_eq_polygonalSignature, ← ofShuffle_shuffleWord,
        ← aeval_sigPolyHom (by omega : 1 ≤ m' + 1) x]; rfl
    have hc_int (k : ℕ) (u v : Fin k → Fin d) : Integrable (fun A ↦ coeff A k u v * evalV v) μ :=
      ((continuous_const.mul (continuous_finsetProd _ fun r _ ↦
        continuous_orth_entry d (v r) (u r))).mul continuous_const).integrable_of_compactSpace
    simp_rw [hact]; rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun u _ ↦
      integrable_finsetSum _ fun v _ ↦ hc_int k u v]
    simp_rw [integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hc_int _ u v,
      integral_finsetSum _ fun v _ ↦ hc_int _ _ v, integral_mul_const]
    dsimp only [wAvg]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ rfl

end OrthogonalReynolds

end Papers.arxiv_2412_11283
