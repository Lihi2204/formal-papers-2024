module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v2,
   https://arxiv.org/abs/2412.11283v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.LowDimErrata
public import Papers.arxiv_2412_11283.VolumeInvariants
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.FiniteType

import PaperLib.RingTheory.Jacobian.AlgebraicIndependenceExt
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Measure
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Formal Counterexamples to Source-Paper Errata (`README.md#formalization-notes` §§1–6)

Genuine-carrier counterexamples and witnesses documenting mathematical errata §§1–6 of
Felix Lotter and Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals*
(`arXiv:2412.11283v2`, Le Matematiche 80(1), 2025, 365–385); §§7–11 live in
`Papers/arxiv_2412_11283/LowDimErrata.lean` (re-exported here).

## Main declarations

- `pathVolEquiv_same_vol_four_false_twoD`, `conjOnlyVolForDPlusTwo_two_false`: disproof of
  `conj:only vol for d+2` (`L509–513`) and its conditional consequence (`L697`) at `d = 2`.
- `macaulay2_w1_w2_errata`: refutation of the Macaulay2 example at `L516–556` (`m2W1`, `m2W2` are
  not in `Inv^3_4` and `sigPolyHom 3 4 m2W_i ≠ m2H_i`, though `m2H1`, `m2H2` are `A₄`-invariants).
- `proof_step_vol_prime_not_strict`: disproof of the strict triangulation inequality at `L484`.
- `not_prop_eq_rel_on_pwl_one`, `not_prop_eq_rel_on_pwl_odd_ge`: failure of
  `prop:eq rel on pwl` (`L463–469`) for `d = 1, n ≥ 4` and odd `d ≥ 3` with `Odd ((d + 1) / 2)`.
- `not_inline_corollary_L492`: failure of the unquantified corollary (`L492–494`) at `d = 5, n = 8`.

## Source correspondence

Tests claims from `lotter-preiss.tex` lines 463–556 and 697
(Sections 3–5), matching `README.md#formalization-notes` §§1–6.

## Formalization Notes

Each theorem in this file proves a genuine counterexample to the corresponding claim in
`arXiv:2412.11283v2`, matching `README.md#formalization-notes` §§1–6.
-/

public section

namespace Papers.arxiv_2412_11283

open scoped BigOperators DirectSum Convex TensorProduct
open TauCeti (ShuffleTensorWords TensorWords)
open PathSignature (polygonalSignature pathSignature_polygonalPath_apply_eq_sum)

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Dual (d : ℕ) := StrongDual ℝ (Pt d)
private abbrev TW (d : ℕ) := TensorWords ℝ (Dual d)
private abbrev STW (d : ℕ) := ShuffleTensorWords ℝ (Dual d)

private lemma plSig_zero {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → Pt d) :
    plSig hn x 0 = 0 := by rw [plSig_def, map_zero]
private lemma plSig_add {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → Pt d) (u v : TW d) :
    plSig hn x (u + v) = plSig hn x u + plSig hn x v := by simp only [plSig_def, map_add]
private lemma plSig_sub {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → Pt d) (u v : TW d) :
    plSig hn x (u - v) = plSig hn x u - plSig hn x v := by simp only [plSig_def, map_sub]
private lemma plSig_smul {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → Pt d) (r : ℝ) (u : TW d) :
    plSig hn x (r • u) = r * plSig hn x u := by simp only [plSig_def, map_smul, smul_eq_mul]

/-! ### 1. Integer-scaled four-point signature evaluator -/

section FourPointEval

private noncomputable def toPtZ {d n : ℕ} (xZ : Fin n → Fin d → ℤ) : Fin n → Pt d :=
  fun i ↦ WithLp.toLp 2 fun j ↦ (xZ i j : ℝ)

private def sumCuts4 (k : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  ((List.range (k + 1)).map fun a ↦
    ((List.range (k + 1 - a)).map fun d ↦ f a (a + d)).sum).sum

private def evalWord4Z {d : ℕ} (xZ : Fin 4 → Fin d → ℤ) (k : ℕ) (u : Fin k → Fin d) : ℤ :=
  sumCuts4 k fun a b ↦
    ((k.choose a * (k - a).choose (b - a) : ℕ) : ℤ) *
      ((List.range a).map fun r ↦
        if hr : r < k then xZ 1 (u ⟨r, hr⟩) - xZ 0 (u ⟨r, hr⟩) else 1).prod *
      ((List.range (b - a)).map fun r ↦
        if hr : a + r < k then xZ 2 (u ⟨a + r, hr⟩) - xZ 1 (u ⟨a + r, hr⟩) else 1).prod *
      ((List.range (k - b)).map fun r ↦
        if hr : b + r < k then xZ 3 (u ⟨b + r, hr⟩) - xZ 2 (u ⟨b + r, hr⟩) else 1).prod

private lemma cast_list_sum_range (n : ℕ) (g : ℕ → ℤ) :
    (((List.range n).map g).sum : ℝ) = ∑ i : Fin n, (g i.1 : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_cons,
      List.sum_nil, add_zero, Int.cast_add, ih, Fin.sum_univ_castSucc]; rfl

private lemma cast_list_prod_range (n : ℕ) (g : ℕ → ℤ) :
    (((List.range n).map g).prod : ℝ) = ∏ i : Fin n, (g i.1 : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_cons,
      List.prod_nil, mul_one, Int.cast_mul, ih, Fin.prod_univ_castSucc]; rfl

private lemma multinomial_four_eq (k a b : ℕ) (ha : a ≤ b) (hb : b ≤ k) :
    (Nat.factorial k : ℝ) *
        ((Nat.factorial a : ℝ)⁻¹ * (Nat.factorial (b - a) : ℝ)⁻¹ *
          (Nat.factorial (k - b) : ℝ)⁻¹) =
      ((k.choose a * (k - a).choose (b - a) : ℕ) : ℝ) := by
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha0 : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hba0 : (Nat.factorial (b - a) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkb0 : (Nat.factorial (k - b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (k.choose a : ℝ) * (Nat.factorial a : ℝ) * (Nat.factorial (k - a) : ℝ) =
      (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (ha.trans hb)
  have h2 : ((k - a).choose (b - a) : ℝ) * (Nat.factorial (b - a) : ℝ) *
      (Nat.factorial (k - b) : ℝ) = (Nat.factorial (k - a) : ℝ) := by
    have heq : k - a - (b - a) = k - b := by omega
    rw [← heq]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show b - a ≤ k - a by omega)
  push_cast; field_simp
  calc (Nat.factorial k : ℝ) =
        (k.choose a : ℝ) * (Nat.factorial a : ℝ) * (Nat.factorial (k - a) : ℝ) := h1.symm
    _ = _ := by rw [← h2]; ring

private abbrev PolyCut4 (k : ℕ) :=
  { c : Fin 4 → Fin (k + 1) // Monotone c ∧ c 0 = 0 ∧ c (Fin.last 3) = Fin.last k }

private lemma polyCut4_add_lt {k : ℕ} (c : PolyCut4 k) (i : Fin 3)
    (r : Fin ((c.1 i.succ).1 - (c.1 i.castSucc).1)) : (c.1 i.castSucc).1 + r.1 < k := by
  have h1 := c.2.1 (Fin.castSucc_le_succ i); have h2 := c.2.1 (Fin.le_last i.succ)
  rw [c.2.2.2] at h2; have := r.isLt; simp only [Fin.le_def, Fin.val_last] at h1 h2; omega

private lemma factorial_mul_plSig_fourPt {d : ℕ} (xZ : Fin 4 → Fin d → ℤ)
    (k : ℕ) (u : Fin k → Fin d) :
    (Nat.factorial k : ℝ) * plSig (by decide : 1 ≤ 4) (toPtZ xZ) (shuffleWord d u).ofShuffle =
      (evalWord4Z xZ k u : ℝ) := by
  have hpl : plSig (by decide : 1 ≤ 4) (toPtZ xZ) (shuffleWord d u).ofShuffle =
      polygonalSignature (toPtZ xZ) (tensorWord d u) := by
    rw [plSig_def, ofShuffle_shuffleWord]; rfl
  rw [hpl, tensorWord_def, PathSignature.pathSignature_polygonalPath_apply_eq_sum]
  let cutPair (p : Σ a : Fin (k + 1), Fin (k + 1 - a.1)) : PolyCut4 k :=
    ⟨![0, p.1, ⟨p.1.1 + p.2.1, by have := p.1.isLt; have := p.2.isLt; omega⟩, Fin.last k],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [Fin.le_def] at hij ⊢ <;> omega,
      rfl, rfl⟩
  have heq : (∑ c : PolyCut4 k, ∏ i : Fin 3,
      ((Nat.factorial ((c.1 i.succ).1 - (c.1 i.castSucc).1) : ℝ)⁻¹ *
        ∏ r : Fin ((c.1 i.succ).1 - (c.1 i.castSucc).1),
          coordDual d (u ⟨(c.1 i.castSucc).1 + r.1, polyCut4_add_lt c i r⟩)
            (toPtZ xZ i.succ - toPtZ xZ i.castSucc))) =
      ∑ p : Σ a : Fin (k + 1), Fin (k + 1 - a.1),
        ((Nat.factorial p.1.1 : ℝ)⁻¹ * (Nat.factorial p.2.1 : ℝ)⁻¹ *
            (Nat.factorial (k - (p.1.1 + p.2.1)) : ℝ)⁻¹) *
          (∏ r : Fin p.1.1,
              ((xZ 1 (u ⟨r.1, by have := p.1.isLt; omega⟩) -
                xZ 0 (u ⟨r.1, by have := p.1.isLt; omega⟩) : ℤ) : ℝ)) *
          (∏ r : Fin p.2.1,
              ((xZ 2 (u ⟨p.1.1 + r.1, by have := p.1.isLt; have := p.2.isLt; omega⟩) -
                xZ 1 (u ⟨p.1.1 + r.1, by have := p.1.isLt; have := p.2.isLt; omega⟩) : ℤ) :
                  ℝ)) *
          (∏ r : Fin (k - (p.1.1 + p.2.1)),
              ((xZ 3 (u ⟨p.1.1 + p.2.1 + r.1, by omega⟩) -
                xZ 2 (u ⟨p.1.1 + p.2.1 + r.1, by omega⟩) : ℤ) : ℝ)) := by
    symm
    refine Fintype.sum_bijective cutPair ⟨fun p q h ↦ ?_, fun c ↦ ?_⟩ _ _ fun p ↦ ?_
    · have h1 : p.1 = q.1 := congrArg (fun z ↦ z.1 1) h
      have h2 : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg (fun z ↦ (z.1 2).1) h
      rcases p with ⟨a₁, d₁⟩; rcases q with ⟨a₂, d₂⟩
      dsimp at h1 h2; subst h1; congr 1; exact Fin.ext (by omega)
    · have hc01 : (c.1 0).1 ≤ (c.1 1).1 := c.2.1 (by decide)
      have hc12 : (c.1 1).1 ≤ (c.1 2).1 := c.2.1 (by decide)
      have hc23 : (c.1 2).1 ≤ (c.1 3).1 := c.2.1 (by decide)
      have hc0 : (c.1 0).1 = 0 := congrArg Fin.val c.2.2.1
      have hc3 : (c.1 3).1 = k := congrArg Fin.val c.2.2.2
      refine ⟨⟨c.1 1, ⟨(c.1 2).1 - (c.1 1).1, by omega⟩⟩, Subtype.ext (funext fun i ↦ ?_)⟩
      fin_cases i
      · exact c.2.2.1.symm
      · rfl
      · exact Fin.ext (by change (c.1 1).1 + ((c.1 2).1 - (c.1 1).1) = (c.1 2).1; omega)
      · exact c.2.2.2.symm
    · rw [Fin.prod_univ_three]
      have h0p := p.1.isLt; have h1p := p.2.isLt
      have e0 : ((cutPair p).1 (0 : Fin 3).succ).1 -
          ((cutPair p).1 (0 : Fin 3).castSucc).1 = p.1.1 := by simp [cutPair]
      have e1 : ((cutPair p).1 (1 : Fin 3).succ).1 -
          ((cutPair p).1 (1 : Fin 3).castSucc).1 = p.2.1 := by simp [cutPair]
      have e2 : ((cutPair p).1 (2 : Fin 3).succ).1 -
          ((cutPair p).1 (2 : Fin 3).castSucc).1 = k - (p.1.1 + p.2.1) := rfl
      have h0 : ((Nat.factorial (((cutPair p).1 (0 : Fin 3).succ).1 -
          ((cutPair p).1 (0 : Fin 3).castSucc).1) : ℝ)⁻¹ *
          ∏ r : Fin (((cutPair p).1 (0 : Fin 3).succ).1 -
            ((cutPair p).1 (0 : Fin 3).castSucc).1),
            coordDual d (u ⟨((cutPair p).1 (0 : Fin 3).castSucc).1 + r.1,
              polyCut4_add_lt (cutPair p) 0 r⟩)
              (toPtZ xZ (0 : Fin 3).succ - toPtZ xZ (0 : Fin 3).castSucc)) =
          (Nat.factorial p.1.1 : ℝ)⁻¹ *
            ∏ r : Fin p.1.1,
              ((xZ 1 (u ⟨r.1, by omega⟩) - xZ 0 (u ⟨r.1, by omega⟩) : ℤ) : ℝ) := by
        refine congrArg₂ (· * ·) (congrArg (fun n ↦ (Nat.factorial n : ℝ)⁻¹) e0)
          (Fintype.prod_equiv (finCongr e0) _ _ fun r ↦ ?_)
        simp only [coordDual_apply, toPtZ, PiLp.sub_apply, Int.cast_sub,
          Fin.succ_zero_eq_one, Fin.castSucc_zero]
        have hi : (⟨((cutPair p).1 0).1 + r.1, polyCut4_add_lt (cutPair p) 0 r⟩ : Fin k) =
            ⟨(finCongr e0 r).1, by have := (finCongr e0 r).isLt; omega⟩ :=
          Fin.ext (Nat.zero_add r.1)
        rw [hi]
      have h1 : ((Nat.factorial (((cutPair p).1 (1 : Fin 3).succ).1 -
          ((cutPair p).1 (1 : Fin 3).castSucc).1) : ℝ)⁻¹ *
          ∏ r : Fin (((cutPair p).1 (1 : Fin 3).succ).1 -
            ((cutPair p).1 (1 : Fin 3).castSucc).1),
            coordDual d (u ⟨((cutPair p).1 (1 : Fin 3).castSucc).1 + r.1,
              polyCut4_add_lt (cutPair p) 1 r⟩)
              (toPtZ xZ (1 : Fin 3).succ - toPtZ xZ (1 : Fin 3).castSucc)) =
          (Nat.factorial p.2.1 : ℝ)⁻¹ *
            ∏ r : Fin p.2.1,
              ((xZ 2 (u ⟨p.1.1 + r.1, by omega⟩) -
                xZ 1 (u ⟨p.1.1 + r.1, by omega⟩) : ℤ) : ℝ) := by
        refine congrArg₂ (· * ·) (congrArg (fun n ↦ (Nat.factorial n : ℝ)⁻¹) e1)
          (Fintype.prod_equiv (finCongr e1) _ _ fun r ↦ ?_)
        simp only [coordDual_apply, toPtZ, PiLp.sub_apply, Int.cast_sub,
          Fin.succ_one_eq_two, show (1 : Fin 3).castSucc = 1 from rfl]; rfl
      have h2 : ((Nat.factorial (((cutPair p).1 (2 : Fin 3).succ).1 -
          ((cutPair p).1 (2 : Fin 3).castSucc).1) : ℝ)⁻¹ *
          ∏ r : Fin (((cutPair p).1 (2 : Fin 3).succ).1 -
            ((cutPair p).1 (2 : Fin 3).castSucc).1),
            coordDual d (u ⟨((cutPair p).1 (2 : Fin 3).castSucc).1 + r.1,
              polyCut4_add_lt (cutPair p) 2 r⟩)
              (toPtZ xZ (2 : Fin 3).succ - toPtZ xZ (2 : Fin 3).castSucc)) =
          (Nat.factorial (k - (p.1.1 + p.2.1)) : ℝ)⁻¹ *
            ∏ r : Fin (k - (p.1.1 + p.2.1)),
              ((xZ 3 (u ⟨p.1.1 + p.2.1 + r.1, by omega⟩) -
                xZ 2 (u ⟨p.1.1 + p.2.1 + r.1, by omega⟩) : ℤ) : ℝ) := by
        refine congrArg₂ (· * ·) (congrArg (fun n ↦ (Nat.factorial n : ℝ)⁻¹) e2)
          (Fintype.prod_equiv (finCongr e2) _ _ fun r ↦ ?_)
        simp only [coordDual_apply, toPtZ, PiLp.sub_apply, Int.cast_sub,
          show (2 : Fin 3).succ = 3 from rfl, show (2 : Fin 3).castSucc = 2 from rfl]; rfl
      rw [h0, h1, h2]; ring
  rw [heq, Finset.mul_sum, Fintype.sum_sigma, evalWord4Z, sumCuts4, cast_list_sum_range]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cast_list_sum_range]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hlt1 := a.isLt; have hlt2 := b.isLt
  have hmult := multinomial_four_eq k a.1 (a.1 + b.1) (by omega) (by omega)
  have hbsub : a.1 + b.1 - a.1 = b.1 := by omega
  rw [hbsub] at hmult
  have h0' : (((List.range a.1).map fun r ↦
      if hr : r < k then xZ 1 (u ⟨r, hr⟩) - xZ 0 (u ⟨r, hr⟩) else 1).prod : ℝ) =
      ∏ r : Fin a.1, ((xZ 1 (u ⟨r.1, by omega⟩) - xZ 0 (u ⟨r.1, by omega⟩) : ℤ) : ℝ) := by
    rw [cast_list_prod_range]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [dite_eq_left (by have := r.isLt; omega)]
  have h1' : (((List.range (a.1 + b.1 - a.1)).map fun r ↦
      if hr : a.1 + r < k then xZ 2 (u ⟨a.1 + r, hr⟩) - xZ 1 (u ⟨a.1 + r, hr⟩) else 1).prod : ℝ) =
      ∏ r : Fin b.1, ((xZ 2 (u ⟨a.1 + r.1, by omega⟩) -
        xZ 1 (u ⟨a.1 + r.1, by omega⟩) : ℤ) : ℝ) := by
    rw [hbsub, cast_list_prod_range]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [dite_eq_left (by have := r.isLt; omega)]
  have h2' : (((List.range (k - (a.1 + b.1))).map fun r ↦
      if hr : a.1 + b.1 + r < k then
        xZ 3 (u ⟨a.1 + b.1 + r, hr⟩) - xZ 2 (u ⟨a.1 + b.1 + r, hr⟩) else 1).prod : ℝ) =
      ∏ r : Fin (k - (a.1 + b.1)), ((xZ 3 (u ⟨a.1 + b.1 + r.1, by omega⟩) -
        xZ 2 (u ⟨a.1 + b.1 + r.1, by omega⟩) : ℤ) : ℝ) := by
    rw [cast_list_prod_range]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [dite_eq_left (by have := r.isLt; omega)]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [h0', h1', h2', hbsub, ← Nat.cast_mul, ← hmult]; ring

end FourPointEval

/-! ### 2. Disproof of `conj:only vol for d+2` at `d = 2` (`L509–513`, `L697`) -/

section ConjOnlyVolCounterexample

private def xAZ2 : Fin 4 → Fin 2 → ℤ := ![ ![0, 0], ![2, 0], ![2, 2], ![0, 2] ]
private def xBZ2 : Fin 4 → Fin 2 → ℤ := ![ ![0, 0], ![4, 0], ![4, 2], ![4, 2] ]

private def deg6Terms : List (ℤ × (Fin 6 → Fin 2)) :=
  [(3, ![0, 0, 0, 1, 1, 1]), (5, ![0, 0, 1, 0, 1, 1]), (3, ![0, 0, 1, 1, 0, 1]),
   (-3, ![0, 0, 1, 1, 1, 0]), (3, ![0, 1, 0, 0, 1, 1]), (1, ![0, 1, 0, 1, 0, 1]),
   (-5, ![0, 1, 0, 1, 1, 0]), (1, ![0, 1, 1, 0, 0, 1]), (-5, ![0, 1, 1, 0, 1, 0]),
   (-3, ![0, 1, 1, 1, 0, 0]), (-3, ![1, 0, 0, 0, 1, 1]), (-5, ![1, 0, 0, 1, 0, 1]),
   (1, ![1, 0, 0, 1, 1, 0]), (-5, ![1, 0, 1, 0, 0, 1]), (1, ![1, 0, 1, 0, 1, 0]),
   (3, ![1, 0, 1, 1, 0, 0]), (-3, ![1, 1, 0, 0, 0, 1]), (3, ![1, 1, 0, 0, 1, 0]),
   (5, ![1, 1, 0, 1, 0, 0]), (3, ![1, 1, 1, 0, 0, 0])]

private lemma plSig_deg6_list (xZ : Fin 4 → Fin 2 → ℤ) :
    (720 : ℝ) * plSig (by decide : 1 ≤ 4) (toPtZ xZ) deg6_2d_word.ofShuffle =
      ((deg6Terms.map fun p ↦ p.1 * evalWord4Z xZ 6 p.2).sum : ℤ) := by
  rw [deg6_2d_word_eq, deg6Terms]
  simp only [ShuffleTensorWords.ofShuffle_add, ShuffleTensorWords.ofShuffle_sub,
    ShuffleTensorWords.ofShuffle_smul, plSig_add, plSig_sub, plSig_smul, mul_add, mul_sub,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add]
  have hsw1 (w : Fin 6 → Fin 2) :
      (720 : ℝ) * plSig (by decide : 1 ≤ 4) (toPtZ xZ) (shuffleWord 2 w).ofShuffle =
        (((1 : ℤ) * evalWord4Z xZ 6 w : ℤ) : ℝ) := by
    rw [one_mul, show (720 : ℝ) = (Nat.factorial 6 : ℝ) by norm_num,
      factorial_mul_plSig_fourPt xZ 6 w]
  have hsw_c (n : ℝ) (z : ℤ) (hn : n = (z : ℝ)) (w : Fin 6 → Fin 2) :
      (720 : ℝ) * (n * plSig (by decide : 1 ≤ 4) (toPtZ xZ) (shuffleWord 2 w).ofShuffle) =
        ((z * evalWord4Z xZ 6 w : ℤ) : ℝ) := by
    rw [hn, mul_left_comm, show (720 : ℝ) = (Nat.factorial 6 : ℝ) by norm_num,
      factorial_mul_plSig_fourPt xZ 6 w]; simp
  rw [hsw_c 3 3 (by norm_num), hsw_c 5 5 (by norm_num), hsw_c 3 3 (by norm_num),
    hsw_c 3 3 (by norm_num), hsw_c 3 3 (by norm_num), hsw1, hsw_c 5 5 (by norm_num), hsw1,
    hsw_c 5 5 (by norm_num), hsw_c 3 3 (by norm_num), hsw_c 3 3 (by norm_num),
    hsw_c 5 5 (by norm_num), hsw1, hsw_c 5 5 (by norm_num), hsw1, hsw_c 3 3 (by norm_num),
    hsw_c 3 3 (by norm_num), hsw_c 3 3 (by norm_num), hsw_c 5 5 (by norm_num),
    hsw_c 3 3 (by norm_num)]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one]; ring

private lemma deg6_xA_zero :
    (deg6Terms.map fun p ↦ p.1 * evalWord4Z xAZ2 6 p.2).sum = 0 := by decide

private lemma deg6_xB_nonzero :
    (deg6Terms.map fun p ↦ p.1 * evalWord4Z xBZ2 6 p.2).sum = 30720 := by decide

private lemma vol2_fourPt_eq (xZ : Fin 4 → Fin 2 → ℤ) :
    (2 : ℝ) * plSig (by decide : 1 ≤ 4) (toPtZ xZ) (signedVolWord 2).ofShuffle =
      (((evalWord4Z xZ 2 ![0, 1] - evalWord4Z xZ 2 ![1, 0]) : ℤ) : ℝ) := by
  have hv2 : signedVolWord 2 = shuffleWord 2 ![0, 1] - shuffleWord 2 ![1, 0] := by
    rw [signedVolWord_def]
    have hperm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1) (by decide)
      (fun σ _ hne ↦ (hperm σ).elim (fun h ↦ absurd h hne.1) (fun h ↦ absurd h hne.2))
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
      show (⇑(1 : Equiv.Perm (Fin 2))) = ![0, 1] from by ext i; fin_cases i <;> rfl,
      show (⇑(Equiv.swap (0 : Fin 2) 1)) = ![1, 0] from by ext i; fin_cases i <;> rfl]; abel
  rw [hv2, ShuffleTensorWords.ofShuffle_sub, plSig_sub, mul_sub,
    show (2 : ℝ) = (Nat.factorial 2 : ℝ) by norm_num,
    factorial_mul_plSig_fourPt xZ 2 ![0, 1], factorial_mul_plSig_fourPt xZ 2 ![1, 0]]
  simp

private lemma vol2_xA_eq_xB :
    evalWord4Z xAZ2 2 ![0, 1] - evalWord4Z xAZ2 2 ![1, 0] =
      evalWord4Z xBZ2 2 ![0, 1] - evalWord4Z xBZ2 2 ![1, 0] := by decide

/-- Explicit failure of the `conj:only vol for d+2` implication at `L697` for `d = 2`: two
`4`-vertex paths with equal signed area are separated by `deg6_2d_word ∈ Inv^2`. -/
theorem pathVolEquiv_same_vol_four_false_twoD :
    ∃ x y : Fin 4 → EuclideanSpace ℝ (Fin 2),
      plSig (by decide : 1 ≤ 4) x (signedVolWord 2).ofShuffle =
        plSig (by decide : 1 ≤ 4) y (signedVolWord 2).ofShuffle ∧
      ¬ pathVolEquiv 2 ⟨⟨4, by decide⟩, x⟩ ⟨⟨4, by decide⟩, y⟩ := by
  refine ⟨toPtZ xAZ2, toPtZ xBZ2, ?_, ?_⟩
  · have hA := vol2_fourPt_eq xAZ2
    have hB := vol2_fourPt_eq xBZ2
    rw [vol2_xA_eq_xB] at hA; linarith
  · intro heq
    have hd6 := (pathVolEquiv_iff 2 _ _).mp heq deg6_2d_word deg6_2d_word_mem_invWordsAll
    dsimp only at hd6
    have hA := plSig_deg6_list xAZ2; have hB := plSig_deg6_list xBZ2
    rw [deg6_xA_zero] at hA; rw [deg6_xB_nonzero] at hB; rw [hd6] at hA
    have hc := hA.symm.trans hB; norm_num at hc

/-- **Erratum 1 (`conj:only vol for d+2`, L509–513)**: false at `d = 2` since `deg6_2d_word`
separates two `4`-vertex paths of equal signed area. -/
theorem conjOnlyVolForDPlusTwo_two_false : ¬ ConjOnlyVolForDPlusTwo 2 := by
  intro hconj
  obtain ⟨x, y, hvol, hneq⟩ := pathVolEquiv_same_vol_four_false_twoD
  exact hneq (pathVolEquiv_of_conjOnlyVolForDPlusTwo hconj hvol)

end ConjOnlyVolCounterexample

/-! ### 3. Macaulay2 counterexample in `d = 3, n = 4` (`L516–556`) -/

section Macaulay2Errata

private def m2W1List : List (ℤ × (Fin 5 → Fin 3)) :=
  [(3, ![0, 1, 2, 2, 2]), (3, ![0, 2, 1, 2, 2]), (-2, ![0, 2, 2, 1, 2]),
   (-4, ![0, 2, 2, 2, 1]), (-3, ![1, 0, 2, 2, 2]), (-3, ![1, 2, 0, 2, 2]),
   (2, ![1, 2, 2, 0, 2]), (4, ![1, 2, 2, 2, 0]), (5, ![2, 0, 2, 1, 2]),
   (-2, ![2, 0, 2, 2, 1]), (-5, ![2, 1, 2, 0, 2]), (2, ![2, 1, 2, 2, 0]),
   (3, ![2, 2, 0, 2, 1]), (-3, ![2, 2, 1, 2, 0]), (3, ![2, 2, 2, 0, 1]),
   (-3, ![2, 2, 2, 1, 0])]

/-- The claimed degree-5 element `w₁` from the Macaulay2 example at L518. -/
noncomputable def m2W1 :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) :=
  (m2W1List.map fun p ↦ ((p.1 : ℝ) / 3) • shuffleWord 3 p.2).sum

private def m2W2List : List (ℤ × (Fin 6 → Fin 3)) :=
  [(-1, ![0, 1, 2, 2, 2, 2]), (-3, ![0, 2, 1, 2, 2, 2]), (4, ![0, 2, 2, 1, 2, 2]),
   (1, ![1, 0, 2, 2, 2, 2]), (3, ![1, 2, 0, 2, 2, 2]), (-4, ![1, 2, 2, 0, 2, 2]),
   (1, ![2, 0, 1, 2, 2, 2]), (-2, ![2, 0, 2, 1, 2, 2]), (-1, ![2, 1, 0, 2, 2, 2]),
   (2, ![2, 1, 2, 0, 2, 2]), (2, ![2, 2, 0, 2, 1, 2]), (-4, ![2, 2, 0, 2, 2, 1]),
   (-2, ![2, 2, 1, 2, 0, 2]), (4, ![2, 2, 1, 2, 2, 0]), (-1, ![2, 2, 2, 0, 1, 2]),
   (3, ![2, 2, 2, 0, 2, 1]), (1, ![2, 2, 2, 1, 0, 2]), (-3, ![2, 2, 2, 1, 2, 0]),
   (1, ![2, 2, 2, 2, 0, 1]), (-1, ![2, 2, 2, 2, 1, 0])]

/-- The claimed degree-6 element `w₂` from the Macaulay2 example at L519–525. -/
noncomputable def m2W2 :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) :=
  (m2W2List.map fun p ↦ (p.1 : ℝ) • shuffleWord 3 p.2).sum

private noncomputable def incPoly34 (i j : Fin 3) : MvPolynomial (Fin 4 × Fin 3) ℝ :=
  MvPolynomial.X (i.succ, j) - MvPolynomial.X (i.castSucc, j)

/-- The claimed degree-5 invariant polynomial (L530–538). -/
noncomputable def m2H1 : MvPolynomial (Fin 4 × Fin 3) ℝ :=
  let a11 := incPoly34 0 0; let a12 := incPoly34 0 1; let a13 := incPoly34 0 2
  let a21 := incPoly34 1 0; let a22 := incPoly34 1 1; let a23 := incPoly34 1 2
  let a31 := incPoly34 2 0; let a32 := incPoly34 2 1; let a33 := incPoly34 2 2
  2 * (-3*a13^3*a22*a31 + 3*a12*a13^2*a23*a31 - 4*a13^2*a22*a23*a31 + 4*a12*a13*a23^2*a31 -
    4*a13*a22*a23^2*a31 + 4*a12*a23^3*a31 + 3*a13^3*a21*a32 - 3*a11*a13^2*a23*a32 +
    4*a13^2*a21*a23*a32 - 4*a11*a13*a23^2*a32 + 4*a13*a21*a23^2*a32 - 4*a11*a23^3*a32 -
    3*a12*a13^2*a21*a33 + 3*a11*a13^2*a22*a33 - 4*a12*a13*a21*a23*a33 + 4*a11*a13*a22*a23*a33 -
    4*a12*a21*a23^2*a33 + 4*a11*a22*a23^2*a33 - 2*a13^2*a22*a31*a33 + 2*a12*a13*a23*a31*a33 -
    4*a13*a22*a23*a31*a33 + 4*a12*a23^2*a31*a33 + 2*a13^2*a21*a32*a33 - 2*a11*a13*a23*a32*a33 +
    4*a13*a21*a23*a32*a33 - 4*a11*a23^2*a32*a33 - 2*a12*a13*a21*a33^2 + 2*a11*a13*a22*a33^2 -
    4*a12*a21*a23*a33^2 + 4*a11*a22*a23*a33^2 - 3*a13*a22*a31*a33^2 + 3*a12*a23*a31*a33^2 +
    3*a13*a21*a32*a33^2 - 3*a11*a23*a32*a33^2 - 3*a12*a21*a33^3 + 3*a11*a22*a33^3)

/-- The claimed degree-6 invariant polynomial (L544–552). -/
noncomputable def m2H2 : MvPolynomial (Fin 4 × Fin 3) ℝ :=
  let a11 := incPoly34 0 0; let a12 := incPoly34 0 1; let a13 := incPoly34 0 2
  let a21 := incPoly34 1 0; let a22 := incPoly34 1 1; let a23 := incPoly34 1 2
  let a31 := incPoly34 2 0; let a32 := incPoly34 2 1; let a33 := incPoly34 2 2
  24 * (-a13^4*a22*a31 + a12*a13^3*a23*a31 - 2*a13^3*a22*a23*a31 + 2*a12*a13^2*a23^2*a31 +
    a13^4*a21*a32 - a11*a13^3*a23*a32 + 2*a13^3*a21*a23*a32 - 2*a11*a13^2*a23^2*a32 -
    a12*a13^3*a21*a33 + a11*a13^3*a22*a33 - 2*a12*a13^2*a21*a23*a33 + 2*a11*a13^2*a22*a23*a33 -
    a13^3*a22*a31*a33 + a12*a13^2*a23*a31*a33 + a13^3*a21*a32*a33 - a11*a13^2*a23*a32*a33 -
    a12*a13^2*a21*a33^2 + a11*a13^2*a22*a33^2 + a13^2*a22*a31*a33^2 - a12*a13*a23*a31*a33^2 +
    2*a13*a22*a23*a31*a33^2 - 2*a12*a23^2*a31*a33^2 - a13^2*a21*a32*a33^2 +
    a11*a13*a23*a32*a33^2 - 2*a13*a21*a23*a32*a33^2 + 2*a11*a23^2*a32*a33^2 +
    a12*a13*a21*a33^3 - a11*a13*a22*a33^3 + 2*a12*a21*a23*a33^3 - 2*a11*a22*a23*a33^3 +
    a13*a22*a31*a33^3 - a12*a23*a31*a33^3 - a13*a21*a32*a33^3 + a11*a23*a32*a33^3 +
    a12*a21*a33^4 - a11*a22*a33^4)

private lemma m2_h1_factor (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℝ) :
    2 * (-3*a13^3*a22*a31 + 3*a12*a13^2*a23*a31 - 4*a13^2*a22*a23*a31 + 4*a12*a13*a23^2*a31 -
      4*a13*a22*a23^2*a31 + 4*a12*a23^3*a31 + 3*a13^3*a21*a32 - 3*a11*a13^2*a23*a32 +
      4*a13^2*a21*a23*a32 - 4*a11*a13*a23^2*a32 + 4*a13*a21*a23^2*a32 - 4*a11*a23^3*a32 -
      3*a12*a13^2*a21*a33 + 3*a11*a13^2*a22*a33 - 4*a12*a13*a21*a23*a33 + 4*a11*a13*a22*a23*a33 -
      4*a12*a21*a23^2*a33 + 4*a11*a22*a23^2*a33 - 2*a13^2*a22*a31*a33 + 2*a12*a13*a23*a31*a33 -
      4*a13*a22*a23*a31*a33 + 4*a12*a23^2*a31*a33 + 2*a13^2*a21*a32*a33 - 2*a11*a13*a23*a32*a33 +
      4*a13*a21*a23*a32*a33 - 4*a11*a23^2*a32*a33 - 2*a12*a13*a21*a33^2 + 2*a11*a13*a22*a33^2 -
      4*a12*a21*a23*a33^2 + 4*a11*a22*a23*a33^2 - 3*a13*a22*a31*a33^2 + 3*a12*a23*a31*a33^2 +
      3*a13*a21*a32*a33^2 - 3*a11*a23*a32*a33^2 - 3*a12*a21*a33^3 + 3*a11*a22*a33^3) =
      (a11*(a22*a33 - a23*a32) - a12*(a21*a33 - a23*a31) + a13*(a21*a32 - a22*a31)) *
        (2 * (3*a13^2 + 4*a13*a23 + 4*a23^2 + 2*a13*a33 + 4*a23*a33 + 3*a33^2)) := by ring

private lemma m2_h2_factor (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℝ) :
    24 * (-a13^4*a22*a31 + a12*a13^3*a23*a31 - 2*a13^3*a22*a23*a31 + 2*a12*a13^2*a23^2*a31 +
      a13^4*a21*a32 - a11*a13^3*a23*a32 + 2*a13^3*a21*a23*a32 - 2*a11*a13^2*a23^2*a32 -
      a12*a13^3*a21*a33 + a11*a13^3*a22*a33 - 2*a12*a13^2*a21*a23*a33 + 2*a11*a13^2*a22*a23*a33 -
      a13^3*a22*a31*a33 + a12*a13^2*a23*a31*a33 + a13^3*a21*a32*a33 - a11*a13^2*a23*a32*a33 -
      a12*a13^2*a21*a33^2 + a11*a13^2*a22*a33^2 + a13^2*a22*a31*a33^2 - a12*a13*a23*a31*a33^2 +
      2*a13*a22*a23*a31*a33^2 - 2*a12*a23^2*a31*a33^2 - a13^2*a21*a32*a33^2 +
      a11*a13*a23*a32*a33^2 - 2*a13*a21*a23*a32*a33^2 + 2*a11*a23^2*a32*a33^2 +
      a12*a13*a21*a33^3 - a11*a13*a22*a33^3 + 2*a12*a21*a23*a33^3 - 2*a11*a22*a23*a33^3 +
      a13*a22*a31*a33^3 - a12*a23*a31*a33^3 - a13*a21*a32*a33^3 + a11*a23*a32*a33^3 +
      a12*a21*a33^4 - a11*a22*a33^4) =
      (a11*(a22*a33 - a23*a32) - a12*(a21*a33 - a23*a31) + a13*(a21*a32 - a22*a31)) *
        (24 * (a13^3 + 2*a13^2*a23 + a13^2*a33 - a13*a33^2 - 2*a23*a33^2 - a33^3)) := by ring

private lemma m2_q1_sym (z0 z1 z2 z3 : ℝ) :
    2 * (3*(z1 - z0)^2 + 4*(z1 - z0)*(z2 - z1) + 4*(z2 - z1)^2 + 2*(z1 - z0)*(z3 - z2) +
      4*(z2 - z1)*(z3 - z2) + 3*(z3 - z2)^2) =
      8 * (z0^2 + z1^2 + z2^2 + z3^2) - 2 * (z0 + z1 + z2 + z3)^2 := by ring

private lemma m2_q2_sym (z0 z1 z2 z3 : ℝ) :
    24 * ((z1 - z0)^3 + 2*(z1 - z0)^2*(z2 - z1) + (z1 - z0)^2*(z3 - z2) -
      (z1 - z0)*(z3 - z2)^2 - 2*(z2 - z1)*(z3 - z2)^2 - (z3 - z2)^3) =
      -8 * (z0 + z1 + z2 + z3)^3 + 48 * (z0 + z1 + z2 + z3) * (z0^2 + z1^2 + z2^2 + z3^2) -
        64 * (z0^3 + z1^3 + z2^3 + z3^3) := by ring

private lemma m2_det_inc_eq_bordered (x : Fin 4 → Pt 3) :
    let a11 := x 1 0 - x 0 0; let a12 := x 1 1 - x 0 1; let a13 := x 1 2 - x 0 2
    let a21 := x 2 0 - x 1 0; let a22 := x 2 1 - x 1 1; let a23 := x 2 2 - x 1 2
    let a31 := x 3 0 - x 2 0; let a32 := x 3 1 - x 2 1; let a33 := x 3 2 - x 2 2
    a11*(a22*a33 - a23*a32) - a12*(a21*a33 - a23*a31) + a13*(a21*a32 - a22*a31) =
      (Affine.Simplex.borderedVertexMatrix x).det := by
  rw [Affine.Simplex.det_borderedVertexMatrix_eq_det_sub, Matrix.det_fin_three]
  simp only [Matrix.of_apply, PiLp.sub_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl]; ring

private lemma det_bordered3_permPts {σ : Equiv.Perm (Fin 4)} (hσ : σ ∈ posMatStab 3 4)
    (y : Fin 4 → Pt 3) :
    (Affine.Simplex.borderedVertexMatrix (permPts σ y)).det =
      (Affine.Simplex.borderedVertexMatrix y).det := by
  have hσA : σ ∈ alternatingGroup (Fin 4) := posMatStab_simplex_eq_alternating 3 ▸ hσ
  have hsgn : (Equiv.Perm.sign σ⁻¹ : ℝ) = 1 := by
    rw [Equiv.Perm.sign_inv, Equiv.Perm.mem_alternatingGroup.mp hσA]; norm_num
  have hm : Affine.Simplex.borderedVertexMatrix (permPts σ y) =
      (Affine.Simplex.borderedVertexMatrix y).submatrix id ⇑σ⁻¹ := by
    ext r c; refine Fin.cases (by simp) (fun _ ↦ by simp) r
  rw [hm, Matrix.det_permute', hsgn, one_mul]

private lemma m2H1_permPts {σ : Equiv.Perm (Fin 4)} (hσ : σ ∈ posMatStab 3 4)
    (x : Fin 4 → Pt 3) :
    MvPolynomial.aeval (fun p : Fin 4 × Fin 3 ↦ permPts σ x p.1 p.2) m2H1 =
      MvPolynomial.aeval (fun p : Fin 4 × Fin 3 ↦ x p.1 p.2) m2H1 := by
  have hev (y : Fin 4 → Pt 3) :
      MvPolynomial.aeval (fun p : Fin 4 × Fin 3 ↦ y p.1 p.2) m2H1 =
        (Affine.Simplex.borderedVertexMatrix y).det *
          (8 * (∑ i : Fin 4, y i 2 ^ 2) - 2 * (∑ i : Fin 4, y i 2) ^ 2) := by
    simp only [m2H1, incPoly34, map_mul, map_add, map_sub, map_pow, map_neg,
      MvPolynomial.aeval_X, map_ofNat,
      show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
      show (2 : Fin 3).castSucc = 2 from rfl, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl]
    rw [m2_h1_factor, m2_det_inc_eq_bordered, m2_q1_sym, Fin.sum_univ_four, Fin.sum_univ_four]
  rw [hev, hev, det_bordered3_permPts hσ]
  have hs1 : ∑ i : Fin 4, permPts σ x i 2 = ∑ i : Fin 4, x i 2 :=
    Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ by rw [permPts_apply]
  have hs2 : ∑ i : Fin 4, permPts σ x i 2 ^ 2 = ∑ i : Fin 4, x i 2 ^ 2 :=
    Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ by rw [permPts_apply]
  rw [hs1, hs2]

private lemma m2H2_permPts {σ : Equiv.Perm (Fin 4)} (hσ : σ ∈ posMatStab 3 4)
    (x : Fin 4 → Pt 3) :
    MvPolynomial.aeval (fun p : Fin 4 × Fin 3 ↦ permPts σ x p.1 p.2) m2H2 =
      MvPolynomial.aeval (fun p : Fin 4 × Fin 3 ↦ x p.1 p.2) m2H2 := by
  have hev (y : Fin 4 → Pt 3) :
      MvPolynomial.aeval (fun p : Fin 4 × Fin 3 ↦ y p.1 p.2) m2H2 =
        (Affine.Simplex.borderedVertexMatrix y).det *
          (-8 * (∑ i : Fin 4, y i 2) ^ 3 +
            48 * (∑ i : Fin 4, y i 2) * (∑ i : Fin 4, y i 2 ^ 2) -
            64 * (∑ i : Fin 4, y i 2 ^ 3)) := by
    simp only [m2H2, incPoly34, map_mul, map_add, map_sub, map_pow, map_neg,
      MvPolynomial.aeval_X, map_ofNat,
      show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
      show (2 : Fin 3).castSucc = 2 from rfl, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl]
    rw [m2_h2_factor, m2_det_inc_eq_bordered, m2_q2_sym, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
  rw [hev, hev, det_bordered3_permPts hσ]
  have hs1 : ∑ i : Fin 4, permPts σ x i 2 = ∑ i : Fin 4, x i 2 :=
    Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ by rw [permPts_apply]
  have hs2 : ∑ i : Fin 4, permPts σ x i 2 ^ 2 = ∑ i : Fin 4, x i 2 ^ 2 :=
    Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ by rw [permPts_apply]
  have hs3 : ∑ i : Fin 4, permPts σ x i 2 ^ 3 = ∑ i : Fin 4, x i 2 ^ 3 :=
    Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ by rw [permPts_apply]
  rw [hs1, hs2, hs3]

private def m2PtsZ : Fin 4 → Fin 3 → ℤ :=
  ![ ![0, 0, 0], ![1, 1, 1], ![2, 4, 8], ![3, 9, 27] ]

private def m2PermPtsZ : Fin 4 → Fin 3 → ℤ :=
  ![ ![1, 1, 1], ![2, 4, 8], ![0, 0, 0], ![3, 9, 27] ]

private def m2Sigma : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

private lemma m2_w1_eval_eq (xZ : Fin 4 → Fin 3 → ℤ) :
    (360 : ℝ) * plSig (by decide : 1 ≤ 4) (toPtZ xZ) m2W1.ofShuffle =
      ((m2W1List.map fun p ↦ p.1 * evalWord4Z xZ 5 p.2).sum : ℤ) := by
  have hmap : ∀ l : List (ℤ × (Fin 5 → Fin 3)),
      (360 : ℝ) * plSig (by decide : 1 ≤ 4) (toPtZ xZ)
        ((l.map fun p ↦ ((p.1 : ℝ) / 3) • shuffleWord 3 p.2).sum).ofShuffle =
        ((l.map fun p ↦ p.1 * evalWord4Z xZ 5 p.2).sum : ℤ) := by
    intro l; induction l with
    | nil => simp [ShuffleTensorWords.ofShuffle_zero, plSig_zero]
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ShuffleTensorWords.ofShuffle_add,
        ShuffleTensorWords.ofShuffle_smul, plSig_add, plSig_smul, mul_add, ih, Int.cast_add]
      congr 1
      have hfac : (360 : ℝ) * ((hd.1 : ℝ) / 3 *
          plSig (by decide : 1 ≤ 4) (toPtZ xZ) (shuffleWord 3 hd.2).ofShuffle) =
          (hd.1 : ℝ) * ((Nat.factorial 5 : ℝ) *
            plSig (by decide : 1 ≤ 4) (toPtZ xZ) (shuffleWord 3 hd.2).ofShuffle) := by
        rw [show (Nat.factorial 5 : ℝ) = 120 by norm_num]; ring
      rw [hfac, factorial_mul_plSig_fourPt xZ 5 hd.2]; simp
  exact hmap m2W1List

private lemma m2_w2_eval_eq (xZ : Fin 4 → Fin 3 → ℤ) :
    (720 : ℝ) * plSig (by decide : 1 ≤ 4) (toPtZ xZ) m2W2.ofShuffle =
      ((m2W2List.map fun p ↦ p.1 * evalWord4Z xZ 6 p.2).sum : ℤ) := by
  have hmap : ∀ l : List (ℤ × (Fin 6 → Fin 3)),
      (720 : ℝ) * plSig (by decide : 1 ≤ 4) (toPtZ xZ)
        ((l.map fun p ↦ (p.1 : ℝ) • shuffleWord 3 p.2).sum).ofShuffle =
        ((l.map fun p ↦ p.1 * evalWord4Z xZ 6 p.2).sum : ℤ) := by
    intro l; induction l with
    | nil => simp [ShuffleTensorWords.ofShuffle_zero, plSig_zero]
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ShuffleTensorWords.ofShuffle_add,
        ShuffleTensorWords.ofShuffle_smul, plSig_add, plSig_smul, mul_add, ih, Int.cast_add]
      congr 1
      rw [mul_left_comm, show (720 : ℝ) = (Nat.factorial 6 : ℝ) by norm_num,
        factorial_mul_plSig_fourPt xZ 6 hd.2]; simp
  exact hmap m2W2List

private lemma m2_w1_x0_val :
    (m2W1List.map fun p ↦ p.1 * evalWord4Z m2PtsZ 5 p.2).sum = 630600 := by decide

private lemma m2_w1_px0_val :
    (m2W1List.map fun p ↦ p.1 * evalWord4Z m2PermPtsZ 5 p.2).sum = 238200 := by decide

private lemma m2_w2_x0_val :
    (m2W2List.map fun p ↦ p.1 * evalWord4Z m2PtsZ 6 p.2).sum = -10218960 := by decide

private lemma m2_w2_px0_val :
    (m2W2List.map fun p ↦ p.1 * evalWord4Z m2PermPtsZ 6 p.2).sum = 3261600 := by decide

/-- **Erratum 2 (Macaulay2 example, L516–556)**: `m2H1, m2H2` are genuine
`posMatStab 3 4`-invariant polynomials (`A₄`-invariants), yet neither `m2W1` nor `m2W2` lies in
`invWords 3 4 (posMatStab 3 4)`, and `sigPolyHom 3 4 m2W1 ≠ m2H1`,
`sigPolyHom 3 4 m2W2 ≠ m2H2`. -/
theorem macaulay2_w1_w2_errata :
    m2W1 ∉ invWords 3 4 (posMatStab 3 4) ∧
    m2W2 ∉ invWords 3 4 (posMatStab 3 4) ∧
    sigPolyHom 3 4 m2W1 ≠ m2H1 ∧
    sigPolyHom 3 4 m2W2 ≠ m2H2 ∧
    m2H1 ∈ invariantPolySubalgebra 3 4 (posMatStab 3 4) ∧
    m2H2 ∈ invariantPolySubalgebra 3 4 (posMatStab 3 4) := by
  have hm2 : m2Sigma ∈ posMatStab 3 4 := by
    rw [posMatStab_simplex_eq_alternating 3, Equiv.Perm.mem_alternatingGroup]; decide
  have hm2_inv : ∀ k : Fin 4, m2Sigma⁻¹ k = (![1, 2, 0, 3] : Fin 4 → Fin 4) k := by decide
  have hperm_eq : permPts m2Sigma (toPtZ m2PtsZ) = toPtZ m2PermPtsZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [permPts_apply, hm2_inv, toPtZ, m2PtsZ, m2PermPtsZ]
  have hw1_x0 := m2_w1_eval_eq m2PtsZ; have hw1_px0 := m2_w1_eval_eq m2PermPtsZ
  rw [m2_w1_x0_val] at hw1_x0; rw [m2_w1_px0_val] at hw1_px0
  have hw2_x0 := m2_w2_eval_eq m2PtsZ; have hw2_px0 := m2_w2_eval_eq m2PermPtsZ
  rw [m2_w2_x0_val] at hw2_x0; rw [m2_w2_px0_val] at hw2_px0
  norm_num at hw1_x0 hw1_px0 hw2_x0 hw2_px0
  have h_w1_not : m2W1 ∉ invWords 3 4 (posMatStab 3 4) := fun hmem ↦ by
    have heq := (mem_invWords_iff (by decide : 1 ≤ 4) (posMatStab 3 4) m2W1).mp hmem
      m2Sigma hm2 (toPtZ m2PtsZ)
    rw [hperm_eq] at heq; have hc := congrArg ((360 : ℝ) * ·) heq; linarith
  have h_w2_not : m2W2 ∉ invWords 3 4 (posMatStab 3 4) := fun hmem ↦ by
    have heq := (mem_invWords_iff (by decide : 1 ≤ 4) (posMatStab 3 4) m2W2).mp hmem
      m2Sigma hm2 (toPtZ m2PtsZ)
    rw [hperm_eq] at heq; have hc := congrArg ((720 : ℝ) * ·) heq; linarith
  have h1_in : m2H1 ∈ invariantPolySubalgebra 3 4 (posMatStab 3 4) :=
    (mem_invariantPolySubalgebra_iff 3 4 (posMatStab 3 4) m2H1).mpr fun _ hσ x ↦ m2H1_permPts hσ x
  have h2_in : m2H2 ∈ invariantPolySubalgebra 3 4 (posMatStab 3 4) :=
    (mem_invariantPolySubalgebra_iff 3 4 (posMatStab 3 4) m2H2).mpr fun _ hσ x ↦ m2H2_permPts hσ x
  refine ⟨h_w1_not, h_w2_not, fun h1 ↦ h_w1_not ?_, fun h2 ↦ h_w2_not ?_, h1_in, h2_in⟩
  · rw [mem_invWords_iff_permPolyEquiv, h1]
    exact (mem_invariantPolySubalgebra_iff_permPolyEquiv 3 4 (posMatStab 3 4) m2H1).mp h1_in
  · rw [mem_invWords_iff_permPolyEquiv, h2]
    exact (mem_invariantPolySubalgebra_iff_permPolyEquiv 3 4 (posMatStab 3 4) m2H2).mp h2_in

end Macaulay2Errata

/-! ### 4. Proof step at `L484` of `prop:eq rel on pwl` (`vol'(σ.X) < vol(P)` is false) -/

section TriangulationProofStepErrata

private noncomputable def mc26 : Fin 6 → Pt 2 :=
  fun i ↦ EuclideanSpace.momentCurve 2 (i.1 : ℝ)

private def triIdx26 : Fin 4 → Fin 3 ↪o Fin 6
  | 0 => OrderEmbedding.ofStrictMono ![0, 1, 2] (by decide)
  | 1 => OrderEmbedding.ofStrictMono ![2, 3, 4] (by decide)
  | 2 => OrderEmbedding.ofStrictMono ![0, 4, 5] (by decide)
  | 3 => OrderEmbedding.ofStrictMono ![0, 2, 4] (by decide)

private def triSigma : Equiv.Perm (Fin 6) :=
  ⟨![0, 3, 1, 4, 2, 5], ![0, 2, 4, 1, 3, 5], by decide, by decide⟩

private lemma det_bordered2 (y : Fin 3 → Pt 2) :
    (Affine.Simplex.borderedVertexMatrix y).det =
      (y 1 0 - y 0 0) * (y 2 1 - y 0 1) - (y 1 1 - y 0 1) * (y 2 0 - y 0 0) := by
  rw [Matrix.det_fin_three]
  have h0 (c : Fin 3) : Affine.Simplex.borderedVertexMatrix y 0 c = 1 :=
    Affine.Simplex.borderedVertexMatrix_zero_apply y c
  have h1 (c : Fin 3) : Affine.Simplex.borderedVertexMatrix y 1 c = y c 0 :=
    Affine.Simplex.borderedVertexMatrix_succ_apply y 0 c
  have h2 (c : Fin 3) : Affine.Simplex.borderedVertexMatrix y 2 c = y c 1 :=
    Affine.Simplex.borderedVertexMatrix_succ_apply y 1 c
  simp only [h0, h1, h2]; ring

private lemma mc26_pos : IsPositiveMatrix mc26 :=
  isPositiveMatrix_momentCurve fun _ _ h ↦ Nat.cast_lt.mpr h

private lemma tri_mc26_det_pos (k : Fin 4) :
    0 < (Affine.Simplex.borderedVertexMatrix (mc26 ∘ triIdx26 k)).det :=
  isPositiveMatrix_iff.mp mc26_pos (triIdx26 k)

private noncomputable def triSimplex (k : Fin 4) : Affine.Simplex ℝ (Pt 2) 2 :=
  ⟨mc26 ∘ triIdx26 k, (Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff _).mp
    (tri_mc26_det_pos k).ne'⟩

private def linSep0 (p : Pt 2) : ℝ := p 1 - 2 * p 0
private def linSep1 (p : Pt 2) : ℝ := p 1 - 6 * p 0 + 8
private def linSep2 (p : Pt 2) : ℝ := p 1 - 4 * p 0

private lemma openSimplex_barycentric (s : Affine.Simplex ℝ (Pt 2) 2) {p : Pt 2}
    (hp : p ∈ s.openSimplex) :
    ∃ c0 c1 c2 : ℝ, 0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ c0 + c1 + c2 = 1 ∧
      p 0 = c0 * s.points 0 0 + c1 * s.points 1 0 + c2 * s.points 2 0 ∧
      p 1 = c0 * s.points 0 1 + c1 * s.points 1 1 + c2 * s.points 2 1 := by
  rw [Affine.Simplex.mem_openSimplex_iff] at hp
  obtain ⟨α, hpos, hsum, hmap⟩ := hp
  refine ⟨1 - (α 0 + α 1), α 0, α 1, ?_, hpos 0, hpos 1, by ring, ?_, ?_⟩
  · rw [Fin.sum_univ_two] at hsum; linarith
  · rw [← hmap, s.coordMap_eq_sum_coordBarycentric, Fin.sum_univ_three,
      Affine.Simplex.coordBarycentric_zero α,
      show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      Affine.Simplex.coordBarycentric_succ α 0, Affine.Simplex.coordBarycentric_succ α 1,
      Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
  · rw [← hmap, s.coordMap_eq_sum_coordBarycentric, Fin.sum_univ_three,
      Affine.Simplex.coordBarycentric_zero α,
      show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      Affine.Simplex.coordBarycentric_succ α 0, Affine.Simplex.coordBarycentric_succ α 1,
      Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]

private lemma tri_sep_signs (k : Fin 4) {p : Pt 2} (hp : p ∈ (triSimplex k).openSimplex) :
    match k with
    | 0 => linSep0 p < 0 ∧ 0 < linSep1 p ∧ linSep2 p < 0
    | 1 => 0 < linSep0 p ∧ linSep1 p < 0 ∧ linSep2 p < 0
    | 2 => 0 < linSep0 p ∧ 0 < linSep1 p ∧ 0 < linSep2 p
    | 3 => 0 < linSep0 p ∧ 0 < linSep1 p ∧ linSep2 p < 0 := by
  obtain ⟨c0, c1, c2, h0, h1, h2, hsum, hp0, hp1⟩ := openSimplex_barycentric (triSimplex k) hp
  have hv0 : (triSimplex k).points 0 = mc26 (triIdx26 k 0) := rfl
  have hv1 : (triSimplex k).points 1 = mc26 (triIdx26 k 1) := rfl
  have hv2 : (triSimplex k).points 2 = mc26 (triIdx26 k 2) := rfl
  fin_cases k <;>
    simp only [triIdx26, OrderEmbedding.coe_ofStrictMono, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, mc26] at hv0 hv1 hv2 <;>
    rw [hv0, hv1, hv2] at hp0 hp1 <;>
    simp only [EuclideanSpace.momentCurve_def, PiLp.toLp_apply, linSep0, linSep1, linSep2,
      hp0, hp1] <;>
    norm_num <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma tri_pairwise_disjoint_openSimplex :
    Pairwise fun i j : Fin 4 ↦ Disjoint (triSimplex i).openSimplex (triSimplex j).openSimplex := by
  intro i j hij; rw [Set.disjoint_iff]; intro p ⟨hi, hj⟩
  have si := tri_sep_signs i hi; have sj := tri_sep_signs j hj
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (dsimp only at si sj; linarith)

private noncomputable def incDet2 (X : Fin 6 → Pt 2) (a b : Fin 5) : ℝ :=
  (X ⟨a.1 + 1, by omega⟩ 0 - X ⟨a.1, by omega⟩ 0) *
    (X ⟨b.1 + 1, by omega⟩ 1 - X ⟨b.1, by omega⟩ 1) -
  (X ⟨a.1 + 1, by omega⟩ 1 - X ⟨a.1, by omega⟩ 1) *
    (X ⟨b.1 + 1, by omega⟩ 0 - X ⟨b.1, by omega⟩ 0)

private lemma tri_sum_det_eq_plSig (X : Fin 6 → Pt 2) :
    ∑ k : Fin 4, (Affine.Simplex.borderedVertexMatrix (X ∘ triIdx26 k)).det =
      plSig (by decide : 1 ≤ 6) X (signedVolWord 2).ofShuffle := by
  rw [plSig_signedVolWord_eq_sum_increments 2 (by decide : 1 ≤ 6) X]
  have hsum_emb : (∑ f : Fin 2 ↪o Fin 5,
      (Matrix.of fun i j : Fin 2 ↦ (X ⟨(f j).1 + 1, by omega⟩ - X ⟨(f j).1, by omega⟩) i).det) =
      ∑ a : Fin 5, ∑ b : Fin 5, if a < b then incDet2 X a b else 0 := by
    have hbij : (∑ f : Fin 2 ↪o Fin 5,
        (Matrix.of fun i j : Fin 2 ↦
          (X ⟨(f j).1 + 1, by omega⟩ - X ⟨(f j).1, by omega⟩) i).det) =
        ∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p ↦ p.1 < p.2),
          incDet2 X p.1 p.2 :=
      Finset.sum_bij (fun f _ ↦ (f 0, f 1))
        (fun f _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.lt_iff_lt.mpr (by decide)⟩)
        (fun f₁ _ f₂ _ heq ↦ RelEmbedding.ext fun r ↦ by
          fin_cases r
          · exact congrArg Prod.fst heq
          · exact congrArg Prod.snd heq)
        (fun p hp ↦ ⟨OrderEmbedding.ofStrictMono ![p.1, p.2] fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;>
              first | exact absurd hab (by decide) | exact (Finset.mem_filter.mp hp).2,
          Finset.mem_univ _, Prod.ext rfl rfl⟩)
        fun f _ ↦ by rw [Matrix.det_fin_two]; simp [incDet2, Matrix.of_apply, PiLp.sub_apply]; ring
    rw [hbij, Finset.sum_filter, Fintype.sum_prod_type]
  rw [hsum_emb, Fin.sum_univ_four]
  simp only [det_bordered2, incDet2, Function.comp_apply, triIdx26,
    OrderEmbedding.coe_ofStrictMono, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.sum_univ_five, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
  norm_num; ring

private lemma tri_iUnion_closedSimplex_eq :
    (⋃ k : Fin 4, (triSimplex k).closedSimplex) = convexHull ℝ (Set.range mc26) := by
  let P : Set (Pt 2) := convexHull ℝ (Set.range mc26)
  let K : Set (Pt 2) := ⋃ k : Fin 4, (triSimplex k).closedSimplex
  have hP_fin : MeasureTheory.volume P ≠ ⊤ :=
    ((Set.finite_range mc26).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  have hKP : K ⊆ P := Set.iUnion_subset fun k ↦ by
    rw [Affine.Simplex.closedSimplex_def]
    exact convexHull_mono (Set.range_comp_subset_range (triIdx26 k) mc26)
  have hKclosed : IsClosed K :=
    isClosed_iUnion_of_finite fun k ↦ (triSimplex k).isClosed_closedSimplex
  have hdisj : ∀ i j : Fin 4, i ≠ j →
      MeasureTheory.volume ((triSimplex i).closedSimplex ∩ (triSimplex j).closedSimplex) = 0 :=
    fun i j hij ↦ Convex.aedisjoint_of_disjoint_interior (triSimplex i).convex_closedSimplex
      (triSimplex j).convex_closedSimplex (by
        rw [← Affine.Simplex.openSimplex_def, ← Affine.Simplex.openSimplex_def]
        exact tri_pairwise_disjoint_openSimplex hij)
  have hvolK : MeasureTheory.volume.real K = MeasureTheory.volume.real P := by
    rw [Affine.Simplex.volume_real_iUnion_eq_sum_of_null_inter MeasureTheory.volume
        (fun k ↦ (triSimplex k).closedSimplex)
        (fun k ↦ (triSimplex k).isClosed_closedSimplex.measurableSet)
        (fun k ↦ (triSimplex k).isCompact_closedSimplex.measure_lt_top.ne) hdisj]
    have hsum : ∑ k : Fin 4, MeasureTheory.volume.real (triSimplex k).closedSimplex =
        (Nat.factorial 2 : ℝ)⁻¹ *
          ∑ k : Fin 4, (Affine.Simplex.borderedVertexMatrix (mc26 ∘ triIdx26 k)).det := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Affine.Simplex.volume_real_closedSimplex_eq_volume,
        Affine.Simplex.volume_eq_factorial_inv_abs_det_bordered,
        show (triSimplex k).points = mc26 ∘ triIdx26 k from rfl,
        abs_of_pos (tri_mc26_det_pos k)]
    rw [hsum, tri_sum_det_eq_plSig,
      plSig_signedVolWord_eq_volume_of_isPositive (by decide) (by decide)
        (isPositiveMatrix_iff.mp mc26_pos),
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 2)), one_mul]
  have hint_sub : interior P ⊆ K := by
    intro p hp; by_contra hpK; let U : Set (Pt 2) := interior P \ K
    have hU_pos : 0 < MeasureTheory.volume.real U := by
      have hpos := (isOpen_interior.sdiff hKclosed).measure_pos MeasureTheory.volume ⟨p, hp, hpK⟩
      have hfin : MeasureTheory.volume U ≠ ⊤ :=
        lt_of_le_of_lt (MeasureTheory.measure_mono (Set.sdiff_subset.trans interior_subset))
          hP_fin.lt_top |>.ne
      exact MeasureTheory.measureReal_def MeasureTheory.volume U ▸ ENNReal.toReal_pos hpos.ne' hfin
    have hle : MeasureTheory.volume.real (U ∪ K) ≤ MeasureTheory.volume.real P :=
      MeasureTheory.measureReal_mono (Set.union_subset (Set.sdiff_subset.trans interior_subset) hKP)
        hP_fin
    have hadd : MeasureTheory.volume.real (U ∪ K) =
        MeasureTheory.volume.real U + MeasureTheory.volume.real K :=
      MeasureTheory.measureReal_union disjoint_sdiff_self_left hKclosed.measurableSet
        (lt_of_le_of_lt (MeasureTheory.measure_mono (Set.sdiff_subset.trans interior_subset))
          hP_fin.lt_top |>.ne)
        (lt_of_le_of_lt (MeasureTheory.measure_mono hKP) hP_fin.lt_top |>.ne)
    linarith
  have hP_ne : (interior P).Nonempty := by
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, top_le_iff.symm]
    refine le_trans ?_ (affineSpan_mono ℝ (Set.range_comp_subset_range (triIdx26 0) mc26))
    exact (((Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff _).mp
      (tri_mc26_det_pos 0).ne').affineSpan_eq_top_iff_card_eq_finrank_add_one (V := Pt 2)).mpr
        (by simp) |>.ge
  have hPclosed : IsClosed P := ((Set.finite_range mc26).isCompact_convexHull (𝕜 := ℝ)).isClosed
  refine Set.Subset.antisymm hKP ?_
  calc P = closure P := hPclosed.closure_eq.symm
    _ = closure (interior P) := (Convex.closure_interior_eq_closure_of_nonempty_interior
          (convex_convexHull ℝ _) hP_ne).symm
    _ ⊆ closure K := closure_mono hint_sub
    _ = K := hKclosed.closure_eq

/-- **Erratum 3 (Proof step at L484)**: for the positive `6`-point moment-curve configuration
`mc26`, there exist a geometric triangulation `triSimplex` of `conv(mc26)` (`⋃ k, s_k = P`,
disjoint open simplices) and `σ ∉ posMatStab 2 6` whose signed-area sum has a negative simplex
minor `(permPts σ mc26 ∘ f 3)` yet equals `2! * volume(P)` identically rather than being strictly
smaller (`L484`). -/
theorem proof_step_vol_prime_not_strict :
    ∃ (x : Fin 6 → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin 6))
      (f : Fin 4 → Fin 3 ↪o Fin 6)
      (s : Fin 4 → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2),
      IsPositiveMatrix x ∧
      σ ∉ posMatStab 2 6 ∧
      (∀ k : Fin 4, (s k).points = x ∘ f k) ∧
      Pairwise (fun i j ↦ Disjoint (s i).openSimplex (s j).openSimplex) ∧
      (⋃ k : Fin 4, (s k).closedSimplex) = convexHull ℝ (Set.range x) ∧
      (∃ k₀ : Fin 4, (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f k₀)).det < 0) ∧
      (∀ y : Fin 6 → EuclideanSpace ℝ (Fin 2),
        ∑ k : Fin 4, (Affine.Simplex.borderedVertexMatrix (y ∘ f k)).det =
          plSig (by decide : 1 ≤ 6) y (signedVolWord 2).ofShuffle) ∧
      ∑ k : Fin 4, (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f k)).det =
        (Nat.factorial 2 : ℝ) * MeasureTheory.volume.real (convexHull ℝ (Set.range x)) := by
  have htri_inv : ∀ k : Fin 6, triSigma⁻¹ k = (![0, 2, 4, 1, 3, 5] : Fin 6 → Fin 6) k := by
    decide
  have hneg : (Affine.Simplex.borderedVertexMatrix (permPts triSigma mc26 ∘ triIdx26 3)).det =
      -12 := by
    rw [det_bordered2]
    simp only [Function.comp_apply, permPts_apply, htri_inv, triIdx26,
      OrderEmbedding.coe_ofStrictMono, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, mc26, EuclideanSpace.momentCurve_apply]
    norm_num
  have hnot : triSigma ∉ posMatStab 2 6 := fun hmem ↦ by
    have hp := isPositiveMatrix_iff.mp ((mem_posMatStab_iff.mp hmem) mc26 mc26_pos) (triIdx26 3)
    linarith
  have hsum_perm : ∑ k : Fin 4,
      (Affine.Simplex.borderedVertexMatrix (permPts triSigma mc26 ∘ triIdx26 k)).det =
      (Nat.factorial 2 : ℝ) * MeasureTheory.volume.real (convexHull ℝ (Set.range mc26)) := by
    rw [tri_sum_det_eq_plSig,
      ← plSig_signedVolWord_eq_volume_of_isPositive (by decide) (by decide)
        (isPositiveMatrix_iff.mp mc26_pos),
      ← tri_sum_det_eq_plSig, ← tri_sum_det_eq_plSig, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [det_bordered2, Function.comp_apply, permPts_apply, htri_inv, triIdx26,
      OrderEmbedding.coe_ofStrictMono, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, mc26, EuclideanSpace.momentCurve_apply]
    norm_num
  exact ⟨mc26, triSigma, triIdx26, triSimplex, mc26_pos, hnot, fun _ ↦ rfl,
    tri_pairwise_disjoint_openSimplex, tri_iUnion_closedSimplex_eq, ⟨3, by linarith⟩,
    tri_sum_det_eq_plSig, hsum_perm⟩

end TriangulationProofStepErrata

/-! ### 5. Failures of `prop:eq rel on pwl` (`L463–469`) and inline corollary (`L492–494`) -/

section VolStabAndInlineCorollaryErrata

/-- **Erratum 4 (`prop:eq rel on pwl`, L463–469, `d = 1`, `n ≥ 4`)**: `Equiv.swap 1 2` fixes
`vol₁` for every `x : Fin n → ℝ¹` yet does not lie in `posMatStab 1 n = ⊥`, so no nonempty set
`O ⊆ (ℝ¹)^n` can satisfy `prop:eq rel on pwl`. -/
theorem not_prop_eq_rel_on_pwl_one {n : ℕ} (hn : 4 ≤ n) :
    (∃ σ ∈ volStab 1 n, σ ∉ posMatStab 1 n) ∧
    ¬ ∃ O : Set (Fin n × Fin 1 → ℝ), O.Nonempty ∧ ∀ z ∈ O,
      let x : Fin n → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 fun j ↦ z (i, j)
      ∀ σ : Equiv.Perm (Fin n),
        plSig (by omega : 1 ≤ n) (permPts σ x) (signedVolWord 1).ofShuffle =
          plSig (by omega : 1 ≤ n) x (signedVolWord 1).ofShuffle ↔ σ ∈ posMatStab 1 n := by
  let i1 : Fin n := ⟨1, by omega⟩; let i2 : Fin n := ⟨2, by omega⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap i1 i2
  have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i1, i2]; omega)
  have hsw_mem : sw ∈ volStab 1 n := by
    rw [mem_volStab_one_iff (by omega)]
    exact ⟨Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [i1]; omega))
        (Fin.ne_of_val_ne (by dsimp [i2]; omega)),
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [i1]; omega))
        (Fin.ne_of_val_ne (by dsimp [i2]; omega))⟩
  have hsw_not : sw ∉ posMatStab 1 n := fun hmem ↦ by
    rw [posMatStab_one_eq_bot n, Subgroup.mem_bot] at hmem
    exact h12 (by simpa [sw] using congrArg (fun τ : Equiv.Perm (Fin n) ↦ τ i1) hmem |>.symm)
  refine ⟨⟨sw, hsw_mem, hsw_not⟩, ?_⟩
  rintro ⟨O, ⟨z, hz⟩, hO⟩
  exact hsw_not ((hO z hz sw).mp ((mem_volStab_iff_plSig (by omega : 1 ≤ n)).mp hsw_mem _))

/-- **Erratum 5 (`prop:eq rel on pwl`, L463–469, odd `d ≥ 3`, `Odd ((d+1)/2)`, `n ≥ d + 3`)**:
`Equiv.swap 0 (n - 1) * Fin.revPerm ∈ volStab d n \ posMatStab d n`, so no nonempty set `O` can
satisfy `prop:eq rel on pwl`. -/
theorem not_prop_eq_rel_on_pwl_odd_ge {d n : ℕ} (hd3 : 3 ≤ d) (hd : Odd d)
    (hdiv : Odd ((d + 1) / 2)) (hdn : d + 3 ≤ n) :
    (∃ σ ∈ volStab d n, σ ∉ posMatStab d n) ∧
    ¬ ∃ O : Set (Fin n × Fin d → ℝ), O.Nonempty ∧ ∀ z ∈ O,
      let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun j ↦ z (i, j)
      ∀ σ : Equiv.Perm (Fin n),
        plSig (by omega : 1 ≤ n) (permPts σ x) (signedVolWord d).ofShuffle =
          plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle ↔ σ ∈ posMatStab d n := by
  let g : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ * Fin.revPerm
  have hg_mem : g ∈ volStab d n := by
    rw [volStab_odd_ge_odd_eq (by omega) hd hdn hdiv]; exact Subgroup.mem_zpowers _
  have hg_ne : g ≠ 1 := fun h1 ↦ by
    have hval := congrArg (fun τ : Equiv.Perm (Fin n) ↦ (τ ⟨1, by omega⟩).1) h1
    simp only [g, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Fin.revPerm_apply] at hval
    have hr : (⟨1, by omega⟩ : Fin n).rev = ⟨n - 2, by omega⟩ := Fin.ext (by simp)
    rw [hr, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega))] at hval
    dsimp at hval; omega
  have hg_not : g ∉ posMatStab d n := by
    rw [posMatStab_odd_ge_odd hd hdn hdiv, Subgroup.mem_bot]; exact hg_ne
  refine ⟨⟨g, hg_mem, hg_not⟩, ?_⟩
  rintro ⟨O, ⟨z, hz⟩, hO⟩
  exact hg_not ((hO z hz g).mp ((mem_volStab_iff_plSig (by omega : 1 ≤ n)).mp hg_mem _))

private abbrev AltCut5 (m p q : ℕ) :=
  { c : Fin (m + 1) → Fin (p + q + 1) //
    Monotone c ∧ c 0 = 0 ∧ c (Fin.last m) = Fin.last (p + q) }

private lemma altCut5_add_lt {m p q : ℕ} (c : AltCut5 m p q) (i : Fin m)
    (r : Fin ((c.1 i.succ).1 - (c.1 i.castSucc).1)) : (c.1 i.castSucc).1 + r.1 < p + q := by
  have h1 := c.2.1 (Fin.castSucc_le_succ i); have h2 := c.2.1 (Fin.le_last i.succ)
  rw [c.2.2.2] at h2; have := r.isLt; simp only [Fin.le_def, Fin.val_last] at h1 h2; omega

private lemma fin_append_lt5 {α : Type*} {p q : ℕ} (u : Fin p → α) (v : Fin q → α) {idx : ℕ}
    (h : idx < p + q) : Fin.append u v ⟨idx, h⟩ =
      if hp : idx < p then u ⟨idx, hp⟩ else v ⟨idx - p, by omega⟩ := by
  split_ifs with hp
  · exact Fin.append_left u v ⟨idx, hp⟩
  · rw [show (⟨idx, h⟩ : Fin (p + q)) = Fin.natAdd p ⟨idx - p, by omega⟩ from
      Fin.ext (by simp; omega), Fin.append_right]

private noncomputable def cutStep5 {d m p q : ℕ} (x : Fin (m + 1) → Pt d) (F : Fin (p + q) → Fin d)
    (c : AltCut5 m p q) (i : Fin m) : ℝ :=
  (((c.1 i.succ).1 - (c.1 i.castSucc).1).factorial : ℝ)⁻¹ *
    ∏ r : Fin ((c.1 i.succ).1 - (c.1 i.castSucc).1),
      (x i.succ - x i.castSucc) (F ⟨(c.1 i.castSucc).1 + r.1, altCut5_add_lt c i r⟩)

private noncomputable def cutTerm5 {d m p q : ℕ} (x : Fin (m + 1) → Pt d) (f : Fin p → Fin d)
    (g : Fin q → Fin d) (c : AltCut5 m p q) : ℝ :=
  ∑ σ : Equiv.Perm (Fin p), ∑ τ : Equiv.Perm (Fin q), (Equiv.Perm.sign σ : ℝ) *
    (Equiv.Perm.sign τ : ℝ) * ∏ i : Fin m, cutStep5 x (Fin.append (f ∘ σ) (g ∘ τ)) c i

private lemma plSig_concatWords_signedVolAt {d m p q : ℕ} (x : Fin (m + 1) → Pt d)
    (f : Fin p → Fin d) (g : Fin q → Fin d) :
    plSig (by omega : 1 ≤ m + 1) x (concatWords (signedVolAt f) (signedVolAt g)).ofShuffle =
      ∑ c : AltCut5 m p q, cutTerm5 x f g c := by
  rw [plSig_def]
  change polygonalSignature (fun j : Fin (m + 1) ↦ x (j.cast rfl)) _ = _
  rw [ofShuffle_concatWords, ofShuffle_signedVolAt, ofShuffle_signedVolAt, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum, Units.smul_def, smul_mul_assoc, mul_smul_comm, map_zsmul,
    zsmul_eq_mul, tensorWord_append, tensorWord_def,
    PathSignature.pathSignature_polygonalPath_apply_eq_sum, coordDual_apply, Finset.mul_sum]
  conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun σ _ ↦
    Finset.sum_congr rfl fun τ _ ↦ by
      dsimp only [cutTerm5, cutStep5]; simp_rw [mul_assoc]; rfl

private def segL5 {m p q : ℕ} (c : AltCut5 m p q) (i : Fin m) : ℕ :=
  min (c.1 i.succ).1 p - min (c.1 i.castSucc).1 p

private def segR5 {m p q : ℕ} (c : AltCut5 m p q) (i : Fin m) : ℕ :=
  max (c.1 i.succ).1 p - max (c.1 i.castSucc).1 p

private lemma sum_fin_sub5 : ∀ {m : ℕ} (h : Fin (m + 1) → ℕ), Monotone h →
    ∑ i : Fin m, (h i.succ - h i.castSucc) = h (Fin.last m) - h 0
  | 0, _, _ => by simp [Fin.last_zero]
  | m + 1, h, hm => by
    rw [Fin.sum_univ_castSucc]; simp_rw [← Fin.castSucc_succ]
    rw [sum_fin_sub5 (fun i ↦ h i.castSucc) fun _ _ hab ↦ hm (Fin.castSucc_le_castSucc_iff.mpr hab),
      Fin.castSucc_zero, Fin.succ_last, show Fin.last m.succ = Fin.last (m + 1) from rfl]
    have h1 := hm (Fin.zero_le (Fin.last m).castSucc)
    have h2 := hm (Fin.le_last (Fin.last m).castSucc); omega

private lemma sum_segL5_eq {m p q : ℕ} (c : AltCut5 m p q) : ∑ i : Fin m, segL5 c i = p := by
  have hs := sum_fin_sub5 (fun j ↦ min (c.1 j).1 p) fun _ _ hij ↦ min_le_min (c.2.1 hij) le_rfl
  simp only [c.2.2.1, c.2.2.2, Fin.val_zero, Fin.val_last] at hs; simp [segL5, hs]

private lemma sum_segR5_eq {m p q : ℕ} (c : AltCut5 m p q) : ∑ i : Fin m, segR5 c i = q := by
  have hs := sum_fin_sub5 (fun j ↦ max (c.1 j).1 p) fun _ _ hij ↦ max_le_max (c.2.1 hij) le_rfl
  simp only [c.2.2.1, c.2.2.2, Fin.val_zero, Fin.val_last] at hs; simp [segR5, hs]

private def swapIdx5 (a idx : ℕ) : ℕ := if idx = a then a + 1 else if idx = a + 1 then a else idx

private lemma cutProd_swapIdx5 {d m p q : ℕ} (x : Fin (m + 1) → Pt d) (F₁ F₂ : Fin (p + q) → Fin d)
    (c : AltCut5 m p q) {i₀ : Fin m} {a : ℕ}
    (ha : (c.1 i₀.castSucc).1 ≤ a ∧ a + 1 < (c.1 i₀.succ).1) (hF : ∀ idx (h : idx < p + q),
      F₂ ⟨idx, h⟩ = F₁ ⟨swapIdx5 a idx, by dsimp [swapIdx5]; split_ifs <;> omega⟩) :
    (∏ i : Fin m, cutStep5 x F₂ c i) = ∏ i : Fin m, cutStep5 x F₁ c i := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [cutStep5]; congr 1
  by_cases hi : i = i₀
  · subst hi; let d₀ := (c.1 i.castSucc).1
    let r0 : Fin ((c.1 i.succ).1 - d₀) := ⟨a - d₀, by omega⟩
    let r1 : Fin ((c.1 i.succ).1 - d₀) := ⟨a + 1 - d₀, by omega⟩
    refine Fintype.prod_equiv (Equiv.swap r0 r1) _ _ fun r ↦ ?_
    rw [hF]; refine congrArg (fun idx ↦ (x i.succ - x i.castSucc) (F₁ idx)) (Fin.ext ?_)
    dsimp only [swapIdx5]; rcases eq_or_ne r r0 with rfl | hr0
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
      (Fin.ext (by dsimp [swapIdx5]; rw [ite_eq_right hneq.1, ite_eq_right hneq.2]))

private lemma sum_perm_swap_mul_eq_zero5 {α : Type*} [Fintype α] [DecidableEq α] {sw : Equiv.Perm α}
    (hsw : Equiv.Perm.sign sw = -1) (g : Equiv.Perm α → ℝ) (hg : ∀ σ, g (σ * sw) = g σ) :
    ∑ σ, (Equiv.Perm.sign σ : ℝ) * g σ = 0 := by
  have h : ∑ σ, (Equiv.Perm.sign σ : ℝ) * g σ = -∑ σ, (Equiv.Perm.sign σ : ℝ) * g σ := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight sw)]
    simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, hsw, Units.val_neg, Int.cast_neg,
      mul_neg, mul_one, neg_mul, hg, Finset.sum_neg_distrib]
  linarith

private lemma cutTerm5_eq_zero_of_two_le_segL {d m p q : ℕ} (x : Fin (m + 1) → Pt d)
    (f : Fin p → Fin d) (g : Fin q → Fin d) {c : AltCut5 m p q} {i₀ : Fin m}
    (hi₀ : 2 ≤ segL5 c i₀) : cutTerm5 x f g c = 0 := by
  dsimp only [segL5] at hi₀; let a := (c.1 i₀.castSucc).1
  let sw : Equiv.Perm (Fin p) := Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩
  have hsw : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by simp))
  dsimp only [cutTerm5]; rw [Finset.sum_comm]; simp_rw [mul_assoc]
  refine Finset.sum_eq_zero fun τ _ ↦ sum_perm_swap_mul_eq_zero5 hsw _ fun σ ↦ congrArg _ ?_
  refine cutProd_swapIdx5 (i₀ := i₀) x (Fin.append (f ∘ σ) (g ∘ τ))
    (Fin.append (f ∘ ⇑(σ * sw)) (g ∘ τ)) c ⟨le_rfl, by omega⟩ fun idx hidx ↦ ?_
  rw [fin_append_lt5 _ _ hidx, fin_append_lt5 _ _ (by dsimp [swapIdx5]; split_ifs <;> omega)]
  by_cases hlt : idx < p
  · rw [dite_eq_left hlt, dite_eq_left (by dsimp [swapIdx5]; split_ifs <;> omega)]
    refine congrArg (fun k ↦ f (σ k)) (Fin.ext ?_); change (sw ⟨idx, hlt⟩).1 = swapIdx5 a idx
    dsimp [sw, swapIdx5]; rw [Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff]
  · rw [dite_eq_right hlt, dite_eq_right (by dsimp [swapIdx5]; split_ifs <;> omega)]
    exact congrArg (fun k ↦ g (τ k)) (Fin.ext (by dsimp [swapIdx5]; split_ifs <;> omega))

private lemma cutTerm5_eq_zero_of_two_le_segR {d m p q : ℕ} (x : Fin (m + 1) → Pt d)
    (f : Fin p → Fin d) (g : Fin q → Fin d) {c : AltCut5 m p q} {i₀ : Fin m}
    (hi₀ : 2 ≤ segR5 c i₀) : cutTerm5 x f g c = 0 := by
  dsimp only [segR5] at hi₀; have hmono := c.2.1 (Fin.castSucc_le_succ i₀)
  have hle_b := c.2.1 (Fin.le_last i₀.succ); rw [c.2.2.2] at hle_b
  simp only [Fin.le_def, Fin.val_last] at hmono hle_b; let a := max (c.1 i₀.castSucc).1 p
  have ha2 : a + 1 < (c.1 i₀.succ).1 := by dsimp [a]; by_cases h : (c.1 i₀.succ).1 ≤ p <;> omega
  let sw : Equiv.Perm (Fin q) := Equiv.swap ⟨a - p, by omega⟩ ⟨a + 1 - p, by omega⟩
  have hsw : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by dsimp; omega))
  dsimp only [cutTerm5]; simp_rw [mul_assoc, ← Finset.mul_sum]
  refine Finset.sum_eq_zero fun σ _ ↦
    mul_eq_zero_of_right _ (sum_perm_swap_mul_eq_zero5 hsw _ fun τ ↦ ?_)
  refine cutProd_swapIdx5 (i₀ := i₀) x (Fin.append (f ∘ σ) (g ∘ τ))
    (Fin.append (f ∘ σ) (g ∘ ⇑(τ * sw))) c ⟨le_max_left _ _, ha2⟩ fun idx hidx ↦ ?_
  rw [fin_append_lt5 _ _ hidx, fin_append_lt5 _ _ (by dsimp [swapIdx5]; split_ifs <;> omega)]
  by_cases hlt : idx < p
  · rw [dite_eq_left hlt, dite_eq_left (by dsimp [swapIdx5]; split_ifs <;> omega)]
    exact congrArg (fun k ↦ f (σ k)) (Fin.ext (by dsimp [swapIdx5]; split_ifs <;> omega))
  · rw [dite_eq_right hlt, dite_eq_right (by dsimp [swapIdx5]; split_ifs <;> omega)]
    refine congrArg (fun k ↦ g (τ k)) (Fin.ext ?_); change (sw ⟨idx - p, _⟩).1 = swapIdx5 a idx - p
    dsimp [sw, swapIdx5]; rw [Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private lemma card_SL_SR_le5 {m p q : ℕ} (c : AltCut5 m p q) (hL : ∀ i : Fin m, segL5 c i ≤ 1)
    (hR : ∀ i : Fin m, segR5 c i ≤ 1) :
    let SL := Finset.univ.filter fun i : Fin m ↦ segL5 c i = 1
    let SR := Finset.univ.filter fun i : Fin m ↦ segR5 c i = 1
    SL.card = p ∧ SR.card = q ∧ (∀ i ∈ SL, ∀ j ∈ SR, i ≤ j) ∧
      (SL ∩ SR).card ≤ 1 ∧ (SL ∪ SR).card ≤ m := by
  intro SL SR
  have hcL : SL.card = p := by
    rw [← sum_segL5_eq c, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by have := hL i; split_ifs <;> omega
  have hcR : SR.card = q := by
    rw [← sum_segR5_eq c, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by have := hR i; split_ifs <;> omega
  have hord : ∀ i ∈ SL, ∀ j ∈ SR, i ≤ j := fun i hi j hj ↦ by
    have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hj).2
    dsimp [segL5, segR5] at *; by_contra hlt; push Not at hlt
    have hle := c.2.1 (Fin.succ_le_castSucc_iff.mpr hlt); simp only [Fin.le_def] at hle; omega
  exact ⟨hcL, hcR, hord, Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ ↦ le_antisymm
    (hord i₁ (Finset.mem_inter.mp h₁).1 i₂ (Finset.mem_inter.mp h₂).2)
    (hord i₂ (Finset.mem_inter.mp h₂).1 i₁ (Finset.mem_inter.mp h₁).2),
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)⟩

private lemma plSig_concatWords_signedVolAt_eq_zero_of_lt {d m p q : ℕ} (hlt : m + 1 < p + q)
    (x : Fin (m + 1) → Pt d) (f : Fin p → Fin d) (g : Fin q → Fin d) :
    plSig (by omega : 1 ≤ m + 1) x (concatWords (signedVolAt f) (signedVolAt g)).ofShuffle = 0 := by
  rw [plSig_concatWords_signedVolAt]; refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hL : ∀ i, segL5 c i ≤ 1
  · by_cases hR : ∀ i, segR5 c i ≤ 1
    · have ⟨hcL, hcR, _, hin, hun⟩ := card_SL_SR_le5 c hL hR
      have := Finset.card_union_add_card_inter (Finset.univ.filter fun i : Fin m ↦ segL5 c i = 1)
        (Finset.univ.filter fun i : Fin m ↦ segR5 c i = 1); omega
    · push Not at hR; obtain ⟨i₀, hi₀⟩ := hR; exact cutTerm5_eq_zero_of_two_le_segR x f g hi₀
  · push Not at hL; obtain ⟨i₀, hi₀⟩ := hL; exact cutTerm5_eq_zero_of_two_le_segL x f g hi₀

private def splitCutSucc5 (p' q' : ℕ) : AltCut5 (p' + 1 + q') (p' + 1) (q' + 1) :=
  ⟨fun j ↦ if j.1 ≤ p' then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩,
    fun a b hab ↦ by simp only [Fin.le_def] at hab ⊢; split_ifs <;> dsimp <;> omega,
    Fin.ext (by simp),
    Fin.ext (by dsimp only; split_ifs with h <;> simp only [Fin.val_last] at h ⊢ <;> omega)⟩

private lemma cutFactor_one5 {d m p q : ℕ} (x : Fin (m + 1) → Pt d) (v : Fin (p + q) → Fin d)
    (c : AltCut5 m p q) (k : Fin m) {a : ℕ} (ha : (c.1 k.castSucc).1 = a)
    (hb : (c.1 k.succ).1 = a + 1) (hlt : a < p + q) :
    cutStep5 x v c k = (x k.succ - x k.castSucc) (v ⟨a, hlt⟩) := by
  have hd : (c.1 k.succ).1 - (c.1 k.castSucc).1 = 1 := by omega
  dsimp only [cutStep5]; rw [← Fintype.prod_equiv (finCongr hd).symm (fun r : Fin 1 ↦
    (x k.succ - x k.castSucc) (v ⟨(c.1 k.castSucc).1 + r.1, by omega⟩)) _ (fun _ ↦ rfl),
    Fin.prod_univ_one, hd, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  exact congrArg (fun idx ↦ (x k.succ - x k.castSucc) (v idx)) (Fin.ext (by simp [ha]))

private lemma cutFactor_two5 {d m p q : ℕ} (x : Fin (m + 1) → Pt d) (v : Fin (p + q) → Fin d)
    (c : AltCut5 m p q) (k : Fin m) {a : ℕ} (ha : (c.1 k.castSucc).1 = a)
    (hb : (c.1 k.succ).1 = a + 2) (hlt : a + 1 < p + q) :
    cutStep5 x v c k = (2 : ℝ)⁻¹ * (x k.succ - x k.castSucc) (v ⟨a, by omega⟩) *
      (x k.succ - x k.castSucc) (v ⟨a + 1, hlt⟩) := by
  have hd : (c.1 k.succ).1 - (c.1 k.castSucc).1 = 2 := by omega
  dsimp only [cutStep5]; rw [← Fintype.prod_equiv (finCongr hd).symm (fun r : Fin 2 ↦
    (x k.succ - x k.castSucc) (v ⟨(c.1 k.castSucc).1 + r.1, by omega⟩)) _ (fun _ ↦ rfl),
    Fin.prod_univ_two, hd, show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat, mul_assoc]
  congr 1; refine congrArg₂ (· * ·) ?_ ?_ <;>
    exact congrArg (fun idx ↦ (x k.succ - x k.castSucc) (v idx)) (Fin.ext (by simp [ha]))

private lemma plSig_concatWords_signedVolAt_splitCutSucc {d p' q' : ℕ}
    (x : Fin ((p' + 1) + (q' + 1)) → Pt d) (f : Fin (p' + 1) → Fin d) (g : Fin (q' + 1) → Fin d) :
    plSig (by omega : 1 ≤ (p' + 1) + (q' + 1)) x
        (concatWords (signedVolAt f) (signedVolAt g)).ofShuffle =
      cutTerm5 x f g (splitCutSucc5 p' q') := by
  rw [plSig_concatWords_signedVolAt]
  refine Finset.sum_eq_single (splitCutSucc5 p' q') ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
  intro c _ hc; by_cases hL : ∀ i, segL5 c i ≤ 1
  · by_cases hR : ∀ i, segR5 c i ≤ 1
    · exfalso; apply hc; obtain ⟨hcL, hcR, hord, hin, hun⟩ := card_SL_SR_le5 c hL hR
      let SL := Finset.univ.filter fun i : Fin (p' + 1 + q') ↦ segL5 c i = 1
      let SR := Finset.univ.filter fun i : Fin (p' + 1 + q') ↦ segR5 c i = 1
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
      have hsL (i : Fin (p' + 1 + q')) : segL5 c i = if i.1 ≤ p' then 1 else 0 := by
        have hm : i ∈ SL ↔ i.1 ≤ p' := by rw [heqL, Finset.mem_Iic, Fin.le_def, hi₀_val]
        have := hL i; split_ifs with h
        · exact (Finset.mem_filter.mp (hm.mpr h)).2
        · by_contra; exact h (hm.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
      have hsR (i : Fin (p' + 1 + q')) : segR5 c i = if p' ≤ i.1 then 1 else 0 := by
        have hm : i ∈ SR ↔ p' ≤ i.1 := by rw [heqR, Finset.mem_Ici, Fin.le_def, hi₀_val]
        have := hR i; split_ifs with h
        · exact (Finset.mem_filter.mp (hm.mpr h)).2
        · by_contra; exact h (hm.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
      ext j; induction j using Fin.induction with
      | zero => simp [c.2.2.1, splitCutSucc5]
      | succ k ih =>
        have hk := c.2.1 (Fin.castSucc_le_succ k); simp only [Fin.le_def] at hk
        have hstep : (c.1 k.succ).1 - (c.1 k.castSucc).1 = segL5 c k + segR5 c k := by
          dsimp [segL5, segR5]; omega
        rw [Nat.eq_add_of_sub_eq hk hstep, ih, hsL, hsR]; dsimp [splitCutSucc5]
        rcases lt_trichotomy k.1 p' with h | h | h <;> split_ifs <;> dsimp <;> omega
    · push Not at hR; obtain ⟨i₀, hi₀⟩ := hR; exact cutTerm5_eq_zero_of_two_le_segR _ f g hi₀
  · push Not at hL; obtain ⟨i₀, hi₀⟩ := hL; exact cutTerm5_eq_zero_of_two_le_segL _ f g hi₀

private lemma plSig_concatWords_signedVolAt_eq_det_succ {d p' q' : ℕ}
    (x : Fin ((p' + 1) + (q' + 1)) → Pt d) (f : Fin (p' + 1) → Fin d) (g : Fin (q' + 1) → Fin d) :
    plSig (by omega : 1 ≤ (p' + 1) + (q' + 1)) x
        (concatWords (signedVolAt f) (signedVolAt g)).ofShuffle =
      (2 : ℝ)⁻¹ * (Matrix.of fun i j : Fin (p' + 1) ↦
          (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) (f j)).det *
        (Matrix.of fun i j : Fin (q' + 1) ↦
          (x ⟨p' + i.1 + 1, by omega⟩ - x ⟨p' + i.1, by omega⟩) (g j)).det := by
  have hprod_split (σ : Equiv.Perm (Fin (p' + 1))) (τ : Equiv.Perm (Fin (q' + 1))) :
      (∏ i : Fin (p' + 1 + q'),
        cutStep5 x (Fin.append (f ∘ σ) (g ∘ τ)) (splitCutSucc5 p' q') i) = (2 : ℝ)⁻¹ *
        (∏ i : Fin (p' + 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) (f (σ i))) *
        (∏ j : Fin (q' + 1), (x ⟨p' + j.1 + 1, by omega⟩ - x ⟨p' + j.1, by omega⟩) (g (τ j))) := by
    let F := Fin.append (f ∘ σ) (g ∘ τ); let c := splitCutSucc5 p' q'
    change (∏ i : Fin (p' + 1 + q'), cutStep5 x F c i) = _
    rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
    have hL : (∏ i : Fin p', cutStep5 x F c (Fin.castAdd q' i.castSucc)) =
        ∏ i : Fin p', (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) (f (σ i.castSucc)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [cutFactor_one5 x _ c _ (by simp [c, splitCutSucc5, show i.1 ≤ p' by omega])
            (by simp [c, splitCutSucc5, show i.1 + 1 ≤ p' by omega])
            (by omega : i.1 < p' + 1 + (q' + 1))]
        dsimp only [F]; rw [fin_append_lt5, dite_eq_left (by omega : i.1 < p' + 1)]; rfl
    have hM : cutStep5 x F c (Fin.castAdd q' (Fin.last p')) = (2 : ℝ)⁻¹ *
        (x ⟨p' + 1, by omega⟩ - x ⟨p', by omega⟩) (f (σ (Fin.last p'))) *
        (x ⟨p' + 1, by omega⟩ - x ⟨p', by omega⟩) (g (τ 0)) := by
      rw [cutFactor_two5 x _ c _ (by simp [c, splitCutSucc5])
          (by simp [c, splitCutSucc5, show ¬ p' + 1 ≤ p' by omega])
          (by omega : p' + 1 < p' + 1 + (q' + 1))]
      dsimp only [F]; rw [fin_append_lt5, fin_append_lt5, dite_eq_left (by omega : p' < p' + 1),
        dite_eq_right (by omega : ¬ p' + 1 < p' + 1),
        show (Fin.castAdd q' (Fin.last p')).castSucc = ⟨p', by omega⟩ from Fin.ext (by simp),
        show (Fin.castAdd q' (Fin.last p')).succ = ⟨p' + 1, by omega⟩ from Fin.ext (by simp)]
      congr 1; exact congrArg (fun a ↦ (x ⟨p' + 1, by omega⟩ - x ⟨p', by omega⟩) (g (τ a)))
        (Fin.ext (by simp))
    have hT : (∏ j : Fin q', cutStep5 x F c (Fin.natAdd (p' + 1) j)) = ∏ j : Fin q',
        (x ⟨p' + j.succ.1 + 1, by omega⟩ - x ⟨p' + j.succ.1, by omega⟩) (g (τ j.succ)) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [cutFactor_one5 x _ c _
            (by dsimp [c, splitCutSucc5]; rw [ite_eq_right (by simp; omega)]; simp; omega)
            (by dsimp [c, splitCutSucc5]; rw [ite_eq_right (by simp; omega)]; simp; omega)
            (by omega : p' + j.1 + 2 < p' + 1 + (q' + 1))]
        dsimp only [F]; rw [fin_append_lt5, dite_eq_right (by omega : ¬ p' + j.1 + 2 < p' + 1),
          show (Fin.natAdd (p' + 1) j).castSucc = ⟨p' + j.succ.1, by omega⟩ from
            Fin.ext (by simp; omega),
          show (Fin.natAdd (p' + 1) j).succ = ⟨p' + j.succ.1 + 1, by omega⟩ from
            Fin.ext (by simp; omega)]
        exact congrArg (fun a ↦ (x ⟨p' + j.succ.1 + 1, by omega⟩ -
          x ⟨p' + j.succ.1, by omega⟩) (g (τ a))) (Fin.ext (by dsimp; omega))
    rw [hL, hM, hT]; conv_rhs => arg 1; arg 2; rw [Fin.prod_univ_castSucc]
    conv_rhs => arg 2; rw [Fin.prod_univ_succ]
    simp only [Fin.val_last, Fin.val_castSucc, Fin.val_zero, add_zero]; ring
  have hcut : cutTerm5 x f g (splitCutSucc5 p' q') = ∑ σ : Equiv.Perm (Fin (p' + 1)),
      ∑ τ : Equiv.Perm (Fin (q' + 1)), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        ((2 : ℝ)⁻¹ * (∏ i : Fin (p' + 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) (f (σ i))) *
          (∏ j : Fin (q' + 1), (x ⟨p' + j.1 + 1, by omega⟩ - x ⟨p' + j.1, by omega⟩) (g (τ j)))) :=
    Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ congrArg _ (hprod_split σ τ)
  have hdet {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
      (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ i, M i (σ i)) = M.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']; simp
  rw [plSig_concatWords_signedVolAt_splitCutSucc, hcut,
    ← hdet (Matrix.of fun i j : Fin (p' + 1) ↦ (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) (f j)),
    ← hdet (Matrix.of fun i j : Fin (q' + 1) ↦
      (x ⟨p' + i.1 + 1, by omega⟩ - x ⟨p' + i.1, by omega⟩) (g j)), mul_assoc]
  conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
    simp only [Matrix.of_apply]; ring

private def deg5TestPtsZ : Fin 8 → Fin 5 → ℤ :=
  ![ ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![2, 0, 0, 0, 0], ![2, 1, 0, 0, 0],
     ![3, 1, 0, 1, 0], ![4, 1, 0, 1, 0], ![4, 1, 1, 1, 0], ![5, 1, 1, 1, 0] ]

/-- **Erratum 6 (Inline corollary at L492–494)**: at `d = 5, n = 8`, on every nonempty Zariski
open subset `O ⊆ (ℝ⁵)⁸` there exist `x ∈ O` and `σ ∈ S₈` satisfying
`plSig (permPts σ x) vol₅ = plSig x vol₅` while violating `plSig (permPts σ x) w = plSig x w`
for `w ∈ Inv⁵`. -/
theorem not_inline_corollary_L492 :
    ¬ ∃ O : Set (Fin 8 × Fin 5 → ℝ),
      @IsOpen (Fin 8 × Fin 5 → ℝ)
        (AlgebraicGeometry.affineZariskiTopology ℝ (Fin 8 × Fin 5)) O ∧
      O.Nonempty ∧
      ∀ z ∈ O,
        let x : Fin 8 → EuclideanSpace ℝ (Fin 5) := fun i ↦ WithLp.toLp 2 fun j ↦ z (i, j)
        ∀ σ : Equiv.Perm (Fin 8),
          plSig (by decide : 1 ≤ 8) (permPts σ x) (signedVolWord 5).ofShuffle =
            plSig (by decide : 1 ≤ 8) x (signedVolWord 5).ofShuffle →
          ∀ w ∈ invWordsAll 5,
            plSig (by decide : 1 ≤ 8) (permPts σ x) w.ofShuffle =
              plSig (by decide : 1 ≤ 8) x w.ofShuffle := by
  let w5 : STW 5 := concatWords (signedVolAt ![0, 1, 2, 3]) (signedVolAt ![0, 1, 2, 3])
  have hw5_pl : w5 ∈ plIdeal 5 7 := by
    rw [mem_plIdeal_iff, sigPolyHom_apply]
    refine (sigPolyLin_unique (by decide : 1 ≤ 7) fun x ↦ ?_).symm; rw [map_zero]
    exact (plSig_concatWords_signedVolAt_eq_zero_of_lt (by decide : 6 + 1 < 4 + 4) x _ _).symm
  have hw5_all : w5 ∈ invWordsAll 5 := by
    have hsub := plIdeal_d_add_two_subset_invWords 5 hw5_pl
    rw [invWordsAll_eq_inf]; refine ⟨⟨hsub.1, hsub.2⟩, ?_⟩
    rw [prop_inv_geq3_odd (by decide : Odd 5), ite_eq_right (by decide : ¬ Even ((5 + 1) / 2))]
    trivial
  let σ : Equiv.Perm (Fin 8) := Equiv.swap 0 7 * Fin.revPerm
  have hσ_vals : ∀ k : Fin 8, σ⁻¹ k = (![0, 6, 5, 4, 3, 2, 1, 7] : Fin 8 → Fin 8) k := by decide
  have hσ_vol : σ ∈ volStab 5 8 := by
    rw [volStab_odd_ge_odd_eq (by decide) (by decide) (by decide) (by decide)]
    exact Subgroup.mem_zpowers _
  let x₀ : Fin 8 → Pt 5 := toPtZ deg5TestPtsZ
  have hx₀_0 : plSig (by decide : 1 ≤ 8) x₀ w5.ofShuffle = 0 := by
    rw [plSig_concatWords_signedVolAt_eq_det_succ (p' := 3) (q' := 3)]
    have hdet0 : (Matrix.of fun i j : Fin 4 ↦
        (x₀ ⟨i.1 + 1, by omega⟩ - x₀ ⟨i.1, by omega⟩) (![0, 1, 2, 3] j)).det = 0 := by
      rw [Matrix.det_fin_four]; simp [x₀, toPtZ, deg5TestPtsZ]
    rw [hdet0, mul_zero, zero_mul]
  have hx₀_1 : plSig (by decide : 1 ≤ 8) (permPts σ x₀) w5.ofShuffle = (2 : ℝ)⁻¹ := by
    rw [plSig_concatWords_signedVolAt_eq_det_succ (p' := 3) (q' := 3)]
    have hdet1 : (Matrix.of fun i j : Fin 4 ↦
        (permPts σ x₀ ⟨i.1 + 1, by omega⟩ - permPts σ x₀ ⟨i.1, by omega⟩)
          (![0, 1, 2, 3] j)).det = -1 := by
      rw [Matrix.det_fin_four]; simp [permPts_apply, hσ_vals, x₀, toPtZ, deg5TestPtsZ]; norm_num
    have hdet2 : (Matrix.of fun i j : Fin 4 ↦
        (permPts σ x₀ ⟨3 + i.1 + 1, by omega⟩ - permPts σ x₀ ⟨3 + i.1, by omega⟩)
          (![0, 1, 2, 3] j)).det = -1 := by
      rw [Matrix.det_fin_four]; simp [permPts_apply, hσ_vals, x₀, toPtZ, deg5TestPtsZ]; norm_num
    rw [hdet1, hdet2]; norm_num
  let P : MvPolynomial (Fin 8 × Fin 5) ℝ :=
    permPolyEquiv 5 8 σ⁻¹ (sigPolyHom 5 8 w5) - sigPolyHom 5 8 w5
  have hPne : P ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.aeval fun p : Fin 8 × Fin 5 ↦ x₀ p.1 p.2) h0
    simp only [P, map_sub, map_zero, aeval_permPolyEquiv, inv_inv,
      aeval_sigPolyHom (by decide : 1 ≤ 8)] at hev
    rw [hx₀_1, hx₀_0] at hev; norm_num at hev
  let O₂ : Set (Fin 8 × Fin 5 → ℝ) :=
    (MvPolynomial.zeroLocus ℝ (Ideal.span {P} : Ideal (MvPolynomial (Fin 8 × Fin 5) ℝ)))ᶜ
  have hO₂_open : @IsOpen (Fin 8 × Fin 5 → ℝ)
      (AlgebraicGeometry.affineZariskiTopology ℝ (Fin 8 × Fin 5)) O₂ :=
    @IsClosed.isOpen_compl _ (AlgebraicGeometry.affineZariskiTopology ℝ (Fin 8 × Fin 5)) _
      (AlgebraicGeometry.isClosed_affineZariski_zeroLocus _)
  have hO₂_ne : O₂.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have hP0 : P ∈ MvPolynomial.vanishingIdeal ℝ (Set.univ : Set (Fin 8 × Fin 5 → ℝ)) :=
      fun z hz ↦ (hemp ▸ hz) P (Ideal.subset_span (Set.mem_singleton P))
    rw [MvPolynomial.vanishingIdeal_univ] at hP0; exact hPne (Ideal.mem_bot.mp hP0)
  have hirr : @IsPreirreducible (Fin 8 × Fin 5 → ℝ)
      (AlgebraicGeometry.affineZariskiTopology ℝ (Fin 8 × Fin 5)) Set.univ :=
    @IsIrreducible.isPreirreducible _
      (AlgebraicGeometry.affineZariskiTopology ℝ (Fin 8 × Fin 5)) _
      (AlgebraicGeometry.isIrreducible_affineZariski_submodule
        (⊤ : Submodule ℝ (Fin 8 × Fin 5 → ℝ)))
  rintro ⟨O, hO_open, hO_ne, hO⟩
  obtain ⟨z, _, hzO, hzO₂⟩ :=
    hirr O O₂ hO_open hO₂_open (by simpa using hO_ne) (by simpa using hO₂_ne)
  let x : Fin 8 → Pt 5 := fun i ↦ WithLp.toLp 2 fun j ↦ z (i, j)
  have heq_w5 := hO z hzO σ ((mem_volStab_iff_plSig (by decide : 1 ≤ 8)).mp hσ_vol x) w5 hw5_all
  have hP0 : MvPolynomial.aeval z P = 0 := by
    have hx_eq : (fun p : Fin 8 × Fin 5 ↦ x p.1 p.2) = z := funext fun _ ↦ rfl
    dsimp only [P]
    rw [map_sub, ← hx_eq, aeval_permPolyEquiv, inv_inv,
      aeval_sigPolyHom (by decide : 1 ≤ 8), aeval_sigPolyHom (by decide : 1 ≤ 8),
      heq_w5, sub_self]
  exact hzO₂ fun q hq ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq; rw [map_mul, hP0, zero_mul]

end VolStabAndInlineCorollaryErrata

end Papers.arxiv_2412_11283
