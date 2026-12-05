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

public import Papers.arxiv_2412_11283.AbundantInvariants
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import PaperLib.RingTheory.Jacobian.AlgebraicIndependenceExt
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Algebraic Independence of `symLoopWord d` (`d ≥ 2`) via Jacobian Determinant

Proves `algebraicIndependent_symLoopWord` (`d ≥ 2`), establishing that the explicit sequence
`symLoopWord d : ℕ → ShuffleTensorWords ℝ (StrongDual ℝ (ℝ^d))` in `loopClosureInv d ⊓ timeRevInv d`
is algebraically independent over `ℝ` inside `ShuffleTensorWords ℝ (StrongDual ℝ (ℝ^d))`.

## Main declarations

- `algebraicIndependent_symLoopWord`: `2 ≤ d → AlgebraicIndependent ℝ (symLoopWord d)`.

## Source correspondence

Completes the `d ≥ 2` infinite algebraic independence step in the proof of
`thm:abundant invariants` (`lotter-preiss.tex` L631–640) of Felix Lotter and Rosa Preiß,
*Cyclic polytopes through the lens of iterated integrals*
(`arXiv:2412.11283v1`, Le Matematiche 80(1), 2025, 365–385).

## Formalization Notes

`thm:abundant invariants` requires `2 ≤ d` (`d = 0, 1` fail; see
`README.md#formalization-notes` §8 and `thm_abundant_invariants_low_dim_false`).
-/

public section

namespace Papers.arxiv_2412_11283

open scoped BigOperators
open PathSignature (polygonalSignature)
open TauCeti (ShuffleTensorWords)

private abbrev STW (d : ℕ) := ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))

/-! ### 1. Univariate polynomial reduction for `MvPolynomial.pderiv` and `m = 0` value -/

section UnivariateAndBase

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma polynomial_eval_aeval_update {σ : Type*} [DecidableEq σ] (q : σ) (v : σ → ℝ)
    (Y : ℝ) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval (fun i ↦ if i = q then Polynomial.X else Polynomial.C (v i)) P).eval Y =
      MvPolynomial.eval (Function.update v q Y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p a ih =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, ih, MvPolynomial.eval_X]
    by_cases ha : a = q
    · subst ha; simp [Function.update_self]
    · simp [ite_eq_right ha, Function.update_of_ne ha]

private lemma eval_pderiv_eq_derivative_eval {σ : Type*} [DecidableEq σ] (q : σ)
    (v : σ → ℝ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.eval v (MvPolynomial.pderiv q P) =
      (MvPolynomial.aeval
        (fun i ↦ if i = q then Polynomial.X else Polynomial.C (v i)) P).derivative.eval (v q) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p a ih =>
    have hsub := polynomial_eval_aeval_update q v (v q) p
    have hupd : Function.update v q (v q) = v := Function.update_eq_self q v
    rw [hupd] at hsub
    by_cases ha : a = q
    · subst ha
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, map_add, map_mul,
        MvPolynomial.eval_X, mul_one, MvPolynomial.aeval_X, ↓reduceIte, Polynomial.derivative_mul,
        Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        ih, hsub]
    · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne ha, mul_zero, add_zero,
        map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X, ite_eq_right ha,
        Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_mul,
        Polynomial.eval_C, ih]

private lemma poly_eq_of_forall_eval {p q : Polynomial ℝ} (h : ∀ x : ℝ, p.eval x = q.eval x) :
    p = q := by
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot (p - q) ?_)
  have huniv : {x : ℝ | (p - q).IsRoot x} = Set.univ := by
    ext x; simp [Polynomial.IsRoot, h x]
  rw [huniv]; exact Set.infinite_univ

private lemma poly_eval_aeval_X_one (x : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)] P).eval x =
      MvPolynomial.eval (![x, 1] : Fin 2 → ℝ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    fin_cases i <;> simp [ih]

private lemma m0_triPts_val {d : ℕ} (hd : 2 ≤ d) (y : ℝ) :
    polygonalSignature (triPts hd 1 y) (symLoopWord d 0).ofShuffle = -(1 / 2 : ℝ) * y ^ 2 := by
  have hcl : triPts hd 1 y (Fin.last 3) = triPts hd 1 y 0 :=
    (triPts_last hd 1 y).trans (triPts_zero hd 1 y).symm
  rw [polygonalSignature_symLoopWord_of_closed hd hcl, ofShuffle_cycSum, map_sum]
  let u₀ : ℕ → Fin d := fun n ↦ if n % 4 < 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hu₀_val (n : ℕ) : (u₀ n).1 = if n % 4 < 2 then 0 else 1 := by
    dsimp [u₀]; split_ifs <;> rfl
  have hshift (r : Fin 4) : (fun i : Fin 4 ↦ cycWordBase d 0 hd (i + r)) =
      fun i : Fin 4 ↦ u₀ (i.1 + r.1) := by
    ext i
    rw [cycWordBase_apply]
    change (if (i + r).1 < 2 then (⟨0, by omega⟩ : Fin d) else ⟨1, by omega⟩).1 =
      (u₀ (i.1 + r.1)).1
    simp only [Fin.val_add, u₀]
  have hsum_cyc : (∑ r : Fin 4, polygonalSignature (triPts hd 1 y)
      (tensorWord d fun i : Fin 4 ↦ cycWordBase d 0 hd (i + r))) = -(1 / 4 : ℝ) * y ^ 2 := by
    have hterm (r : Fin 4) : polygonalSignature (triPts hd 1 y)
        (tensorWord d fun i : Fin 4 ↦ cycWordBase d 0 hd (i + r)) =
        ∑ j : Fin 5,
          (∑ m : Fin (j.1 + 1),
            ((m.1.factorial : ℝ)⁻¹ *
              ∏ q : Fin m.1, if (if (q.1 + r.1) % 4 < 2 then 0 else 1) = 0 then (1 : ℝ) else 0) *
            (((j.1 - m.1).factorial : ℝ)⁻¹ *
              ∏ q : Fin (j.1 - m.1),
                if (if (m.1 + q.1 + r.1) % 4 < 2 then 0 else 1) = 1 then y else 0)) *
          (((4 - j.1).factorial : ℝ)⁻¹ *
            ∏ q : Fin (4 - j.1),
              if (if (j.1 + q.1 + r.1) % 4 < 2 then 0 else 1) = 0 then (-1 : ℝ)
              else if (if (j.1 + q.1 + r.1) % 4 < 2 then 0 else 1) = 1 then -y else 0) := by
      have hc := triPts_conv_apply_nat (k := 4) hd 1 y (fun n ↦ u₀ (n + r.1))
      rw [hshift r]
      refine hc.trans ?_
      simp_rw [hu₀_val]
    simp_rw [hterm]
    rw [Fin.sum_univ_four]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five,
      Fin.prod_univ_two, Fin.prod_univ_three, Fin.prod_univ_four]; ring
  rw [hsum_cyc]
  ring

end UnivariateAndBase

/-! ### 2. Column gradient polynomials `colGradPoly` and degree/leading-coefficient analysis -/

section ColGradPoly

private def rotPref {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (r : Fin (2 * m + 4))
    (j : Fin (2 * m + 5)) : Fin j.1 → Fin d :=
  fun i ↦ cycWordBase d m hd (Fin.castLE (Nat.lt_succ_iff.mp j.isLt) i + r)

private def rotSuff {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (r : Fin (2 * m + 4))
    (j : Fin (2 * m + 5)) : Fin (2 * m + 4 - j.1) → Fin d :=
  fun i ↦ cycWordBase d m hd (⟨j.1 + i.1, by have := i.isLt; omega⟩ + r)

private lemma tensorWord_congr_cast {d a b : ℕ} (h : a = b) (f : Fin a → Fin d)
    (g : Fin b → Fin d) (hfg : ∀ i : Fin a, f i = g (Fin.cast h i)) :
    tensorWord d f = tensorWord d g := by
  subst h
  rw [tensorWord_def, tensorWord_def]
  exact TauCeti.TensorWords.of_tprod_congr ℝ _ fun i ↦ congrArg (coordDual d) (hfg i)

private lemma cycWordBase_zero_or_one {d m : ℕ} (hd : 2 ≤ d) (s : Fin (2 * m + 4)) :
    cycWordBase d m hd s = ⟨0, by omega⟩ ∨ cycWordBase d m hd s = ⟨1, by omega⟩ := by
  rw [cycWordBase_apply]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma onesCount_rotPref_add_rotSuff {d m : ℕ} (hd : 2 ≤ d) (r : Fin (2 * m + 4))
    (j : Fin (2 * m + 5)) :
    onesCount (rotPref hd m r j) + onesCount (rotSuff hd m r j) = 2 := by
  have hj : j.1 ≤ 2 * m + 4 := Nat.lt_succ_iff.mp j.isLt
  let e1 : Fin j.1 ⊕ Fin (2 * m + 4 - j.1) ≃ Fin (2 * m + 4) :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_cancel' hj))
  let f : Fin (2 * m + 4) → Fin d := fun i ↦ cycWordBase d m hd (i + r)
  have hsplit : onesCount f = onesCount (rotPref hd m r j) + onesCount (rotSuff hd m r j) := by
    simp_rw [onesCount_def]
    have hcard : (Finset.univ.filter fun i : Fin (2 * m + 4) ↦ (f i).1 = 1).card =
        (Finset.univ.filter fun x : Fin j.1 ⊕ Fin (2 * m + 4 - j.1) ↦ (f (e1 x)).1 = 1).card := by
      refine Finset.card_bij (fun i _ ↦ e1.symm i) (fun i hi ↦ ?_)
        (fun a _ b _ h ↦ e1.symm.injective h) (fun x hx ↦ ⟨e1 x, ?_, e1.symm_apply_apply x⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hi ⊢
        exact hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
    rw [hcard, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
      ← Fintype.card_sum]
    have hL (a : Fin j.1) : f (e1 (Sum.inl a)) = rotPref hd m r j a := by
      simp only [e1, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, f, rotPref]
      rfl
    have hR (b : Fin (2 * m + 4 - j.1)) : f (e1 (Sum.inr b)) = rotSuff hd m r j b := by
      simp only [e1, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, f, rotSuff]
      rfl
    refine Fintype.card_congr
      { toFun := fun x ↦ match x with
          | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, hL a ▸ ha⟩
          | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hR b ▸ hb⟩
        invFun := Sum.elim (fun a ↦ ⟨Sum.inl a.1, (hL a.1).symm ▸ a.2⟩)
          (fun b ↦ ⟨Sum.inr b.1, (hR b.1).symm ▸ b.2⟩)
        left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> rfl
        right_inv := fun x ↦ by cases x <;> rfl }
  have hshift : onesCount f = onesCount (cycWordBase d m hd) := by
    simp_rw [onesCount_def]
    refine Finset.card_bij (fun i _ ↦ i + r) (fun i hi ↦ ?_)
      (fun a _ b _ h ↦ add_right_cancel h) (fun y hy ↦ ⟨y - r, ?_, sub_add_cancel y r⟩)
    · simpa [f] using hi
    · simpa [f] using hy
  have hbase : onesCount (cycWordBase d m hd) = 2 := by
    have hfilt : (Finset.univ.filter fun i : Fin (2 * m + 4) ↦ (cycWordBase d m hd i).1 = 1) =
        {⟨2 * m + 2, by omega⟩, ⟨2 * m + 3, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, cycWordBase_apply, Fin.ext_iff]
      have hi := i.isLt
      split_ifs with h
      · exact ⟨fun h0 ↦ absurd h0 (by decide), by rintro (h' | h') <;> omega⟩
      · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
    rw [onesCount_def, hfilt, Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]
  omega

private noncomputable def colGradPoly {d : ℕ} (hd : 2 ≤ d) (m : ℕ) : Polynomial ℝ :=
  ∑ r : Fin (2 * m + 4), ∑ j : Fin (2 * m + 5),
    if onesCount (rotSuff hd m r j) = 1 then
      Polynomial.C (2 * polygonalSignature (triPts hd 1 1) (tensorWord d (rotPref hd m r j))) *
        MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)]
          (triPtsMvPoly (rotSuff hd m r j))
    else 0

private lemma aeval_triPtsMvPoly_eq_C_mul_pow {d k : ℕ} (hd : 2 ≤ d) (u : Fin k → Fin d)
    (hu : ∀ i, u i = ⟨0, by omega⟩ ∨ u i = ⟨1, by omega⟩) :
    ∃ r : ℝ, MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)] (triPtsMvPoly u) =
      Polynomial.C r * Polynomial.X ^ zerosCount u := by
  obtain ⟨r, hr⟩ := triPtsMvPoly_eq_C_mul_pow hd u hu
  refine ⟨r, ?_⟩
  rw [hr, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  simp

private lemma zerosCount_add_onesCount {d k : ℕ} (hd : 2 ≤ d) (u : Fin k → Fin d)
    (hu : ∀ i, u i = ⟨0, by omega⟩ ∨ u i = ⟨1, by omega⟩) :
    zerosCount u + onesCount u = k := by
  rw [zerosCount_def, onesCount_def]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin k ↦ (u i).1 = 0)
      (Finset.univ.filter fun i : Fin k ↦ (u i).1 = 1) := by
    rw [Finset.disjoint_filter]; intro i _ h0 h1; omega
  have hunion : (Finset.univ.filter fun i : Fin k ↦ (u i).1 = 0) ∪
      (Finset.univ.filter fun i : Fin k ↦ (u i).1 = 1) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hu i with h | h <;> rw [h] <;> [left; right] <;> rfl
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private lemma onesCount_rotSuff_eq_one_iff_j2 {d m : ℕ} (hd : 2 ≤ d) (r : Fin (2 * m + 4)) :
    onesCount (rotSuff hd m r ⟨2, by omega⟩) = 1 ↔
      r = ⟨2 * m + 1, by omega⟩ ∨ r = ⟨2 * m + 3, by omega⟩ := by
  have hrp : onesCount (rotPref hd m r ⟨2, by omega⟩) +
      onesCount (rotSuff hd m r ⟨2, by omega⟩) = 2 :=
    onesCount_rotPref_add_rotSuff hd r ⟨2, by omega⟩
  have hpref : onesCount (rotPref hd m r ⟨2, by omega⟩) =
      (if (cycWordBase d m hd (0 + r)).1 = 1 then 1 else 0) +
      (if (cycWordBase d m hd (1 + r)).1 = 1 then 1 else 0) := by
    rw [onesCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (rotPref hd m r ⟨2, by omega⟩ i).1 = 1) =
        (if (cycWordBase d m hd (0 + r)).1 = 1 then {0} else ∅) ∪
        (if (cycWordBase d m hd (1 + r)).1 = 1 then {1} else ∅) := by
      have hr0' : rotPref hd m r ⟨2, by omega⟩ 0 = cycWordBase d m hd (0 + r) := rfl
      have hr1' : rotPref hd m r ⟨2, by omega⟩ 1 = cycWordBase d m hd (1 + r) := rfl
      ext i; fin_cases i <;> simp [hr0', hr1'] <;> split_ifs <;> simp_all
    rw [hfilt, Finset.card_union_of_disjoint (by split_ifs <;> simp)]
    split_ifs <;> simp
  have hval (s : Fin (2 * m + 4)) :
      (cycWordBase d m hd s).1 = 1 ↔ s.1 = 2 * m + 2 ∨ s.1 = 2 * m + 3 := by
    have hs := s.isLt
    rw [cycWordBase_apply]
    split_ifs with h
    · exact ⟨fun h0 ↦ absurd h0 (by decide), by rintro (h' | h') <;> omega⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  have hr0 : 0 + r = r := zero_add r
  have hr1 : (1 + r).1 = if r.1 = 2 * m + 3 then 0 else r.1 + 1 := by
    have hlt := r.isLt
    simp only [Fin.val_add, Fin.val_one]
    split_ifs with h
    · rw [h, show 1 + (2 * m + 3) = 2 * m + 4 by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hrlt := r.isLt
  rw [show onesCount (rotSuff hd m r ⟨2, by omega⟩) = 1 ↔
    onesCount (rotPref hd m r ⟨2, by omega⟩) = 1 by omega, hpref, hr0]
  rcases (by omega : r.1 < 2 * m + 1 ∨ r.1 = 2 * m + 1 ∨ r.1 = 2 * m + 2 ∨ r.1 = 2 * m + 3) with
    hc | hc | hc | hc
  · have hna : ¬ (cycWordBase d m hd r).1 = 1 := fun h ↦ by
      rcases (hval r).mp h with h' | h' <;> omega
    have hnb : ¬ (cycWordBase d m hd (1 + r)).1 = 1 := fun h ↦ by
      rcases (hval (1 + r)).mp h with h' | h' <;> rw [hr1, ite_eq_right (by omega)] at h' <;> omega
    have hnr1 : r ≠ ⟨2 * m + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have hnr2 : r ≠ ⟨2 * m + 3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    simp [hna, hnb, hnr1, hnr2]
  · have hreq : r = ⟨2 * m + 1, by omega⟩ := Fin.ext hc
    have hna : ¬ (cycWordBase d m hd r).1 = 1 := fun h ↦ by
      rcases (hval r).mp h with h' | h' <;> omega
    have hb : (cycWordBase d m hd (1 + r)).1 = 1 := (hval _).mpr (Or.inl (by
      rw [hr1, ite_eq_right (by omega), hc]))
    rw [ite_eq_right hna, ite_eq_left hb]
    simp [hreq]
  · have ha : (cycWordBase d m hd r).1 = 1 := (hval _).mpr (Or.inl hc)
    have hb : (cycWordBase d m hd (1 + r)).1 = 1 := (hval _).mpr (Or.inr (by
      rw [hr1, ite_eq_right (by omega), hc]))
    have hnr1 : r ≠ ⟨2 * m + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have hnr2 : r ≠ ⟨2 * m + 3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    simp [ha, hb, hnr1, hnr2]
  · have hreq : r = ⟨2 * m + 3, by omega⟩ := Fin.ext hc
    have ha : (cycWordBase d m hd r).1 = 1 := (hval _).mpr (Or.inr hc)
    have hnb : ¬ (cycWordBase d m hd (1 + r)).1 = 1 := fun h ↦ by
      rcases (hval (1 + r)).mp h with h' | h' <;> rw [hr1, ite_eq_left hc] at h' <;> omega
    rw [ite_eq_left ha, ite_eq_right hnb]
    simp [hreq]

private lemma term_r2m1_j2 {d m : ℕ} (hd : 2 ≤ d) :
    Polynomial.C (2 * polygonalSignature (triPts hd 1 1)
        (tensorWord d (rotPref hd m ⟨2 * m + 1, by omega⟩ ⟨2, by omega⟩))) *
      MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)]
        (triPtsMvPoly (rotSuff hd m ⟨2 * m + 1, by omega⟩ ⟨2, by omega⟩)) =
    Polynomial.C (-((2 * m + 1 : ℝ) / ((2 * m + 2).factorial : ℝ))) *
      Polynomial.X ^ (2 * m + 1) := by
  have hp_eq : rotPref hd m ⟨2 * m + 1, by omega⟩ ⟨2, by omega⟩ =
      fun i : Fin 2 ↦ if i.1 < 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩ := by
    ext i; fin_cases i
    · change (cycWordBase d m hd (0 + ⟨2 * m + 1, by omega⟩)).1 = _
      have hlt : ((0 : Fin (2 * m + 4)) + ⟨2 * m + 1, by omega⟩).1 < 2 * m + 2 := by
        rw [zero_add]; dsimp only; omega
      rw [cycWordBase_apply, ite_eq_left hlt]; rfl
    · change (cycWordBase d m hd (1 + ⟨2 * m + 1, by omega⟩)).1 = _
      have hnlt : ¬ ((1 : Fin (2 * m + 4)) + ⟨2 * m + 1, by omega⟩).1 < 2 * m + 2 := by
        rw [Fin.val_add, Fin.val_one]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [cycWordBase_apply, ite_eq_right hnlt]; rfl
  have hs_eq : rotSuff hd m ⟨2 * m + 1, by omega⟩ ⟨2, by omega⟩ =
      fun i : Fin ((2 * m + 1) + 1) ↦ if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
    ext i
    have hi : i.1 < 2 * m + 2 := i.isLt
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hnlt : ¬ ((⟨2 + i.1, by omega⟩ : Fin (2 * m + 4)) + ⟨2 * m + 1, by omega⟩).1 <
          2 * m + 2 := by
        rw [Fin.val_add]; dsimp only; rw [hi0, add_zero, Nat.mod_eq_of_lt (by omega)]; omega
      dsimp [rotSuff]; rw [cycWordBase_apply, ite_eq_right hnlt, ite_eq_left hi0]
    · have hlt : ((⟨2 + i.1, by omega⟩ : Fin (2 * m + 4)) + ⟨2 * m + 1, by omega⟩).1 <
          2 * m + 2 := by
        rw [Fin.val_add]; dsimp only
        have hsum : 2 + i.1 + (2 * m + 1) = (2 * m + 4) + (i.1 - 1) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      dsimp [rotSuff]; rw [cycWordBase_apply, ite_eq_left hlt, ite_eq_right (Nat.ne_of_gt hipos)]
  have hp_val : polygonalSignature (triPts hd 1 1)
      (tensorWord d (rotPref hd m ⟨2 * m + 1, by omega⟩ ⟨2, by omega⟩)) = 1 / 2 := by
    rw [hp_eq]
    have h := polygonalSignature_triPts_zerosOne (k := 1) hd 1 1
    simpa [Nat.factorial_two] using h
  obtain ⟨r, hr⟩ := aeval_triPtsMvPoly_eq_C_mul_pow hd
    (rotSuff hd m ⟨2 * m + 1, by omega⟩ ⟨2, by omega⟩) (fun _ ↦ cycWordBase_zero_or_one hd _)
  have hz : zerosCount (rotSuff hd m ⟨2 * m + 1, by omega⟩ ⟨2, by omega⟩) = 2 * m + 1 := by
    have hsum := zerosCount_add_onesCount hd (rotSuff hd m ⟨2 * m + 1, by omega⟩ ⟨2, by omega⟩)
      (fun _ ↦ cycWordBase_zero_or_one hd _)
    dsimp only at hsum
    have hone : onesCount (rotSuff hd m ⟨2 * m + 1, by omega⟩ ⟨2, by omega⟩) = 1 :=
      (onesCount_rotSuff_eq_one_iff_j2 hd _).mpr (Or.inl rfl)
    omega
  have hr_val : r = -((2 * m + 1 : ℝ) / ((2 * m + 2).factorial : ℝ)) := by
    have hev := congrArg (Polynomial.eval 1) hr
    rw [poly_eval_aeval_X_one, eval_triPtsMvPoly hd, hs_eq,
      polygonalSignature_triPts_oneZeros] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one] at hev
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    rw [hpow] at hev
    push_cast at hev
    linarith
  rw [hp_val, hr, hz, hr_val, ← mul_assoc, ← map_mul]
  congr 2
  ring

private lemma term_r2m3_j2 {d m : ℕ} (hd : 2 ≤ d) :
    Polynomial.C (2 * polygonalSignature (triPts hd 1 1)
        (tensorWord d (rotPref hd m ⟨2 * m + 3, by omega⟩ ⟨2, by omega⟩))) *
      MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)]
        (triPtsMvPoly (rotSuff hd m ⟨2 * m + 3, by omega⟩ ⟨2, by omega⟩)) =
    Polynomial.C (-((2 * m + 1 : ℝ) / ((2 * m + 2).factorial : ℝ))) *
      Polynomial.X ^ (2 * m + 1) := by
  have hp_eq : rotPref hd m ⟨2 * m + 3, by omega⟩ ⟨2, by omega⟩ =
      fun i : Fin 2 ↦ if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
    ext i; fin_cases i
    · change (cycWordBase d m hd (0 + ⟨2 * m + 3, by omega⟩)).1 = _
      have hnlt : ¬ ((0 : Fin (2 * m + 4)) + ⟨2 * m + 3, by omega⟩).1 < 2 * m + 2 := by
        rw [zero_add]; dsimp only; omega
      rw [cycWordBase_apply, ite_eq_right hnlt]; rfl
    · change (cycWordBase d m hd (1 + ⟨2 * m + 3, by omega⟩)).1 = _
      have hlt : ((1 : Fin (2 * m + 4)) + ⟨2 * m + 3, by omega⟩).1 < 2 * m + 2 := by
        rw [Fin.val_add, Fin.val_one]; dsimp only
        rw [show 1 + (2 * m + 3) = 2 * m + 4 by omega, Nat.mod_self]; omega
      rw [cycWordBase_apply, ite_eq_left hlt]; rfl
  have hs_eq : rotSuff hd m ⟨2 * m + 3, by omega⟩ ⟨2, by omega⟩ =
      fun i : Fin ((2 * m + 1) + 1) ↦ if i.1 < 2 * m + 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩ := by
    ext i
    have hi : i.1 < 2 * m + 2 := i.isLt
    rcases lt_or_ge i.1 (2 * m + 1) with hilt | hige
    · have hlt : ((⟨2 + i.1, by omega⟩ : Fin (2 * m + 4)) + ⟨2 * m + 3, by omega⟩).1 <
          2 * m + 2 := by
        rw [Fin.val_add]; dsimp only
        have hsum : 2 + i.1 + (2 * m + 3) = (2 * m + 4) + (i.1 + 1) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      dsimp [rotSuff]; rw [cycWordBase_apply, ite_eq_left hlt, ite_eq_left hilt]
    · have hi_eq : i.1 = 2 * m + 1 := by omega
      have hnlt : ¬ ((⟨2 + i.1, by omega⟩ : Fin (2 * m + 4)) + ⟨2 * m + 3, by omega⟩).1 <
          2 * m + 2 := by
        rw [Fin.val_add]; dsimp only
        have hsum : 2 + i.1 + (2 * m + 3) = (2 * m + 4) + (2 * m + 2) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      dsimp [rotSuff]; rw [cycWordBase_apply, ite_eq_right hnlt, ite_eq_right (by omega)]
  have hp_val : polygonalSignature (triPts hd 1 1)
      (tensorWord d (rotPref hd m ⟨2 * m + 3, by omega⟩ ⟨2, by omega⟩)) = -(1 / 2) := by
    rw [hp_eq]
    have h := polygonalSignature_triPts_oneZeros (k := 1) hd 1 1
    simpa [Nat.factorial_two] using h
  obtain ⟨r, hr⟩ := aeval_triPtsMvPoly_eq_C_mul_pow hd
    (rotSuff hd m ⟨2 * m + 3, by omega⟩ ⟨2, by omega⟩) (fun _ ↦ cycWordBase_zero_or_one hd _)
  have hz : zerosCount (rotSuff hd m ⟨2 * m + 3, by omega⟩ ⟨2, by omega⟩) = 2 * m + 1 := by
    have hsum := zerosCount_add_onesCount hd (rotSuff hd m ⟨2 * m + 3, by omega⟩ ⟨2, by omega⟩)
      (fun _ ↦ cycWordBase_zero_or_one hd _)
    dsimp only at hsum
    have hone : onesCount (rotSuff hd m ⟨2 * m + 3, by omega⟩ ⟨2, by omega⟩) = 1 :=
      (onesCount_rotSuff_eq_one_iff_j2 hd _).mpr (Or.inr rfl)
    omega
  have hr_val : r = (2 * m + 1 : ℝ) / ((2 * m + 2).factorial : ℝ) := by
    have hev := congrArg (Polynomial.eval 1) hr
    rw [poly_eval_aeval_X_one, eval_triPtsMvPoly hd, hs_eq,
      polygonalSignature_triPts_zerosOne] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one] at hev
    push_cast at hev
    linarith
  rw [hp_val, hr, hz, hr_val, ← mul_assoc, ← map_mul]
  congr 2
  ring

private lemma colGradPoly_natDegree_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    (colGradPoly hd m).natDegree ≤ 2 * m + 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  split_ifs with h1
  · obtain ⟨c, hc⟩ := aeval_triPtsMvPoly_eq_C_mul_pow hd (rotSuff hd m r j)
      (fun _ ↦ cycWordBase_zero_or_one hd _)
    rw [hc, ← mul_assoc, ← map_mul]
    rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ 3 ≤ j.1) with h | h | h | h
    · exfalso
      have h0 : j = ⟨0, by omega⟩ := Fin.ext h
      have h2 := onesCount_rotPref_add_rotSuff hd r j
      have hp0 : onesCount (rotPref hd m r j) = 0 := by
        rw [h0, onesCount_def]; simp
      omega
    · have hpre : polygonalSignature (triPts hd 1 1)
          (tensorWord d (rotPref hd m r j)) = 0 := by
        have hten : tensorWord d (rotPref hd m r j) =
            tensorWord d fun _ : Fin 1 ↦ rotPref hd m r j ⟨0, by omega⟩ :=
          tensorWord_congr_cast h _ _ fun i ↦
            congrArg (rotPref hd m r j) (Fin.ext (by have := i.isLt; omega))
        rw [hten]
        exact polygonalSignature_triPts_one hd 1 1 _
      rw [hpre, mul_zero, zero_mul, map_zero, zero_mul, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have hsum := zerosCount_add_onesCount hd (rotSuff hd m r j)
        (fun _ ↦ cycWordBase_zero_or_one hd _)
      omega
    · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have hsum := zerosCount_add_onesCount hd (rotSuff hd m r j)
        (fun _ ↦ cycWordBase_zero_or_one hd _)
      omega
  · simp

private lemma colGradPoly_coeff_ne_zero {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    (colGradPoly hd m).coeff (2 * m + 1) ≠ 0 := by
  let r1 : Fin (2 * m + 4) := ⟨2 * m + 1, by omega⟩
  let r2 : Fin (2 * m + 4) := ⟨2 * m + 3, by omega⟩
  let j2 : Fin (2 * m + 5) := ⟨2, by omega⟩
  have hterm (r : Fin (2 * m + 4)) (j : Fin (2 * m + 5)) :
      (if onesCount (rotSuff hd m r j) = 1 then
        Polynomial.C (2 * polygonalSignature (triPts hd 1 1) (tensorWord d (rotPref hd m r j))) *
          MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)]
            (triPtsMvPoly (rotSuff hd m r j))
      else 0).coeff (2 * m + 1) =
      if j = j2 ∧ (r = r1 ∨ r = r2) then
        -((2 * m + 1 : ℝ) / ((2 * m + 2).factorial : ℝ))
      else 0 := by
    by_cases hj : j = j2
    · subst hj
      by_cases hr : r = r1 ∨ r = r2
      · have h1 := (onesCount_rotSuff_eq_one_iff_j2 hd r).mpr hr
        rw [ite_eq_left h1, ite_eq_left ⟨rfl, hr⟩]
        rcases hr with rfl | rfl
        · rw [term_r2m1_j2 hd, Polynomial.coeff_C_mul_X_pow]; simp
        · rw [term_r2m3_j2 hd, Polynomial.coeff_C_mul_X_pow]; simp
      · have hn1 : onesCount (rotSuff hd m r j2) ≠ 1 := fun h1 ↦
          hr ((onesCount_rotSuff_eq_one_iff_j2 hd r).mp h1)
        rw [ite_eq_right hn1, ite_eq_right (by tauto), Polynomial.coeff_zero]
    · have hnr : ¬ (j = j2 ∧ (r = r1 ∨ r = r2)) := fun h ↦ hj h.1
      rw [ite_eq_right hnr]
      have hjv : j.1 ≠ 2 := fun h ↦ hj (Fin.ext h)
      split_ifs with h1
      · rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ 3 ≤ j.1) with h0 | h1' | h3
        · exfalso
          have h0' : j = ⟨0, by omega⟩ := Fin.ext h0
          have h2 := onesCount_rotPref_add_rotSuff hd r j
          have hp0 : onesCount (rotPref hd m r j) = 0 := by
            rw [h0', onesCount_def]; simp
          omega
        · have hpre : polygonalSignature (triPts hd 1 1)
              (tensorWord d (rotPref hd m r j)) = 0 := by
            have hten : tensorWord d (rotPref hd m r j) =
                tensorWord d fun _ : Fin 1 ↦ rotPref hd m r j ⟨0, by omega⟩ :=
              tensorWord_congr_cast h1' _ _ fun i ↦
                congrArg (rotPref hd m r j) (Fin.ext (by have := i.isLt; omega))
            rw [hten]
            exact polygonalSignature_triPts_one hd 1 1 _
          rw [hpre, mul_zero, map_zero, zero_mul, Polynomial.coeff_zero]
        · obtain ⟨c, hc⟩ := aeval_triPtsMvPoly_eq_C_mul_pow hd (rotSuff hd m r j)
            (fun _ ↦ cycWordBase_zero_or_one hd _)
          rw [hc, ← mul_assoc, ← map_mul]
          refine Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt ?_)
          have hsum := zerosCount_add_onesCount hd (rotSuff hd m r j)
            (fun _ ↦ cycWordBase_zero_or_one hd _)
          omega
      · exact Polynomial.coeff_zero _
  rw [colGradPoly, poly_coeff_finset_sum]
  simp_rw [poly_coeff_finset_sum, hterm]
  have hsum_j (r : Fin (2 * m + 4)) :
      (∑ j : Fin (2 * m + 5),
        if j = j2 ∧ (r = r1 ∨ r = r2) then
          -((2 * m + 1 : ℝ) / ((2 * m + 2).factorial : ℝ))
        else 0) =
      if r = r1 ∨ r = r2 then
        -((2 * m + 1 : ℝ) / ((2 * m + 2).factorial : ℝ))
      else 0 := by
    rw [Finset.sum_eq_single j2]
    · simp
    · intro j _ hne
      exact ite_eq_right fun h ↦ hne h.1
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum_j]
  have hne12 : r1 ≠ r2 := Fin.ne_of_val_ne (by dsimp [r1, r2]; omega)
  rw [Finset.sum_eq_add r1 r2 hne12
    (fun r _ hnot ↦ ite_eq_right fun h ↦ h.elim hnot.1 hnot.2)
    (fun h ↦ absurd (Finset.mem_univ r1) h)
    (fun h ↦ absurd (Finset.mem_univ r2) h)]
  rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
  have hnum : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hden : ((2 * m + 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hval : -((2 * (m : ℝ) + 1) / ((2 * m + 2).factorial : ℝ)) +
      -((2 * (m : ℝ) + 1) / ((2 * m + 2).factorial : ℝ)) =
      -2 * ((2 * (m : ℝ) + 1) / ((2 * m + 2).factorial : ℝ)) := by ring
  rw [hval]
  exact mul_ne_zero (by norm_num) (div_ne_zero hnum hden)

end ColGradPoly

/-! ### 3. Symbolic triangle-chain polynomials and nonvanishing Jacobian determinant -/

section JacobianDeterminant

private noncomputable def triChainCoordPoly (d N : ℕ) (p : Fin (3 * N + 1) × Fin d) :
    MvPolynomial (Fin N ⊕ Fin N) ℝ :=
  if h : p.1.1 < 3 * N then
    if p.1.1 % 3 = 1 then
      if p.2.1 = 0 then MvPolynomial.X (Sum.inl ⟨p.1.1 / 3, by omega⟩) else 0
    else if p.1.1 % 3 = 2 then
      if p.2.1 = 0 then MvPolynomial.X (Sum.inl ⟨p.1.1 / 3, by omega⟩)
      else if p.2.1 = 1 then MvPolynomial.X (Sum.inr ⟨p.1.1 / 3, by omega⟩)
      else 0
    else 0
  else 0

private lemma eval_triChainCoordPoly {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (t y : Fin N → ℝ)
    (p : Fin (3 * N + 1) × Fin d) :
    MvPolynomial.eval (Sum.elim t y) (triChainCoordPoly d N p) = triChainPts hd N t y p.1 p.2 := by
  rw [triChainPts_apply]
  dsimp [triChainCoordPoly]
  split_ifs with h1 h2 h3 h4 h5 h6
  · simp [Fin.ext_iff, h3]
  · simp [Fin.ext_iff, h3]
  · simp [Fin.ext_iff, h5]
  · simp [Fin.ext_iff, h6]
  · simp [Fin.ext_iff, h5, h6]
  · simp
  · simp

private noncomputable def symTriPoly (d N : ℕ) :
    STW d →ₐ[ℝ] MvPolynomial (Fin N ⊕ Fin N) ℝ :=
  (MvPolynomial.aeval (triChainCoordPoly d N)).comp (sigPolyHom d (3 * N + 1))

private lemma eval_symTriPoly {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (t y : Fin N → ℝ) (w : STW d) :
    MvPolynomial.eval (Sum.elim t y) (symTriPoly d N w) =
      polygonalSignature (triChainPts hd N t y) w.ofShuffle := by
  rw [← MvPolynomial.aeval_eq_eval, symTriPoly, AlgHom.comp_apply, ← AlgHom.comp_apply]
  have hcomp :
      (MvPolynomial.aeval (Sum.elim t y)).comp (MvPolynomial.aeval (triChainCoordPoly d N)) =
        MvPolynomial.aeval (fun p : Fin (3 * N + 1) × Fin d ↦ triChainPts hd N t y p.1 p.2) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_eq_eval]
    exact eval_triChainCoordPoly hd N t y p
  rw [hcomp, aeval_sigPolyHom (by omega : 1 ≤ 3 * N + 1), plSig_def]
  rfl

private def yVec (N : ℕ) (q : Fin N) : ℝ := if q.1 = 0 then 1 else 0

private noncomputable def jacMat (d N : ℕ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (TauCeti.jacobiMatrixAt (fun m : Fin N ↦ symTriPoly d N (symLoopWord d m.1))
    (Sum.elim t (yVec N))).submatrix id Sum.inr

private lemma jacMat_castSucc_eq {d n : ℕ} (hd : 2 ≤ d) (t : Fin (n + 1) → ℝ) (T : ℝ)
    (r : Fin (n + 1)) (c : Fin (n + 1)) :
    jacMat d (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t T) r.castSucc c.castSucc =
      jacMat d (n + 1) t r c := by
  simp only [jacMat, Matrix.submatrix_apply, id_eq, TauCeti.jacobiMatrixAt_apply,
    eval_pderiv_eq_derivative_eval]
  have hpoly :
      MvPolynomial.aeval (fun i ↦ if i = Sum.inr c.castSucc then Polynomial.X
          else Polynomial.C (Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) t T) (yVec (n + 2)) i))
        (symTriPoly d (n + 2) (symLoopWord d r.castSucc.1)) =
      MvPolynomial.aeval (fun i ↦ if i = Sum.inr c then Polynomial.X
          else Polynomial.C (Sum.elim t (yVec (n + 1)) i))
        (symTriPoly d (n + 1) (symLoopWord d r.1)) := by
    refine poly_eq_of_forall_eval fun Y ↦ ?_
    rw [polynomial_eval_aeval_update, polynomial_eval_aeval_update]
    have hupd1 :
        Function.update (Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) t T) (yVec (n + 2)))
            (Sum.inr c.castSucc) Y =
          Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) t T)
            (Function.update (yVec (n + 2)) c.castSucc Y) := by
      ext x; rcases x with q | q
      · simp
      · by_cases hq : q = c.castSucc
        · subst hq; simp [Function.update_self]
        · rw [Function.update_of_ne (fun h ↦ hq (Sum.inr.inj h)), Sum.elim_inr, Sum.elim_inr,
            Function.update_of_ne hq]
    have hupd2 : Function.update (Sum.elim t (yVec (n + 1))) (Sum.inr c) Y =
        Sum.elim t (Function.update (yVec (n + 1)) c Y) := by
      ext x; rcases x with q | q
      · simp
      · by_cases hq : q = c
        · subst hq; simp [Function.update_self]
        · rw [Function.update_of_ne (fun h ↦ hq (Sum.inr.inj h)), Sum.elim_inr, Sum.elim_inr,
            Function.update_of_ne hq]
    rw [hupd1, hupd2, eval_symTriPoly hd, eval_symTriPoly hd]
    have hy0 : Function.update (yVec (n + 2)) c.castSucc Y (Fin.last (n + 1)) = 0 := by
      rw [Function.update_of_ne (Fin.castSucc_lt_last c).ne']
      simp [yVec]
    have hconv := toConv_polygonalSignature_triChainPts_drop_last hd
      (Fin.snoc (α := fun _ ↦ ℝ) t T)
      (Function.update (yVec (n + 2)) c.castSucc Y) hy0
    have hinit_t : Fin.init (Fin.snoc (α := fun _ ↦ ℝ) t T) = t := by simp
    have hinit_y : Fin.init (Function.update (yVec (n + 2)) c.castSucc Y) =
        Function.update (yVec (n + 1)) c Y := by
      ext q
      dsimp [Fin.init]
      by_cases hq : q = c
      · subst hq; simp [Function.update_self]
      · have hq' : q.castSucc ≠ c.castSucc := fun h ↦ hq (Fin.castSucc_injective _ h)
        rw [Function.update_of_ne hq', Function.update_of_ne hq]
        rfl
    rw [hinit_t, hinit_y] at hconv
    exact LinearMap.congr_fun (congrArg WithConv.ofConv hconv) (symLoopWord d r.1).ofShuffle
  have hval : Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) t T) (yVec (n + 2)) (Sum.inr c.castSucc) =
      Sum.elim t (yVec (n + 1)) (Sum.inr c) := by
    simp [yVec]
  rw [hpoly, hval]

private lemma jacMat_last_col_castSucc_const {d n : ℕ} (hd : 2 ≤ d) (t : Fin (n + 1) → ℝ)
    (T₁ T₂ : ℝ) (c : Fin (n + 1)) :
    jacMat d (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t T₁) (Fin.last (n + 1)) c.castSucc =
      jacMat d (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t T₂) (Fin.last (n + 1)) c.castSucc := by
  simp only [jacMat, Matrix.submatrix_apply, id_eq, TauCeti.jacobiMatrixAt_apply,
    eval_pderiv_eq_derivative_eval]
  have hpoly :
      MvPolynomial.aeval (fun i ↦ if i = Sum.inr c.castSucc then Polynomial.X
          else Polynomial.C (Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) t T₁) (yVec (n + 2)) i))
        (symTriPoly d (n + 2) (symLoopWord d (Fin.last (n + 1)).1)) =
      MvPolynomial.aeval (fun i ↦ if i = Sum.inr c.castSucc then Polynomial.X
          else Polynomial.C (Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) t T₂) (yVec (n + 2)) i))
        (symTriPoly d (n + 2) (symLoopWord d (Fin.last (n + 1)).1)) := by
    refine poly_eq_of_forall_eval fun Y ↦ ?_
    rw [polynomial_eval_aeval_update, polynomial_eval_aeval_update]
    have hupd (T : ℝ) :
        Function.update (Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) t T) (yVec (n + 2)))
            (Sum.inr c.castSucc) Y =
          Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) t T)
            (Function.update (yVec (n + 2)) c.castSucc Y) := by
      ext x; rcases x with q | q
      · simp
      · by_cases hq : q = c.castSucc
        · subst hq; simp [Function.update_self]
        · rw [Function.update_of_ne (fun h ↦ hq (Sum.inr.inj h)), Sum.elim_inr, Sum.elim_inr,
            Function.update_of_ne hq]
    rw [hupd T₁, hupd T₂, eval_symTriPoly hd, eval_symTriPoly hd]
    have hy0 : Function.update (yVec (n + 2)) c.castSucc Y (Fin.last (n + 1)) = 0 := by
      rw [Function.update_of_ne (Fin.castSucc_lt_last c).ne']
      simp [yVec]
    have hc1 := toConv_polygonalSignature_triChainPts_drop_last hd
      (Fin.snoc (α := fun _ ↦ ℝ) t T₁)
      (Function.update (yVec (n + 2)) c.castSucc Y) hy0
    have hc2 := toConv_polygonalSignature_triChainPts_drop_last hd
      (Fin.snoc (α := fun _ ↦ ℝ) t T₂)
      (Function.update (yVec (n + 2)) c.castSucc Y) hy0
    have hinit_t (T : ℝ) : Fin.init (Fin.snoc (α := fun _ ↦ ℝ) t T) = t := by simp
    simp only [hinit_t] at hc1 hc2
    exact LinearMap.congr_fun (congrArg WithConv.ofConv (hc1.trans hc2.symm)) _
  rw [hpoly]
  simp

private lemma jacMat_last_col_eq_eval {d n : ℕ} (hd : 2 ≤ d) (t : Fin (n + 1) → ℝ)
    (ht0 : t 0 = 1) (T : ℝ) (i : Fin (n + 2)) :
    jacMat d (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t T) i (Fin.last (n + 1)) =
      (colGradPoly hd i.1).eval T := by
  simp only [jacMat, Matrix.submatrix_apply, id_eq, TauCeti.jacobiMatrixAt_apply,
    eval_pderiv_eq_derivative_eval]
  let v := Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) t T) (yVec (n + 2))
  let P_var := MvPolynomial.aeval (fun idx ↦ if idx = Sum.inr (Fin.last (n + 1)) then
    Polynomial.X else Polynomial.C (v idx)) (symTriPoly d (n + 2) (symLoopWord d i.1))
  let P_target : Polynomial ℝ := ∑ r : Fin (2 * i.1 + 4), ∑ j : Fin (2 * i.1 + 5),
    Polynomial.C (2 * polygonalSignature (triPts hd 1 1) (tensorWord d (rotPref hd i.1 r j)) *
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)]
        (triPtsMvPoly (rotSuff hd i.1 r j))).eval T) *
      Polynomial.X ^ onesCount (rotSuff hd i.1 r j)
  have hP_eq : P_var = P_target := by
    refine poly_eq_of_forall_eval fun Y ↦ ?_
    dsimp only [P_var]
    rw [polynomial_eval_aeval_update]
    have hupd : Function.update v (Sum.inr (Fin.last (n + 1))) Y =
        Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) t T)
          (Function.update (yVec (n + 2)) (Fin.last (n + 1)) Y) := by
      ext x; rcases x with q | q
      · simp [v]
      · by_cases hq : q = Fin.last (n + 1)
        · subst hq; simp [Function.update_self]
        · dsimp only [v]
          rw [Function.update_of_ne (fun h ↦ hq (Sum.inr.inj h)), Sum.elim_inr, Sum.elim_inr,
            Function.update_of_ne hq]
    rw [hupd, eval_symTriPoly hd]
    have hcl : triChainPts hd (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t T)
        (Function.update (yVec (n + 2)) (Fin.last (n + 1)) Y) (Fin.last (3 * (n + 2))) =
        triChainPts hd (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t T)
          (Function.update (yVec (n + 2)) (Fin.last (n + 1)) Y) 0 := by
      rw [triChainPts_last, triChainPts_zero]
    rw [polygonalSignature_symLoopWord_of_closed hd hcl]
    have htwo := toConv_polygonalSignature_triChainPts_two hd (j := Fin.last (n + 1))
      (by simp) (Fin.snoc (α := fun _ ↦ ℝ) t T)
      (Function.update (yVec (n + 2)) (Fin.last (n + 1)) Y)
      (fun q hq0 hqn ↦ by rw [Function.update_of_ne hqn]; simp [yVec, hq0])
    have ht0' : Fin.snoc (α := fun _ ↦ ℝ) t T ⟨0, by omega⟩ = 1 := by
      change Fin.snoc (α := fun _ ↦ ℝ) t T (0 : Fin (n + 1)).castSucc = 1
      rw [Fin.snoc_castSucc]; exact ht0
    have hy0' : Function.update (yVec (n + 2)) (Fin.last (n + 1)) Y ⟨0, by omega⟩ = 1 := by
      have hne : (⟨0, by omega⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := Fin.ne_of_val_ne (by simp)
      rw [Function.update_of_ne hne]; simp [yVec]
    have hlast_t : Fin.snoc (α := fun _ ↦ ℝ) t T (Fin.last (n + 1)) = T := by simp
    have hlast_y : Function.update (yVec (n + 2)) (Fin.last (n + 1)) Y (Fin.last (n + 1)) = Y :=
      Function.update_self _ _ _
    rw [ht0', hy0', hlast_t, hlast_y] at htwo
    have hev := LinearMap.congr_fun (congrArg WithConv.ofConv htwo)
      (cycSum (cycWordBase d i.1 hd)).ofShuffle
    rw [WithConv.ofConv_toConv, ofShuffle_cycSum, map_sum, map_sum] at hev
    rw [ofShuffle_cycSum, map_sum, hev]
    simp_rw [convMul_tensorWord, ← tensorWord_def]
    dsimp only [P_target]
    simp only [poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (fun i_1 : Fin j.1 ↦
        cycWordBase d i.1 hd (Fin.castLE (by omega) i_1 + r)) = rotPref hd i.1 r j := rfl
    have h2 : (fun i_1 : Fin (2 * i.1 + 4 - j.1) ↦
        cycWordBase d i.1 hd (⟨j.1 + i_1.1, by omega⟩ + r)) = rotSuff hd i.1 r j := rfl
    rw [h1, h2, ← eval_triPtsMvPoly hd T Y (rotSuff hd i.1 r j)]
    obtain ⟨c, hc⟩ := triPtsMvPoly_eq_C_mul_pow hd (rotSuff hd i.1 r j)
      (fun _ ↦ cycWordBase_zero_or_one hd _)
    have hae : (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)]
        (triPtsMvPoly (rotSuff hd i.1 r j))).eval T =
        c * T ^ zerosCount (rotSuff hd i.1 r j) := by
      rw [hc, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
      simp
    have hmv : MvPolynomial.eval (![T, Y] : Fin 2 → ℝ) (triPtsMvPoly (rotSuff hd i.1 r j)) =
        c * T ^ zerosCount (rotSuff hd i.1 r j) * Y ^ onesCount (rotSuff hd i.1 r j) := by
      rw [hc, MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
        MvPolynomial.eval_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X]
      simp
    rw [hae, hmv]
    ring
  change P_var.derivative.eval (v (Sum.inr (Fin.last (n + 1)))) = (colGradPoly hd i.1).eval T
  have hv0 : v (Sum.inr (Fin.last (n + 1))) = 0 := by simp [v, yVec]
  rw [hv0, hP_eq]
  dsimp only [P_target, colGradPoly]
  simp only [map_sum, Polynomial.derivative_C_mul_X_pow, poly_eval_finset_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.lt_trichotomy (onesCount (rotSuff hd i.1 r j)) 1 with h0 | h1 | hgt
  · have hz : onesCount (rotSuff hd i.1 r j) = 0 := by omega
    rw [ite_eq_right (by omega : onesCount (rotSuff hd i.1 r j) ≠ 1)]
    simp [hz]
  · rw [ite_eq_left h1, h1]
    simp [mul_assoc]
  · have hne : onesCount (rotSuff hd i.1 r j) ≠ 1 := by omega
    rw [ite_eq_right hne]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega : onesCount (rotSuff hd i.1 r j) - 1 ≠ 0)]

private lemma exists_jacMat_det_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    ∀ n : ℕ, ∃ t : Fin (n + 1) → ℝ, t 0 = 1 ∧ (jacMat d (n + 1) t).det ≠ 0
  | 0 => by
    refine ⟨fun _ ↦ 1, rfl, ?_⟩
    rw [Matrix.det_fin_one]
    simp only [jacMat, Matrix.submatrix_apply, id_eq, TauCeti.jacobiMatrixAt_apply,
      eval_pderiv_eq_derivative_eval]
    let v := Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (yVec 1)
    let p_poly := MvPolynomial.aeval (fun i ↦ if i = Sum.inr (0 : Fin 1) then Polynomial.X
        else Polynomial.C (v i)) (symTriPoly d 1 (symLoopWord d 0))
    have hpeq : p_poly = Polynomial.C (-(1 / 2 : ℝ)) * Polynomial.X ^ 2 := by
      refine poly_eq_of_forall_eval fun Y ↦ ?_
      dsimp only [p_poly]
      rw [polynomial_eval_aeval_update]
      have hupd : Function.update v (Sum.inr (0 : Fin 1)) Y =
          Sum.elim (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ Y) := by
        ext x; rcases x with q | q
        · simp [v]
        · rw [Fin.eq_zero q]; simp [Function.update_self]
      rw [hupd, eval_symTriPoly hd]
      have hconv := toConv_polygonalSignature_triChainPts_single_zero hd (le_rfl : 1 ≤ 1)
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ Y)
        (fun q hq ↦ absurd (Fin.eq_zero q) fun h ↦ hq (by rw [h]; rfl))
      have hev := LinearMap.congr_fun (congrArg WithConv.ofConv hconv) (symLoopWord d 0).ofShuffle
      rw [WithConv.ofConv_toConv] at hev
      rw [hev, m0_triPts_val]
      simp
    have hv0 : v (Sum.inr (0 : Fin 1)) = 1 := by simp [v, yVec]
    change p_poly.derivative.eval (v (Sum.inr (0 : Fin 1))) ≠ 0
    rw [hv0, hpeq, Polynomial.derivative_C_mul_X_pow]
    norm_num
  | n + 1 => by
    obtain ⟨t, ht0, hdet⟩ := exists_jacMat_det_ne_zero hd n
    let M₀ : Fin (n + 2) → ℝ := fun i ↦
      ((jacMat d (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t 0)).submatrix i.succAbove
        (Fin.last (n + 1)).succAbove).det
    have hcol_const (T : ℝ) (q : Fin (n + 2)) (c : Fin (n + 1)) :
        jacMat d (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t T) q c.castSucc =
          jacMat d (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t 0) q c.castSucc := by
      induction q using Fin.lastCases with
      | last => exact jacMat_last_col_castSucc_const hd t T 0 c
      | cast r => rw [jacMat_castSucc_eq hd t T r c, jacMat_castSucc_eq hd t 0 r c]
    have hM₀_eq (T : ℝ) (i : Fin (n + 2)) :
        ((jacMat d (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t T)).submatrix i.succAbove
          (Fin.last (n + 1)).succAbove).det = M₀ i := by
      congr 1; ext a b
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      exact hcol_const T (i.succAbove a) b
    have hM₀_last : M₀ (Fin.last (n + 1)) = (jacMat d (n + 1) t).det := by
      dsimp only [M₀]
      congr 1; ext r c
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      exact jacMat_castSucc_eq hd t 0 r c
    let detPoly : Polynomial ℝ := ∑ i : Fin (n + 2),
      Polynomial.C ((-1 : ℝ) ^ (i.1 + (n + 1)) * M₀ i) * colGradPoly hd i.1
    have hdet_eval (T : ℝ) :
        detPoly.eval T = (jacMat d (n + 2) (Fin.snoc (α := fun _ ↦ ℝ) t T)).det := by
      rw [Matrix.det_succ_column _ (Fin.last (n + 1))]
      simp only [detPoly, poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Fin.val_last]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [jacMat_last_col_eq_eval hd t ht0 T i, hM₀_eq T i]; ring
    have hcoeff_ne : detPoly.coeff (2 * (n + 1) + 1) ≠ 0 := by
      dsimp only [detPoly]
      rw [poly_coeff_finset_sum, Finset.sum_eq_single (Fin.last (n + 1))]
      · rw [Polynomial.coeff_C_mul, Fin.val_last, hM₀_last,
          (Even.neg_one_pow ⟨n + 1, by ring⟩), one_mul]
        exact mul_ne_zero hdet (colGradPoly_coeff_ne_zero hd (n + 1))
      · intro i _ hne
        have hilt : i.1 < n + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
          (fun h ↦ hne (Fin.ext h))
        rw [Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt ((colGradPoly_natDegree_le hd i.1).trans_lt
            (by omega)),
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpoly_ne : detPoly ≠ 0 := fun h ↦ hcoeff_ne (by rw [h, Polynomial.coeff_zero])
    have hnot_all : ¬ ∀ T : ℝ, detPoly.IsRoot T := fun hall ↦ hpoly_ne
      (Polynomial.eq_zero_of_infinite_isRoot detPoly (by
        have hs : {T : ℝ | detPoly.IsRoot T} = Set.univ := Set.eq_univ_of_forall hall
        rw [hs]; exact Set.infinite_univ))
    push Not at hnot_all
    obtain ⟨T, hT⟩ := hnot_all
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) t T, ?_, ?_⟩
    · change Fin.snoc (α := fun _ ↦ ℝ) t T (0 : Fin (n + 1)).castSucc = 1
      rw [Fin.snoc_castSucc]; exact ht0
    · rw [← hdet_eval T]
      exact hT

end JacobianDeterminant

/-! ### 4. Main algebraic independence theorem for `symLoopWord d` (`2 ≤ d`) -/

section MainTheorem

private lemma algebraicIndependent_symLoopWord_prefix {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    AlgebraicIndependent ℝ (fun m : Fin N ↦ symLoopWord d m.1) := by
  have : Nontrivial (STW d) := ⟨⟨1, 0, fun h ↦ by
    have hc := congrArg (fun u : STW d ↦ TauCeti.TensorWords.counit ℝ _ u.ofShuffle) h
    rw [TauCeti.ShuffleTensorWords.ofShuffle_one, TauCeti.ShuffleTensorWords.ofShuffle_zero,
      TauCeti.TensorWords.counit_one, map_zero] at hc
    exact one_ne_zero hc⟩⟩
  rcases N with _ | n
  · exact algebraicIndependent_empty_type
  · obtain ⟨t, -, hdet⟩ := exists_jacMat_det_ne_zero hd n
    have hind : AlgebraicIndependent ℝ (fun m : Fin (n + 1) ↦ symTriPoly d (n + 1)
        (symLoopWord d m.1)) :=
      MvPolynomial.algebraicIndependent_of_submatrix_jacobiMatrixAt_det_ne_zero Sum.inr hdet
    exact hind.of_comp (symTriPoly d (n + 1))

/-- For all `2 ≤ d`, the infinite sequence `symLoopWord d : ℕ → ShuffleTensorWords ℝ (Dual d)`
is algebraically independent over `ℝ`. -/
theorem algebraicIndependent_symLoopWord {d : ℕ} (hd : 2 ≤ d) :
    AlgebraicIndependent ℝ (symLoopWord d) :=
  MvPolynomial.algebraicIndependent_of_forall_prefix (algebraicIndependent_symLoopWord_prefix hd)

end MainTheorem

end Papers.arxiv_2412_11283
