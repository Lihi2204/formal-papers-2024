module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v1), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Papers.arxiv_2408_16750.ChargedSectorProjection
public import Papers.arxiv_2408_16750.ChargedTransfer
public import Papers.arxiv_2408_16750.Defs
public import Papers.arxiv_2408_16750.TransferSpectrum

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Free-Semigroup Word Uniqueness and Sector Transfer Norm Bounds

This module proves the combinatorial and norm-bound ingredients for Appendix C of
`arXiv:2408.16750v1` under standard Lean axioms:

1. `freeSemigroup_exp_word_inj`: unique factorization of positive words in
   $g(\varepsilon, s) = a^\varepsilon b^{s+1} a b^{-(s+1)}$ inside `FreeGroup (Fin 2)`.
2. `norm_leftSectorTransferMatrix_le`: sector norm bound `≤ 2` for
   `leftSectorTransferMatrix (blockedGate 1 1 blocks) (rankTwoProj 1) α z`.
3. `leftSectorTransferMatrix_mulVec_of_eig`: equipartition of any peripheral `2 * m`-eigenvector
   across the $m$ charge sectors $\alpha \in \mathrm{Fin}\,m$.

## Source correspondence

* Appendix C, Eqs. (53)–(60) of `arXiv:2408.16750v1`.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

/-! ### 1. Free-Semigroup Word Uniqueness in `FreeGroup (Fin 2)` -/

/-- **Free-semigroup uniqueness in `FreeGroup (Fin 2)`**: any two equal-length positive products
of generators $g(\varepsilon, s) = a^\varepsilon b^{s+1} a b^{-(s+1)}$ ($\varepsilon \in \{0,1\}$,
$s \in \mathbb{N}$) are identical factor-by-factor. -/
theorem freeSemigroup_exp_word_inj :
    ∀ (z : ℕ) (e₁ e₂ : Fin z → Bool) (s₁ s₂ : Fin z → ℕ),
      (List.ofFn fun r : Fin z ↦
        (if e₁ r then FreeGroup.of (0 : Fin 2) else 1) *
          (FreeGroup.of (1 : Fin 2)) ^ (s₁ r + 1) * FreeGroup.of (0 : Fin 2) *
          ((FreeGroup.of (1 : Fin 2)) ^ (s₁ r + 1))⁻¹).prod =
      (List.ofFn fun r : Fin z ↦
        (if e₂ r then FreeGroup.of (0 : Fin 2) else 1) *
          (FreeGroup.of (1 : Fin 2)) ^ (s₂ r + 1) * FreeGroup.of (0 : Fin 2) *
          ((FreeGroup.of (1 : Fin 2)) ^ (s₂ r + 1))⁻¹).prod →
      e₁ = e₂ ∧ s₁ = s₂ := by
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let gen : Bool → ℕ → FreeGroup (Fin 2) := fun ε s ↦
    (if ε then a else 1) * b ^ (s + 1) * a * (b ^ (s + 1))⁻¹
  have hrep_app_sng : ∀ (c d : Bool) (k : ℕ), FreeGroup.IsReduced
      (List.replicate k ((1 : Fin 2), c) ++ [((0 : Fin 2), d)]) := fun c d k ↦ by
    rw [FreeGroup.isReduced_iff_reduce_eq]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, FreeGroup.reduce.cons, ih]
      cases k with
      | zero => simp
      | succ k' => simp [List.replicate_succ]
  have hsng_app_rep : ∀ (c d : Bool) (k : ℕ), FreeGroup.IsReduced
      (((0 : Fin 2), c) :: List.replicate k ((1 : Fin 2), d)) := fun c d k ↦ by
    rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce.cons, FreeGroup.reduce_replicate]
    cases k <;> simp [List.replicate_succ]
  have hinv_rep : ∀ k : ℕ,
      FreeGroup.invRev (List.replicate k ((1 : Fin 2), true)) =
        List.replicate k ((1 : Fin 2), false) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ', FreeGroup.invRev_append, ih, List.replicate_succ]
      rfl
  have hred_shape : ∀ (z : ℕ) (e : Fin (z + 1) → Bool) (s : Fin (z + 1) → ℕ),
      ∃ L : List (Fin 2 × Bool),
        (List.ofFn fun r : Fin (z + 1) ↦ gen (e r) (s r)).prod.toWord =
          (if e 0 then [((0 : Fin 2), true)] else []) ++
            List.replicate (s 0 + 1) ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: L := by
    have hgen_word : ∀ (ε : Bool) (n : ℕ), (gen ε n).toWord =
        (if ε then [((0 : Fin 2), true)] else []) ++
          List.replicate (n + 1) ((1 : Fin 2), true) ++
          ((0 : Fin 2), true) :: List.replicate (n + 1) ((1 : Fin 2), false) := fun ε n ↦ by
      have hm : FreeGroup.IsReduced (List.replicate (n + 1) ((1 : Fin 2), true) ++
          (((0 : Fin 2), true) :: List.replicate (n + 1) ((1 : Fin 2), false))) := by
        have ho := FreeGroup.IsReduced.append_overlap
          (L₁ := List.replicate (n + 1) ((1 : Fin 2), true))
          (L₂ := [((0 : Fin 2), true)])
          (L₃ := List.replicate (n + 1) ((1 : Fin 2), false))
          (hrep_app_sng true true (n + 1)) (hsng_app_rep true false (n + 1)) (by simp)
        simpa only [List.append_assoc, List.singleton_append] using ho
      have hr : FreeGroup.IsReduced ((if ε then [((0 : Fin 2), true)] else []) ++
          List.replicate (n + 1) ((1 : Fin 2), true) ++
          ((0 : Fin 2), true) :: List.replicate (n + 1) ((1 : Fin 2), false)) := by
        cases ε
        · simpa only [Bool.false_eq_true, ↓reduceIte, List.nil_append] using hm
        · have hc := FreeGroup.IsReduced.append_overlap
            (L₁ := [((0 : Fin 2), true)])
            (L₂ := List.replicate (n + 1) ((1 : Fin 2), true))
            (L₃ := ((0 : Fin 2), true) :: List.replicate (n + 1) ((1 : Fin 2), false))
            (by simpa only [List.singleton_append] using hsng_app_rep true true (n + 1))
            hm (by simp)
          simpa only [↓reduceIte, List.append_assoc] using hc
      have hmk : FreeGroup.mk ((if ε then [((0 : Fin 2), true)] else []) ++
          List.replicate (n + 1) ((1 : Fin 2), true) ++
          ((0 : Fin 2), true) :: List.replicate (n + 1) ((1 : Fin 2), false)) = gen ε n := by
        have hif : FreeGroup.mk (if ε then [((0 : Fin 2), true)] else []) =
            if ε then a else 1 := by
          cases ε <;> rfl
        have hb : FreeGroup.mk (List.replicate (n + 1) ((1 : Fin 2), true)) = b ^ (n + 1) := by
          rw [← FreeGroup.toWord_of_pow, FreeGroup.mk_toWord]
        have hbi : FreeGroup.mk (List.replicate (n + 1) ((1 : Fin 2), false)) =
            (b ^ (n + 1))⁻¹ := by
          rw [← hinv_rep, ← FreeGroup.toWord_of_pow, ← FreeGroup.toWord_inv, FreeGroup.mk_toWord]
        rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, show ((0 : Fin 2), true) ::
            List.replicate (n + 1) ((1 : Fin 2), false) =
            [((0 : Fin 2), true)] ++ List.replicate (n + 1) ((1 : Fin 2), false) from rfl,
          ← FreeGroup.mul_mk, hif, hb, hbi, ← mul_assoc]; rfl
      rw [← hmk, FreeGroup.toWord_mk]
      exact hr.reduce_eq
    intro z; induction z with
    | zero =>
      intro e s; refine ⟨List.replicate (s 0 + 1) ((1 : Fin 2), false), ?_⟩
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      exact hgen_word (e 0) (s 0)
    | succ z ih =>
      intro e s
      obtain ⟨L_tl, htl⟩ := ih (fun i ↦ e i.succ) (fun i ↦ s i.succ)
      have hsucc0 : (0 : Fin (z + 1)).succ = (1 : Fin (z + 2)) := rfl
      rw [hsucc0] at htl
      rw [List.ofFn_succ, List.prod_cons, FreeGroup.toWord_mul, hgen_word (e 0) (s 0), htl]
      have htl_red : FreeGroup.IsReduced ((if e 1 then [((0 : Fin 2), true)] else []) ++
          List.replicate (s 1 + 1) ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: L_tl) := by
        rw [← htl]; exact FreeGroup.isReduced_toWord
      have hmid_red : ∃ M : List (Fin 2 × Bool),
          FreeGroup.reduce (List.replicate (s 0 + 1) ((1 : Fin 2), false) ++
            ((if e 1 then [((0 : Fin 2), true)] else []) ++
              List.replicate (s 1 + 1) ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: L_tl)) = M ∧
            FreeGroup.IsReduced (((0 : Fin 2), true) :: M) := by
        by_cases he1 : e 1 = true
        · have h1 : FreeGroup.IsReduced ([((0 : Fin 2), true)] ++
              List.replicate (s 0 + 1) ((1 : Fin 2), false) ++ [((0 : Fin 2), true)]) :=
            FreeGroup.IsReduced.append_overlap
              (L₁ := [((0 : Fin 2), true)])
              (L₂ := List.replicate (s 0 + 1) ((1 : Fin 2), false))
              (L₃ := [((0 : Fin 2), true)])
              (by simpa only [List.singleton_append] using hsng_app_rep true false (s 0 + 1))
              (hrep_app_sng false true (s 0 + 1)) (by simp)
          have h2 : FreeGroup.IsReduced ([((0 : Fin 2), true)] ++
              (List.replicate (s 1 + 1) ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: L_tl)) := by
            simpa only [he1, ↓reduceIte, List.append_assoc] using htl_red
          have hfull := FreeGroup.IsReduced.append_overlap
            (L₁ := [((0 : Fin 2), true)] ++ List.replicate (s 0 + 1) ((1 : Fin 2), false))
            (L₂ := [((0 : Fin 2), true)])
            (L₃ := List.replicate (s 1 + 1) ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: L_tl)
            h1 h2 (by simp)
          have hfull' : FreeGroup.IsReduced (((0 : Fin 2), true) ::
              (List.replicate (s 0 + 1) ((1 : Fin 2), false) ++
                ((if e 1 then [((0 : Fin 2), true)] else []) ++
                  List.replicate (s 1 + 1) ((1 : Fin 2), true) ++
                  ((0 : Fin 2), true) :: L_tl))) := by
            simpa only [he1, ↓reduceIte, List.append_assoc, List.cons_append,
              List.nil_append] using hfull
          have hsub : FreeGroup.IsReduced (List.replicate (s 0 + 1) ((1 : Fin 2), false) ++
              ((if e 1 then [((0 : Fin 2), true)] else []) ++
                List.replicate (s 1 + 1) ((1 : Fin 2), true) ++
                ((0 : Fin 2), true) :: L_tl)) :=
            hfull'.infix ⟨[((0 : Fin 2), true)], [], by simp⟩
          exact ⟨_, hsub.reduce_eq, hfull'⟩
        · have he1f : e 1 = false := Bool.eq_false_iff.mpr he1
          have htl_part : FreeGroup.IsReduced (List.replicate (s 1 + 1) ((1 : Fin 2), true) ++
              ((0 : Fin 2), true) :: L_tl) := by
            simpa only [he1f, Bool.false_eq_true, ↓reduceIte, List.nil_append] using htl_red
          have hred_cancel : ∀ (k m : ℕ) (R : List (Fin 2 × Bool)),
              FreeGroup.IsReduced (List.replicate m ((1 : Fin 2), true) ++
                ((0 : Fin 2), true) :: R) →
              FreeGroup.IsReduced (((0 : Fin 2), true) :: FreeGroup.reduce
                (List.replicate k ((1 : Fin 2), false) ++
                  (List.replicate m ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: R))) := by
            intro k; induction k with
            | zero =>
              intro m R hmR
              simp only [List.replicate_zero, List.nil_append, hmR.reduce_eq]
              cases m with
              | zero =>
                simp only [List.replicate_zero, List.nil_append] at hmR ⊢
                rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce.cons, hmR.reduce_eq]
                simp
              | succ m' =>
                have ho := FreeGroup.IsReduced.append_overlap
                  (L₁ := [((0 : Fin 2), true)])
                  (L₂ := List.replicate (m' + 1) ((1 : Fin 2), true))
                  (L₃ := ((0 : Fin 2), true) :: R)
                  (by simpa only [List.singleton_append] using hsng_app_rep true true (m' + 1))
                  hmR (by simp)
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using ho
            | succ k ihk =>
              intro m R hmR
              cases m with
              | zero =>
                simp only [List.replicate_zero, List.nil_append] at hmR ⊢
                have hk0 := FreeGroup.IsReduced.append_overlap
                  (L₁ := List.replicate (k + 1) ((1 : Fin 2), false))
                  (L₂ := [((0 : Fin 2), true)]) (L₃ := R)
                  (hrep_app_sng false true (k + 1))
                  (by simpa only [List.singleton_append] using hmR) (by simp)
                have hk0' : FreeGroup.IsReduced (List.replicate (k + 1) ((1 : Fin 2), false) ++
                    ((0 : Fin 2), true) :: R) := by
                  simpa only [List.append_assoc, List.singleton_append] using hk0
                rw [hk0'.reduce_eq]
                have ho := FreeGroup.IsReduced.append_overlap
                  (L₁ := [((0 : Fin 2), true)])
                  (L₂ := List.replicate (k + 1) ((1 : Fin 2), false))
                  (L₃ := ((0 : Fin 2), true) :: R)
                  (by simpa only [List.singleton_append] using hsng_app_rep true false (k + 1))
                  hk0' (by simp)
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using ho
              | succ m' =>
                have hred1 : FreeGroup.reduce (List.replicate (k + 1) ((1 : Fin 2), false) ++
                    (List.replicate (m' + 1) ((1 : Fin 2), true) ++
                      ((0 : Fin 2), true) :: R)) =
                    FreeGroup.reduce (List.replicate k ((1 : Fin 2), false) ++
                      (List.replicate m' ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: R)) := by
                  rw [List.replicate_succ']
                  refine FreeGroup.reduce.eq_of_red ?_
                  have hs := (FreeGroup.Red.Step.not (x := (1 : Fin 2)) (b := false)
                    (L₁ := List.replicate k ((1 : Fin 2), false))
                    (L₂ := List.replicate m' ((1 : Fin 2), true) ++
                      ((0 : Fin 2), true) :: R)).to_red
                  simpa only [List.append_assoc, List.replicate_succ, List.cons_append,
                    List.nil_append, Bool.not_false] using hs
                rw [hred1]
                refine ihk m' R (hmR.infix ⟨[((1 : Fin 2), true)], [], ?_⟩)
                simp [List.replicate_succ]
          exact ⟨_, rfl, by
            simpa only [he1f, Bool.false_eq_true, ↓reduceIte, List.nil_append] using
              hred_cancel (s 0 + 1) (s 1 + 1) L_tl htl_part⟩
      obtain ⟨M, hM_eq, hM_red⟩ := hmid_red
      refine ⟨M, ?_⟩
      have hconcat : ((if e 0 then [((0 : Fin 2), true)] else []) ++
          List.replicate (s 0 + 1) ((1 : Fin 2), true) ++
          ((0 : Fin 2), true) :: List.replicate (s 0 + 1) ((1 : Fin 2), false)) ++
          ((if e 1 then [((0 : Fin 2), true)] else []) ++
            List.replicate (s 1 + 1) ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: L_tl) =
          ((if e 0 then [((0 : Fin 2), true)] else []) ++
            List.replicate (s 0 + 1) ((1 : Fin 2), true) ++ [((0 : Fin 2), true)]) ++
            (List.replicate (s 0 + 1) ((1 : Fin 2), false) ++
              ((if e 1 then [((0 : Fin 2), true)] else []) ++
                List.replicate (s 1 + 1) ((1 : Fin 2), true) ++
                  ((0 : Fin 2), true) :: L_tl)) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hpref_red : FreeGroup.IsReduced ((if e 0 then [((0 : Fin 2), true)] else []) ++
          List.replicate (s 0 + 1) ((1 : Fin 2), true) ++ [((0 : Fin 2), true)]) := by
        cases he0 : e 0
        · simpa only [Bool.false_eq_true, ↓reduceIte, List.nil_append] using
            hrep_app_sng true true (s 0 + 1)
        · have ho := FreeGroup.IsReduced.append_overlap
            (L₁ := [((0 : Fin 2), true)])
            (L₂ := List.replicate (s 0 + 1) ((1 : Fin 2), true))
            (L₃ := [((0 : Fin 2), true)])
            (by simpa only [List.singleton_append] using hsng_app_rep true true (s 0 + 1))
            (hrep_app_sng true true (s 0 + 1)) (by simp)
          simpa only [↓reduceIte, List.append_assoc] using ho
      have hfull_red := FreeGroup.IsReduced.append_overlap
        (L₁ := (if e 0 then [((0 : Fin 2), true)] else []) ++
          List.replicate (s 0 + 1) ((1 : Fin 2), true))
        (L₂ := [((0 : Fin 2), true)]) (L₃ := M)
        (by simpa only [List.append_assoc] using hpref_red) hM_red (by simp)
      have hred_pref : FreeGroup.reduce (((if e 0 then [((0 : Fin 2), true)] else []) ++
          List.replicate (s 0 + 1) ((1 : Fin 2), true) ++ [((0 : Fin 2), true)]) ++
          (List.replicate (s 0 + 1) ((1 : Fin 2), false) ++
            ((if e 1 then [((0 : Fin 2), true)] else []) ++
              List.replicate (s 1 + 1) ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: L_tl))) =
          ((if e 0 then [((0 : Fin 2), true)] else []) ++
            List.replicate (s 0 + 1) ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: M) := by
        rw [← FreeGroup.reduce_append_reduce_reduce, hM_eq, hpref_red.reduce_eq]
        simpa only [List.append_assoc, List.cons_append,
          List.nil_append] using hfull_red.reduce_eq
      rwa [hconcat]
  intro z; induction z with
  | zero => intro e₁ e₂ s₁ s₂ _; exact ⟨funext fun i ↦ Fin.elim0 i, funext fun i ↦ Fin.elim0 i⟩
  | succ z ih =>
    intro e₁ e₂ s₁ s₂ hprod
    obtain ⟨L₁, hL₁⟩ := hred_shape z e₁ s₁
    obtain ⟨L₂, hL₂⟩ := hred_shape z e₂ s₂
    have hw := congr_arg FreeGroup.toWord hprod
    change (List.ofFn fun r : Fin (z + 1) ↦ gen (e₁ r) (s₁ r)).prod.toWord =
      (List.ofFn fun r : Fin (z + 1) ↦ gen (e₂ r) (s₂ r)).prod.toWord at hw
    rw [hL₁, hL₂] at hw
    have he0 : e₁ 0 = e₂ 0 := by
      have hhd := congr_arg List.head? hw
      cases h1 : e₁ 0 <;> cases h2 : e₂ 0
      · rfl
      · exfalso
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.nil_append,
          List.replicate_succ, List.cons_append, List.head?_cons, Option.some.injEq,
          Prod.mk.injEq, Fin.isValue, and_true] at hhd
        exact (by decide : ((1 : Fin 2) ≠ 0)) hhd
      · exfalso
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.nil_append,
          List.replicate_succ, List.cons_append, List.head?_cons, Option.some.injEq,
          Prod.mk.injEq, Fin.isValue, and_true] at hhd
        exact (by decide : ((0 : Fin 2) ≠ 1)) hhd
      · rfl
    have hs0 : s₁ 0 = s₂ 0 := by
      have happ : List.replicate (s₁ 0 + 1) ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: L₁ =
          List.replicate (s₂ 0 + 1) ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: L₂ := by
        cases h1 : e₁ 0
        · simpa only [h1, ← he0, Bool.false_eq_true, ↓reduceIte, List.nil_append] using hw
        · simpa only [h1, ← he0, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
            List.cons.injEq, true_and] using hw
      have hcnt : ∀ (k : ℕ) (R : List (Fin 2 × Bool)),
          ((List.replicate k ((1 : Fin 2), true) ++ ((0 : Fin 2), true) :: R).takeWhile
            (fun p ↦ p == ((1 : Fin 2), true))).length = k := fun k R ↦ by
        induction k with
        | zero => simp
        | succ k => simp [List.replicate_succ]
      have hlen := congr_arg (fun l : List (Fin 2 × Bool) ↦
        (l.takeWhile (fun p ↦ p == ((1 : Fin 2), true))).length) happ
      rw [hcnt, hcnt] at hlen; omega
    have htail : (List.ofFn fun r : Fin z ↦ gen (e₁ r.succ) (s₁ r.succ)).prod =
        (List.ofFn fun r : Fin z ↦ gen (e₂ r.succ) (s₂ r.succ)).prod := by
      change (List.ofFn fun r : Fin (z + 1) ↦ gen (e₁ r) (s₁ r)).prod =
        (List.ofFn fun r : Fin (z + 1) ↦ gen (e₂ r) (s₂ r)).prod at hprod
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, he0, hs0] at hprod
      exact mul_left_cancel hprod
    obtain ⟨het, hst⟩ := ih (fun r ↦ e₁ r.succ) (fun r ↦ e₂ r.succ)
      (fun r ↦ s₁ r.succ) (fun r ↦ s₂ r.succ) htail
    exact ⟨funext fun i ↦ Fin.cases he0 (fun j ↦ congr_fun het j) i,
      funext fun i ↦ Fin.cases hs0 (fun j ↦ congr_fun hst j) i⟩

/-! ### 2. Sector Norm Bound `≤ 2` for `leftSectorTransferMatrix` -/

private noncomputable def auxSectorTransferVec {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ∀ (z : ℕ), ((Fin z → FoldedSite d) → ℂ) → (Fin z → FoldedSite d) → FoldedSite d → ℂ
  | 0, φ, _, w₀ => φ (fun i ↦ Fin.elim0 i) * bulletVec d w₀
  | z + 1, φ, σ, w₀ => ∑ τ₀ : FoldedSite d, ∑ w₁ : FoldedSite d,
      foldedGate U (σ 0, w₀) (w₁, τ₀) *
        auxSectorTransferVec U z (fun τ' ↦ φ (Fin.cons τ₀ τ')) (σ ∘ Fin.succ) w₁

private lemma sum_prod_mul_eq_auxSectorTransferVec {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ∀ (z : ℕ) (φ : (Fin z → FoldedSite d) → ℂ) (σ : Fin z → FoldedSite d) (w₀ : FoldedSite d),
      (∑ τ : Fin z → FoldedSite d, ∑ w' : Fin z → FoldedSite d,
        (∏ a : Fin z, foldedGate U (σ a, Fin.cons (α := fun _ ↦ FoldedSite d) w₀ w' a.castSucc)
          (Fin.cons (α := fun _ ↦ FoldedSite d) w₀ w' a.succ, τ a)) *
          bulletVec d (Fin.cons (α := fun _ ↦ FoldedSite d) w₀ w' (Fin.last z)) * φ τ) =
      auxSectorTransferVec U z φ σ w₀
  | 0, φ, _, w₀ => by
      rw [Fintype.sum_unique, Fintype.sum_unique]
      have huniq : (default : Fin 0 → FoldedSite d) = fun i ↦ Fin.elim0 i :=
        Subsingleton.elim _ _
      rw [huniq]; simp [auxSectorTransferVec, mul_comm]
  | z + 1, φ, σ, w₀ => by
      rw [← (Fin.consEquiv fun _ : Fin (z + 1) ↦ FoldedSite d).sum_comp,
        Fintype.sum_prod_type (α₁ := FoldedSite d)]
      simp only [auxSectorTransferVec]
      refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
      conv_lhs =>
        arg 2; ext τ'
        rw [← (Fin.consEquiv fun _ : Fin (z + 1) ↦ FoldedSite d).sum_comp,
          Fintype.sum_prod_type (α₁ := FoldedSite d)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
      rw [← sum_prod_mul_eq_auxSectorTransferVec U z (fun τ' ↦ φ (Fin.cons τ₀ τ'))
        (σ ∘ Fin.succ) w₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w'' _ ↦ ?_
      have hstep :
          (∏ a : Fin (z + 1), foldedGate U
            (σ a, Fin.cons (α := fun _ ↦ FoldedSite d) w₀
              (Fin.cons (α := fun _ ↦ FoldedSite d) w₁ w'') a.castSucc)
            (Fin.cons (α := fun _ ↦ FoldedSite d) w₀
              (Fin.cons (α := fun _ ↦ FoldedSite d) w₁ w'') a.succ,
              Fin.cons (α := fun _ ↦ FoldedSite d) τ₀ τ' a)) *
            bulletVec d (Fin.cons (α := fun _ ↦ FoldedSite d) w₀
              (Fin.cons (α := fun _ ↦ FoldedSite d) w₁ w'') (Fin.last (z + 1))) *
            φ (Fin.cons τ₀ τ') =
          foldedGate U (σ 0, w₀) (w₁, τ₀) *
            ((∏ i : Fin z, foldedGate U
              ((σ ∘ Fin.succ) i, Fin.cons (α := fun _ ↦ FoldedSite d) w₁ w'' i.castSucc)
              (Fin.cons (α := fun _ ↦ FoldedSite d) w₁ w'' i.succ, τ' i)) *
              bulletVec d (Fin.cons (α := fun _ ↦ FoldedSite d) w₁ w'' (Fin.last z)) *
              φ (Fin.cons τ₀ τ')) := by
        rw [Fin.prod_univ_succ, ← Fin.succ_last z]
        simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one,
          Fin.castSucc_succ, Fin.cons_succ, Function.comp_apply]
        ring
      simpa only [Fin.consEquiv_apply] using hstep

/-- A unitary matrix preserves the squared `L²` norm `∑ i, ‖(M *ᵥ v) i‖ ^ 2`. -/
theorem unitary_mulVec_sum_norm_sq {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M ∈ Matrix.unitaryGroup α ℂ) (v : α → ℂ) :
    (∑ i : α, ‖(M *ᵥ v) i‖ ^ 2) = ∑ j : α, ‖v j‖ ^ 2 := by
  have hMM : Mᴴ * M = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM
  have hdot : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hMM,
      Matrix.vecMul_one]
  have hre := congr_arg Complex.re hdot
  have hterm : ∀ (u : α → ℂ) (k : α), (star (u k) * u k).re = ‖u k‖ ^ 2 := fun u k ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  simpa only [dotProduct, Pi.star_apply, Complex.re_sum, hterm] using hre

private lemma sq_sum_le_card_mul_sum_sq_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i : ι, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * f i ^ 2 - (2 * ∑ j ∈ s, f j) * f i + ∑ j ∈ s, f j ^ 2 := fun i ↦ by
      have hsub : ∀ j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * f j * f i + f j ^ 2 := fun _ ↦ by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- **Sector Transfer Norm Bound (`≤ 2`)**: each rank-2 charge sector transfer matrix
`leftSectorTransferMatrix (blockedGate 1 1 blocks) (rankTwoProj 1) α z` has `L²` operator norm at
most `2`. -/
theorem norm_leftSectorTransferMatrix_le {m : ℕ}
    {blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hblocks : ∀ α β : Fin m, IsDualUnitary (blocks α β)) (α : Fin m) (z : ℕ) :
    ‖leftSectorTransferMatrix (blockedGate 1 1 blocks)
        (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) α z‖ ≤ (2 : ℝ) := by
  have hU : blockedGate 1 1 blocks ∈ Matrix.unitaryGroup (Fin (2 * m) × Fin (2 * m)) ℂ :=
    (isDualUnitary_blockedGate 1 1 hblocks).mem_unitaryGroup
  set Pα := rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) α
  have hPα_herm : Pα.IsHermitian := (isCompleteProjSet_rankTwoProj 1).isHermitian α
  have hPα_idem : Pα * Pα = Pα := (isCompleteProjSet_rankTwoProj 1).mul_self α
  have hmulVec : ∀ (φ : (Fin z → FoldedSite (2 * m)) → ℂ) (σ : Fin z → FoldedSite (2 * m)),
      (leftSectorTransferMatrix (blockedGate 1 1 blocks) (rankTwoProj 1) α z *ᵥ φ) σ =
        ∑ w₀ : FoldedSite (2 * m),
          Pα w₀.1 w₀.2 * auxSectorTransferVec (blockedGate 1 1 blocks) z φ σ w₀ := by
    intro φ σ
    simp only [Matrix.mulVec, dotProduct, leftSectorTransferMatrix_apply, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext τ
      rw [← (Fin.consEquiv fun _ : Fin (z + 1) ↦ FoldedSite (2 * m)).sum_comp,
        Fintype.sum_prod_type (α₁ := FoldedSite (2 * m))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
    rw [← foldedSingle_proj_mulVec_bulletVec hPα_herm hPα_idem w₀,
      ← sum_prod_mul_eq_auxSectorTransferVec (blockedGate 1 1 blocks) z φ σ w₀,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hPα_split : ∀ (σ : Fin z → FoldedSite (2 * m)) (φ : (Fin z → FoldedSite (2 * m)) → ℂ),
      (∑ w₀ : FoldedSite (2 * m),
        Pα w₀.1 w₀.2 * auxSectorTransferVec (blockedGate 1 1 blocks) z φ σ w₀) =
        ∑ j : Fin 2, auxSectorTransferVec (blockedGate 1 1 blocks) z φ σ
          (chargeBasisEquiv m (α, j), chargeBasisEquiv m (α, j)) := by
    intro σ φ
    rw [Fintype.sum_prod_type]
    have hdiag : ∀ x₁ x₂ : Fin (2 * m),
        Pα x₁ x₂ * auxSectorTransferVec (blockedGate 1 1 blocks) z φ σ (x₁, x₂) =
          if x₁ = x₂ ∧ ((chargeBasisEquiv m).symm x₁).1 = α then
            auxSectorTransferVec (blockedGate 1 1 blocks) z φ σ (x₁, x₂) else 0 := by
      intro x₁ x₂; simp only [Pα, rankTwoProj_one_apply]; split_ifs <;> simp
    simp_rw [hdiag]
    rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single α (fun β _ hβ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun x₂ _ ↦ by
        rw [ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ absurd (by simpa using h) hβ)]) (by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (chargeBasisEquiv m (α, j))
      (fun x₂ _ hx ↦ by rw [ite_eq_right_iff.mpr (fun ⟨h1, _⟩ ↦ absurd h1.symm hx)])
      (by simp)]
    simp [Equiv.symm_apply_apply]
  have h_sector_sum : ∀ (n : ℕ) (α' : Fin m) (φ : (Fin n → FoldedSite (2 * m)) → ℂ),
      (∑ σ : Fin n → FoldedSite (2 * m), ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
        ‖auxSectorTransferVec (blockedGate 1 1 blocks) n φ σ
          (chargeBasisEquiv m (α', j₁), chargeBasisEquiv m (α', j₂))‖ ^ 2) =
        (2 : ℝ) * ∑ τ : Fin n → FoldedSite (2 * m), ‖φ τ‖ ^ 2 := by
    intro n α'; induction n with
    | zero =>
      intro φ
      rw [Fintype.sum_unique]; conv_rhs => rw [Fintype.sum_unique]
      have hbul : (∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ‖bulletVec (2 * m)
          (chargeBasisEquiv m (α', j₁), chargeBasisEquiv m (α', j₂))‖ ^ 2) = 2 := by
        have hrow : ∀ j₁ : Fin 2, (∑ j₂ : Fin 2, ‖bulletVec (2 * m)
            (chargeBasisEquiv m (α', j₁), chargeBasisEquiv m (α', j₂))‖ ^ 2) = 1 := fun j₁ ↦ by
          rw [Finset.sum_eq_single j₁ (fun j₂ _ hj ↦ by
            have hne : chargeBasisEquiv m (α', j₁) ≠ chargeBasisEquiv m (α', j₂) := fun h ↦
              hj ((Prod.mk.inj ((chargeBasisEquiv m).injective h)).2.symm)
            simp [bulletVec_apply, hne]) (by simp)]
          simp [bulletVec_apply]
        simp_rw [hrow]; norm_num
      have huniq : (default : Fin 0 → FoldedSite (2 * m)) = fun i ↦ Fin.elim0 i :=
        Subsingleton.elim _ _
      rw [huniq]
      simp_rw [auxSectorTransferVec, norm_mul, mul_pow, ← Finset.mul_sum, hbul, mul_comm]
    | succ n ih =>
      intro φ
      have hfU : foldedGate (blockedGate 1 1 blocks) ∈
          Matrix.unitaryGroup (FoldedSite (2 * m) × FoldedSite (2 * m)) ℂ :=
        foldedGate_mem_unitaryGroup hU
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ FoldedSite (2 * m)).sum_comp,
        Fintype.sum_prod_type (α₁ := FoldedSite (2 * m)), Finset.sum_comm]
      have hgate_zero_of_w : ∀ (σ₀ : FoldedSite (2 * m)) (w₀ w₁ τ₀ : FoldedSite (2 * m)),
          ((chargeBasisEquiv m).symm w₀.1).1 = α' → ((chargeBasisEquiv m).symm w₀.2).1 = α' →
          (((chargeBasisEquiv m).symm w₁.1).1 ≠ α' ∨ ((chargeBasisEquiv m).symm w₁.2).1 ≠ α') →
          foldedGate (blockedGate 1 1 blocks) (σ₀, w₀) (w₁, τ₀) = 0 := by
        intro σ₀ w₀ w₁ τ₀ hw01 hw02 hw1
        simp only [foldedGate_apply, blockedGate_one_one_apply]
        rcases hw1 with h1 | h2
        · have hnot : ¬(((chargeBasisEquiv m).symm σ₀.1).1 =
              ((chargeBasisEquiv m).symm τ₀.1).1 ∧
              ((chargeBasisEquiv m).symm w₀.1).1 = ((chargeBasisEquiv m).symm w₁.1).1) :=
            fun h ↦ h1 (hw01.symm.trans h.2).symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul]
        · have hnot : ¬(((chargeBasisEquiv m).symm σ₀.2).1 =
              ((chargeBasisEquiv m).symm τ₀.2).1 ∧
              ((chargeBasisEquiv m).symm w₀.2).1 = ((chargeBasisEquiv m).symm w₁.2).1) :=
            fun h ↦ h2 (hw02.symm.trans h.2).symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), star_zero, mul_zero]
      have hgate_zero_of_other : ∀ (σ₀ : FoldedSite (2 * m)) (w₀ w₁ τ₀ : FoldedSite (2 * m)),
          (((chargeBasisEquiv m).symm w₀.1).1 ≠ α' ∨ ((chargeBasisEquiv m).symm w₀.2).1 ≠ α') →
          ((chargeBasisEquiv m).symm w₁.1).1 = α' → ((chargeBasisEquiv m).symm w₁.2).1 = α' →
          foldedGate (blockedGate 1 1 blocks) (σ₀, w₀) (w₁, τ₀) = 0 := by
        intro σ₀ w₀ w₁ τ₀ hw0 hw11 hw12
        simp only [foldedGate_apply, blockedGate_one_one_apply]
        rcases hw0 with h1 | h2
        · have hnot : ¬(((chargeBasisEquiv m).symm σ₀.1).1 =
              ((chargeBasisEquiv m).symm τ₀.1).1 ∧
              ((chargeBasisEquiv m).symm w₀.1).1 = ((chargeBasisEquiv m).symm w₁.1).1) :=
            fun h ↦ h1 (h.2.trans hw11)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul]
        · have hnot : ¬(((chargeBasisEquiv m).symm σ₀.2).1 =
              ((chargeBasisEquiv m).symm τ₀.2).1 ∧
              ((chargeBasisEquiv m).symm w₀.2).1 = ((chargeBasisEquiv m).symm w₁.2).1) :=
            fun h ↦ h2 (h.2.trans hw12)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), star_zero, mul_zero]
      have hstep : ∀ σ' : Fin n → FoldedSite (2 * m),
          (∑ σ₀ : FoldedSite (2 * m), ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
            ‖auxSectorTransferVec (blockedGate 1 1 blocks) (n + 1) φ
              ((Fin.consEquiv fun _ : Fin (n + 1) ↦ FoldedSite (2 * m)) (σ₀, σ'))
              (chargeBasisEquiv m (α', j₁), chargeBasisEquiv m (α', j₂))‖ ^ 2) =
          ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ τ₀ : FoldedSite (2 * m),
            ‖auxSectorTransferVec (blockedGate 1 1 blocks) n
              (fun τ' ↦ φ (Fin.cons τ₀ τ')) σ'
              (chargeBasisEquiv m (α', k₁), chargeBasisEquiv m (α', k₂))‖ ^ 2 := by
        intro σ'
        let g : FoldedSite (2 * m) × FoldedSite (2 * m) → ℂ := fun q ↦
          if ((chargeBasisEquiv m).symm q.1.1).1 = α' ∧
              ((chargeBasisEquiv m).symm q.1.2).1 = α' then
            auxSectorTransferVec (blockedGate 1 1 blocks) n
              (fun τ' ↦ φ (Fin.cons q.2 τ')) σ' q.1
          else 0
        have hfg : ∀ σ₀ : FoldedSite (2 * m), ∀ w₀ : FoldedSite (2 * m),
            (if ((chargeBasisEquiv m).symm w₀.1).1 = α' ∧
                ((chargeBasisEquiv m).symm w₀.2).1 = α' then
              auxSectorTransferVec (blockedGate 1 1 blocks) (n + 1) φ
                (Fin.cons (α := fun _ ↦ FoldedSite (2 * m)) σ₀ σ') w₀
            else 0) = (foldedGate (blockedGate 1 1 blocks) *ᵥ g) (σ₀, w₀) := by
          intro σ₀ w₀
          simp only [Matrix.mulVec, dotProduct,
            Fintype.sum_prod_type (α₁ := FoldedSite (2 * m)), g]
          by_cases hw₀ : ((chargeBasisEquiv m).symm w₀.1).1 = α' ∧
              ((chargeBasisEquiv m).symm w₀.2).1 = α'
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw₀ h)]
            simp only [auxSectorTransferVec, Fin.cons_zero]
            have hc : (Fin.cons (α := fun _ ↦ FoldedSite (2 * m)) σ₀ σ' ∘ Fin.succ) = σ' :=
              funext fun _ ↦ rfl
            rw [hc, Finset.sum_comm]
            refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun τ₀ _ ↦ ?_
            by_cases hw₁ : ((chargeBasisEquiv m).symm w₁.1).1 = α' ∧
                ((chargeBasisEquiv m).symm w₁.2).1 = α'
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw₁ h)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw₁), mul_zero]
              have hor : ((chargeBasisEquiv m).symm w₁.1).1 ≠ α' ∨
                  ((chargeBasisEquiv m).symm w₁.2).1 ≠ α' := by
                by_contra! hh; exact hw₁ hh
              rw [hgate_zero_of_w σ₀ w₀ w₁ τ₀ hw₀.1 hw₀.2 hor, zero_mul]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw₀)]
            symm; refine Finset.sum_eq_zero fun w₁ _ ↦ Finset.sum_eq_zero fun τ₀ _ ↦ ?_
            by_cases hw₁ : ((chargeBasisEquiv m).symm w₁.1).1 = α' ∧
                ((chargeBasisEquiv m).symm w₁.2).1 = α'
            · have hor : ((chargeBasisEquiv m).symm w₀.1).1 ≠ α' ∨
                  ((chargeBasisEquiv m).symm w₀.2).1 ≠ α' := by
                by_contra! hh; exact hw₀ hh
              rw [hgate_zero_of_other σ₀ w₀ w₁ τ₀ hor hw₁.1 hw₁.2, zero_mul]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw₁), mul_zero]
        have hlhs_eq : (∑ σ₀ : FoldedSite (2 * m), ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
            ‖auxSectorTransferVec (blockedGate 1 1 blocks) (n + 1) φ
              ((Fin.consEquiv fun _ : Fin (n + 1) ↦ FoldedSite (2 * m)) (σ₀, σ'))
              (chargeBasisEquiv m (α', j₁), chargeBasisEquiv m (α', j₂))‖ ^ 2) =
            ∑ q : FoldedSite (2 * m) × FoldedSite (2 * m),
              ‖(foldedGate (blockedGate 1 1 blocks) *ᵥ g) q‖ ^ 2 := by
          rw [Fintype.sum_prod_type (α₁ := FoldedSite (2 * m))]
          refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
          rw [Fintype.sum_prod_type, ← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
          have hcollapse1 : ∀ β : Fin m, ∀ j₁ : Fin 2,
              (∑ x₂ : Fin (2 * m),
                ‖(foldedGate (blockedGate 1 1 blocks) *ᵥ g)
                  (σ₀, (chargeBasisEquiv m (β, j₁), x₂))‖ ^ 2) =
              if β = α' then
                ∑ j₂ : Fin 2, ‖auxSectorTransferVec (blockedGate 1 1 blocks) (n + 1) φ
                  (Fin.cons (α := fun _ ↦ FoldedSite (2 * m)) σ₀ σ')
                  (chargeBasisEquiv m (α', j₁), chargeBasisEquiv m (α', j₂))‖ ^ 2
              else 0 := fun β j₁ ↦ by
            rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
            by_cases hβ : β = α'
            · subst hβ; simp only [↓reduceIte]
              rw [Finset.sum_eq_single β (fun γ _ hγ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by
                have hg0 := hfg σ₀ (chargeBasisEquiv m (β, j₁), chargeBasisEquiv m (γ, j₂))
                simp only [Equiv.symm_apply_apply] at hg0
                rw [← hg0]; rw [ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ absurd h hγ)]; simp)
                (by simp)]
              refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
              have hg1 := hfg σ₀ (chargeBasisEquiv m (β, j₁), chargeBasisEquiv m (β, j₂))
              simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte] at hg1
              rw [← hg1]
            · simp only [hβ, ↓reduceIte]
              refine Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
              have hg0 := hfg σ₀ (chargeBasisEquiv m (β, j₁), chargeBasisEquiv m (γ, j₂))
              simp only [Equiv.symm_apply_apply, hβ, false_and, ↓reduceIte] at hg0
              rw [← hg0]; simp
          simp_rw [hcollapse1]
          rw [Finset.sum_eq_single α' (fun β _ hβ ↦ Finset.sum_eq_zero fun j₁ _ ↦ by simp [hβ])
            (by simp)]
          simp
        have hrhs_eq : (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ τ₀ : FoldedSite (2 * m),
            ‖auxSectorTransferVec (blockedGate 1 1 blocks) n
              (fun τ' ↦ φ (Fin.cons τ₀ τ')) σ'
              (chargeBasisEquiv m (α', k₁), chargeBasisEquiv m (α', k₂))‖ ^ 2) =
            ∑ q : FoldedSite (2 * m) × FoldedSite (2 * m), ‖g q‖ ^ 2 := by
          rw [Fintype.sum_prod_type (α₁ := FoldedSite (2 * m))]
          rw [Fintype.sum_prod_type, ← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single α' (fun β _ hβ ↦ Finset.sum_eq_zero fun k₁ _ ↦
            Finset.sum_eq_zero fun x₂ _ ↦ Finset.sum_eq_zero fun τ₀ _ ↦ by
              simp [g, hβ]) (by simp)]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single α' (fun γ _ hγ ↦ Finset.sum_eq_zero fun k₂ _ ↦
            Finset.sum_eq_zero fun τ₀ _ ↦ by simp [g, hγ]) (by simp)]
          exact Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun τ₀ _ ↦ by
            simp [g]
        rw [hlhs_eq, unitary_mulVec_sum_norm_sq hfU g, hrhs_eq]
      simp_rw [hstep]
      conv_lhs => arg 2; ext σ'; arg 2; ext k₁; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext σ'; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      have hih : ∀ τ₀ : FoldedSite (2 * m),
          (∑ σ' : Fin n → FoldedSite (2 * m), ∑ k₁ : Fin 2, ∑ k₂ : Fin 2,
            ‖auxSectorTransferVec (blockedGate 1 1 blocks) n
              (fun τ' ↦ φ (Fin.cons τ₀ τ')) σ'
              (chargeBasisEquiv m (α', k₁), chargeBasisEquiv m (α', k₂))‖ ^ 2) =
          (2 : ℝ) * ∑ τ' : Fin n → FoldedSite (2 * m), ‖φ (Fin.cons τ₀ τ')‖ ^ 2 := fun τ₀ ↦
        ih (fun τ' ↦ φ (Fin.cons τ₀ τ'))
      simp_rw [hih, ← Finset.mul_sum]; congr 1
      have hcons : ∀ (τ₀ : FoldedSite (2 * m)) (τ' : Fin n → FoldedSite (2 * m)),
          Fin.cons τ₀ τ' = (Fin.consEquiv fun _ : Fin (n + 1) ↦ FoldedSite (2 * m)) (τ₀, τ') :=
        fun _ _ ↦ rfl
      simp_rw [hcons, ← Fintype.sum_prod_type
        (f := fun p : FoldedSite (2 * m) × (Fin n → FoldedSite (2 * m)) ↦
          ‖φ ((Fin.consEquiv fun _ : Fin (n + 1) ↦ FoldedSite (2 * m)) p)‖ ^ 2)]
      exact (Fin.consEquiv fun _ : Fin (n + 1) ↦ FoldedSite (2 * m)).sum_comp fun τ ↦ ‖φ τ‖ ^ 2
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hpt : ∀ σ : Fin z → FoldedSite (2 * m),
      ‖(leftSectorTransferMatrix (blockedGate 1 1 blocks) (rankTwoProj 1) α z *ᵥ x.ofLp) σ‖ ^ 2 ≤
        (2 : ℝ) * ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
          ‖auxSectorTransferVec (blockedGate 1 1 blocks) z x.ofLp σ
            (chargeBasisEquiv m (α, j₁), chargeBasisEquiv m (α, j₂))‖ ^ 2 := by
    intro σ; rw [hmulVec x.ofLp σ, hPα_split σ x.ofLp]
    have hcs : (∑ j : Fin 2, ‖auxSectorTransferVec (blockedGate 1 1 blocks) z x.ofLp σ
        (chargeBasisEquiv m (α, j), chargeBasisEquiv m (α, j))‖) ^ 2 ≤
        (2 : ℝ) * ∑ j : Fin 2, ‖auxSectorTransferVec (blockedGate 1 1 blocks) z x.ofLp σ
          (chargeBasisEquiv m (α, j), chargeBasisEquiv m (α, j))‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq_aux (Finset.univ : Finset (Fin 2))
        (fun j ↦ ‖auxSectorTransferVec (blockedGate 1 1 blocks) z x.ofLp σ
          (chargeBasisEquiv m (α, j), chargeBasisEquiv m (α, j))‖)
    have hsub : (∑ j : Fin 2, ‖auxSectorTransferVec (blockedGate 1 1 blocks) z x.ofLp σ
        (chargeBasisEquiv m (α, j), chargeBasisEquiv m (α, j))‖ ^ 2) ≤
        ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
          ‖auxSectorTransferVec (blockedGate 1 1 blocks) z x.ofLp σ
            (chargeBasisEquiv m (α, j₁), chargeBasisEquiv m (α, j₂))‖ ^ 2 :=
      Finset.sum_le_sum fun j₁ _ ↦ Finset.single_le_sum
        (f := fun j₂ : Fin 2 ↦
          ‖auxSectorTransferVec (blockedGate 1 1 blocks) z x.ofLp σ
            (chargeBasisEquiv m (α, j₁), chargeBasisEquiv m (α, j₂))‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₁)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hsub (by norm_num)))
  have hsum : ∑ σ : Fin z → FoldedSite (2 * m),
      ‖(leftSectorTransferMatrix (blockedGate 1 1 blocks) (rankTwoProj 1) α z *ᵥ x.ofLp) σ‖ ^ 2 ≤
        ((2 : ℝ) * ‖x‖) ^ 2 := by
    calc ∑ σ : Fin z → FoldedSite (2 * m),
          ‖(leftSectorTransferMatrix (blockedGate 1 1 blocks)
            (rankTwoProj 1) α z *ᵥ x.ofLp) σ‖ ^ 2
        ≤ ∑ σ : Fin z → FoldedSite (2 * m), (2 : ℝ) * ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
            ‖auxSectorTransferVec (blockedGate 1 1 blocks) z x.ofLp σ
              (chargeBasisEquiv m (α, j₁), chargeBasisEquiv m (α, j₂))‖ ^ 2 :=
          Finset.sum_le_sum fun σ _ ↦ hpt σ
      _ = (2 : ℝ) * ∑ σ : Fin z → FoldedSite (2 * m), ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
            ‖auxSectorTransferVec (blockedGate 1 1 blocks) z x.ofLp σ
              (chargeBasisEquiv m (α, j₁), chargeBasisEquiv m (α, j₂))‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ((2 : ℝ) * ‖x‖) ^ 2 := by
          rw [h_sector_sum z α x.ofLp, (EuclideanSpace.norm_sq_eq x).symm]; ring
  set y := Matrix.toEuclideanCLM (n := Fin z → FoldedSite (2 * m)) (𝕜 := ℂ)
    (leftSectorTransferMatrix (blockedGate 1 1 blocks) (rankTwoProj 1) α z) x
  have hnorm_lhs : ‖y‖ ^ 2 = ∑ σ : Fin z → FoldedSite (2 * m),
      ‖(leftSectorTransferMatrix (blockedGate 1 1 blocks) (rankTwoProj 1) α z *ᵥ x.ofLp) σ‖ ^ 2 :=
    by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Matrix.ofLp_toEuclideanCLM]
  rw [← hnorm_lhs] at hsum
  nlinarith [norm_nonneg y, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg x)]

/-- **Peripheral-Eigenvector Sector Equipartition**: every peripheral eigenvector `v` of
`leftTransferMatrix (blockedGate 1 1 blocks) z` with `2 * m ≤ ‖μ‖` is an eigenvector of each
sector transfer matrix `leftSectorTransferMatrix (blockedGate 1 1 blocks) (rankTwoProj 1) α z`
with eigenvalue `μ / m`. -/
theorem leftSectorTransferMatrix_mulVec_of_eig {m z : ℕ} (hm : 1 ≤ m)
    {blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hblocks : ∀ α β : Fin m, IsDualUnitary (blocks α β))
    {μ : ℂ} {v : (Fin z → FoldedSite (2 * m)) → ℂ}
    (hv_eig : leftTransferMatrix (blockedGate 1 1 blocks) z *ᵥ v = μ • v)
    (hμ : ((2 * m : ℕ) : ℝ) ≤ ‖μ‖) (α : Fin m) :
    leftSectorTransferMatrix (blockedGate 1 1 blocks) (rankTwoProj 1) α z *ᵥ v =
      (μ / (m : ℂ)) • v := by
  let T : Fin m → Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    fun β ↦ leftSectorTransferMatrix (blockedGate 1 1 blocks) (rankTwoProj 1) β z
  have hU : blockedGate 1 1 blocks ∈ Matrix.unitaryGroup (Fin (2 * m) × Fin (2 * m)) ℂ :=
    (isDualUnitary_blockedGate 1 1 hblocks).mem_unitaryGroup
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_T : ∑ β : Fin m, T β *ᵥ v = μ • v := by
    rw [← Matrix.sum_mulVec, ← leftTransferMatrix_eq_sum_leftSectorTransferMatrix _
      (isCompleteProjSet_rankTwoProj 1) z]
    exact hv_eig
  by_cases hv0 : v = 0
  · subst hv0; simp [Matrix.mulVec_zero, smul_zero]
  have hμ_le : ‖μ‖ ≤ ((2 * m : ℕ) : ℝ) := by
    let x : EuclideanSpace ℂ (Fin z → FoldedSite (2 * m)) := WithLp.toLp 2 v
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦
      hv0 (funext fun σ ↦ congr_fun (congrArg WithLp.ofLp h) σ)
    have hlin : Matrix.toEuclideanCLM (n := Fin z → FoldedSite (2 * m)) (𝕜 := ℂ)
        (leftTransferMatrix (blockedGate 1 1 blocks) z) x = μ • x := by
      ext σ; simpa [x, Matrix.ofLp_toEuclideanCLM] using congr_fun hv_eig σ
    have hbound := (Matrix.l2_opNorm_mulVec
        (leftTransferMatrix (blockedGate 1 1 blocks) z) x).trans
      (mul_le_mul_of_nonneg_right (norm_leftTransferMatrix_le hU z) (norm_nonneg x))
    have hnorm_lhs : ‖(EuclideanSpace.equiv (Fin z → FoldedSite (2 * m)) ℂ).symm
        (leftTransferMatrix (blockedGate 1 1 blocks) z *ᵥ x.ofLp)‖ = ‖μ‖ * ‖x‖ := by
      change ‖Matrix.toEuclideanCLM (n := Fin z → FoldedSite (2 * m)) (𝕜 := ℂ)
        (leftTransferMatrix (blockedGate 1 1 blocks) z) x‖ = _
      rw [hlin, norm_smul]
    rw [hnorm_lhs] at hbound; exact le_of_mul_le_mul_right hbound hx_pos
  have hμ_eq : ‖μ‖ = (2 : ℝ) * (m : ℝ) := by
    have h1 : ((2 * m : ℕ) : ℝ) = (2 : ℝ) * (m : ℝ) := by push_cast; rfl
    linarith
  set c : ℂ := μ / (m : ℂ)
  have hc_norm : ‖c‖ = 2 := by
    simp only [c, norm_div, hμ_eq, Complex.norm_natCast]; field_simp [hm_pos.ne']
  have hsum_sq_T : ∀ β : Fin m,
      (∑ σ : Fin z → FoldedSite (2 * m), ‖(T β *ᵥ v) σ‖ ^ 2) ≤
        (4 : ℝ) * ∑ σ : Fin z → FoldedSite (2 * m), ‖v σ‖ ^ 2 := fun β ↦ by
    let x : EuclideanSpace ℂ (Fin z → FoldedSite (2 * m)) := WithLp.toLp 2 v
    have hx_sq : ‖x‖ ^ 2 = ∑ σ : Fin z → FoldedSite (2 * m), ‖v σ‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq x
    have hvec := (Matrix.l2_opNorm_mulVec (T β) x).trans
      (mul_le_mul_of_nonneg_right (norm_leftSectorTransferMatrix_le hblocks β z) (norm_nonneg x))
    have hlhs : ‖(EuclideanSpace.equiv (Fin z → FoldedSite (2 * m)) ℂ).symm (T β *ᵥ x.ofLp)‖ ^ 2 =
        ∑ σ : Fin z → FoldedSite (2 * m), ‖(T β *ᵥ v) σ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun σ _ ↦ rfl
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hvec 2
    rw [hlhs, mul_pow, hx_sq] at hsq; linarith
  have hnorm_diff : ∑ β : Fin m, ∑ σ : Fin z → FoldedSite (2 * m),
      ‖(T β *ᵥ v - c • v) σ‖ ^ 2 ≤ 0 := by
    have hexp : ∀ (β : Fin m) (σ : Fin z → FoldedSite (2 * m)),
        ‖(T β *ᵥ v - c • v) σ‖ ^ 2 =
          ‖(T β *ᵥ v) σ‖ ^ 2 - 2 * (star c * star (v σ) * (T β *ᵥ v) σ).re +
            4 * ‖v σ‖ ^ 2 := fun β σ ↦ by
      have hre : ∀ z₁ z₂ : ℂ, ‖z₁ - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - 2 * (star z₂ * z₁).re + ‖z₂‖ ^ 2 :=
        fun z₁ z₂ ↦ by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq]
          simp [Complex.normSq_apply]; ring
      rw [Pi.sub_apply, hre, Pi.smul_apply, smul_eq_mul, star_mul, norm_mul, hc_norm, mul_pow,
        mul_comm (star (v σ)) (star c)]
      norm_num
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 : (∑ β : Fin m, ∑ σ : Fin z → FoldedSite (2 * m), ‖(T β *ᵥ v) σ‖ ^ 2) ≤
        (4 : ℝ) * (m : ℝ) * ∑ σ : Fin z → FoldedSite (2 * m), ‖v σ‖ ^ 2 := by
      calc ∑ β : Fin m, ∑ σ : Fin z → FoldedSite (2 * m), ‖(T β *ᵥ v) σ‖ ^ 2
          ≤ ∑ _β : Fin m, (4 : ℝ) * ∑ σ : Fin z → FoldedSite (2 * m), ‖v σ‖ ^ 2 :=
            Finset.sum_le_sum fun β _ ↦ hsum_sq_T β
        _ = (4 : ℝ) * (m : ℝ) * ∑ σ : Fin z → FoldedSite (2 * m), ‖v σ‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum2 : (∑ β : Fin m, ∑ σ : Fin z → FoldedSite (2 * m),
        2 * (star c * star (v σ) * (T β *ᵥ v) σ).re) =
        8 * (m : ℝ) * ∑ σ : Fin z → FoldedSite (2 * m), ‖v σ‖ ^ 2 := by
      rw [Finset.sum_comm]
      have hσ_term : ∀ σ : Fin z → FoldedSite (2 * m),
          (∑ β : Fin m, 2 * (star c * star (v σ) * (T β *ᵥ v) σ).re) =
            8 * (m : ℝ) * ‖v σ‖ ^ 2 := fun σ ↦ by
        rw [← Finset.mul_sum, ← Complex.re_sum]
        have hdot : (∑ β : Fin m, star c * star (v σ) * (T β *ᵥ v) σ) =
            star c * star (v σ) * (μ * v σ) := by
          rw [← Finset.mul_sum]
          have hσ_sum := congr_fun hsum_T σ
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hσ_sum
          rw [hσ_sum]
        rw [hdot]
        have hμc : μ = (m : ℂ) * c := by simp only [c]; field_simp [hm_ne]
        have hcm : (star c * star (v σ) * ((m : ℂ) * c * v σ)).re =
            (4 : ℝ) * (m : ℝ) * ‖v σ‖ ^ 2 := by
          have h1 : star c * c = (4 : ℂ) := by
            rw [Complex.star_def, RCLike.conj_mul, hc_norm]; norm_num
          have h2 : star (v σ) * v σ = ((‖v σ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hprod : star c * star (v σ) * ((m : ℂ) * c * v σ) =
              (4 : ℂ) * (m : ℂ) * ((‖v σ‖ ^ 2 : ℝ) : ℂ) := by
            calc _ = (star c * c) * (m : ℂ) * (star (v σ) * v σ) := by ring
              _ = _ := by rw [h1, h2]
          rw [hprod]; norm_cast
        rw [hμc, hcm]; ring
      simp_rw [hσ_term, ← Finset.mul_sum]
    have hsum3 : (∑ _β : Fin m, ∑ σ : Fin z → FoldedSite (2 * m), 4 * ‖v σ‖ ^ 2) =
        4 * (m : ℝ) * ∑ σ : Fin z → FoldedSite (2 * m), ‖v σ‖ ^ 2 := by
      simp_rw [← Finset.mul_sum]; simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hα0 := (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦
    Finset.sum_nonneg fun σ _ ↦ sq_nonneg _).mp
    (le_antisymm hnorm_diff (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    α (Finset.mem_univ α)
  ext σ
  have hσ0 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ sq_nonneg _).mp hα0
    σ (Finset.mem_univ σ)
  rw [sq_eq_zero_iff, norm_eq_zero] at hσ0
  exact sub_eq_zero.mp hσ0

end Papers.arxiv_2408_16750
