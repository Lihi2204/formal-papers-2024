module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Nechesov, "Functional variant of
   Polynomial Analogue of Gandy's Fixed Point Theorem", arXiv:2407.02515 (v1),
   https://arxiv.org/abs/2407.02515v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02515.Defs
public import Papers.arxiv_2407_02515.FixedPoint
public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Rank-Induction Size and Time-Complexity Bounds

Formalizes the simultaneous rank-induction output-size bound and top-down call-tree work
recurrence for polynomial-time GNF-systems in Andrey Nechesov's *Functional variant of Polynomial
Analogue of Gandy's Fixed Point Theorem* (`arXiv:2407.02515v1`).

## Main declarations

- `exists_rank_size_bound`: simultaneous rank-induction polynomial bound
  `(e (fStar S i w)).length ≤ C * (e w).length ^ p` on the least fixed point `fStar S`.
- `gnfEvalWork`: well-founded recursive evaluation work of `fStar S` on `w` measuring the step
  costs of the initial-function, selector, and reduced-term evaluation machines, child-list
  overhead, and recursive calls on `yVarIndices t`, together with `gnfEvalWork_def` and branch
  lemmas (`gnfEvalWork_of_f₀_ne`, `gnfEvalWork_of_f₀_eq`, `gnfEvalWork_of_γ_none`,
  `gnfEvalWork_of_arity_ne`, `gnfEvalWork_of_γ_some`).
- `exists_rank_size_and_work_bound`: simultaneous rank-induction bound on both output encoding
  length and `gnfEvalWork S Mf Mγ Meval i w`.

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` lines 101--157:
  simultaneous rank induction for `|f_i(w)| ≤ C * |w|^p` and the call-tree time complexity
  recurrence `t(f_i(w)) ≤ 36 * C^{p+1} * (r(w) + 1) * |w|^{p^2 + 1}`.
-/

public section

namespace Papers.arxiv_2407_02515

open Computability FirstOrder FirstOrder.Language Turing

/-! ### Section 1: Polynomial Domination and Sum-of-Powers Helpers -/

private lemma exists_poly_dom (P : Polynomial ℕ) :
    ∃ c ≥ 1, ∃ d ≥ 1, ∀ x ≥ 1, P.eval x ≤ c * x ^ d := by
  induction P using Polynomial.induction_on' with
  | add r s hr hs =>
    obtain ⟨c₁, hc₁, d₁, hd₁, h₁⟩ := hr
    obtain ⟨c₂, hc₂, d₂, hd₂, h₂⟩ := hs
    refine ⟨c₁ + c₂, by omega, max d₁ d₂, le_trans hd₁ (le_max_left _ _), fun x hx ↦ ?_⟩
    simp only [Polynomial.eval_add]
    have h1 := (h₁ x hx).trans
      (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hx (le_max_left d₁ d₂)))
    have h2 := (h₂ x hx).trans
      (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hx (le_max_right d₁ d₂)))
    calc
      r.eval x + s.eval x ≤ c₁ * x ^ max d₁ d₂ + c₂ * x ^ max d₁ d₂ := Nat.add_le_add h1 h2
      _ = (c₁ + c₂) * x ^ max d₁ d₂ := (Nat.add_mul _ _ _).symm
  | monomial k c =>
    refine ⟨max 1 c, le_max_left _ _, max 1 k, le_max_left _ _, fun x hx ↦ ?_⟩
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hx (le_max_right _ _))

private lemma exists_uniform_fin_poly_dom {n : ℕ} (P : Fin n → Polynomial ℕ) :
    ∃ C ≥ 1, ∃ d ≥ 1, ∀ (i : Fin n) (x : ℕ), 1 ≤ x → (P i).eval x ≤ C * x ^ d := by
  have hdom : ∀ i : Fin n, ∃ c ≥ 1, ∃ d ≥ 1, ∀ x ≥ 1, (P i).eval x ≤ c * x ^ d :=
    fun i ↦ exists_poly_dom (P i)
  let c (i : Fin n) : ℕ := Classical.choose (hdom i)
  let d (i : Fin n) : ℕ := Classical.choose (Classical.choose_spec (hdom i)).2
  let C : ℕ := max 1 (Finset.univ.sup c)
  let D : ℕ := max 1 (Finset.univ.sup d)
  refine ⟨C, le_max_left _ _, D, le_max_left _ _, fun i x hx ↦ ?_⟩
  have hev := (Classical.choose_spec (Classical.choose_spec (hdom i)).2).2 x hx
  have hc_le : c i ≤ C := (Finset.le_sup (f := c) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hd_le : d i ≤ D := (Finset.le_sup (f := d) (Finset.mem_univ i)).trans (le_max_right _ _)
  exact hev.trans (Nat.mul_le_mul hc_le (Nat.pow_le_pow_right hx hd_le))

private lemma add_pow_ge_pow_add_pow (u v p : ℕ) (hp : 1 ≤ p) :
    u ^ p + v ^ p ≤ (u + v) ^ p := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  clear hp
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (u ^ (k + 1) + v ^ (k + 1)) * (u + v) ≤ (u + v) ^ (k + 1) * (u + v) :=
      Nat.mul_le_mul_right _ ih
    have hleft : u ^ (k + 1 + 1) + v ^ (k + 1 + 1) ≤ (u ^ (k + 1) + v ^ (k + 1)) * (u + v) := by
      rw [pow_succ u (k + 1), pow_succ v (k + 1), mul_add, add_mul, add_mul]
      omega
    calc
      u ^ (k + 1 + 1) + v ^ (k + 1 + 1)
        ≤ (u ^ (k + 1) + v ^ (k + 1)) * (u + v) := hleft
      _ ≤ (u + v) ^ (k + 1) * (u + v) := hmul
      _ = (u + v) ^ (k + 1 + 1) := (pow_succ _ _).symm

private lemma sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (∑ r ∈ s, f r ^ p) ≤ (∑ r ∈ s, f r) ^ p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (add_pow_ge_pow_add_pow _ _ p hp)

private lemma sum_fin_getD_eq_map_sum {α : Type*} (xs : List α) (d : α) (g : α → ℕ) :
    (∑ r : Fin xs.length, g (xs.getD r.1 d)) = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    exact congrArg (g x + ·) ih

private lemma sum_map_mul_right {α : Type*} (xs : List α) (g : α → ℕ) (b : ℕ) :
    (xs.map fun u ↦ g u * b).sum = (xs.map g).sum * b := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_mul]

private lemma sum_ofFn_eq {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f).sum = ∑ r : Fin k, f r := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.ofFn_succ, Fin.sum_univ_succ, ih]

private lemma sum_children_length_le {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} [hEnc : IsPolyHWListEncoding e falseAtom] (w : HWList M) :
    (w.children.map fun u ↦ (e u).length).sum ≤ (e w).length := by
  cases w with
  | atom _ => simp
  | list ws =>
    rw [HWList.children_list]
    exact hEnc.sum_children_length_le ws

private lemma sum_fin_children_length_le {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} [hEnc : IsPolyHWListEncoding e falseAtom] {w : HWList M} {k : ℕ}
    (har : w.arity = k) :
    (∑ r : Fin k, (e (w.children.getD r.1 (.atom falseAtom))).length) ≤ (e w).length := by
  cases w with
  | atom a =>
    rw [HWList.arity_atom] at har
    subst har
    simp
  | list ws =>
    rw [HWList.arity_list] at har
    subst har
    rw [HWList.children_list]
    exact (sum_fin_getD_eq_map_sum ws (.atom falseAtom) fun u ↦ (e u).length).trans_le
      (hEnc.sum_children_length_le ws)

private lemma length_encodeHWList_children_le {M Γ : Type} [Finite Γ] (e : HWList M → List Γ)
    (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom] (w : HWList M) :
    (encodeHWList e w.children).length ≤ (2 * finiteSymbolBitWidth Γ + 2) * (e w).length := by
  rw [length_encodeHWList, sum_map_mul_right, ← HWList.arity_eq_children_length]
  have hsum := sum_children_length_le (e := e) (falseAtom := falseAtom) w
  have har := arity_le_length_of_polyHW e falseAtom w
  have hmul : (w.children.map fun u ↦ (e u).length).sum * finiteSymbolBitWidth Γ ≤
      (e w).length * finiteSymbolBitWidth Γ :=
    Nat.mul_le_mul_right _ hsum
  nlinarith

private lemma exists_f₀_length_bound {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) [hS : IsPolyGNFSystem S] :
    ∃ C ≥ 1, ∃ d ≥ 1, ∀ (i : Fin n) (w : HWList M),
      (e (S.f₀ i w)).length ≤ C * (e w).length ^ d := by
  have hf : ∀ i : Fin n, ∃ P : Polynomial ℕ,
      ∀ w : HWList M, (e (S.f₀ i w)).length ≤ P.eval (e w).length :=
    fun i ↦ (hS.computable_f₀ i).exists_output_length_poly
  let P (i : Fin n) : Polynomial ℕ := Classical.choose (hf i)
  obtain ⟨C, hC, d, hd, hdom⟩ := exists_uniform_fin_poly_dom P
  refine ⟨C, hC, d, hd, fun i w ↦ ?_⟩
  have h1 := Classical.choose_spec (hf i) w
  exact h1.trans (hdom i _ (hS.toIsPolyHWListEncoding.one_le_length w))

private lemma exists_gamma_term_bound {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) [hS : IsPolyGNFSystem S] :
    ∃ C ≥ 1, ∃ d ≥ 1, ∀ (i : Fin n) (w : HWList M) {k : ℕ}
      {t : (withUnaryFuns L₀ n).Term (Fin k)},
      S.γ i w = some ⟨k, t⟩ → (S.eTerm ⟨k, t⟩).length ≤ C * (e w).length ^ d := by
  have hγ : ∀ i : Fin n, ∃ P : Polynomial ℕ,
      ∀ w : HWList M, (encodeOptionBits S.eTerm (S.γ i w)).length ≤ P.eval (e w).length :=
    fun i ↦ (hS.computable_γ i).exists_output_length_poly
  let P (i : Fin n) : Polynomial ℕ := Classical.choose (hγ i)
  obtain ⟨C, hC, d, hd, hdom⟩ := exists_uniform_fin_poly_dom P
  refine ⟨C, hC, d, hd, fun i w k t hsome ↦ ?_⟩
  have hlen : (S.eTerm ⟨k, t⟩).length ≤ (encodeOptionBits S.eTerm (S.γ i w)).length := by
    rw [hsome, encodeOptionBits_some, List.length_cons]
    exact Nat.le_succ _
  have h1 := Classical.choose_spec (hγ i) w
  exact hlen.trans (h1.trans (hdom i _ (hS.toIsPolyHWListEncoding.one_le_length w)))

/-! ### Section 2: Simultaneous Rank-Induction Output-Size Bound -/

/-- Simultaneous rank-induction output-size bound for the least fixed point `fStar S` of a
polynomial-time GNF-system `S`: there exist uniform constants `C ≥ 1` and `p ≥ 1` such that
`(e (fStar S i w)).length ≤ C * (e w).length ^ p` for all `i : Fin n` and `w : HWList M`. -/
theorem exists_rank_size_bound {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) [hS : IsPolyGNFSystem S] :
    ∃ C ≥ 1, ∃ p ≥ 1, ∀ (i : Fin n) (w : HWList M),
      (e (fStar S i w)).length ≤ C * (e w).length ^ p := by
  obtain ⟨Cf, hCf, df, hdf, hf_bound⟩ := exists_f₀_length_bound S
  obtain ⟨Cγ, hCγ, dγ, hdγ, hγ_bound⟩ := exists_gamma_term_bound S
  obtain ⟨Peval, hPeval⟩ := hS.computable_evalTerm.exists_output_length_poly
  obtain ⟨ce, hce, de, hde, heval_dom⟩ := exists_poly_dom Peval
  let A : ℕ := Cγ + (2 * finiteSymbolBitWidth Γ + 2)
  have hA : 1 ≤ A := by omega
  let Cempty : ℕ := ce * A ^ de
  let dempty : ℕ := dγ * de
  have hCempty : 1 ≤ Cempty := Nat.mul_pos hce (Nat.pow_pos hA)
  have hdempty : 1 ≤ dempty := Nat.mul_pos hdγ hde
  let Catom : ℕ := max 1 (e (.atom falseAtom)).length
  let C : ℕ := max Cf (max Cempty Catom)
  let p : ℕ := max df dempty
  have hC : 1 ≤ C := hCf.trans (le_max_left _ _)
  have hp : 1 ≤ p := hdf.trans (le_max_left _ _)
  refine ⟨C, hC, p, hp, fun i w ↦ ?_⟩
  refine HWList.rank_induction (P := fun v ↦
    ∀ j : Fin n, (e (fStar S j v)).length ≤ C * (e v).length ^ p)
    (fun v ih j ↦ ?_) w i
  have hv_pos : 1 ≤ (e v).length := hS.toIsPolyHWListEncoding.one_le_length v
  have hpow_pos : 1 ≤ (e v).length ^ p := Nat.pow_pos hv_pos
  have hC_atom : (e (.atom falseAtom)).length ≤ C * (e v).length ^ p := by
    have h1 : (e (.atom falseAtom)).length ≤ Catom := le_max_right _ _
    have h2 : Catom ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc
      (e (.atom falseAtom)).length ≤ C := h1.trans h2
      _ = C * 1 := (Nat.mul_one C).symm
      _ ≤ C * (e v).length ^ p := Nat.mul_le_mul_left C hpow_pos
  by_cases hf : S.f₀ j v = .atom falseAtom
  · cases hγ : S.γ j v with
    | none =>
      rw [fStar_of_γ_none S hf hγ]
      exact hC_atom
    | some kt =>
      rcases kt with ⟨k, t⟩
      by_cases har : v.arity = k
      · rw [fStar_of_γ_some S hf hγ har]
        set ws : Fin k → HWList M := fun r ↦ v.children.getD r.1 (.atom falseAtom)
        by_cases hy : (yVarIndices t).Nonempty
        · have hgnf := hS.gnf_terms j ⟨k, t⟩ (S.γ_mem j v _ hγ)
          by_cases hex : ∃ r : Fin k, ∃ j' : Fin n,
              recCallTarget t r = some j' ∧ fStar S j' (ws r) = .atom falseAtom
          · rw [strictEvalTerm_def]
            simp only [hex, ↓reduceIte]
            exact hC_atom
          · rw [strictEvalTerm_def]
            simp only [hex, ↓reduceIte]
            let val : Fin k ⊕ Fin k → HWList M := Sum.elim ws fun r ↦
              match recCallTarget t r with
              | some j' => fStar S j' (ws r)
              | none => .atom falseAtom
            have hsb := hS.size_bound_of_nonempty_y j ⟨k, t⟩ (S.γ_mem j v _ hγ) hy val
            have hx_le : ∀ r ∈ xVarIndices t,
                (e (val (.inl r))).length ≤ C * (e (ws r)).length ^ p := by
              intro r _
              have hws_pos : 1 ≤ (e (ws r)).length :=
                hS.toIsPolyHWListEncoding.one_le_length (ws r)
              calc
                (e (ws r)).length = 1 * (e (ws r)).length ^ 1 := by simp
                _ ≤ C * (e (ws r)).length ^ p :=
                  Nat.mul_le_mul hC (Nat.pow_le_pow_right hws_pos hp)
            have hy_le : ∀ r ∈ yVarIndices t,
                (e (val (.inr r))).length ≤ C * (e (ws r)).length ^ p := by
              intro r hr
              have his := (isSome_recCallTarget_iff hgnf r).mpr hr
              rcases Option.isSome_iff_exists.mp his with ⟨j', hj'⟩
              have hlt : (ws r).rank < v.rank := rank_children_getD_lt falseAtom har r
              simpa only [val, Sum.elim_inr, hj'] using ih (ws r) hlt j'
            have hdisj : Disjoint (xVarIndices t) (yVarIndices t) :=
              disjoint_xVarIndices_yVarIndices hgnf
            have hsum_union :
                (∑ r ∈ xVarIndices t, (e (val (.inl r))).length) +
                  (∑ r ∈ yVarIndices t, (e (val (.inr r))).length) ≤
                  ∑ r : Fin k, C * (e (ws r)).length ^ p := by
              have h1 := Finset.sum_le_sum hx_le
              have h2 := Finset.sum_le_sum hy_le
              have h3 : (∑ r ∈ xVarIndices t, C * (e (ws r)).length ^ p) +
                  (∑ r ∈ yVarIndices t, C * (e (ws r)).length ^ p) =
                  ∑ r ∈ xVarIndices t ∪ yVarIndices t, C * (e (ws r)).length ^ p :=
                (Finset.sum_union hdisj).symm
              have h4 : ∑ r ∈ xVarIndices t ∪ yVarIndices t, C * (e (ws r)).length ^ p ≤
                  ∑ r : Fin k, C * (e (ws r)).length ^ p :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              exact (Nat.add_le_add h1 h2).trans (h3.le.trans h4)
            have hpow_sum : (∑ r : Fin k, C * (e (ws r)).length ^ p) ≤ C * (e v).length ^ p := by
              rw [← Finset.mul_sum]
              have hsp := sum_pow_le_pow_sum Finset.univ (fun r : Fin k ↦ (e (ws r)).length) hp
              have hch := sum_fin_children_length_le (e := e) (falseAtom := falseAtom) har
              exact Nat.mul_le_mul_left C
                (hsp.trans (Nat.pow_le_pow_left hch p))
            exact hsb.trans (hsum_union.trans hpow_sum)
        · rw [Finset.not_nonempty_iff_eq_empty] at hy
          rw [strictEvalTerm_of_yVarIndices_empty falseAtom L₀ (fStar S)
            (hS.gnf_terms j ⟨k, t⟩ (S.γ_mem j v _ hγ)) hy ws]
          let pArg : (Σ m, (withUnaryFuns L₀ n).Term (Fin m)) ×
              (List (HWList M) × List (HWList M)) := (⟨k, t⟩, (v.children, []))
          have hev_eval := hPeval pArg
          have hreal_eq : (toXYTerm t).realize (Sum.elim ws fun _ ↦ .atom falseAtom) =
              (toXYTerm pArg.1.2).realize
                (Sum.elim (fun r ↦ pArg.2.1.getD r.1 (.atom falseAtom))
                  (fun r ↦ pArg.2.2.getD r.1 (.atom falseAtom))) := by
            rfl
          rw [hreal_eq]
          have harg_len :
              (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))
                pArg).length ≤ A * (e v).length ^ dγ := by
            dsimp only [pArg]
            rw [length_encodeProdList, length_encodeProdList]
            have hnil_len : (encodeHWList e ([] : List (HWList M))).length = 0 := by
              rw [length_encodeHWList]; simp
            have hv_pow : (e v).length ≤ (e v).length ^ dγ := by
              simpa using Nat.pow_le_pow_right hv_pos hdγ
            have h1 := hγ_bound j v hγ
            have h2 := (length_encodeHWList_children_le e falseAtom v).trans
              (Nat.mul_le_mul_left _ hv_pow)
            rw [hnil_len, add_zero]
            exact (Nat.add_le_add h1 h2).trans_eq (Nat.add_mul _ _ _).symm
          have hmono : Peval.eval (encodeProdList S.eTerm
              (encodeProdList (encodeHWList e) (encodeHWList e)) pArg).length ≤
              Peval.eval (A * (e v).length ^ dγ) :=
            Peval.monotone_eval_nat harg_len
          have hA_pos : 1 ≤ A * (e v).length ^ dγ :=
            Nat.mul_pos hA (Nat.pow_pos hv_pos)
          have hdom := heval_dom _ hA_pos
          have hpow_mul : (A * (e v).length ^ dγ) ^ de = A ^ de * (e v).length ^ dempty := by
            rw [mul_pow, ← pow_mul]
          have hCe_le : Cempty ≤ C := (le_max_left _ _).trans (le_max_right _ _)
          have hde_le : dempty ≤ p := le_max_right _ _
          calc
            (e ((toXYTerm pArg.1.2).realize _)).length
              ≤ Peval.eval (A * (e v).length ^ dγ) := hev_eval.trans hmono
            _ ≤ ce * (A * (e v).length ^ dγ) ^ de := hdom
            _ = Cempty * (e v).length ^ dempty := by rw [hpow_mul, mul_assoc]
            _ ≤ C * (e v).length ^ p :=
              Nat.mul_le_mul hCe_le (Nat.pow_le_pow_right hv_pos hde_le)
      · rw [fStar_of_arity_ne S hf hγ har]
        exact hC_atom
  · rw [fStar_of_f₀_ne S hf]
    have h1 := hf_bound j v
    have hC_le : Cf ≤ C := le_max_left _ _
    have hp_le : df ≤ p := le_max_left _ _
    exact h1.trans (Nat.mul_le_mul hC_le (Nat.pow_le_pow_right hv_pos hp_le))

/-! ### Section 3: Call-Tree Evaluation Work and Simultaneous Work Bound -/

private noncomputable def gnfEvalWorkStep {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n)
    (Mf : ∀ i : Fin n, TM2ComputableInPolyTime e e (S.f₀ i))
    (Mγ : ∀ i : Fin n, TM2ComputableInPolyTime e (encodeOptionBits S.eTerm) (S.γ i))
    (Meval : TM2ComputableInPolyTime
      (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
          (fun r ↦ p.2.2.getD r.1 (.atom falseAtom)))))
    (w : HWList M)
    (recFn : ∀ v : HWList M, InvImage (· < ·) HWList.rank v w → Fin n → ℕ)
    (i : Fin n) : ℕ :=
  @ite _ (S.f₀ i w ≠ .atom falseAtom) (Classical.propDecidable _)
    (((Mf i).outputsFun w).steps)
    (match S.γ i w with
    | none => ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps
    | some ⟨k, t⟩ =>
      if har : w.arity = k then
        let ws := fun r : Fin k ↦ w.children.getD r.1 (.atom falseAtom)
        let ys := List.ofFn fun r : Fin k ↦
          match recCallTarget t r with
          | some j => fStar S j (ws r)
          | none => .atom falseAtom
        ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps +
          (w.arity + 1) * (e w).length +
          (Meval.outputsFun (⟨k, t⟩, (w.children, ys))).steps +
          ∑ r ∈ yVarIndices t,
            match recCallTarget t r with
            | some j => recFn (ws r) (rank_children_getD_lt falseAtom har r) j
            | none => 0
      else
        ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps +
          (w.arity + 1) * (e w).length)

/-- Call-tree evaluation work of `fStar S i w` defined by well-founded recursion on `w.rank`,
measuring the step counts of `Mf`, `Mγ`, and `Meval`, child-list overhead `(w.arity + 1) * |e w|`,
and recursive calls on `yVarIndices t`. -/
noncomputable def gnfEvalWork {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n)
    (Mf : ∀ i : Fin n, TM2ComputableInPolyTime e e (S.f₀ i))
    (Mγ : ∀ i : Fin n, TM2ComputableInPolyTime e (encodeOptionBits S.eTerm) (S.γ i))
    (Meval : TM2ComputableInPolyTime
      (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
          (fun r ↦ p.2.2.getD r.1 (.atom falseAtom)))))
    (i : Fin n) (w : HWList M) : ℕ :=
  (InvImage.wf HWList.rank Nat.lt_wfRel.wf).fix (gnfEvalWorkStep S Mf Mγ Meval) w i

/-- Definitional recursive unfolding of `gnfEvalWork`. -/
lemma gnfEvalWork_def {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n)
    (Mf : ∀ i : Fin n, TM2ComputableInPolyTime e e (S.f₀ i))
    (Mγ : ∀ i : Fin n, TM2ComputableInPolyTime e (encodeOptionBits S.eTerm) (S.γ i))
    (Meval : TM2ComputableInPolyTime
      (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
          (fun r ↦ p.2.2.getD r.1 (.atom falseAtom)))))
    (i : Fin n) (w : HWList M) :
    gnfEvalWork S Mf Mγ Meval i w =
      @ite _ (S.f₀ i w ≠ .atom falseAtom) (Classical.propDecidable _)
        (((Mf i).outputsFun w).steps)
        (match S.γ i w with
        | none => ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps
        | some ⟨k, t⟩ =>
          if w.arity = k then
            let ws := fun r : Fin k ↦ w.children.getD r.1 (.atom falseAtom)
            let ys := List.ofFn fun r : Fin k ↦
              match recCallTarget t r with
              | some j => fStar S j (ws r)
              | none => .atom falseAtom
            ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps +
              (w.arity + 1) * (e w).length +
              (Meval.outputsFun (⟨k, t⟩, (w.children, ys))).steps +
              ∑ r ∈ yVarIndices t,
                match recCallTarget t r with
                | some j => gnfEvalWork S Mf Mγ Meval j (ws r)
                | none => 0
          else
            ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps +
              (w.arity + 1) * (e w).length) := by
  change (InvImage.wf HWList.rank Nat.lt_wfRel.wf).fix
    (gnfEvalWorkStep S Mf Mγ Meval) w i = _
  rw [WellFounded.fix_eq]
  dsimp only [gnfEvalWorkStep]
  by_cases hf : S.f₀ i w = .atom falseAtom
  · have hnot : ¬ (S.f₀ i w ≠ .atom falseAtom) := fun h ↦ h hf
    simp only [hnot, ↓reduceIte]
    congr 1
  · simp only [ne_eq, hf, not_false_eq_true, ↓reduceIte]

/-- When `S.f₀ i w ≠ .atom falseAtom`, `gnfEvalWork` only pays the step cost of `Mf i`. -/
theorem gnfEvalWork_of_f₀_ne {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n)
    (Mf : ∀ i : Fin n, TM2ComputableInPolyTime e e (S.f₀ i))
    (Mγ : ∀ i : Fin n, TM2ComputableInPolyTime e (encodeOptionBits S.eTerm) (S.γ i))
    (Meval : TM2ComputableInPolyTime
      (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
          (fun r ↦ p.2.2.getD r.1 (.atom falseAtom)))))
    {i : Fin n} {w : HWList M} (hf : S.f₀ i w ≠ .atom falseAtom) :
    gnfEvalWork S Mf Mγ Meval i w = ((Mf i).outputsFun w).steps := by
  rw [gnfEvalWork_def]
  simp only [ne_eq, hf, not_false_eq_true, ↓reduceIte]

/-- When `S.f₀ i w = .atom falseAtom`, `gnfEvalWork` dispatches on `S.γ i w`. -/
theorem gnfEvalWork_of_f₀_eq {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n)
    (Mf : ∀ i : Fin n, TM2ComputableInPolyTime e e (S.f₀ i))
    (Mγ : ∀ i : Fin n, TM2ComputableInPolyTime e (encodeOptionBits S.eTerm) (S.γ i))
    (Meval : TM2ComputableInPolyTime
      (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
          (fun r ↦ p.2.2.getD r.1 (.atom falseAtom)))))
    {i : Fin n} {w : HWList M} (hf : S.f₀ i w = .atom falseAtom) :
    gnfEvalWork S Mf Mγ Meval i w =
      match S.γ i w with
      | none => ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps
      | some ⟨k, t⟩ =>
        if w.arity = k then
          let ws := fun r : Fin k ↦ w.children.getD r.1 (.atom falseAtom)
          let ys := List.ofFn fun r : Fin k ↦
            match recCallTarget t r with
            | some j => fStar S j (ws r)
            | none => .atom falseAtom
          ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps +
            (w.arity + 1) * (e w).length +
            (Meval.outputsFun (⟨k, t⟩, (w.children, ys))).steps +
            ∑ r ∈ yVarIndices t,
              match recCallTarget t r with
              | some j => gnfEvalWork S Mf Mγ Meval j (ws r)
              | none => 0
        else
          ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps +
            (w.arity + 1) * (e w).length := by
  have hnot : ¬ (S.f₀ i w ≠ .atom falseAtom) := fun h ↦ h hf
  rw [gnfEvalWork_def]
  simp only [hnot, ↓reduceIte]

/-- When `S.f₀ i w = .atom falseAtom` and `S.γ i w = none`, `gnfEvalWork` sums the step costs
of `Mf i` and `Mγ i`. -/
theorem gnfEvalWork_of_γ_none {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n)
    (Mf : ∀ i : Fin n, TM2ComputableInPolyTime e e (S.f₀ i))
    (Mγ : ∀ i : Fin n, TM2ComputableInPolyTime e (encodeOptionBits S.eTerm) (S.γ i))
    (Meval : TM2ComputableInPolyTime
      (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
          (fun r ↦ p.2.2.getD r.1 (.atom falseAtom)))))
    {i : Fin n} {w : HWList M} (hf : S.f₀ i w = .atom falseAtom) (hγ : S.γ i w = none) :
    gnfEvalWork S Mf Mγ Meval i w =
      ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps := by
  rw [gnfEvalWork_of_f₀_eq S Mf Mγ Meval hf]
  rw (occs := .pos [1]) [hγ]

/-- When `S.f₀ i w = .atom falseAtom`, `S.γ i w = some ⟨k, t⟩`, and `w.arity ≠ k`, `gnfEvalWork`
pays the step costs of `Mf i` and `Mγ i` plus the arity-check overhead `(w.arity + 1) * |e w|`. -/
theorem gnfEvalWork_of_arity_ne {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n)
    (Mf : ∀ i : Fin n, TM2ComputableInPolyTime e e (S.f₀ i))
    (Mγ : ∀ i : Fin n, TM2ComputableInPolyTime e (encodeOptionBits S.eTerm) (S.γ i))
    (Meval : TM2ComputableInPolyTime
      (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
          (fun r ↦ p.2.2.getD r.1 (.atom falseAtom)))))
    {i : Fin n} {w : HWList M} {k : ℕ} {t : (withUnaryFuns L₀ n).Term (Fin k)}
    (hf : S.f₀ i w = .atom falseAtom) (hγ : S.γ i w = some ⟨k, t⟩) (har : w.arity ≠ k) :
    gnfEvalWork S Mf Mγ Meval i w =
      ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps +
        (w.arity + 1) * (e w).length := by
  rw [gnfEvalWork_of_f₀_eq S Mf Mγ Meval hf]
  rw (occs := .pos [1]) [hγ]
  simp only [har, ↓reduceIte]

/-- When `S.f₀ i w = .atom falseAtom`, `S.γ i w = some ⟨k, t⟩`, and `w.arity = k`, `gnfEvalWork`
sums local machine steps, child/substitution overhead, `Meval` steps, and recursive work over
`yVarIndices t`. -/
theorem gnfEvalWork_of_γ_some {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n)
    (Mf : ∀ i : Fin n, TM2ComputableInPolyTime e e (S.f₀ i))
    (Mγ : ∀ i : Fin n, TM2ComputableInPolyTime e (encodeOptionBits S.eTerm) (S.γ i))
    (Meval : TM2ComputableInPolyTime
      (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
          (fun r ↦ p.2.2.getD r.1 (.atom falseAtom)))))
    {i : Fin n} {w : HWList M} {k : ℕ} {t : (withUnaryFuns L₀ n).Term (Fin k)}
    (hf : S.f₀ i w = .atom falseAtom) (hγ : S.γ i w = some ⟨k, t⟩) (har : w.arity = k) :
    gnfEvalWork S Mf Mγ Meval i w =
      ((Mf i).outputsFun w).steps + ((Mγ i).outputsFun w).steps +
        (w.arity + 1) * (e w).length +
        (Meval.outputsFun (⟨k, t⟩, (w.children, List.ofFn fun r : Fin k ↦
          match recCallTarget t r with
          | some j => fStar S j (w.children.getD r.1 (.atom falseAtom))
          | none => .atom falseAtom))).steps +
        ∑ r ∈ yVarIndices t,
          match recCallTarget t r with
          | some j => gnfEvalWork S Mf Mγ Meval j (w.children.getD r.1 (.atom falseAtom))
          | none => 0 := by
  rw [gnfEvalWork_of_f₀_eq S Mf Mγ Meval hf]
  rw (occs := .pos [1]) [hγ]
  simp only [har, ↓reduceIte]

/-- Simultaneous rank-induction output-size and call-tree work bound for a polynomial-time
GNF-system `S`: there exist `C ≥ 1` and `p ≥ 1` bounding both `(e (fStar S i w)).length` by
`C * (e w).length ^ p` and `gnfEvalWork S Mf Mγ Meval i w` by
`36 * C ^ (p + 1) * (w.rank + 1) * (e w).length ^ (p ^ 2 + 1)`. -/
theorem exists_rank_size_and_work_bound {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) [hS : IsPolyGNFSystem S]
    (Mf : ∀ i : Fin n, TM2ComputableInPolyTime e e (S.f₀ i))
    (Mγ : ∀ i : Fin n, TM2ComputableInPolyTime e (encodeOptionBits S.eTerm) (S.γ i))
    (Meval : TM2ComputableInPolyTime
      (encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
          (fun r ↦ p.2.2.getD r.1 (.atom falseAtom))))) :
    ∃ C ≥ 1, ∃ p ≥ 1, ∀ (i : Fin n) (w : HWList M),
      (e (fStar S i w)).length ≤ C * (e w).length ^ p ∧
      gnfEvalWork S Mf Mγ Meval i w ≤
        36 * C ^ (p + 1) * (w.rank + 1) * (e w).length ^ (p ^ 2 + 1) := by
  obtain ⟨C₀, hC₀, p₀, hp₀, hSize⟩ := exists_rank_size_bound S
  obtain ⟨Cft, hCft, dft, hdft, hMf_dom⟩ := exists_uniform_fin_poly_dom (fun i ↦ (Mf i).time)
  obtain ⟨Cγt, hCγt, dγt, hdγt, hMγ_dom⟩ := exists_uniform_fin_poly_dom (fun i ↦ (Mγ i).time)
  obtain ⟨Cγl, hCγl, dγl, hdγl, hγ_len⟩ := exists_gamma_term_bound S
  obtain ⟨ce, hce, de, hde, heval_dom⟩ := exists_poly_dom Meval.time
  let C₀' : ℕ := max C₀ (e (.atom falseAtom)).length
  have hC₀' : C₀ ≤ C₀' := le_max_left _ _
  have hC₀'_atom : (e (.atom falseAtom)).length ≤ C₀' := le_max_right _ _
  let B : ℕ := finiteSymbolBitWidth Γ
  let d₁ : ℕ := max dγl p₀
  have hd₁ : 1 ≤ d₁ := hdγl.trans (le_max_left _ _)
  let A₁ : ℕ := Cγl + (2 * B + 2) + (2 * B * C₀' + 2)
  have hA₁ : 1 ≤ A₁ := by omega
  let Keval : ℕ := ce * A₁ ^ de
  have hKeval : 1 ≤ Keval := Nat.mul_pos hce (Nat.pow_pos hA₁)
  let p : ℕ := max 2 (max p₀ (max dft (max dγt (max d₁ de))))
  let C : ℕ := max 2 (max C₀ (max Cft (max Cγt Keval)))
  have hp2 : 2 ≤ p := by omega
  have hp : 1 ≤ p := by omega
  have hp₀_p : p₀ ≤ p := by omega
  have hdft_p : dft ≤ p := by omega
  have hdγt_p : dγt ≤ p := by omega
  have hd₁_p : d₁ ≤ p := by omega
  have hde_p : de ≤ p := by omega
  have hC2 : 2 ≤ C := by omega
  have hC : 1 ≤ C := by omega
  have hC₀_C : C₀ ≤ C := by omega
  have hCft_C : Cft ≤ C := by omega
  have hCγt_C : Cγt ≤ C := by omega
  have hKeval_C : Keval ≤ C := by omega
  have hC_pow : C ≤ C ^ (p + 1) := by
    conv_lhs => rw [← pow_one C]
    exact Nat.pow_le_pow_right hC (by omega)
  have hp_sq : p ≤ p ^ 2 := by
    calc
      p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * p := Nat.mul_le_mul_left p hp
      _ = p ^ 2 := (sq p).symm
  have h2_psq : 2 ≤ p ^ 2 := hp2.trans hp_sq
  have hsize_final : ∀ (i : Fin n) (w : HWList M),
      (e (fStar S i w)).length ≤ C * (e w).length ^ p := fun i w ↦
    (hSize i w).trans
      (Nat.mul_le_mul hC₀_C
        (Nat.pow_le_pow_right (hS.toIsPolyHWListEncoding.one_le_length w) hp₀_p))
  refine ⟨C, hC, p, hp, fun i w ↦ ⟨hsize_final i w, ?_⟩⟩
  refine HWList.rank_induction (P := fun v ↦
    ∀ j : Fin n,
      gnfEvalWork S Mf Mγ Meval j v ≤
        36 * C ^ (p + 1) * (v.rank + 1) * (e v).length ^ (p ^ 2 + 1))
    (fun v ih j ↦ ?_) w i
  have hv_pos : 1 ≤ (e v).length := hS.toIsPolyHWListEncoding.one_le_length v
  let L : ℕ := C ^ (p + 1) * (e v).length ^ (p ^ 2)
  have hL_pow : L ≤ C ^ (p + 1) * (e v).length ^ (p ^ 2 + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv_pos (Nat.le_succ _))
  have hstepF_le : ((Mf j).outputsFun v).steps ≤ L :=
    (((Mf j).outputsFun v).steps_le_m).trans ((hMf_dom j (e v).length hv_pos).trans
      (Nat.mul_le_mul (hCft_C.trans hC_pow) (Nat.pow_le_pow_right hv_pos (hdft_p.trans hp_sq))))
  have hstepγ_le : ((Mγ j).outputsFun v).steps ≤ L :=
    (((Mγ j).outputsFun v).steps_le_m).trans ((hMγ_dom j (e v).length hv_pos).trans
      (Nat.mul_le_mul (hCγt_C.trans hC_pow) (Nat.pow_le_pow_right hv_pos (hdγt_p.trans hp_sq))))
  have harity_le : (v.arity + 1) * (e v).length ≤ L := by
    have har := arity_le_length_of_polyHW e falseAtom v
    have h1 : (v.arity + 1) * (e v).length ≤ 2 * (e v).length ^ 2 := by
      have h2 := Nat.mul_le_mul_right (e v).length (Nat.add_le_add har hv_pos)
      exact h2.trans_eq (by ring)
    exact h1.trans (Nat.mul_le_mul (hC2.trans hC_pow) (Nat.pow_le_pow_right hv_pos h2_psq))
  have hL36 : ∀ m : ℕ, m ≤ 4 * L →
      m ≤ 36 * C ^ (p + 1) * 1 * (e v).length ^ (p ^ 2 + 1) := fun m hm ↦ by
    have h1 := hm.trans (Nat.mul_le_mul_right L (by decide : 4 ≤ 36))
    exact h1.trans ((Nat.mul_le_mul_left 36 hL_pow).trans_eq (by ring))
  have hlocal_bound : ∀ m : ℕ, m ≤ 4 * L →
      m ≤ 36 * C ^ (p + 1) * (v.rank + 1) * (e v).length ^ (p ^ 2 + 1) := fun m hm ↦
    (hL36 m hm).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))))
  by_cases hf : S.f₀ j v = .atom falseAtom
  · cases hγ : S.γ j v with
    | none =>
      rw [gnfEvalWork_of_γ_none S Mf Mγ Meval hf hγ]
      exact hlocal_bound _ (by omega)
    | some kt =>
      rcases kt with ⟨k, t⟩
      by_cases har : v.arity = k
      · rw [gnfEvalWork_of_γ_some S Mf Mγ Meval hf hγ har]
        set ws : Fin k → HWList M := fun r ↦ v.children.getD r.1 (.atom falseAtom)
        let ysFn : Fin k → HWList M := fun r ↦
          match recCallTarget t r with
          | some j' => fStar S j' (ws r)
          | none => .atom falseAtom
        let ys : List (HWList M) := List.ofFn ysFn
        have hys_len_sum : (ys.map fun u ↦ (e u).length).sum ≤ C₀' * (e v).length ^ p₀ := by
          have hmap : (ys.map fun u ↦ (e u).length).sum = ∑ r : Fin k, (e (ysFn r)).length := by
            dsimp only [ys]
            rw [List.map_ofFn]
            exact sum_ofFn_eq _
          rw [hmap]
          have hterm : ∀ r : Fin k, (e (ysFn r)).length ≤ C₀' * (e (ws r)).length ^ p₀ := by
            intro r
            have hws_pos : 1 ≤ (e (ws r)).length :=
              hS.toIsPolyHWListEncoding.one_le_length (ws r)
            dsimp only [ysFn]
            cases hrc : recCallTarget t r with
            | none =>
              have hpow1 : 1 ≤ (e (ws r)).length ^ p₀ := Nat.pow_pos hws_pos
              calc
                (e (.atom falseAtom)).length ≤ C₀' := hC₀'_atom
                _ = C₀' * 1 := (Nat.mul_one C₀').symm
                _ ≤ C₀' * (e (ws r)).length ^ p₀ := Nat.mul_le_mul_left C₀' hpow1
            | some j' =>
              exact (hSize j' (ws r)).trans (Nat.mul_le_mul_right _ hC₀')
          have hsum1 : ∑ r : Fin k, (e (ysFn r)).length ≤
              ∑ r : Fin k, C₀' * (e (ws r)).length ^ p₀ :=
            Finset.sum_le_sum fun r _ ↦ hterm r
          rw [← Finset.mul_sum] at hsum1
          have hsp := sum_pow_le_pow_sum Finset.univ (fun r : Fin k ↦ (e (ws r)).length) hp₀
          have hch := sum_fin_children_length_le (e := e) (falseAtom := falseAtom) har
          exact hsum1.trans (Nat.mul_le_mul_left C₀' (hsp.trans (Nat.pow_le_pow_left hch p₀)))
        have hys_enc_len :
            (encodeHWList e ys).length ≤ (2 * B * C₀' + 2) * (e v).length ^ p₀ := by
          rw [length_encodeHWList, sum_map_mul_right]
          have hlen_ys : ys.length ≤ (e v).length := by
            dsimp only [ys]; rw [List.length_ofFn, ← har]
            exact arity_le_length_of_polyHW e falseAtom v
          have hv_pow_p₀ : (e v).length ≤ (e v).length ^ p₀ := by
            simpa using Nat.pow_le_pow_right hv_pos hp₀
          have h1 : (ys.map fun u ↦ (e u).length).sum * B ≤ C₀' * (e v).length ^ p₀ * B :=
            Nat.mul_le_mul_right B hys_len_sum
          calc
            2 * ((ys.map fun u ↦ (e u).length).sum * B) + 2 * ys.length
              ≤ 2 * (C₀' * (e v).length ^ p₀ * B) + 2 * (e v).length ^ p₀ :=
                Nat.add_le_add (Nat.mul_le_mul_left 2 h1)
                  (Nat.mul_le_mul_left 2 (hlen_ys.trans hv_pow_p₀))
            _ = (2 * B * C₀' + 2) * (e v).length ^ p₀ := by ring
        have harg_len : (encodeProdList S.eTerm
            (encodeProdList (encodeHWList e) (encodeHWList e))
            (⟨k, t⟩, (v.children, ys))).length ≤ A₁ * (e v).length ^ d₁ := by
          rw [length_encodeProdList, length_encodeProdList]
          have hv_dγl : (e v).length ^ dγl ≤ (e v).length ^ d₁ :=
            Nat.pow_le_pow_right hv_pos (le_max_left _ _)
          have hv_p₀ : (e v).length ^ p₀ ≤ (e v).length ^ d₁ :=
            Nat.pow_le_pow_right hv_pos (le_max_right _ _)
          have hv_one : (e v).length ≤ (e v).length ^ d₁ := by
            simpa using Nat.pow_le_pow_right hv_pos hd₁
          have h1 := (hγ_len j v hγ).trans (Nat.mul_le_mul_left _ hv_dγl)
          have h2 := (length_encodeHWList_children_le e falseAtom v).trans
            (Nat.mul_le_mul_left _ hv_one)
          have h3 := hys_enc_len.trans (Nat.mul_le_mul_left _ hv_p₀)
          exact (Nat.add_le_add h1 (Nat.add_le_add h2 h3)).trans_eq (by dsimp only [A₁]; ring)
        have hstepEval_le : (Meval.outputsFun (⟨k, t⟩, (v.children, ys))).steps ≤ L := by
          have h1 := (Meval.outputsFun (⟨k, t⟩, (v.children, ys))).steps_le_m
          have hmono := Meval.time.monotone_eval_nat harg_len
          have hA₁_pos : 1 ≤ A₁ * (e v).length ^ d₁ := Nat.mul_pos hA₁ (Nat.pow_pos hv_pos)
          have hdom := heval_dom _ hA₁_pos
          have hd₁_de_le : d₁ * de ≤ p ^ 2 := by
            calc
              d₁ * de ≤ p * p := Nat.mul_le_mul hd₁_p hde_p
              _ = p ^ 2 := (sq p).symm
          calc
            (Meval.outputsFun (⟨k, t⟩, (v.children, ys))).steps
              ≤ Meval.time.eval (A₁ * (e v).length ^ d₁) := h1.trans hmono
            _ ≤ ce * (A₁ * (e v).length ^ d₁) ^ de := hdom
            _ = Keval * (e v).length ^ (d₁ * de) := by
                rw [mul_pow, ← pow_mul, ← mul_assoc]
            _ ≤ C ^ (p + 1) * (e v).length ^ (p ^ 2) :=
                Nat.mul_le_mul (hKeval_C.trans hC_pow) (Nat.pow_le_pow_right hv_pos hd₁_de_le)
        have hrec_sum_le :
            (∑ r ∈ yVarIndices t,
              match recCallTarget t r with
              | some j' => gnfEvalWork S Mf Mγ Meval j' (ws r)
              | none => 0) ≤
              36 * C ^ (p + 1) * v.rank * (e v).length ^ (p ^ 2 + 1) := by
          have hterm_rec : ∀ r ∈ yVarIndices t,
              (match recCallTarget t r with
                | some j' => gnfEvalWork S Mf Mγ Meval j' (ws r)
                | none => 0) ≤
                36 * C ^ (p + 1) * v.rank * (e (ws r)).length ^ (p ^ 2 + 1) := by
            intro r _
            cases hrc : recCallTarget t r with
            | none => exact Nat.zero_le _
            | some j' =>
              have hlt : (ws r).rank < v.rank := rank_children_getD_lt falseAtom har r
              have hih := ih (ws r) hlt j'
              have hrk_le : (ws r).rank + 1 ≤ v.rank := Nat.succ_le_of_lt hlt
              exact hih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrk_le))
          have hsum_sub :
              (∑ r ∈ yVarIndices t,
                match recCallTarget t r with
                | some j' => gnfEvalWork S Mf Mγ Meval j' (ws r)
                | none => 0) ≤
                ∑ r : Fin k, 36 * C ^ (p + 1) * v.rank * (e (ws r)).length ^ (p ^ 2 + 1) :=
            (Finset.sum_le_sum hterm_rec).trans
              (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
          rw [← Finset.mul_sum] at hsum_sub
          have hsp := sum_pow_le_pow_sum Finset.univ
            (fun r : Fin k ↦ (e (ws r)).length) (by omega : 1 ≤ p ^ 2 + 1)
          have hch := sum_fin_children_length_le (e := e) (falseAtom := falseAtom) har
          exact hsum_sub.trans (Nat.mul_le_mul_left _
            (hsp.trans (Nat.pow_le_pow_left hch (p ^ 2 + 1))))
        have hloc4 := hL36 _ ((Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add hstepF_le hstepγ_le) harity_le) hstepEval_le).trans_eq (by ring))
        exact (Nat.add_le_add hloc4 hrec_sum_le).trans_eq (by ring)
      · rw [gnfEvalWork_of_arity_ne S Mf Mγ Meval hf hγ har]
        exact hlocal_bound _ (by omega)
  · rw [gnfEvalWork_of_f₀_ne S Mf Mγ Meval hf]
    exact hlocal_bound _ (by omega)

end Papers.arxiv_2407_02515
