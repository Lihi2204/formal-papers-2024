module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05696.Basic
public import Papers.arxiv_2401_05696.Examples
public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt

import Papers.arxiv_2401_05696.InclusionAndTrees
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Unimodality of Complete Bipartite Graphs and Brooms

Formalization of Section 4 (`sec:unimodality`, `main.tex` lines 376–422) of `arXiv:2401.05696`
(*General Position Polynomials* by Vesna Iršič, Sandi Klavžar, Gregor Rus, and James Tuite)
under standard Lean axioms: complete bipartite non-unimodality (`K_{8,4}`, `K_{9,7}`), broom trees
`B_{s,r}` (`broomGraph`), non-unimodality of `B_{17,6}`, minimality for order `≤ 24`, the
`s ≥ ⌈f(r)⌉` threshold erratum at `(40, 8)`, and the repaired strict threshold theorem.

## Main declarations

- `Papers.arxiv_2401_05696.generalPositionPoly_k8_4`, `not_isUnimodal_k8_4`,
  `generalPositionPoly_k9_7`, `not_isUnimodal_k9_7`
- `Papers.arxiv_2401_05696.broomGraph`, `broomGraph_def`, `broomGraph_adj`,
  `broomGraphIsoSpiderGraph`, `isTree_broomGraph`, `generalPositionPoly_broomGraph`,
  `generalPositionPoly_broomGraph_17_6`, `not_isUnimodal_broomGraph_17_6`,
  `isUnimodal_broomGraph_of_r_le_five`, `smallest_nonUnimodal_broomGraph`
- `Papers.arxiv_2401_05696.broomRealThreshold`, `broomRealThreshold_def`,
  `broomGraph_40_8_threshold_counterexample`, `broomGraph_nonUnimodal_of_strict_threshold`,
  `broomGraph_nonUnimodal_infinite`

## Source correspondence

- `main.tex` (Section 4, lines 376–422, `fig:broom`):
  - Lines 377–378: `generalPositionPoly_k8_4`, `not_isUnimodal_k8_4`,
    `generalPositionPoly_k9_7`, `not_isUnimodal_k9_7`.
  - Lines 417–418: `generalPositionPoly_broomGraph_17_6`, `not_isUnimodal_broomGraph_17_6`,
    `smallest_nonUnimodal_broomGraph`.
  - Lines 419–422: `broomRealThreshold` (line 420), `broomGraph_40_8_threshold_counterexample`,
    `broomGraph_nonUnimodal_of_strict_threshold`.

## Formalization Notes

- Lines 419–422 claim that `r ≥ 6` and `s ≥ ⌈broomRealThreshold r⌉` implies
  `b_1 < b_2 > b_3 < b_4` and non-unimodality of `ψ(B_{s,r})`. For `r = 8`,
  `broomRealThreshold 8 = 40` is an integer, so `s = 40` satisfies
  `s ≥ ⌈broomRealThreshold 8⌉`, yet `b_2 = b_3 = 1176` (`b_2 > b_3` fails) and `ψ(B_{40,8})` is
  unimodal (mode `5`). Replacing `s ≥ ⌈broomRealThreshold r⌉` by
  `(s : ℝ) > broomRealThreshold r` yields `b_1 < b_2 > b_3 < b_4` and non-unimodality for `r ≥ 6`.
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

private lemma not_isUnimodal_of_drop_rise {P : Polynomial ℤ} {a b c : ℕ}
    (hab : a < b) (hbc : b < c) (h1 : P.coeff b < P.coeff a) (h2 : P.coeff b < P.coeff c) :
    ¬ IsUnimodal P := by
  rw [isUnimodal_iff_forall_le]
  rintro ⟨m, hmono, hanti⟩
  rcases le_or_gt b m with hbm | hmb
  · have := hmono a b (le_of_lt hab) hbm; omega
  · have := hanti b c (le_of_lt hmb) (le_of_lt hbc); omega

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  calc 6 * n.choose 3 = 2 * (n.choose (2 + 1) * (2 + 1)) := by ring
    _ = 2 * (n.choose 2 * (n - 2)) := by rw [Nat.choose_succ_right_eq]
    _ = n * (n - 1) * (n - 2) := by rw [← mul_assoc, two_mul_choose_two]

private lemma twentyfour_mul_choose_four (n : ℕ) :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  calc 24 * n.choose 4 = 6 * (n.choose (3 + 1) * (3 + 1)) := by ring
    _ = 6 * (n.choose 3 * (n - 3)) := by rw [Nat.choose_succ_right_eq]
    _ = n * (n - 1) * (n - 2) * (n - 3) := by rw [← mul_assoc, six_mul_choose_three]

/-! ### Complete Bipartite Counterexamples -/

section CompleteBipartite

/-- Explicit general position polynomial of the complete bipartite graph `K_{8,4}`. -/
theorem generalPositionPoly_k8_4 :
    generalPositionPoly (completeBipartiteGraph (Fin 8) (Fin 4)) =
      1 + 12 • Polynomial.X + 66 • Polynomial.X ^ 2 + 60 • Polynomial.X ^ 3 +
        71 • Polynomial.X ^ 4 + 56 • Polynomial.X ^ 5 + 28 • Polynomial.X ^ 6 +
        8 • Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
  rw [generalPositionPoly_completeBipartiteGraph (by omega : 1 ≤ 4) (by omega : 4 ≤ 8),
    show (Finset.Icc 3 8 : Finset ℕ) = {3, 4, 5, 6, 7, 8} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]; norm_num [Nat.choose]; ring

/-- `ψ(K_{8,4})` is not unimodal (`b_2 = 66 > b_3 = 60 < b_4 = 71`). -/
theorem not_isUnimodal_k8_4 :
    ¬ IsUnimodal (generalPositionPoly (completeBipartiteGraph (Fin 8) (Fin 4))) := by
  refine not_isUnimodal_of_drop_rise (a := 2) (b := 3) (c := 4) (by omega) (by omega) ?_ ?_ <;>
    · rw [generalPositionPoly_k8_4]
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-- Explicit general position polynomial of the complete bipartite graph `K_{9,7}`. -/
theorem generalPositionPoly_k9_7 :
    generalPositionPoly (completeBipartiteGraph (Fin 9) (Fin 7)) =
      1 + 16 • Polynomial.X + 120 • Polynomial.X ^ 2 + 119 • Polynomial.X ^ 3 +
        161 • Polynomial.X ^ 4 + 147 • Polynomial.X ^ 5 + 91 • Polynomial.X ^ 6 +
        37 • Polynomial.X ^ 7 + 9 • Polynomial.X ^ 8 + Polynomial.X ^ 9 := by
  rw [generalPositionPoly_completeBipartiteGraph (by omega : 1 ≤ 7) (by omega : 7 ≤ 9),
    show (Finset.Icc 3 9 : Finset ℕ) = {3, 4, 5, 6, 7, 8, 9} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]; norm_num [Nat.choose]; ring

/-- `ψ(K_{9,7})` is not unimodal (`b_2 = 120 > b_3 = 119 < b_4 = 161`). -/
theorem not_isUnimodal_k9_7 :
    ¬ IsUnimodal (generalPositionPoly (completeBipartiteGraph (Fin 9) (Fin 7))) := by
  refine not_isUnimodal_of_drop_rise (a := 2) (b := 3) (c := 4) (by omega) (by omega) ?_ ?_ <;>
    · rw [generalPositionPoly_k9_7]
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X]

end CompleteBipartite

/-! ### Broom Trees `B_{s,r}` -/

section BroomDefinition

/-- The broom tree `B_{s,r}` (`s, r : ℕ`) on `Fin (s + 1) ⊕ Fin r`: path vertices
`u_0, ..., u_s` (`Sum.inl i`) with `u_i ~ u_{i+1}`, and pendant leaves `v_1, ..., v_r`
(`Sum.inr j`) adjacent to `u_0`. -/
def broomGraph (s r : ℕ) : SimpleGraph (Fin (s + 1) ⊕ Fin r) where
  Adj u v := match u, v with
    | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inl i, .inr _ => i.val = 0 | .inr _, .inl j => j.val = 0 | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [or_comm]⟩
  loopless := ⟨fun u h ↦ by cases u with | inl _ => omega | inr _ => exact h⟩

/-- Definitional expansion of `broomGraph`. -/
theorem broomGraph_def (s r : ℕ) :
    broomGraph s r =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
          | .inl i, .inr _ => i.val = 0 | .inr _, .inl j => j.val = 0 | .inr _, .inr _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [or_comm]⟩
        loopless := ⟨fun u h ↦ by cases u with | inl _ => omega | inr _ => exact h⟩ } := by rfl

/-- Adjacency characterization for `broomGraph`. -/
@[simp]
theorem broomGraph_adj {s r : ℕ} {u v : Fin (s + 1) ⊕ Fin r} :
    (broomGraph s r).Adj u v ↔ match u, v with
      | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      | .inl i, .inr _ => i.val = 0 | .inr _, .inl j => j.val = 0 | .inr _, .inr _ => False :=
  Iff.rfl

/-- Decidable adjacency for `broomGraph`. -/
instance instDecidableRelBroomGraphAdj (s r : ℕ) : DecidableRel (broomGraph s r).Adj :=
  fun u v ↦ match u, v with
    | .inl _, .inl _ | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ =>
      decidable_of_iff' _ broomGraph_adj

private def broomToSpider (s r : ℕ) :
    Fin (s + 1) ⊕ Fin r → Option (Σ i : Option (Fin r), Fin (Option.elim i s (fun _ ↦ 1)))
  | .inl i => Fin.cases none (fun k ↦ some ⟨none, k⟩) i
  | .inr j => some ⟨some j, ⟨0, Nat.zero_lt_one⟩⟩

private def spiderToBroom (s r : ℕ) :
    Option (Σ i : Option (Fin r), Fin (Option.elim i s (fun _ ↦ 1))) → Fin (s + 1) ⊕ Fin r
  | none => .inl 0 | some ⟨none, k⟩ => .inl k.succ | some ⟨some j, _⟩ => .inr j

/-- Explicit graph isomorphism from `broomGraph s r` to `SimpleGraph.spiderGraph` with one arm
of length `s` and `r` unit arms. -/
def broomGraphIsoSpiderGraph (s r : ℕ) :
    broomGraph s r ≃g spiderGraph (Option.elim · s (fun _ ↦ 1) : Option (Fin r) → ℕ) where
  toFun := broomToSpider s r
  invFun := spiderToBroom s r
  left_inv u := u.casesOn (Fin.cases rfl (fun _ ↦ rfl)) (fun _ ↦ rfl)
  right_inv x := by
    rcases x with _ | ⟨_ | j, ⟨kv, hkv⟩⟩ <;> try rfl
    obtain rfl : kv = 0 := Nat.lt_one_iff.mp hkv; rfl
  map_rel_iff' {u v} := by
    rcases u with i | _ <;> rcases v with k | _
    · refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) k <;>
        simp [broomToSpider, spiderGraph_adj_none_some, spiderGraph_adj_some_none,
          spiderGraph_adj_some_some]
    · refine Fin.cases ?_ (fun _ ↦ ?_) i <;>
        simp [broomToSpider, spiderGraph_adj_none_some, spiderGraph_adj_some_some]
    · refine Fin.cases ?_ (fun _ ↦ ?_) k <;>
        simp [broomToSpider, spiderGraph_adj_some_none, spiderGraph_adj_some_some]
    · simp [broomToSpider, spiderGraph_adj_some_some]

/-- Every broom graph `broomGraph s r` is a tree. -/
theorem isTree_broomGraph (s r : ℕ) : (broomGraph s r).IsTree :=
  (broomGraphIsoSpiderGraph s r).isTree_iff.mpr (isTree_spiderGraph _)

/-- Every broom graph `broomGraph s r` is connected. -/
theorem connected_broomGraph (s r : ℕ) : (broomGraph s r).Connected :=
  (isTree_broomGraph s r).connected

private abbrev broomArms (s r : ℕ) (o : Option (Fin r)) : ℕ := Option.elim o s (fun _ ↦ 1)

private lemma dist_broomGraph_inl_inl (s r : ℕ) (i j : Fin (s + 1)) :
    (broomGraph s r).dist (.inl i) (.inl j) = Nat.dist i.val j.val := by
  rw [← (broomGraphIsoSpiderGraph s r).dist_eq]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [broomGraphIsoSpiderGraph, broomToSpider, Nat.dist]
  · exact (spiderGraph_dist_none_some _ none ⟨j'.val, j'.isLt⟩).trans (by simp [Nat.dist])
  · exact (spiderGraph_dist_some_none _ none ⟨i'.val, i'.isLt⟩).trans (by simp [Nat.dist])
  · exact (spiderGraph_dist_some_same _ none ⟨i'.val, i'.isLt⟩ ⟨j'.val, j'.isLt⟩).trans
      (by simp only [Fin.val_succ, Nat.dist]; omega)

private lemma dist_broomGraph_inl_inr (s r : ℕ) (i : Fin (s + 1)) (j : Fin r) :
    (broomGraph s r).dist (.inl i) (.inr j) = i.val + 1 := by
  rw [← (broomGraphIsoSpiderGraph s r).dist_eq]
  refine Fin.cases (spiderGraph_dist_none_some (broomArms s r) (some j) ⟨0, Nat.zero_lt_one⟩)
    (fun i' ↦ (spiderGraph_dist_some_ne (broomArms s r) (i := none) (j := some j) (by simp)
      ⟨i'.val, i'.isLt⟩ ⟨0, Nat.zero_lt_one⟩).trans (by simp)) i

private lemma dist_broomGraph_inr_inl (s r : ℕ) (j : Fin r) (i : Fin (s + 1)) :
    (broomGraph s r).dist (.inr j) (.inl i) = i.val + 1 := by
  rw [dist_comm, dist_broomGraph_inl_inr]

private lemma dist_broomGraph_inr_inr_of_ne (s r : ℕ) {j₁ j₂ : Fin r} (hj : j₁ ≠ j₂) :
    (broomGraph s r).dist (.inr j₁) (.inr j₂) = 2 := by
  rw [← (broomGraphIsoSpiderGraph s r).dist_eq]
  exact spiderGraph_dist_some_ne (broomArms s r) (i := some j₁) (j := some j₂) (by simpa using hj)
    ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩

private lemma card_broomGraph (s r : ℕ) : Nat.card (Fin (s + 1) ⊕ Fin r) = s + r + 1 := by
  simp [Nat.card_eq_fintype_card]; omega

end BroomDefinition

/-! ### General Position Polynomial of `B_{s,r}` -/

section BroomPolynomial

private lemma not_gp_three_inl {s r : ℕ} {S : Finset (Fin (s + 1) ⊕ Fin r)}
    (hgp : IsGeneralPositionSet (broomGraph s r) (S : Set _)) :
    ∀ {a b c : Fin (s + 1)}, Sum.inl a ∈ S → Sum.inl b ∈ S → Sum.inl c ∈ S →
      a ≠ b → a ≠ c → b ≠ c → False := by
  have hconn := connected_broomGraph s r; have hgp' := (isGeneralPositionSet_iff_dist).mp hgp
  have hord : ∀ x y z : Fin (s + 1), Sum.inl x ∈ S → Sum.inl y ∈ S → Sum.inl z ∈ S →
      x < y → y < z → False := fun x y z hx hy hz hxy hyz ↦ by
    refine hgp' hx hz hy (Sum.inl_injective.ne (ne_of_lt (hxy.trans hyz)))
      (Sum.inl_injective.ne (ne_of_lt hxy)) (Sum.inl_injective.ne (ne_of_gt hyz))
      ⟨hconn _ _, ?_⟩
    rw [dist_broomGraph_inl_inl, dist_broomGraph_inl_inl, dist_broomGraph_inl_inl]
    have h1 : x.val < y.val := hxy; have h2 : y.val < z.val := hyz
    simp only [Nat.dist]; omega
  intro a b c ha hb hc hab hac hbc
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3 <;> first
    | exact hord a b c ha hb hc h1 h3 | exact hord a c b ha hc hb h2 h3
    | exact hord c a b hc ha hb h2 h1 | exact hord b a c hb ha hc h1 h2
    | exact hord b c a hb hc ha h3 h2 | exact hord c b a hc hb ha h3 h1

private lemma isGeneralPositionSet_broomGraph_iff_of_three_le {s r : ℕ}
    {S : Finset (Fin (s + 1) ⊕ Fin r)} (hcard : 3 ≤ S.card) :
    IsGeneralPositionSet (broomGraph s r) (S : Set (Fin (s + 1) ⊕ Fin r)) ↔
      (Sum.inl 0 ∉ S ∧ (S.filter (fun x ↦ x.isLeft)).card ≤ 1) := by
  have hconn := connected_broomGraph s r; rw [isGeneralPositionSet_iff_dist]
  constructor
  · intro hgp
    have hgpS : IsGeneralPositionSet (broomGraph s r) (S : Set _) :=
      (isGeneralPositionSet_iff_dist).mpr hgp
    have h0 : Sum.inl 0 ∉ S := fun hmem ↦ by
      have hne_pair : ∀ x : Fin (s + 1) ⊕ Fin r, ¬ S ⊆ ({Sum.inl 0, x} : Finset _) :=
        fun x hsub ↦ by have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      obtain ⟨x, hxS, hxne⟩ := Finset.not_subset.mp (hne_pair (Sum.inl 0))
      have hx0 : x ≠ Sum.inl 0 := by simpa using hxne
      obtain ⟨y, hyS, hyne⟩ := Finset.not_subset.mp (hne_pair x)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyne
      rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
      · exact not_gp_three_inl hgpS hmem hxS hyS (fun h ↦ hx0 (by simp [h]))
          (fun h ↦ hyne.1 (by simp [h])) (fun h ↦ hyne.2 (by simp [h]))
      · refine hgp hxS hyS hmem (by simp) hx0 hyne.1 ⟨hconn _ _, ?_⟩
        simp [dist_broomGraph_inl_inl, dist_broomGraph_inl_inr, Nat.dist]
      · refine hgp hyS hxS hmem (by simp) hyne.1 hx0 ⟨hconn _ _, ?_⟩
        simp [dist_broomGraph_inl_inl, dist_broomGraph_inl_inr, Nat.dist]
      · refine hgp hxS hyS hmem (fun h ↦ hyne.2 (by simp [h])) hx0 hyne.1 ⟨hconn _ _, ?_⟩
        rw [dist_broomGraph_inr_inl, dist_broomGraph_inl_inr,
          dist_broomGraph_inr_inr_of_ne _ _ (fun h ↦ hyne.2 (by simp [h]))]; simp
    refine ⟨h0, ?_⟩; by_contra hgt; push Not at hgt
    obtain ⟨x, hxF, y, hyF, hxy⟩ := Finset.one_lt_card.mp hgt
    simp only [Finset.mem_filter, Sum.isLeft_iff] at hxF hyF
    rcases hxF with ⟨hxS, ⟨i₁, rfl⟩⟩; rcases hyF with ⟨hyS, ⟨i₂, rfl⟩⟩
    obtain ⟨z, hzS, hz_not⟩ := Finset.not_subset.mp (fun h ↦ by
      have := (Finset.card_le_card h).trans (Finset.card_pair hxy).le; omega :
        ¬ S ⊆ ({Sum.inl i₁, Sum.inl i₂} : Finset _))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
    rcases z with i₃ | j₃
    · exact not_gp_three_inl hgpS hxS hyS hzS (fun h ↦ hxy (by simp [h]))
        (fun h ↦ hz_not.1 (by simp [h])) (fun h ↦ hz_not.2 (by simp [h]))
    · have hbtw : ∀ a b : Fin (s + 1), a < b → Sum.inl a ∈ S → Sum.inl b ∈ S →
          Sum.inr j₃ ≠ Sum.inl b → Sum.inr j₃ ≠ Sum.inl a → Sum.inl b ≠ Sum.inl a → False :=
        fun a b hab ha hb h1 h2 h3 ↦ hgp hzS hb ha h1 h2 h3 ⟨hconn _ _, by
          rw [dist_broomGraph_inr_inl, dist_broomGraph_inl_inl, dist_broomGraph_inr_inl]
          have : a.val < b.val := hab; simp [Nat.dist]; omega⟩
      rcases lt_or_gt_of_ne (show i₁ ≠ i₂ from fun h ↦ hxy (by simp [h])) with h12 | h12
      · exact hbtw i₁ i₂ h12 hxS hyS hz_not.2 hz_not.1 (Ne.symm hxy)
      · exact hbtw i₂ i₁ h12 hyS hxS hz_not.1 hz_not.2 hxy
  · rintro ⟨h0, hL⟩ u v w hu hv hw huv huw hvw ⟨_, hd⟩
    have hnot2 : ∀ a b : Fin (s + 1), Sum.inl a ∈ S → Sum.inl b ∈ S → a = b := fun a b ha hb ↦ by
      by_contra hab
      have hc := Finset.card_le_card (show ({Sum.inl a, Sum.inl b} : Finset _) ⊆
          S.filter (fun x ↦ x.isLeft) by simp [Finset.insert_subset_iff, ha, hb])
      rw [Finset.card_pair (Sum.inl_injective.ne hab)] at hc; omega
    rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂ <;> rcases w with i₃ | j₃ <;>
      first
      | exact huv (congrArg Sum.inl (hnot2 _ _ hu hv))
      | exact huw (congrArg Sum.inl (hnot2 _ _ hu hw))
      | exact hvw (congrArg Sum.inl (hnot2 _ _ hv hw))
      | (rw [dist_broomGraph_inl_inr,
          dist_broomGraph_inr_inr_of_ne _ _ (Ne.symm (fun h ↦ hvw (by simp [h]))),
          dist_broomGraph_inl_inr] at hd; omega)
      | (rw [dist_broomGraph_inr_inr_of_ne _ _ (fun h ↦ huw (by simp [h])),
          dist_broomGraph_inr_inl, dist_broomGraph_inr_inl] at hd; omega)
      | (have : 0 < i₃.val := Fin.pos_of_ne_zero (fun h ↦ h0 (by simpa [h] using hw))
         rw [dist_broomGraph_inr_inl, dist_broomGraph_inl_inr,
           dist_broomGraph_inr_inr_of_ne _ _ (fun h ↦ huv (by simp [h]))] at hd; omega)
      | (rw [dist_broomGraph_inr_inr_of_ne _ _ (fun h ↦ huw (by simp [h])),
          dist_broomGraph_inr_inr_of_ne _ _ (Ne.symm (fun h ↦ hvw (by simp [h]))),
          dist_broomGraph_inr_inr_of_ne _ _ (fun h ↦ huv (by simp [h]))] at hd; omega)

private def broomEmbR (s r : ℕ) : Fin r ↪ Fin (s + 1) ⊕ Fin r := ⟨Sum.inr, Sum.inr_injective⟩

private def broomMkB {s r : ℕ} (p : Fin s × Finset (Fin r)) : Finset (Fin (s + 1) ⊕ Fin r) :=
  insert (Sum.inl p.1.succ) (p.2.map (broomEmbR s r))

private lemma mem_broomMkB_inl {s r : ℕ} (i : Fin s) (a : Fin (s + 1)) (T : Finset (Fin r)) :
    Sum.inl a ∈ broomMkB (i, T) ↔ a = i.succ := by simp [broomMkB, broomEmbR]

private lemma mem_broomMkB_inr {s r : ℕ} (i : Fin s) (j : Fin r) (T : Finset (Fin r)) :
    Sum.inr j ∈ broomMkB (i, T) ↔ j ∈ T := by simp [broomMkB, broomEmbR]

/-- Exact coefficient of `x^k` (`3 ≤ k`) in `generalPositionPoly (broomGraph s r)`. -/
theorem generalPositionPoly_broomGraph_coeff_of_three_le {s r k : ℕ} (hk : 3 ≤ k) :
    (generalPositionPoly (broomGraph s r)).coeff k =
      ((s * r.choose (k - 1) + r.choose k : ℕ) : ℤ) := by
  classical
  rw [generalPositionPoly_coeff_eq_card_filter]
  let A := ((Finset.univ : Finset (Fin r)).powersetCard k).map
    (Finset.mapEmbedding (broomEmbR s r)).toEmbedding
  let domB := (Finset.univ : Finset (Fin s)) ×ˢ
    ((Finset.univ : Finset (Fin r)).powersetCard (k - 1))
  let B := domB.image (broomMkB (s := s) (r := r))
  have hA_card : A.card = r.choose k := by simp [A]
  have hB_card : B.card = s * r.choose (k - 1) := by
    rw [Finset.card_image_of_injOn]
    · simp [domB]
    · rintro ⟨i₁, T₁⟩ _ ⟨i₂, T₂⟩ _ heq
      have hm : Sum.inl i₁.succ ∈ broomMkB (i₂, T₂) := heq ▸ (mem_broomMkB_inl _ _ _).mpr rfl
      obtain rfl : i₁ = i₂ := Fin.succ_injective _ ((mem_broomMkB_inl _ _ _).mp hm)
      refine Prod.ext rfl (Finset.ext fun j ↦ ?_)
      rw [← mem_broomMkB_inr i₁ j T₁, ← mem_broomMkB_inr i₁ j T₂, heq]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun S hSA hSB ↦ by
    simp only [A, B, Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
      Finset.mem_image] at hSA hSB
    obtain ⟨T, _, rfl⟩ := hSA; obtain ⟨⟨i, _⟩, _, hEq⟩ := hSB
    have : Sum.inl i.succ ∈ T.map (broomEmbR s r) := hEq ▸ (mem_broomMkB_inl _ _ _).mpr rfl
    simp [broomEmbR] at this
  have hEq : Finset.univ.filter (fun S : Finset (Fin (s + 1) ⊕ Fin r) ↦
        IsGeneralPositionSet (broomGraph s r) (S : Set _) ∧ S.card = k) = A ∪ B := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hgp, hcard⟩
      obtain ⟨h0, hL⟩ :=
        (isGeneralPositionSet_broomGraph_iff_of_three_le (by omega : 3 ≤ S.card)).mp hgp
      let T : Finset (Fin r) := Finset.univ.filter (fun j ↦ Sum.inr j ∈ S)
      rcases Finset.eq_empty_or_nonempty (S.filter (fun x ↦ x.isLeft)) with hE | ⟨_, hxL⟩
      · left
        have hST : T.map (broomEmbR s r) = S := by
          ext y; rcases y with i | j
          · simp [broomEmbR, show Sum.inl i ∉ S from fun h ↦
              absurd (by simp [h] : Sum.inl i ∈ S.filter (fun x ↦ x.isLeft)) (by simp [hE])]
          · simp [T, broomEmbR]
        simp only [A, Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
        exact ⟨T, by rw [← Finset.card_map (broomEmbR s r), hST, hcard], hST⟩
      · right; simp only [Finset.mem_filter, Sum.isLeft_iff] at hxL
        rcases hxL with ⟨hxS, ⟨i, rfl⟩⟩
        obtain ⟨i₀, hi_eq⟩ := Fin.exists_succ_eq.mpr (fun h ↦ h0 (h ▸ hxS)); subst hi_eq
        have huniq : ∀ a, Sum.inl a ∈ S → a = i₀.succ := fun a ha ↦ by
          by_contra hne
          have hc := Finset.card_le_card (show ({Sum.inl a, Sum.inl i₀.succ} : Finset _) ⊆
              S.filter (fun z ↦ z.isLeft) by simp [Finset.insert_subset_iff, ha, hxS])
          rw [Finset.card_pair (Sum.inl_injective.ne hne)] at hc; omega
        have hmk : broomMkB (i₀, T) = S := by
          ext y; rcases y with a | j
          · rw [mem_broomMkB_inl]; exact ⟨fun h ↦ h ▸ hxS, huniq a⟩
          · rw [mem_broomMkB_inr]; simp [T]
        have hTcard : T.card = k - 1 := by
          have hc := congrArg Finset.card hmk; simp only [broomMkB] at hc
          rw [Finset.card_insert_of_notMem (by simp [broomEmbR]), Finset.card_map, hcard] at hc
          omega
        exact Finset.mem_image.mpr ⟨(i₀, T), by simp [domB, hTcard], hmk⟩
    · rintro (hA | hB)
      · simp only [A, Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at hA
        obtain ⟨T, hT, rfl⟩ := hA
        refine ⟨(isGeneralPositionSet_broomGraph_iff_of_three_le (by simp [hT]; omega)).mpr
          ⟨by simp [broomEmbR], ?_⟩, by simp [hT]⟩
        rw [Finset.card_le_one]; rintro a ha _ _
        simp only [Finset.mem_filter, Finset.mem_map] at ha
        rcases ha with ⟨⟨_, _, rfl⟩, haL⟩; simp [broomEmbR] at haL
      · obtain ⟨⟨i₀, T⟩, hT, rfl⟩ := Finset.mem_image.mp hB
        simp only [domB, Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
          Finset.subset_univ, true_and] at hT
        have hcard : (broomMkB (i₀, T)).card = k := by
          simp only [broomMkB]
          rw [Finset.card_insert_of_notMem (by simp [broomEmbR]), Finset.card_map, hT]; omega
        refine ⟨(isGeneralPositionSet_broomGraph_iff_of_three_le (by omega)).mpr
          ⟨by rw [mem_broomMkB_inl]; exact (Fin.succ_ne_zero i₀).symm, ?_⟩, hcard⟩
        have hf : (broomMkB (i₀, T)).filter (fun x ↦ x.isLeft) = {Sum.inl i₀.succ} := by
          ext x; rcases x with a | j <;> simp [mem_broomMkB_inl, mem_broomMkB_inr]
        rw [hf, Finset.card_singleton]
  rw [hEq, Finset.card_union_of_disjoint hdisj, hA_card, hB_card]; push_cast; ring

/-- Exact general position polynomial of `broomGraph s r` for all `s, r : ℕ`. -/
theorem generalPositionPoly_broomGraph (s r : ℕ) :
    generalPositionPoly (broomGraph s r) =
      1 + ((s + r + 1 : ℕ) : ℤ) • Polynomial.X +
        (((s + r + 1).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ∑ k ∈ Finset.Icc 3 (r + 1),
          ((s * r.choose (k - 1) + r.choose k : ℕ) : ℤ) • Polynomial.X ^ k := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Polynomial.finsetSum_coeff]
  rcases k with _ | _ | _ | k
  · simp
  · rw [show (0 + 1 : ℕ) = 1 by rfl, generalPositionPoly_coeff_one, card_broomGraph]; simp
  · rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, generalPositionPoly_coeff_two, card_broomGraph]; simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero, eq_comm (a := k + 3),
      Finset.sum_ite_eq', Finset.mem_Icc, Nat.le_add_left, true_and]
    rw [generalPositionPoly_broomGraph_coeff_of_three_le (by omega)]
    split_ifs with hle; · rfl
    · push Not at hle; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt
        (by omega)]; simp

/-- Explicit general position polynomial of the broom graph `broomGraph 17 6`. -/
theorem generalPositionPoly_broomGraph_17_6 :
    generalPositionPoly (broomGraph 17 6) =
      1 + 24 • Polynomial.X + 276 • Polynomial.X ^ 2 + 275 • Polynomial.X ^ 3 +
        355 • Polynomial.X ^ 4 + 261 • Polynomial.X ^ 5 + 103 • Polynomial.X ^ 6 +
        17 • Polynomial.X ^ 7 := by
  rw [generalPositionPoly_broomGraph,
    show (Finset.Icc 3 7 : Finset ℕ) = {3, 4, 5, 6, 7} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]; norm_num [Nat.choose]; ring

/-- `ψ(B_{17,6})` is not unimodal (`b_2 = 276 > b_3 = 275 < b_4 = 355`). -/
theorem not_isUnimodal_broomGraph_17_6 :
    ¬ IsUnimodal (generalPositionPoly (broomGraph 17 6)) := by
  refine not_isUnimodal_of_drop_rise (a := 2) (b := 3) (c := 4) (by omega) (by omega) ?_ ?_ <;>
    · rw [generalPositionPoly_broomGraph_17_6]
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X]

private lemma choose_le_choose_succ_of_lt_half {n i : ℕ} (hi : i < n / 2) :
    n.choose i ≤ n.choose (i + 1) := by
  have h1 : n.choose i * (i + 1) ≤ n.choose i * (n - i) := Nat.mul_le_mul_left _ (by omega)
  rw [← Nat.choose_succ_right_eq] at h1; exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos i)

private lemma choose_succ_le_choose_of_half_le {n i : ℕ} (hi : n / 2 ≤ i) :
    n.choose (i + 1) ≤ n.choose i := by
  rcases lt_or_ge n (i + 1) with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le _
  · have h1 : n.choose (i + 1) * (i + 1) ≤ n.choose i * (i + 1) := by
      rw [Nat.choose_succ_right_eq]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos i)

private lemma broomGraph_coeff_step_le_of_lt_half {s r k : ℕ} (hk3 : 3 ≤ k) (hk : k < r / 2) :
    (generalPositionPoly (broomGraph s r)).coeff k ≤
      (generalPositionPoly (broomGraph s r)).coeff (k + 1) := by
  rw [generalPositionPoly_broomGraph_coeff_of_three_le hk3,
    generalPositionPoly_broomGraph_coeff_of_three_le (by omega), show k + 1 - 1 = k by omega]
  have h1 := choose_le_choose_succ_of_lt_half (n := r) (i := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at h1
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left s h1) (choose_le_choose_succ_of_lt_half hk)

private lemma broomGraph_coeff_succ_le_of_half_lt {s r k : ℕ} (hk3 : 3 ≤ k) (hk : r / 2 < k) :
    (generalPositionPoly (broomGraph s r)).coeff (k + 1) ≤
      (generalPositionPoly (broomGraph s r)).coeff k := by
  rw [generalPositionPoly_broomGraph_coeff_of_three_le hk3,
    generalPositionPoly_broomGraph_coeff_of_three_le (by omega), show k + 1 - 1 = k by omega]
  have h1 := choose_succ_le_choose_of_half_le (n := r) (i := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at h1
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left s h1)
    (choose_succ_le_choose_of_half_le (by omega))

private lemma broomGraph_tail_unimodal (s r : ℕ) :
    ∃ m : ℕ, 3 ≤ m ∧
      (∀ k, 3 ≤ k → k < m → (generalPositionPoly (broomGraph s r)).coeff k ≤
        (generalPositionPoly (broomGraph s r)).coeff (k + 1)) ∧
      (∀ k, m ≤ k → (generalPositionPoly (broomGraph s r)).coeff (k + 1) ≤
        (generalPositionPoly (broomGraph s r)).coeff k) := by
  by_cases hr : r / 2 < 3
  · exact ⟨3, le_rfl, fun _ _ _ ↦ by omega,
      fun k hk ↦ broomGraph_coeff_succ_le_of_half_lt hk (by omega)⟩
  · push Not at hr
    rcases le_total ((generalPositionPoly (broomGraph s r)).coeff (r / 2))
        ((generalPositionPoly (broomGraph s r)).coeff (r / 2 + 1)) with hle | hge
    · exact ⟨r / 2 + 1, by omega, fun k hk3 hk ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hk)).elim
          (by rintro rfl; exact hle) (broomGraph_coeff_step_le_of_lt_half hk3),
        fun k hk ↦ broomGraph_coeff_succ_le_of_half_lt (by omega) (by omega)⟩
    · exact ⟨r / 2, hr, fun k hk3 hk ↦ broomGraph_coeff_step_le_of_lt_half hk3 hk, fun k hk ↦
        (eq_or_lt_of_le hk).elim (by rintro rfl; exact hge)
          (broomGraph_coeff_succ_le_of_half_lt (by omega))⟩

private lemma broomGraph_coeff_zero_le_one (s r : ℕ) :
    (generalPositionPoly (broomGraph s r)).coeff 0 ≤
      (generalPositionPoly (broomGraph s r)).coeff 1 := by
  rw [generalPositionPoly_coeff_zero, generalPositionPoly_coeff_one, card_broomGraph]; omega

private lemma broomGraph_coeff_one_le_two {s r : ℕ} (h3 : 3 ≤ s + r + 1) :
    (generalPositionPoly (broomGraph s r)).coeff 1 ≤
      (generalPositionPoly (broomGraph s r)).coeff 2 := by
  rw [generalPositionPoly_coeff_one, generalPositionPoly_coeff_two, card_broomGraph]
  have h2 := two_mul_choose_two (s + r + 1); have hsub : s + r + 1 - 1 = s + r := by omega
  exact_mod_cast (show s + r + 1 ≤ (s + r + 1).choose 2 by nlinarith)

private lemma isUnimodal_broomGraph_of_b2_le_b3 {s r : ℕ} (h3 : 3 ≤ s + r + 1)
    (hb : (generalPositionPoly (broomGraph s r)).coeff 2 ≤
      (generalPositionPoly (broomGraph s r)).coeff 3) :
    IsUnimodal (generalPositionPoly (broomGraph s r)) := by
  obtain ⟨m, _, hup, hdown⟩ := broomGraph_tail_unimodal s r
  rw [isUnimodal_iff]; refine ⟨m, fun i hi ↦ ?_, hdown⟩
  rcases i with _ | _ | _ | i <;> first
    | exact broomGraph_coeff_zero_le_one s r | exact broomGraph_coeff_one_le_two h3
    | exact hb | exact hup (i + 3) (by omega) hi

/-- Every broom graph `B_{s,r}` with `r ≤ 5` has a unimodal general position polynomial. -/
theorem isUnimodal_broomGraph_of_r_le_five {s r : ℕ} (hr : r ≤ 5) :
    IsUnimodal (generalPositionPoly (broomGraph s r)) := by
  by_cases h2 : s + r + 1 ≤ 2
  · rcases (by omega : (s = 0 ∧ r = 0) ∨ (s + r = 1 ∧ r ≤ 1)) with ⟨rfl, rfl⟩ | ⟨hsr, _⟩
    · rw [generalPositionPoly_broomGraph]; convert isUnimodal_one_add_X_pow 1 using 1; simp
    · rw [generalPositionPoly_broomGraph, hsr, Finset.Icc_eq_empty (by omega : ¬ 3 ≤ r + 1)]
      convert isUnimodal_one_add_X_pow 2 using 1; simp; ring
  · push Not at h2
    rcases le_total ((generalPositionPoly (broomGraph s r)).coeff 2)
        ((generalPositionPoly (broomGraph s r)).coeff 3) with hle | hge
    · exact isUnimodal_broomGraph_of_b2_le_b3 h2 hle
    · rw [isUnimodal_iff]; refine ⟨2, fun i hi ↦ ?_, fun i hi ↦ (eq_or_lt_of_le hi).elim
          (by rintro rfl; exact hge) (fun h ↦ broomGraph_coeff_succ_le_of_half_lt h (by omega))⟩
      rcases i with _ | _ | _ <;> first
        | exact broomGraph_coeff_zero_le_one s r | exact broomGraph_coeff_one_le_two h2 | omega

/-- Among broom graphs `broomGraph s r` with `s + r + 1 ≤ 24`, `(s, r) = (17, 6)` is the unique
pair whose general position polynomial is not unimodal. -/
theorem smallest_nonUnimodal_broomGraph {s r : ℕ} (hcard : s + r + 1 ≤ 24)
    (hnot : ¬ IsUnimodal (generalPositionPoly (broomGraph s r))) :
    s = 17 ∧ r = 6 := by
  have hr6 : 6 ≤ r := by_contra fun h ↦ hnot (isUnimodal_broomGraph_of_r_le_five (by omega))
  have h3 : 3 ≤ s + r + 1 := by omega
  have hb32 : (generalPositionPoly (broomGraph s r)).coeff 3 <
      (generalPositionPoly (broomGraph s r)).coeff 2 := by
    by_contra hle; push Not at hle; exact hnot (isUnimodal_broomGraph_of_b2_le_b3 h3 hle)
  rw [generalPositionPoly_broomGraph_coeff_of_three_le (by omega),
    generalPositionPoly_coeff_two, card_broomGraph] at hb32
  have hlt_nat : s * r.choose 2 + r.choose 3 < (s + r + 1).choose 2 := by exact_mod_cast hb32
  have hr6_eq : r = 6 := by
    by_contra hne; have hr7 : 7 ≤ r := by omega
    have h2s := two_mul_choose_two (s + r + 1); rw [Nat.add_sub_cancel] at h2s
    have h2r := two_mul_choose_two r; have h6r := six_mul_choose_three r
    zify [show 1 ≤ r by omega, show 2 ≤ r by omega] at h2s h2r h6r hlt_nat hcard hr7
    have h1 : 3 * (s : ℤ) * ((s : ℤ) + 3 * r + 1 - (r : ℤ) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
    have hconst : 0 ≤ (r : ℤ) * ((r : ℤ) ^ 2 - 6 * r - 1) := by nlinarith
    have hdiff : (6 : ℤ) * ((s + r + 1).choose 2 : ℕ) -
        6 * ((s : ℤ) * (r.choose 2 : ℕ) + (r.choose 3 : ℕ)) =
        3 * (s : ℤ) * ((s : ℤ) + 3 * r + 1 - (r : ℤ) ^ 2) -
          (r : ℤ) * ((r : ℤ) ^ 2 - 6 * r - 1) := by
      calc _ = 3 * (2 * ((s + r + 1).choose 2 : ℕ)) -
          (3 * (s : ℤ) * (2 * (r.choose 2 : ℕ)) + 6 * (r.choose 3 : ℕ)) := by ring
        _ = _ := by rw [h2s, h2r, h6r]; ring
    linarith
  subst hr6_eq
  rw [show (6 : ℕ).choose 2 = 15 by decide, show (6 : ℕ).choose 3 = 20 by decide] at hlt_nat
  have h2c := two_mul_choose_two (s + 6 + 1); rw [Nat.add_sub_cancel] at h2c
  have hs_ge : 17 ≤ s := by
    by_contra hlt; push Not at hlt
    rcases eq_or_ne s 0 with rfl | hs0
    · refine hnot (isUnimodal_iff.mpr ⟨2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩)
      · rcases i with _ | _ | _ <;> first
          | exact broomGraph_coeff_zero_le_one 0 6 | exact broomGraph_coeff_one_le_two h3 | omega
      · rcases (by omega : i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | _
        · rw [generalPositionPoly_coeff_two, card_broomGraph,
            generalPositionPoly_broomGraph_coeff_of_three_le (by omega)]; norm_num [Nat.choose]
        · rw [generalPositionPoly_broomGraph_coeff_of_three_le (by omega),
            generalPositionPoly_broomGraph_coeff_of_three_le (by omega)]; norm_num [Nat.choose]
        · exact broomGraph_coeff_succ_le_of_half_lt (by omega) (by omega)
    · have : 1 ≤ s := Nat.pos_of_ne_zero hs0; nlinarith
  exact ⟨by omega, rfl⟩

end BroomPolynomial

/-! ### Threshold Erratum and Strict Infinite Family -/

section ThresholdErratum

/-- Real threshold function `(r^2 - 3r - 1)/2 + √(3r^4 - 14r^3 - 3r^2 + 14r + 3)/(2√3)`
governing the `b_2 > b_3` transition in `broomGraph s r`. -/
noncomputable def broomRealThreshold (r : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((r : ℝ) ^ 2 - 3 * r - 1) +
    Real.sqrt (3 * (r : ℝ) ^ 4 - 14 * (r : ℝ) ^ 3 - 3 * (r : ℝ) ^ 2 + 14 * r + 3) /
      (2 * Real.sqrt 3)

/-- Definitional expansion of `broomRealThreshold`. -/
theorem broomRealThreshold_def (r : ℕ) :
    broomRealThreshold r =
      (1 / 2 : ℝ) * ((r : ℝ) ^ 2 - 3 * r - 1) +
        Real.sqrt (3 * (r : ℝ) ^ 4 - 14 * (r : ℝ) ^ 3 - 3 * (r : ℝ) ^ 2 + 14 * r + 3) /
          (2 * Real.sqrt 3) := by rfl

/-- Exact evaluation `broomRealThreshold 8 = 40`. -/
theorem broomRealThreshold_eight : broomRealThreshold 8 = 40 := by
  rw [broomRealThreshold_def, show 3 * ((8 : ℕ) : ℝ) ^ 4 - 14 * ((8 : ℕ) : ℝ) ^ 3 -
    3 * ((8 : ℕ) : ℝ) ^ 2 + 14 * ((8 : ℕ) : ℝ) + 3 = (41 : ℝ) ^ 2 * 3 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num; field_simp [show Real.sqrt 3 ≠ 0 by positivity]; ring

/-- At `(s, r) = (40, 8)`, `broomRealThreshold 8 = 40` and `⌈broomRealThreshold 8⌉ ≤ 40`, yet
`coeff 2 = coeff 3` and `generalPositionPoly (broomGraph 40 8)` is unimodal. -/
theorem broomGraph_40_8_threshold_counterexample :
    broomRealThreshold 8 = 40 ∧ ⌈broomRealThreshold 8⌉ ≤ (40 : ℤ) ∧
      (generalPositionPoly (broomGraph 40 8)).coeff 2 =
        (generalPositionPoly (broomGraph 40 8)).coeff 3 ∧
      IsUnimodal (generalPositionPoly (broomGraph 40 8)) := by
  have hb23 : (generalPositionPoly (broomGraph 40 8)).coeff 2 =
      (generalPositionPoly (broomGraph 40 8)).coeff 3 := by
    rw [generalPositionPoly_coeff_two, card_broomGraph,
      generalPositionPoly_broomGraph_coeff_of_three_le (by omega)]; norm_num [Nat.choose]
  have huni : IsUnimodal (generalPositionPoly (broomGraph 40 8)) := by
    refine isUnimodal_iff.mpr ⟨5, fun i hi ↦ ?_,
      fun i hi ↦ broomGraph_coeff_succ_le_of_half_lt (by omega) (by omega)⟩
    rcases i with _ | _ | _ | i <;> first
      | exact broomGraph_coeff_zero_le_one 40 8
      | exact broomGraph_coeff_one_le_two (s := 40) (r := 8) (by omega) | exact le_of_eq hb23
      | rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          (rw [generalPositionPoly_broomGraph_coeff_of_three_le (by omega),
            generalPositionPoly_broomGraph_coeff_of_three_le (by omega)]
           norm_num [Nat.choose])
  exact ⟨broomRealThreshold_eight, by rw [broomRealThreshold_eight]; norm_num, hb23, huni⟩

/-- For `6 ≤ r` and `s : ℕ` satisfying `broomRealThreshold r < (s : ℝ)`, the coefficients of
`generalPositionPoly (broomGraph s r)` satisfy `b_1 < b_2 > b_3 < b_4`, and the polynomial is
not unimodal. -/
theorem broomGraph_nonUnimodal_of_strict_threshold {r s : ℕ} (hr : 6 ≤ r)
    (hs : broomRealThreshold r < (s : ℝ)) :
    (generalPositionPoly (broomGraph s r)).coeff 1 <
        (generalPositionPoly (broomGraph s r)).coeff 2 ∧
      (generalPositionPoly (broomGraph s r)).coeff 3 <
        (generalPositionPoly (broomGraph s r)).coeff 2 ∧
      (generalPositionPoly (broomGraph s r)).coeff 3 <
        (generalPositionPoly (broomGraph s r)).coeff 4 ∧
      ¬ IsUnimodal (generalPositionPoly (broomGraph s r)) := by
  let B : ℝ := (r : ℝ) ^ 2 - 3 * (r : ℝ) - 1
  let D : ℝ := 3 * (r : ℝ) ^ 4 - 14 * (r : ℝ) ^ 3 - 3 * (r : ℝ) ^ 2 + 14 * (r : ℝ) + 3
  have hrR : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hdisc_pos : 0 < D := by
    have : 21 ≤ 3 * (r : ℝ) ^ 2 - 14 * (r : ℝ) - 3 := by nlinarith
    dsimp only [D]; nlinarith
  have hs_def : (1 / 2 : ℝ) * B + Real.sqrt D / (2 * Real.sqrt 3) < (s : ℝ) := by
    simpa [broomRealThreshold_def, B, D] using hs
  have hsqrt_pos : 0 < Real.sqrt D / (2 * Real.sqrt 3) := by positivity
  have hs9 : 9 ≤ s := by
    have : (17 : ℝ) ≤ B := by dsimp only [B]; nlinarith
    by_contra hlt; have : (s : ℝ) ≤ 8 := (by exact_mod_cast (by omega : s ≤ 8)); linarith
  have h2 : Real.sqrt D / (2 * Real.sqrt 3) = (Real.sqrt D / Real.sqrt 3) / 2 := by ring
  have hsq : (Real.sqrt D / Real.sqrt 3) ^ 2 < (2 * (s : ℝ) - B) ^ 2 := sq_lt_sq'
    (by have := div_nonneg (Real.sqrt_nonneg D) (Real.sqrt_nonneg 3); linarith) (by linarith)
  rw [div_pow, Real.sq_sqrt (le_of_lt hdisc_pos), Real.sq_sqrt (by norm_num)] at hsq
  have hquad : 0 < 3 * (s : ℝ) ^ 2 - 3 * B * (s : ℝ) -
      ((r : ℝ) ^ 3 - 6 * (r : ℝ) ^ 2 - (r : ℝ)) := by
    have : D < 3 * (2 * (s : ℝ) - B) ^ 2 := by linarith
    dsimp only [D, B] at this ⊢; nlinarith
  have hb12 : (generalPositionPoly (broomGraph s r)).coeff 1 <
      (generalPositionPoly (broomGraph s r)).coeff 2 := by
    rw [generalPositionPoly_coeff_one, generalPositionPoly_coeff_two, card_broomGraph]
    have h2' := two_mul_choose_two (s + r + 1); rw [Nat.add_sub_cancel] at h2'
    exact_mod_cast (show s + r + 1 < (s + r + 1).choose 2 by nlinarith)
  have hb32 : (generalPositionPoly (broomGraph s r)).coeff 3 <
      (generalPositionPoly (broomGraph s r)).coeff 2 := by
    rw [generalPositionPoly_broomGraph_coeff_of_three_le (by omega),
      generalPositionPoly_coeff_two, card_broomGraph]
    have h2s := two_mul_choose_two (s + r + 1); rw [Nat.add_sub_cancel] at h2s
    have h2r := two_mul_choose_two r; have h6r := six_mul_choose_three r
    rify [show 1 ≤ r by omega, show 2 ≤ r by omega] at h2s h2r h6r
    have hid : (6 : ℝ) * ((s + r + 1).choose 2 : ℕ) -
        6 * ((s : ℝ) * (r.choose 2 : ℕ) + (r.choose 3 : ℕ)) =
        3 * (s : ℝ) ^ 2 - 3 * B * (s : ℝ) - ((r : ℝ) ^ 3 - 6 * (r : ℝ) ^ 2 - (r : ℝ)) := by
      calc _ = 3 * (2 * ((s + r + 1).choose 2 : ℕ)) -
          (3 * (s : ℝ) * (2 * (r.choose 2 : ℕ)) + 6 * (r.choose 3 : ℕ)) := by ring
        _ = _ := by rw [h2s, h2r, h6r]; dsimp only [B]; ring
    exact_mod_cast (Nat.cast_lt (α := ℝ) |>.mp (by push_cast; linarith :
      ((s * r.choose 2 + r.choose 3 : ℕ) : ℝ) < (((s + r + 1).choose 2 : ℕ) : ℝ)))
  have hb34 : (generalPositionPoly (broomGraph s r)).coeff 3 <
      (generalPositionPoly (broomGraph s r)).coeff 4 := by
    rw [generalPositionPoly_broomGraph_coeff_of_three_le (by omega),
      generalPositionPoly_broomGraph_coeff_of_three_le (by omega)]
    have hrc2 := two_mul_choose_two r; have hrc3 := six_mul_choose_three r
    have hrc4 := twentyfour_mul_choose_four r; have : 4 ≤ r - 2 := by omega
    have hpos : 4 * (r - 2) ≤ (r - 2) * (r - 3) + 12 := by
      rcases eq_or_ne r 6 with rfl | _; · decide
      · have : 4 ≤ r - 3 ∧ r - 2 = (r - 3) + 1 := ⟨by omega, by omega⟩; nlinarith
    have hstep : 12 * s + 4 * (r - 2) < 4 * s * (r - 2) + (r - 2) * (r - 3) := by nlinarith
    have hmul : 24 * (s * r.choose 2 + r.choose 3) < 24 * (s * r.choose 3 + r.choose 4) := by
      rw [show 24 * (s * r.choose 2 + r.choose 3) = r * (r - 1) * (12 * s + 4 * (r - 2)) by
          rw [show 24 * (s * r.choose 2 + r.choose 3) =
            12 * s * (2 * r.choose 2) + 4 * (6 * r.choose 3) by ring, hrc2, hrc3]; ring,
        show 24 * (s * r.choose 3 + r.choose 4) =
          r * (r - 1) * (4 * s * (r - 2) + (r - 2) * (r - 3)) by
          rw [show 24 * (s * r.choose 3 + r.choose 4) =
            4 * s * (6 * r.choose 3) + 24 * r.choose 4 by ring, hrc3, hrc4]; ring]
      exact Nat.mul_lt_mul_of_pos_left hstep (Nat.mul_pos (by omega) (by omega))
    exact_mod_cast (by omega : s * r.choose 2 + r.choose 3 < s * r.choose 3 + r.choose 4)
  exact ⟨hb12, hb32, hb34, not_isUnimodal_of_drop_rise (a := 2) (b := 3) (c := 4)
    (by omega) (by omega) hb32 hb34⟩

/-- Non-vacuity of `broomGraph_nonUnimodal_of_strict_threshold`: `broomRealThreshold 6 < 17`. -/
theorem broomRealThreshold_six_lt_seventeen : broomRealThreshold 6 < (17 : ℝ) := by
  rw [broomRealThreshold_def, show 3 * ((6 : ℕ) : ℝ) ^ 4 - 14 * ((6 : ℕ) : ℝ) ^ 3 -
    3 * ((6 : ℕ) : ℝ) ^ 2 + 14 * ((6 : ℕ) : ℝ) + 3 = 281 * 3 by norm_num,
    Real.sqrt_mul (by norm_num) 3,
    mul_div_mul_right _ 2 (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))]
  have h281 : Real.sqrt 281 < 17 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  norm_num; linarith

/-- There are infinitely many broom trees whose general position polynomial is not unimodal. -/
theorem broomGraph_nonUnimodal_infinite :
    ∀ N : ℕ, ∃ s r : ℕ, N ≤ s + r ∧ ¬ IsUnimodal (generalPositionPoly (broomGraph s r)) := by
  intro N; refine ⟨max N 17, 6, by omega, ?_⟩
  exact (broomGraph_nonUnimodal_of_strict_threshold (r := 6) (s := max N 17) le_rfl
    (lt_of_lt_of_le broomRealThreshold_six_lt_seventeen
      (by exact_mod_cast le_max_right N 17))).2.2.2

end ThresholdErratum

end Papers.arxiv_2401_05696
