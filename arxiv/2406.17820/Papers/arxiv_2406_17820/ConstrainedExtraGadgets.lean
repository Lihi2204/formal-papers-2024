module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedGadgets
public import Papers.arxiv_2406_17820.CoalescenceSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Section 4 Extra Gadgets, Strict Rayleigh Principle, and Join-Star `DCC₁`-Freedom
Remaining Section 4 gadgets and lemmas for Cases 3.1, 3.2.1, and 3.2.2 of Theorem 1.2 in Xu and
Zhou (`arXiv:2406.17820`): `graphH321B0`, `graphH321B1`,
`adjSpectralRadius_lt_of_rayleigh_ge_ne`, and `not_hasDCC1_join_unit_star`. -/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph Polynomial
open scoped Matrix

/-! ### 1. Private Determinant, Deletion-Isomorphism, and Triangle Helpers -/

private lemma det_fin_four_poly (A : Matrix (Fin 4) (Fin 4) ℝ[X]) :
    A.det = A 0 0 * (A.submatrix Fin.succ (0 : Fin 4).succAbove).det -
      A 0 1 * (A.submatrix Fin.succ (1 : Fin 4).succAbove).det +
      A 0 2 * (A.submatrix Fin.succ (2 : Fin 4).succAbove).det -
      A 0 3 * (A.submatrix Fin.succ (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    even_two.neg_one_pow, show (3 : Fin 4).1 = 3 from rfl,
    show (-1 : ℝ[X]) ^ (3 : ℕ) = -1 by norm_num]; ring

private lemma det_fin_five_poly (A : Matrix (Fin 5) (Fin 5) ℝ[X]) :
    A.det = A 0 0 * (A.submatrix Fin.succ (0 : Fin 5).succAbove).det -
      A 0 1 * (A.submatrix Fin.succ (1 : Fin 5).succAbove).det +
      A 0 2 * (A.submatrix Fin.succ (2 : Fin 5).succAbove).det -
      A 0 3 * (A.submatrix Fin.succ (3 : Fin 5).succAbove).det +
      A 0 4 * (A.submatrix Fin.succ (4 : Fin 5).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    even_two.neg_one_pow, show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
    show (-1 : ℝ[X]) ^ (3 : ℕ) = -1 by norm_num, show (-1 : ℝ[X]) ^ (4 : ℕ) = 1 by norm_num]
  ring

private noncomputable abbrev charMatFin6 (B : Matrix (Fin 6) (Fin 6) ℕ) :
    Matrix (Fin 6) (Fin 6) ℝ[X] :=
  Matrix.of fun i j : Fin 6 ↦ if i = j then X else -(B i j : ℝ[X])

private lemma det_fin6_minor_eq (B : Matrix (Fin 6) (Fin 6) ℕ) (k : Fin 6)
    (c₀ c₁ c₂ c₃ c₄ : Fin 6) (h0 : k.succAbove 0 = c₀) (h1 : k.succAbove 1 = c₁)
    (h2 : k.succAbove 2 = c₂) (h3 : k.succAbove 3 = c₃) (h4 : k.succAbove 4 = c₄) :
    let e (r c : Fin 6) : ℝ[X] := if r = c then X else -(B r c : ℝ[X])
    let d3 (r₀ r₁ r₂ a₀ a₁ a₂ : Fin 6) : ℝ[X] :=
      e r₀ a₀ * (e r₁ a₁ * e r₂ a₂ - e r₁ a₂ * e r₂ a₁) -
      e r₀ a₁ * (e r₁ a₀ * e r₂ a₂ - e r₁ a₂ * e r₂ a₀) +
      e r₀ a₂ * (e r₁ a₀ * e r₂ a₁ - e r₁ a₁ * e r₂ a₀)
    let d4 (a₀ a₁ a₂ a₃ : Fin 6) : ℝ[X] :=
      e 2 a₀ * d3 3 4 5 a₁ a₂ a₃ - e 2 a₁ * d3 3 4 5 a₀ a₂ a₃ +
      e 2 a₂ * d3 3 4 5 a₀ a₁ a₃ - e 2 a₃ * d3 3 4 5 a₀ a₁ a₂
    ((charMatFin6 B).submatrix Fin.succ k.succAbove).det =
      e 1 c₀ * d4 c₁ c₂ c₃ c₄ - e 1 c₁ * d4 c₀ c₂ c₃ c₄ +
      e 1 c₂ * d4 c₀ c₁ c₃ c₄ - e 1 c₃ * d4 c₀ c₁ c₂ c₄ + e 1 c₄ * d4 c₀ c₁ c₂ c₃ := by
  intro e d3 d4
  rw [det_fin_five_poly]
  simp only [det_fin_four_poly, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl,
    show Fin.succ (2 : Fin 4) = 3 from rfl, show Fin.succ (3 : Fin 4) = 4 from rfl,
    show Fin.succ (2 : Fin 5) = 3 from rfl, show Fin.succ (3 : Fin 5) = 4 from rfl,
    show Fin.succ (4 : Fin 5) = 5 from rfl, Fin.succAbove_zero,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl, show (1 : Fin 5).succAbove 0 = 0 from rfl,
    show (1 : Fin 5).succAbove 1 = 2 from rfl, show (1 : Fin 5).succAbove 2 = 3 from rfl,
    show (1 : Fin 5).succAbove 3 = 4 from rfl, show (2 : Fin 5).succAbove 0 = 0 from rfl,
    show (2 : Fin 5).succAbove 1 = 1 from rfl, show (2 : Fin 5).succAbove 2 = 3 from rfl,
    show (2 : Fin 5).succAbove 3 = 4 from rfl, show (3 : Fin 5).succAbove 0 = 0 from rfl,
    show (3 : Fin 5).succAbove 1 = 1 from rfl, show (3 : Fin 5).succAbove 2 = 2 from rfl,
    show (3 : Fin 5).succAbove 3 = 4 from rfl, show (4 : Fin 5).succAbove 0 = 0 from rfl,
    show (4 : Fin 5).succAbove 1 = 1 from rfl, show (4 : Fin 5).succAbove 2 = 2 from rfl,
    show (4 : Fin 5).succAbove 3 = 3 from rfl, h0, h1, h2, h3, h4]
  dsimp only [d4, d3]; ring

private lemma fin6_ne :
    (0 : Fin 6) ≠ 1 ∧ (0 : Fin 6) ≠ 2 ∧ (0 : Fin 6) ≠ 3 ∧ (0 : Fin 6) ≠ 4 ∧ (0 : Fin 6) ≠ 5 ∧
    (1 : Fin 6) ≠ 0 ∧ (1 : Fin 6) ≠ 2 ∧ (1 : Fin 6) ≠ 3 ∧ (1 : Fin 6) ≠ 4 ∧ (1 : Fin 6) ≠ 5 ∧
    (2 : Fin 6) ≠ 0 ∧ (2 : Fin 6) ≠ 1 ∧ (2 : Fin 6) ≠ 3 ∧ (2 : Fin 6) ≠ 4 ∧ (2 : Fin 6) ≠ 5 ∧
    (3 : Fin 6) ≠ 0 ∧ (3 : Fin 6) ≠ 1 ∧ (3 : Fin 6) ≠ 2 ∧ (3 : Fin 6) ≠ 4 ∧ (3 : Fin 6) ≠ 5 ∧
    (4 : Fin 6) ≠ 0 ∧ (4 : Fin 6) ≠ 1 ∧ (4 : Fin 6) ≠ 2 ∧ (4 : Fin 6) ≠ 3 ∧ (4 : Fin 6) ≠ 5 ∧
    (5 : Fin 6) ≠ 0 ∧ (5 : Fin 6) ≠ 1 ∧ (5 : Fin 6) ≠ 2 ∧ (5 : Fin 6) ≠ 3 ∧ (5 : Fin 6) ≠ 4 := by
  decide

private lemma det_fin_six_row0 (A : Matrix (Fin 6) (Fin 6) ℝ[X])
    (h04 : A 0 4 = 0) (h05 : A 0 5 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ (0 : Fin 6).succAbove).det -
      A 0 1 * (A.submatrix Fin.succ (1 : Fin 6).succAbove).det +
      A 0 2 * (A.submatrix Fin.succ (2 : Fin 6).succAbove).det -
      A 0 3 * (A.submatrix Fin.succ (3 : Fin 6).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    even_two.neg_one_pow, show (3 : Fin 6).1 = 3 from rfl,
    show (-1 : ℝ[X]) ^ (3 : ℕ) = -1 by norm_num, h04, h05]; ring

private lemma charmatrix_eq_of_adj_iff (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (B : Matrix (Fin 6) (Fin 6) ℕ)
    (hB : ∀ i j, G.Adj i j ↔ B i j = 1) (hB0 : ∀ i j, B i j = 0 ∨ B i j = 1) :
    (G.adjMatrix ℝ).charmatrix = charMatFin6 B := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix]
  · rcases hB0 i j with h0 | h1
    · have hn : ¬ G.Adj i j := by rw [hB]; omega
      simp [Matrix.charmatrix, hij, hn, h0]
    · have ha : G.Adj i j := (hB i j).mpr h1
      simp [Matrix.charmatrix, hij, ha, h1]

private lemma charmatrix_comap_succAbove_zero {N : ℕ} (G : SimpleGraph (Fin (N + 1)))
    [DecidableRel G.Adj] :
    ((G.comap (0 : Fin (N + 1)).succAbove).adjMatrix ℝ).charmatrix =
      (G.adjMatrix ℝ).charmatrix.submatrix Fin.succ (0 : Fin (N + 1)).succAbove := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.charmatrix_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply, Fin.succAbove_zero]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Fin.succ_inj, SimpleGraph.comap_adj]

private noncomputable def induceSuccAboveIso {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (v₀ : Fin (n + 1)) : G.induce {y : Fin (n + 1) | y ≠ v₀} ≃g G.comap v₀.succAbove :=
  ({ toEquiv := Equiv.ofBijective
       (fun i : Fin n ↦ (⟨v₀.succAbove i, v₀.succAbove_ne i⟩ : {y : Fin (n + 1) | y ≠ v₀}))
       ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.ext_iff.mp h),
         fun ⟨_, hy⟩ ↦ let ⟨i, hi⟩ := Fin.exists_succAbove_eq hy; ⟨i, Subtype.ext hi⟩⟩
     map_rel_iff' := Iff.rfl } :
    G.comap v₀.succAbove ≃g G.induce {y : Fin (n + 1) | y ≠ v₀}).symm

private lemma two_lt_adjSpectralRadius_of_triangle_fin6 {H : SimpleGraph (Fin 6)}
    [DecidableRel H.Adj] (hH : H.Connected) (h1 : H.Adj 0 1) (h2 : H.Adj 0 2)
    (h3 : H.Adj 1 2) : 2 < H.adjSpectralRadius := by
  let S : Finset (Fin 6) := {0, 1, 2}
  have hScard : S.card = 3 := by decide
  have hcl : H.IsClique (S : Set (Fin 6)) := fun x hx y hy hxy ↦ by
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact h1 | exact h1.symm | exact h2 | exact h2.symm |
        exact h3 | exact h3.symm
  have hlt := hH.card_sub_one_lt_adjSpectralRadius_of_isClique
    ⟨0, Finset.mem_insert_self 0 _⟩ (by rw [hScard, Fintype.card_fin]; omega) hcl
  rw [hScard] at hlt; norm_num at hlt; exact hlt

private lemma two_lt_adjSpectralRadius_coalesce_of_triangle_fin6 {V₀ : Type*} [Fintype V₀]
    [DecidableEq V₀] {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {u₀ : V₀}
    (hG₀ : G₀.Connected) (hdeg : 1 ≤ G₀.degree u₀) {H : SimpleGraph (Fin 6)}
    [DecidableRel H.Adj] (hH : H.Connected) (h01 : H.Adj 0 1) (h02 : H.Adj 0 2)
    (h12 : H.Adj 1 2) : 2 < (coalesce G₀ H u₀ 0).adjSpectralRadius := by
  classical
  have hconn := (connected_coalesce_iff G₀ H u₀ 0).mpr ⟨hG₀, hH⟩
  let S : Finset (V₀ ⊕ {y : Fin 6 // y ≠ 0}) :=
    {Sum.inl u₀, Sum.inr ⟨1, by decide⟩, Sum.inr ⟨2, by decide⟩}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (fun h ↦ by simp at h)]
  have hV₀_ge2 : 2 ≤ Fintype.card V₀ := by
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
      (show 0 < (G₀.neighborFinset u₀).card by rw [card_neighborFinset_eq_degree]; omega)
    exact Fintype.one_lt_card_iff.mpr ⟨u₀, w₀, ((G₀.mem_neighborFinset u₀ w₀).mp hw₀).ne⟩
  have hcl : (coalesce G₀ H u₀ 0).IsClique (S : Set (V₀ ⊕ {y : Fin 6 // y ≠ 0})) :=
    fun x hx y hy hxy ↦ by
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
        | exact absurd rfl hxy
        | exact (coalesce_adj_inl_inr G₀ H u₀ 0).mpr ⟨rfl, h01⟩
        | exact (coalesce_adj_inl_inr G₀ H u₀ 0).mpr ⟨rfl, h02⟩
        | exact (coalesce_adj_inr_inl G₀ H u₀ 0).mpr ⟨rfl, h01.symm⟩
        | exact (coalesce_adj_inr_inl G₀ H u₀ 0).mpr ⟨rfl, h02.symm⟩
        | exact (coalesce_adj_inr_inr G₀ H u₀ 0).mpr h12
        | exact (coalesce_adj_inr_inr G₀ H u₀ 0).mpr h12.symm
  have hlt := hconn.card_sub_one_lt_adjSpectralRadius_of_isClique
    ⟨Sum.inl u₀, Finset.mem_insert_self _ _⟩
    (by rw [hS_card, card_coalesce_vertex, Fintype.card_fin]; omega) hcl
  rw [hS_card] at hlt; norm_num at hlt; exact hlt

/-! ### 2. Case 3.2.1 `(1, 2)` Asymmetric Gadget `graphH321B0` vs `K_{1,1,4}` -/

/-- Case 3.2.1 `(1, 2)` bipartite-leaf gadget on `Fin 6`
(`{0=u, 1=v_1, 2=v_2, 3=x_1, 4=w_1, 5=w_2}`) with edges `{01, 02, 03, 12, 14, 25, 34, 35}`. -/
def graphH321B0 : SimpleGraph (Fin 6) where
  Adj a b :=
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
    (a = 1 ∧ (b = 2 ∨ b = 4)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
    (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) ∨
    (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of `graphH321B0`. -/
lemma graphH321B0_def :
    graphH321B0.Adj = fun a b : Fin 6 ↦
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 1 ∧ (b = 2 ∨ b = 4)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
      (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) ∨
      (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5)) := by rfl

/-- Adjacency characterization for `graphH321B0`. -/
@[simp, grind =]
lemma graphH321B0_adj (a b : Fin 6) :
    graphH321B0.Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 1 ∧ (b = 2 ∨ b = 4)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
      (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) ∨
      (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5)) := by
  rw [graphH321B0_def]

/-- Decidable adjacency on `graphH321B0`. -/
instance instDecidableRelGraphH321B0Adj : DecidableRel graphH321B0.Adj :=
  fun a b ↦ decidable_of_iff _ (graphH321B0_adj a b).symm

/-- `graphH321B0` is connected. -/
theorem connected_graphH321B0 : graphH321B0.Connected := by
  have h0 : ∀ x : Fin 6, graphH321B0.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact (Adj.reachable (by simp : graphH321B0.Adj 0 1)).trans (Adj.reachable (by simp))
    · exact (Adj.reachable (by simp : graphH321B0.Adj 0 2)).trans (Adj.reachable (by simp))
  exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩

private def adjMatB0 : Matrix (Fin 6) (Fin 6) ℕ :=
  ![![0, 1, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![1, 1, 0, 0, 0, 1],
    ![1, 0, 0, 0, 1, 1], ![0, 1, 0, 1, 0, 0], ![0, 0, 1, 1, 0, 0]]

private lemma charmatrix_graphH321B0_eq :
    (graphH321B0.adjMatrix ℝ).charmatrix = charMatFin6 adjMatB0 :=
  charmatrix_eq_of_adj_iff graphH321B0 adjMatB0
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

private lemma det_B0_minor0 :
    ((charMatFin6 adjMatB0).submatrix Fin.succ (0 : Fin 6).succAbove).det =
      X ^ 5 - 5 * X ^ 3 + 5 * X - 2 := by
  rw [det_fin6_minor_eq adjMatB0 0 1 2 3 4 5 rfl rfl rfl rfl rfl]; dsimp only
  simp only [adjMatB0, ↓reduceIte, fin6_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]; norm_num; ring

/-- Characteristic polynomial $\varphi(B_0, X) = X^6 - 8 X^4 - 2 X^3 + 10 X^2 - 2 X - 1$. -/
theorem charpoly_graphH321B0 :
    (graphH321B0.adjMatrix ℝ).charpoly =
      X ^ 6 - 8 * X ^ 4 - 2 * X ^ 3 + 10 * X ^ 2 - 2 * X - 1 := by
  have h1 : ((charMatFin6 adjMatB0).submatrix Fin.succ (1 : Fin 6).succAbove).det =
      -X ^ 4 - X ^ 3 + 2 * X ^ 2 + X - 1 := by
    rw [det_fin6_minor_eq adjMatB0 1 0 2 3 4 5 rfl rfl rfl rfl rfl]; dsimp only
    simp only [adjMatB0, ↓reduceIte, fin6_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]; norm_num; ring
  have h2 : ((charMatFin6 adjMatB0).submatrix Fin.succ (2 : Fin 6).succAbove).det =
      X ^ 4 + X ^ 3 - 2 * X ^ 2 - X + 1 := by
    rw [det_fin6_minor_eq adjMatB0 2 0 1 3 4 5 rfl rfl rfl rfl rfl]; dsimp only
    simp only [adjMatB0, ↓reduceIte, fin6_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]; norm_num; ring
  have h3 : ((charMatFin6 adjMatB0).submatrix Fin.succ (3 : Fin 6).succAbove).det =
      -X ^ 4 + X ^ 2 - 2 * X + 1 := by
    rw [det_fin6_minor_eq adjMatB0 3 0 1 2 4 5 rfl rfl rfl rfl rfl]; dsimp only
    simp only [adjMatB0, ↓reduceIte, fin6_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]; norm_num; ring
  rw [Matrix.charpoly, charmatrix_graphH321B0_eq, det_fin_six_row0 _
    (by simp [adjMatB0]) (by simp [adjMatB0]), det_B0_minor0, h1, h2, h3]
  simp only [Matrix.of_apply, adjMatB0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    ↓reduceIte, fin6_ne, Nat.cast_one]; ring

/-- Characteristic polynomial $\varphi(B_0 - u, X) = X^5 - 5 X^3 + 5 X - 2$. -/
theorem charpoly_graphH321B0_induce_ne :
    ((graphH321B0.induce {x : Fin 6 | x ≠ 0}).adjMatrix ℝ).charpoly =
      X ^ 5 - 5 * X ^ 3 + 5 * X - 2 := by
  rw [iso_charpoly_adjMatrix_eq (induceSuccAboveIso graphH321B0 0),
    Matrix.charpoly, charmatrix_comap_succAbove_zero, charmatrix_graphH321B0_eq]
  exact det_B0_minor0

/-- Difference $\varphi(B_0, X) - \varphi(K_{1,1,4}, X) = X^4 + 6 X^3 + 10 X^2 - 2 X - 1$. -/
theorem charpoly_graphH321B0_sub_graphK11 :
    (graphH321B0.adjMatrix ℝ).charpoly - ((graphK11 6).adjMatrix ℝ).charpoly =
      X ^ 4 + 6 * X ^ 3 + 10 * X ^ 2 - 2 * X - 1 := by
  rw [charpoly_graphH321B0, charpoly_graphK11 (by omega)]
  simp only [Nat.cast_ofNat, map_sub, map_mul, map_ofNat]; ring

/-- Deleted difference $\varphi(K_{1,4}, X) - \varphi(B_0 - u, X) = X^3 - 5 X + 2$. -/
theorem charpoly_graphK11_induce_sub_graphH321B0_induce :
    (((graphK11 6).induce
      {z : Σ i : Fin 3, Fin (![1, 1, 6 - 2] i) | z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly -
      ((graphH321B0.induce {x : Fin 6 | x ≠ 0}).adjMatrix ℝ).charpoly =
      X ^ 3 - 5 * X + 2 := by
  rw [charpoly_graphK11_induce_ne (by omega), charpoly_graphH321B0_induce_ne]
  simp only [Nat.cast_ofNat, map_sub, map_ofNat]; ring

private lemma eval_charpoly_graphK11_lt_graphH321B0 {x : ℝ} (hx : 1 ≤ x) :
    ((graphK11 6).adjMatrix ℝ).charpoly.eval x < (graphH321B0.adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x) charpoly_graphH321B0_sub_graphK11
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one] at hsub
  have : x ^ 4 + 6 * x ^ 3 + 10 * x ^ 2 - 2 * x - 1 =
      x ^ 4 + 6 * x ^ 3 + 7 * x ^ 2 + (3 * x + 1) * (x - 1) := by ring
  nlinarith [sq_nonneg x]

/-- Evaluation inequality on deleted gadgets for `graphH321B0` (`2 ≤ x`). -/
theorem eval_charpoly_graphH321B0_induce_le_graphK11 {x : ℝ} (hx : 2 ≤ x) :
    ((graphH321B0.induce {z : Fin 6 | z ≠ 0}).adjMatrix ℝ).charpoly.eval x ≤
      (((graphK11 6).induce {z : Σ i : Fin 3, Fin (![1, 1, 6 - 2] i) |
        z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x) charpoly_graphK11_induce_sub_graphH321B0_induce
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at hsub
  have hfac : x ^ 3 - 5 * x + 2 = (x - 2) * (x ^ 2 + 2 * x - 1) := by ring
  have hnn : 0 ≤ (x - 2) * (x ^ 2 + 2 * x - 1) := mul_nonneg (by linarith) (by nlinarith)
  linarith

/-- Spectral comparison `graphH321B0.adjSpectralRadius < (graphK11 6).adjSpectralRadius`. -/
theorem adjSpectralRadius_graphH321B0_lt_graphK11 :
    graphH321B0.adjSpectralRadius < (graphK11 6).adjSpectralRadius := by
  have h2 := two_lt_adjSpectralRadius_of_triangle_fin6 connected_graphH321B0
    (by simp) (by simp) (by simp)
  have hev := eval_charpoly_graphK11_lt_graphH321B0 (by linarith)
  rw [(adjSpectralRadius_isRoot_charpoly graphH321B0).eq_zero] at hev
  exact lt_adjSpectralRadius_of_charpoly_eval_neg hev

/-- Coalescence replacement for `graphH321B0` against `graphK11 6`. -/
theorem adjSpectralRadius_coalesce_graphH321B0_lt_graphK11 {V₀ : Type*} [Fintype V₀]
    [DecidableEq V₀] {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {u₀ : V₀}
    (hG₀ : G₀.Connected) (hdeg : 1 ≤ G₀.degree u₀) :
    (coalesce G₀ graphH321B0 u₀ 0).adjSpectralRadius <
      (coalesce G₀ (graphK11 6) u₀ ⟨0, ⟨0, by simp⟩⟩).adjSpectralRadius := by
  have hρ_gt2 := two_lt_adjSpectralRadius_coalesce_of_triangle_fin6 hG₀ hdeg
    connected_graphH321B0 (by simp) (by simp) (by simp)
  exact adjSpectralRadius_coalesce_lt_of_charpoly_lt_of_induce_le hG₀ hdeg
    connected_graphH321B0 (eval_charpoly_graphK11_lt_graphH321B0 (by linarith))
    (eval_charpoly_graphH321B0_induce_le_graphK11 hρ_gt2.le)

/-! ### 3. Case 3.2.1 `(1, 2)` Asymmetric Gadget `graphH321B1` vs `K_{1,1,4}` -/

/-- Case 3.2.1 `(1, 2)` adjacent-leaf gadget on `Fin 6`
(`{0=u, 1=v_1, 2=v_2, 3=x_1, 4=w_1, 5=w_2}`) with edges `{01, 02, 03, 12, 14, 25, 34, 35, 45}`. -/
def graphH321B1 : SimpleGraph (Fin 6) where
  Adj a b :=
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
    (a = 1 ∧ (b = 2 ∨ b = 4)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
    (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) ∨
    (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5)) ∨
    (a = 4 ∧ b = 5) ∨ (b = 4 ∧ a = 5)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h | h | h | h | h | h | h | h | h <;> omega⟩

/-- Definitional unfolding of `graphH321B1`. -/
lemma graphH321B1_def :
    graphH321B1.Adj = fun a b : Fin 6 ↦
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 1 ∧ (b = 2 ∨ b = 4)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
      (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) ∨
      (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5)) ∨
      (a = 4 ∧ b = 5) ∨ (b = 4 ∧ a = 5) := by rfl

/-- Adjacency characterization for `graphH321B1`. -/
@[simp, grind =]
lemma graphH321B1_adj (a b : Fin 6) :
    graphH321B1.Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 1 ∧ (b = 2 ∨ b = 4)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
      (a = 2 ∧ b = 5) ∨ (b = 2 ∧ a = 5) ∨
      (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5)) ∨
      (a = 4 ∧ b = 5) ∨ (b = 4 ∧ a = 5) := by
  rw [graphH321B1_def]

/-- Decidable adjacency on `graphH321B1`. -/
instance instDecidableRelGraphH321B1Adj : DecidableRel graphH321B1.Adj :=
  fun a b ↦ decidable_of_iff _ (graphH321B1_adj a b).symm

/-- `graphH321B1` is connected. -/
theorem connected_graphH321B1 : graphH321B1.Connected := by
  have h0 : ∀ x : Fin 6, graphH321B1.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact (Adj.reachable (by simp : graphH321B1.Adj 0 1)).trans (Adj.reachable (by simp))
    · exact (Adj.reachable (by simp : graphH321B1.Adj 0 2)).trans (Adj.reachable (by simp))
  exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩

private def adjMatB1 : Matrix (Fin 6) (Fin 6) ℕ :=
  ![![0, 1, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![1, 1, 0, 0, 0, 1],
    ![1, 0, 0, 0, 1, 1], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 1, 1, 0]]

private lemma charmatrix_graphH321B1_eq :
    (graphH321B1.adjMatrix ℝ).charmatrix = charMatFin6 adjMatB1 :=
  charmatrix_eq_of_adj_iff graphH321B1 adjMatB1
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

private lemma det_B1_minor0 :
    ((charMatFin6 adjMatB1).submatrix Fin.succ (0 : Fin 6).succAbove).det =
      X ^ 5 - 6 * X ^ 3 - 2 * X ^ 2 + 4 * X := by
  rw [det_fin6_minor_eq adjMatB1 0 1 2 3 4 5 rfl rfl rfl rfl rfl]; dsimp only
  simp only [adjMatB1, ↓reduceIte, fin6_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]; norm_num; ring

/-- Characteristic polynomial $\varphi(B_1, X) = X^6 - 9 X^4 - 4 X^3 + 12 X^2$. -/
theorem charpoly_graphH321B1 :
    (graphH321B1.adjMatrix ℝ).charpoly =
      X ^ 6 - 9 * X ^ 4 - 4 * X ^ 3 + 12 * X ^ 2 := by
  have h1 : ((charMatFin6 adjMatB1).submatrix Fin.succ (1 : Fin 6).succAbove).det =
      -X ^ 4 - X ^ 3 + 3 * X ^ 2 + 2 * X := by
    rw [det_fin6_minor_eq adjMatB1 1 0 2 3 4 5 rfl rfl rfl rfl rfl]; dsimp only
    simp only [adjMatB1, ↓reduceIte, fin6_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]; norm_num; ring
  have h2 : ((charMatFin6 adjMatB1).submatrix Fin.succ (2 : Fin 6).succAbove).det =
      X ^ 4 + X ^ 3 - 3 * X ^ 2 - 2 * X := by
    rw [det_fin6_minor_eq adjMatB1 2 0 1 3 4 5 rfl rfl rfl rfl rfl]; dsimp only
    simp only [adjMatB1, ↓reduceIte, fin6_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]; norm_num; ring
  have h3 : ((charMatFin6 adjMatB1).submatrix Fin.succ (3 : Fin 6).succAbove).det =
      -X ^ 4 + 2 * X ^ 2 - 4 * X := by
    rw [det_fin6_minor_eq adjMatB1 3 0 1 2 4 5 rfl rfl rfl rfl rfl]; dsimp only
    simp only [adjMatB1, ↓reduceIte, fin6_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]; norm_num; ring
  rw [Matrix.charpoly, charmatrix_graphH321B1_eq, det_fin_six_row0 _
    (by simp [adjMatB1]) (by simp [adjMatB1]), det_B1_minor0, h1, h2, h3]
  simp only [Matrix.of_apply, adjMatB1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    ↓reduceIte, fin6_ne, Nat.cast_one]; ring

/-- Characteristic polynomial $\varphi(B_1 - u, X) = X^5 - 6 X^3 - 2 X^2 + 4 X$. -/
theorem charpoly_graphH321B1_induce_ne :
    ((graphH321B1.induce {x : Fin 6 | x ≠ 0}).adjMatrix ℝ).charpoly =
      X ^ 5 - 6 * X ^ 3 - 2 * X ^ 2 + 4 * X := by
  rw [iso_charpoly_adjMatrix_eq (induceSuccAboveIso graphH321B1 0),
    Matrix.charpoly, charmatrix_comap_succAbove_zero, charmatrix_graphH321B1_eq]
  exact det_B1_minor0

/-- Exact difference $\varphi(B_1, X) - \varphi(K_{1,1,4}, X) = 4 X^3 + 12 X^2$. -/
theorem charpoly_graphH321B1_sub_graphK11 :
    (graphH321B1.adjMatrix ℝ).charpoly - ((graphK11 6).adjMatrix ℝ).charpoly =
      4 * X ^ 3 + 12 * X ^ 2 := by
  rw [charpoly_graphH321B1, charpoly_graphK11 (by omega)]
  simp only [Nat.cast_ofNat, map_sub, map_mul, map_ofNat]; ring

/-- Exact deleted difference $\varphi(K_{1,4}, X) - \varphi(B_1 - u, X) = 2 X^3 + 2 X^2 - 4 X$. -/
theorem charpoly_graphK11_induce_sub_graphH321B1_induce :
    (((graphK11 6).induce
      {z : Σ i : Fin 3, Fin (![1, 1, 6 - 2] i) | z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly -
      ((graphH321B1.induce {x : Fin 6 | x ≠ 0}).adjMatrix ℝ).charpoly =
      2 * X ^ 3 + 2 * X ^ 2 - 4 * X := by
  rw [charpoly_graphK11_induce_ne (by omega), charpoly_graphH321B1_induce_ne]
  simp only [Nat.cast_ofNat, map_sub, map_ofNat]; ring

private lemma eval_charpoly_graphK11_lt_graphH321B1 {x : ℝ} (hx : 0 < x) :
    ((graphK11 6).adjMatrix ℝ).charpoly.eval x < (graphH321B1.adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x) charpoly_graphH321B1_sub_graphK11
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at hsub
  have : 0 < 4 * x ^ 3 + 12 * x ^ 2 := by positivity
  linarith

/-- Evaluation inequality on deleted gadgets for `graphH321B1` (`1 ≤ x`). -/
theorem eval_charpoly_graphH321B1_induce_le_graphK11 {x : ℝ} (hx : 1 ≤ x) :
    ((graphH321B1.induce {z : Fin 6 | z ≠ 0}).adjMatrix ℝ).charpoly.eval x ≤
      (((graphK11 6).induce {z : Σ i : Fin 3, Fin (![1, 1, 6 - 2] i) |
        z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x) charpoly_graphK11_induce_sub_graphH321B1_induce
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at hsub
  have hfac : 2 * x ^ 3 + 2 * x ^ 2 - 4 * x = 2 * x * (x - 1) * (x + 2) := by ring
  have hnn : 0 ≤ 2 * x * (x - 1) * (x + 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
  linarith

/-- Spectral comparison `graphH321B1.adjSpectralRadius < (graphK11 6).adjSpectralRadius`. -/
theorem adjSpectralRadius_graphH321B1_lt_graphK11 :
    graphH321B1.adjSpectralRadius < (graphK11 6).adjSpectralRadius := by
  have h2 := two_lt_adjSpectralRadius_of_triangle_fin6 connected_graphH321B1
    (by simp) (by simp) (by simp)
  have hev := eval_charpoly_graphK11_lt_graphH321B1 (by linarith)
  rw [(adjSpectralRadius_isRoot_charpoly graphH321B1).eq_zero] at hev
  exact lt_adjSpectralRadius_of_charpoly_eval_neg hev

/-- Coalescence replacement for `graphH321B1` against `graphK11 6`. -/
theorem adjSpectralRadius_coalesce_graphH321B1_lt_graphK11 {V₀ : Type*} [Fintype V₀]
    [DecidableEq V₀] {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {u₀ : V₀}
    (hG₀ : G₀.Connected) (hdeg : 1 ≤ G₀.degree u₀) :
    (coalesce G₀ graphH321B1 u₀ 0).adjSpectralRadius <
      (coalesce G₀ (graphK11 6) u₀ ⟨0, ⟨0, by simp⟩⟩).adjSpectralRadius := by
  have hρ_gt2 := two_lt_adjSpectralRadius_coalesce_of_triangle_fin6 hG₀ hdeg
    connected_graphH321B1 (by simp) (by simp) (by simp)
  exact adjSpectralRadius_coalesce_lt_of_charpoly_lt_of_induce_le hG₀ hdeg
    connected_graphH321B1 (eval_charpoly_graphK11_lt_graphH321B1 (by linarith))
    (eval_charpoly_graphH321B1_induce_le_graphK11 (by linarith))

/-! ### 4. Strict Rayleigh Principle and Join-Star `DCC₁`-Freedom -/

/-- Strict Rayleigh principle: if a unit vector `x` satisfies `ρ ≤ x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)` and
is not a `ρ`-eigenvector of `H.adjMatrix ℝ`, then `ρ < H.adjSpectralRadius`. -/
theorem adjSpectralRadius_lt_of_rayleigh_ge_ne {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {x : V → ℝ} (hx_unit : x ⬝ᵥ x = 1)
    {ρ : ℝ} (hle : ρ ≤ x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)) (hne : H.adjMatrix ℝ *ᵥ x ≠ ρ • x) :
    ρ < H.adjSpectralRadius := by
  have hup : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) ≤ H.adjSpectralRadius := by
    simpa only [hx_unit, mul_one] using H.adjSpectralRadius_dotProduct_mulVec_le x
  refine lt_of_le_of_ne (hle.trans hup) fun hρ_eq ↦ hne ?_
  have hdot : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) =
      (H.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (x ⬝ᵥ x) := by
    rw [← H.adjSpectralRadius_eq_maxEigenvalue, hx_unit, mul_one]; linarith
  have heig := (H.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hdot
  rwa [← H.adjSpectralRadius_eq_maxEigenvalue, ← hρ_eq] at heig

/-- For every `t`, the graph $K_1 \vee K_{1,t}$ contains no `DCC₁`. -/
theorem not_hasDCC1_join_unit_star (t : ℕ) :
    ¬ HasDCC1
        (SimpleGraph.join (⊤ : SimpleGraph Unit) (completeBipartiteGraph (Fin 1) (Fin t))) := by
  classical
  let G := SimpleGraph.join (⊤ : SimpleGraph Unit) (completeBipartiteGraph (Fin 1) (Fin t))
  intro h
  obtain ⟨u, c, hc⟩ := hasDCC1_iff.mp h
  obtain ⟨v, hv⟩ := isDCC1_iff.mp hc
  have hcyc : c.IsCycle := (isDCC1At_iff.mp hv).1
  have h5 : 5 ≤ c.length := hv.five_le_length
  let hubs : Finset (Unit ⊕ (Fin 1 ⊕ Fin t)) := {Sum.inl (), Sum.inr (Sum.inl 0)}
  let L : Finset (Unit ⊕ (Fin 1 ⊕ Fin t)) := c.support.tail.toFinset \ hubs
  have hS_card : c.support.tail.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hcyc.support_nodup,
      ← c.support_tail_of_not_nil hcyc.not_nil, Walk.length_support, Walk.length_tail]
    have := hcyc.three_le_length; omega
  have hhubs_card : hubs.card ≤ 2 := Finset.card_le_two
  have hL_card : 3 ≤ L.card := by
    have hle := Finset.card_le_card_sdiff_add_card (s := c.support.tail.toFinset) (t := hubs)
    change c.support.tail.toFinset.card ≤ L.card + hubs.card at hle; omega
  have hadj_hubs : ∀ {l w : Unit ⊕ (Fin 1 ⊕ Fin t)}, l ∈ L → G.Adj l w → w ∈ hubs := by
    rintro (⟨⟩ | (k | j)) w hl hadj
    · exact absurd (Finset.mem_insert_self _ _) (Finset.mem_sdiff.mp hl).2
    · rw [Fin.eq_zero k] at hl
      exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_sdiff.mp hl).2
    · rcases w with ⟨⟩ | (k' | j')
      · exact Finset.mem_insert_self _ _
      · rw [Fin.eq_zero k']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · change (completeBipartiteGraph (Fin 1) (Fin t)).Adj (Sum.inr j) (Sum.inr j') at hadj
        simp at hadj
  have hex_idx : ∀ l ∈ L, ∃ i : ℕ, i < c.length ∧ c.getVert i = l := fun l hl ↦ by
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp
      (List.mem_of_mem_tail (List.mem_toFinset.mp (Finset.mem_sdiff.mp hl).1))
    rcases eq_or_lt_of_le hi_le with rfl | hlt
    · exact ⟨0, by omega, by simpa using hi_eq⟩
    · exact ⟨i, hlt, hi_eq⟩
  let idx (l : Unit ⊕ (Fin 1 ⊕ Fin t)) : ℕ := if hl : l ∈ L then (hex_idx l hl).choose else 0
  have hidx_lt : ∀ l (hl : l ∈ L), idx l < c.length := fun l hl ↦ by
    simp only [idx, hl, ↓reduceDIte]; exact (hex_idx l hl).choose_spec.1
  have hidx_eq : ∀ l (hl : l ∈ L), c.getVert (idx l) = l := fun l hl ↦ by
    simp only [idx, hl, ↓reduceDIte]; exact (hex_idx l hl).choose_spec.2
  let nxt (l : Unit ⊕ (Fin 1 ⊕ Fin t)) := c.getVert (idx l + 1)
  have hnxt_mem : ∀ l ∈ L, nxt l ∈ hubs := fun l hl ↦ by
    have hadj : G.Adj (c.getVert (idx l)) (nxt l) := c.adj_getVert_succ (hidx_lt l hl)
    rw [hidx_eq l hl] at hadj; exact hadj_hubs hl hadj
  have hinj : Set.InjOn nxt (L : Set (Unit ⊕ (Fin 1 ⊕ Fin t))) := fun l₁ hl₁ l₂ hl₂ heq ↦ by
    have hsuc : idx l₁ + 1 = idx l₂ + 1 := hcyc.getVert_injOn
      ⟨by omega, by have := hidx_lt l₁ hl₁; omega⟩
      ⟨by omega, by have := hidx_lt l₂ hl₂; omega⟩ heq
    rw [← hidx_eq l₁ hl₁, ← hidx_eq l₂ hl₂, show idx l₁ = idx l₂ by omega]
  have himg_card : (L.image nxt).card = L.card := Finset.card_image_of_injOn hinj
  have himg_le : (L.image nxt).card ≤ hubs.card := Finset.card_le_card fun w hw ↦ by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw; exact hnxt_mem l hl
  omega
end Papers.arxiv_2406_17820
end
