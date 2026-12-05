module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somayeh Ashofteh, Moharram N. Iradmusa,
   "Derangement Representation of Graphs", arXiv:2404.13424, https://arxiv.org/abs/2404.13424v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13424.Defs
public import Papers.arxiv_2404_13424.GeneralBounds

import PaperLib.Combinatorics.LatinSquare.Completion
import Mathlib.Tactic.FinCases

/-!
# Derangement Representation Numbers of Nearly Complete Graphs

This module formalizes the exact derangement representation numbers of `K_n - P_3`, `K_n - 2K_2`,
`K_n - K_3`, `K_n - P_4`, and `K_n - (P_3 \sqcup P_2)` from `arXiv:2404.13424v1` under standard
Lean axioms, combining explicit representation arrays and columnwise agreement-set obstructions
for `n ≤ 6` with Hall completions of `2 × (n - 1)`, `3 × (n - 1)`, and `4 × (n - 1)` Latin
rectangles (`IsLatinRectangle.exists_latinSquare_comp_embedding`) for general `n`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2404_13424`:

* `derangementRepNum_completeGraphMinus_pathGraph_three_of_mem` and
  `derangementRepNum_completeGraphMinus_pathGraph_three_of_five_le`: `\mathrm{drn}(K_n - P_3)`.
* `not_isDerangementRepresentable_completeGraphMinus_five_twoK2_four`,
  `not_isDerangementRepresentable_completeGraphMinus_six_twoK2_five`,
  `derangementRepNum_completeGraphMinus_twoK2_of_mem`, and
  `derangementRepNum_completeGraphMinus_twoK2_of_seven_le`: `\mathrm{drn}(K_n - 2K_2)`.
* `not_isDerangementRepresentable_completeGraphMinus_five_top_three_four`,
  `not_isDerangementRepresentable_completeGraphMinus_six_top_three_five`,
  `derangementRepNum_completeGraphMinus_top_three_of_mem`, and
  `derangementRepNum_completeGraphMinus_top_three_of_seven_le`: `\mathrm{drn}(K_n - K_3)`.
* `derangementRepNum_completeGraphMinus_four_pathGraph_four` and
  `derangementRepNum_completeGraphMinus_pathGraph_four_of_five_le`: `\mathrm{drn}(K_n - P_4)`.
* `derangementRepNum_completeGraphMinus_pathGraph_three_union_two`:
  `\mathrm{drn}(K_n - (P_3 \sqcup P_2))`.

## Source correspondence

* `arXiv:2404.13424v1`, Theorem 13:
  `derangementRepNum_completeGraphMinus_pathGraph_three_of_mem`,
  `derangementRepNum_completeGraphMinus_pathGraph_three_of_five_le`.
* `arXiv:2404.13424v1`, Theorem 14: `derangementRepNum_completeGraphMinus_twoK2_of_mem`,
  `derangementRepNum_completeGraphMinus_twoK2_of_seven_le`.
* `arXiv:2404.13424v1`, Theorem 15:
  `derangementRepNum_completeGraphMinus_top_three_of_mem`,
  `derangementRepNum_completeGraphMinus_top_three_of_seven_le`.
* `arXiv:2404.13424v1`, Theorem 16:
  `derangementRepNum_completeGraphMinus_four_pathGraph_four`,
  `derangementRepNum_completeGraphMinus_pathGraph_four_of_five_le`.
* `arXiv:2404.13424v1`, Theorem 17:
  `derangementRepNum_completeGraphMinus_pathGraph_three_union_two`.

## Formalization Notes

* In `arXiv:2404.13424v1`, proof of Theorem 15(1), the fourth row `(2, 3, 5, 4, 1)` of the displayed
  `5 × 5` matrix `L(K_5 - K_3)` shares entry `4` in column `4` with the first row `(1, 2, 3, 4, 5)`.
  Replacing that fourth row by `(2, 5, 4, 3, 1)` (`![1, 4, 3, 2, 0]` in `0`-indexed coordinates)
  gives a valid derangement `5`-representation matrix of `K_5 - K_3`; the statement is unaffected.
* In `arXiv:2404.13424v1`, proof of Theorem 15(1), Case 1 for `K_6 - K_3` notes
  `{b, c, d, e} \subset {a_{4,1}, a_{5,1}, a_{6,1}}`; our proof derives the contradiction directly
  by counting occurrences of `a` across the remaining four columns of rows `4, 5, 6` (`4 ≤ 3`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2404_13424

/-! ### Reusable verification, Latin-square splicing, and agreement-set helpers -/

section SharedHelpers

private lemma isDerangementMatrix_of_checks {n k : ℕ} {G : SimpleGraph (Fin n)}
    {M : Fin n → Fin k → Fin k} (hk : 1 ≤ k)
    (hrow : ∀ v : Fin n, (Finset.univ.image (M v)).card = k)
    (hinj : ∀ v u : Fin n, v < u → ∃ j : Fin k, M v j ≠ M u j)
    (hadj : ∀ v u : Fin n, v < u → (G.Adj v u ↔ ∀ j : Fin k, M v j ≠ M u j)) :
    IsDerangementMatrix G M := by
  rw [isDerangementMatrix_iff]
  refine ⟨fun v ↦ ?_, fun v u hEq ↦ ?_, fun v u ↦ ?_⟩
  · have hcard : (Finset.univ.image (M v)).card = (Finset.univ : Finset (Fin k)).card := by
      simpa [Fintype.card_fin] using hrow v
    have hinjOn := Finset.injOn_of_card_image_eq hcard
    exact fun _ _ h ↦
      hinjOn (Finset.mem_coe.mpr (Finset.mem_univ _)) (Finset.mem_coe.mpr (Finset.mem_univ _)) h
  · rcases lt_trichotomy v u with hlt | rfl | hgt
    · obtain ⟨j, hj⟩ := hinj v u hlt; exact False.elim (hj (congr_fun hEq j))
    · rfl
    · obtain ⟨j, hj⟩ := hinj u v hgt; exact False.elim (hj (congr_fun hEq j).symm)
  · rcases lt_trichotomy v u with hlt | rfl | hgt
    · exact hadj v u hlt
    · exact ⟨fun h ↦ False.elim (G.irrefl h), fun h ↦ False.elim (h ⟨0, hk⟩ rfl)⟩
    · rw [G.adj_comm, hadj u v hgt]; exact forall_congr' fun _ ↦ ne_comm

private lemma isDerangementRepresentable_of_checks {n k : ℕ} {G : SimpleGraph (Fin n)}
    (M : Fin n → Fin k → Fin k) (hk : 1 ≤ k)
    (hrow : ∀ v : Fin n, (Finset.univ.image (M v)).card = k)
    (hinj : ∀ v u : Fin n, v < u → ∃ j : Fin k, M v j ≠ M u j)
    (hadj : ∀ v u : Fin n, v < u → (G.Adj v u ↔ ∀ j : Fin k, M v j ≠ M u j)) :
    IsDerangementRepresentable G k :=
  (isDerangementMatrix_of_checks hk hrow hinj hadj).isDerangementRepresentable

private lemma isDerangementMatrix_of_latinSquare_rowSrc {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (L : LatinSquare (Fin m)) (src : Fin m → V → Fin m)
    (hrow : ∀ v : V, Function.Injective (fun j : Fin m ↦ L (src j v) j))
    (hinj : ∀ v u : V, v ≠ u → ∃ j : Fin m, src j v ≠ src j u)
    (hadj : ∀ v u : V, G.Adj v u ↔ ∀ j : Fin m, src j v ≠ src j u) :
    IsDerangementMatrix G (fun v j ↦ L (src j v) j) := by
  rw [isDerangementMatrix_iff]
  refine ⟨hrow, fun v u hEq ↦ ?_, fun v u ↦ ?_⟩
  · by_contra hne
    obtain ⟨j, hj⟩ := hinj v u hne
    exact hj ((L.col_bijective j).injective (congr_fun hEq j))
  · rw [hadj v u]
    exact forall_congr' fun j ↦ (L.col_bijective j).injective.ne_iff.symm

private lemma injective_of_splice {m : ℕ} (L : LatinSquare (Fin m))
    (P Q : Fin m → Prop) [DecidablePred P] (r₁ r₂ : Fin m)
    (h₁ : ∀ j : Fin m, P j → Q (L r₁ j)) (h₂ : ∀ j : Fin m, ¬ P j → ¬ Q (L r₂ j)) :
    Function.Injective (fun j : Fin m ↦ L (if P j then r₁ else r₂) j) := by
  intro j₁ j₂ hEq
  by_cases hp₁ : P j₁ <;> by_cases hp₂ : P j₂
  · simp only [hp₁, hp₂, ↓reduceIte] at hEq; exact (L.row_bijective r₁).injective hEq
  · simp only [hp₁, hp₂, ↓reduceIte] at hEq; exact False.elim (h₂ j₂ hp₂ (hEq ▸ h₁ j₁ hp₁))
  · simp only [hp₁, hp₂, ↓reduceIte] at hEq; exact False.elim (h₂ j₁ hp₁ (hEq.symm ▸ h₁ j₂ hp₂))
  · simp only [hp₁, hp₂, ↓reduceIte] at hEq; exact (L.row_bijective r₂).injective hEq

private lemma isDerangementRepresentable_of_two_val {n m : ℕ} {G : SimpleGraph (Fin n)}
    (L : LatinSquare (Fin m)) (c : ℕ) (hc₀ : 0 < c) (hc₁ : c < m) (src₀ src₁ : ℕ → ℕ)
    (h₀_lt : ∀ x < n, src₀ x < m) (h₁_lt : ∀ x < n, src₁ x < m)
    (hrow : ∀ (v : Fin n) (h0 : src₀ v.1 < m) (h1 : src₁ v.1 < m), src₀ v.1 ≠ src₁ v.1 →
      Function.Injective (fun j : Fin m ↦ L (if j.1 < c then ⟨src₀ v.1, h0⟩
        else ⟨src₁ v.1, h1⟩) j))
    (hinj : ∀ v u : Fin n, src₀ v.1 = src₀ u.1 → src₁ v.1 = src₁ u.1 → v.1 = u.1)
    (hadj : ∀ v u : Fin n, G.Adj v u ↔ src₀ v.1 ≠ src₀ u.1 ∧ src₁ v.1 ≠ src₁ u.1) :
    IsDerangementRepresentable G m := by
  let src (j : Fin m) (v : Fin n) : Fin m :=
    if j.1 < c then ⟨src₀ v.1, h₀_lt v.1 v.2⟩ else ⟨src₁ v.1, h₁_lt v.1 v.2⟩
  let j₀ : Fin m := ⟨0, hc₀.trans hc₁⟩
  let j₁ : Fin m := ⟨c, hc₁⟩
  refine (isDerangementMatrix_of_latinSquare_rowSrc L src ?_ ?_ ?_).isDerangementRepresentable
  · intro v
    by_cases hEq : src₀ v.1 = src₁ v.1
    · have hconst : (fun j : Fin m ↦ L (src j v) j) =
          fun j ↦ L ⟨src₀ v.1, h₀_lt v.1 v.2⟩ j := by
        funext j; dsimp only [src]; split_ifs
        · rfl
        · exact congrArg (fun x ↦ L x j) (Fin.ext hEq.symm)
      rw [hconst]; exact (L.row_bijective _).injective
    · exact hrow v (h₀_lt v.1 v.2) (h₁_lt v.1 v.2) hEq
  · intro v u hne
    by_contra! hall
    have h₀ : src₀ v.1 = src₀ u.1 := by simpa [src, j₀, hc₀] using congrArg Fin.val (hall j₀)
    have h₁ : src₁ v.1 = src₁ u.1 := by simpa [src, j₁] using congrArg Fin.val (hall j₁)
    exact hne (Fin.ext (hinj v u h₀ h₁))
  · intro v u
    rw [hadj v u]
    refine ⟨fun ⟨h₀, h₁⟩ j hEq ↦ ?_, fun hall ↦
      ⟨fun h₀ ↦ hall j₀ (by simp [src, j₀, hc₀, h₀]), fun h₁ ↦ hall j₁ (by simp [src, j₁, h₁])⟩⟩
    have hv := congrArg Fin.val hEq; dsimp only [src] at hv; split_ifs at hv
    · exact h₀ hv
    · exact h₁ hv

private lemma four_le_derangementRepNum_of_pathThree {V : Type*} [Finite V] {G : SimpleGraph V}
    {u₀ u₁ u₂ : V} (hne₀₂ : u₀ ≠ u₂) (h₀₁ : G.Adj u₀ u₁) (h₁₂ : G.Adj u₁ u₂)
    (hnot₀₂ : ¬ G.Adj u₀ u₂) :
    4 ≤ derangementRepNum G := by
  let f : Fin 3 → V := ![u₀, u₁, u₂]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [f, h₀₁.ne, h₀₁.ne.symm, h₁₂.ne, h₁₂.ne.symm, hne₀₂.symm]
  let emb : SimpleGraph.pathGraph 3 ↪g G :=
    { toEmbedding := ⟨f, hf_inj⟩
      map_rel_iff' := fun {i j} ↦ by
        rw [SimpleGraph.pathGraph_adj]
        fin_cases i <;> fin_cases j <;>
          simp [f, h₀₁, h₀₁.symm, h₁₂, h₁₂.symm, hnot₀₂,
            show ¬ G.Adj u₂ u₀ from fun h ↦ hnot₀₂ h.symm] }
  simpa [derangementRepNum_pathGraph_three] using derangementRepNum_le_of_embedding emb

private lemma pred_le_derangementRepNum_of_k2_embedding {n k : ℕ} (hn : 5 ≤ n)
    {H : SimpleGraph (Fin k)} (fVal : ℕ → ℕ) (hf_lt : ∀ x < n - 1, fVal x < n)
    (hf_inj : ∀ x < n - 1, ∀ y < n - 1, fVal x = fVal y → x = y)
    (hf : ∀ i j : Fin (n - 1), i ≠ j →
      ((∀ (hu : fVal i.1 < k) (hw : fVal j.1 < k), ¬ H.Adj ⟨fVal i.1, hu⟩ ⟨fVal j.1, hw⟩) ↔
        ¬ (i.1 < 2 ∧ j.1 < 2))) :
    n - 1 ≤ derangementRepNum (completeGraphMinus n H) := by
  let f : Fin (n - 1) ↪ Fin n :=
    ⟨fun i ↦ ⟨fVal i.1, hf_lt i.1 i.2⟩,
      fun i j h ↦ Fin.ext (hf_inj i.1 i.2 j.1 j.2 (Fin.mk.inj h))⟩
  let emb : completeGraphMinus (n - 1) (⊤ : SimpleGraph (Fin 2)) ↪g completeGraphMinus n H :=
    { toEmbedding := f
      map_rel_iff' := fun {i j} ↦ by
        by_cases hne : i = j
        · subst hne; simp
        · rw [completeGraphMinus_adj, completeGraphMinus_adj, f.injective.ne_iff]
          change (i ≠ j ∧ ∀ (hu : fVal i.1 < k) (hw : fVal j.1 < k),
              ¬ H.Adj ⟨fVal i.1, hu⟩ ⟨fVal j.1, hw⟩) ↔ _
          rw [and_iff_right hne, hf i j hne]
          refine ⟨fun hnot ↦ ⟨hne, fun hi hj _ ↦ hnot ⟨hi, hj⟩⟩,
            fun ⟨_, h⟩ ⟨hi, hj⟩ ↦ h hi hj (fun hEq ↦ hne (Fin.ext (Fin.mk.inj hEq)))⟩ }
  have hk2 := derangementRepNum_completeGraphMinus_top_two (n := n - 1) (by omega)
  simpa [hk2] using derangementRepNum_le_of_embedding emb

private lemma exists_lt_not_adj_col_eq {n k : ℕ} {G : SimpleGraph (Fin n)}
    {M : Fin n → Fin k → Fin k} (hM : IsDerangementMatrix G M) (hgt : k < n) (j : Fin k) :
    ∃ v u : Fin n, v < u ∧ ¬ G.Adj v u ∧ M v j = M u j := by
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin n) := by simp [hgt]
  obtain ⟨v, u, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v : Fin n ↦ M v j) hlt
  rcases lt_or_gt_of_ne hne with hvu | huv
  · exact ⟨v, u, hvu, fun hadj ↦ (hM.adj_iff.mp hadj) j hEq, hEq⟩
  · exact ⟨u, v, huv, fun hadj ↦ (hM.adj_iff.mp hadj) j hEq.symm, hEq.symm⟩

private def eqCols {k : ℕ} (f g : Fin k → Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j ↦ f j = g j)

private lemma mem_eqCols {k : ℕ} {f g : Fin k → Fin k} {j : Fin k} :
    j ∈ eqCols f g ↔ f j = g j := by simp [eqCols]

private lemma eqCols_symm {k : ℕ} (f g : Fin k → Fin k) :
    eqCols f g = eqCols g f := by ext j; simp [mem_eqCols, eq_comm]

private lemma card_eqCols_le_sub_two {k : ℕ} {f g : Fin k → Fin k}
    (hf : Function.Injective f) (hg : Function.Injective g) (hne : f ≠ g) :
    (eqCols f g).card + 2 ≤ k := by
  have hdiff : ∃ j₁ : Fin k, f j₁ ≠ g j₁ := by by_contra! hall; exact hne (funext hall)
  obtain ⟨j₁, hj₁⟩ := hdiff
  obtain ⟨j₂, hj₂⟩ := (Finite.injective_iff_bijective.mp hg).surjective (f j₁)
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hj₁ (h ▸ hj₂.symm)
  have hdiff₂ : f j₂ ≠ g j₂ := fun h ↦ hj₁₂ (hf (hj₂.symm.trans h.symm))
  have hsub : ({j₁, j₂} : Finset (Fin k)) ⊆ (eqCols f g)ᶜ := fun x hx ↦ by
    rw [Finset.mem_compl, mem_eqCols]
    exact (Finset.mem_insert.mp hx).elim (· ▸ hj₁) (fun h ↦ Finset.mem_singleton.mp h ▸ hdiff₂)
  have h2 : 2 ≤ (eqCols f g)ᶜ.card := by
    simpa [Finset.card_pair hj₁₂] using Finset.card_le_card hsub
  have hsum := Finset.card_add_card_compl (eqCols f g)
  rw [Fintype.card_fin] at hsum; omega

private lemma image_compl_eq_compl_image {k : ℕ} {f : Fin k → Fin k}
    (hf : Function.Injective f) (A : Finset (Fin k)) :
    Aᶜ.image f = (A.image f)ᶜ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_compl, not_exists, not_and]
  refine ⟨fun ⟨x, hx, hEq⟩ x' hx' hEq' ↦ hx (hf (hEq'.trans hEq.symm) ▸ hx'), fun hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (Finite.injective_iff_bijective.mp hf).surjective y
  exact ⟨x, fun hx ↦ hy x hx rfl, rfl⟩

private lemma image_compl_eqCols_eq {k : ℕ} {f g : Fin k → Fin k}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    (eqCols f g)ᶜ.image f = (eqCols f g)ᶜ.image g := by
  rw [image_compl_eq_compl_image hf, image_compl_eq_compl_image hg]
  exact congrArg compl (Finset.image_congr fun _ hx ↦ mem_eqCols.mp (Finset.mem_coe.mp hx))

private lemma pair_eq_image_compl_eqCols {k : ℕ} {f g : Fin k → Fin k}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hcard : (eqCols f g)ᶜ.card = 2) {j : Fin k} (hj : j ∈ (eqCols f g)ᶜ) :
    ({f j, g j} : Finset (Fin k)) = (eqCols f g)ᶜ.image f := by
  have hfg_ne : f j ≠ g j := by simpa [mem_eqCols] using hj
  have hsub : ({f j, g j} : Finset (Fin k)) ⊆ (eqCols f g)ᶜ.image f := fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_image_of_mem f hj
    · rw [Finset.mem_singleton.mp hy, image_compl_eqCols_eq hf hg]
      exact Finset.mem_image_of_mem g hj
  have himg_card : ((eqCols f g)ᶜ.image f).card = 2 := by
    rw [Finset.card_image_of_injective _ hf, hcard]
  exact Finset.eq_of_subset_of_card_le hsub (by simp [Finset.card_pair hfg_ne, himg_card])

private lemma subset_or_subset_eqCols_of_card_compl_eq_two {k : ℕ} {f g h : Fin k → Fin k}
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hcard : (eqCols f g)ᶜ.card = 2)
    (hcov : ∀ j ∈ (eqCols f g)ᶜ, f j = h j ∨ g j = h j) :
    (eqCols f g)ᶜ ⊆ eqCols f h ∨ (eqCols f g)ᶜ ⊆ eqCols g h := by
  by_contra! hnot
  obtain ⟨j₁, hj₁A, hj₁fh⟩ := Finset.not_subset.mp hnot.1
  obtain ⟨j₂, hj₂A, hj₂gh⟩ := Finset.not_subset.mp hnot.2
  have hj₁gh : g j₁ = h j₁ := (hcov j₁ hj₁A).resolve_left (fun h ↦ hj₁fh (mem_eqCols.mpr h))
  have hj₂fh : f j₂ = h j₂ := (hcov j₂ hj₂A).resolve_right (fun h ↦ hj₂gh (mem_eqCols.mpr h))
  have hj₁₂ : j₁ ≠ j₂ := fun hEq ↦ by
    subst hEq
    exact (Finset.mem_compl.mp hj₁A) (mem_eqCols.mpr (hj₂fh.trans hj₁gh.symm))
  have hpair : ({f j₁, g j₁} : Finset (Fin k)) = {f j₂, g j₂} :=
    (pair_eq_image_compl_eqCols hf hg hcard hj₁A).trans
      (pair_eq_image_compl_eqCols hf hg hcard hj₂A).symm
  have hmem : f j₂ ∈ ({f j₁, g j₁} : Finset (Fin k)) := hpair.symm ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with hEq | hEq
  · exact hj₁₂ (hf hEq).symm
  · exact hj₁₂ (hh (hj₁gh.symm.trans ((Finset.mem_singleton.mp hEq).symm.trans hj₂fh)))

private def threeRowRectVal (m r j : ℕ) : ℕ :=
  if r = 0 then j
  else if r = 1 then
    if j < 3 then (if j = 0 then 2 else j - 1) else (if j + 1 < m then j + 1 else 3)
  else
    if j < 3 then (if j = 2 then 0 else j + 1) else (if j + 2 < m then j + 2 else j + 2 - (m - 3))

private def threeRowRect {m : ℕ} (hm : 6 ≤ m) (r : Fin 3) (j : Fin m) : Fin m :=
  ⟨threeRowRectVal m r.1 j.1, by have := j.2; dsimp only [threeRowRectVal]; split_ifs <;> omega⟩

private lemma isLatinRectangle_threeRowRect {m : ℕ} (hm : 6 ≤ m) :
    IsLatinRectangle (threeRowRect hm) := by
  refine ⟨fun r j₁ j₂ h ↦ Fin.ext ?_, fun j r₁ r₂ h ↦ Fin.ext ?_⟩
  · have hv := Fin.mk.inj h; have := r.2; have := j₁.2; have := j₂.2
    dsimp only [threeRowRectVal] at hv; split_ifs at hv <;> omega
  · have hv := Fin.mk.inj h; have := r₁.2; have := r₂.2; have := j.2
    dsimp only [threeRowRectVal] at hv; split_ifs at hv <;> omega

private lemma threeRowRect_lt_three_iff {m : ℕ} (hm : 6 ≤ m) (r : Fin 3) (j : Fin m) :
    (threeRowRect hm r j).1 < 3 ↔ j.1 < 3 := by
  have := r.2; have := j.2; dsimp only [threeRowRect, threeRowRectVal]; split_ifs <;> omega

end SharedHelpers

/-! ### Exact derangement representation numbers of `K_n - P_3` -/

section MinusPathThree

private lemma pathThree_adj_iff (x y : Fin 3) :
    (SimpleGraph.pathGraph 3).Adj x y ↔
      (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) ∨
        (x.1 = 1 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 1) := by
  revert x y; decide

private lemma completeGraphMinus_pathGraph_three_adj_iff {n : ℕ} {u w : Fin n} :
    (completeGraphMinus n (SimpleGraph.pathGraph 3)).Adj u w ↔
      u ≠ w ∧ ¬ ((u.1 = 0 ∧ w.1 = 1) ∨ (u.1 = 1 ∧ w.1 = 0) ∨
        (u.1 = 1 ∧ w.1 = 2) ∨ (u.1 = 2 ∧ w.1 = 1)) := by
  rw [completeGraphMinus_adj]
  refine and_congr_right fun _ ↦ ⟨fun h hbad ↦ ?_, fun h hu hw hadj ↦ h ?_⟩
  · exact h (by omega) (by omega)
      ((pathThree_adj_iff ⟨u.1, by omega⟩ ⟨w.1, by omega⟩).mpr (by simpa using hbad))
  · exact (pathThree_adj_iff ⟨u.1, hu⟩ ⟨w.1, hw⟩).mp hadj

/-- The graph `K_3 - P_3` has derangement representation number `3`. -/
theorem derangementRepNum_completeGraphMinus_three_pathGraph_three :
    derangementRepNum (completeGraphMinus 3 (SimpleGraph.pathGraph 3)) = 3 := by
  have hub := derangementRepNum_le_of_isDerangementRepresentable
    (isDerangementRepresentable_of_checks (G := completeGraphMinus 3 (SimpleGraph.pathGraph 3))
      ![![0, 1, 2], ![0, 2, 1], ![1, 2, 0]] (by omega) (by decide) (by decide) (by decide))
  let emb : (⊥ : SimpleGraph (Fin 2)) ↪g completeGraphMinus 3 (SimpleGraph.pathGraph 3) :=
    { toEmbedding := Fin.castLEEmb (by omega : 2 ≤ 3)
      map_rel_iff' := fun {i j} ↦ by revert i j; decide }
  have hbot : derangementRepNum (⊥ : SimpleGraph (Fin 2)) = 3 :=
    derangementRepNum_emptyGraph_fin (k := 2) (by omega) (by decide) (by decide)
  exact le_antisymm hub (by simpa [hbot] using derangementRepNum_le_of_embedding emb)

/-- The graph `K_4 - P_3` has derangement representation number `4`. -/
theorem derangementRepNum_completeGraphMinus_four_pathGraph_three :
    derangementRepNum (completeGraphMinus 4 (SimpleGraph.pathGraph 3)) = 4 :=
  le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_of_checks
        ![![0, 1, 2, 3], ![0, 1, 3, 2], ![3, 0, 1, 2], ![2, 3, 0, 1]]
        (by omega) (by decide) (by decide) (by decide)))
    (four_le_derangementRepNum_of_pathThree (u₀ := (0 : Fin 4)) (u₁ := 3) (u₂ := 1)
      (by decide) (by decide) (by decide) (by decide))

/-- For `n ∈ {3, 4}`, the graph `K_n - P_3` satisfies `\mathrm{drn}(K_n - P_3) = n`. -/
theorem derangementRepNum_completeGraphMinus_pathGraph_three_of_mem {n : ℕ}
    (hn : n ∈ ({3, 4} : Set ℕ)) :
    derangementRepNum (completeGraphMinus n (SimpleGraph.pathGraph 3)) = n := by
  rcases hn with rfl | rfl
  · exact derangementRepNum_completeGraphMinus_three_pathGraph_three
  · exact derangementRepNum_completeGraphMinus_four_pathGraph_three

private def p3RectVal (m r j : ℕ) : ℕ :=
  if r = 0 then j
  else if j = 0 then 1 else if j = 1 then 0 else if j + 1 < m then j + 1 else 2

private def p3Rect {m : ℕ} (hm : 4 ≤ m) (r : Fin 2) (j : Fin m) : Fin m :=
  ⟨p3RectVal m r.1 j.1, by have := j.2; dsimp only [p3RectVal]; split_ifs <;> omega⟩

private lemma isLatinRectangle_p3Rect {m : ℕ} (hm : 4 ≤ m) :
    IsLatinRectangle (p3Rect hm) := by
  refine ⟨fun r j₁ j₂ h ↦ Fin.ext ?_, fun j r₁ r₂ h ↦ Fin.ext ?_⟩
  · have hv := Fin.mk.inj h; have := j₁.2; have := j₂.2
    dsimp only [p3RectVal] at hv; split_ifs at hv <;> omega
  · have hv := Fin.mk.inj h; have := r₁.2; have := r₂.2; have := j.2
    dsimp only [p3RectVal] at hv; split_ifs at hv <;> omega

/-- For every `n ≥ 5`, the graph `K_n - P_3` admits a derangement `(n - 1)`-representation. -/
theorem isDerangementRepresentable_completeGraphMinus_pathGraph_three {n : ℕ} (hn : 5 ≤ n) :
    IsDerangementRepresentable (completeGraphMinus n (SimpleGraph.pathGraph 3)) (n - 1) := by
  set m := n - 1
  have hm : 4 ≤ m := by omega
  let emb := Fin.castLEEmb (by omega : 2 ≤ m)
  obtain ⟨L, hL⟩ := (isLatinRectangle_p3Rect hm).exists_latinSquare_comp_embedding emb
  let src₀ (x : ℕ) : ℕ := if x < 2 then 0 else x - 1
  let src₁ (x : ℕ) : ℕ := if x = 0 then 0 else if x < 3 then 1 else x - 1
  refine isDerangementRepresentable_of_two_val L 2 (by omega) (by omega) src₀ src₁
    (fun x hx ↦ by dsimp only [src₀]; split_ifs <;> omega)
    (fun x hx ↦ by dsimp only [src₁]; split_ifs <;> omega) ?_ ?_ ?_
  · intro v h0 h1 hdiff
    have hv1 : v.1 = 1 := by dsimp only [src₀, src₁] at hdiff; split_ifs at hdiff <;> omega
    have heq0 : (⟨src₀ v.1, h0⟩ : Fin m) = emb 0 := Fin.ext (by simp [src₀, hv1, emb])
    have heq1 : (⟨src₁ v.1, h1⟩ : Fin m) = emb 1 := Fin.ext (by simp [src₁, hv1, emb])
    rw [heq0, heq1]
    refine injective_of_splice L (fun j ↦ j.1 < 2) (fun x ↦ x.1 < 2) (emb 0) (emb 1)
      (fun j hj ↦ by rw [hL 0 j]; exact hj) (fun j hj ↦ ?_)
    rw [hL 1 j]; have := j.2; dsimp only [p3Rect, p3RectVal]; split_ifs <;> omega
  · intro v u h₀ h₁; dsimp only [src₀, src₁] at h₀ h₁; split_ifs at h₀ h₁ <;> omega
  · intro v u
    rw [completeGraphMinus_pathGraph_three_adj_iff, ne_eq, Fin.ext_iff]
    dsimp only [src₀, src₁]; split_ifs <;> omega

/-- For every `n ≥ 5`, the graph `K_n - P_3` satisfies `\mathrm{drn}(K_n - P_3) = n - 1`. -/
theorem derangementRepNum_completeGraphMinus_pathGraph_three_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    derangementRepNum (completeGraphMinus n (SimpleGraph.pathGraph 3)) = n - 1 := by
  have hub := derangementRepNum_le_of_isDerangementRepresentable
    (isDerangementRepresentable_completeGraphMinus_pathGraph_three hn)
  let fVal (x : ℕ) : ℕ := if x = 0 then 0 else x + 1
  have hf1 (x : ℕ) : fVal x ≠ 1 := by dsimp only [fVal]; split_ifs <;> omega
  let f : Fin (n - 1) ↪ Fin n :=
    ⟨fun i ↦ ⟨fVal i.1, by have := i.2; dsimp only [fVal]; split_ifs <;> omega⟩,
      fun i₁ i₂ h ↦ by
        have hv := Fin.mk.inj h
        dsimp only [fVal] at hv; split_ifs at hv <;> exact Fin.ext (by omega)⟩
  let emb : (⊤ : SimpleGraph (Fin (n - 1))) ↪g completeGraphMinus n (SimpleGraph.pathGraph 3) :=
    { toEmbedding := f
      map_rel_iff' := fun {i j} ↦ by
        rw [completeGraphMinus_pathGraph_three_adj_iff, SimpleGraph.top_adj, f.injective.ne_iff]
        refine ⟨And.left, fun hne ↦ ⟨hne, fun hbad ↦ ?_⟩⟩
        rcases hbad with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> exact hf1 _ h }
  exact le_antisymm hub
    (by simpa [derangementRepNum_top, Nat.card_fin] using derangementRepNum_le_of_embedding emb)

end MinusPathThree

/-! ### Exact derangement representation numbers of `K_n - 2K_2` -/

section MinusTwoK2

private lemma twoK2_adj_iff (x y : Fin 4) :
    (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))).Adj x y ↔
      (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) ∨
        (x.1 = 2 ∧ y.1 = 3) ∨ (x.1 = 3 ∧ y.1 = 2) := by
  revert x y; decide

private lemma completeGraphMinus_twoK2_adj_iff {n : ℕ} {u w : Fin n} :
    (completeGraphMinus n
      (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))).Adj u w ↔
      u ≠ w ∧ ¬ ((u.1 = 0 ∧ w.1 = 1) ∨ (u.1 = 1 ∧ w.1 = 0) ∨
        (u.1 = 2 ∧ w.1 = 3) ∨ (u.1 = 3 ∧ w.1 = 2)) := by
  rw [completeGraphMinus_adj]
  refine and_congr_right fun _ ↦ ⟨fun h hbad ↦ ?_, fun h hu hw hadj ↦ h ?_⟩
  · exact h (by omega) (by omega)
      ((twoK2_adj_iff ⟨u.1, by omega⟩ ⟨w.1, by omega⟩).mpr (by simpa using hbad))
  · exact (twoK2_adj_iff ⟨u.1, hu⟩ ⟨w.1, hw⟩).mp hadj

/-- The graph `K_4 - 2K_2` has derangement representation number `4`. -/
theorem derangementRepNum_completeGraphMinus_four_twoK2 :
    derangementRepNum
      (completeGraphMinus 4
        (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))) = 4 :=
  le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_of_checks
        ![![0, 1, 2, 3], ![0, 1, 3, 2], ![2, 3, 0, 1], ![3, 2, 0, 1]]
        (by omega) (by decide) (by decide) (by decide)))
    (four_le_derangementRepNum_of_pathThree (u₀ := (0 : Fin 4)) (u₁ := 2) (u₂ := 1)
      (by decide) (by decide) (by decide) (by decide))

/-- The graph `K_5 - 2K_2` admits no derangement `4`-representation. -/
theorem not_isDerangementRepresentable_completeGraphMinus_five_twoK2_four :
    ¬ IsDerangementRepresentable
      (completeGraphMinus 5
        (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))) 4 := by
  rw [isDerangementRepresentable_iff_exists_isDerangementMatrix]
  rintro ⟨M, hM⟩
  set G := completeGraphMinus 5
    (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))
  set A := eqCols (M 0) (M 1)
  set B := eqCols (M 2) (M 3)
  have hcov : ∀ j : Fin 4, j ∈ A ∪ B := fun j ↦ by
    obtain ⟨v, u, hlt, hnot, hEq⟩ := exists_lt_not_adj_col_eq hM (by omega) j
    have hpair : (v = 0 ∧ u = 1) ∨ (v = 2 ∧ u = 3) := by
      clear hEq; revert v u hlt hnot; decide
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_union_left _ (mem_eqCols.mpr hEq)
    · exact Finset.mem_union_right _ (mem_eqCols.mpr hEq)
  have hA_le : A.card + 2 ≤ 4 := card_eqCols_le_sub_two (hM.row_injective 0) (hM.row_injective 1)
    (hM.injective.ne (by decide))
  have hB_le : B.card + 2 ≤ 4 := card_eqCols_le_sub_two (hM.row_injective 2) (hM.row_injective 3)
    (hM.injective.ne (by decide))
  have hsum_inter := Finset.card_union_add_card_inter A B
  rw [Finset.eq_univ_iff_forall.mpr hcov, Finset.card_univ, Fintype.card_fin] at hsum_inter
  have hA_card : A.card = 2 := by omega
  have hB_card : B.card = 2 := by omega
  have hdisj : Disjoint A B :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  have hB_eq_compl : B = Aᶜ := Finset.eq_of_subset_of_card_le
    (fun _ hj ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj.symm hj))
    (by have hc := Finset.card_add_card_compl A; rw [Fintype.card_fin] at hc; omega)
  have hA_eq_compl : A = Bᶜ := by rw [hB_eq_compl, compl_compl]
  have hAc_card : Aᶜ.card = 2 := hB_eq_compl ▸ hB_card
  have hBc_card : Bᶜ.card = 2 := hA_eq_compl ▸ hA_card
  set S : Finset (Fin 4) := Aᶜ.image (M 0)
  have hSc_card : Sᶜ.card = 2 := by
    have hc := Finset.card_add_card_compl S
    rw [Finset.card_image_of_injective _ (hM.row_injective 0), hAc_card, Fintype.card_fin] at hc
    omega
  have hpair01 : ∀ j ∈ B, ({M 0 j, M 1 j} : Finset (Fin 4)) = S := fun j hj ↦
    pair_eq_image_compl_eqCols (hM.row_injective 0) (hM.row_injective 1) hAc_card
      (hB_eq_compl ▸ hj)
  have hM2_B_eq : B.image (M 2) = Sᶜ := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
      (by rw [Finset.card_image_of_injective _ (hM.row_injective 2), hB_card, hSc_card])
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_compl, ← hpair01 j hjB, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hM.adj_iff.mp (by decide : G.Adj 2 0)) j, (hM.adj_iff.mp (by decide : G.Adj 2 1)) j⟩
  have hM2_Bc_eq : Bᶜ.image (M 2) = S := by
    rw [image_compl_eq_compl_image (hM.row_injective 2), hM2_B_eq, compl_compl]
  have hpair23 : ∀ j ∈ A, ({M 2 j, M 3 j} : Finset (Fin 4)) = S := fun j hj ↦
    hM2_Bc_eq ▸ pair_eq_image_compl_eqCols (hM.row_injective 2) (hM.row_injective 3) hBc_card
      (hA_eq_compl ▸ hj)
  have hM4_sub : Finset.univ.image (M 4) ⊆ Sᶜ := fun y hy ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp (hcov j) with hjA | hjB
    · rw [Finset.mem_compl, ← hpair23 j hjA, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hM.adj_iff.mp (by decide : G.Adj 4 2)) j, (hM.adj_iff.mp (by decide : G.Adj 4 3)) j⟩
    · rw [Finset.mem_compl, ← hpair01 j hjB, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hM.adj_iff.mp (by decide : G.Adj 4 0)) j, (hM.adj_iff.mp (by decide : G.Adj 4 1)) j⟩
  have hcard4 := Finset.card_le_card hM4_sub
  rw [Finset.card_image_of_injective _ (hM.row_injective 4), Finset.card_univ,
    Fintype.card_fin, hSc_card] at hcard4
  omega

/-- The graph `K_5 - 2K_2` has derangement representation number `5`. -/
theorem derangementRepNum_completeGraphMinus_five_twoK2 :
    derangementRepNum
      (completeGraphMinus 5
        (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))) = 5 := by
  set H := disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))
  have hub := derangementRepNum_le_of_isDerangementRepresentable
    (isDerangementRepresentable_of_checks (G := completeGraphMinus 5 H)
      ![![4, 1, 2, 3, 0], ![0, 1, 3, 4, 2], ![2, 4, 0, 1, 3], ![2, 3, 4, 0, 1], ![3, 0, 1, 2, 4]]
      (by omega) (by decide) (by decide) (by decide))
  have hge4 := derangementRepNum_completeGraphMinus_four_twoK2 ▸
    derangementRepNum_completeGraphMinus_mono (by omega : 4 ≤ 5) H
  have hne4 : derangementRepNum (completeGraphMinus 5 H) ≠ 4 :=
    fun hEq ↦ not_isDerangementRepresentable_completeGraphMinus_five_twoK2_four
      (hEq ▸ isDerangementRepresentable_derangementRepNum _)
  omega

private lemma twoK2_six_five_aux {f₀ f₁ f₂ f₃ f₄ f₅ : Fin 5 → Fin 5}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) (hf₃ : Function.Injective f₃)
    (hf₄ : Function.Injective f₄) (hf₅ : Function.Injective f₅)
    (hne₀₁ : f₀ ≠ f₁) (hne₂₃ : f₂ ≠ f₃)
    (hd₀₂ : ∀ j, f₀ j ≠ f₂ j) (hd₁₂ : ∀ j, f₁ j ≠ f₂ j)
    (hd₄ : ∀ j, f₀ j ≠ f₄ j ∧ f₁ j ≠ f₄ j ∧ f₂ j ≠ f₄ j ∧ f₃ j ≠ f₄ j)
    (hd₅ : ∀ j, f₀ j ≠ f₅ j ∧ f₁ j ≠ f₅ j ∧ f₂ j ≠ f₅ j ∧ f₃ j ≠ f₅ j)
    (hd₄₅ : ∀ j, f₄ j ≠ f₅ j)
    (hcov : ∀ j : Fin 5, j ∈ eqCols f₀ f₁ ∪ eqCols f₂ f₃)
    (hle : (eqCols f₀ f₁).card ≤ (eqCols f₂ f₃).card) :
    False := by
  set A := eqCols f₀ f₁
  set B := eqCols f₂ f₃
  have hA_le : A.card + 2 ≤ 5 := card_eqCols_le_sub_two hf₀ hf₁ hne₀₁
  have hB_le : B.card + 2 ≤ 5 := card_eqCols_le_sub_two hf₂ hf₃ hne₂₃
  have hsum_inter := Finset.card_union_add_card_inter A B
  rw [Finset.eq_univ_iff_forall.mpr hcov, Finset.card_univ, Fintype.card_fin] at hsum_inter
  have hB_card : B.card = 3 := by omega
  have hAc_sub_B : Aᶜ ⊆ B := fun j hj ↦
    (Finset.mem_union.mp (hcov j)).resolve_left (Finset.mem_compl.mp hj)
  have hBc_card : Bᶜ.card = 2 := by
    have hc := Finset.card_add_card_compl B; rw [Fintype.card_fin] at hc; omega
  set S : Finset (Fin 5) := Aᶜ.image f₀
  set T : Finset (Fin 5) := B.image f₂
  have hT_card : T.card = 3 := by rw [Finset.card_image_of_injective _ hf₂, hB_card]
  have hS_eq_img₁ : S = Aᶜ.image f₁ := image_compl_eqCols_eq hf₀ hf₁
  have hS_diff_T : (S \ T).Nonempty := by
    by_contra hEmpty
    have hST : S ⊆ T :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
    have hAc_cases : Aᶜ.card = 2 ∨ Aᶜ.card = 3 := by
      have hc := Finset.card_add_card_compl A; rw [Fintype.card_fin] at hc; omega
    rcases hAc_cases with hAc2 | hAc3
    · have hS_card : S.card = 2 := by rw [Finset.card_image_of_injective _ hf₀, hAc2]
      have hS_sub_diff : S ⊆ (B \ Aᶜ).image f₂ := fun y hy ↦ by
        obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp (hST hy)
        refine Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hjB, fun hjAc ↦ ?_⟩, rfl⟩
        have hpair : ({f₀ j, f₁ j} : Finset (Fin 5)) = S :=
          pair_eq_image_compl_eqCols hf₀ hf₁ hAc2 hjAc
        rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hy
        exact hy.elim (fun h ↦ hd₀₂ j h.symm) (fun h ↦ hd₁₂ j h.symm)
      have hcard_diff : (B \ Aᶜ).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAc_sub_B, hB_card, hAc2]
      have hle1 :=
        (Finset.card_le_card hS_sub_diff).trans (Finset.card_image_le.trans_eq hcard_diff)
      omega
    · have hAc_eq_B : Aᶜ = B := Finset.eq_of_subset_of_card_le hAc_sub_B (by omega)
      have hS_card : S.card = 3 := by rw [Finset.card_image_of_injective _ hf₀, hAc3]
      have hS_eq_T : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
      have hf4_sub : B.image f₄ ⊆ Sᶜ := fun y hy ↦ by
        obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hy
        have hjAc : j ∈ Aᶜ := hAc_eq_B ▸ hjB
        have h01_ne : f₀ j ≠ f₁ j := fun h ↦ (Finset.mem_compl.mp hjAc) (mem_eqCols.mpr h)
        have htriple_sub : ({f₀ j, f₁ j, f₂ j} : Finset (Fin 5)) ⊆ S := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_image_of_mem f₀ hjAc
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · rw [hS_eq_img₁]; exact Finset.mem_image_of_mem f₁ hjAc
            · rw [Finset.mem_singleton.mp hz, hS_eq_T]; exact Finset.mem_image_of_mem f₂ hjB
        have htriple_card : ({f₀ j, f₁ j, f₂ j} : Finset (Fin 5)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (hd₁₂ j)]; simp [h01_ne, hd₀₂ j]
        have htriple_eq := Finset.eq_of_subset_of_card_le htriple_sub (by omega)
        rw [Finset.mem_compl, ← htriple_eq]
        simp [(hd₄ j).1.symm, (hd₄ j).2.1.symm, (hd₄ j).2.2.1.symm]
      have hSc_card : Sᶜ.card = 2 := by
        have hc := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hc; omega
      have hle2 := Finset.card_le_card hf4_sub
      rw [Finset.card_image_of_injective _ hf₄, hB_card, hSc_card] at hle2
      omega
  obtain ⟨x, hxDiff⟩ := hS_diff_T
  obtain ⟨hxS, hxNotT⟩ := Finset.mem_sdiff.mp hxDiff
  obtain ⟨c₀, hc₀Ac, hc₀Eq⟩ := Finset.mem_image.mp hxS
  obtain ⟨c₁, hc₁Ac, hc₁Eq⟩ := Finset.mem_image.mp (hS_eq_img₁ ▸ hxS)
  have hc₀₁ : c₀ ≠ c₁ := fun hEq ↦
    (Finset.mem_compl.mp hc₀Ac) (mem_eqCols.mpr (hc₀Eq.trans (hEq ▸ hc₁Eq).symm))
  obtain ⟨j₄, hj₄⟩ := (Finite.injective_iff_bijective.mp hf₄).surjective x
  obtain ⟨j₅, hj₅⟩ := (Finite.injective_iff_bijective.mp hf₅).surjective x
  have hj₄₅ : j₄ ≠ j₅ := fun hEq ↦ hd₄₅ j₄ (hj₄.trans (hEq ▸ hj₅).symm)
  have hmem_rem : ∀ {k : Fin 5} {fk : Fin 5 → Fin 5}, fk k = x →
      (∀ j, f₀ j ≠ fk j ∧ f₁ j ≠ fk j ∧ f₂ j ≠ fk j ∧ f₃ j ≠ fk j) →
      k ∈ (B.erase c₀).erase c₁ := fun {k fk} hfk hd ↦ by
    have hkB : k ∈ B := by
      by_contra hkNotB
      have hpair := pair_eq_image_compl_eqCols hf₂ hf₃ hBc_card (Finset.mem_compl.mpr hkNotB)
      rw [image_compl_eq_compl_image hf₂] at hpair
      have hxTc : x ∈ ({f₂ k, f₃ k} : Finset (Fin 5)) :=
        hpair.symm ▸ Finset.mem_compl.mpr hxNotT
      exact (Finset.mem_insert.mp hxTc).elim (fun h ↦ (hd k).2.2.1 (h.symm.trans hfk.symm))
        (fun h ↦ (hd k).2.2.2 ((Finset.mem_singleton.mp h).symm.trans hfk.symm))
    exact Finset.mem_erase.mpr ⟨fun h ↦ (hd k).2.1 ((h ▸ hc₁Eq).trans hfk.symm),
      Finset.mem_erase.mpr ⟨fun h ↦ (hd k).1 ((h ▸ hc₀Eq).trans hfk.symm), hkB⟩⟩
  have hsub_rem : ({j₄, j₅} : Finset (Fin 5)) ⊆ (B.erase c₀).erase c₁ := fun k hk ↦
    (Finset.mem_insert.mp hk).elim (· ▸ hmem_rem hj₄ hd₄)
      (fun h ↦ Finset.mem_singleton.mp h ▸ hmem_rem hj₅ hd₅)
  have hc₁_mem : c₁ ∈ B.erase c₀ := Finset.mem_erase.mpr ⟨hc₀₁.symm, hAc_sub_B hc₁Ac⟩
  have hrem_card : ((B.erase c₀).erase c₁).card = 1 := by
    rw [Finset.card_erase_of_mem hc₁_mem, Finset.card_erase_of_mem (hAc_sub_B hc₀Ac), hB_card]
  have hle_rem := Finset.card_le_card hsub_rem
  rw [Finset.card_pair hj₄₅, hrem_card] at hle_rem; omega

/-- The graph `K_6 - 2K_2` admits no derangement `5`-representation. -/
theorem not_isDerangementRepresentable_completeGraphMinus_six_twoK2_five :
    ¬ IsDerangementRepresentable
      (completeGraphMinus 6
        (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))) 5 := by
  rw [isDerangementRepresentable_iff_exists_isDerangementMatrix]
  rintro ⟨M, hM⟩
  set G := completeGraphMinus 6
    (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))
  have hcov : ∀ j : Fin 5, j ∈ eqCols (M 0) (M 1) ∪ eqCols (M 2) (M 3) := fun j ↦ by
    obtain ⟨v, u, hlt, hnot, hEq⟩ := exists_lt_not_adj_col_eq hM (by omega) j
    have hpair : (v = 0 ∧ u = 1) ∨ (v = 2 ∧ u = 3) := by
      clear hEq; revert v u hlt hnot; decide
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_union_left _ (mem_eqCols.mpr hEq)
    · exact Finset.mem_union_right _ (mem_eqCols.mpr hEq)
  have hd : ∀ a b : Fin 6, G.Adj a b → ∀ j, M a j ≠ M b j := fun _ _ h ↦ hM.adj_iff.mp h
  rcases le_total (eqCols (M 0) (M 1)).card (eqCols (M 2) (M 3)).card with hle | hle
  · exact twoK2_six_five_aux
      (hM.row_injective 0) (hM.row_injective 1) (hM.row_injective 2)
      (hM.row_injective 3) (hM.row_injective 4) (hM.row_injective 5)
      (hM.injective.ne (by decide)) (hM.injective.ne (by decide))
      (hd 0 2 (by decide)) (hd 1 2 (by decide))
      (fun j ↦ ⟨hd 0 4 (by decide) j, hd 1 4 (by decide) j,
        hd 2 4 (by decide) j, hd 3 4 (by decide) j⟩)
      (fun j ↦ ⟨hd 0 5 (by decide) j, hd 1 5 (by decide) j,
        hd 2 5 (by decide) j, hd 3 5 (by decide) j⟩)
      (hd 4 5 (by decide)) hcov hle
  · exact twoK2_six_five_aux
      (hM.row_injective 2) (hM.row_injective 3) (hM.row_injective 0)
      (hM.row_injective 1) (hM.row_injective 4) (hM.row_injective 5)
      (hM.injective.ne (by decide)) (hM.injective.ne (by decide))
      (hd 2 0 (by decide)) (hd 3 0 (by decide))
      (fun j ↦ ⟨hd 2 4 (by decide) j, hd 3 4 (by decide) j,
        hd 0 4 (by decide) j, hd 1 4 (by decide) j⟩)
      (fun j ↦ ⟨hd 2 5 (by decide) j, hd 3 5 (by decide) j,
        hd 0 5 (by decide) j, hd 1 5 (by decide) j⟩)
      (hd 4 5 (by decide))
      (fun j ↦ Finset.mem_union.mpr ((Finset.mem_union.mp (hcov j)).symm)) hle

/-- The graph `K_6 - 2K_2` has derangement representation number `6`. -/
theorem derangementRepNum_completeGraphMinus_six_twoK2 :
    derangementRepNum
      (completeGraphMinus 6
        (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))) = 6 := by
  set H := disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))
  have hub := derangementRepNum_le_of_isDerangementRepresentable
    (isDerangementRepresentable_of_checks (G := completeGraphMinus 6 H)
      ![![1, 5, 3, 0, 2, 4], ![1, 0, 3, 2, 5, 4], ![2, 3, 4, 5, 0, 1],
        ![2, 4, 0, 5, 3, 1], ![0, 1, 2, 3, 4, 5], ![3, 2, 5, 4, 1, 0]]
      (by omega) (by decide) (by decide) (by decide))
  have hge5 := derangementRepNum_completeGraphMinus_five_twoK2 ▸
    derangementRepNum_completeGraphMinus_mono (by omega : 5 ≤ 6) H
  have hne5 : derangementRepNum (completeGraphMinus 6 H) ≠ 5 :=
    fun hEq ↦ not_isDerangementRepresentable_completeGraphMinus_six_twoK2_five
      (hEq ▸ isDerangementRepresentable_derangementRepNum _)
  omega

/-- For `n ∈ {4, 5, 6}`, the graph `K_n - 2K_2` satisfies `\mathrm{drn}(K_n - 2K_2) = n`. -/
theorem derangementRepNum_completeGraphMinus_twoK2_of_mem {n : ℕ}
    (hn : n ∈ ({4, 5, 6} : Set ℕ)) :
    derangementRepNum
      (completeGraphMinus n
        (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))) = n := by
  rcases hn with rfl | rfl | rfl
  · exact derangementRepNum_completeGraphMinus_four_twoK2
  · exact derangementRepNum_completeGraphMinus_five_twoK2
  · exact derangementRepNum_completeGraphMinus_six_twoK2

/-- For every `n ≥ 7`, the graph `K_n - 2K_2` admits a derangement `(n - 1)`-representation. -/
theorem isDerangementRepresentable_completeGraphMinus_twoK2_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    IsDerangementRepresentable
      (completeGraphMinus n
        (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))) (n - 1) := by
  set m := n - 1
  have hm : 6 ≤ m := by omega
  let emb := Fin.castLEEmb (by omega : 3 ≤ m)
  obtain ⟨L, hL⟩ := (isLatinRectangle_threeRowRect hm).exists_latinSquare_comp_embedding emb
  have hL_lt : ∀ r : Fin 3, ∀ j : Fin m, (L (emb r) j).1 < 3 ↔ j.1 < 3 := fun r j ↦ by
    rw [hL r j]; exact threeRowRect_lt_three_iff hm r j
  let src₀ (x : ℕ) : ℕ := if x < 2 then 0 else if x = 2 then 2 else if x = 3 then 1 else x - 1
  let src₁ (x : ℕ) : ℕ := if x = 0 then 0 else if x = 1 then 1 else if x < 4 then 2 else x - 1
  refine isDerangementRepresentable_of_two_val L 3 (by omega) (by omega) src₀ src₁
    (fun x hx ↦ by dsimp only [src₀]; split_ifs <;> omega)
    (fun x hx ↦ by dsimp only [src₁]; split_ifs <;> omega) ?_ ?_ ?_
  · intro v h0 h1 hdiff
    have hv13 : v.1 = 1 ∨ v.1 = 3 := by
      dsimp only [src₀, src₁] at hdiff; split_ifs at hdiff <;> omega
    rcases hv13 with hv1 | hv3
    · have heq0 : (⟨src₀ v.1, h0⟩ : Fin m) = emb 0 := Fin.ext (by simp [src₀, hv1, emb])
      have heq1 : (⟨src₁ v.1, h1⟩ : Fin m) = emb 1 := Fin.ext (by simp [src₁, hv1, emb])
      rw [heq0, heq1]
      exact injective_of_splice L (fun j ↦ j.1 < 3) (fun x ↦ x.1 < 3) (emb 0) (emb 1)
        (fun j hj ↦ (hL_lt 0 j).mpr hj) (fun j hj ↦ mt (hL_lt 1 j).mp hj)
    · have heq0 : (⟨src₀ v.1, h0⟩ : Fin m) = emb 1 := Fin.ext (by simp [src₀, hv3, emb])
      have heq1 : (⟨src₁ v.1, h1⟩ : Fin m) = emb 2 := Fin.ext (by simp [src₁, hv3, emb])
      rw [heq0, heq1]
      exact injective_of_splice L (fun j ↦ j.1 < 3) (fun x ↦ x.1 < 3) (emb 1) (emb 2)
        (fun j hj ↦ (hL_lt 1 j).mpr hj) (fun j hj ↦ mt (hL_lt 2 j).mp hj)
  · intro v u h₀ h₁; dsimp only [src₀, src₁] at h₀ h₁; split_ifs at h₀ h₁ <;> omega
  · intro v u
    rw [completeGraphMinus_twoK2_adj_iff, ne_eq, Fin.ext_iff]
    dsimp only [src₀, src₁]; split_ifs <;> omega

/-- For every `n ≥ 7`, the graph `K_n - 2K_2` satisfies `\mathrm{drn}(K_n - 2K_2) = n - 1`. -/
theorem derangementRepNum_completeGraphMinus_twoK2_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    derangementRepNum
      (completeGraphMinus n
        (disjointUnionFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))) = n - 1 := by
  let fVal (x : ℕ) : ℕ := if x < 3 then x else x + 1
  refine le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_completeGraphMinus_twoK2_of_seven_le hn))
    (pred_le_derangementRepNum_of_k2_embedding (by omega) fVal
      (fun x hx ↦ by dsimp only [fVal]; split_ifs <;> omega)
      (fun x _ y _ h ↦ by dsimp only [fVal] at h; split_ifs at h <;> omega)
      fun i j hne ↦ ?_)
  have : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  refine ⟨fun h ⟨hi, hj⟩ ↦ h (by dsimp only [fVal]; split_ifs <;> omega)
    (by dsimp only [fVal]; split_ifs <;> omega)
    ((twoK2_adj_iff _ _).mpr (by simp only []; dsimp only [fVal]; split_ifs <;> omega)),
    fun hnot hu hw hadj ↦ hnot ?_⟩
  have hbad := (twoK2_adj_iff _ _).mp hadj
  revert hbad; dsimp only [fVal]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> (split_ifs at h1 h2 <;> omega)

end MinusTwoK2

/-! ### Exact derangement representation numbers of `K_n - K_3` -/

section MinusK3

private lemma completeGraphMinus_top_three_adj_iff {n : ℕ} {u w : Fin n} :
    (completeGraphMinus n (⊤ : SimpleGraph (Fin 3))).Adj u w ↔
      u ≠ w ∧ ¬ (u.1 < 3 ∧ w.1 < 3) := by
  rw [completeGraphMinus_adj]
  refine and_congr_right fun hne ↦ ⟨fun h ⟨hu, hw⟩ ↦ ?_, fun h hu hw _ ↦ h ⟨hu, hw⟩⟩
  exact h hu hw (fun hEq ↦ hne (Fin.ext (Fin.mk.inj hEq)))

/-- The graph `K_4 - K_3` has derangement representation number `4`. -/
theorem derangementRepNum_completeGraphMinus_four_top_three :
    derangementRepNum (completeGraphMinus 4 (⊤ : SimpleGraph (Fin 3))) = 4 :=
  le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_of_checks
        ![![0, 3, 1, 2], ![0, 3, 2, 1], ![0, 1, 2, 3], ![1, 2, 3, 0]]
        (by omega) (by decide) (by decide) (by decide)))
    (four_le_derangementRepNum_of_pathThree (u₀ := (0 : Fin 4)) (u₁ := 3) (u₂ := 1)
      (by decide) (by decide) (by decide) (by decide))

private lemma k5MinusK3_aux {f g h : Fin 4 → Fin 4}
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hne_fh : f ≠ h) (hne_gh : g ≠ h)
    (hfh_ne : (eqCols f h).Nonempty) (hgh_ne : (eqCols g h).Nonempty)
    (hcov : ∀ j : Fin 4, f j = g j ∨ f j = h j ∨ g j = h j)
    (hcard : (eqCols f g).card = 2) :
    False := by
  set A := eqCols f g
  have hAc_card : Aᶜ.card = 2 := by
    have hc := Finset.card_add_card_compl A; rw [Fintype.card_fin] at hc; omega
  have hAc_cov : ∀ j ∈ Aᶜ, f j = h j ∨ g j = h j := fun j hj ↦
    (hcov j).resolve_left (fun hEq ↦ (Finset.mem_compl.mp hj) (mem_eqCols.mpr hEq))
  rcases subset_or_subset_eqCols_of_card_compl_eq_two hf hg hh hAc_card hAc_cov with hsub | hsub
  · have hfh_le := card_eqCols_le_sub_two hf hh hne_fh
    have hfh_eq : eqCols f h = Aᶜ :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hAc_card]; omega)).symm
    obtain ⟨j, hj⟩ := hgh_ne
    have hgh_j : g j = h j := mem_eqCols.mp hj
    by_cases hjA : j ∈ A
    · exact (Finset.mem_compl.mp (hfh_eq ▸ mem_eqCols.mpr ((mem_eqCols.mp hjA).trans hgh_j))) hjA
    · have hfh_j := mem_eqCols.mp (hsub (Finset.mem_compl.mpr hjA))
      exact hjA (mem_eqCols.mpr (hfh_j.trans hgh_j.symm))
  · have hgh_le := card_eqCols_le_sub_two hg hh hne_gh
    have hgh_eq : eqCols g h = Aᶜ :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hAc_card]; omega)).symm
    obtain ⟨j, hj⟩ := hfh_ne
    have hfh_j : f j = h j := mem_eqCols.mp hj
    by_cases hjA : j ∈ A
    · exact (Finset.mem_compl.mp
        (hgh_eq ▸ mem_eqCols.mpr ((mem_eqCols.mp hjA).symm.trans hfh_j))) hjA
    · have hgh_j := mem_eqCols.mp (hsub (Finset.mem_compl.mpr hjA))
      exact hjA (mem_eqCols.mpr (hfh_j.trans hgh_j.symm))

private lemma kMinusK3_sum_ge {k : ℕ} {f g h : Fin k → Fin k}
    (hcov : ∀ j : Fin k, f j = g j ∨ f j = h j ∨ g j = h j) :
    k ≤ (eqCols f g).card + (eqCols f h).card + (eqCols g h).card := by
  have huniv : eqCols f g ∪ eqCols f h ∪ eqCols g h = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun j ↦ by
      simp only [Finset.mem_union, mem_eqCols]; have := hcov j; tauto
  calc
    k = (eqCols f g ∪ eqCols f h ∪ eqCols g h).card := by rw [huniv]; simp
    _ ≤ (eqCols f g ∪ eqCols f h).card + (eqCols g h).card := Finset.card_union_le _ _
    _ ≤ (eqCols f g).card + (eqCols f h).card + (eqCols g h).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- The graph `K_5 - K_3` admits no derangement `4`-representation. -/
theorem not_isDerangementRepresentable_completeGraphMinus_five_top_three_four :
    ¬ IsDerangementRepresentable (completeGraphMinus 5 (⊤ : SimpleGraph (Fin 3))) 4 := by
  rw [isDerangementRepresentable_iff_exists_isDerangementMatrix]
  rintro ⟨M, hM⟩
  set G := completeGraphMinus 5 (⊤ : SimpleGraph (Fin 3))
  have hcov_or : ∀ j : Fin 4, M 0 j = M 1 j ∨ M 0 j = M 2 j ∨ M 1 j = M 2 j := fun j ↦ by
    obtain ⟨v, u, hlt, hnot, hEq⟩ := exists_lt_not_adj_col_eq hM (by omega) j
    have hpair : (v = 0 ∧ u = 1) ∨ (v = 0 ∧ u = 2) ∨ (v = 1 ∧ u = 2) := by
      clear hEq; revert v u hlt hnot; decide
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hne (a b : Fin 5) (hab : ¬ G.Adj a b) : (eqCols (M a) (M b)).Nonempty :=
    let ⟨j, hj⟩ := hM.not_adj_iff.mp hab; ⟨j, mem_eqCols.mpr hj⟩
  have h01_le := card_eqCols_le_sub_two (hM.row_injective 0) (hM.row_injective 1)
    (hM.injective.ne (by decide))
  have h02_le := card_eqCols_le_sub_two (hM.row_injective 0) (hM.row_injective 2)
    (hM.injective.ne (by decide))
  have h12_le := card_eqCols_le_sub_two (hM.row_injective 1) (hM.row_injective 2)
    (hM.injective.ne (by decide))
  have hsum := kMinusK3_sum_ge hcov_or
  rcases (by omega : (eqCols (M 0) (M 1)).card = 2 ∨ (eqCols (M 0) (M 2)).card = 2 ∨
      (eqCols (M 1) (M 2)).card = 2) with hc | hc | hc
  · exact k5MinusK3_aux (hM.row_injective 0) (hM.row_injective 1) (hM.row_injective 2)
      (hM.injective.ne (by decide)) (hM.injective.ne (by decide))
      (hne 0 2 (by decide)) (hne 1 2 (by decide)) hcov_or hc
  · exact k5MinusK3_aux (hM.row_injective 0) (hM.row_injective 2) (hM.row_injective 1)
      (hM.injective.ne (by decide)) (hM.injective.ne (by decide)) (hne 0 1 (by decide))
      (eqCols_symm (M 1) (M 2) ▸ hne 1 2 (by decide)) (fun j ↦ by have := hcov_or j; grind) hc
  · exact k5MinusK3_aux (hM.row_injective 1) (hM.row_injective 2) (hM.row_injective 0)
      (hM.injective.ne (by decide)) (hM.injective.ne (by decide))
      (eqCols_symm (M 0) (M 1) ▸ hne 0 1 (by decide))
      (eqCols_symm (M 0) (M 2) ▸ hne 0 2 (by decide)) (fun j ↦ by have := hcov_or j; grind) hc

/-- The graph `K_5 - K_3` has derangement representation number `5`. -/
theorem derangementRepNum_completeGraphMinus_five_top_three :
    derangementRepNum (completeGraphMinus 5 (⊤ : SimpleGraph (Fin 3))) = 5 := by
  have hub := derangementRepNum_le_of_isDerangementRepresentable
    (isDerangementRepresentable_of_checks (G := completeGraphMinus 5 (⊤ : SimpleGraph (Fin 3)))
      ![![0, 1, 2, 3, 4], ![0, 3, 2, 1, 4], ![3, 1, 2, 0, 4], ![1, 4, 3, 2, 0], ![2, 0, 1, 4, 3]]
      (by omega) (by decide) (by decide) (by decide))
  have hge4 := derangementRepNum_completeGraphMinus_four_top_three ▸
    derangementRepNum_completeGraphMinus_mono (by omega : 4 ≤ 5) (⊤ : SimpleGraph (Fin 3))
  have hne4 : derangementRepNum (completeGraphMinus 5 (⊤ : SimpleGraph (Fin 3))) ≠ 4 :=
    fun hEq ↦ not_isDerangementRepresentable_completeGraphMinus_five_top_three_four
      (hEq ▸ isDerangementRepresentable_derangementRepNum _)
  omega

/-- The `0`-indexed `5 × 5` matrix printed for `L(K_5 - K_3)` in the source proof, whose fourth row
`![1, 2, 4, 3, 0]` agrees in column `3` with the adjacent first row `![0, 1, 2, 3, 4]`. -/
def k5MinusK3PrintedMatrix : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![0, 3, 2, 1, 4], ![3, 1, 2, 0, 4], ![1, 2, 4, 3, 0], ![2, 0, 1, 4, 3]]

/-- `k5MinusK3PrintedMatrix` is not a derangement representation array of `K_5 - K_3`. -/
theorem not_isDerangementMatrix_k5MinusK3PrintedMatrix :
    ¬ IsDerangementMatrix (completeGraphMinus 5 (⊤ : SimpleGraph (Fin 3)))
      k5MinusK3PrintedMatrix := fun hM ↦
  (hM.adj_iff.mp (by decide : (completeGraphMinus 5 (⊤ : SimpleGraph (Fin 3))).Adj 0 3)) 3
    (by decide)

private lemma five_distinct_cover_fin5 {u v x y z a : Fin 5}
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hau : a ≠ u) (hav : a ≠ v) :
    a = x ∨ a = y ∨ a = z := by
  let w : Fin 5 → Fin 5 := ![u, v, x, y, z]
  have hw_inj : Function.Injective w := fun i₁ i₂ hEq ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp_all [w, huv.symm, hux.symm, huy.symm, huz.symm, hvx.symm, hvy.symm, hvz.symm,
        hxy.symm, hxz.symm, hyz.symm]
  obtain ⟨idx, hidx⟩ := (Finite.injective_iff_bijective.mp hw_inj).surjective a
  fin_cases idx <;> simp_all [w]

private lemma k6MinusK3_case_three_sub {f g h r₃ r₄ r₅ : Fin 5 → Fin 5}
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hr₃ : Function.Injective r₃) (hr₄ : Function.Injective r₄) (hr₅ : Function.Injective r₅)
    (hne_fh : f ≠ h) (hgh_ne : (eqCols g h).Nonempty)
    (hd_f : ∀ j, f j ≠ r₃ j ∧ f j ≠ r₄ j ∧ f j ≠ r₅ j)
    (hd_g : ∀ j, g j ≠ r₃ j ∧ g j ≠ r₄ j ∧ g j ≠ r₅ j)
    (hd_h : ∀ j, h j ≠ r₃ j ∧ h j ≠ r₄ j ∧ h j ≠ r₅ j)
    (hd₃₄ : ∀ j, r₃ j ≠ r₄ j) (hd₃₅ : ∀ j, r₃ j ≠ r₅ j) (hd₄₅ : ∀ j, r₄ j ≠ r₅ j)
    (hcard : (eqCols f g).card = 3) (hsub : (eqCols f g)ᶜ ⊆ eqCols f h) :
    False := by
  set A := eqCols f g
  have hAc_card : Aᶜ.card = 2 := by
    have hc := Finset.card_add_card_compl A; rw [Fintype.card_fin] at hc; omega
  obtain ⟨j₀, hj₀gh⟩ := hgh_ne
  have hj₀_eq : g j₀ = h j₀ := mem_eqCols.mp hj₀gh
  have hj₀A : j₀ ∈ A := by
    by_contra hj₀NotA
    exact hj₀NotA (mem_eqCols.mpr
      ((mem_eqCols.mp (hsub (Finset.mem_compl.mpr hj₀NotA))).trans hj₀_eq.symm))
  have hfg_j₀ : f j₀ = g j₀ := mem_eqCols.mp hj₀A
  have hins_sub : insert j₀ Aᶜ ⊆ eqCols f h :=
    Finset.insert_subset (mem_eqCols.mpr (hfg_j₀.trans hj₀_eq)) hsub
  have hins_card : (insert j₀ Aᶜ).card = 3 := by
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_compl.mp h) hj₀A), hAc_card]
  have hfh_le := card_eqCols_le_sub_two hf hh hne_fh
  have hfh_eq : eqCols f h = insert j₀ Aᶜ :=
    (Finset.eq_of_subset_of_card_le hins_sub (by rw [hins_card]; omega)).symm
  let a := f j₀
  obtain ⟨c₃, hc₃⟩ := (Finite.injective_iff_bijective.mp hr₃).surjective a
  obtain ⟨c₄, hc₄⟩ := (Finite.injective_iff_bijective.mp hr₄).surjective a
  obtain ⟨c₅, hc₅⟩ := (Finite.injective_iff_bijective.mp hr₅).surjective a
  have herase_sub : Finset.univ.erase j₀ ⊆ ({c₃, c₄, c₅} : Finset (Fin 5)) := fun j hj ↦ by
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have haf : a ≠ f j := fun hEq ↦ hj_ne (hf hEq.symm)
    have hit : a = r₃ j ∨ a = r₄ j ∨ a = r₅ j := by
      by_cases hjA : j ∈ A
      · have hjNotFh : j ∉ eqCols f h := by
          rw [hfh_eq, Finset.mem_insert, Finset.mem_compl]; simp [hj_ne, hjA]
        have hah : a ≠ h j := fun hEq ↦ hj_ne (hh (hEq.symm.trans (hfg_j₀.trans hj₀_eq)))
        exact five_distinct_cover_fin5 (by simpa [mem_eqCols] using hjNotFh)
          (hd_f j).1 (hd_f j).2.1 (hd_f j).2.2 (hd_h j).1 (hd_h j).2.1 (hd_h j).2.2
          (hd₃₄ j) (hd₃₅ j) (hd₄₅ j) haf hah
      · have hfg_ne : f j ≠ g j := fun h ↦ hjA (mem_eqCols.mpr h)
        exact five_distinct_cover_fin5 hfg_ne
          (hd_f j).1 (hd_f j).2.1 (hd_f j).2.2 (hd_g j).1 (hd_g j).2.1 (hd_g j).2.2
          (hd₃₄ j) (hd₃₅ j) (hd₄₅ j) haf (fun hEq ↦ hj_ne (hg (hEq.symm.trans hfg_j₀)))
    rcases hit with h3 | h4 | h5
    · exact Finset.mem_insert.mpr (Or.inl (hr₃ (h3.symm.trans hc₃.symm)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inl (hr₄ (h4.symm.trans hc₄.symm)))))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (hr₅ (h5.symm.trans hc₅.symm))))))
  have hcard4 : (Finset.univ.erase j₀).card = 4 := by simp
  have hcard_le3 : ({c₃, c₄, c₅} : Finset (Fin 5)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hle := (hcard4 ▸ Finset.card_le_card herase_sub).trans hcard_le3
  omega

private lemma k6MinusK3_case_three {f g h r₃ r₄ r₅ : Fin 5 → Fin 5}
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hr₃ : Function.Injective r₃) (hr₄ : Function.Injective r₄) (hr₅ : Function.Injective r₅)
    (hne_fh : f ≠ h) (hne_gh : g ≠ h)
    (hfh_ne : (eqCols f h).Nonempty) (hgh_ne : (eqCols g h).Nonempty)
    (hd_f : ∀ j, f j ≠ r₃ j ∧ f j ≠ r₄ j ∧ f j ≠ r₅ j)
    (hd_g : ∀ j, g j ≠ r₃ j ∧ g j ≠ r₄ j ∧ g j ≠ r₅ j)
    (hd_h : ∀ j, h j ≠ r₃ j ∧ h j ≠ r₄ j ∧ h j ≠ r₅ j)
    (hd₃₄ : ∀ j, r₃ j ≠ r₄ j) (hd₃₅ : ∀ j, r₃ j ≠ r₅ j) (hd₄₅ : ∀ j, r₄ j ≠ r₅ j)
    (hcov : ∀ j : Fin 5, f j = g j ∨ f j = h j ∨ g j = h j)
    (hcard : (eqCols f g).card = 3) :
    False := by
  have hAc_card : (eqCols f g)ᶜ.card = 2 := by
    have hc := Finset.card_add_card_compl (eqCols f g); rw [Fintype.card_fin] at hc; omega
  have hAc_cov : ∀ j ∈ (eqCols f g)ᶜ, f j = h j ∨ g j = h j := fun j hj ↦
    (hcov j).resolve_left (by simpa [mem_eqCols] using hj)
  rcases subset_or_subset_eqCols_of_card_compl_eq_two hf hg hh hAc_card hAc_cov with hsub | hsub
  · exact k6MinusK3_case_three_sub hf hg hh hr₃ hr₄ hr₅ hne_fh hgh_ne
      hd_f hd_g hd_h hd₃₄ hd₃₅ hd₄₅ hcard hsub
  · exact k6MinusK3_case_three_sub hg hf hh hr₃ hr₄ hr₅ hne_gh hfh_ne
      hd_g hd_f hd_h hd₃₄ hd₃₅ hd₄₅ (eqCols_symm f g ▸ hcard) (eqCols_symm f g ▸ hsub)

private lemma k6MinusK3_case_two {f g h : Fin 5 → Fin 5}
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hcov : ∀ j : Fin 5, g j = f j ∨ g j = h j ∨ f j = h j)
    (hA : (eqCols g f).card = 2) (hB : (eqCols g h).card = 2)
    (hC_le : (eqCols f h).card ≤ 2) :
    False := by
  set A := eqCols g f
  set B := eqCols g h
  have hdisj : Disjoint A B := by
    by_contra hnot
    obtain ⟨j₀, hj₀A, hj₀B⟩ := Finset.not_disjoint_iff.mp hnot
    have hinter_pos : 1 ≤ (A ∩ B).card :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_inter.mpr ⟨hj₀A, hj₀B⟩⟩
    have hunion_le : (A ∪ B).card ≤ 3 := by have := Finset.card_union_add_card_inter A B; omega
    have hcompl_ge : 2 ≤ (A ∪ B)ᶜ.card := by
      have hc := Finset.card_add_card_compl (A ∪ B); rw [Fintype.card_fin] at hc; omega
    have hj₀_fh : j₀ ∈ eqCols f h :=
      mem_eqCols.mpr ((mem_eqCols.mp hj₀A).symm.trans (mem_eqCols.mp hj₀B))
    have hcompl_sub : (A ∪ B)ᶜ ⊆ eqCols f h := fun j hj ↦ by
      have hj' := Finset.mem_compl.mp hj
      rw [Finset.mem_union, not_or] at hj'
      exact mem_eqCols.mpr ((hcov j).resolve_left (fun h ↦ hj'.1 (mem_eqCols.mpr h))
        |>.resolve_left (fun h ↦ hj'.2 (mem_eqCols.mpr h)))
    have hins_sub : insert j₀ (A ∪ B)ᶜ ⊆ eqCols f h := Finset.insert_subset hj₀_fh hcompl_sub
    have hins_ge : 3 ≤ (insert j₀ (A ∪ B)ᶜ).card := by
      rw [Finset.card_insert_of_notMem (fun hc ↦ (Finset.mem_compl.mp hc)
        (Finset.mem_union_left B hj₀A))]; omega
    have := hins_ge.trans ((Finset.card_le_card hins_sub).trans hC_le)
    omega
  have hunion_card : (A ∪ B).card = 4 := by rw [Finset.card_union_of_disjoint hdisj, hA, hB]
  have hcompl_card : (A ∪ B)ᶜ.card = 1 := by
    have hc := Finset.card_add_card_compl (A ∪ B); rw [Fintype.card_fin] at hc; omega
  obtain ⟨j₅, hj₅_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hj₅NotAB : j₅ ∉ A ∪ B := Finset.mem_compl.mp (hj₅_eq ▸ Finset.mem_singleton_self j₅)
  have hj₅NotA : j₅ ∉ A := fun h ↦ hj₅NotAB (Finset.mem_union_left B h)
  have hj₅NotB : j₅ ∉ B := fun h ↦ hj₅NotAB (Finset.mem_union_right A h)
  have hfh_j₅ : f j₅ = h j₅ :=
    (hcov j₅).resolve_left (fun h ↦ hj₅NotA (mem_eqCols.mpr h))
      |>.resolve_left (fun h ↦ hj₅NotB (mem_eqCols.mpr h))
  obtain ⟨k, hk⟩ := (Finite.injective_iff_bijective.mp hg).surjective (f j₅)
  have hkNotA : k ∉ A := fun hkA ↦ hj₅NotA (hf ((mem_eqCols.mp hkA).symm.trans hk) ▸ hkA)
  have hkj₅ : k ≠ j₅ := fun hEq ↦ hj₅NotA (mem_eqCols.mpr (hEq ▸ hk))
  have hkAB : k ∈ A ∪ B := by
    by_contra hkNot; exact hkj₅ (Finset.mem_singleton.mp (hj₅_eq ▸ Finset.mem_compl.mpr hkNot))
  have hkB : k ∈ B := (Finset.mem_union.mp hkAB).resolve_left hkNotA
  exact hkj₅ (hh ((mem_eqCols.mp hkB).symm.trans (hk.trans hfh_j₅)))

/-- The graph `K_6 - K_3` admits no derangement `5`-representation. -/
theorem not_isDerangementRepresentable_completeGraphMinus_six_top_three_five :
    ¬ IsDerangementRepresentable (completeGraphMinus 6 (⊤ : SimpleGraph (Fin 3))) 5 := by
  rw [isDerangementRepresentable_iff_exists_isDerangementMatrix]
  rintro ⟨M, hM⟩
  set G := completeGraphMinus 6 (⊤ : SimpleGraph (Fin 3))
  set A₀₁ := eqCols (M 0) (M 1)
  set A₀₂ := eqCols (M 0) (M 2)
  set A₁₂ := eqCols (M 1) (M 2)
  have hcov_or : ∀ j : Fin 5, M 0 j = M 1 j ∨ M 0 j = M 2 j ∨ M 1 j = M 2 j := fun j ↦ by
    obtain ⟨v, u, hlt, hnot, hEq⟩ := exists_lt_not_adj_col_eq hM (by omega) j
    have hpair : (v = 0 ∧ u = 1) ∨ (v = 0 ∧ u = 2) ∨ (v = 1 ∧ u = 2) := by
      clear hEq; revert v u hlt hnot; decide
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have h01_ne : A₀₁.Nonempty :=
    let ⟨j, hj⟩ := hM.not_adj_iff.mp (by decide : ¬ G.Adj 0 1); ⟨j, mem_eqCols.mpr hj⟩
  have h02_ne : A₀₂.Nonempty :=
    let ⟨j, hj⟩ := hM.not_adj_iff.mp (by decide : ¬ G.Adj 0 2); ⟨j, mem_eqCols.mpr hj⟩
  have h12_ne : A₁₂.Nonempty :=
    let ⟨j, hj⟩ := hM.not_adj_iff.mp (by decide : ¬ G.Adj 1 2); ⟨j, mem_eqCols.mpr hj⟩
  have h01_pos := Finset.card_pos.mpr h01_ne
  have h02_pos := Finset.card_pos.mpr h02_ne
  have h12_pos := Finset.card_pos.mpr h12_ne
  have h01_le : A₀₁.card + 2 ≤ 5 := card_eqCols_le_sub_two (hM.row_injective 0) (hM.row_injective 1)
    (hM.injective.ne (by decide))
  have h02_le : A₀₂.card + 2 ≤ 5 := card_eqCols_le_sub_two (hM.row_injective 0) (hM.row_injective 2)
    (hM.injective.ne (by decide))
  have h12_le : A₁₂.card + 2 ≤ 5 := card_eqCols_le_sub_two (hM.row_injective 1) (hM.row_injective 2)
    (hM.injective.ne (by decide))
  have hsum : 5 ≤ A₀₁.card + A₀₂.card + A₁₂.card := kMinusK3_sum_ge hcov_or
  have hd (u : Fin 6) (hu : u.1 < 3) (j : Fin 5) :
      M u j ≠ M 3 j ∧ M u j ≠ M 4 j ∧ M u j ≠ M 5 j :=
    ⟨hM.adj_iff.mp (completeGraphMinus_top_three_adj_iff.mpr ⟨by omega, by simp⟩) j,
     hM.adj_iff.mp (completeGraphMinus_top_three_adj_iff.mpr ⟨by omega, by simp⟩) j,
     hM.adj_iff.mp (completeGraphMinus_top_three_adj_iff.mpr ⟨by omega, by simp⟩) j⟩
  have hd34 := hM.adj_iff.mp (by decide : G.Adj 3 4)
  have hd35 := hM.adj_iff.mp (by decide : G.Adj 3 5)
  have hd45 := hM.adj_iff.mp (by decide : G.Adj 4 5)
  by_cases h3 : A₀₁.card = 3 ∨ A₀₂.card = 3 ∨ A₁₂.card = 3
  · rcases h3 with hc | hc | hc
    · exact k6MinusK3_case_three (hM.row_injective 0) (hM.row_injective 1) (hM.row_injective 2)
        (hM.row_injective 3) (hM.row_injective 4) (hM.row_injective 5)
        (hM.injective.ne (by decide)) (hM.injective.ne (by decide))
        h02_ne h12_ne (hd 0 (by decide)) (hd 1 (by decide)) (hd 2 (by decide))
        hd34 hd35 hd45 hcov_or hc
    · exact k6MinusK3_case_three (hM.row_injective 0) (hM.row_injective 2) (hM.row_injective 1)
        (hM.row_injective 3) (hM.row_injective 4) (hM.row_injective 5)
        (hM.injective.ne (by decide)) (hM.injective.ne (by decide))
        h01_ne (eqCols_symm (M 1) (M 2) ▸ h12_ne)
        (hd 0 (by decide)) (hd 2 (by decide)) (hd 1 (by decide))
        hd34 hd35 hd45 (fun j ↦ by have := hcov_or j; grind) hc
    · exact k6MinusK3_case_three (hM.row_injective 1) (hM.row_injective 2) (hM.row_injective 0)
        (hM.row_injective 3) (hM.row_injective 4) (hM.row_injective 5)
        (hM.injective.ne (by decide)) (hM.injective.ne (by decide))
        (eqCols_symm (M 0) (M 1) ▸ h01_ne) (eqCols_symm (M 0) (M 2) ▸ h02_ne)
        (hd 1 (by decide)) (hd 2 (by decide)) (hd 0 (by decide))
        hd34 hd35 hd45 (fun j ↦ by have := hcov_or j; grind) hc
  · rcases (by omega : (A₀₁.card = 2 ∧ A₀₂.card = 2 ∧ A₁₂.card ≤ 2) ∨
        (A₀₁.card = 2 ∧ A₁₂.card = 2 ∧ A₀₂.card ≤ 2) ∨
        (A₀₂.card = 2 ∧ A₁₂.card = 2 ∧ A₀₁.card ≤ 2)) with
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact k6MinusK3_case_two (hM.row_injective 1) (hM.row_injective 0) (hM.row_injective 2)
        hcov_or ha hb hc
    · exact k6MinusK3_case_two (hM.row_injective 0) (hM.row_injective 1) (hM.row_injective 2)
        (fun j ↦ by have := hcov_or j; grind) (eqCols_symm (M 0) (M 1) ▸ ha) hb hc
    · exact k6MinusK3_case_two (hM.row_injective 0) (hM.row_injective 2) (hM.row_injective 1)
        (fun j ↦ by have := hcov_or j; grind)
        (eqCols_symm (M 0) (M 2) ▸ ha) (eqCols_symm (M 1) (M 2) ▸ hb) hc

/-- The graph `K_6 - K_3` has derangement representation number `6`. -/
theorem derangementRepNum_completeGraphMinus_six_top_three :
    derangementRepNum (completeGraphMinus 6 (⊤ : SimpleGraph (Fin 3))) = 6 := by
  have hub := derangementRepNum_le_of_isDerangementRepresentable
    (isDerangementRepresentable_of_checks (G := completeGraphMinus 6 (⊤ : SimpleGraph (Fin 3)))
      ![![0, 1, 2, 3, 4, 5], ![0, 1, 3, 2, 5, 4], ![1, 0, 3, 2, 4, 5],
        ![2, 3, 4, 5, 0, 1], ![3, 2, 5, 4, 1, 0], ![4, 5, 0, 1, 2, 3]]
      (by omega) (by decide) (by decide) (by decide))
  have hge5 := derangementRepNum_completeGraphMinus_five_top_three ▸
    derangementRepNum_completeGraphMinus_mono (by omega : 5 ≤ 6) (⊤ : SimpleGraph (Fin 3))
  have hne5 : derangementRepNum (completeGraphMinus 6 (⊤ : SimpleGraph (Fin 3))) ≠ 5 :=
    fun hEq ↦ not_isDerangementRepresentable_completeGraphMinus_six_top_three_five
      (hEq ▸ isDerangementRepresentable_derangementRepNum _)
  omega

/-- For `n ∈ {4, 5, 6}`, the graph `K_n - K_3` satisfies `\mathrm{drn}(K_n - K_3) = n`. -/
theorem derangementRepNum_completeGraphMinus_top_three_of_mem {n : ℕ}
    (hn : n ∈ ({4, 5, 6} : Set ℕ)) :
    derangementRepNum (completeGraphMinus n (⊤ : SimpleGraph (Fin 3))) = n := by
  rcases hn with rfl | rfl | rfl
  · exact derangementRepNum_completeGraphMinus_four_top_three
  · exact derangementRepNum_completeGraphMinus_five_top_three
  · exact derangementRepNum_completeGraphMinus_six_top_three

private def k3RectVal (m r j : ℕ) : ℕ :=
  if r = 0 then j
  else if j = 0 then 1 else if j = 1 then 0 else if j = 2 then 3 else if j = 3 then 2
  else if j + 1 < m then j + 1 else 4

private def k3Rect {m : ℕ} (hm : 6 ≤ m) (r : Fin 2) (j : Fin m) : Fin m :=
  ⟨k3RectVal m r.1 j.1, by have := j.2; dsimp only [k3RectVal]; split_ifs <;> omega⟩

private lemma isLatinRectangle_k3Rect {m : ℕ} (hm : 6 ≤ m) :
    IsLatinRectangle (k3Rect hm) := by
  refine ⟨fun r j₁ j₂ h ↦ Fin.ext ?_, fun j r₁ r₂ h ↦ Fin.ext ?_⟩
  · have hv := Fin.mk.inj h; have := j₁.2; have := j₂.2
    dsimp only [k3RectVal] at hv; split_ifs at hv <;> omega
  · have hv := Fin.mk.inj h; have := r₁.2; have := r₂.2; have := j.2
    dsimp only [k3RectVal] at hv; split_ifs at hv <;> omega

/-- For every `n ≥ 7`, the graph `K_n - K_3` admits a derangement `(n - 1)`-representation. -/
theorem isDerangementRepresentable_completeGraphMinus_top_three_of_seven_le {n : ℕ}
    (hn : 7 ≤ n) :
    IsDerangementRepresentable (completeGraphMinus n (⊤ : SimpleGraph (Fin 3))) (n - 1) := by
  set m := n - 1
  have hm : 6 ≤ m := by omega
  let emb := Fin.castLEEmb (by omega : 2 ≤ m)
  obtain ⟨L, hL⟩ := (isLatinRectangle_k3Rect hm).exists_latinSquare_comp_embedding emb
  have hval_emb0 : (emb 0).1 = 0 := rfl
  have hval_emb1 : (emb 1).1 = 1 := rfl
  let src₀ (x : ℕ) : ℕ := if x < 2 then 0 else x - 1
  let src₁ (x : ℕ) : ℕ := if x = 1 then 1 else if x < 3 then 0 else x - 1
  let src₂ (x : ℕ) : ℕ := if x = 0 then 0 else if x < 3 then 1 else x - 1
  let src (j : Fin m) (v : Fin n) : Fin m :=
    ⟨if j.1 < 2 then src₀ v.1 else if j.1 < 4 then src₁ v.1 else src₂ v.1, by
      have := v.2; dsimp only [src₀, src₁, src₂]; split_ifs <;> omega⟩
  refine (isDerangementMatrix_of_latinSquare_rowSrc L src ?_ ?_ ?_).isDerangementRepresentable
  · intro v
    rcases (by omega : v.1 = 1 ∨ v.1 = 2 ∨ (v.1 = 0 ∨ 3 ≤ v.1)) with hv1 | hv2 | hv_other
    · have hfn : (fun j : Fin m ↦ L (src j v) j) =
          fun j ↦ L (if j.1 < 2 then emb 0 else emb 1) j := by
        funext j; congr 1; apply Fin.ext
        rw [apply_ite Fin.val, hval_emb0, hval_emb1]
        dsimp only [src, src₀, src₁, src₂]; split_ifs <;> omega
      rw [hfn]
      refine injective_of_splice L (fun j ↦ j.1 < 2) (fun x ↦ x.1 < 2) (emb 0) (emb 1)
        (fun j hj ↦ by rw [hL 0 j]; exact hj) (fun j hj ↦ ?_)
      rw [hL 1 j]; have := j.2; dsimp only [k3Rect, k3RectVal]; split_ifs <;> omega
    · have hfn : (fun j : Fin m ↦ L (src j v) j) =
          fun j ↦ L (if 2 ≤ j.1 ∧ j.1 < 4 then emb 0 else emb 1) j := by
        funext j; congr 1; apply Fin.ext
        rw [apply_ite Fin.val, hval_emb0, hval_emb1]
        dsimp only [src, src₀, src₁, src₂]; split_ifs <;> omega
      rw [hfn]
      refine injective_of_splice L (fun j ↦ 2 ≤ j.1 ∧ j.1 < 4)
        (fun x ↦ 2 ≤ x.1 ∧ x.1 < 4) (emb 0) (emb 1)
        (fun j hj ↦ by rw [hL 0 j]; exact hj) (fun j hj ↦ ?_)
      rw [hL 1 j]; have := j.2; dsimp only [k3Rect, k3RectVal]; split_ifs <;> omega
    · have hconst : (fun j : Fin m ↦ L (src j v) j) =
          fun j ↦ L ⟨src₀ v.1, by have := v.2; dsimp only [src₀]; split_ifs <;> omega⟩ j := by
        funext j; congr 1; apply Fin.ext
        dsimp only [src, src₀, src₁, src₂]; split_ifs <;> omega
      rw [hconst]; exact (L.row_bijective _).injective
  · intro v u hne
    by_contra! hall
    have h0 : src₀ v.1 = src₀ u.1 := by simpa [src] using Fin.mk.inj (hall ⟨0, by omega⟩)
    have h2 : src₁ v.1 = src₁ u.1 := by simpa [src] using Fin.mk.inj (hall ⟨2, by omega⟩)
    have : v.1 ≠ u.1 := fun h ↦ hne (Fin.ext h)
    dsimp only [src₀, src₁] at h0 h2; split_ifs at h0 h2 <;> omega
  · intro v u
    rw [completeGraphMinus_top_three_adj_iff, ne_eq, Fin.ext_iff]
    refine ⟨fun ⟨hne, hgood⟩ j hEq ↦ ?_, fun hall ↦ ?_⟩
    · have hv := Fin.mk.inj hEq
      dsimp only [src, src₀, src₁, src₂] at hv; split_ifs at hv <;> omega
    · have h0 : src₀ v.1 ≠ src₀ u.1 := fun h ↦ hall ⟨0, by omega⟩ (Fin.ext (by simpa [src] using h))
      have h2 : src₁ v.1 ≠ src₁ u.1 := fun h ↦ hall ⟨2, by omega⟩ (Fin.ext (by simpa [src] using h))
      have h4 : src₂ v.1 ≠ src₂ u.1 := fun h ↦ hall ⟨4, by omega⟩ (Fin.ext (by simpa [src] using h))
      dsimp only [src₀, src₁, src₂] at h0 h2 h4; split_ifs at h0 h2 h4 <;> omega

private lemma isNClique_erase_two_top_three {n : ℕ} (hn : 4 ≤ n) {a b : Fin n}
    (ha : a.1 < 3) (hb : b.1 < 3) (hab : a ≠ b) :
    (completeGraphMinus n (⊤ : SimpleGraph (Fin 3))).IsNClique (n - 2)
      ((Finset.univ.erase a).erase b) := by
  refine ⟨fun x hx y hy hne ↦ ?_, ?_⟩
  · rw [completeGraphMinus_top_three_adj_iff]
    have hxb : x.1 ≠ b.1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
    have hxa : x.1 ≠ a.1 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
    have hyb : y.1 ≠ b.1 := fun h ↦ (Finset.mem_erase.mp hy).1 (Fin.ext h)
    have hya : y.1 ≠ a.1 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Fin.ext h)
    have hab_val : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    exact ⟨hne, fun ⟨hx_lt, hy_lt⟩ ↦ hne (Fin.ext (by omega))⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega

/-- For every `n ≥ 7`, the graph `K_n - K_3` satisfies `\mathrm{drn}(K_n - K_3) = n - 1`. -/
theorem derangementRepNum_completeGraphMinus_top_three_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    derangementRepNum (completeGraphMinus n (⊤ : SimpleGraph (Fin 3))) = n - 1 := by
  set G := completeGraphMinus n (⊤ : SimpleGraph (Fin 3))
  have hub : derangementRepNum G ≤ n - 1 :=
    derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_completeGraphMinus_top_three_of_seven_le hn)
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  have hC₁ := isNClique_erase_two_top_three (by omega) (a := v₁) (b := v₂)
    (by simp [v₁]) (by simp [v₂]) (by simp [v₁, v₂])
  have hC₂ := isNClique_erase_two_top_three (by omega) (a := v₀) (b := v₂)
    (by simp [v₀]) (by simp [v₂]) (by simp [v₀, v₂])
  have hv₁_mem : v₁ ∈ (Finset.univ.erase v₀).erase v₂ :=
    Finset.mem_erase.mpr
      ⟨by simp [v₁, v₂], Finset.mem_erase.mpr ⟨by simp [v₁, v₀], Finset.mem_univ _⟩⟩
  have herase : ((Finset.univ.erase v₁).erase v₂).erase v₀ =
      ((Finset.univ.erase v₀).erase v₂).erase v₁ := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hnot_sub2 : ¬ IsDerangementRepresentable G (n - 2) :=
    not_isDerangementRepresentable_of_isNClique_erase_eq (by simp [v₀, v₁]) hC₁ hC₂ hv₁_mem herase
  have hcliq_le : n - 2 ≤ derangementRepNum G :=
    (hC₁.card_eq ▸ hC₁.isClique.card_le_cliqueNum).trans (cliqueNum_le_derangementRepNum G)
  have hne_sub2 : derangementRepNum G ≠ n - 2 := fun hEq ↦
    hnot_sub2 (hEq ▸ isDerangementRepresentable_derangementRepNum G)
  omega

end MinusK3

/-! ### Exact derangement representation numbers of `K_n - P_4` -/

section MinusPathFour

private lemma pathFour_adj_iff (x y : Fin 4) :
    (SimpleGraph.pathGraph 4).Adj x y ↔
      (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) ∨
        (x.1 = 1 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 1) ∨
        (x.1 = 2 ∧ y.1 = 3) ∨ (x.1 = 3 ∧ y.1 = 2) := by
  revert x y; decide

private lemma completeGraphMinus_pathGraph_four_adj_iff {n : ℕ} {u w : Fin n} :
    (completeGraphMinus n (SimpleGraph.pathGraph 4)).Adj u w ↔
      u ≠ w ∧ ¬ ((u.1 = 0 ∧ w.1 = 1) ∨ (u.1 = 1 ∧ w.1 = 0) ∨
        (u.1 = 1 ∧ w.1 = 2) ∨ (u.1 = 2 ∧ w.1 = 1) ∨
        (u.1 = 2 ∧ w.1 = 3) ∨ (u.1 = 3 ∧ w.1 = 2)) := by
  rw [completeGraphMinus_adj]
  refine and_congr_right fun _ ↦ ⟨fun h hbad ↦ ?_, fun h hu hw hadj ↦ h ?_⟩
  · exact h (by omega) (by omega)
      ((pathFour_adj_iff ⟨u.1, by omega⟩ ⟨w.1, by omega⟩).mpr (by simpa using hbad))
  · exact (pathFour_adj_iff ⟨u.1, hu⟩ ⟨w.1, hw⟩).mp hadj

/-- The graph `K_4 - P_4` has derangement representation number `4`. -/
theorem derangementRepNum_completeGraphMinus_four_pathGraph_four :
    derangementRepNum (completeGraphMinus 4 (SimpleGraph.pathGraph 4)) = 4 :=
  le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_of_checks
        ![![0, 3, 2, 1], ![0, 1, 2, 3], ![1, 2, 0, 3], ![1, 0, 3, 2]]
        (by omega) (by decide) (by decide) (by decide)))
    (four_le_derangementRepNum_of_pathThree (u₀ := (0 : Fin 4)) (u₁ := 3) (u₂ := 1)
      (by decide) (by decide) (by decide) (by decide))

/-- For every `n ≥ 5`, the graph `K_n - P_4` admits a derangement `(n - 1)`-representation. -/
theorem isDerangementRepresentable_completeGraphMinus_pathGraph_four_of_five_le {n : ℕ}
    (hn : 5 ≤ n) :
    IsDerangementRepresentable (completeGraphMinus n (SimpleGraph.pathGraph 4)) (n - 1) := by
  by_cases hn5 : n = 5
  · subst hn5
    exact isDerangementRepresentable_of_checks
      ![![2, 3, 0, 1], ![2, 3, 1, 0], ![1, 2, 3, 0], ![1, 0, 3, 2], ![0, 1, 2, 3]]
      (by omega) (by decide) (by decide) (by decide)
  · by_cases hn6 : n = 6
    · subst hn6
      exact isDerangementRepresentable_of_checks
        ![![0, 2, 1, 3, 4], ![0, 1, 2, 3, 4], ![1, 0, 2, 4, 3],
          ![1, 0, 3, 4, 2], ![3, 4, 0, 2, 1], ![2, 3, 4, 1, 0]]
        (by omega) (by decide) (by decide) (by decide)
    · set m := n - 1
      have hm : 6 ≤ m := by omega
      let emb := Fin.castLEEmb (by omega : 3 ≤ m)
      obtain ⟨L, hL⟩ := (isLatinRectangle_threeRowRect hm).exists_latinSquare_comp_embedding emb
      have hL_lt : ∀ r : Fin 3, ∀ j : Fin m, (L (emb r) j).1 < 3 ↔ j.1 < 3 :=
        fun r j ↦ by rw [hL r j]; exact threeRowRect_lt_three_iff hm r j
      let src₀ (x : ℕ) : ℕ := if x < 2 then 0 else if x < 4 then 2 else x - 1
      let src₁ (x : ℕ) : ℕ := if x = 0 then 0 else if x < 3 then 1 else x - 1
      refine isDerangementRepresentable_of_two_val L 3 (by omega) (by omega) src₀ src₁
        (fun x hx ↦ by dsimp only [src₀]; split_ifs <;> omega)
        (fun x hx ↦ by dsimp only [src₁]; split_ifs <;> omega) ?_ ?_ ?_
      · intro v h0 h1 hdiff
        have hv12 : v.1 = 1 ∨ v.1 = 2 := by
          dsimp only [src₀, src₁] at hdiff; split_ifs at hdiff <;> omega
        rcases hv12 with hv1 | hv2
        · have heq0 : (⟨src₀ v.1, h0⟩ : Fin m) = emb 0 := Fin.ext (by simp [src₀, hv1, emb])
          have heq1 : (⟨src₁ v.1, h1⟩ : Fin m) = emb 1 := Fin.ext (by simp [src₁, hv1, emb])
          rw [heq0, heq1]
          exact injective_of_splice L (fun j ↦ j.1 < 3) (fun x ↦ x.1 < 3) (emb 0) (emb 1)
            (fun j hj ↦ (hL_lt 0 j).mpr hj) (fun j hj ↦ mt (hL_lt 1 j).mp hj)
        · have heq0 : (⟨src₀ v.1, h0⟩ : Fin m) = emb 2 := Fin.ext (by simp [src₀, hv2, emb])
          have heq1 : (⟨src₁ v.1, h1⟩ : Fin m) = emb 1 := Fin.ext (by simp [src₁, hv2, emb])
          rw [heq0, heq1]
          exact injective_of_splice L (fun j ↦ j.1 < 3) (fun x ↦ x.1 < 3) (emb 2) (emb 1)
            (fun j hj ↦ (hL_lt 2 j).mpr hj) (fun j hj ↦ mt (hL_lt 1 j).mp hj)
      · intro v u h₀ h₁; dsimp only [src₀, src₁] at h₀ h₁; split_ifs at h₀ h₁ <;> omega
      · intro v u
        rw [completeGraphMinus_pathGraph_four_adj_iff, ne_eq, Fin.ext_iff]
        dsimp only [src₀, src₁]; split_ifs <;> omega

/-- For every `n ≥ 5`, the graph `K_n - P_4` satisfies `\mathrm{drn}(K_n - P_4) = n - 1`. -/
theorem derangementRepNum_completeGraphMinus_pathGraph_four_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    derangementRepNum (completeGraphMinus n (SimpleGraph.pathGraph 4)) = n - 1 := by
  let fVal (x : ℕ) : ℕ := if x < 2 then x else x + 1
  refine le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_completeGraphMinus_pathGraph_four_of_five_le hn))
    (pred_le_derangementRepNum_of_k2_embedding hn fVal
      (fun x hx ↦ by dsimp only [fVal]; split_ifs <;> omega)
      (fun x _ y _ h ↦ by dsimp only [fVal] at h; split_ifs at h <;> omega)
      fun i j hne ↦ ?_)
  have : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  refine ⟨fun h ⟨hi, hj⟩ ↦ h (by dsimp only [fVal]; split_ifs; omega)
    (by dsimp only [fVal]; split_ifs; omega)
    ((pathFour_adj_iff _ _).mpr (by simp only []; dsimp only [fVal]; split_ifs; omega)),
    fun hnot hu hw hadj ↦ hnot ?_⟩
  have hbad := (pathFour_adj_iff _ _).mp hadj
  revert hbad; dsimp only [fVal]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    (split_ifs at h1 h2 <;> omega)

end MinusPathFour

/-! ### Exact derangement representation numbers of `K_n - (P_3 \sqcup P_2)` -/

section MinusPathThreeUnionTwo

private lemma p3UnionP2_adj_iff (x y : Fin 5) :
    (disjointUnionFin (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 2)).Adj x y ↔
      (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) ∨
        (x.1 = 1 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 1) ∨
        (x.1 = 3 ∧ y.1 = 4) ∨ (x.1 = 4 ∧ y.1 = 3) := by
  revert x y; decide

private lemma completeGraphMinus_p3UnionP2_adj_iff {n : ℕ} {u w : Fin n} :
    (completeGraphMinus n
      (disjointUnionFin (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 2))).Adj u w ↔
      u ≠ w ∧ ¬ ((u.1 = 0 ∧ w.1 = 1) ∨ (u.1 = 1 ∧ w.1 = 0) ∨
        (u.1 = 1 ∧ w.1 = 2) ∨ (u.1 = 2 ∧ w.1 = 1) ∨
        (u.1 = 3 ∧ w.1 = 4) ∨ (u.1 = 4 ∧ w.1 = 3)) := by
  rw [completeGraphMinus_adj]
  refine and_congr_right fun _ ↦ ⟨fun h hbad ↦ ?_, fun h hu hw hadj ↦ h ?_⟩
  · exact h (by omega) (by omega)
      ((p3UnionP2_adj_iff ⟨u.1, by omega⟩ ⟨w.1, by omega⟩).mpr (by simpa using hbad))
  · exact (p3UnionP2_adj_iff ⟨u.1, hu⟩ ⟨w.1, hw⟩).mp hadj

private def p3p2RectVal (m r j : ℕ) : ℕ :=
  if r = 0 then j
  else if r = 1 then (if j < 2 then 1 - j else if j + 1 < m then j + 1 else 2)
  else if r = 2 then (if j < 2 then j + 2 else if j + 2 < m then j + 2 else j + 2 - m)
  else if j < 2 then 3 - j else if j + 3 < m then j + 3 else if j + 1 < m then j + 3 - m else 4

private def p3p2Rect {m : ℕ} (hm : 6 ≤ m) (r : Fin 4) (j : Fin m) : Fin m :=
  ⟨p3p2RectVal m r.1 j.1, by have := j.2; dsimp only [p3p2RectVal]; split_ifs <;> omega⟩

private lemma isLatinRectangle_p3p2Rect {m : ℕ} (hm : 6 ≤ m) :
    IsLatinRectangle (p3p2Rect hm) := by
  refine ⟨fun r j₁ j₂ h ↦ Fin.ext ?_, fun j r₁ r₂ h ↦ Fin.ext ?_⟩
  · have hv := Fin.mk.inj h; have := r.2; have := j₁.2; have := j₂.2
    dsimp only [p3p2RectVal] at hv; split_ifs at hv <;> omega
  · have hv := Fin.mk.inj h; have := r₁.2; have := r₂.2; have := j.2
    dsimp only [p3p2RectVal] at hv; split_ifs at hv <;> omega

/-- For every `n ≥ 5`, the graph `K_n - (P_3 \sqcup P_2)` admits a derangement
`(n - 1)`-representation. -/
theorem isDerangementRepresentable_completeGraphMinus_pathGraph_three_union_two {n : ℕ}
    (hn : 5 ≤ n) :
    IsDerangementRepresentable
      (completeGraphMinus n
        (disjointUnionFin (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 2))) (n - 1) := by
  by_cases hn5 : n = 5
  · subst hn5
    exact isDerangementRepresentable_of_checks
      ![![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 2, 1, 0], ![0, 1, 2, 3], ![1, 0, 2, 3]]
      (by omega) (by decide) (by decide) (by decide)
  · by_cases hn6 : n = 6
    · subst hn6
      exact isDerangementRepresentable_of_checks
        ![![3, 2, 4, 0, 1], ![3, 2, 1, 4, 0], ![4, 3, 1, 2, 0],
          ![0, 1, 2, 3, 4], ![1, 0, 2, 3, 4], ![2, 4, 0, 1, 3]]
        (by omega) (by decide) (by decide) (by decide)
    · set m := n - 1
      have hm : 6 ≤ m := by omega
      let emb := Fin.castLEEmb (by omega : 4 ≤ m)
      obtain ⟨L, hL⟩ := (isLatinRectangle_p3p2Rect hm).exists_latinSquare_comp_embedding emb
      let src₀ (x : ℕ) : ℕ := if x < 2 then 2 else if x = 2 then 3 else if x < 5 then 0 else x - 1
      let src₁ (x : ℕ) : ℕ :=
        if x = 0 then 2 else if x < 3 then 3 else if x < 5 then x - 3 else x - 1
      refine isDerangementRepresentable_of_two_val L 2 (by omega) (by omega) src₀ src₁
        (fun x hx ↦ by dsimp only [src₀]; split_ifs <;> omega)
        (fun x hx ↦ by dsimp only [src₁]; split_ifs <;> omega) ?_ ?_ ?_
      · intro v h0 h1 hdiff
        have hv14 : v.1 = 1 ∨ v.1 = 4 := by
          dsimp only [src₀, src₁] at hdiff; split_ifs at hdiff <;> omega
        rcases hv14 with hv1 | hv4
        · have heq0 : (⟨src₀ v.1, h0⟩ : Fin m) = emb 2 := Fin.ext (by simp [src₀, hv1, emb])
          have heq1 : (⟨src₁ v.1, h1⟩ : Fin m) = emb 3 := Fin.ext (by simp [src₁, hv1, emb])
          rw [heq0, heq1]
          refine injective_of_splice L (fun j ↦ j.1 < 2) (fun x ↦ 2 ≤ x.1 ∧ x.1 < 4)
            (emb 2) (emb 3) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
          · rw [hL 2 j]; have := j.2; dsimp only [p3p2Rect, p3p2RectVal]; split_ifs <;> omega
          · rw [hL 3 j]; have := j.2; dsimp only [p3p2Rect, p3p2RectVal]; split_ifs <;> omega
        · have heq0 : (⟨src₀ v.1, h0⟩ : Fin m) = emb 0 := Fin.ext (by simp [src₀, hv4, emb])
          have heq1 : (⟨src₁ v.1, h1⟩ : Fin m) = emb 1 := Fin.ext (by simp [src₁, hv4, emb])
          rw [heq0, heq1]
          refine injective_of_splice L (fun j ↦ j.1 < 2) (fun x ↦ x.1 < 2)
            (emb 0) (emb 1) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
          · rw [hL 0 j]; exact hj
          · rw [hL 1 j]; have := j.2; dsimp only [p3p2Rect, p3p2RectVal]; split_ifs <;> omega
      · intro v u h₀ h₁; dsimp only [src₀, src₁] at h₀ h₁; split_ifs at h₀ h₁ <;> omega
      · intro v u
        rw [completeGraphMinus_p3UnionP2_adj_iff, ne_eq, Fin.ext_iff]
        refine ⟨fun ⟨hne, hgood⟩ ↦ ⟨fun h₀ ↦ ?_, fun h₁ ↦ ?_⟩,
          fun ⟨h₀, h₁⟩ ↦ ⟨fun hEq ↦ h₀ (by rw [hEq]), fun hbad ↦ ?_⟩⟩
        · dsimp only [src₀] at h₀; split_ifs at h₀ <;> omega
        · dsimp only [src₁] at h₁; split_ifs at h₁ <;> omega
        · rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp [h1, h2, src₀, src₁] at h₀ h₁

/-- For every `n ≥ 5`, the graph `K_n - (P_3 \sqcup P_2)` satisfies
`\mathrm{drn}(K_n - (P_3 \sqcup P_2)) = n - 1`. -/
theorem derangementRepNum_completeGraphMinus_pathGraph_three_union_two {n : ℕ} (hn : 5 ≤ n) :
    derangementRepNum
      (completeGraphMinus n
        (disjointUnionFin (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 2))) = n - 1 := by
  let fVal (x : ℕ) : ℕ :=
    if x = 0 then 3 else if x = 1 then 4 else if x = 2 then 0 else if x = 3 then 2 else x + 1
  refine le_antisymm
    (derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_completeGraphMinus_pathGraph_three_union_two hn))
    (pred_le_derangementRepNum_of_k2_embedding hn fVal
      (fun x hx ↦ by dsimp only [fVal]; split_ifs <;> omega)
      (fun x _ y _ h ↦ by dsimp only [fVal] at h; split_ifs at h <;> omega)
      fun i j hne ↦ ?_)
  have : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  have := i.2; have := j.2
  refine ⟨fun h ⟨hi, hj⟩ ↦ h (by dsimp only [fVal]; split_ifs <;> omega)
    (by dsimp only [fVal]; split_ifs <;> omega)
    ((p3UnionP2_adj_iff _ _).mpr (by simp only []; dsimp only [fVal]; split_ifs <;> omega)),
    fun hnot hu hw hadj ↦ hnot ?_⟩
  have hbad := (p3UnionP2_adj_iff _ _).mp hadj
  revert hbad; dsimp only [fVal]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    (split_ifs at h1 h2 <;> omega)

end MinusPathThreeUnionTwo

end Papers.arxiv_2404_13424
