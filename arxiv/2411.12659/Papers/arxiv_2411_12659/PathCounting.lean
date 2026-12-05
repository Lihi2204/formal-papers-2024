module
/- Source paper attribution (adapted work):
   Authors: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Title: "Induced even cycles in locally sparse graphs", arXiv:2411.12659 (v1),
   https://arxiv.org/abs/2411.12659v1 (2024).
   Copyright © 2024 Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties per Section 5 of CC BY 4.0 (Disclaimer of Warranties).
   Modification notice: This Lean 4 file is an AI-generated formalization adapted from the
   source preprint; adaptation implies no endorsement by the original authors. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.MaxMinRegular
public import Papers.arxiv_2411_12659.InducedPaths

/-!
# Induced Path Lower Bound in Almost-Regular Locally Sparse Graphs

This module formalizes Section 3.1 (Lemma 3.2, ) of Ding, Gao, Liu, Luan, and
Sun, *"Induced even cycles in locally sparse graphs"* (`arXiv:2411.12659v1`), using only standard
Lean axioms:

Under the parameter hierarchy `1 / C ≪ 1 / β ≪ ε ≪ 1 / K, 1 / ℓ` (`0 < K`, `1 ≤ ℓ`), every
finite `K`-almost-regular `(1 - ε, β * t)`-locally sparse graph `G` with
`G.averageDegree ≥ 2 * C * t` contains at least
`|V| * G.averageDegree ^ ℓ / (2 ^ (ℓ + 1) * K ^ ℓ)` unordered induced `ℓ`-paths
(`Papers.arxiv_2411_12659.exists_card_inducedPathFinsets_ge`). The proof constructs good ordered
induced `ℓ`-path tuples inductively from any starting vertex while forbidding chords, repeated
vertices, and high-codegree extensions via neighborhood sieving, then passes from ordered
embeddings to unordered induced path finsets (`Papers.arxiv_2411_12659.inducedPathFinsets`) via
`Papers.arxiv_2411_12659.natCard_pathGraph_embedding`.

## Main declarations

* `Papers.arxiv_2411_12659.exists_card_inducedPathFinsets_ge`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Section 3.1):
* : `Papers.arxiv_2411_12659.exists_card_inducedPathFinsets_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

section PathNumberLowerBound

private lemma isGoodPathTuple_extend {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {X : V → Finset V} {u : V} {s : ℕ} {v : Fin (s + 1) → V}
    (hv_inj : Function.Injective v)
    (hv_ind : ∀ i j : Fin (s + 1), (pathGraph (s + 1)).Adj i j ↔ G.Adj (v i) (v j))
    (hv0 : v ⟨0, by omega⟩ = u) (w : V)
    (hw_adj : G.Adj (v ⟨s, by omega⟩) w)
    (hw_chord : ∀ i : Fin s, ¬ G.Adj (v (Fin.castSucc i)) w)
    (hw_vert : w ∉ Finset.univ.image v)
    (hw_X : ∀ i : Fin (s + 1), w ∉ X (v i)) :
    let v' : Fin (s + 2) → V := fun i ↦ if hi : i.1 < s + 1 then v ⟨i.1, hi⟩ else w
    Function.Injective v' ∧
      (∀ i j : Fin (s + 2), (pathGraph (s + 2)).Adj i j ↔ G.Adj (v' i) (v' j)) ∧
      v' ⟨0, by omega⟩ = u ∧
      (∀ i : Fin (s + 1), v' ⟨s + 1, by omega⟩ ∉ X (v' (Fin.castSucc i))) := by
  intro v'
  have hv'_lt : ∀ (i : Fin (s + 2)) (hi : i.1 < s + 1), v' i = v ⟨i.1, hi⟩ :=
    fun i hi ↦ by simp only [v', hi, ↓reduceDIte]
  have hv'_last : v' ⟨s + 1, by omega⟩ = w := by simp [v']
  have hv'_inj : Function.Injective v' := fun i j hij ↦ by
    by_cases hi : i.1 < s + 1 <;> by_cases hj : j.1 < s + 1
    · simp only [v', hi, hj, ↓reduceDIte] at hij; exact Fin.ext (Fin.mk.inj (hv_inj hij))
    · simp only [v', hi, hj, ↓reduceDIte] at hij
      exact False.elim (hw_vert (hij ▸ mem_image_of_mem v (mem_univ (⟨i.1, hi⟩ : Fin (s + 1)))))
    · simp only [v', hi, hj, ↓reduceDIte] at hij
      exact False.elim (hw_vert (hij.symm ▸
        mem_image_of_mem v (mem_univ (⟨j.1, hj⟩ : Fin (s + 1)))))
    · exact Fin.ext (by omega)
  have hstep : ∀ (q : Fin (s + 1)) (j : Fin (s + 2)), ¬ j.1 < s + 1 →
      ((pathGraph (s + 2)).Adj ⟨q.1, by omega⟩ j ↔ G.Adj (v q) w) := fun q j hj ↦ by
    have hj_val : j.1 = s + 1 := by omega
    rw [pathGraph_adj]
    by_cases hqs : q.1 = s
    · rw [show q = ⟨s, by omega⟩ from Fin.ext hqs]
      exact ⟨fun _ ↦ hw_adj, fun _ ↦ Or.inl (by dsimp; omega)⟩
    · have hq_lt : q.1 < s := by have := q.2; omega
      have hnad : ¬ G.Adj (v q) w :=
        (Fin.ext rfl : q = Fin.castSucc ⟨q.1, hq_lt⟩) ▸ hw_chord ⟨q.1, hq_lt⟩
      exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ False.elim (hnad h)⟩
  refine ⟨hv'_inj, fun i j ↦ ?_, by rw [hv'_lt ⟨0, by omega⟩ (Nat.zero_lt_succ s)]; exact hv0,
    fun i ↦ ?_⟩
  · by_cases hi : i.1 < s + 1 <;> by_cases hj : j.1 < s + 1
    · rw [hv'_lt i hi, hv'_lt j hj, ← hv_ind ⟨i.1, hi⟩ ⟨j.1, hj⟩]; simp [pathGraph_adj]
    · have hj_eq : j = ⟨s + 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [hv'_lt i hi, hj_eq, hv'_last]
      exact hstep ⟨i.1, hi⟩ ⟨s + 1, by omega⟩ (Nat.lt_irrefl _)
    · have hi_eq : i = ⟨s + 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [hv'_lt j hj, hi_eq, hv'_last, (pathGraph (s + 2)).adj_comm, G.adj_comm]
      exact hstep ⟨j.1, hj⟩ ⟨s + 1, by omega⟩ (Nat.lt_irrefl _)
    · have hij_eq : i = j := Fin.ext (by have hi2 := i.2; have hj2 := j.2; omega)
      rw [hij_eq]; simp
  · rw [hv'_last, hv'_lt (Fin.castSucc i) i.2]; exact hw_X i

private lemma card_goodPathTuples_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K ε β t : ℝ} {ℓ : ℕ}
    (hK : 0 < K) (hreg : G.IsMaxMinRegular K)
    (hX_lt : ∀ w : V, (#(Finset.univ.filter fun v ↦
      ε * K * G.averageDegree < (#((G.neighborFinset w).filter (G.Adj v)) : ℝ)) : ℝ) < β * t)
    (hβt_s1 : β * t ≤ G.averageDegree / (2 * K))
    (hε_step : (ℓ : ℝ) * (ε * K * G.averageDegree) ≤ G.averageDegree / (8 * K))
    (hℓ_step : (ℓ : ℝ) ≤ G.averageDegree / (8 * K))
    (hβt_step : (ℓ : ℝ) * (β * t) ≤ G.averageDegree / (4 * K)) (u : V) :
    ∀ s : ℕ, 1 ≤ s → s ≤ ℓ → (G.averageDegree / (2 * K)) ^ s ≤
        (#(Finset.univ.filter fun v : Fin (s + 1) → V ↦
          Function.Injective v ∧
          (∀ i j : Fin (s + 1), (pathGraph (s + 1)).Adj i j ↔ G.Adj (v i) (v j)) ∧
          v ⟨0, by omega⟩ = u ∧
          (∀ i : Fin s, v ⟨s, by omega⟩ ∉
            Finset.univ.filter fun z ↦
              ε * K * G.averageDegree <
                (#((G.neighborFinset (v (Fin.castSucc i))).filter (G.Adj z)) : ℝ))) : ℝ) := by
  let d := G.averageDegree
  let X (w : V) : Finset V := Finset.univ.filter fun z ↦
    ε * K * d < (#((G.neighborFinset w).filter (G.Adj z)) : ℝ)
  let Good (s : ℕ) : Finset (Fin (s + 1) → V) :=
    Finset.univ.filter fun v : Fin (s + 1) → V ↦
      Function.Injective v ∧
      (∀ i j : Fin (s + 1), (pathGraph (s + 1)).Adj i j ↔ G.Adj (v i) (v j)) ∧
      v ⟨0, by omega⟩ = u ∧
      ∀ i : Fin s, v ⟨s, by omega⟩ ∉ X (v (Fin.castSucc i))
  have _ : Nonempty V := ⟨u⟩
  intro s
  induction s with
  | zero => intro hs1; omega
  | succ s ih =>
    intro _ hs_le
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · let Cand₁ : Finset V := G.neighborFinset u \ X u
      have hCand₁_card : d / (2 * K) ≤ (#Cand₁ : ℝ) := by
        have hpart : #(G.neighborFinset u) ≤ #Cand₁ + #(X u) := by
          have hsub : G.neighborFinset u ⊆ Cand₁ ∪ X u := by
            dsimp only [Cand₁]; rw [sdiff_union_self_eq_union]; exact subset_union_left
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hpartR : (G.degree u : ℝ) ≤ (#Cand₁ : ℝ) + (#(X u) : ℝ) := by
          rw [← card_neighborFinset_eq_degree]; exact_mod_cast hpart
        have hdeg_ge : d / K ≤ (G.degree u : ℝ) := hreg.div_le_degree hK u
        have hdK2 : d / K = 2 * (d / (2 * K)) := by ring
        have hX_u : (#(X u) : ℝ) < β * t := hX_lt u
        dsimp only [d] at *; linarith
      have hinj_le : #Cand₁ ≤ #(Good 1) := by
        refine card_le_card_of_injOn (fun w (i : Fin 2) ↦ if i.1 = 0 then u else w)
          (fun w hw ↦ ?_) (fun w₁ _ w₂ _ heq ↦ by simpa using congrFun heq 1)
        obtain ⟨hw_adj, hw_notX⟩ := mem_sdiff.mp hw
        rw [mem_neighborFinset] at hw_adj
        have huw : u ≠ w := G.ne_of_adj hw_adj
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_, ?_, rfl, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact False.elim (huw (by simpa using hij))
          · exact False.elim (huw.symm (by simpa using hij))
          · rfl
        · intro i j
          fin_cases i <;> fin_cases j
          · simp
          · simp [pathGraph_adj, hw_adj]
          · simp [pathGraph_adj, hw_adj.symm]
          · simp
        · intro i; fin_cases i; simpa using hw_notX
      rw [pow_one]
      exact hCand₁_card.trans (Nat.cast_le.mpr hinj_le)
    · have hih := ih hs_pos (Nat.le_of_succ_le hs_le)
      let Ycand (v : Fin (s + 1) → V) : Finset V :=
        G.neighborFinset (v ⟨s, by omega⟩) \
          (((Finset.univ : Finset (Fin s)).biUnion fun i ↦
              (G.neighborFinset (v ⟨s, by omega⟩)).filter (G.Adj (v (Fin.castSucc i)))) ∪
            Finset.univ.image v ∪
            ((Finset.univ : Finset (Fin (s + 1))).biUnion fun i ↦ X (v i)))
      have hY_ge : ∀ v ∈ Good s, d / (2 * K) ≤ (#(Ycand v) : ℝ) := by
        intro v hv
        obtain ⟨_, ⟨_, _, _, hv_noX⟩⟩ := mem_filter.mp hv
        let vend := v ⟨s, by omega⟩
        let B₁ := (Finset.univ : Finset (Fin s)).biUnion fun i ↦
          (G.neighborFinset vend).filter (G.Adj (v (Fin.castSucc i)))
        let B₂ := Finset.univ.image v
        let B₃ := (Finset.univ : Finset (Fin (s + 1))).biUnion fun i ↦ X (v i)
        have hB₁ : (#B₁ : ℝ) ≤ d / (8 * K) := by
          have h1 : (#B₁ : ℝ) ≤ ∑ i : Fin s,
              (#((G.neighborFinset vend).filter (G.Adj (v (Fin.castSucc i)))) : ℝ) := by
            exact_mod_cast card_biUnion_le
          have h2 : ∀ i : Fin s,
              (#((G.neighborFinset vend).filter (G.Adj (v (Fin.castSucc i)))) : ℝ) ≤
                ε * K * d := by
            intro i
            have hcomm : (G.neighborFinset vend).filter (G.Adj (v (Fin.castSucc i))) =
                (G.neighborFinset (v (Fin.castSucc i))).filter (G.Adj vend) := by
              ext z; simp [mem_neighborFinset, G.adj_comm, and_comm]
            rw [hcomm]; by_contra! hgt; exact hv_noX i (mem_filter.mpr ⟨mem_univ _, hgt⟩)
          have h3 : (∑ i : Fin s,
              (#((G.neighborFinset vend).filter (G.Adj (v (Fin.castSucc i)))) : ℝ)) ≤
              (s : ℝ) * (ε * K * d) := (Finset.sum_le_sum fun i _ ↦ h2 i).trans_eq (by simp)
          have h4 : (s : ℝ) * (ε * K * d) ≤ (ℓ : ℝ) * (ε * K * d) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
              ((Nat.cast_nonneg _).trans (h2 ⟨0, hs_pos⟩))
          dsimp only [d] at *; linarith
        have hB₂ : (#B₂ : ℝ) ≤ d / (8 * K) := by
          have h1 : #B₂ ≤ s + 1 := card_image_le.trans_eq (by simp)
          exact (Nat.cast_le.mpr h1).trans ((Nat.cast_le.mpr hs_le).trans hℓ_step)
        have hB₃ : (#B₃ : ℝ) ≤ d / (4 * K) := by
          have h1 : (#B₃ : ℝ) ≤ ∑ i : Fin (s + 1), (#(X (v i)) : ℝ) := by
            exact_mod_cast card_biUnion_le
          have h2 : (∑ i : Fin (s + 1), (#(X (v i)) : ℝ)) ≤ ((s + 1 : ℕ) : ℝ) * (β * t) :=
            (Finset.sum_le_sum fun i _ ↦ (hX_lt (v i)).le).trans_eq (by simp)
          have h3 : ((s + 1 : ℕ) : ℝ) * (β * t) ≤ (ℓ : ℝ) * (β * t) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs_le)
              ((Nat.cast_nonneg _).trans (hX_lt u).le)
          dsimp only [d] at *; linarith
        have hpart : #(G.neighborFinset vend) ≤ #(Ycand v) + #(B₁ ∪ B₂ ∪ B₃) := by
          have hsub : G.neighborFinset vend ⊆ Ycand v ∪ (B₁ ∪ B₂ ∪ B₃) := by
            dsimp only [Ycand, B₁, B₂, B₃, vend]
            rw [sdiff_union_self_eq_union]; exact subset_union_left
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hunion : #(B₁ ∪ B₂ ∪ B₃) ≤ #B₁ + #B₂ + #B₃ :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
        have hnat : G.degree vend ≤ #(Ycand v) + #B₁ + #B₂ + #B₃ := by
          rw [← card_neighborFinset_eq_degree]; omega
        have hpartR : (G.degree vend : ℝ) ≤
            (#(Ycand v) : ℝ) + (#B₁ : ℝ) + (#B₂ : ℝ) + (#B₃ : ℝ) := by exact_mod_cast hnat
        have hdeg_ge : d / K ≤ (G.degree vend : ℝ) := hreg.div_le_degree hK vend
        have hdK8 : d / K = d / (2 * K) + 2 * (d / (8 * K)) + d / (4 * K) := by ring
        linarith
      let Sig := (Good s).sigma Ycand
      have hSig_le : #Sig ≤ #(Good (s + 1)) := by
        refine card_le_card_of_injOn
          (fun p (i : Fin (s + 2)) ↦ if hi : i.1 < s + 1 then p.1 ⟨i.1, hi⟩ else p.2)
          (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
        · obtain ⟨hv_mem, hw_mem⟩ := mem_sigma.mp hp
          obtain ⟨_, hv_inj, hv_ind, hv0, _⟩ := mem_filter.mp hv_mem
          obtain ⟨hw_nb, hw_not_bad⟩ := mem_sdiff.mp hw_mem
          rw [mem_neighborFinset] at hw_nb
          simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_filter, mem_neighborFinset,
            mem_image, not_or, not_exists] at hw_not_bad
          obtain ⟨⟨hno_chord, hno_vert⟩, hno_X⟩ := hw_not_bad
          have hext := isGoodPathTuple_extend G hv_inj hv_ind hv0 p.2 hw_nb
            (fun i hadj ↦ hno_chord i ⟨hw_nb, hadj⟩)
            (fun hmem ↦ by obtain ⟨j, _, hj⟩ := mem_image.mp hmem; exact hno_vert j hj) hno_X
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hext⟩)
        · have hv_eq : p₁.1 = p₂.1 := by ext j; simpa [j.2] using congrFun heq ⟨j.1, by omega⟩
          have hw_eq : p₁.2 = p₂.2 := by simpa using congrFun heq ⟨s + 1, by omega⟩
          cases p₁; cases p₂; dsimp at hv_eq hw_eq; subst hv_eq hw_eq; rfl
      have hd2K_nonneg : 0 ≤ d / (2 * K) := by have := G.averageDegree_nonneg; positivity
      calc (d / (2 * K)) ^ (s + 1)
          = (d / (2 * K)) ^ s * (d / (2 * K)) := pow_succ _ s
        _ ≤ (#(Good s) : ℝ) * (d / (2 * K)) := mul_le_mul_of_nonneg_right hih hd2K_nonneg
        _ = ∑ _v ∈ Good s, (d / (2 * K)) := by simp
        _ ≤ ∑ v ∈ Good s, (#(Ycand v) : ℝ) := Finset.sum_le_sum hY_ge
        _ = (#Sig : ℝ) := by simp [Sig, card_sigma]
        _ ≤ (#(Good (s + 1)) : ℝ) := Nat.cast_le.mpr hSig_le

/-- **Induced Path Lower Bound**: for `0 < K` and `1 ≤ ℓ`, under the
parameter hierarchy `1 / C ≪ 1 / β ≪ ε ≪ 1 / K, 1 / ℓ`, every finite `K`-almost-regular
`(1 - ε, β * t)`-locally sparse graph `G` with `G.averageDegree ≥ 2 * C * t` contains at least
`|V| * G.averageDegree ^ ℓ / (2 ^ (ℓ + 1) * K ^ ℓ)` unordered induced `ℓ`-paths
(`inducedPathFinsets G ℓ`). -/
theorem exists_card_inducedPathFinsets_ge
    {K : ℝ} (hK : 0 < K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, β₀ ≤ β →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {C : ℝ}, C₀ ≤ C →
          ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
            G.IsMaxMinRegular K →
            G.IsLocallySparse (1 - ε) (β * t) →
            2 * C * t ≤ G.averageDegree →
            (Fintype.card V : ℝ) * G.averageDegree ^ ℓ / ((2 : ℝ) ^ (ℓ + 1) * K ^ ℓ) ≤
              (#(inducedPathFinsets G ℓ) : ℝ) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let ε₀ : ℝ := min (1 / 2) (1 / (8 * (ℓ : ℝ) * K ^ 2))
  refine ⟨ε₀, lt_min (by norm_num) (by positivity), fun {ε} hε0 hε_ub ↦ ?_⟩
  refine ⟨1, zero_lt_one, fun {β} hβ1 ↦ ?_⟩
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ1
  let C₀ : ℝ := 4 * (ℓ : ℝ) * K * β
  refine ⟨C₀, by positivity, fun {C} hC_lb {V} _ G _ {t} hreg hsparse hd_lb ↦ ?_⟩
  cases isEmpty_or_nonempty V
  · simp
  · classical
    let d := G.averageDegree
    rcases eq_or_lt_of_le G.averageDegree_nonneg with hd0 | hd_pos
    · rw [← hd0, zero_pow (by omega), mul_zero, zero_div]; exact Nat.cast_nonneg _
    · have he_pos : 0 < #G.edgeFinset := by
        by_contra he0
        have h0 : #G.edgeFinset = 0 := by omega
        rw [G.averageDegree_def, h0] at hd_pos; simp at hd_pos
      obtain ⟨e₀, he₀⟩ := card_pos.mp he_pos
      rcases e₀ with ⟨a₀, b₀⟩
      have hε_half : ε ≤ 1 / 2 := hε_ub.trans (min_le_left _ _)
      have hβt_gt1 : 1 < β * t :=
        hsparse.one_lt_of_adj (by linarith : 0 < 1 - ε) (mem_edgeFinset.mp he₀)
      have hβt_pos : 0 < β * t := by linarith
      have ht_pos : 0 < t := pos_of_mul_pos_right hβt_pos hβ_pos.le
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
      have hβK_le_C : β * K ≤ C := by
        have h1 : 1 * (β * K) ≤ (4 * (ℓ : ℝ)) * (β * K) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 : (4 * (ℓ : ℝ)) * (β * K) = C₀ := by dsimp [C₀]; ring
        linarith
      have hβt_le_d2K : β * t ≤ d / (2 * K) := by
        rw [le_div_iff₀ (by positivity)]
        calc β * t * (2 * K) = 2 * (β * K) * t := by ring
          _ ≤ 2 * C * t := by gcongr
          _ ≤ d := hd_lb
      have hβt_le_dK : β * t ≤ d / K :=
        hβt_le_d2K.trans (div_le_div_of_nonneg_left hd_pos.le hK (by linarith))
      have hε_step : (ℓ : ℝ) * (ε * K * d) ≤ d / (8 * K) := by
        have h2 : ε * (8 * (ℓ : ℝ) * K ^ 2) ≤ 1 :=
          (le_div_iff₀ (by positivity)).mp (hε_ub.trans (min_le_right _ _))
        rw [le_div_iff₀ (by positivity)]
        calc (ℓ : ℝ) * (ε * K * d) * (8 * K) = (ε * (8 * (ℓ : ℝ) * K ^ 2)) * d := by ring
          _ ≤ 1 * d := mul_le_mul_of_nonneg_right h2 hd_pos.le
          _ = d := one_mul d
      have hℓ_step : (ℓ : ℝ) ≤ d / (8 * K) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (ℓ : ℝ) * (8 * K) * 1 ≤ (ℓ : ℝ) * (8 * K) * (β * t) :=
          mul_le_mul_of_nonneg_left hβt_gt1.le (by positivity)
        have h2 : (ℓ : ℝ) * (8 * K) * (β * t) = 2 * C₀ * t := by dsimp [C₀]; ring
        have h3 : 2 * C₀ * t ≤ 2 * C * t := by gcongr
        linarith
      have hβt_step : (ℓ : ℝ) * (β * t) ≤ d / (4 * K) := by
        rw [le_div_iff₀ (by positivity)]
        calc (ℓ : ℝ) * (β * t) * (4 * K) = C₀ * t := by dsimp [C₀]; ring
          _ ≤ 2 * C * t := by
              linarith [mul_pos (show 0 < C₀ by positivity) ht_pos,
                mul_le_mul_of_nonneg_right hC_lb ht_pos.le]
          _ ≤ d := hd_lb
      have hX_lt : ∀ u : V,
          (#(Finset.univ.filter fun v ↦
            ε * K * d < (#((G.neighborFinset u).filter (G.Adj v)) : ℝ)) : ℝ) < β * t := by
        intro u
        have htW : β * t ≤ (#(G.neighborFinset u) : ℝ) := by
          rw [card_neighborFinset_eq_degree]; exact hβt_le_dK.trans (hreg.div_le_degree hK u)
        refine hsparse.card_lt_of_forall_many_neighbors htW hβt_pos fun v hv ↦ ?_
        have hdeg_le : (#(G.neighborFinset u) : ℝ) ≤ K * d := by
          rw [card_neighborFinset_eq_degree]; exact hreg.degree_le_mul_averageDegree u
        have hmul : (1 - (1 - ε)) * (#(G.neighborFinset u) : ℝ) ≤ ε * K * d := by
          rw [show 1 - (1 - ε) = ε by ring]
          exact (mul_le_mul_of_nonneg_left hdeg_le hε0.le).trans_eq (by ring)
        exact hmul.trans_lt (mem_filter.mp hv).2
      let GoodU (u : V) : Finset (Fin (ℓ + 1) → V) :=
        Finset.univ.filter fun v : Fin (ℓ + 1) → V ↦
          Function.Injective v ∧
          (∀ i j : Fin (ℓ + 1), (pathGraph (ℓ + 1)).Adj i j ↔ G.Adj (v i) (v j)) ∧
          v ⟨0, by omega⟩ = u ∧
          (∀ i : Fin ℓ, v ⟨ℓ, by omega⟩ ∉
            Finset.univ.filter fun z ↦
              ε * K * d < (#((G.neighborFinset (v (Fin.castSucc i))).filter (G.Adj z)) : ℝ))
      let AllGood := (Finset.univ : Finset V).sigma GoodU
      have hAllGood_ge : (Fintype.card V : ℝ) * (d / (2 * K)) ^ ℓ ≤ (#AllGood : ℝ) := by
        calc (Fintype.card V : ℝ) * (d / (2 * K)) ^ ℓ
            = ∑ _u : V, (d / (2 * K)) ^ ℓ := by simp
          _ ≤ ∑ u : V, (#(GoodU u) : ℝ) :=
              Finset.sum_le_sum fun u _ ↦
                card_goodPathTuples_ge G hK hreg hX_lt hβt_le_d2K hε_step hℓ_step
                  hβt_step u ℓ hℓ le_rfl
          _ = (#AllGood : ℝ) := by simp [AllGood, card_sigma]
      have hfin_emb : Finite (pathGraph (ℓ + 1) ↪g G) :=
        Finite.of_injective (fun f : pathGraph (ℓ + 1) ↪g G ↦ (f : Fin (ℓ + 1) → V))
          DFunLike.coe_injective
      have hAllGood_le_emb : #AllGood ≤ Nat.card (pathGraph (ℓ + 1) ↪g G) := by
        rw [show #AllGood = Nat.card AllGood by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
        refine Nat.card_le_card_of_injective
          (fun p : AllGood ↦
            let hp := (mem_filter.mp (mem_sigma.mp p.2).2).2
            (⟨⟨p.1.2, hp.1⟩, fun {i j} ↦ (hp.2.1 i j).symm⟩ : pathGraph (ℓ + 1) ↪g G))
          fun p₁ p₂ heq ↦ ?_
        have hv_eq : p₁.1.2 = p₂.1.2 :=
          funext fun i ↦ congrFun (congrArg DFunLike.coe heq) i
        have hu₁ : p₁.1.2 ⟨0, by omega⟩ = p₁.1.1 :=
          (mem_filter.mp (mem_sigma.mp p₁.2).2).2.2.2.1
        have hu₂ : p₂.1.2 ⟨0, by omega⟩ = p₂.1.1 :=
          (mem_filter.mp (mem_sigma.mp p₂.2).2).2.2.2.1
        have hu_eq : p₁.1.1 = p₂.1.1 := hu₁.symm.trans ((congrFun hv_eq _).trans hu₂)
        rcases p₁ with ⟨⟨u₁, v₁⟩, hp₁⟩; rcases p₂ with ⟨⟨u₂, v₂⟩, hp₂⟩
        dsimp at hu_eq hv_eq; subst hu_eq hv_eq; rfl
      have h2_card : (Fintype.card V : ℝ) * (d / (2 * K)) ^ ℓ ≤
          2 * (#(inducedPathFinsets G ℓ) : ℝ) := by
        have h1 : (#AllGood : ℝ) ≤ (Nat.card (pathGraph (ℓ + 1) ↪g G) : ℝ) :=
          Nat.cast_le.mpr hAllGood_le_emb
        rw [natCard_pathGraph_embedding G hℓ, Nat.cast_mul, Nat.cast_ofNat] at h1
        exact hAllGood_ge.trans h1
      have hrew : (Fintype.card V : ℝ) * d ^ ℓ / ((2 : ℝ) ^ (ℓ + 1) * K ^ ℓ) =
          ((Fintype.card V : ℝ) * (d / (2 * K)) ^ ℓ) / 2 := by
        rw [div_pow, mul_pow, pow_succ (2 : ℝ) ℓ]; field_simp [hK.ne']
      rw [hrew]; linarith

end PathNumberLowerBound

end Papers.arxiv_2411_12659
