module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Tsianna
   Dominguez, Mrinal Kanti Roychowdhury, "Conditional quantization for uniform distributions on
   line segments and regular polygons", arXiv:2402.08036, https://arxiv.org/abs/2402.08036.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08036.Segment

/-!
# Conditional Quantization on `[0, 1]` with an Equidistant Conditional Set

Formalization of Section 4 of Biteng–Caguiat–Dominguez–Roychowdhury: conditional
optimal sets of $n$-points ($n \ge k$) and the $n$th conditional quantization errors for the
uniform distribution `uniformIcc 0 1` with respect to the equidistant conditional set
$\beta_k = \{j / k : 1 \le j \le k\}$.

## Main declarations

- `Papers.arxiv_2402_08036.equidistBeta`, `Papers.arxiv_2402_08036.equidistSubIcc`:
  the equidistant conditional set $\beta_k = \{j / k : 1 \le j \le k\}$ and subintervals
  $J_{k,j} = [(j - 1) / k, j / k]$.
- `Papers.arxiv_2402_08036.equidistCodebook`, `Papers.arxiv_2402_08036.equidistDistortion`:
  the piecewise optimal codebook on $J_{k,1}, \dots, J_{k,k}$ and distortion formula
  `\eqref{eqMe5}`.
- `Papers.arxiv_2402_08036.distortion_equidistCodebook`,
  `Papers.arxiv_2402_08036.equidist_optimalSet_eq`,
  `Papers.arxiv_2402_08036.exists_isCondOptimalSet_equidist`: characterization (`\eqref{eqMe3}`,
  `\eqref{eqMe4}`, `\eqref{eqMe5}`) and existence of conditional optimal sets for $n \ge k$.
- `Papers.arxiv_2402_08036.isCondOptimalSet_equidistBeta`,
  `Papers.arxiv_2402_08036.eq_equidistBeta_of_isCondOptimalSet`,
  `Papers.arxiv_2402_08036.condQuantError_equidistBeta`: Proposition 4.1.

## Source correspondence

Corresponds to `main.tex` (Section 4, lines 534–560):
- Equations `\eqref{eq90}`, `\eqref{eqMe3}`, `\eqref{eqMe4}`, `\eqref{eqMe5}`:
  `equidistBeta`, `equidistSubIcc`, `equidistCodebook`, `equidistDistortion`,
  `distortion_equidistCodebook`, `equidist_optimalSet_eq`.
- Proposition `\label{propMe0}`: `isCondOptimalSet_equidistBeta`,
  `eq_equidistBeta_of_isCondOptimalSet`, `condQuantError_equidistBeta`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_08036

section EquidistantSetup

/-- The equidistant conditional set $\beta_k = \{j / k : 1 \le j \le k\} \subseteq [0, 1]$. -/
noncomputable def equidistBeta (k : ℕ) : Finset ℝ :=
  (Finset.Icc 1 k).image (fun j : ℕ ↦ (j : ℝ) / k)

/-- Definitional unfolding of `equidistBeta`. -/
theorem equidistBeta_def (k : ℕ) :
    equidistBeta k = (Finset.Icc 1 k).image (fun j : ℕ ↦ (j : ℝ) / k) := rfl

/-- Membership characterization for `equidistBeta k`. -/
theorem mem_equidistBeta_iff (k : ℕ) (x : ℝ) :
    x ∈ equidistBeta k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ (j : ℝ) / k = x := by
  simp only [equidistBeta_def, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨j, ⟨h1, h2⟩, hx⟩ ↦ ⟨j, h1, h2, hx⟩, fun ⟨j, h1, h2, hx⟩ ↦ ⟨j, ⟨h1, h2⟩, hx⟩⟩

/-- Cardinality of `equidistBeta k` equals `k` for `1 ≤ k`. -/
@[simp, grind =]
theorem card_equidistBeta {k : ℕ} (hk : 1 ≤ k) : (equidistBeta k).card = k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinj : Function.Injective (fun j : ℕ ↦ (j : ℝ) / k) := fun a b hab ↦
    Nat.cast_injective ((div_left_inj₀ hk_pos.ne').mp hab)
  rw [equidistBeta_def, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  omega

/-- `equidistBeta k` is nonempty when `1 ≤ k`. -/
theorem equidistBeta_nonempty {k : ℕ} (hk : 1 ≤ k) : (equidistBeta k).Nonempty :=
  Finset.card_pos.mp (by rw [card_equidistBeta hk]; omega)

/-- Every element of `equidistBeta k` lies in `[0, 1]` when `1 ≤ k`. -/
theorem equidistBeta_subset_Icc {k : ℕ} (hk : 1 ≤ k) :
    (equidistBeta k : Set ℝ) ⊆ Set.Icc 0 1 := by
  intro x hx
  rw [Finset.mem_coe, mem_equidistBeta_iff] at hx
  obtain ⟨j, _, hjk, rfl⟩ := hx
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  exact ⟨div_nonneg (Nat.cast_nonneg j) hk_pos.le, (div_le_one hk_pos).mpr hj_le⟩

/-- For any `j : Fin k`, the right endpoint `((j : ℝ) + 1) / k` lies in `equidistBeta k`. -/
theorem fin_succ_div_mem_equidistBeta {k : ℕ} (j : Fin k) :
    ((j : ℝ) + 1) / k ∈ equidistBeta k := by
  rw [mem_equidistBeta_iff]
  refine ⟨j.1 + 1, by omega, j.isLt, ?_⟩
  push_cast
  ring

/-- For `j : Fin k` with `1 ≤ j.1`, the left endpoint `(j : ℝ) / k` lies in `equidistBeta k`. -/
theorem fin_div_mem_equidistBeta {k : ℕ} {j : Fin k} (hj : 1 ≤ j.1) :
    (j : ℝ) / k ∈ equidistBeta k := by
  rw [mem_equidistBeta_iff]
  exact ⟨j.1, hj, j.isLt.le, rfl⟩

/-- The $j$-th subinterval $J_{k, j} = [(j - 1) / k, j / k]$. -/
noncomputable def equidistSubIcc (k j : ℕ) : Set ℝ :=
  Set.Icc (((j : ℝ) - 1) / k) ((j : ℝ) / k)

/-- Definitional unfolding of `equidistSubIcc`. -/
theorem equidistSubIcc_def (k j : ℕ) :
    equidistSubIcc k j = Set.Icc (((j : ℝ) - 1) / k) ((j : ℝ) / k) := rfl

/-- For `j : Fin k`, `equidistSubIcc k (j.1 + 1)` is `Set.Icc ((j : ℝ) / k) (((j : ℝ) + 1) / k)`. -/
theorem equidistSubIcc_succ (k : ℕ) (j : Fin k) :
    equidistSubIcc k (j.1 + 1) = Set.Icc ((j : ℝ) / k) (((j : ℝ) + 1) / k) := by
  rw [equidistSubIcc_def]
  push_cast
  congr 1
  ring

/-- Each subinterval `equidistSubIcc k (j.1 + 1)` is contained in `Set.Icc 0 1` when `1 ≤ k`. -/
theorem equidistSubIcc_subset_Icc {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    equidistSubIcc k (j.1 + 1) ⊆ Set.Icc 0 1 := by
  rw [equidistSubIcc_succ]
  intro x hx
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast j.isLt
  push_cast at hj1
  exact ⟨(div_nonneg (Nat.cast_nonneg j.1) hk_pos.le).trans hx.1,
    hx.2.trans ((div_le_one hk_pos).mpr hj1)⟩

/-- Optimal grid piece on the $(j + 1)$-th subinterval $J_{k, j+1}$ (`gridRightSet` on $J_{k, 1}$,
`gridBothSet` on $J_{k, j+1}$ for $j \ge 1$). -/
noncomputable def equidistPiece (k : ℕ) (counts : Fin k → ℕ) (j : Fin k) : Finset ℝ :=
  if j.1 = 0 then gridRightSet 0 (1 / (k : ℝ)) (counts j)
  else gridBothSet ((j : ℝ) / k) (((j : ℝ) + 1) / k) (counts j)

/-- Definitional unfolding of `equidistPiece`. -/
theorem equidistPiece_def (k : ℕ) (counts : Fin k → ℕ) (j : Fin k) :
    equidistPiece k counts j =
      if j.1 = 0 then gridRightSet 0 (1 / (k : ℝ)) (counts j)
      else gridBothSet ((j : ℝ) / k) (((j : ℝ) + 1) / k) (counts j) := rfl

/-- On `j.1 = 0`, `equidistPiece k counts j` is `gridRightSet 0 (1 / k) (counts j)`. -/
theorem equidistPiece_zero {k : ℕ} (counts : Fin k → ℕ) {j : Fin k} (hj : j.1 = 0) :
    equidistPiece k counts j = gridRightSet 0 (1 / (k : ℝ)) (counts j) :=
  ite_eq_left hj

/-- On `j.1 ≠ 0`, `equidistPiece k counts j` is `gridBothSet (j / k) ((j + 1) / k) (counts j)`. -/
theorem equidistPiece_of_ne_zero {k : ℕ} (counts : Fin k → ℕ) {j : Fin k} (hj : j.1 ≠ 0) :
    equidistPiece k counts j = gridBothSet ((j : ℝ) / k) (((j : ℝ) + 1) / k) (counts j) :=
  ite_eq_right hj

/-- Each piece `equidistPiece k counts j` lies in `equidistSubIcc k (j.1 + 1)`. -/
theorem equidistPiece_subset_subIcc {k : ℕ} (hk : 1 ≤ k) (counts : Fin k → ℕ) {j : Fin k}
    (hc0 : j.1 = 0 → 1 ≤ counts j) (hc1 : j.1 ≠ 0 → 2 ≤ counts j) :
    (equidistPiece k counts j : Set ℝ) ⊆ equidistSubIcc k (j.1 + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [equidistSubIcc_succ]
  by_cases hj : j.1 = 0
  · rw [equidistPiece_zero counts hj, hj]
    simp only [Nat.cast_zero, zero_div, zero_add]
    exact gridRightSet_subset_Icc (by positivity) (hc0 hj)
  · rw [equidistPiece_of_ne_zero counts hj]
    exact gridBothSet_subset_Icc (div_le_div_of_nonneg_right (by linarith) hk_pos.le) (hc1 hj)

/-- Right endpoint `((j : ℝ) + 1) / k` lies in `equidistPiece k counts j`. -/
theorem right_endpoint_mem_equidistPiece {k : ℕ} (counts : Fin k → ℕ) {j : Fin k}
    (hc0 : j.1 = 0 → 1 ≤ counts j) (hc1 : j.1 ≠ 0 → 2 ≤ counts j) :
    ((j : ℝ) + 1) / k ∈ equidistPiece k counts j := by
  by_cases hj : j.1 = 0
  · rw [equidistPiece_zero counts hj, hj]
    simp only [Nat.cast_zero, zero_add]
    exact right_mem_gridRightSet 0 (1 / (k : ℝ)) (hc0 hj)
  · rw [equidistPiece_of_ne_zero counts hj]
    exact right_mem_gridBothSet ((j : ℝ) / k) (((j : ℝ) + 1) / k) (hc1 hj)

/-- Left endpoint `(j : ℝ) / k` lies in `equidistPiece k counts j` when `j.1 ≠ 0`. -/
theorem left_endpoint_mem_equidistPiece_of_ne_zero {k : ℕ} (counts : Fin k → ℕ) {j : Fin k}
    (hj : j.1 ≠ 0) (hc : 1 ≤ counts j) :
    (j : ℝ) / k ∈ equidistPiece k counts j := by
  rw [equidistPiece_of_ne_zero counts hj]
  exact left_mem_gridBothSet ((j : ℝ) / k) (((j : ℝ) + 1) / k) hc

/-- Cardinality of `equidistPiece k counts j` equals `counts j`. -/
theorem card_equidistPiece {k : ℕ} (hk : 1 ≤ k) (counts : Fin k → ℕ) {j : Fin k}
    (hc0 : j.1 = 0 → 1 ≤ counts j) (hc1 : j.1 ≠ 0 → 2 ≤ counts j) :
    (equidistPiece k counts j).card = counts j := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  by_cases hj : j.1 = 0
  · rw [equidistPiece_zero counts hj]
    exact card_gridRightSet (by positivity) (hc0 hj)
  · rw [equidistPiece_of_ne_zero counts hj]
    exact card_gridBothSet (div_lt_div_of_pos_right (by linarith) hk_pos) (hc1 hj)

/-- Candidate codebook formed by gluing the optimal grids on $J_{k, 1}, \dots, J_{k, k}$. -/
noncomputable def equidistCodebook (k : ℕ) (counts : Fin k → ℕ) : Finset ℝ :=
  Finset.univ.biUnion (equidistPiece k counts)

/-- Definitional unfolding of `equidistCodebook`. -/
theorem equidistCodebook_def (k : ℕ) (counts : Fin k → ℕ) :
    equidistCodebook k counts = Finset.univ.biUnion (equidistPiece k counts) := rfl

/-- `equidistBeta k` is contained in `equidistCodebook k counts` for admissible `counts`. -/
theorem equidistBeta_subset_equidistCodebook {k : ℕ} (counts : Fin k → ℕ)
    (hc0 : ∀ j : Fin k, j.1 = 0 → 1 ≤ counts j) (hc1 : ∀ j : Fin k, j.1 ≠ 0 → 2 ≤ counts j) :
    equidistBeta k ⊆ equidistCodebook k counts := by
  intro x hx
  rw [mem_equidistBeta_iff] at hx
  obtain ⟨m, hm1, hmk, rfl⟩ := hx
  let j : Fin k := ⟨m - 1, by omega⟩
  have hcast : ((j : ℝ) + 1) / k = (m : ℝ) / k := by
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
    dsimp only [j]
    rw [this]
    ring
  rw [← hcast, equidistCodebook_def]
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
    right_endpoint_mem_equidistPiece counts (hc0 j) (hc1 j)⟩

/-- Every element of `equidistCodebook k counts` lies in `Set.Icc 0 1`. -/
theorem equidistCodebook_subset_Icc {k : ℕ} (hk : 1 ≤ k) (counts : Fin k → ℕ)
    (hc0 : ∀ j : Fin k, j.1 = 0 → 1 ≤ counts j) (hc1 : ∀ j : Fin k, j.1 ≠ 0 → 2 ≤ counts j) :
    (equidistCodebook k counts : Set ℝ) ⊆ Set.Icc 0 1 := by
  intro x hx
  rw [Finset.mem_coe, equidistCodebook_def, Finset.mem_biUnion] at hx
  obtain ⟨j, _, hxj⟩ := hx
  exact equidistSubIcc_subset_Icc hk j
    (equidistPiece_subset_subIcc hk counts (hc0 j) (hc1 j) hxj)

/-- Restricting `equidistCodebook k counts` to `equidistSubIcc k (j.1 + 1)` recovers
`equidistPiece k counts j`. -/
theorem equidistCodebook_filter_subIcc {k : ℕ} (hk : 1 ≤ k) (counts : Fin k → ℕ)
    (hc0 : ∀ j : Fin k, j.1 = 0 → 1 ≤ counts j) (hc1 : ∀ j : Fin k, j.1 ≠ 0 → 2 ≤ counts j)
    (j : Fin k) :
    @Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _)
        (equidistCodebook k counts) =
      equidistPiece k counts j := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  ext x
  simp only [Finset.mem_filter, equidistCodebook_def, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨i, hxi⟩, hxj⟩
    have hxi_sub := equidistPiece_subset_subIcc hk counts (hc0 i) (hc1 i) hxi
    rw [equidistSubIcc_succ] at hxi_sub hxj
    rcases Nat.lt_trichotomy i.1 j.1 with hij | hij | hij
    · have hi1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      have hx_eq : x = (j : ℝ) / k :=
        le_antisymm (hxi_sub.2.trans (div_le_div_of_nonneg_right hi1 hk_pos.le)) hxj.1
      have hj_ne : j.1 ≠ 0 := by omega
      rw [hx_eq]
      exact left_endpoint_mem_equidistPiece_of_ne_zero counts hj_ne (by have := hc1 j hj_ne; omega)
    · have hij_eq : i = j := Fin.ext hij
      rwa [← hij_eq]
    · have hj1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hij
      have hx_eq : x = ((j : ℝ) + 1) / k :=
        le_antisymm hxj.2 ((div_le_div_of_nonneg_right hj1 hk_pos.le).trans hxi_sub.1)
      rw [hx_eq]
      exact right_endpoint_mem_equidistPiece counts (hc0 j) (hc1 j)
  · intro hxj
    exact ⟨⟨j, hxj⟩, equidistPiece_subset_subIcc hk counts (hc0 j) (hc1 j) hxj⟩

private lemma card_biUnion_prefix_eq {k : ℕ} (hk : 1 ≤ k) (f : Fin k → Finset ℝ)
    (hf_sub : ∀ j : Fin k, (f j : Set ℝ) ⊆ equidistSubIcc k (j.1 + 1))
    (hf_right : ∀ j : Fin k, ((j : ℝ) + 1) / k ∈ f j)
    (hf_left : ∀ j : Fin k, j.1 ≠ 0 → (j : ℝ) / k ∈ f j) :
    ∀ m < k,
      ((Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m)).biUnion f).card + m =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m), (f j).card := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  intro m hm
  induction m with
  | zero =>
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ 0) = {⟨0, hk⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.singleton_biUnion, Finset.sum_singleton, add_zero]
  | succ m ih =>
    let jm : Fin k := ⟨m + 1, hm⟩
    let prev := Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m)
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ m + 1) = insert jm prev := by
      ext j
      simp only [prev, jm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hjm_not : jm ∉ prev := by simp [prev, jm]
    rw [hfilt, Finset.biUnion_insert, Finset.sum_insert hjm_not]
    let U := prev.biUnion f
    have hinter : U ∩ f jm = {((m : ℝ) + 1) / k} := by
      ext x
      simp only [U, prev, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, him, hxi⟩, hxj⟩
        have hxi_sub := hf_sub i hxi
        have hxj_sub := hf_sub jm hxj
        rw [equidistSubIcc_succ] at hxi_sub hxj_sub
        have hi1 : (i : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast (Nat.succ_le_succ him)
        have hjm_cast : (jm : ℝ) / k = ((m : ℝ) + 1) / k := by
          dsimp only [jm]; push_cast; rfl
        rw [hjm_cast] at hxj_sub
        exact le_antisymm (hxi_sub.2.trans (div_le_div_of_nonneg_right hi1 hk_pos.le)) hxj_sub.1
      · rintro rfl
        refine ⟨⟨⟨m, by omega⟩, le_rfl, hf_right ⟨m, by omega⟩⟩, ?_⟩
        have hjm_cast : ((m : ℝ) + 1) / k = (jm : ℝ) / k := by
          dsimp only [jm]; push_cast; rfl
        rw [hjm_cast]
        exact hf_left jm (by simp [jm])
    have hcard_u := Finset.card_union_add_card_inter (f jm) U
    dsimp only [U] at hcard_u
    rw [Finset.inter_comm, hinter, Finset.card_singleton] at hcard_u
    have hih := ih (by omega)
    change (prev.biUnion f).card + m = ∑ x ∈ prev, (f x).card at hih
    omega

/-- Cardinality identity `(equidistCodebook k counts).card + (k - 1) = ∑ j, counts j`. -/
theorem card_equidistCodebook_add {k : ℕ} (hk : 1 ≤ k) (counts : Fin k → ℕ)
    (hc0 : ∀ j : Fin k, j.1 = 0 → 1 ≤ counts j) (hc1 : ∀ j : Fin k, j.1 ≠ 0 → 2 ≤ counts j) :
    (equidistCodebook k counts).card + (k - 1) = ∑ j : Fin k, counts j := by
  have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ k - 1) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Nat.le_pred_of_lt j.isLt)
  have h := card_biUnion_prefix_eq hk (equidistPiece k counts)
    (fun j ↦ equidistPiece_subset_subIcc hk counts (hc0 j) (hc1 j))
    (fun j ↦ right_endpoint_mem_equidistPiece counts (hc0 j) (hc1 j))
    (fun j hj ↦ left_endpoint_mem_equidistPiece_of_ne_zero counts hj (by have := hc1 j hj; omega))
    (k - 1) (by omega)
  rw [hfilt, ← equidistCodebook_def] at h
  have hcards : ∑ j : Fin k, (equidistPiece k counts j).card = ∑ j : Fin k, counts j :=
    Finset.sum_congr rfl fun j _ ↦ card_equidistPiece hk counts (hc0 j) (hc1 j)
  omega

/-- Distortion value $V_{n_1, \dots, n_k}(P)$ in `\eqref{eqMe5}`. -/
noncomputable def equidistDistortion (k : ℕ) (counts : Fin k → ℕ) : ℝ :=
  if hk : 0 < k then
    1 / (3 * (k : ℝ) ^ 3 * (2 * (counts ⟨0, hk⟩ : ℝ) - 1) ^ 2) +
      ∑ j ∈ Finset.univ.erase ⟨0, hk⟩,
        1 / (12 * (k : ℝ) ^ 3 * ((counts j : ℝ) - 1) ^ 2)
  else 0

/-- Definitional unfolding of `equidistDistortion`. -/
theorem equidistDistortion_def (k : ℕ) (counts : Fin k → ℕ) :
    equidistDistortion k counts =
      if hk : 0 < k then
        1 / (3 * (k : ℝ) ^ 3 * (2 * (counts ⟨0, hk⟩ : ℝ) - 1) ^ 2) +
          ∑ j ∈ Finset.univ.erase ⟨0, hk⟩,
            1 / (12 * (k : ℝ) ^ 3 * ((counts j : ℝ) - 1) ^ 2)
      else 0 := rfl

/-- Unfolding of `equidistDistortion` when `0 < k`. -/
@[simp, grind =]
theorem equidistDistortion_of_pos {k : ℕ} (hk : 0 < k) (counts : Fin k → ℕ) :
    equidistDistortion k counts =
      1 / (3 * (k : ℝ) ^ 3 * (2 * (counts ⟨0, hk⟩ : ℝ) - 1) ^ 2) +
        ∑ j ∈ Finset.univ.erase ⟨0, hk⟩,
          1 / (12 * (k : ℝ) ^ 3 * ((counts j : ℝ) - 1) ^ 2) :=
  dite_eq_left hk

end EquidistantSetup

section EquidistantCharacterization

private lemma minSqDist_eq_filter_equidistSubIcc {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ}
    (hβS : equidistBeta k ⊆ S) (hsub : (S : Set ℝ) ⊆ Set.Icc 0 1) (j : Fin k)
    {t : ℝ} (ht : t ∈ equidistSubIcc k (j.1 + 1)) :
    minSqDist S t =
      minSqDist (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) S) t := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [equidistSubIcc_succ] at ht
  have hv_mem : ((j : ℝ) + 1) / k ∈ S := hβS (fin_succ_div_mem_equidistBeta j)
  have hfilt_ne : (S.filter (· ∈ equidistSubIcc k (j.1 + 1))).Nonempty := by
    refine ⟨((j : ℝ) + 1) / k, Finset.mem_filter.mpr ⟨hv_mem, ?_⟩⟩
    rw [equidistSubIcc_succ]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hk_pos.le, le_rfl⟩
  refine le_antisymm (minSqDist_mono hfilt_ne (Finset.filter_subset _ S) t) ?_
  rw [le_minSqDist_iff ⟨((j : ℝ) + 1) / k, hv_mem⟩]
  intro p hp
  by_cases hlt_left : p < (j : ℝ) / k
  · have hj_pos : 1 ≤ j.1 := by
      by_contra hj0
      push Not at hj0
      have hj_eq : j.1 = 0 := by omega
      have hp0 := (hsub hp).1
      rw [hj_eq, Nat.cast_zero, zero_div] at hlt_left
      linarith
    have htu : dist t ((j : ℝ) / k) ^ 2 ≤ dist t p ^ 2 := by
      rw [Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
      nlinarith [ht.1]
    have hu_filt : (j : ℝ) / k ∈ S.filter (· ∈ equidistSubIcc k (j.1 + 1)) := by
      refine Finset.mem_filter.mpr ⟨hβS (fin_div_mem_equidistBeta hj_pos), ?_⟩
      rw [equidistSubIcc_succ]
      exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hk_pos.le⟩
    exact (minSqDist_le hu_filt t).trans htu
  · push Not at hlt_left
    by_cases hle_right : p ≤ ((j : ℝ) + 1) / k
    · exact minSqDist_le (Finset.mem_filter.mpr
        ⟨hp, by rw [equidistSubIcc_succ]; exact ⟨hlt_left, hle_right⟩⟩) t
    · push Not at hle_right
      have htv : dist t (((j : ℝ) + 1) / k) ^ 2 ≤ dist t p ^ 2 := by
        rw [Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
        nlinarith [ht.2]
      have hv_filt : ((j : ℝ) + 1) / k ∈ S.filter (· ∈ equidistSubIcc k (j.1 + 1)) := by
        refine Finset.mem_filter.mpr ⟨hv_mem, ?_⟩
        rw [equidistSubIcc_succ]
        exact ⟨div_le_div_of_nonneg_right (by linarith) hk_pos.le, le_rfl⟩
      exact (minSqDist_le hv_filt t).trans htv

private lemma integral_prefix_equidist {k : ℕ} {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ m ≤ k,
      ∫ t in (0 : ℝ)..((m : ℝ) / k), f t =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m),
          ∫ t in ((j : ℝ) / k)..(((j : ℝ) + 1) / k), f t := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    let jm : Fin k := ⟨m, hm⟩
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
        insert jm (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
      ext j
      simp only [jm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hjm_not : jm ∉ Finset.univ.filter (fun j : Fin k ↦ j.1 < m) := by simp [jm]
    rw [hfilt, Finset.sum_insert hjm_not]
    have hcast : ((m + 1 : ℕ) : ℝ) / k = ((m : ℝ) + 1) / k := by push_cast; rfl
    rw [hcast, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), ih (by omega)]
    dsimp only [jm]
    ring

private lemma distortion_uniformIcc01_split_equidist {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ}
    (hβS : equidistBeta k ⊆ S) (hsub : (S : Set ℝ) ⊆ Set.Icc 0 1) :
    distortion (uniformIcc 0 1) S =
      ∑ j : Fin k,
        ∫ t in ((j : ℝ) / k)..(((j : ℝ) + 1) / k),
          minSqDist
            (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) S) t := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [distortion_uniformIcc zero_lt_one S]
  simp only [sub_zero, inv_one, one_mul]
  have h1 : (1 : ℝ) = (k : ℝ) / k := (div_self hk_pos.ne').symm
  conv_lhs => rw [h1]
  rw [integral_prefix_equidist (continuous_minSqDist S) k le_rfl]
  have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 < k) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro j.isLt
  rw [hfilt]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by linarith) hk_pos.le)] at ht
  refine minSqDist_eq_filter_equidistSubIcc hk hβS hsub j ?_
  rwa [equidistSubIcc_succ]

private lemma interval_dist_term_zero_eq {k m : ℕ} (hk : 1 ≤ k) :
    (1 / (k : ℝ) - 0) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) =
      1 / (3 * (k : ℝ) ^ 3 * (2 * (m : ℝ) - 1) ^ 2) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp [hk_ne]
  ring

private lemma interval_dist_term_succ_eq {k m : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    (((j : ℝ) + 1) / k - (j : ℝ) / k) ^ 3 / (12 * ((m : ℝ) - 1) ^ 2) =
      1 / (12 * (k : ℝ) ^ 3 * ((m : ℝ) - 1) ^ 2) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hdiff : ((j : ℝ) + 1) / k - (j : ℝ) / k = 1 / (k : ℝ) := by ring
  rw [hdiff]
  field_simp [hk_ne]

private lemma filter_subIcc_endpoints_and_sub {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ}
    (hβS : equidistBeta k ⊆ S) (j : Fin k) :
    ((j : ℝ) + 1) / k ∈
        @Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) S ∧
      (j.1 ≠ 0 →
        (j : ℝ) / k ∈
          @Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) S) ∧
      ((@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1))
          (Classical.decPred _) S : Finset ℝ) : Set ℝ) ⊆
        Set.Icc ((j : ℝ) / k) (((j : ℝ) + 1) / k) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨hβS (fin_succ_div_mem_equidistBeta j), ?_⟩
    rw [equidistSubIcc_succ]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hk_pos.le, le_rfl⟩
  · intro hj
    refine Finset.mem_filter.mpr
      ⟨hβS (fin_div_mem_equidistBeta (Nat.one_le_iff_ne_zero.mpr hj)), ?_⟩
    rw [equidistSubIcc_succ]
    exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hk_pos.le⟩
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    rwa [equidistSubIcc_succ] at h

/-- Distortion of `equidistCodebook k counts` under `uniformIcc 0 1` equals
`equidistDistortion k counts`. -/
theorem distortion_equidistCodebook {k : ℕ} (hk : 1 ≤ k) (counts : Fin k → ℕ)
    (hc0 : ∀ j : Fin k, j.1 = 0 → 1 ≤ counts j) (hc1 : ∀ j : Fin k, j.1 ≠ 0 → 2 ≤ counts j) :
    distortion (uniformIcc 0 1) (equidistCodebook k counts) = equidistDistortion k counts := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [distortion_uniformIcc01_split_equidist hk
    (equidistBeta_subset_equidistCodebook counts hc0 hc1)
    (equidistCodebook_subset_Icc hk counts hc0 hc1),
    equidistDistortion_of_pos hk]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin k ↦
      ∫ t in ((j : ℝ) / k)..(((j : ℝ) + 1) / k),
        minSqDist ((equidistCodebook k counts).filter (· ∈ equidistSubIcc k (j.1 + 1))) t)
    (Finset.mem_univ ⟨0, hk⟩)
  rw [← hsplit]
  congr 1
  · rw [equidistCodebook_filter_subIcc hk counts hc0 hc1 ⟨0, hk⟩,
      equidistPiece_zero counts rfl]
    simp only [Nat.cast_zero, zero_div, zero_add]
    have h0 := (integral_minSqDist_eq_right_iff (by positivity : (0 : ℝ) < 1 / (k : ℝ))
      (right_mem_gridRightSet 0 (1 / (k : ℝ)) (hc0 ⟨0, hk⟩ rfl))
      (gridRightSet_subset_Icc (by positivity) (hc0 ⟨0, hk⟩ rfl))
      (hc0 ⟨0, hk⟩ rfl)
      (card_gridRightSet (by positivity : (0 : ℝ) < 1 / (k : ℝ)) (hc0 ⟨0, hk⟩ rfl))).mpr rfl
    rw [h0, interval_dist_term_zero_eq hk]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    have hlt : (j : ℝ) / k < ((j : ℝ) + 1) / k :=
      div_lt_div_of_pos_right (by linarith) hk_pos
    rw [equidistCodebook_filter_subIcc hk counts hc0 hc1 j,
      equidistPiece_of_ne_zero counts hj_ne]
    have hj_int := (integral_minSqDist_eq_both_iff hlt
      (left_mem_gridBothSet ((j : ℝ) / k) (((j : ℝ) + 1) / k) (by have := hc1 j hj_ne; omega))
      (right_mem_gridBothSet ((j : ℝ) / k) (((j : ℝ) + 1) / k) (hc1 j hj_ne))
      (gridBothSet_subset_Icc hlt.le (hc1 j hj_ne))
      (hc1 j hj_ne)
      (card_gridBothSet hlt (hc1 j hj_ne))).mpr rfl
    rw [hj_int, interval_dist_term_succ_eq hk j]

private lemma split_equidist_union_and_card {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ}
    (hβS : equidistBeta k ⊆ S) (hsub : (S : Set ℝ) ⊆ Set.Icc 0 1) :
    (Finset.univ.biUnion fun j : Fin k ↦
        @Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) S) = S ∧
      (∑ j : Fin k,
        (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) S).card) =
        S.card + (k - 1) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let piece : Fin k → Finset ℝ := fun j ↦ S.filter (· ∈ equidistSubIcc k (j.1 + 1))
  have hunion : (Finset.univ.biUnion piece) = S := by
    ext x
    simp only [piece, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, hx, _⟩; exact hx
    · intro hx
      obtain ⟨hx0, hx1⟩ := hsub hx
      have hxk_nonneg : 0 ≤ x * (k : ℝ) := mul_nonneg hx0 hk_pos.le
      have hxk_le : x * (k : ℝ) ≤ (k : ℝ) := by nlinarith
      let m := min (⌊x * (k : ℝ)⌋₊) (k - 1)
      have hm_lt : m < k := by dsimp only [m]; omega
      refine ⟨⟨m, hm_lt⟩, hx, ?_⟩
      rw [equidistSubIcc_succ]
      constructor
      · rw [div_le_iff₀ hk_pos]
        have hm_le_fl : (m : ℝ) ≤ (⌊x * (k : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast Nat.min_le_left _ _
        exact hm_le_fl.trans (Nat.floor_le hxk_nonneg)
      · rw [le_div_iff₀ hk_pos]
        by_cases hfl_lt : ⌊x * (k : ℝ)⌋₊ < k - 1
        · have hm_eq : m = ⌊x * (k : ℝ)⌋₊ := Nat.min_eq_left (by omega)
          have hm_cast : ((⟨m, hm_lt⟩ : Fin k) : ℝ) + 1 = (⌊x * (k : ℝ)⌋₊ : ℝ) + 1 := by
            dsimp only; rw [hm_eq]
          rw [hm_cast]
          linarith [Nat.lt_floor_add_one (x * (k : ℝ))]
        · push Not at hfl_lt
          have hm_eq : m = k - 1 := Nat.min_eq_right hfl_lt
          have hm_cast : ((⟨m, hm_lt⟩ : Fin k) : ℝ) + 1 = (k : ℝ) := by
            dsimp only; rw [hm_eq, Nat.cast_sub hk, Nat.cast_one]; ring
          rw [hm_cast]
          exact hxk_le
  have hfilt_all : Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ k - 1) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Nat.le_pred_of_lt j.isLt)
  have hcard_tot := card_biUnion_prefix_eq hk piece
    (fun j x hx ↦ (Finset.mem_filter.mp hx).2)
    (fun j ↦ (filter_subIcc_endpoints_and_sub hk hβS j).1)
    (fun j hj ↦ (filter_subIcc_endpoints_and_sub hk hβS j).2.1 hj)
    (k - 1) (by omega)
  rw [hfilt_all, hunion] at hcard_tot
  exact ⟨hunion, hcard_tot.symm⟩

private lemma counts_piece_lower_bounds {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ}
    (hβS : equidistBeta k ⊆ S) :
    let counts : Fin k → ℕ :=
      fun j ↦ (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) S).card
    1 ≤ counts ⟨0, hk⟩ ∧ ∀ j : Fin k, j.1 ≠ 0 → 2 ≤ counts j := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨?_, ?_⟩
  · exact Finset.card_pos.mpr ⟨_, (filter_subIcc_endpoints_and_sub hk hβS ⟨0, hk⟩).1⟩
  · intro j hj
    let u := (j : ℝ) / k
    let v := ((j : ℝ) + 1) / k
    have huv : u ≠ v := (div_left_inj₀ hk_pos.ne').ne.mpr (by linarith)
    have hsub2 : ({u, v} : Finset ℝ) ⊆ S.filter (· ∈ equidistSubIcc k (j.1 + 1)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (filter_subIcc_endpoints_and_sub hk hβS j).2.1 hj
      · exact (filter_subIcc_endpoints_and_sub hk hβS j).1
    calc 2 = ({u, v} : Finset ℝ).card := (Finset.card_pair huv).symm
      _ ≤ (S.filter (· ∈ equidistSubIcc k (j.1 + 1))).card := Finset.card_le_card hsub2

private lemma piece_integral_ge_zero {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ}
    (hβS : equidistBeta k ⊆ S) :
    let c0 := (@Finset.filter ℝ (· ∈ equidistSubIcc k 1) (Classical.decPred _) S).card
    1 / (3 * (k : ℝ) ^ 3 * (2 * (c0 : ℝ) - 1) ^ 2) ≤
      ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
        minSqDist (@Finset.filter ℝ (· ∈ equidistSubIcc k 1) (Classical.decPred _) S) t := by
  classical
  obtain ⟨hc0, _⟩ := counts_piece_lower_bounds hk hβS
  obtain ⟨hv0, _, hsub0⟩ := filter_subIcc_endpoints_and_sub hk hβS ⟨0, hk⟩
  simp only [Nat.cast_zero, zero_div, zero_add] at hv0 hsub0
  have hge := integral_minSqDist_ge_right hv0 hsub0 hc0 rfl
  rwa [interval_dist_term_zero_eq hk] at hge

private lemma piece_integral_ge_succ {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ}
    (hβS : equidistBeta k ⊆ S) {j : Fin k} (hj : j.1 ≠ 0) :
    let cj :=
      (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) S).card
    1 / (12 * (k : ℝ) ^ 3 * ((cj : ℝ) - 1) ^ 2) ≤
      ∫ t in ((j : ℝ) / k)..(((j : ℝ) + 1) / k),
        minSqDist
          (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) S) t := by
  classical
  obtain ⟨_, hc1⟩ := counts_piece_lower_bounds hk hβS
  obtain ⟨hv, hu, hsub⟩ := filter_subIcc_endpoints_and_sub hk hβS j
  have hge := integral_minSqDist_ge_both (hu hj) hv hsub (hc1 j hj) rfl
  rwa [interval_dist_term_succ_eq hk j] at hge

private lemma equidistDistortion_le_distortion_of_subset {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ}
    (hβS : equidistBeta k ⊆ S) (hsub : (S : Set ℝ) ⊆ Set.Icc 0 1) :
    let counts : Fin k → ℕ :=
      fun j ↦ (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) S).card
    equidistDistortion k counts ≤ distortion (uniformIcc 0 1) S := by
  classical
  dsimp only
  rw [distortion_uniformIcc01_split_equidist hk hβS hsub, equidistDistortion_of_pos hk]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin k ↦
      ∫ t in ((j : ℝ) / k)..(((j : ℝ) + 1) / k),
        minSqDist (S.filter (· ∈ equidistSubIcc k (j.1 + 1))) t)
    (Finset.mem_univ ⟨0, hk⟩)
  rw [← hsplit]
  simp only [Nat.cast_zero, zero_div, zero_add]
  refine add_le_add (piece_integral_ge_zero hk hβS) (Finset.sum_le_sum fun j hj ↦ ?_)
  exact piece_integral_ge_succ hk hβS fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)

/-- Characterization of any conditional optimal set `γ` of `n`-points (`n ≥ k`) for
`uniformIcc 0 1` with respect to `equidistBeta k` (`\eqref{eqMe3}`, `\eqref{eqMe4}`,
`\eqref{eqMe5}`). -/
theorem equidist_optimalSet_eq {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) {γ : Finset ℝ}
    (hopt : IsCondOptimalSet (uniformIcc 0 1) (equidistBeta k) n γ) :
    let counts : Fin k → ℕ :=
      fun j ↦ (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) γ).card
    1 ≤ counts ⟨0, hk⟩ ∧
      (∀ j : Fin k, j.1 ≠ 0 → 2 ≤ counts j) ∧
      ∑ j : Fin k, counts j = n + k - 1 ∧
      @Finset.filter ℝ (· ∈ equidistSubIcc k 1) (Classical.decPred _) γ =
        gridRightSet 0 (1 / (k : ℝ)) (counts ⟨0, hk⟩) ∧
      (∀ j : Fin k, j.1 ≠ 0 →
        @Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) γ =
          gridBothSet ((j : ℝ) / k) (((j : ℝ) + 1) / k) (counts j)) ∧
      γ = equidistCodebook k counts ∧
      distortion (uniformIcc 0 1) γ = equidistDistortion k counts := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨hγ_sub, hγ_card⟩ := isCondOptimalSet_uniformIcc_props zero_lt_one
    (equidistBeta_nonempty hk) (equidistBeta_subset_Icc hk)
    (by rw [card_equidistBeta hk]; omega) hopt
  rcases hopt with ⟨hβγ, _, hdist_eq, _⟩
  let counts : Fin k → ℕ := fun j ↦ (γ.filter (· ∈ equidistSubIcc k (j.1 + 1))).card
  obtain ⟨hc0, hc1⟩ := counts_piece_lower_bounds hk hβγ
  obtain ⟨hunion, hcard_sum⟩ := split_equidist_union_and_card hk hβγ hγ_sub
  have hc0_fn : ∀ j : Fin k, j.1 = 0 → 1 ≤ counts j := fun j hj ↦ by
    have : j = ⟨0, hk⟩ := Fin.ext hj; rw [this]; exact hc0
  have hsum_eq : ∑ j : Fin k, counts j = n + k - 1 := by
    dsimp only [counts]; omega
  have hcand_le : distortion (uniformIcc 0 1) γ ≤ equidistDistortion k counts := by
    rw [hdist_eq, ← distortion_equidistCodebook hk counts hc0_fn hc1]
    exact condQuantError_le_distortion_of_subset (uniformIcc 0 1) (equidistBeta k)
      (by rw [card_equidistBeta hk]; omega)
      (equidistBeta_subset_equidistCodebook counts hc0_fn hc1)
      (by have hc := card_equidistCodebook_add hk counts hc0_fn hc1; omega)
  have heq_dist : distortion (uniformIcc 0 1) γ = equidistDistortion k counts :=
    le_antisymm hcand_le (equidistDistortion_le_distortion_of_subset hk hβγ hγ_sub)
  have hsplit_int := distortion_uniformIcc01_split_equidist hk hβγ hγ_sub
  rw [heq_dist, equidistDistortion_of_pos hk] at hsplit_int
  have hsplit_lhs := Finset.add_sum_erase Finset.univ
    (fun j : Fin k ↦
      ∫ t in ((j : ℝ) / k)..(((j : ℝ) + 1) / k),
        minSqDist (γ.filter (· ∈ equidistSubIcc k (j.1 + 1))) t)
    (Finset.mem_univ ⟨0, hk⟩)
  rw [← hsplit_lhs] at hsplit_int
  simp only [Nat.cast_zero, zero_div, zero_add] at hsplit_int
  have hge0 := piece_integral_ge_zero hk hβγ
  have hge_j : ∀ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k),
      1 / (12 * (k : ℝ) ^ 3 * ((counts j : ℝ) - 1) ^ 2) ≤
        ∫ t in ((j : ℝ) / k)..(((j : ℝ) + 1) / k),
          minSqDist (γ.filter (· ∈ equidistSubIcc k (j.1 + 1))) t := fun j hj ↦
    piece_integral_ge_succ hk hβγ fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
  have hsum_ge := Finset.sum_le_sum hge_j
  obtain ⟨hv0, _, hsub0⟩ := filter_subIcc_endpoints_and_sub hk hβγ ⟨0, hk⟩
  simp only [Nat.cast_zero, zero_div, zero_add] at hv0 hsub0
  have heq0_int :
      ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
        minSqDist (γ.filter (· ∈ equidistSubIcc k 1)) t =
      (1 / (k : ℝ) - 0) ^ 3 / (3 * (2 * (counts ⟨0, hk⟩ : ℝ) - 1) ^ 2) := by
    rw [interval_dist_term_zero_eq hk]
    linarith
  have hset0 : γ.filter (· ∈ equidistSubIcc k 1) =
      gridRightSet 0 (1 / (k : ℝ)) (counts ⟨0, hk⟩) :=
    (integral_minSqDist_eq_right_iff (by positivity : (0 : ℝ) < 1 / (k : ℝ))
      hv0 hsub0 hc0 rfl).mp heq0_int
  have hset_j : ∀ j : Fin k, j.1 ≠ 0 →
      γ.filter (· ∈ equidistSubIcc k (j.1 + 1)) =
        gridBothSet ((j : ℝ) / k) (((j : ℝ) + 1) / k) (counts j) := by
    intro j hj_ne
    have hj_mem : j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k) :=
      Finset.mem_erase.mpr ⟨fun h0 ↦ hj_ne (congrArg Fin.val h0), Finset.mem_univ j⟩
    have heq_other :
        ∑ i ∈ (Finset.univ.erase (⟨0, hk⟩ : Fin k)).erase j,
          1 / (12 * (k : ℝ) ^ 3 * ((counts i : ℝ) - 1) ^ 2) ≤
        ∑ i ∈ (Finset.univ.erase (⟨0, hk⟩ : Fin k)).erase j,
          ∫ t in ((i : ℝ) / k)..(((i : ℝ) + 1) / k),
            minSqDist (γ.filter (· ∈ equidistSubIcc k (i.1 + 1))) t :=
      Finset.sum_le_sum fun i hi ↦ hge_j i (Finset.mem_of_mem_erase hi)
    have hs1 := Finset.add_sum_erase (Finset.univ.erase (⟨0, hk⟩ : Fin k))
      (fun i : Fin k ↦
        ∫ t in ((i : ℝ) / k)..(((i : ℝ) + 1) / k),
          minSqDist (γ.filter (· ∈ equidistSubIcc k (i.1 + 1))) t) hj_mem
    have hs2 := Finset.add_sum_erase (Finset.univ.erase (⟨0, hk⟩ : Fin k))
      (fun i : Fin k ↦ 1 / (12 * (k : ℝ) ^ 3 * ((counts i : ℝ) - 1) ^ 2)) hj_mem
    have hge_this := hge_j j hj_mem
    have heq_this :
        ∫ t in ((j : ℝ) / k)..(((j : ℝ) + 1) / k),
          minSqDist (γ.filter (· ∈ equidistSubIcc k (j.1 + 1))) t =
        (((j : ℝ) + 1) / k - (j : ℝ) / k) ^ 3 / (12 * ((counts j : ℝ) - 1) ^ 2) := by
      rw [interval_dist_term_succ_eq hk j]
      linarith
    obtain ⟨hv_mem, hu_mem, hsub_j⟩ := filter_subIcc_endpoints_and_sub hk hβγ j
    have hlt : (j : ℝ) / k < ((j : ℝ) + 1) / k :=
      div_lt_div_of_pos_right (by linarith) hk_pos
    exact (integral_minSqDist_eq_both_iff hlt (hu_mem hj_ne) hv_mem hsub_j (hc1 j hj_ne) rfl).mp
      heq_this
  have hγ_eq : γ = equidistCodebook k counts := by
    rw [← hunion, equidistCodebook_def]
    refine Finset.biUnion_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 = 0
    · have hj_eq : j = ⟨0, hk⟩ := Fin.ext hj
      rw [hj_eq, equidistPiece_zero counts rfl]
      exact hset0
    · rw [equidistPiece_of_ne_zero counts hj]
      exact hset_j j hj
  exact ⟨hc0, hc1, hsum_eq, hset0, hset_j, hγ_eq, heq_dist⟩

/-- Every point `x ∈ [0, 1]` belonging to `γ` has positive Voronoi measure under
`uniformIcc 0 1`. -/
theorem uniformIcc01_voronoiRegion_pos {x : ℝ} (hx_sub : x ∈ Set.Icc (0 : ℝ) 1)
    {γ : Finset ℝ} (hx_mem : x ∈ γ) :
    0 < uniformIcc 0 1 (voronoiRegion γ x) := by
  classical
  let δ : ℝ := if h : (γ.erase x).Nonempty then
    ((γ.erase x).inf' h fun y ↦ dist x y) / 3 else 1 / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · refine div_pos ((Finset.lt_inf'_iff h).mpr fun y hy ↦ ?_) (by norm_num)
      exact dist_pos.mpr (Finset.ne_of_mem_erase hy).symm
    · norm_num
  let u := max (0 : ℝ) (x - δ)
  let v := min (1 : ℝ) (x + δ)
  have huv : u < v := by
    simp only [u, v, max_lt_iff, lt_min_iff]
    refine ⟨⟨zero_lt_one, ?_⟩, ⟨?_, by linarith⟩⟩ <;> linarith [hx_sub.1, hx_sub.2]
  have huv_sub : Set.Icc u v ⊆ Set.Icc 0 1 :=
    fun t ht ↦ ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have huv_vor : Set.Icc u v ⊆ voronoiRegion γ x := by
    intro t ht
    rw [mem_voronoiRegion_iff]
    refine ⟨hx_mem, fun y hy ↦ ?_⟩
    by_cases hyx : y = x
    · subst hyx; exact le_rfl
    · have hy_er : y ∈ γ.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
      have hne_er : (γ.erase x).Nonempty := ⟨y, hy_er⟩
      have hδ_eq : δ = ((γ.erase x).inf' hne_er fun z ↦ dist x z) / 3 := by
        dsimp only [δ]; exact dite_eq_left hne_er
      have hxy : 3 * δ ≤ dist x y := by
        have := Finset.inf'_le (fun z ↦ dist x z) hy_er
        linarith
      have htx : dist t x ≤ δ := by
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [(le_max_right (0 : ℝ) (x - δ)).trans ht.1],
          by linarith [ht.2.trans (min_le_right (1 : ℝ) (x + δ))]⟩
      have htri : dist x y ≤ dist t x + dist t y := by
        calc dist x y ≤ dist x t + dist t y := dist_triangle x t y
          _ = dist t x + dist t y := by rw [dist_comm]
      linarith
  have hmeas_pos : 0 < uniformIcc 0 1 (Set.Icc u v) := by
    rw [uniformIcc_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr huv_sub,
      Real.volume_Icc, Real.volume_Icc]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  exact hmeas_pos.trans_le (measure_mono huv_vor)

private lemma equidistDistortion_mono_of_le {k : ℕ} (hk : 1 ≤ k) {c c' : Fin k → ℕ}
    (hc0 : 1 ≤ c ⟨0, hk⟩) (hc1 : ∀ j : Fin k, j.1 ≠ 0 → 2 ≤ c j) (hle : ∀ j, c j ≤ c' j) :
    equidistDistortion k c' ≤ equidistDistortion k c := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [equidistDistortion_of_pos hk, equidistDistortion_of_pos hk]
  refine add_le_add ?_ ?_
  · have h1 : (0 : ℝ) < 2 * (c ⟨0, hk⟩ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (c ⟨0, hk⟩ : ℝ) := by exact_mod_cast hc0
      linarith
    have h2 : (2 * (c ⟨0, hk⟩ : ℝ) - 1) ^ 2 ≤ (2 * (c' ⟨0, hk⟩ : ℝ) - 1) ^ 2 := by
      have hle0 : (c ⟨0, hk⟩ : ℝ) ≤ (c' ⟨0, hk⟩ : ℝ) := by exact_mod_cast hle ⟨0, hk⟩
      nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  · refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_ne : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    have h1 : (0 : ℝ) < (c j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc1 j hj_ne
      linarith
    have h2 : ((c j : ℝ) - 1) ^ 2 ≤ ((c' j : ℝ) - 1) ^ 2 := by
      have hlej : (c j : ℝ) ≤ (c' j : ℝ) := by exact_mod_cast hle j
      nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Existence of a conditional optimal set of `n`-points (`n ≥ k`) for `uniformIcc 0 1`
with respect to `equidistBeta k`. -/
theorem exists_isCondOptimalSet_equidist {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ∃ γ, IsCondOptimalSet (uniformIcc 0 1) (equidistBeta k) n γ := by
  classical
  let box : Finset (Fin k → ℕ) :=
    Fintype.piFinset fun j : Fin k ↦ if j.1 = 0 then Finset.Icc 1 (n + k) else Finset.Icc 2 (n + k)
  let valid := box.filter fun c ↦ ∑ j : Fin k, c j = n + k - 1
  let cInit : Fin k → ℕ := fun j ↦ if j.1 = 0 then n - k + 1 else 2
  have hcInit_mem : cInit ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩
    · dsimp only [cInit]
      split_ifs <;> simp only [Finset.mem_Icc] <;> omega
    · have hsplit := Finset.add_sum_erase Finset.univ cInit (Finset.mem_univ (⟨0, hk⟩ : Fin k))
      rw [← hsplit]
      have herase : ∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), cInit j = 2 * (k - 1) := by
        have hconst : ∀ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), cInit j = 2 := by
          intro j hj
          have hne := (Finset.mem_erase.mp hj).1
          dsimp only [cInit]
          exact ite_eq_right fun h0 ↦ absurd (Fin.ext h0) hne
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        exact Nat.mul_comm (k - 1) 2
      rw [herase]
      dsimp only [cInit]
      simp only [↓reduceIte]
      omega
  obtain ⟨c0, hc0_mem, hc0_min⟩ :=
    Finset.exists_min_image valid (equidistDistortion k) ⟨cInit, hcInit_mem⟩
  have hc0_box := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc0_mem).1
  have hc0_sum : ∑ j : Fin k, c0 j = n + k - 1 := (Finset.mem_filter.mp hc0_mem).2
  have hc0_0 : 1 ≤ c0 ⟨0, hk⟩ := by
    have h := hc0_box ⟨0, hk⟩
    simp only [↓reduceIte, Finset.mem_Icc] at h
    exact h.1
  have hc0_1 : ∀ j : Fin k, j.1 ≠ 0 → 2 ≤ c0 j := by
    intro j hj
    have h := hc0_box j
    simp only [hj, ↓reduceIte, Finset.mem_Icc] at h
    exact h.1
  have hc0_fn : ∀ j : Fin k, j.1 = 0 → 1 ≤ c0 j := fun j hj ↦ by
    have : j = ⟨0, hk⟩ := Fin.ext hj; rwa [this]
  let γ0 := equidistCodebook k c0
  have hβγ0 : equidistBeta k ⊆ γ0 := equidistBeta_subset_equidistCodebook c0 hc0_fn hc0_1
  have hγ0_card : γ0.card ≤ n := by
    have hc := card_equidistCodebook_add hk c0 hc0_fn hc0_1
    dsimp only [γ0]
    omega
  have herr_le : condQuantError (uniformIcc 0 1) (equidistBeta k) n ≤ equidistDistortion k c0 := by
    rw [← distortion_equidistCodebook hk c0 hc0_fn hc0_1]
    exact condQuantError_le_distortion_of_subset (uniformIcc 0 1) (equidistBeta k)
      (by rw [card_equidistBeta hk]; omega) hβγ0 hγ0_card
  have herr_ge : equidistDistortion k c0 ≤ condQuantError (uniformIcc 0 1) (equidistBeta k) n := by
    rw [condQuantError_def]
    refine le_csInf ⟨_, ⟨γ0, hβγ0, hγ0_card.trans (le_max_left _ _), rfl⟩⟩ ?_
    rintro _ ⟨γ, hβγ, hcard_γ, rfl⟩
    let proj : ℝ → ℝ := fun x ↦ max (0 : ℝ) (min (1 : ℝ) x)
    have hproj_mem : ∀ x, proj x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
    have hproj_id : ∀ x ∈ Set.Icc (0 : ℝ) 1, proj x = x := fun x hx ↦ by
      dsimp only [proj]; rw [min_eq_right hx.2, max_eq_right hx.1]
    let γ' := γ.image proj
    have hβγ' : equidistBeta k ⊆ γ' := fun b hb ↦
      Finset.mem_image.mpr ⟨b, hβγ hb, hproj_id b (equidistBeta_subset_Icc hk hb)⟩
    have hγ'_sub : (γ' : Set ℝ) ⊆ Set.Icc 0 1 := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hproj_mem x
    have hdist_le : distortion (uniformIcc 0 1) γ' ≤ distortion (uniformIcc 0 1) γ := by
      rw [distortion_uniformIcc zero_lt_one γ', distortion_uniformIcc zero_lt_one γ]
      simp only [sub_zero, inv_one, one_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_minSqDist γ').intervalIntegrable 0 1)
        ((continuous_minSqDist γ).intervalIntegrable 0 1) fun t ht ↦ ?_
      obtain ⟨p, hp, heq⟩ := exists_eq_minSqDist ((equidistBeta_nonempty hk).mono hβγ) t
      rw [heq]
      have hp_dist : dist t (proj p) ^ 2 ≤ dist t p ^ 2 := by
        rw [Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
        dsimp only [proj]
        by_cases hpb : 1 ≤ p
        · rw [min_eq_left hpb, max_eq_right zero_le_one]; nlinarith [ht.2]
        · push Not at hpb
          rw [min_eq_right hpb.le]
          by_cases hpa : p ≤ 0
          · rw [max_eq_left hpa]; nlinarith [ht.1]
          · push Not at hpa
            rw [max_eq_right hpa.le]
      exact (minSqDist_le (Finset.mem_image_of_mem proj hp) t).trans hp_dist
    let c : Fin k → ℕ := fun j ↦ (γ'.filter (· ∈ equidistSubIcc k (j.1 + 1))).card
    obtain ⟨hc_0, hc_1⟩ := counts_piece_lower_bounds hk hβγ'
    change 1 ≤ c ⟨0, hk⟩ at hc_0
    obtain ⟨_, hcard_sum⟩ := split_equidist_union_and_card hk hβγ' hγ'_sub
    have hcard' : γ'.card ≤ n :=
      Finset.card_image_le.trans
        (hcard_γ.trans_eq (Nat.max_eq_left (by rw [card_equidistBeta hk]; omega)))
    have hsum_le : ∑ j : Fin k, c j ≤ n + k - 1 := by dsimp only [c]; omega
    let pad := (n + k - 1) - ∑ j : Fin k, c j
    let c' : Fin k → ℕ := Function.update c ⟨0, hk⟩ (c ⟨0, hk⟩ + pad)
    have hc'_mem : c' ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩
      · by_cases hj : j = ⟨0, hk⟩
        · subst hj
          have hle0 : c ⟨0, hk⟩ ≤ ∑ j : Fin k, c j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
          dsimp only [c', pad]
          rw [Function.update_self]
          simp only [↓reduceIte, Finset.mem_Icc]
          omega
        · have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
          dsimp only [c']
          rw [Function.update_of_ne hj]
          simp only [hj0, ↓reduceIte, Finset.mem_Icc]
          have hle_j : c j ≤ ∑ i : Fin k, c i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          exact ⟨hc_1 j hj0, by omega⟩
      · have h1 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ (⟨0, hk⟩ : Fin k))
        have h2 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ (⟨0, hk⟩ : Fin k))
        have her : ∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), c' j =
            ∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), c j :=
          Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
        dsimp only [c', pad] at h1 ⊢
        rw [Function.update_self, her] at h1
        omega
    have hmono := equidistDistortion_mono_of_le hk hc_0 hc_1 (c' := c') fun j ↦ by
      by_cases hj : j = ⟨0, hk⟩
      · subst hj; dsimp only [c']; rw [Function.update_self]; omega
      · dsimp only [c']; rw [Function.update_of_ne hj]
    exact (hc0_min c' hc'_mem).trans
      (hmono.trans ((equidistDistortion_le_distortion_of_subset hk hβγ' hγ'_sub).trans hdist_le))
  have herr_eq : condQuantError (uniformIcc 0 1) (equidistBeta k) n = equidistDistortion k c0 :=
    le_antisymm herr_le herr_ge
  refine ⟨γ0, hβγ0, hγ0_card,
    (distortion_equidistCodebook hk c0 hc0_fn hc0_1).trans herr_eq.symm,
    fun b hb ↦ uniformIcc01_voronoiRegion_pos (equidistBeta_subset_Icc hk hb) (hβγ0 hb)⟩

end EquidistantCharacterization

section MainResults

/-- Proposition 4.1: `equidistBeta k` is a conditional optimal set of
`k`-points for `uniformIcc 0 1` with respect to `equidistBeta k`. -/
theorem isCondOptimalSet_equidistBeta {k : ℕ} (hk : 1 ≤ k) :
    IsCondOptimalSet (uniformIcc 0 1) (equidistBeta k) k (equidistBeta k) := by
  refine ⟨Subset.rfl, (card_equidistBeta hk).le, ?_, fun b hb ↦
    uniformIcc01_voronoiRegion_pos (equidistBeta_subset_Icc hk hb) hb⟩
  rw [condQuantError_def]
  have hbdd : BddBelow
      { d : ℝ | ∃ γ : Finset ℝ, equidistBeta k ⊆ γ ∧
        γ.card ≤ max k (equidistBeta k).card ∧ d = distortion (uniformIcc 0 1) γ } :=
    ⟨0, by rintro _ ⟨γ, _, _, rfl⟩; exact distortion_nonneg _ _⟩
  refine le_antisymm ?_ (csInf_le hbdd ⟨equidistBeta k, Subset.rfl, le_max_right _ _, rfl⟩)
  refine le_csInf ⟨distortion (uniformIcc 0 1) (equidistBeta k),
    equidistBeta k, Subset.rfl, le_max_right _ _, rfl⟩ ?_
  rintro _ ⟨γ, hβγ, hcard, rfl⟩
  rw [card_equidistBeta hk, Nat.max_self, ← card_equidistBeta hk] at hcard
  rw [Finset.eq_of_subset_of_card_le hβγ hcard]

/-- Proposition 4.1: uniqueness of `equidistBeta k` as a conditional optimal
set of `k`-points. -/
theorem eq_equidistBeta_of_isCondOptimalSet {k : ℕ} (hk : 1 ≤ k) {γ : Finset ℝ}
    (hopt : IsCondOptimalSet (uniformIcc 0 1) (equidistBeta k) k γ) :
    γ = equidistBeta k := by
  obtain ⟨_, hcard⟩ := isCondOptimalSet_uniformIcc_props zero_lt_one
    (equidistBeta_nonempty hk) (equidistBeta_subset_Icc hk) (by rw [card_equidistBeta hk]) hopt
  exact (Finset.eq_of_subset_of_card_le hopt.1 (by rw [hcard, card_equidistBeta hk])).symm

/-- Proposition 4.1: the $k$th conditional quantization error equals
$(k + 3) / (12 k^3)$. -/
theorem condQuantError_equidistBeta {k : ℕ} (hk : 1 ≤ k) :
    condQuantError (uniformIcc 0 1) (equidistBeta k) k = ((k : ℝ) + 3) / (12 * (k : ℝ) ^ 3) := by
  classical
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hopt := isCondOptimalSet_equidistBeta hk
  obtain ⟨_, _, _, _, _, _, hdist_eq⟩ := equidist_optimalSet_eq hk le_rfl hopt
  have h1 : (equidistBeta k).filter (· ∈ equidistSubIcc k 1) = {1 / (k : ℝ)} := by
    ext x
    simp only [Finset.mem_filter, mem_equidistBeta_iff, Finset.mem_singleton]
    rw [equidistSubIcc_def]
    simp only [Nat.cast_one, sub_self, zero_div, Set.mem_Icc]
    constructor
    · rintro ⟨⟨j, hj1, _, rfl⟩, _, hle⟩
      have hj_le1 : (j : ℝ) ≤ 1 := (div_le_div_iff_of_pos_right hk_pos).mp hle
      have hj_eq : j = 1 := by
        have : j ≤ 1 := by exact_mod_cast hj_le1
        omega
      rw [hj_eq, Nat.cast_one]
    · rintro rfl
      exact ⟨⟨1, le_rfl, hk, by simp⟩, by positivity, le_rfl⟩
  have h2 : ∀ j : Fin k, j.1 ≠ 0 →
      (equidistBeta k).filter (· ∈ equidistSubIcc k (j.1 + 1)) =
        {(j : ℝ) / k, ((j : ℝ) + 1) / k} := by
    intro j hj
    ext x
    simp only [Finset.mem_filter, mem_equidistBeta_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [equidistSubIcc_succ]
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨⟨m, _, _, rfl⟩, hle1, hle2⟩
      have hm1 : (j : ℝ) ≤ (m : ℝ) := (div_le_div_iff_of_pos_right hk_pos).mp hle1
      have hm2 : (m : ℝ) ≤ (j : ℝ) + 1 := (div_le_div_iff_of_pos_right hk_pos).mp hle2
      have hm_nat1 : j.1 ≤ m := by exact_mod_cast hm1
      have hm_nat2 : m ≤ j.1 + 1 := by
        have : (m : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by push_cast; exact hm2
        exact_mod_cast this
      rcases (by omega : m = j.1 ∨ m = j.1 + 1) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by push_cast; rfl)
    · rintro (rfl | rfl)
      · exact ⟨⟨j.1, by omega, j.isLt.le, rfl⟩, le_rfl,
          div_le_div_of_nonneg_right (by linarith) hk_pos.le⟩
      · refine ⟨⟨j.1 + 1, by omega, j.isLt, by push_cast; rfl⟩,
          div_le_div_of_nonneg_right (by linarith) hk_pos.le, le_rfl⟩
  have hcnt0 : ((equidistBeta k).filter (· ∈ equidistSubIcc k (0 + 1))).card = 1 := by
    rw [zero_add, h1, Finset.card_singleton]
  have hcntj : ∀ j : Fin k, j.1 ≠ 0 →
      ((equidistBeta k).filter (· ∈ equidistSubIcc k (j.1 + 1))).card = 2 := by
    intro j hj
    rw [h2 j hj]
    exact Finset.card_pair ((div_left_inj₀ hk_pos.ne').ne.mpr (by linarith))
  rw [← hopt.2.2.1, hdist_eq, equidistDistortion_of_pos hk]
  dsimp only
  rw [hcnt0]
  have herase : ∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k),
      1 / (12 * (k : ℝ) ^ 3 *
        ((((equidistBeta k).filter (· ∈ equidistSubIcc k (j.1 + 1))).card : ℝ) - 1) ^ 2) =
      ((k - 1 : ℕ) : ℝ) * (1 / (12 * (k : ℝ) ^ 3)) := by
    have hterm : ∀ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k),
        1 / (12 * (k : ℝ) ^ 3 *
          ((((equidistBeta k).filter (· ∈ equidistSubIcc k (j.1 + 1))).card : ℝ) - 1) ^ 2) =
          1 / (12 * (k : ℝ) ^ 3) := by
      intro j hj
      rw [hcntj j (fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0))]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [herase, Nat.cast_sub hk, Nat.cast_one]
  field_simp [hk_ne]
  ring

end MainResults

end Papers.arxiv_2402_08036
