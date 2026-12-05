module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Wang, "Tight Streaming Lower Bounds
   for Deterministic Approximate Counting", arXiv:2406.12149, https://arxiv.org/abs/2406.12149,
   DOI: https://doi.org/10.1145/3821634. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12149.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Rectangle Labelings for Read-Once Branching Programs

Discrete axis-aligned boxes and vertex rectangle labelings for deterministic read-once branching
programs (`PaperLib.Computability.ROBP`) solving `k`-counter and `k`-parallel approximate counting:

1. **Discrete axis-aligned boxes**: membership (`rectMem`), containment (`rectSub`), and coordinate
   translation (`rectShift`) on `(Fin d → ℕ) × (Fin d → ℕ)`.
2. **`k`-counter rectangle labeling**: projecting each vertex `v` in layer `t` to the minimum and
   maximum reachable frequencies of `1, …, k - 1` (`kCounterRect`, `kCounterRectSet`), single-step
   containment and shifted containment (`prop_rect_k_counter_step`), width bound
   (`kCounterRectSet_card_le`), terminal diameter bound (`prop_rect_k_counter_final`), and
   coverage of the integer simplex (`exists_rect_mem_kCounterRectSet`).
3. **`k`-parallel rectangle labeling**: projecting each vertex `v` in layer `t` to the minimum and
   maximum reachable coordinate `1`-counts (`kParallelRect`, `kParallelRectSet`), hypercube-shift
   containment (`prop_rect_k_par_step`), width bound (`kParallelRectSet_card_le`), terminal
   diameter bound (`prop_rect_k_par_final`), and coverage of `{0, …, t} ^ k`
   (`exists_rect_mem_kParallelRectSet`).

## Main declarations

- `Papers.arxiv_2406_12149.rectMem`, `Papers.arxiv_2406_12149.rectMem_iff`,
  `Papers.arxiv_2406_12149.rectSub`, `Papers.arxiv_2406_12149.rectSub_iff`,
  `Papers.arxiv_2406_12149.rectShift`,
  `Papers.arxiv_2406_12149.rectShift_fst_apply`, `Papers.arxiv_2406_12149.rectShift_snd_apply`,
  `Papers.arxiv_2406_12149.rectSub_refl`, `Papers.arxiv_2406_12149.rectSub_trans`,
  `Papers.arxiv_2406_12149.rectMem_of_rectSub`, `Papers.arxiv_2406_12149.rectMem_rectShift`,
`Papers.arxiv_2406_12149.rectMem_rectShift_iff`,
  `Papers.arxiv_2406_12149.rectMem_rectShift_add_iff`,
  `Papers.arxiv_2406_12149.rectShift_zero`.
- `Papers.arxiv_2406_12149.coordLetter`,
  `Papers.arxiv_2406_12149.coordLetter_val`, `Papers.arxiv_2406_12149.coordLetter_injective`,
  `Papers.arxiv_2406_12149.coordLetter_ne_last`.
- `Papers.arxiv_2406_12149.kCounterReachFreqs`,
`Papers.arxiv_2406_12149.mem_kCounterReachFreqs`,
  `Papers.arxiv_2406_12149.kCounterReachFreqs_nonempty`,
`Papers.arxiv_2406_12149.letterFreq_mem_kCounterReachFreqs`,
  `Papers.arxiv_2406_12149.kCounterRectMin`,
  `Papers.arxiv_2406_12149.kCounterRectMax`, `Papers.arxiv_2406_12149.kCounterRect`,
  `Papers.arxiv_2406_12149.kCounterRectSet`,
`Papers.arxiv_2406_12149.kCounterRectMin_le_max`, `Papers.arxiv_2406_12149.kCounterRectMax_le`,
  `Papers.arxiv_2406_12149.exists_prefix_letterFreq_eq_min`,
`Papers.arxiv_2406_12149.exists_prefix_letterFreq_eq_max`,
  `Papers.arxiv_2406_12149.kCounterRectSet_zero`,
`Papers.arxiv_2406_12149.prop_rect_k_counter_step`,
  `Papers.arxiv_2406_12149.kCounterRectSet_card_le`,
`Papers.arxiv_2406_12149.prop_rect_k_counter_final`,
  `Papers.arxiv_2406_12149.prop_rect_k_counter_final_floor`,
  `Papers.arxiv_2406_12149.exists_rect_mem_kCounterRectSet`.
- `Papers.arxiv_2406_12149.kParallelReachFreqs`,
`Papers.arxiv_2406_12149.mem_kParallelReachFreqs`,
  `Papers.arxiv_2406_12149.kParallelReachFreqs_nonempty`,
  `Papers.arxiv_2406_12149.parallelCoordCount_mem_kParallelReachFreqs`,
  `Papers.arxiv_2406_12149.kParallelRectMin`, `Papers.arxiv_2406_12149.kParallelRectMax`,
`Papers.arxiv_2406_12149.kParallelRect`, `Papers.arxiv_2406_12149.kParallelRectSet`,
  `Papers.arxiv_2406_12149.kParallelRectMin_le_max`,
`Papers.arxiv_2406_12149.kParallelRectMax_le`,
  `Papers.arxiv_2406_12149.exists_prefix_parallelCoordCount_eq_min`,
`Papers.arxiv_2406_12149.exists_prefix_parallelCoordCount_eq_max`,
  `Papers.arxiv_2406_12149.kParallelRectSet_zero`,
`Papers.arxiv_2406_12149.prop_rect_k_par_step`,
  `Papers.arxiv_2406_12149.kParallelRectSet_card_le`,
`Papers.arxiv_2406_12149.prop_rect_k_par_final`,
  `Papers.arxiv_2406_12149.exists_rect_mem_kParallelRectSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.12149`):

- `\label{def.rect-k-counter}`: `Papers.arxiv_2406_12149.coordLetter`,
  `Papers.arxiv_2406_12149.kCounterReachFreqs`,
  `Papers.arxiv_2406_12149.kCounterRectMin`, `Papers.arxiv_2406_12149.kCounterRectMax`,
  `Papers.arxiv_2406_12149.kCounterRect`, `Papers.arxiv_2406_12149.kCounterRectSet`.
- `\label{prop.rect-k-counter}`: `Papers.arxiv_2406_12149.kCounterRectSet_zero`,
`Papers.arxiv_2406_12149.prop_rect_k_counter_step`,
  `Papers.arxiv_2406_12149.kCounterRectSet_card_le`,
`Papers.arxiv_2406_12149.prop_rect_k_counter_final`,
  `Papers.arxiv_2406_12149.prop_rect_k_counter_final_floor`,
  `Papers.arxiv_2406_12149.exists_rect_mem_kCounterRectSet`.
- `\label{def.rect-k-par}`: `Papers.arxiv_2406_12149.kParallelReachFreqs`,
  `Papers.arxiv_2406_12149.kParallelRectMin`, `Papers.arxiv_2406_12149.kParallelRectMax`,
  `Papers.arxiv_2406_12149.kParallelRect`, `Papers.arxiv_2406_12149.kParallelRectSet`.
- `\label{prop.rect-k-par}`: `Papers.arxiv_2406_12149.kParallelRectSet_zero`,
`Papers.arxiv_2406_12149.prop_rect_k_par_step`,
  `Papers.arxiv_2406_12149.kParallelRectSet_card_le`,
`Papers.arxiv_2406_12149.prop_rect_k_par_final`,
  `Papers.arxiv_2406_12149.exists_rect_mem_kParallelRectSet`.


-/

public section

namespace Papers.arxiv_2406_12149

open PaperLib.Computability

universe w

/-! ### 1. Discrete Axis-Aligned Boxes -/

section Boxes

/-- Membership of `x : Fin d → ℕ` in the discrete axis-aligned box `R = (lo, hi)`. -/
def rectMem {d : ℕ} (R : (Fin d → ℕ) × (Fin d → ℕ)) (x : Fin d → ℕ) : Prop :=
  ∀ j, R.1 j ≤ x j ∧ x j ≤ R.2 j

/-- Pointwise characterization of `rectMem`. -/
@[grind =]
lemma rectMem_iff {d : ℕ} {R : (Fin d → ℕ) × (Fin d → ℕ)} {x : Fin d → ℕ} :
    rectMem R x ↔ ∀ j, R.1 j ≤ x j ∧ x j ≤ R.2 j := Iff.rfl

/-- Containment `R₁ ⊆ R₂` of discrete axis-aligned boxes: `R₂.1 j ≤ R₁.1 j` and `R₁.2 j ≤ R₂.2 j`
for all coordinates `j`. -/
def rectSub {d : ℕ} (R₁ R₂ : (Fin d → ℕ) × (Fin d → ℕ)) : Prop :=
  ∀ j, R₂.1 j ≤ R₁.1 j ∧ R₁.2 j ≤ R₂.2 j

/-- Pointwise characterization of `rectSub`. -/
@[grind =]
lemma rectSub_iff {d : ℕ} {R₁ R₂ : (Fin d → ℕ) × (Fin d → ℕ)} :
    rectSub R₁ R₂ ↔ ∀ j, R₂.1 j ≤ R₁.1 j ∧ R₁.2 j ≤ R₂.2 j := Iff.rfl

/-- Translation `R + z` of a discrete axis-aligned box `R` by `z : Fin d → ℕ`. -/
def rectShift {d : ℕ} (R : (Fin d → ℕ) × (Fin d → ℕ)) (z : Fin d → ℕ) :
    (Fin d → ℕ) × (Fin d → ℕ) :=
  (fun j ↦ R.1 j + z j, fun j ↦ R.2 j + z j)

/-- Lower-corner coordinate evaluation of `rectShift R z`. -/
@[simp, grind =]
lemma rectShift_fst_apply {d : ℕ} (R : (Fin d → ℕ) × (Fin d → ℕ)) (z : Fin d → ℕ) (j : Fin d) :
    (rectShift R z).1 j = R.1 j + z j := by rfl

/-- Upper-corner coordinate evaluation of `rectShift R z`. -/
@[simp, grind =]
lemma rectShift_snd_apply {d : ℕ} (R : (Fin d → ℕ) × (Fin d → ℕ)) (z : Fin d → ℕ) (j : Fin d) :
    (rectShift R z).2 j = R.2 j + z j := by rfl

/-- Reflexivity of `rectSub`. -/
theorem rectSub_refl {d : ℕ} (R : (Fin d → ℕ) × (Fin d → ℕ)) : rectSub R R :=
  fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- Transitivity of `rectSub`. -/
theorem rectSub_trans {d : ℕ} {R₁ R₂ R₃ : (Fin d → ℕ) × (Fin d → ℕ)}
    (h₁₂ : rectSub R₁ R₂) (h₂₃ : rectSub R₂ R₃) : rectSub R₁ R₃ :=
  fun j ↦ ⟨(h₂₃ j).1.trans (h₁₂ j).1, (h₁₂ j).2.trans (h₂₃ j).2⟩

/-- Membership is monotone under `rectSub`. -/
theorem rectMem_of_rectSub {d : ℕ} {R₁ R₂ : (Fin d → ℕ) × (Fin d → ℕ)} {x : Fin d → ℕ}
    (hsub : rectSub R₁ R₂) (hx : rectMem R₁ x) : rectMem R₂ x :=
  fun j ↦ ⟨(hsub j).1.trans (hx j).1, (hx j).2.trans (hsub j).2⟩

/-- Translating a point inside `R` by `z` yields a point inside `rectShift R z`. -/
theorem rectMem_rectShift {d : ℕ} {R : (Fin d → ℕ) × (Fin d → ℕ)} {x z : Fin d → ℕ}
    (hx : rectMem R x) : rectMem (rectShift R z) (fun j ↦ x j + z j) :=
  fun j ↦ ⟨Nat.add_le_add_right (hx j).1 (z j), Nat.add_le_add_right (hx j).2 (z j)⟩

/-- Characterization of membership in a shifted discrete box `rectShift R z`. -/
theorem rectMem_rectShift_iff {d : ℕ} {R : (Fin d → ℕ) × (Fin d → ℕ)} {x z : Fin d → ℕ} :
    rectMem (rectShift R z) x ↔ ∃ y, rectMem R y ∧ x = fun j ↦ y j + z j := by
  constructor
  · intro hx
    refine ⟨fun j ↦ x j - z j, fun j ↦ ?_, funext fun j ↦ ?_⟩
    · have hj := hx j
      rw [rectShift_fst_apply, rectShift_snd_apply] at hj
      dsimp only
      omega
    · have hj := hx j
      rw [rectShift_fst_apply] at hj
      dsimp only
      omega
  · rintro ⟨y, hy, rfl⟩
    exact rectMem_rectShift hy

/-- Membership of a translated vector `(fun j ↦ x j + z j)` in `rectShift R z` is equivalent
to membership of `x` in `R`. -/
theorem rectMem_rectShift_add_iff {d : ℕ} {R : (Fin d → ℕ) × (Fin d → ℕ)} {x z : Fin d → ℕ} :
    rectMem (rectShift R z) (fun j ↦ x j + z j) ↔ rectMem R x := by
  simp only [rectMem_iff, rectShift_fst_apply, rectShift_snd_apply, add_le_add_iff_right]

/-- Shifting a discrete box by `0` returns the same box. -/
theorem rectShift_zero {d : ℕ} (R : (Fin d → ℕ) × (Fin d → ℕ)) : rectShift R 0 = R := by
  ext j <;> simp

end Boxes

/-! ### 2. `k`-Counter Rectangle Labeling -/

section SharedHelpers

private lemma card_filter_Ico_fin (t a d : ℕ) (had : a + d ≤ t) :
    (Finset.univ.filter fun i : Fin t ↦ a ≤ i.1 ∧ i.1 < a + d).card = d := by
  have hbij :
      (Finset.univ.filter fun i : Fin t ↦ a ≤ i.1 ∧ i.1 < a + d).card =
        (Finset.Ico a (a + d)).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_Ico.mpr hi.2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rcases Finset.mem_Ico.mp hm with ⟨ham, hmad⟩
      refine ⟨⟨m, lt_of_lt_of_le hmad had⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ham, hmad⟩,
        rfl⟩
  rw [hbij, Nat.card_Ico]
  omega

private lemma card_filter_lt_fin (t d : ℕ) (hd : d ≤ t) :
    (Finset.univ.filter fun i : Fin t ↦ i.1 < d).card = d := by
  have hfilt : (Finset.univ.filter fun i : Fin t ↦ i.1 < d) =
      Finset.univ.filter fun i : Fin t ↦ 0 ≤ i.1 ∧ i.1 < 0 + d := by
    ext i
    simp
  rw [hfilt]
  exact card_filter_Ico_fin t 0 d (by simpa using hd)

end SharedHelpers

section KCounterRectangle

/-- Embedding of coordinate index `j : Fin (k - 1)` as the corresponding letter in `Fin k`. -/
def coordLetter (k : ℕ) (j : Fin (k - 1)) : Fin k :=
  ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩

/-- Underlying natural-number value of `coordLetter k j`. -/
@[simp, grind =]
lemma coordLetter_val (k : ℕ) (j : Fin (k - 1)) : (coordLetter k j).1 = j.1 := by rfl

/-- Injectivity of `coordLetter k`. -/
theorem coordLetter_injective (k : ℕ) : Function.Injective (coordLetter k) :=
  fun _ _ h ↦ Fin.ext (by simpa [coordLetter_val] using congrArg Fin.val h)

/-- Every `coordLetter k j` avoids the last alphabet symbol `⟨k - 1, _⟩` when `1 ≤ k`. -/
theorem coordLetter_ne_last {k : ℕ} (hk : 1 ≤ k) (j : Fin (k - 1)) :
    coordLetter k j ≠ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  intro h
  have hj := congrArg Fin.val h
  simp only [coordLetter_val] at hj
  omega

/-- Finite set of frequencies of `coordLetter k j` among length-`t` prefixes reaching vertex `v`
in layer `t` of `P`. -/
noncomputable def kCounterReachFreqs {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin (k - 1)) : Finset ℕ :=
  (@Finset.filter (Fin t.1 → Fin k) (fun x ↦ P.evalPrefix t x = v)
    (Classical.decPred _) Finset.univ).image fun x ↦ letterFreq (coordLetter k j) x

/-- Membership characterization for `kCounterReachFreqs`. -/
@[simp, grind =]
lemma mem_kCounterReachFreqs {k n : ℕ} {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    {t : Fin (n + 1)} {v : P.V t} {j : Fin (k - 1)} {c : ℕ} :
    c ∈ kCounterReachFreqs P t v j ↔
      ∃ x : Fin t.1 → Fin k, P.evalPrefix t x = v ∧ letterFreq (coordLetter k j) x = c := by
  rw [kCounterReachFreqs]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every vertex in `P.V t` has nonempty reachable frequency set `kCounterReachFreqs P t v j`. -/
theorem kCounterReachFreqs_nonempty {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin (k - 1)) :
    (kCounterReachFreqs P t v j).Nonempty := by
  obtain ⟨x, hx⟩ := P.evalPrefix_reachable t v
  exact ⟨letterFreq (coordLetter k j) x,
    mem_kCounterReachFreqs.mpr ⟨x, hx, rfl⟩⟩

/-- Any prefix reaching `v` contributes its frequency of `coordLetter k j` to
`kCounterReachFreqs P t v j`. -/
theorem letterFreq_mem_kCounterReachFreqs {k n : ℕ} {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    {t : Fin (n + 1)} {v : P.V t} {x : Fin t.1 → Fin k} (hx : P.evalPrefix t x = v)
    (j : Fin (k - 1)) :
    letterFreq (coordLetter k j) x ∈ kCounterReachFreqs P t v j :=
  mem_kCounterReachFreqs.mpr ⟨x, hx, rfl⟩

/-- Minimum reachable frequency of `coordLetter k j` at vertex `v` in layer `t`. -/
noncomputable def kCounterRectMin {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin (k - 1)) : ℕ :=
  (kCounterReachFreqs P t v j).min' (kCounterReachFreqs_nonempty P t v j)

/-- Maximum reachable frequency of `coordLetter k j` at vertex `v` in layer `t`. -/
noncomputable def kCounterRectMax {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin (k - 1)) : ℕ :=
  (kCounterReachFreqs P t v j).max' (kCounterReachFreqs_nonempty P t v j)

/-- `(k - 1)`-dimensional rectangle label `R(v)` of vertex `v` in layer `t` of `P`. -/
noncomputable def kCounterRect {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ) :=
  (kCounterRectMin P t v, kCounterRectMax P t v)

/-- Lower-corner coordinate evaluation of `kCounterRect P t v`. -/
@[simp, grind =]
lemma kCounterRect_fst_apply {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin (k - 1)) :
    (kCounterRect P t v).1 j = kCounterRectMin P t v j := by rfl

/-- Upper-corner coordinate evaluation of `kCounterRect P t v`. -/
@[simp, grind =]
lemma kCounterRect_snd_apply {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin (k - 1)) :
    (kCounterRect P t v).2 j = kCounterRectMax P t v j := by rfl

/-- Collection `R_t` of all rectangle labels in layer `t` of `P`. -/
noncomputable def kCounterRectSet {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) : Finset ((Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)) :=
  Finset.univ.image (kCounterRect P t)

/-- Membership characterization for `kCounterRectSet`. -/
@[simp, grind =]
lemma mem_kCounterRectSet {k n : ℕ} {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    {t : Fin (n + 1)} {R : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)} :
    R ∈ kCounterRectSet P t ↔ ∃ v : P.V t, kCounterRect P t v = R := by
  rw [kCounterRectSet]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- Every vertex's rectangle label belongs to `kCounterRectSet P t`. -/
theorem kCounterRect_mem_kCounterRectSet {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) :
    kCounterRect P t v ∈ kCounterRectSet P t :=
  mem_kCounterRectSet.mpr ⟨v, rfl⟩

/-- Lower-bound property of `kCounterRectMin` for any prefix reaching `v`. -/
theorem kCounterRectMin_le_of_evalPrefix {k n : ℕ} {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    {t : Fin (n + 1)} {v : P.V t} {x : Fin t.1 → Fin k} (hx : P.evalPrefix t x = v)
    (j : Fin (k - 1)) :
    kCounterRectMin P t v j ≤ letterFreq (coordLetter k j) x :=
  Finset.min'_le _ _ (letterFreq_mem_kCounterReachFreqs hx j)

/-- Upper-bound property of `kCounterRectMax` for any prefix reaching `v`. -/
theorem le_kCounterRectMax_of_evalPrefix {k n : ℕ} {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    {t : Fin (n + 1)} {v : P.V t} {x : Fin t.1 → Fin k} (hx : P.evalPrefix t x = v)
    (j : Fin (k - 1)) :
    letterFreq (coordLetter k j) x ≤ kCounterRectMax P t v j :=
  Finset.le_max' _ _ (letterFreq_mem_kCounterReachFreqs hx j)

/-- Every `k`-counter rectangle label has lower endpoint at most its upper endpoint. -/
theorem kCounterRectMin_le_max {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin (k - 1)) :
    kCounterRectMin P t v j ≤ kCounterRectMax P t v j :=
  Finset.min'_le _ _ (Finset.max'_mem _ (kCounterReachFreqs_nonempty P t v j))

/-- Every `k`-counter rectangle label in layer `t` has upper endpoint at most `t`. -/
theorem kCounterRectMax_le {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin (k - 1)) :
    kCounterRectMax P t v j ≤ t.1 := by
  have hmem : kCounterRectMax P t v j ∈ kCounterReachFreqs P t v j :=
    Finset.max'_mem _ (kCounterReachFreqs_nonempty P t v j)
  rcases mem_kCounterReachFreqs.mp hmem with ⟨x, _, hfx⟩
  rw [← hfx]
  exact letterFreq_le _ x

/-- Witness prefix reaching `v` with exact frequency `kCounterRectMin P t v j`. -/
theorem exists_prefix_letterFreq_eq_min {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin (k - 1)) :
    ∃ x : Fin t.1 → Fin k,
      P.evalPrefix t x = v ∧ letterFreq (coordLetter k j) x = kCounterRectMin P t v j :=
  mem_kCounterReachFreqs.mp (Finset.min'_mem _ (kCounterReachFreqs_nonempty P t v j))

/-- Witness prefix reaching `v` with exact frequency `kCounterRectMax P t v j`. -/
theorem exists_prefix_letterFreq_eq_max {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin (k - 1)) :
    ∃ x : Fin t.1 → Fin k,
      P.evalPrefix t x = v ∧ letterFreq (coordLetter k j) x = kCounterRectMax P t v j :=
  mem_kCounterReachFreqs.mp (Finset.max'_mem _ (kCounterReachFreqs_nonempty P t v j))

/-- Layer `0` rectangle labeling consists solely of the origin box `(0, 0)`. -/
theorem kCounterRectSet_zero {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)) :
    kCounterRectSet P 0 = {(0, 0)} := by
  have h0 : ∀ v : P.V 0, kCounterRect P 0 v = (0, 0) := fun v ↦ by
    ext j
    · have hle := kCounterRectMax_le P 0 v j
      have hmin := kCounterRectMin_le_max P 0 v j
      change kCounterRectMin P 0 v j = 0
      have hz : (0 : Fin (n + 1)).1 = 0 := by rfl
      omega
    · have hle := kCounterRectMax_le P 0 v j
      change kCounterRectMax P 0 v j = 0
      have hz : (0 : Fin (n + 1)).1 = 0 := by rfl
      omega
  ext R
  rw [mem_kCounterRectSet, Finset.mem_singleton]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ h0 v, fun hR ↦ ⟨P.start, hR ▸ h0 P.start⟩⟩

private lemma letterFreq_snoc {k t : ℕ} (c a : Fin k) (x : Fin t → Fin k) :
    letterFreq c (Fin.snoc (α := fun _ ↦ Fin k) x a) =
      letterFreq c x + if a = c then 1 else 0 := by
  rw [letterFreq_eq_card_filter, letterFreq_eq_card_filter, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma kCounterRect_step_general {k n t : ℕ} (ht : t < n)
    (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (v : P.V ⟨t, Nat.lt_succ_of_lt ht⟩) (a : Fin k) (z : Fin (k - 1) → ℕ)
    (hz : ∀ j : Fin (k - 1), (if a = coordLetter k j then 1 else 0) = z j) :
    rectSub (rectShift (kCounterRect P ⟨t, Nat.lt_succ_of_lt ht⟩ v) z)
      (kCounterRect P ⟨t + 1, Nat.succ_lt_succ ht⟩ (P.step ⟨t, ht⟩ v a)) := by
  intro j
  rw [rectShift_fst_apply, rectShift_snd_apply, kCounterRect_fst_apply, kCounterRect_snd_apply,
    kCounterRect_fst_apply, kCounterRect_snd_apply]
  obtain ⟨p, hpv, hpf⟩ :=
    exists_prefix_letterFreq_eq_min P ⟨t, Nat.lt_succ_of_lt ht⟩ v j
  obtain ⟨q, hqv, hqf⟩ :=
    exists_prefix_letterFreq_eq_max P ⟨t, Nat.lt_succ_of_lt ht⟩ v j
  let p' : Fin (t + 1) → Fin k := Fin.snoc (α := fun _ ↦ Fin k) p a
  let q' : Fin (t + 1) → Fin k := Fin.snoc (α := fun _ ↦ Fin k) q a
  have hp'v : P.evalPrefix ⟨t + 1, Nat.succ_lt_succ ht⟩ p' = P.step ⟨t, ht⟩ v a := by
    rw [P.evalPrefix_step_right ht p']
    have hsub : (fun i : Fin t ↦ p' i.castSucc) = p := by
      ext i
      simp [p']
    have hlast : p' (Fin.last t) = a := by simp [p']
    rw [hsub, hlast, hpv]
  have hq'v : P.evalPrefix ⟨t + 1, Nat.succ_lt_succ ht⟩ q' = P.step ⟨t, ht⟩ v a := by
    rw [P.evalPrefix_step_right ht q']
    have hsub : (fun i : Fin t ↦ q' i.castSucc) = q := by
      ext i
      simp [q']
    have hlast : q' (Fin.last t) = a := by simp [q']
    rw [hsub, hlast, hqv]
  have hp'f : letterFreq (coordLetter k j) p' =
      kCounterRectMin P ⟨t, Nat.lt_succ_of_lt ht⟩ v j + z j := by
    rw [letterFreq_snoc, hpf, hz j]
  have hq'f : letterFreq (coordLetter k j) q' =
      kCounterRectMax P ⟨t, Nat.lt_succ_of_lt ht⟩ v j + z j := by
    rw [letterFreq_snoc, hqf, hz j]
  exact ⟨hp'f ▸ kCounterRectMin_le_of_evalPrefix hp'v j,
    hq'f ▸ le_kCounterRectMax_of_evalPrefix hq'v j⟩

/-- Single-step transition property for `k`-counter rectangle labelings: every rectangle `R` in
layer `t < n` has `R` and each unit-coordinate shift `R + e_l` contained in some rectangle of
layer `t + 1`. -/
theorem prop_rect_k_counter_step {k n t : ℕ} (hk : 1 ≤ k) (ht : t < n)
    (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    {R : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)}
    (hR : R ∈ kCounterRectSet P ⟨t, Nat.lt_succ_of_lt ht⟩) :
    (∃ R' ∈ kCounterRectSet P ⟨t + 1, Nat.succ_lt_succ ht⟩, rectSub R R') ∧
      ∀ l : Fin (k - 1),
        ∃ R' ∈ kCounterRectSet P ⟨t + 1, Nat.succ_lt_succ ht⟩,
          rectSub (rectShift R (Pi.single l 1)) R' := by
  rcases mem_kCounterRectSet.mp hR with ⟨v, rfl⟩
  constructor
  · let a₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    refine ⟨kCounterRect P ⟨t + 1, Nat.succ_lt_succ ht⟩ (P.step ⟨t, ht⟩ v a₀),
      kCounterRect_mem_kCounterRectSet _ _ _, ?_⟩
    have hsub := kCounterRect_step_general ht P v a₀ 0 fun j ↦ by
      have hne : a₀ ≠ coordLetter k j := (coordLetter_ne_last hk j).symm
      simp [hne]
    intro j
    have hj := hsub j
    simpa only [rectShift_fst_apply, rectShift_snd_apply, Pi.zero_apply, add_zero] using hj
  · intro l
    refine ⟨kCounterRect P ⟨t + 1, Nat.succ_lt_succ ht⟩ (P.step ⟨t, ht⟩ v (coordLetter k l)),
      kCounterRect_mem_kCounterRectSet _ _ _, ?_⟩
    refine kCounterRect_step_general ht P v (coordLetter k l) (Pi.single l 1) fun j ↦ ?_
    by_cases hlj : l = j
    · subst hlj
      simp
    · have hne : coordLetter k l ≠ coordLetter k j :=
        fun h ↦ hlj ((coordLetter_injective k) h)
      have hjne : j ≠ l := fun h ↦ hlj h.symm
      simp [hne, hjne]

/-- The number of rectangle labels in layer `t` is at most the width of `P`. -/
theorem kCounterRectSet_card_le {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ))
    (t : Fin (n + 1)) :
    (kCounterRectSet P t).card ≤ P.width := by
  calc
    (kCounterRectSet P t).card
      ≤ (Finset.univ : Finset (P.V t)).card := by
        rw [kCounterRectSet]
        exact Finset.card_image_le
    _ = Fintype.card (P.V t) := Finset.card_univ
    _ ≤ P.width := P.card_layer_le_width t

/-- Terminal diameter bound for `k`-counter rectangle labelings: if `P` computes `k`-counter
approximate counting with additive error `Δ`, every terminal rectangle `R ∈ R_n` satisfies
`R.1 j ≤ R.2 j` and `(R.2 j : ℝ) - (R.1 j : ℝ) ≤ 2 * Δ` in every coordinate `j`. -/
theorem prop_rect_k_counter_final {k n : ℕ} {Δ : ℝ}
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)} (hP : ComputesApproxCountK k n Δ P)
    {R : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)}
    (hR : R ∈ kCounterRectSet P (Fin.last n)) (j : Fin (k - 1)) :
    R.1 j ≤ R.2 j ∧ (R.2 j : ℝ) - (R.1 j : ℝ) ≤ 2 * Δ := by
  rcases mem_kCounterRectSet.mp hR with ⟨v, rfl⟩
  rw [kCounterRect_fst_apply, kCounterRect_snd_apply]
  refine ⟨kCounterRectMin_le_max P (Fin.last n) v j, ?_⟩
  obtain ⟨xa, hxa, hfa⟩ := exists_prefix_letterFreq_eq_min P (Fin.last n) v j
  obtain ⟨xb, hxb, hfb⟩ := exists_prefix_letterFreq_eq_max P (Fin.last n) v j
  have ha_err : |P.output v (coordLetter k j) - (kCounterRectMin P (Fin.last n) v j : ℝ)| ≤ Δ := by
    have h := computesApproxCountK_iff.mp hP xa (coordLetter k j)
    rwa [P.run_eq, P.eval_eq_evalPrefix_last, hxa, hfa] at h
  have hb_err : |P.output v (coordLetter k j) - (kCounterRectMax P (Fin.last n) v j : ℝ)| ≤ Δ := by
    have h := computesApproxCountK_iff.mp hP xb (coordLetter k j)
    rwa [P.run_eq, P.eval_eq_evalPrefix_last, hxb, hfb] at h
  rw [abs_le] at ha_err hb_err
  linarith

/-- Integer floor form of `prop_rect_k_counter_final`. -/
theorem prop_rect_k_counter_final_floor {k n : ℕ} {Δ : ℝ}
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)} (hP : ComputesApproxCountK k n Δ P)
    {R : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)}
    (hR : R ∈ kCounterRectSet P (Fin.last n)) (j : Fin (k - 1)) :
    R.2 j - R.1 j ≤ Nat.floor (2 * Δ) := by
  have hfin := prop_rect_k_counter_final hP hR j
  refine Nat.le_floor ?_
  rw [Nat.cast_sub hfin.1]
  exact hfin.2

private def kCounterCumSum {d : ℕ} (x : Fin d → ℕ) (m : ℕ) : ℕ :=
  ∑ r : Fin d, if r.1 < m then x r else 0

private lemma kCounterCumSum_zero {d : ℕ} (x : Fin d → ℕ) : kCounterCumSum x 0 = 0 := by
  simp [kCounterCumSum]

private lemma kCounterCumSum_mono {d : ℕ} (x : Fin d → ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    kCounterCumSum x m₁ ≤ kCounterCumSum x m₂ := by
  refine Finset.sum_le_sum fun r _ ↦ ?_
  split_ifs <;> omega

private lemma kCounterCumSum_succ {d : ℕ} (x : Fin d → ℕ) (j : Fin d) :
    kCounterCumSum x (j.1 + 1) = kCounterCumSum x j.1 + x j := by
  have hsplit : ∀ r : Fin d,
      (if r.1 < j.1 + 1 then x r else 0) =
        (if r.1 < j.1 then x r else 0) + (if r = j then x r else 0) := by
    intro r
    rcases lt_trichotomy r.1 j.1 with hlt | heq | hgt
    · have hne : r ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · have hreq : r = j := Fin.ext heq
      subst hreq
      simp
    · have hne : r ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hgt
      have h1 : ¬ (r.1 < j.1) := by omega
      have h2 : ¬ (r.1 < j.1 + 1) := by omega
      simp [h1, h2, hne]
  simp only [kCounterCumSum]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

private lemma kCounterCumSum_full {d : ℕ} (x : Fin d → ℕ) :
    kCounterCumSum x d = ∑ r : Fin d, x r := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [r.2]

private lemma exists_word_letterFreq_eq {k t : ℕ} (hk : 1 ≤ k) (x : Fin (k - 1) → ℕ)
    (hx : ∑ j : Fin (k - 1), x j ≤ t) :
    ∃ y : Fin t → Fin k, ∀ j : Fin (k - 1), letterFreq (coordLetter k j) y = x j := by
  let S (i : Fin t) : Finset (Fin (k - 1)) :=
    Finset.univ.filter fun r : Fin (k - 1) ↦ kCounterCumSum x (r.1 + 1) ≤ i.1
  let y : Fin t → Fin k := fun i ↦
    ⟨(S i).card,
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin (k - 1)))
        (Nat.sub_lt hk Nat.zero_lt_one)⟩
  refine ⟨y, fun j ↦ ?_⟩
  have hchar : ∀ i : Fin t,
      y i = coordLetter k j ↔
        kCounterCumSum x j.1 ≤ i.1 ∧ i.1 < kCounterCumSum x (j.1 + 1) := by
    intro i
    rw [Fin.ext_iff, coordLetter_val]
    change (S i).card = j.1 ↔ kCounterCumSum x j.1 ≤ i.1 ∧ i.1 < kCounterCumSum x (j.1 + 1)
    constructor
    · intro hcard
      have hnot : i.1 < kCounterCumSum x (j.1 + 1) := by
        by_contra hle
        push Not at hle
        have hsub : Finset.univ.filter (fun r : Fin (k - 1) ↦ r.1 < j.1 + 1) ⊆ S i := by
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          exact ⟨Finset.mem_univ _,
            (kCounterCumSum_mono x (Nat.lt_succ_iff.mp (by omega) : r.1 + 1 ≤ j.1 + 1)).trans hle⟩
        have hlen := Finset.card_le_card hsub
        rw [card_filter_lt_fin (k - 1) (j.1 + 1) (by omega)] at hlen
        omega
      have hge : kCounterCumSum x j.1 ≤ i.1 := by
        by_contra hlt
        push Not at hlt
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · rw [hj0, kCounterCumSum_zero] at hlt
          omega
        · have hsub : S i ⊆ Finset.univ.filter (fun r : Fin (k - 1) ↦ r.1 < j.1 - 1) := by
            intro r hr
            rw [Finset.mem_filter] at hr ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hnr
            have hle : j.1 ≤ r.1 + 1 := by omega
            exact absurd ((kCounterCumSum_mono x hle).trans hr.2) (not_le_of_gt hlt)
          have hlen := Finset.card_le_card hsub
          rw [card_filter_lt_fin (k - 1) (j.1 - 1) (by omega)] at hlen
          omega
      exact ⟨hge, hnot⟩
    · rintro ⟨hge, hlt⟩
      have hEq : S i = Finset.univ.filter (fun r : Fin (k - 1) ↦ r.1 < j.1) := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hr
          by_contra hnr
          have hle : j.1 + 1 ≤ r.1 + 1 := by omega
          exact absurd ((kCounterCumSum_mono x hle).trans hr) (not_le_of_gt hlt)
        · intro hr
          exact (kCounterCumSum_mono x (by omega : r.1 + 1 ≤ j.1)).trans hge
      rw [hEq]
      exact card_filter_lt_fin (k - 1) j.1 (by omega)
  rw [letterFreq_eq_card_filter]
  have hfilt : (Finset.univ.filter fun i : Fin t ↦ y i = coordLetter k j) =
      Finset.univ.filter fun i : Fin t ↦
        kCounterCumSum x j.1 ≤ i.1 ∧ i.1 < kCounterCumSum x j.1 + x j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hchar i, kCounterCumSum_succ]
  rw [hfilt]
  have had : kCounterCumSum x j.1 + x j ≤ t := by
    calc
      kCounterCumSum x j.1 + x j
        = kCounterCumSum x (j.1 + 1) := (kCounterCumSum_succ x j).symm
      _ ≤ kCounterCumSum x (k - 1) := kCounterCumSum_mono x j.2
      _ = ∑ r : Fin (k - 1), x r := kCounterCumSum_full x
      _ ≤ t := hx
  exact card_filter_Ico_fin t (kCounterCumSum x j.1) (x j) had

/-- Every lattice point `x : Fin (k - 1) → ℕ` in the `t`-simplex `∑ j, x j ≤ t` (with `1 ≤ k`
and `t ≤ n`) belongs to at least one rectangle in `kCounterRectSet P ⟨t, _⟩`. -/
theorem exists_rect_mem_kCounterRectSet {k n t : ℕ} (hk : 1 ≤ k) (ht : t ≤ n)
    (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)) {x : Fin (k - 1) → ℕ}
    (hx : ∑ j : Fin (k - 1), x j ≤ t) :
    ∃ R ∈ kCounterRectSet P ⟨t, Nat.lt_succ_of_le ht⟩, rectMem R x := by
  obtain ⟨y, hy⟩ := exists_word_letterFreq_eq hk x hx
  let t' : Fin (n + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  let y' : Fin t'.1 → Fin k := y
  refine ⟨kCounterRect P t' (P.evalPrefix t' y'), kCounterRect_mem_kCounterRectSet P t' _,
    fun j ↦ ?_⟩
  have hyj : letterFreq (coordLetter k j) y' = x j := hy j
  rw [kCounterRect_fst_apply, kCounterRect_snd_apply, ← hyj]
  exact ⟨kCounterRectMin_le_of_evalPrefix rfl j, le_kCounterRectMax_of_evalPrefix rfl j⟩

end KCounterRectangle

/-! ### 3. `k`-Parallel Rectangle Labeling -/

section KParallelRectangle

/-- Finite set of coordinate-`j` counts of `1` among length-`t` prefixes reaching vertex `v` in
layer `t` of a `k`-parallel ROBP `P`. -/
noncomputable def kParallelReachFreqs {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin k) : Finset ℕ :=
  (@Finset.filter (Fin t.1 → Fin k → Fin 2) (fun x ↦ P.evalPrefix t x = v)
    (Classical.decPred _) Finset.univ).image fun x ↦ parallelCoordCount j x

/-- Membership characterization for `kParallelReachFreqs`. -/
@[simp, grind =]
lemma mem_kParallelReachFreqs {k n : ℕ} {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    {t : Fin (n + 1)} {v : P.V t} {j : Fin k} {c : ℕ} :
    c ∈ kParallelReachFreqs P t v j ↔
      ∃ x : Fin t.1 → Fin k → Fin 2, P.evalPrefix t x = v ∧ parallelCoordCount j x = c := by
  rw [kParallelReachFreqs]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every vertex in `P.V t` has nonempty reachable count set `kParallelReachFreqs P t v j`. -/
theorem kParallelReachFreqs_nonempty {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin k) :
    (kParallelReachFreqs P t v j).Nonempty := by
  obtain ⟨x, hx⟩ := P.evalPrefix_reachable t v
  exact ⟨parallelCoordCount j x,
    mem_kParallelReachFreqs.mpr ⟨x, hx, rfl⟩⟩

/-- Any prefix reaching `v` contributes its coordinate-`j` `1`-count to
`kParallelReachFreqs P t v j`. -/
theorem parallelCoordCount_mem_kParallelReachFreqs {k n : ℕ}
    {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    {t : Fin (n + 1)} {v : P.V t} {x : Fin t.1 → Fin k → Fin 2} (hx : P.evalPrefix t x = v)
    (j : Fin k) :
    parallelCoordCount j x ∈ kParallelReachFreqs P t v j :=
  mem_kParallelReachFreqs.mpr ⟨x, hx, rfl⟩

/-- Minimum reachable coordinate-`j` `1`-count at vertex `v` in layer `t`. -/
noncomputable def kParallelRectMin {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin k) : ℕ :=
  (kParallelReachFreqs P t v j).min' (kParallelReachFreqs_nonempty P t v j)

/-- Maximum reachable coordinate-`j` `1`-count at vertex `v` in layer `t`. -/
noncomputable def kParallelRectMax {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin k) : ℕ :=
  (kParallelReachFreqs P t v j).max' (kParallelReachFreqs_nonempty P t v j)

/-- `k`-dimensional rectangle label `R(v)` of vertex `v` in layer `t` of a `k`-parallel ROBP `P`. -/
noncomputable def kParallelRect {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) : (Fin k → ℕ) × (Fin k → ℕ) :=
  (kParallelRectMin P t v, kParallelRectMax P t v)

/-- Lower-corner coordinate evaluation of `kParallelRect P t v`. -/
@[simp, grind =]
lemma kParallelRect_fst_apply {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin k) :
    (kParallelRect P t v).1 j = kParallelRectMin P t v j := by rfl

/-- Upper-corner coordinate evaluation of `kParallelRect P t v`. -/
@[simp, grind =]
lemma kParallelRect_snd_apply {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin k) :
    (kParallelRect P t v).2 j = kParallelRectMax P t v j := by rfl

/-- Collection `R_t` of all rectangle labels in layer `t` of a `k`-parallel ROBP `P`. -/
noncomputable def kParallelRectSet {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  Finset.univ.image (kParallelRect P t)

/-- Membership characterization for `kParallelRectSet`. -/
@[simp, grind =]
lemma mem_kParallelRectSet {k n : ℕ} {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    {t : Fin (n + 1)} {R : (Fin k → ℕ) × (Fin k → ℕ)} :
    R ∈ kParallelRectSet P t ↔ ∃ v : P.V t, kParallelRect P t v = R := by
  rw [kParallelRectSet]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- Every vertex's rectangle label belongs to `kParallelRectSet P t`. -/
theorem kParallelRect_mem_kParallelRectSet {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) :
    kParallelRect P t v ∈ kParallelRectSet P t :=
  mem_kParallelRectSet.mpr ⟨v, rfl⟩

/-- Lower-bound property of `kParallelRectMin` for any prefix reaching `v`. -/
theorem kParallelRectMin_le_of_evalPrefix {k n : ℕ}
    {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    {t : Fin (n + 1)} {v : P.V t} {x : Fin t.1 → Fin k → Fin 2} (hx : P.evalPrefix t x = v)
    (j : Fin k) :
    kParallelRectMin P t v j ≤ parallelCoordCount j x :=
  Finset.min'_le _ _ (parallelCoordCount_mem_kParallelReachFreqs hx j)

/-- Upper-bound property of `kParallelRectMax` for any prefix reaching `v`. -/
theorem le_kParallelRectMax_of_evalPrefix {k n : ℕ}
    {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    {t : Fin (n + 1)} {v : P.V t} {x : Fin t.1 → Fin k → Fin 2} (hx : P.evalPrefix t x = v)
    (j : Fin k) :
    parallelCoordCount j x ≤ kParallelRectMax P t v j :=
  Finset.le_max' _ _ (parallelCoordCount_mem_kParallelReachFreqs hx j)

/-- Every `k`-parallel rectangle label has lower endpoint at most its upper endpoint. -/
theorem kParallelRectMin_le_max {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin k) :
    kParallelRectMin P t v j ≤ kParallelRectMax P t v j :=
  Finset.min'_le _ _ (Finset.max'_mem _ (kParallelReachFreqs_nonempty P t v j))

/-- Every `k`-parallel rectangle label in layer `t` has upper endpoint at most `t`. -/
theorem kParallelRectMax_le {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin k) :
    kParallelRectMax P t v j ≤ t.1 := by
  have hmem : kParallelRectMax P t v j ∈ kParallelReachFreqs P t v j :=
    Finset.max'_mem _ (kParallelReachFreqs_nonempty P t v j)
  rcases mem_kParallelReachFreqs.mp hmem with ⟨x, _, hfx⟩
  rw [← hfx]
  exact parallelCoordCount_le _ x

/-- Witness prefix reaching `v` with exact coordinate-`j` count `kParallelRectMin P t v j`. -/
theorem exists_prefix_parallelCoordCount_eq_min {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin k) :
    ∃ x : Fin t.1 → Fin k → Fin 2,
      P.evalPrefix t x = v ∧ parallelCoordCount j x = kParallelRectMin P t v j :=
  mem_kParallelReachFreqs.mp (Finset.min'_mem _ (kParallelReachFreqs_nonempty P t v j))

/-- Witness prefix reaching `v` with exact coordinate-`j` count `kParallelRectMax P t v j`. -/
theorem exists_prefix_parallelCoordCount_eq_max {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (t : Fin (n + 1)) (v : P.V t) (j : Fin k) :
    ∃ x : Fin t.1 → Fin k → Fin 2,
      P.evalPrefix t x = v ∧ parallelCoordCount j x = kParallelRectMax P t v j :=
  mem_kParallelReachFreqs.mp (Finset.max'_mem _ (kParallelReachFreqs_nonempty P t v j))

/-- Layer `0` rectangle labeling for a `k`-parallel ROBP consists solely of `(0, 0)`. -/
theorem kParallelRectSet_zero {k n : ℕ} (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)) :
    kParallelRectSet P 0 = {(0, 0)} := by
  have h0 : ∀ v : P.V 0, kParallelRect P 0 v = (0, 0) := fun v ↦ by
    ext j
    · have hle := kParallelRectMax_le P 0 v j
      have hmin := kParallelRectMin_le_max P 0 v j
      change kParallelRectMin P 0 v j = 0
      have hz : (0 : Fin (n + 1)).1 = 0 := by rfl
      omega
    · have hle := kParallelRectMax_le P 0 v j
      change kParallelRectMax P 0 v j = 0
      have hz : (0 : Fin (n + 1)).1 = 0 := by rfl
      omega
  ext R
  rw [mem_kParallelRectSet, Finset.mem_singleton]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ h0 v, fun hR ↦ ⟨P.start, hR ▸ h0 P.start⟩⟩

private lemma parallelCoordCount_snoc {k t : ℕ} (j : Fin k) (z : Fin k → Fin 2)
    (x : Fin t → Fin k → Fin 2) :
    parallelCoordCount j (Fin.snoc (α := fun _ ↦ Fin k → Fin 2) x z) =
      parallelCoordCount j x + (z j : ℕ) := by
  rw [parallelCoordCount_eq_card_filter, parallelCoordCount_eq_card_filter, Finset.card_filter,
    Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  congr 1
  rcases Fin.exists_fin_two.mp ⟨z j, rfl⟩ with hz | hz <;> simp [hz]

/-- Single-step transition property for `k`-parallel rectangle labelings: for every rectangle `R`
in layer `t < n` and every Boolean vector `z : Fin k → Fin 2`, the shifted rectangle
`rectShift R (fun j ↦ (z j : ℕ))` is contained in some rectangle of layer `t + 1`. -/
theorem prop_rect_k_par_step {k n t : ℕ} (ht : t < n)
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    {R : (Fin k → ℕ) × (Fin k → ℕ)}
    (hR : R ∈ kParallelRectSet P ⟨t, Nat.lt_succ_of_lt ht⟩) (z : Fin k → Fin 2) :
    ∃ R' ∈ kParallelRectSet P ⟨t + 1, Nat.succ_lt_succ ht⟩,
      rectSub (rectShift R (fun j ↦ (z j : ℕ))) R' := by
  rcases mem_kParallelRectSet.mp hR with ⟨v, rfl⟩
  refine ⟨kParallelRect P ⟨t + 1, Nat.succ_lt_succ ht⟩ (P.step ⟨t, ht⟩ v z),
    kParallelRect_mem_kParallelRectSet _ _ _, fun j ↦ ?_⟩
  rw [rectShift_fst_apply, rectShift_snd_apply, kParallelRect_fst_apply, kParallelRect_snd_apply,
    kParallelRect_fst_apply, kParallelRect_snd_apply]
  obtain ⟨p, hpv, hpf⟩ :=
    exists_prefix_parallelCoordCount_eq_min P ⟨t, Nat.lt_succ_of_lt ht⟩ v j
  obtain ⟨q, hqv, hqf⟩ :=
    exists_prefix_parallelCoordCount_eq_max P ⟨t, Nat.lt_succ_of_lt ht⟩ v j
  let p' : Fin (t + 1) → Fin k → Fin 2 := Fin.snoc (α := fun _ ↦ Fin k → Fin 2) p z
  let q' : Fin (t + 1) → Fin k → Fin 2 := Fin.snoc (α := fun _ ↦ Fin k → Fin 2) q z
  have hp'v : P.evalPrefix ⟨t + 1, Nat.succ_lt_succ ht⟩ p' = P.step ⟨t, ht⟩ v z := by
    rw [P.evalPrefix_step_right ht p']
    have hsub : (fun i : Fin t ↦ p' i.castSucc) = p := by
      ext i
      simp [p']
    have hlast : p' (Fin.last t) = z := by simp [p']
    rw [hsub, hlast, hpv]
  have hq'v : P.evalPrefix ⟨t + 1, Nat.succ_lt_succ ht⟩ q' = P.step ⟨t, ht⟩ v z := by
    rw [P.evalPrefix_step_right ht q']
    have hsub : (fun i : Fin t ↦ q' i.castSucc) = q := by
      ext i
      simp [q']
    have hlast : q' (Fin.last t) = z := by simp [q']
    rw [hsub, hlast, hqv]
  have hp'f : parallelCoordCount j p' =
      kParallelRectMin P ⟨t, Nat.lt_succ_of_lt ht⟩ v j + (z j : ℕ) := by
    rw [parallelCoordCount_snoc, hpf]
  have hq'f : parallelCoordCount j q' =
      kParallelRectMax P ⟨t, Nat.lt_succ_of_lt ht⟩ v j + (z j : ℕ) := by
    rw [parallelCoordCount_snoc, hqf]
  exact ⟨hp'f ▸ kParallelRectMin_le_of_evalPrefix hp'v j,
    hq'f ▸ le_kParallelRectMax_of_evalPrefix hq'v j⟩

/-- The number of `k`-parallel rectangle labels in layer `t` is at most the width of `P`. -/
theorem kParallelRectSet_card_le {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)) (t : Fin (n + 1)) :
    (kParallelRectSet P t).card ≤ P.width := by
  calc
    (kParallelRectSet P t).card
      ≤ (Finset.univ : Finset (P.V t)).card := by
        rw [kParallelRectSet]
        exact Finset.card_image_le
    _ = Fintype.card (P.V t) := Finset.card_univ
    _ ≤ P.width := P.card_layer_le_width t

/-- Terminal diameter bound for `k`-parallel rectangle labelings: if `P` computes `k`-parallel
approximate counting with additive error `Δ`, every terminal rectangle `R ∈ R_n` satisfies
`R.1 j ≤ R.2 j` and `(R.2 j : ℝ) - (R.1 j : ℝ) ≤ 2 * Δ` in every coordinate `j`. -/
theorem prop_rect_k_par_final {k n : ℕ} {Δ : ℝ}
    {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    (hP : ComputesApproxCountParallel k n Δ P)
    {R : (Fin k → ℕ) × (Fin k → ℕ)}
    (hR : R ∈ kParallelRectSet P (Fin.last n)) (j : Fin k) :
    R.1 j ≤ R.2 j ∧ (R.2 j : ℝ) - (R.1 j : ℝ) ≤ 2 * Δ := by
  rcases mem_kParallelRectSet.mp hR with ⟨v, rfl⟩
  rw [kParallelRect_fst_apply, kParallelRect_snd_apply]
  refine ⟨kParallelRectMin_le_max P (Fin.last n) v j, ?_⟩
  obtain ⟨xa, hxa, hfa⟩ := exists_prefix_parallelCoordCount_eq_min P (Fin.last n) v j
  obtain ⟨xb, hxb, hfb⟩ := exists_prefix_parallelCoordCount_eq_max P (Fin.last n) v j
  have ha_err : |P.output v j - (kParallelRectMin P (Fin.last n) v j : ℝ)| ≤ Δ := by
    have h := computesApproxCountParallel_iff.mp hP xa j
    rwa [P.run_eq, P.eval_eq_evalPrefix_last, hxa, hfa] at h
  have hb_err : |P.output v j - (kParallelRectMax P (Fin.last n) v j : ℝ)| ≤ Δ := by
    have h := computesApproxCountParallel_iff.mp hP xb j
    rwa [P.run_eq, P.eval_eq_evalPrefix_last, hxb, hfb] at h
  rw [abs_le] at ha_err hb_err
  linarith

/-- Every lattice point `x : Fin k → ℕ` in `{0, …, t} ^ k` (with `t ≤ n`) belongs to at least
one rectangle in `kParallelRectSet P ⟨t, _⟩`. -/
theorem exists_rect_mem_kParallelRectSet {k n t : ℕ} (ht : t ≤ n)
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)) {x : Fin k → ℕ} (hx : ∀ j, x j ≤ t) :
    ∃ R ∈ kParallelRectSet P ⟨t, Nat.lt_succ_of_le ht⟩, rectMem R x := by
  let y : Fin t → Fin k → Fin 2 := fun i j ↦ if i.1 < x j then 1 else 0
  have hy : ∀ j : Fin k, parallelCoordCount j y = x j := by
    intro j
    rw [parallelCoordCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin t ↦ y i j = 1) =
        Finset.univ.filter fun i : Fin t ↦ 0 ≤ i.1 ∧ i.1 < 0 + x j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, zero_add, y]
      split_ifs with hlt <;> simp [hlt]
    rw [hfilt]
    exact card_filter_Ico_fin t 0 (x j) (by simpa using hx j)
  let t' : Fin (n + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  let y' : Fin t'.1 → Fin k → Fin 2 := y
  refine ⟨kParallelRect P t' (P.evalPrefix t' y'), kParallelRect_mem_kParallelRectSet P t' _,
    fun j ↦ ?_⟩
  have hyj : parallelCoordCount j y' = x j := hy j
  rw [kParallelRect_fst_apply, kParallelRect_snd_apply, ← hyj]
  exact ⟨kParallelRectMin_le_of_evalPrefix rfl j, le_kParallelRectMax_of_evalPrefix rfl j⟩

end KParallelRectangle

end Papers.arxiv_2406_12149
