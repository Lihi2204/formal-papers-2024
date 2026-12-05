module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Bailey, David Brown, Michael Snyder,
   Nicole Turner, "Dot Product Representations of Graphs Using Tropical Arithmetic",
   arXiv:2402.14953v1, https://arxiv.org/abs/2402.14953. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.SpineLabeling
public import Papers.arxiv_2402_14953.DualityAndBounds

import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Min-Plus Tropical Representations of Caterpillars, Forests, Paths, and Cycles

Faithful formalization of the caterpillar, caterpillar-forest, path, and cycle results from
Section 7 (`Tropical_ArXiv.tex`, lines 313–380) and Open Question 4 at `n = 5` (`L467`) of
Bailey–Brown–Snyder–Turner (`arXiv:2402.14953v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2402_14953`.

## Main declarations

- **Paper's explicit 2D min-plus caterpillar coordinate vectors (`L314-362`)**:
  `caterpillarSpineVec`, `caterpillarLeafVec`, `caterpillarForestVec`,
  `caterpillarForestVec_le_add_iff`.
- **Caterpillar bounds and exact values (`\ref{cat}`, `L313-364`)**:
  `caterpillar_has_two_min_tropical_dpr_of_ge_two`, `thm_caterpillar_min_tropical_le_two`,
  `thm_caterpillar_min_tropical_eq_two_of_not_threshold`.
- **Paths, induced caterpillars, and cycles (`L367-374`, `L467`)**:
  `cor_path_min_tropical_zero`, `cor_path_min_tropical_one`, `cor_path_min_tropical_two`,
  `cor_path_min_tropical_three`, `cor_path_min_tropical_eq_two`,
  `cor_induced_caterpillar_min_tropical_le`, `cor_cycle_min_tropical_le_three`,
  `minTropicalDotProductDim_cycleGraph_five`.
- **Caterpillar forests and repaired multi-component corollary (`L378-380`)**:
  `not_isThresholdGraph_of_exists_two_nontrivial_components`,
  `cor_caterpillar_forest_min_tropical_le_two`, `cor_caterpillar_forest_two_nontrivial_eq_two`,
  `two_component_caterpillar_forest_counterexample`.

## Source correspondence

- `Tropical_ArXiv.tex`:
  - `L313-364` (`\ref{cat}`): `caterpillarSpineVec`, `caterpillarLeafVec`,
    `caterpillarForestVec`, `caterpillarForestVec_le_add_iff`,
    `caterpillar_has_two_min_tropical_dpr_of_ge_two`, `thm_caterpillar_min_tropical_le_two`,
    `thm_caterpillar_min_tropical_eq_two_of_not_threshold`.
  - `L367-374` (`\ref{path}`, `\ref{cycle}`): `cor_path_min_tropical_eq_two`,
    `cor_induced_caterpillar_min_tropical_le`, `cor_cycle_min_tropical_le_three`.
  - `L378-380`: `not_isThresholdGraph_of_exists_two_nontrivial_components`,
    `cor_caterpillar_forest_min_tropical_le_two`, `cor_caterpillar_forest_two_nontrivial_eq_two`,
    `two_component_caterpillar_forest_counterexample`.
  - `L467` (Open Question 4 at `n = 5`): `minTropicalDotProductDim_cycleGraph_five`.

## Formalization Notes

- **Typo in leaf-spine table (`L355-360`)**: The constraints printed as `i ≠ k`, `i < k`, `i > k`
  in the second table of `\ref{cat}` refer to the spine vertex index `s` (`i ≠ s`, `i < s`,
  `i > s`), while `k ≥ 2` is the global denominator parameter chosen at `L314`. The construction
  itself is verified faithfully for arbitrary `k ≥ 2`.
- **Missing nontrivial-component hypothesis (`L378`)**: The corollary states that any graph with
  `k > 1` caterpillar components has `ρ_T(G) = 2`, which fails when fewer than two components
  contain edges (e.g., `K₂ ⊕g K₁` is a 2-component threshold caterpillar forest with `ρ_T = 1`).
  `cor_caterpillar_forest_two_nontrivial_eq_two` repairs the statement by requiring at least two
  components containing edges (`two_component_caterpillar_forest_counterexample` witnesses
  `K₂ ⊕g K₁`).
-/

public section

namespace Papers.arxiv_2402_14953

open SimpleGraph

/-! ### Explicit 2D min-plus caterpillar vectors and arithmetic (`L314-362`) -/

section CaterpillarVectors

private noncomputable def catQ (k m : ℕ) : ℝ :=
  1 / ((k + m : ℕ) : ℝ)

private lemma catQ_le_half {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : catQ k m ≤ 1 / 2 := by
  unfold catQ
  have hkm : (2 : ℝ) ≤ ((k + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + m)
  exact one_div_le_one_div_of_le (by norm_num) hkm

private lemma catQ_le_third {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m) : catQ k m ≤ 1 / 3 := by
  unfold catQ
  have hkm : (3 : ℝ) ≤ ((k + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + m)
  exact one_div_le_one_div_of_le (by norm_num) hkm

private lemma catQ_lt_of_lt {k m n : ℕ} (hk : 2 ≤ k) (hmn : m < n) :
    catQ k n < catQ k m := by
  unfold catQ
  have hkm : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + m)
  have hlt : ((k + m : ℕ) : ℝ) < ((k + n : ℕ) : ℝ) := by exact_mod_cast (by omega : k + m < k + n)
  exact one_div_lt_one_div_of_lt hkm hlt

private lemma catQ_div_eq_one_sub {k d : ℕ} :
    ((k + d : ℕ) : ℝ) / ((k + d + 1 : ℕ) : ℝ) = 1 - catQ k (d + 1) := by
  unfold catQ
  have hne : ((k + d : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hcast1 : ((k + d + 1 : ℕ) : ℝ) = ((k + d : ℕ) : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((k + (d + 1) : ℕ) : ℝ) = ((k + d : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2]
  field_simp
  ring

/-- The paper's explicit `2`-dimensional min-plus spine coordinate vector `x(i) ∈ ℝ²` (`L315-322`)
for spine index `i ≥ 1` and denominator offset `k ≥ 2`, where `d = (i - 1) / 2`. -/
@[expose]
noncomputable def caterpillarSpineVec (k i : ℕ) : Fin 2 → ℝ :=
  let d := (i - 1) / 2
  if Odd i then
    ![1 / ((k + d : ℕ) : ℝ), ((k + d : ℕ) : ℝ) / ((k + d + 1 : ℕ) : ℝ)]
  else
    ![((k + d : ℕ) : ℝ) / ((k + d + 1 : ℕ) : ℝ), 1 / ((k + d + 1 : ℕ) : ℝ)]

/-- Definitional expansion of `caterpillarSpineVec`. -/
lemma caterpillarSpineVec_def (k i : ℕ) :
    caterpillarSpineVec k i =
      let d := (i - 1) / 2
      if Odd i then
        ![1 / ((k + d : ℕ) : ℝ), ((k + d : ℕ) : ℝ) / ((k + d + 1 : ℕ) : ℝ)]
      else
        ![((k + d : ℕ) : ℝ) / ((k + d + 1 : ℕ) : ℝ), 1 / ((k + d + 1 : ℕ) : ℝ)] :=
  rfl

@[simp, grind =]
theorem caterpillarSpineVec_apply_zero_of_odd {k i : ℕ} (hi : Odd i) :
    caterpillarSpineVec k i 0 = 1 / ((k + (i - 1) / 2 : ℕ) : ℝ) := by
  simp [caterpillarSpineVec_def, hi]

@[simp, grind =]
theorem caterpillarSpineVec_apply_one_of_odd {k i : ℕ} (hi : Odd i) :
    caterpillarSpineVec k i 1 =
      ((k + (i - 1) / 2 : ℕ) : ℝ) / ((k + (i - 1) / 2 + 1 : ℕ) : ℝ) := by
  simp [caterpillarSpineVec_def, hi]

@[simp, grind =]
theorem caterpillarSpineVec_apply_zero_of_even {k i : ℕ} (hi : Even i) :
    caterpillarSpineVec k i 0 =
      ((k + (i - 1) / 2 : ℕ) : ℝ) / ((k + (i - 1) / 2 + 1 : ℕ) : ℝ) := by
  simp [caterpillarSpineVec_def, Nat.not_odd_iff_even.mpr hi]

@[simp, grind =]
theorem caterpillarSpineVec_apply_one_of_even {k i : ℕ} (hi : Even i) :
    caterpillarSpineVec k i 1 = 1 / ((k + (i - 1) / 2 + 1 : ℕ) : ℝ) := by
  simp [caterpillarSpineVec_def, Nat.not_odd_iff_even.mpr hi]

/-- The paper's explicit `2`-dimensional min-plus leaf coordinate vector `y(i) = (1, 1) - x(i)`
(`L333`) for a leaf attached to spine vertex `i`. -/
@[expose]
noncomputable def caterpillarLeafVec (k i : ℕ) : Fin 2 → ℝ :=
  fun r ↦ 1 - caterpillarSpineVec k i r

/-- Definitional expansion of `caterpillarLeafVec`. -/
lemma caterpillarLeafVec_def (k i : ℕ) :
    caterpillarLeafVec k i = fun r ↦ 1 - caterpillarSpineVec k i r := rfl

@[simp, grind =]
theorem caterpillarLeafVec_apply (k i : ℕ) (r : Fin 2) :
    caterpillarLeafVec k i r = 1 - caterpillarSpineVec k i r := rfl

/-- Unified `2`-dimensional min-plus caterpillar-forest coordinate vector for vertex label `(i, b)`
(`b = false` for a spine vertex at index `i`, `b = true` for a leaf attached to spine index `i`).
-/
@[expose]
noncomputable def caterpillarForestVec (k i : ℕ) (isLeaf : Bool) : Fin 2 → ℝ :=
  if isLeaf then caterpillarLeafVec k i else caterpillarSpineVec k i

/-- Definitional expansion of `caterpillarForestVec`. -/
lemma caterpillarForestVec_def (k i : ℕ) (isLeaf : Bool) :
    caterpillarForestVec k i isLeaf =
      if isLeaf then caterpillarLeafVec k i else caterpillarSpineVec k i := rfl

@[simp, grind =]
theorem caterpillarForestVec_false (k i : ℕ) :
    caterpillarForestVec k i false = caterpillarSpineVec k i := rfl

@[simp, grind =]
theorem caterpillarForestVec_true (k i : ℕ) :
    caterpillarForestVec k i true = caterpillarLeafVec k i := rfl

private lemma nat_pos_parity {i : ℕ} (hi : 1 ≤ i) :
    (∃ a : ℕ, i = 2 * a + 1) ∨ (∃ a : ℕ, i = 2 * a + 2) := by
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩
  · cases a with
    | zero => omega
    | succ a => exact Or.inr ⟨a, by ring⟩
  · exact Or.inl ⟨a, rfl⟩

private lemma caterpillarSpineVec_odd_zero (k a : ℕ) :
    caterpillarSpineVec k (2 * a + 1) 0 = catQ k a := by
  rw [caterpillarSpineVec_apply_zero_of_odd ⟨a, rfl⟩]
  have hdiv : (2 * a + 1 - 1) / 2 = a := by omega
  rw [hdiv, catQ]

private lemma caterpillarSpineVec_odd_one (k a : ℕ) :
    caterpillarSpineVec k (2 * a + 1) 1 = 1 - catQ k (a + 1) := by
  rw [caterpillarSpineVec_apply_one_of_odd ⟨a, rfl⟩]
  have hdiv : (2 * a + 1 - 1) / 2 = a := by omega
  rw [hdiv, catQ_div_eq_one_sub]

private lemma caterpillarSpineVec_even_zero (k a : ℕ) :
    caterpillarSpineVec k (2 * a + 2) 0 = 1 - catQ k (a + 1) := by
  rw [caterpillarSpineVec_apply_zero_of_even ⟨a + 1, by ring⟩]
  have hdiv : (2 * a + 2 - 1) / 2 = a := by omega
  rw [hdiv, catQ_div_eq_one_sub]

private lemma caterpillarSpineVec_even_one (k a : ℕ) :
    caterpillarSpineVec k (2 * a + 2) 1 = catQ k (a + 1) := by
  rw [caterpillarSpineVec_apply_one_of_even ⟨a + 1, by ring⟩]
  have hdiv : (2 * a + 2 - 1) / 2 = a := by omega
  rw [hdiv, catQ, add_assoc]

private lemma spine_spine_le_add_of_lt {k i j : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hij : i < j) :
    (∀ r : Fin 2, 1 ≤ caterpillarSpineVec k i r + caterpillarSpineVec k j r) ↔ i + 1 = j := by
  rcases nat_pos_parity hi1 with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases nat_pos_parity (by omega : 1 ≤ j) with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · refine iff_of_false (fun h ↦ ?_) (by omega)
    have h0 := h 0
    rw [caterpillarSpineVec_odd_zero, caterpillarSpineVec_odd_zero] at h0
    have ha := catQ_le_half hk a
    have hb := catQ_le_third hk (by omega : 1 ≤ b)
    linarith
  · by_cases hab : a = b
    · subst hab
      refine iff_of_true ?_ (by omega)
      rw [Fin.forall_fin_two]
      constructor
      · rw [caterpillarSpineVec_odd_zero, caterpillarSpineVec_even_zero]
        have hlt := catQ_lt_of_lt hk (by omega : a < a + 1)
        linarith
      · rw [caterpillarSpineVec_odd_one, caterpillarSpineVec_even_one]
        linarith
    · refine iff_of_false (fun h ↦ ?_) (by omega)
      have h1 := h 1
      rw [caterpillarSpineVec_odd_one, caterpillarSpineVec_even_one] at h1
      have hlt := catQ_lt_of_lt hk (by omega : a + 1 < b + 1)
      linarith
  · by_cases hab : a + 1 = b
    · subst hab
      refine iff_of_true ?_ (by omega)
      rw [Fin.forall_fin_two]
      constructor
      · rw [caterpillarSpineVec_even_zero, caterpillarSpineVec_odd_zero]
        linarith
      · rw [caterpillarSpineVec_even_one, caterpillarSpineVec_odd_one]
        have hlt := catQ_lt_of_lt hk (by omega : a + 1 < a + 1 + 1)
        linarith
    · refine iff_of_false (fun h ↦ ?_) (by omega)
      have h0 := h 0
      rw [caterpillarSpineVec_even_zero, caterpillarSpineVec_odd_zero] at h0
      have hlt := catQ_lt_of_lt hk (by omega : a + 1 < b)
      linarith
  · refine iff_of_false (fun h ↦ ?_) (by omega)
    have h1 := h 1
    rw [caterpillarSpineVec_even_one, caterpillarSpineVec_even_one] at h1
    have ha := catQ_le_third hk (by omega : 1 ≤ a + 1)
    have hb := catQ_le_third hk (by omega : 1 ≤ b + 1)
    linarith

private lemma leaf_spine_le_add_iff {k i j : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) :
    (∀ r : Fin 2, 1 ≤ caterpillarLeafVec k i r + caterpillarSpineVec k j r) ↔ i = j := by
  by_cases hij : i = j
  · subst hij
    refine iff_of_true (fun r ↦ ?_) rfl
    simp [caterpillarLeafVec_apply]
  · refine iff_of_false (fun h ↦ ?_) hij
    rcases nat_pos_parity hi1 with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases nat_pos_parity hj1 with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rcases lt_or_gt_of_ne (by omega : a ≠ b) with hab | hba
      · have h0 := h 0
        rw [caterpillarLeafVec_apply, caterpillarSpineVec_odd_zero,
          caterpillarSpineVec_odd_zero] at h0
        have hlt := catQ_lt_of_lt hk hab
        linarith
      · have h1 := h 1
        rw [caterpillarLeafVec_apply, caterpillarSpineVec_odd_one,
          caterpillarSpineVec_odd_one] at h1
        have hlt := catQ_lt_of_lt hk (by omega : b + 1 < a + 1)
        linarith
    · have h1 := h 1
      rw [caterpillarLeafVec_apply, caterpillarSpineVec_odd_one,
        caterpillarSpineVec_even_one] at h1
      have ha := catQ_le_third hk (by omega : 1 ≤ a + 1)
      have hb := catQ_le_third hk (by omega : 1 ≤ b + 1)
      linarith
    · have h0 := h 0
      rw [caterpillarLeafVec_apply, caterpillarSpineVec_even_zero,
        caterpillarSpineVec_odd_zero] at h0
      have ha := catQ_le_third hk (by omega : 1 ≤ a + 1)
      have hb := catQ_le_half hk b
      linarith
    · rcases lt_or_gt_of_ne (by omega : a ≠ b) with hab | hba
      · have h1 := h 1
        rw [caterpillarLeafVec_apply, caterpillarSpineVec_even_one,
          caterpillarSpineVec_even_one] at h1
        have hlt := catQ_lt_of_lt hk (by omega : a + 1 < b + 1)
        linarith
      · have h0 := h 0
        rw [caterpillarLeafVec_apply, caterpillarSpineVec_even_zero,
          caterpillarSpineVec_even_zero] at h0
        have hlt := catQ_lt_of_lt hk (by omega : b + 1 < a + 1)
        linarith

private lemma leaf_leaf_not_le_add {k i j : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) :
    ¬ ∀ r : Fin 2, 1 ≤ caterpillarLeafVec k i r + caterpillarLeafVec k j r := by
  intro h
  rcases nat_pos_parity hi1 with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases nat_pos_parity hj1 with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have h1 := h 1
    rw [caterpillarLeafVec_apply, caterpillarLeafVec_apply, caterpillarSpineVec_odd_one,
      caterpillarSpineVec_odd_one] at h1
    have ha := catQ_le_third hk (by omega : 1 ≤ a + 1)
    have hb := catQ_le_third hk (by omega : 1 ≤ b + 1)
    linarith
  · by_cases hab : a ≤ b
    · have h0 := h 0
      rw [caterpillarLeafVec_apply, caterpillarLeafVec_apply, caterpillarSpineVec_odd_zero,
        caterpillarSpineVec_even_zero] at h0
      have hlt := catQ_lt_of_lt hk (by omega : a < b + 1)
      linarith
    · have h1 := h 1
      rw [caterpillarLeafVec_apply, caterpillarLeafVec_apply, caterpillarSpineVec_odd_one,
        caterpillarSpineVec_even_one] at h1
      have hlt := catQ_lt_of_lt hk (by omega : b + 1 < a + 1)
      linarith
  · by_cases hba : b ≤ a
    · have h0 := h 0
      rw [caterpillarLeafVec_apply, caterpillarLeafVec_apply, caterpillarSpineVec_even_zero,
        caterpillarSpineVec_odd_zero] at h0
      have hlt := catQ_lt_of_lt hk (by omega : b < a + 1)
      linarith
    · have h1 := h 1
      rw [caterpillarLeafVec_apply, caterpillarLeafVec_apply, caterpillarSpineVec_even_one,
        caterpillarSpineVec_odd_one] at h1
      have hlt := catQ_lt_of_lt hk (by omega : a + 1 < b + 1)
      linarith
  · have h0 := h 0
    rw [caterpillarLeafVec_apply, caterpillarLeafVec_apply, caterpillarSpineVec_even_zero,
      caterpillarSpineVec_even_zero] at h0
    have ha := catQ_le_third hk (by omega : 1 ≤ a + 1)
    have hb := catQ_le_third hk (by omega : 1 ≤ b + 1)
    linarith

/-- Exact threshold-`1` min-plus dot product characterization for `caterpillarForestVec`
(`L315-362`): for `2 ≤ k`, `1 ≤ i`, `1 ≤ j`, and distinct spine indices when both labels are
spine vertices, `∀ r : Fin 2, 1 ≤ caterpillarForestVec k i b₁ r + caterpillarForestVec k j b₂ r`
holds iff either both are consecutive spine vertices or one is a leaf attached to the other. -/
theorem caterpillarForestVec_le_add_iff {k i j : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
    {b₁ b₂ : Bool} (hne : b₁ = false → b₂ = false → i ≠ j) :
    (∀ r : Fin 2, 1 ≤ caterpillarForestVec k i b₁ r + caterpillarForestVec k j b₂ r) ↔
      (b₁ = false ∧ b₂ = false ∧ (i + 1 = j ∨ j + 1 = i)) ∨ (b₁ ≠ b₂ ∧ i = j) := by
  cases b₁ <;> cases b₂
  · simp only [caterpillarForestVec_false, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    rcases lt_or_gt_of_ne (hne rfl rfl) with hij | hji
    · rw [spine_spine_le_add_of_lt hk hi1 hij]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ by omega⟩
    · simp only [add_comm (caterpillarSpineVec k i _)]
      rw [spine_spine_le_add_of_lt hk hj1 hji]
      exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ by omega) id⟩
  · simp only [caterpillarForestVec_false, caterpillarForestVec_true, reduceCtorEq, false_and,
      ne_eq, not_false_eq_true, true_and, false_or]
    simp only [add_comm (caterpillarSpineVec k i _)]
    exact (leaf_spine_le_add_iff hk hj1 hi1).trans eq_comm
  · simp only [caterpillarForestVec_true, caterpillarForestVec_false, reduceCtorEq, false_and,
      ne_eq, not_false_eq_true, true_and, false_or]
    exact leaf_spine_le_add_iff hk hi1 hj1
  · simp only [caterpillarForestVec_true, reduceCtorEq, false_and, ne_eq, not_true_eq_false,
      or_self, iff_false]
    exact leaf_leaf_not_le_add hk hi1 hj1

end CaterpillarVectors

/-! ### Caterpillars, paths, induced caterpillars, cycles, and forests (`L313-380`, `L467`) -/

section CaterpillarTheorems

/-- **Section 7, Theorem (`L313-362`, explicit `2`-DPR for arbitrary `k ≥ 2`)**: every finite
caterpillar admits a `2`-dimensional min-plus tropical DPR at threshold `1` using the paper's
explicit spine and leaf coordinate vectors `caterpillarSpineVec` and `caterpillarLeafVec`. -/
theorem caterpillar_has_two_min_tropical_dpr_of_ge_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsCaterpillar) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (m : ℕ) (idx : V → ℕ) (isLeaf : V → Bool),
      1 ≤ m ∧ (∀ v, 1 ≤ idx v ∧ idx v ≤ m) ∧
      G.IsMinTropicalDotProductRep
        (fun v r ↦ MinTropical.trop
          (((if isLeaf v then caterpillarLeafVec k (idx v)
             else caterpillarSpineVec k (idx v)) r : ℝ) : WithTop ℝ))
        1 := by
  obtain ⟨m, idx₀, isLeaf, hm, hidx_lt, hsp_inj, hadj⟩ := hG.exists_spine_labeling
  let idx : V → ℕ := fun v ↦ idx₀ v + 1
  have hpos : ∀ v, 1 ≤ idx v ∧ idx v ≤ m := fun v ↦ ⟨Nat.le_add_left 1 _, hidx_lt v⟩
  refine ⟨m, idx, isLeaf, hm, hpos, ?_⟩
  simp_rw [← caterpillarForestVec_def]
  refine isMinTropicalDotProductRep_of_real zero_lt_one fun u v huv ↦ ?_
  rw [hadj u v huv]
  have hiff : ((isLeaf u = false ∧ isLeaf v = false ∧
        (idx₀ u + 1 = idx₀ v ∨ idx₀ v + 1 = idx₀ u)) ∨ (isLeaf u ≠ isLeaf v ∧ idx₀ u = idx₀ v)) ↔
      ((isLeaf u = false ∧ isLeaf v = false ∧
        (idx u + 1 = idx v ∨ idx v + 1 = idx u)) ∨ (isLeaf u ≠ isLeaf v ∧ idx u = idx v)) := by
    simp [idx]
  rw [hiff]
  refine (caterpillarForestVec_le_add_iff hk (hpos u).1 (hpos v).1
    fun hu hv heq ↦ huv (hsp_inj u v hu hv (Nat.succ.inj heq))).symm

/-- **Section 7, Theorem (`L313`)**: every finite caterpillar satisfies
`G.minTropicalDotProductDim ≤ 2`. -/
theorem thm_caterpillar_min_tropical_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCaterpillar) : G.minTropicalDotProductDim ≤ 2 := by
  obtain ⟨_, _, _, _, _, hrep⟩ := caterpillar_has_two_min_tropical_dpr_of_ge_two hG (k := 2) le_rfl
  exact minTropicalDotProductDim_le_iff.mpr ⟨_, 1, hrep⟩

/-- **Section 7, Theorem (`L363`)**: every finite non-threshold caterpillar satisfies
`G.minTropicalDotProductDim = 2`. -/
theorem thm_caterpillar_min_tropical_eq_two_of_not_threshold {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsCaterpillar) (hnt : ¬ G.IsThresholdGraph) :
    G.minTropicalDotProductDim = 2 := by
  apply le_antisymm (thm_caterpillar_min_tropical_le_two hG)
  by_contra! hlt
  exact hnt (min_tropical_dim_le_one_iff_threshold.mp (by omega))

/-- `pathGraph 0` has min-plus tropical dot product dimension `0`. -/
theorem cor_path_min_tropical_zero : (pathGraph 0).minTropicalDotProductDim = 0 := by
  rw [minTropicalDotProductDim_eq_zero_iff]
  exact Subsingleton.elim _ _

/-- `pathGraph 1` has min-plus tropical dot product dimension `0`. -/
theorem cor_path_min_tropical_one : (pathGraph 1).minTropicalDotProductDim = 0 := by
  rw [minTropicalDotProductDim_eq_zero_iff]
  exact Subsingleton.elim _ _

/-- `pathGraph 2` has min-plus tropical dot product dimension `0`. -/
theorem cor_path_min_tropical_two : (pathGraph 2).minTropicalDotProductDim = 0 := by
  rw [minTropicalDotProductDim_eq_zero_iff]
  ext u v
  fin_cases u <;> fin_cases v <;> decide

/-- `pathGraph 3` has min-plus tropical dot product dimension `1`. -/
theorem cor_path_min_tropical_three : (pathGraph 3).minTropicalDotProductDim = 1 := by
  rw [min_tropical_dim_eq_one_iff]
  refine ⟨isThresholdGraph_of_card_le_three (by simp) _, ?_⟩
  intro htop
  have hadj : (pathGraph 3).Adj 0 2 := by rw [htop]; decide
  exact (by decide : ¬ (pathGraph 3).Adj 0 2) hadj

private def pathGraphFourEmbeddingOfLe {n : ℕ} (hn : 4 ≤ n) : pathGraph 4 ↪g pathGraph n where
  toFun i := ⟨i.val, by omega⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)
  map_rel_iff' {i j} := by
    change (pathGraph n).Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ (pathGraph 4).Adj i j
    simp [pathGraph_adj]

/-- **Section 7, Corollary (`L367`)**: every path graph `P_n` with `n ≥ 4` has
`(pathGraph n).minTropicalDotProductDim = 2`. -/
theorem cor_path_min_tropical_eq_two {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph n).minTropicalDotProductDim = 2 := by
  refine thm_caterpillar_min_tropical_eq_two_of_not_threshold (isCaterpillar_pathGraph (by omega))
    fun hth ↦ ?_
  exact not_isThresholdGraph_pathGraph_four ((pathGraphFourEmbeddingOfLe hn).isThresholdGraph hth)

/-- Any simple graph containing edges in two distinct connected components admits an induced
`twoK2Graph` (`2K₂`), and therefore is not a threshold graph. -/
theorem not_isThresholdGraph_of_exists_two_nontrivial_components {V : Type*} {G : SimpleGraph V}
    (h : ∃ c₁ c₂ : G.ConnectedComponent, c₁ ≠ c₂ ∧
      (∃ u₁ v₁, u₁ ∈ c₁.supp ∧ v₁ ∈ c₁.supp ∧ G.Adj u₁ v₁) ∧
      (∃ u₂ v₂, u₂ ∈ c₂.supp ∧ v₂ ∈ c₂.supp ∧ G.Adj u₂ v₂)) :
    ¬ G.IsThresholdGraph := by
  rcases h with ⟨c₁, c₂, hc, ⟨u₁, v₁, hu₁, hv₁, hadj₁⟩, ⟨u₂, v₂, hu₂, hv₂, hadj₂⟩⟩
  have hno : ∀ ⦃x y : V⦄, x ∈ c₁.supp → y ∈ c₂.supp → ¬ G.Adj x y := fun x y hx hy hadj ↦
    hc (ConnectedComponent.eq_of_common_vertex hx (c₂.mem_supp_of_adj_mem_supp hy hadj.symm))
  exact fun hth ↦ not_isThresholdGraph_twoK2Graph
    ((twoK2GraphEmbedding hadj₁ hadj₂ (hno hu₁ hu₂) (hno hu₁ hv₂)
      (hno hv₁ hu₂) (hno hv₁ hv₂)).isThresholdGraph hth)

/-- **Section 7, Caterpillar-Forest Upper Bound (`L379-380`)**: every finite caterpillar forest
satisfies `G.minTropicalDotProductDim ≤ 2`. -/
theorem cor_caterpillar_forest_min_tropical_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCaterpillarForest) : G.minTropicalDotProductDim ≤ 2 := by
  obtain ⟨idx, isLeaf, hpos, hsp_inj, hadj⟩ := hG.exists_spine_labeling
  refine minTropicalDotProductDim_le_iff.mpr
    ⟨fun v r ↦ MinTropical.trop ((caterpillarForestVec 2 (idx v) (isLeaf v) r : ℝ) : WithTop ℝ),
      1, isMinTropicalDotProductRep_of_real zero_lt_one fun u v huv ↦ ?_⟩
  rw [hadj u v huv]
  refine (caterpillarForestVec_le_add_iff (k := 2) le_rfl (hpos u) (hpos v)
    fun hu hv heq ↦ huv (hsp_inj u v hu hv heq)).symm

/-- **Repaired multi-component caterpillar corollary (`L378`)**: every finite caterpillar forest
having at least two connected components that contain edges satisfies
`G.minTropicalDotProductDim = 2`. -/
theorem cor_caterpillar_forest_two_nontrivial_eq_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCaterpillarForest)
    (hcomp : ∃ c₁ c₂ : G.ConnectedComponent, c₁ ≠ c₂ ∧
      (∃ u₁ v₁, u₁ ∈ c₁.supp ∧ v₁ ∈ c₁.supp ∧ G.Adj u₁ v₁) ∧
      (∃ u₂ v₂, u₂ ∈ c₂.supp ∧ v₂ ∈ c₂.supp ∧ G.Adj u₂ v₂)) :
    G.minTropicalDotProductDim = 2 := by
  apply le_antisymm (cor_caterpillar_forest_min_tropical_le_two hG)
  by_contra! hlt
  exact not_isThresholdGraph_of_exists_two_nontrivial_components hcomp
    (min_tropical_dim_le_one_iff_threshold.mp (by omega))

private lemma min_tropical_le_card_sub_add_two_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Finite W] (H : SimpleGraph W) (S : Set W),
      (H.induce S).IsCaterpillar → Nat.card ↥Sᶜ = n → H.minTropicalDotProductDim ≤ n + 2
  | 0, W, _, H, S, hS, hn => by
    have hemp : IsEmpty ↥Sᶜ := (Finite.card_eq_zero_iff (α := ↥Sᶜ)).mp hn
    let e : H ≃g H.induce S := ⟨⟨fun w ↦ ⟨w, by by_contra hw; exact hemp.false ⟨w, hw⟩⟩,
      Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    rw [e.minTropicalDotProductDim_eq]
    exact thm_caterpillar_min_tropical_le_two hS
  | m + 1, W, _, H, S, hS, hn => by
    classical
    obtain ⟨⟨v, hvS⟩⟩ := Finite.card_pos_iff.mp (by omega : 0 < Nat.card ↥Sᶜ)
    let W' := ({v}ᶜ : Set W)
    let H' := H.induce W'
    let S' : Set W' := Subtype.val ⁻¹' S
    let eS : H'.induce S' ≃g H.induce S := ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩,
      fun y ↦ ⟨⟨y.1, fun h ↦ hvS (h ▸ y.2)⟩, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    let eC : ↥S'ᶜ ⊕ Fin 1 ≃ ↥Sᶜ :=
      { toFun | .inl x => ⟨x.1.1, x.2⟩ | .inr _ => ⟨v, hvS⟩
        invFun y := if hy : y.1 = v then .inr 0 else .inl ⟨⟨y.1, hy⟩, y.2⟩
        left_inv := fun z ↦ by
          rcases z with ⟨⟨x, hx⟩, _⟩ | i
          · have hne' : x ≠ v := hx; simp [hne']
          · simp [Subsingleton.elim i 0]
        right_inv := by rintro ⟨y, hy⟩; by_cases h : y = v <;> simp [h] }
    have hcard_eq : Nat.card (↥S'ᶜ ⊕ Fin 1) = Nat.card ↥Sᶜ := Nat.card_congr eC
    rw [Nat.card_sum, Nat.card_fin, hn] at hcard_eq
    have ih := min_tropical_le_card_sub_add_two_aux m H' S'
      (eS.isCaterpillar_iff.mpr hS) (by omega)
    exact (min_tropical_dim_le_induce_compl_add_one H v).trans (Nat.add_le_add_right ih 1)

/-- **Section 7, Induced-Caterpillar Vertex-Deletion Bound (`L370-371`)**: if `S` induces a
caterpillar subgraph in a finite graph `G`, then
`G.minTropicalDotProductDim ≤ Nat.card V - Nat.card S + 2`. -/
theorem cor_induced_caterpillar_min_tropical_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : (G.induce S).IsCaterpillar) :
    G.minTropicalDotProductDim ≤ Nat.card V - Nat.card S + 2 := by
  classical
  let e : ↥S ⊕ ↥Sᶜ ≃ V :=
    { toFun | .inl x => x.1 | .inr x => x.1
      invFun v := if hv : v ∈ S then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩
      left_inv := fun z ↦ by
        rcases z with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · have hx' : x ∉ S := hx; simp [hx']
      right_inv := fun v ↦ by by_cases hv : v ∈ S <;> simp [hv] }
  have hsum : Nat.card S + Nat.card ↥Sᶜ = Nat.card V := by rw [← Nat.card_sum, Nat.card_congr e]
  exact min_tropical_le_card_sub_add_two_aux (Nat.card V - Nat.card S) G S hS (by omega)

private def cycleGraphComplZeroIsoPathGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).induce ({(⟨0, by omega⟩ : Fin n)}ᶜ : Set (Fin n)) ≃g pathGraph (n - 1) where
  toFun i := ⟨i.1.val - 1, by
    have hi : i.1 ≠ ⟨0, by omega⟩ := i.2
    have hpos : 0 < i.1.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
    have hlt := i.1.isLt
    omega⟩
  invFun j := ⟨⟨j.val + 1, by have := j.isLt; omega⟩, fun h ↦ by
    have := congrArg Fin.val h
    dsimp at this
    omega⟩
  left_inv i := by
    ext
    have hi : i.1 ≠ ⟨0, by omega⟩ := i.2
    have hpos : 0 < i.1.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
    dsimp
    omega
  right_inv j := by ext; dsimp
  map_rel_iff' {u v} := by
    change (pathGraph (n - 1)).Adj _ _ ↔ (cycleGraph n).Adj u.1 v.1
    rw [pathGraph_adj, cycleGraph_adj']
    have hu0 : u.1 ≠ ⟨0, by omega⟩ := u.2
    have hv0 : v.1 ≠ ⟨0, by omega⟩ := v.2
    have hu_pos : 0 < u.1.val := Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
    have hv_pos : 0 < v.1.val := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
    have hu_lt := u.1.isLt
    have hv_lt := v.1.isLt
    dsimp
    have hsub : ∀ {x y : Fin n}, 1 ≤ x.val → 1 ≤ y.val →
        ((x - y).val = 1 ↔ y.val + 1 = x.val) := by
      intro x y hx hy
      rcases le_or_gt y x with hyx | hxy
      · rw [Fin.sub_val_of_le hyx]; omega
      · rw [Fin.coe_sub_iff_lt.mpr hxy]; omega
    rw [hsub hu_pos hv_pos, hsub hv_pos hu_pos]
    omega

/-- **Section 7, Corollary (`L373`)**: every cycle graph `cycleGraph n` satisfies
`(cycleGraph n).minTropicalDotProductDim ≤ 3`. -/
theorem cor_cycle_min_tropical_le_three (n : ℕ) :
    (cycleGraph n).minTropicalDotProductDim ≤ 3 := by
  by_cases h4 : n ≤ 4
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl
    · exact (min_tropical_dim_le_one_iff_threshold.mpr
        (isThresholdGraph_of_card_le_three (by simp) _)).trans (by omega)
    · exact (min_tropical_dim_le_one_iff_threshold.mpr
        (isThresholdGraph_of_card_le_three (by simp) _)).trans (by omega)
    · exact (min_tropical_dim_le_one_iff_threshold.mpr
        (isThresholdGraph_of_card_le_three (by simp) _)).trans (by omega)
    · exact (min_tropical_dim_le_one_iff_threshold.mpr
        (isThresholdGraph_of_card_le_three (by simp) _)).trans (by omega)
    · rw [min_tropical_cycle_four]
      omega
  · have h5 : 5 ≤ n := by omega
    have hdel := min_tropical_dim_le_induce_compl_add_one (cycleGraph n) ⟨0, by omega⟩
    rw [(cycleGraphComplZeroIsoPathGraph (by omega)).minTropicalDotProductDim_eq,
      cor_path_min_tropical_eq_two (n := n - 1) (by omega)] at hdel
    exact hdel

/-- **Section 9 Open Question 4 at `n = 5` (`L467`)**: the `5`-cycle `cycleGraph 5` satisfies
`(cycleGraph 5).minTropicalDotProductDim = 3`. -/
theorem minTropicalDotProductDim_cycleGraph_five :
    (cycleGraph 5).minTropicalDotProductDim = 3 := by
  rw [(fourfold_duality (cycleGraph 5)).2.1, (fourfold_duality (cycleGraph 5)).2.2,
    cycleGraphFiveIsoCompl.symm.thresholdDimension_eq]
  have hcf : (cycleGraph 5).CliqueFree 3 := fun s hs ↦ by
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
    exact (by decide : ∀ x y z : Fin 5,
      ¬ ((cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj x z ∧ (cycleGraph 5).Adj y z))
      a b c ⟨hab, hac, hbc⟩
  have hindep : (cycleGraph 5).indepNum = 2 := by
    apply le_antisymm
    · refine csSup_le' fun k ⟨s, hs, hcard⟩ ↦ ?_
      rw [← hcard]
      by_contra! hgt
      have : ∀ t : Finset (Fin 5), 3 ≤ t.card →
          ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ (cycleGraph 5).Adj x y := by decide
      obtain ⟨x, hx, y, hy, hxy, hadj⟩ := this s hgt
      exact hs hx hy hxy hadj
    · have his : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
        intro u hu v hv hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact (hne rfl).elim | decide
      exact le_of_eq_of_le (by decide : ({0, 2} : Finset (Fin 5)).card = 2).symm
        his.card_le_indepNum
  rw [hcf.thresholdDimension_eq_natCard_sub_indepNum, Nat.card_fin, hindep]

private lemma walk_sum_bot_inl_mem {V W : Type*} {G : SimpleGraph V}
    {a b : V ⊕ W} (q : (G ⊕g (⊥ : SimpleGraph W)).Walk a b) :
    ∀ {u : V}, a = .inl u → ∃ x : V, b = .inl x := by
  induction q with
  | nil => intro u hu; exact ⟨u, hu⟩
  | @cons _ y _ hay _ ih =>
    intro u hu
    subst hu
    rcases y with v | w
    · exact ih rfl
    · exact absurd hay (not_adj_sum_inl_inr u w)

private lemma walk_sum_bot_eq_inl {V W : Type*} {G : SimpleGraph V}
    {a b : V ⊕ W} (q : (G ⊕g (⊥ : SimpleGraph W)).Walk a b) :
    ∀ {u x : V} (ha : a = .inl u) (hb : b = .inl x),
      ∃ p : G.Walk u x, q.copy ha hb = p.map ⟨Sum.inl, fun h ↦ sum_adj_inl.mpr h⟩ := by
  induction q with
  | nil =>
    intro u x ha hb
    subst ha
    have hux : u = x := Sum.inl.inj hb
    subst hux
    exact ⟨.nil, rfl⟩
  | @cons a y b hay q' ih =>
    intro u x ha hb
    subst ha
    rcases y with v | w
    · obtain ⟨p', hp'⟩ := ih rfl hb
      refine ⟨.cons (sum_adj_inl.mp hay) p', ?_⟩
      cases hb
      simpa [Walk.copy_rfl_rfl] using congrArg (Walk.cons hay) hp'
    · exact absurd hay (not_adj_sum_inl_inr u w)

private lemma isAcyclic_sum_bot {V W : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    (G ⊕g (⊥ : SimpleGraph W)).IsAcyclic := by
  rintro (u | w) c hc
  · let f : G →g G ⊕g (⊥ : SimpleGraph W) := ⟨Sum.inl, fun h ↦ sum_adj_inl.mpr h⟩
    obtain ⟨p, hp_eq⟩ := walk_sum_bot_eq_inl c rfl rfl
    rw [Walk.copy_rfl_rfl] at hp_eq
    change c = p.map f at hp_eq
    subst hp_eq
    have hp : p.IsCycle := by
      rw [Walk.isCycle_def] at hc ⊢
      refine ⟨hc.1.of_map, fun h0 ↦ hc.2.1 (by subst h0; rfl), ?_⟩
      have hsup : (p.map f).support = p.support.map Sum.inl := Walk.support_map f p
      rw [hsup, ← List.map_tail] at hc
      exact List.Nodup.of_map Sum.inl hc.2.2
    exact hG p hp
  · cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ y _ hwy _ =>
      rcases y with u | w'
      · exact absurd hwy.symm (not_adj_sum_inl_inr u w)
      · exact absurd (sum_adj_inr.mp hwy) (by simp)

/-- Counterexample to the literal statement of `L378`: `K₂ ⊕g K₁` (`pathGraph 2 ⊕g pathGraph 1`)
is a caterpillar forest with `2` caterpillar components, yet `ρ_T(K₂ ⊕g K₁) = 1 ≠ 2`. -/
theorem two_component_caterpillar_forest_counterexample :
    (pathGraph 2 ⊕g pathGraph 1).IsCaterpillarForest ∧
      Nat.card (pathGraph 2 ⊕g pathGraph 1).ConnectedComponent = 2 ∧
      (pathGraph 2 ⊕g pathGraph 1).minTropicalDotProductDim = 1 := by
  have hbot : pathGraph 1 = (⊥ : SimpleGraph (Fin 1)) := Subsingleton.elim _ _
  have hcat : (pathGraph 2 ⊕g pathGraph 1).IsCaterpillarForest := by
    rw [hbot]
    refine ⟨isAcyclic_sum_bot (isCaterpillarForest_pathGraph 2).isAcyclic, ?_⟩
    intro v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3
    rcases v with v | v
    · rcases u₁ with u₁ | u₁
      · rcases u₂ with u₂ | u₂
        · rcases u₃ with u₃ | u₃
          · fin_cases u₁ <;> fin_cases u₂ <;> fin_cases u₃ <;> simp
          · exact absurd h3 (not_adj_sum_inl_inr v u₃)
        · exact absurd h2 (not_adj_sum_inl_inr v u₂)
      · exact absurd h1 (not_adj_sum_inl_inr v u₁)
    · rcases u₁ with u₁ | u₁
      · exact absurd h1.symm (not_adj_sum_inl_inr u₁ v)
      · exact absurd (sum_adj_inr.mp h1) (by simp)
  have hcomp : Nat.card (pathGraph 2 ⊕g pathGraph 1).ConnectedComponent = 2 := by
    rw [hbot]
    let e : Fin 2 ≃ (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).ConnectedComponent :=
      { toFun := fun i ↦ match i with
          | 0 => (pathGraph 2 ⊕g ⊥).connectedComponentMk (.inl 0)
          | 1 => (pathGraph 2 ⊕g ⊥).connectedComponentMk (.inr 0)
        invFun := ConnectedComponent.lift (fun x ↦ match x with
          | .inl _ => (0 : Fin 2)
          | .inr _ => (1 : Fin 2)) fun x y p _ ↦ by
          rcases x with x | x <;> rcases y with y | y
          · rfl
          · obtain ⟨_, hz⟩ := walk_sum_bot_inl_mem p rfl
            exact absurd hz (by simp)
          · obtain ⟨_, hz⟩ := walk_sum_bot_inl_mem p.reverse rfl
            exact absurd hz (by simp)
          · rfl
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun c ↦ by
          induction c using ConnectedComponent.ind with
          | _ x =>
            rcases x with x | x
            · rcases x with ⟨k, hk⟩
              rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
              · rfl
              · exact ConnectedComponent.eq.mpr
                  (Adj.reachable (sum_adj_inl.mpr (by decide : (pathGraph 2).Adj 0 1)))
            · have : x = 0 := Subsingleton.elim x 0
              subst this
              rfl }
    exact (Nat.card_congr e.symm).trans (Nat.card_fin 2)
  have hdim : (pathGraph 2 ⊕g pathGraph 1).minTropicalDotProductDim = 1 := by
    rw [hbot, min_tropical_dim_eq_one_iff]
    refine ⟨(isThresholdGraph_of_card_le_three (by simp) _).sum_bot (Fin 1), ?_⟩
    intro htop
    have hadj : (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).Adj (.inl 0) (.inr 0) := by
      rw [htop]; simp
    exact not_adj_sum_inl_inr 0 0 hadj
  exact ⟨hcat, hcomp, hdim⟩

end CaterpillarTheorems

end Papers.arxiv_2402_14953
