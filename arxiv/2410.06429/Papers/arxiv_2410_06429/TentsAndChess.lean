module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Edgar Mencia, "A QUBO
   Formulation for the Generalized LinkedIn Queens and Takuzu/Tango Game", arXiv:2410.06429,
   https://arxiv.org/abs/2410.06429. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06429.GeneralizedQueens
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tents & Trees and Chess Piece Problems

This module formalizes Sections 2.5 and 2.6 of `arXiv:2410.06429`:

* **Tents & Trees** (Sec. 2.5, `main.tex:330–363`):
  - Orthogonal tree neighborhoods `treeRegion` and 8-neighborhood non-contact `kingAdj`.
  - **4-cycle lemma** (`card_treeRegion_tents_le_two`, `main.tex:351`): under 8-neighborhood
    non-contact, at most 2 tents can surround any tree, making `≥ 1` tent equivalent to `1` or `2`
    tents.
  - Exact QUBO formulation `tentsTreesQubo` (`main.tex:355–360`) with minimum energy `N_t / 4`
    (`main.tex:362`) and exact ground-state characterization + concrete 4×4 witness.
* **Coloured Chess Piece Problem** (Sec. 2.6, `main.tex:369–414`):
  - General cell-dependent piece threat sets `C(M_{P_{ij}})_{ij}`, non-overlapping colored regions,
    zero-energy QUBO equivalence (`colouredChessQubo_eq_zero_iff`), initial-piece variable
    elimination (`colouredChessInitReducedQubo_eq_zero_iff`), and counterexample documenting that
    asymmetric piece threats require excluding backward-threatening cells of `A_I` (`main.tex:382`).
* **Max Chess Pieces Problem** (Sec. 2.6, `main.tex:415–434`):
  - Exact bridge to Mathlib's `SimpleGraph.IsIndepSet` and `SimpleGraph.indepNum`.
  - Sharp penalty threshold theorems: `λ > max_u w_u` (`λ > 1` for unit weights, `λ > 1/2` for
    symmetric threats) ensures every global minimizer of `Q = Q_n + λ Q_t` is threat-free and
    maximizes piece count / weight; sharp boundary tie counterexample at `λ = 1` (`main.tex:428`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_06429

noncomputable section

/-! ### Section 2.5: Tents & Trees -/

/-- Orthogonal (horizontal or vertical) adjacency on an `N × M` board. -/
@[expose]
def orthoAdj {N M : ℕ} (c₁ c₂ : Fin N × Fin M) : Prop :=
  (Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) = 1 ∧ c₁.2 = c₂.2) ∨
  (c₁.1 = c₂.1 ∧ Int.natAbs ((c₁.2 : ℤ) - (c₂.2 : ℤ)) = 1)

instance {N M : ℕ} (c₁ c₂ : Fin N × Fin M) : Decidable (orthoAdj c₁ c₂) :=
  inferInstanceAs (Decidable (
    (Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) = 1 ∧ c₁.2 = c₂.2) ∨
    (c₁.1 = c₂.1 ∧ Int.natAbs ((c₁.2 : ℤ) - (c₂.2 : ℤ)) = 1)))

/-- King (8-neighborhood) adjacency: two distinct cells touching horizontally, vertically, or
diagonally (`main.tex:335, 343`). -/
@[expose]
def kingAdj {N M : ℕ} (c₁ c₂ : Fin N × Fin M) : Prop :=
  c₁ ≠ c₂ ∧
  Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) ≤ 1 ∧
  Int.natAbs ((c₁.2 : ℤ) - (c₂.2 : ℤ)) ≤ 1

instance {N M : ℕ} (c₁ c₂ : Fin N × Fin M) : Decidable (kingAdj c₁ c₂) :=
  inferInstanceAs (Decidable (c₁ ≠ c₂ ∧
    Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) ≤ 1 ∧
    Int.natAbs ((c₁.2 : ℤ) - (c₂.2 : ℤ)) ≤ 1))

/-- King adjacency is symmetric. -/
theorem kingAdj_symm {N M : ℕ} {c₁ c₂ : Fin N × Fin M} (h : kingAdj c₁ c₂) : kingAdj c₂ c₁ := by
  have h1 : Int.natAbs ((c₂.1 : ℤ) - c₁.1) = Int.natAbs ((c₁.1 : ℤ) - c₂.1) := by
    rw [← Int.natAbs_neg]; ring_nf
  have h2 : Int.natAbs ((c₂.2 : ℤ) - c₁.2) = Int.natAbs ((c₁.2 : ℤ) - c₂.2) := by
    rw [← Int.natAbs_neg]; ring_nf
  exact ⟨h.1.symm, by rw [h1]; exact h.2.1, by rw [h2]; exact h.2.2⟩

/-- Orthogonal neighborhood `R_k` of a tree cell `t` (`main.tex:342`): the up-to-4 cells
horizontally or vertically adjacent to `t`. -/
@[expose]
def treeRegion (N : ℕ) (t : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun c ↦ orthoAdj t c

/-- **4-Cycle Lemma for Tents & Trees** (`main.tex:351`): under the tent non-contact constraint
(no two tents in 8-neighborhood contact), any tree cell `t` has at most 2 orthogonally adjacent
tents, because placing 3 or 4 tents around `t` forces two of them to touch diagonally. -/
theorem card_treeRegion_tents_le_two {N : ℕ} (t : Fin N × Fin N) {x : Fin N × Fin N → Bool}
    (hnocontact : ∀ c₁ c₂ : Fin N × Fin N, kingAdj c₁ c₂ → x c₁ = true → x c₂ = false) :
    countTrue (treeRegion N t) x ≤ 2 := by
  set R := treeRegion N t
  set V := R.filter fun c ↦ c.2 = t.2
  set H := R.filter fun c ↦ c.1 = t.1
  have hdisj : Disjoint V H := by
    rw [Finset.disjoint_left]
    intro c hcV hcH
    have hcR : orthoAdj t c := (Finset.mem_filter.mp (Finset.mem_filter.mp hcV).1).2
    have h2 : c.2 = t.2 := (Finset.mem_filter.mp hcV).2
    have h1 : c.1 = t.1 := (Finset.mem_filter.mp hcH).2
    rcases hcR with ⟨ha, _⟩ | ⟨_, hb⟩
    · simp [h1] at ha
    · simp [h2] at hb
  have hunion : R = V ∪ H := by
    ext c
    simp only [V, H, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hcR
      rcases (Finset.mem_filter.mp hcR).2 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inl ⟨hcR, h2.symm⟩
      · exact Or.inr ⟨hcR, h1.symm⟩
    · rintro (⟨hcR, _⟩ | ⟨hcR, _⟩) <;> exact hcR
  have hsplit : countTrue R x = countTrue V x + countTrue H x := by
    rw [hunion, countTrue_eq_card_filter, countTrue_eq_card_filter, countTrue_eq_card_filter,
      Finset.filter_union, Finset.card_union_of_disjoint]
    exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  -- At most 2 vertical orthogonal neighbors.
  have hV_le : V.card ≤ 2 := by
    let f : Fin N × Fin N → Bool := fun c ↦ decide (c.1.val < t.1.val)
    have hinj : Set.InjOn f (V : Set (Fin N × Fin N)) := by
      intro c₁ hc₁ c₂ hc₂ hfeq
      have h1R : orthoAdj t c₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).2
      have h2R : orthoAdj t c₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).2
      have hc1_2 : c₁.2 = t.2 := (Finset.mem_filter.mp hc₁).2
      have hc2_2 : c₂.2 = t.2 := (Finset.mem_filter.mp hc₂).2
      have ha1 : Int.natAbs ((t.1 : ℤ) - c₁.1) = 1 := by
        rcases h1R with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha
        · simp [hc1_2] at hb
      have ha2 : Int.natAbs ((t.1 : ℤ) - c₂.1) = 1 := by
        rcases h2R with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha
        · simp [hc2_2] at hb
      have h1eq : c₁.1 = c₂.1 := by
        apply Fin.ext
        by_cases hlt : c₁.1.val < t.1.val
        · have hlt2 : c₂.1.val < t.1.val := by
            have : f c₁ = true := decide_eq_true hlt
            rw [hfeq] at this; exact of_decide_eq_true this
          omega
        · have hlt2 : ¬(c₂.1.val < t.1.val) := by
            have : f c₁ = false := decide_eq_false hlt
            rw [hfeq] at this; exact of_decide_eq_false this
          omega
      exact Prod.ext h1eq (hc1_2.trans hc2_2.symm)
    calc V.card = (V.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 := by decide
  -- At most 2 horizontal orthogonal neighbors.
  have hH_le : H.card ≤ 2 := by
    let g : Fin N × Fin N → Bool := fun c ↦ decide (c.2.val < t.2.val)
    have hinj : Set.InjOn g (H : Set (Fin N × Fin N)) := by
      intro c₁ hc₁ c₂ hc₂ hgeq
      have h1R : orthoAdj t c₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).2
      have h2R : orthoAdj t c₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).2
      have hc1_1 : c₁.1 = t.1 := (Finset.mem_filter.mp hc₁).2
      have hc2_1 : c₂.1 = t.1 := (Finset.mem_filter.mp hc₂).2
      have hb1 : Int.natAbs ((t.2 : ℤ) - c₁.2) = 1 := by
        rcases h1R with ⟨ha, _⟩ | ⟨_, hb⟩
        · simp [hc1_1] at ha
        · exact hb
      have hb2 : Int.natAbs ((t.2 : ℤ) - c₂.2) = 1 := by
        rcases h2R with ⟨ha, _⟩ | ⟨_, hb⟩
        · simp [hc2_1] at ha
        · exact hb
      have h2eq : c₁.2 = c₂.2 := by
        apply Fin.ext
        by_cases hlt : c₁.2.val < t.2.val
        · have hlt2 : c₂.2.val < t.2.val := by
            have : g c₁ = true := decide_eq_true hlt
            rw [hgeq] at this; exact of_decide_eq_true this
          omega
        · have hlt2 : ¬(c₂.2.val < t.2.val) := by
            have : g c₁ = false := decide_eq_false hlt
            rw [hgeq] at this; exact of_decide_eq_false this
          omega
      exact Prod.ext (hc1_1.trans hc2_1.symm) h2eq
    calc H.card = (H.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 := by decide
  -- Cannot have tents in both `V` and `H` (they touch diagonally).
  have hzero_or : countTrue V x = 0 ∨ countTrue H x = 0 := by
    by_contra hboth
    push Not at hboth
    have hVpos : 0 < (V.filter fun c ↦ x c = true).card := by
      rw [← countTrue_eq_card_filter]; omega
    have hHpos : 0 < (H.filter fun c ↦ x c = true).card := by
      rw [← countTrue_eq_card_filter]; omega
    rcases Finset.card_pos.mp hVpos with ⟨v, hv⟩
    rcases Finset.card_pos.mp hHpos with ⟨h, hh⟩
    have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
    have hxv : x v = true := (Finset.mem_filter.mp hv).2
    have hhH : h ∈ H := (Finset.mem_filter.mp hh).1
    have hxh : x h = true := (Finset.mem_filter.mp hh).2
    have hv2 : v.2 = t.2 := (Finset.mem_filter.mp hvV).2
    have hh1 : h.1 = t.1 := (Finset.mem_filter.mp hhH).2
    have hv1 : Int.natAbs ((t.1 : ℤ) - v.1) = 1 := by
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hvV).1).2 with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact ha
      · simp [hv2] at hb
    have hh2 : Int.natAbs ((t.2 : ℤ) - h.2) = 1 := by
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hhH).1).2 with ⟨ha, _⟩ | ⟨_, hb⟩
      · simp [hh1] at ha
      · exact hb
    have hking : kingAdj v h := by
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        exact Finset.disjoint_left.mp hdisj hvV (heq ▸ hhH)
      · have : Int.natAbs ((v.1 : ℤ) - h.1) = Int.natAbs ((t.1 : ℤ) - v.1) := by
          rw [hh1, ← Int.natAbs_neg]; ring_nf
        omega
      · rw [hv2]; omega
    have hfalse := hnocontact v h hking hxv
    rw [hxh] at hfalse
    exact Bool.noConfusion hfalse
  have hcount_le : ∀ S : Finset (Fin N × Fin N), countTrue S x ≤ S.card := fun S ↦ by
    rw [countTrue_eq_card_filter]; exact Finset.card_filter_le _ _
  rcases hzero_or with hV0 | hH0
  · have := hcount_le H; omega
  · have := hcount_le V; omega

/-- Under 8-neighborhood non-contact, having at least 1 tent around a tree is equivalent to
having 1 or 2 tents around it (`main.tex:351`). -/
theorem treeRegion_ge_one_iff_one_or_two {N : ℕ} (t : Fin N × Fin N) {x : Fin N × Fin N → Bool}
    (hnocontact : ∀ c₁ c₂ : Fin N × Fin N, kingAdj c₁ c₂ → x c₁ = true → x c₂ = false) :
    1 ≤ countTrue (treeRegion N t) x ↔
      countTrue (treeRegion N t) x = 1 ∨ countTrue (treeRegion N t) x = 2 := by
  have hle := card_treeRegion_tents_le_two t hnocontact
  omega

/-- Reduced 8-neighborhood set `D'_{i,j}` for Tents & Trees (`main.tex:349`): excludes cells above
`(i, j)` and deduplicates horizontal pairs by taking strictly lexicographically greater neighbors.
-/
@[expose]
def tentsLowerAdj (N : ℕ) (c : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun d ↦
    kingAdj c d ∧ (c.1.val < d.1.val ∨ (c.1 = d.1 ∧ c.2.val < d.2.val))

/-- Translated Tents & Trees constraints (`main.tex:340–345`):
row counts `N_r`, column counts `N_c`, 8-neighborhood non-contact between tents, at least one
orthogonally adjacent tent per tree, no tents on tree cells, and no tents on cells not adjacent to
any tree. -/
def IsTentsTrees {N N_t : ℕ} (trees : Fin N_t → Fin N × Fin N)
    (N_r N_c : Fin N → ℕ) (x : Fin N × Fin N → Bool) : Prop :=
  (∀ i : Fin N, countTrue (rowCells N N i) x = N_r i) ∧
  (∀ j : Fin N, countTrue (colCells N N j) x = N_c j) ∧
  (∀ c₁ c₂ : Fin N × Fin N, kingAdj c₁ c₂ → x c₁ = true → x c₂ = false) ∧
  (∀ k : Fin N_t, 1 ≤ countTrue (treeRegion N (trees k)) x) ∧
  (∀ k : Fin N_t, x (trees k) = false) ∧
  (∀ c : Fin N × Fin N, (∀ k : Fin N_t, c ∉ treeRegion N (trees k)) → x c = false)

/-- QUBO formulation for Tents & Trees (`main.tex:355–360`):
`Q = Q_r + Q_c + Q_d + ∑_{k=1}^{N_t} (3/2 - ∑_{(i,j) ∈ R_k} x_{ij})²`. -/
def tentsTreesQubo {N N_t : ℕ} (trees : Fin N_t → Fin N × Fin N)
    (N_r N_c : Fin N → ℕ) : QuboForm (Fin N × Fin N) :=
  rowCountQubo N N N_r +
  colCountQubo N N N_c +
  attackQubo (tentsLowerAdj N) +
  regionsConsecQubo (fun k ↦ treeRegion N (trees k)) (fun _ ↦ 1)

/-- Lower bound for `tentsTreesQubo` (`main.tex:362`): every board has energy at least `N_t / 4`. -/
theorem tentsTreesQubo_ge {N N_t : ℕ} (trees : Fin N_t → Fin N × Fin N)
    (N_r N_c : Fin N → ℕ) (x : Fin N × Fin N → Bool) :
    (N_t : ℝ) / 4 ≤ (tentsTreesQubo trees N_r N_c).eval x := by
  simp only [tentsTreesQubo, QuboForm.eval_add]
  have h1 := rowCountQubo_nonneg N N N_r x
  have h2 := colCountQubo_nonneg N N N_c x
  have h3 := attackQubo_nonneg (tentsLowerAdj N) x
  have h4 := regionsConsecQubo_ge (fun k ↦ treeRegion N (trees k)) (fun _ ↦ 1) x
  linarith

/-- Exact ground-state characterization of `tentsTreesQubo` (`main.tex:355–362`):
with tree cells and non-adjacent cells fixed to `0` (`main.tex:341–342`), a board attains the
minimum energy `N_t / 4` iff it satisfies all translated Tents & Trees constraints. -/
theorem tentsTreesQubo_eq_min_iff {N N_t : ℕ} (trees : Fin N_t → Fin N × Fin N)
    (N_r N_c : Fin N → ℕ) {x : Fin N × Fin N → Bool}
    (htree0 : ∀ k : Fin N_t, x (trees k) = false)
    (hnonadj0 : ∀ c : Fin N × Fin N, (∀ k : Fin N_t, c ∉ treeRegion N (trees k)) → x c = false) :
    (tentsTreesQubo trees N_r N_c).eval x = (N_t : ℝ) / 4 ↔
      IsTentsTrees trees N_r N_c x := by
  simp only [tentsTreesQubo, QuboForm.eval_add]
  have h1 := rowCountQubo_nonneg N N N_r x
  have h2 := colCountQubo_nonneg N N N_c x
  have h3 := attackQubo_nonneg (tentsLowerAdj N) x
  have h4 := regionsConsecQubo_ge (fun k ↦ treeRegion N (trees k)) (fun _ ↦ 1) x
  have hsplit :
      (rowCountQubo N N N_r).eval x + (colCountQubo N N N_c).eval x +
        (attackQubo (tentsLowerAdj N)).eval x +
        (regionsConsecQubo (fun k ↦ treeRegion N (trees k)) (fun _ ↦ 1)).eval x =
        (N_t : ℝ) / 4 ↔
      (rowCountQubo N N N_r).eval x = 0 ∧
      (colCountQubo N N N_c).eval x = 0 ∧
      (attackQubo (tentsLowerAdj N)).eval x = 0 ∧
      (regionsConsecQubo (fun k ↦ treeRegion N (trees k)) (fun _ ↦ 1)).eval x =
        (N_t : ℝ) / 4 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; linarith
  rw [hsplit, rowCountQubo_eq_zero_iff, colCountQubo_eq_zero_iff,
    attackQubo_eq_zero_iff, regionsConsecQubo_eq_min_iff]
  have hking_iff :
      (∀ c₁, ∀ c₂ ∈ tentsLowerAdj N c₁, x c₁ = true → x c₂ = false) ↔
      (∀ c₁ c₂ : Fin N × Fin N, kingAdj c₁ c₂ → x c₁ = true → x c₂ = false) := by
    constructor
    · intro h c₁ c₂ hking hx1
      by_cases hlt1 : c₁.1.val < c₂.1.val
      · exact h c₁ c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hking, Or.inl hlt1⟩) hx1
      · by_cases heq1 : c₁.1 = c₂.1
        · have hne2 : c₁.2.val ≠ c₂.2.val := fun h2 ↦ hking.1 (Prod.ext heq1 (Fin.ext h2))
          rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
          · exact h c₁ c₂
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hking, Or.inr ⟨heq1, hlt2⟩⟩) hx1
          · by_contra hx2
            have hx2' : x c₂ = true := by cases h' : x c₂ <;> simp_all
            have hf := h c₂ c₁ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, kingAdj_symm hking, Or.inr ⟨heq1.symm, hgt2⟩⟩) hx2'
            rw [hx1] at hf; exact Bool.noConfusion hf
        · have hgt1 : c₂.1.val < c₁.1.val := by
            have : c₁.1.val ≠ c₂.1.val := fun h' ↦ heq1 (Fin.ext h')
            omega
          by_contra hx2
          have hx2' : x c₂ = true := by cases h' : x c₂ <;> simp_all
          have hf := h c₂ c₁ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, kingAdj_symm hking, Or.inl hgt1⟩) hx2'
          rw [hx1] at hf; exact Bool.noConfusion hf
    · intro h c₁ c₂ hmem hx1
      exact h c₁ c₂ (Finset.mem_filter.mp hmem).2.1 hx1
  rw [hking_iff]
  unfold IsTentsTrees
  constructor
  · rintro ⟨hr, hc, hnc, hreg⟩
    refine ⟨hr, hc, hnc, fun k ↦ ?_, htree0, hnonadj0⟩
    exact (treeRegion_ge_one_iff_one_or_two (trees k) hnc).mpr (hreg k)
  · rintro ⟨hr, hc, hnc, hreg, _, _⟩
    exact ⟨hr, hc, hnc, fun k ↦ (treeRegion_ge_one_iff_one_or_two (trees k) hnc).mp (hreg k)⟩

/-- Concrete 4×4 Tents & Trees non-vacuity witness with 3 trees at `(0,0)`, `(1,3)`, `(3,1)` and
3 non-contacting tents at `(0,1)`, `(2,3)`, `(3,0)` achieving minimum QUBO energy `3/4`. -/
theorem tentsTrees_nonvacuity :
    let trees : Fin 3 → Fin 4 × Fin 4 := fun k ↦
      match k.val with | 0 => (0, 0) | 1 => (1, 3) | _ => (3, 1)
    let N_r : Fin 4 → ℕ := fun i ↦ if i.val = 1 then 0 else 1
    let N_c : Fin 4 → ℕ := fun j ↦ if j.val = 2 then 0 else 1
    let x : Fin 4 × Fin 4 → Bool := fun c ↦
      (c.1.val == 0 && c.2.val == 1) ||
      (c.1.val == 2 && c.2.val == 3) ||
      (c.1.val == 3 && c.2.val == 0)
    IsTentsTrees trees N_r N_c x ∧
      (tentsTreesQubo trees N_r N_c).eval x = (3 : ℝ) / 4 := by
  dsimp only
  set trees : Fin 3 → Fin 4 × Fin 4 := fun k ↦
    match k.val with | 0 => (0, 0) | 1 => (1, 3) | _ => (3, 1)
  set N_r : Fin 4 → ℕ := fun i ↦ if i.val = 1 then 0 else 1
  set N_c : Fin 4 → ℕ := fun j ↦ if j.val = 2 then 0 else 1
  set x : Fin 4 × Fin 4 → Bool := fun c ↦
    (c.1.val == 0 && c.2.val == 1) ||
    (c.1.val == 2 && c.2.val == 3) ||
    (c.1.val == 3 && c.2.val == 0)
  have hsol : IsTentsTrees trees N_r N_c x := by
    refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
    intro c₁ c₂ hking h1
    have hmem : ∀ c : Fin 4 × Fin 4, x c = true → c = (0, 1) ∨ c = (2, 3) ∨ c = (3, 0) := by decide
    rcases hmem c₁ h1 with rfl | rfl | rfl <;> (revert c₂ hking; decide)
  exact ⟨hsol, (tentsTreesQubo_eq_min_iff trees N_r N_c hsol.2.2.2.2.1 hsol.2.2.2.2.2).mpr hsol⟩

/-! ### Section 2.6a: Coloured Chess Piece Problem -/

/-- A valid Coloured Chess Piece Problem solution (`main.tex:371–394`) on a finite set of board
cells `ι`: each region `R k` contains exactly 1 piece, no placed piece threatens another under the
cell-dependent attack sets `threat u = C(M_{P_u})_u`, and all initial pieces `A_I` are present. -/
def IsColouredChess {ι : Type*} {N_R : ℕ}
    (R : Fin N_R → Finset ι) (threat : ι → Finset ι) (A_I : Finset ι)
    (x : ι → Bool) : Prop :=
  (∀ k : Fin N_R, countTrue (R k) x = 1) ∧
  (∀ u, ∀ v ∈ threat u, x u = true → x v = false) ∧
  (∀ a ∈ A_I, x a = true)

/-- QUBO for the Coloured Chess Piece Problem: `Q = Q_g + Q_t` (`main.tex:409–412`). -/
def colouredChessQubo {ι : Type*} [DecidableEq ι] {N_R : ℕ}
    (R : Fin N_R → Finset ι) (threat : ι → Finset ι) : QuboForm ι :=
  regionsExactQubo R (fun _ ↦ 1) + attackQubo threat

/-- Exact zero-energy characterization of `colouredChessQubo` (`main.tex:413`) with no initial
pieces (`A_I = ∅`): `Q(x) = 0` iff `IsColouredChess R threat ∅ x`. -/
theorem colouredChessQubo_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {N_R : ℕ}
    (R : Fin N_R → Finset ι) (threat : ι → Finset ι) (x : ι → Bool) :
    (colouredChessQubo R threat).eval x = 0 ↔ IsColouredChess R threat ∅ x := by
  rw [colouredChessQubo, generalQueensExactQubo_eq_zero_iff]
  unfold IsColouredChess
  simp

/-- Free cells `A_C` for the Coloured Chess Piece Problem with initial pieces `A_I`, excluding:
(1) `A_I`, (2) all regions containing a piece of `A_I`, (3) cells threatened BY `A_I`, and
(4) cells threatening `A_I` (needed when piece types have asymmetric threats). -/
def colouredChessFreeCells {ι : Type*} [Fintype ι] [DecidableEq ι] {N_R : ℕ}
    (R : Fin N_R → Finset ι) (threat : ι → Finset ι) (A_I : Finset ι) : Finset ι :=
  Finset.univ.filter fun c ↦
    c ∉ A_I ∧
    (∀ k : Fin N_R, ∀ a ∈ A_I, a ∈ R k → c ∉ R k) ∧
    (∀ a ∈ A_I, c ∉ threat a ∧ a ∉ threat c)

/-- Initial-condition variable elimination for the Coloured Chess Piece Problem
(`main.tex:381–413`): assuming `A_I` is mutually threat-free with at most one initial piece per
region, on any assignment fixing `A_I` to `1` and all non-free cells outside `A_I` to `0`, the
reduced QUBO over uninitialized regions `R'_k` and free-cell threats vanishes iff
`IsColouredChess R threat A_I x`. -/
theorem colouredChessInitReducedQubo_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N_R : ℕ} (R : Fin N_R → Finset ι) (threat : ι → Finset ι) (A_I : Finset ι)
    (hvalid_reg : ∀ k : Fin N_R, ∀ a ∈ A_I, ∀ b ∈ A_I, a ∈ R k → b ∈ R k → a = b)
    (hvalid_thr : ∀ a ∈ A_I, ∀ b ∈ A_I, b ∈ threat a → False)
    {x : ι → Bool}
    (hI : ∀ a ∈ A_I, x a = true)
    (hzero : ∀ c, c ∉ A_I → c ∉ colouredChessFreeCells R threat A_I → x c = false) :
    let A_C := colouredChessFreeCells R threat A_I
    let uninitRegs : Finset (Fin N_R) := Finset.univ.filter fun k ↦ ∀ a ∈ A_I, a ∉ R k
    let Qred : QuboForm ι :=
      (∑ k ∈ uninitRegs, regionTargetQubo (R k ∩ A_C) 1) +
      attackQubo (fun u ↦ if u ∈ A_C then threat u ∩ A_C else ∅)
    Qred.eval x = 0 ↔ IsColouredChess R threat A_I x := by
  dsimp only
  set A_C := colouredChessFreeCells R threat A_I
  set uninitRegs : Finset (Fin N_R) := Finset.univ.filter fun k ↦ ∀ a ∈ A_I, a ∉ R k
  have hdisj : Disjoint A_I A_C := by
    rw [Finset.disjoint_left]
    intro a haI haC
    exact (Finset.mem_filter.mp haC).2.1 haI
  simp only [QuboForm.eval_add, QuboForm.eval_sum]
  have hnn1 : 0 ≤ ∑ k ∈ uninitRegs, (regionTargetQubo (R k ∩ A_C) 1).eval x :=
    Finset.sum_nonneg fun k _ ↦ regionTargetQubo_nonneg _ _ _
  have hnn2 : 0 ≤ (attackQubo (fun u ↦ if u ∈ A_C then threat u ∩ A_C else ∅)).eval x :=
    attackQubo_nonneg _ _
  have hsplit :
      (∑ k ∈ uninitRegs, (regionTargetQubo (R k ∩ A_C) 1).eval x) +
        (attackQubo (fun u ↦ if u ∈ A_C then threat u ∩ A_C else ∅)).eval x = 0 ↔
      (∑ k ∈ uninitRegs, (regionTargetQubo (R k ∩ A_C) 1).eval x) = 0 ∧
        (attackQubo (fun u ↦ if u ∈ A_C then threat u ∩ A_C else ∅)).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩; linarith
  rw [hsplit,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ regionTargetQubo_nonneg _ _ _),
    attackQubo_eq_zero_iff]
  have hc1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  simp only [hc1, regionExactQubo_eq_zero_iff]
  constructor
  · rintro ⟨hreg, hthr⟩
    refine ⟨?_, ?_, hI⟩
    · intro k
      rw [countTrue_split_init (R k) A_I A_C hdisj hI hzero]
      by_cases hk : k ∈ uninitRegs
      · have hempty : R k ∩ A_I = ∅ := by
          ext a
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro haR haI
          exact (Finset.mem_filter.mp hk).2 a haI haR
        rw [hempty, Finset.card_empty, zero_add]
        exact hreg k hk
      · have hex : ∃ a ∈ A_I, a ∈ R k := by
          by_contra hno
          push Not at hno
          exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
        rcases hex with ⟨a, haI, haR⟩
        have hinter : R k ∩ A_I = {a} := by
          ext b
          simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun ⟨hbR, hbI⟩ ↦ hvalid_reg k b hbI a haI hbR haR,
            fun hba ↦ hba ▸ ⟨haR, haI⟩⟩
        have hnoC : R k ∩ A_C = ∅ := by
          ext c
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hcR hcC
          exact (Finset.mem_filter.mp hcC).2.2.1 k a haI haR hcR
        rw [hinter, Finset.card_singleton, hnoC, countTrue_eq_card_filter,
          Finset.filter_empty, Finset.card_empty]
    · intro u v hv hxu
      by_contra hxv
      have hxv' : x v = true := by
        cases h' : x v
        · exact absurd h' hxv
        · rfl
      have hu_mem : u ∈ A_I ∨ u ∈ A_C := by
        by_contra hnot; push Not at hnot
        have hf := hzero u hnot.1 hnot.2; rw [hxu] at hf; exact Bool.noConfusion hf
      have hv_mem : v ∈ A_I ∨ v ∈ A_C := by
        by_contra hnot; push Not at hnot
        have hf := hzero v hnot.1 hnot.2; rw [hxv'] at hf; exact Bool.noConfusion hf
      rcases hu_mem with huI | huC <;> rcases hv_mem with hvI | hvC
      · exact hvalid_thr u huI v hvI hv
      · exact (Finset.mem_filter.mp hvC).2.2.2 u huI |>.1 hv
      · exact (Finset.mem_filter.mp huC).2.2.2 v hvI |>.2 hv
      · have hmem : v ∈ (if u ∈ A_C then threat u ∩ A_C else ∅) := by
          simp only [huC, ite_true, Finset.mem_inter]
          exact ⟨hv, hvC⟩
        have hf := hthr u v hmem hxu
        rw [hxv'] at hf; exact Bool.noConfusion hf
  · rintro ⟨hreg, hthr, _⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      have hsplitk := countTrue_split_init (R k) A_I A_C hdisj hI hzero
      have hempty : R k ∩ A_I = ∅ := by
        ext a
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro haR haI
        exact (Finset.mem_filter.mp hk).2 a haI haR
      rw [hempty, Finset.card_empty, zero_add] at hsplitk
      rw [← hsplitk]
      exact hreg k
    · intro u v hv hxu
      split_ifs at hv with huC
      · exact hthr u v (Finset.mem_inter.mp hv).1 hxu
      · simp at hv

/-- Formalization note counterexample (`main.tex:382`): with heterogeneous piece types, threats are
asymmetric (`0` threatens nothing, while `1` threatens `0`). Excluding only cells threatened BY
`A_I = {0}` (and not cells threatening `A_I`) leaves cell `1` active with zero reduced QUBO energy
even though placing a piece at `1` threatens the initial piece at `0`. -/
theorem colouredChess_asymmetric_threat_counterexample :
    let R : Fin 2 → Finset (Fin 2) := fun k ↦ {k}
    let threat : Fin 2 → Finset (Fin 2) := fun u ↦ if u = 0 then ∅ else {0}
    let A_I : Finset (Fin 2) := {0}
    let naiveAC : Finset (Fin 2) :=
      Finset.univ.filter fun c ↦
        c ∉ A_I ∧ (∀ k : Fin 2, ∀ a ∈ A_I, a ∈ R k → c ∉ R k) ∧ (∀ a ∈ A_I, c ∉ threat a)
    let x : Fin 2 → Bool := fun _ ↦ true
    let naiveQ : QuboForm (Fin 2) :=
      regionTargetQubo (R 1 ∩ naiveAC) 1 +
      attackQubo (fun u ↦ if u ∈ naiveAC then threat u ∩ naiveAC else ∅)
    naiveQ.eval x = 0 ∧ ¬IsColouredChess R threat A_I x := by
  dsimp only
  set R : Fin 2 → Finset (Fin 2) := fun k ↦ {k}
  set threat : Fin 2 → Finset (Fin 2) := fun u ↦ if u = 0 then ∅ else {0}
  set A_I : Finset (Fin 2) := {0}
  set naiveAC : Finset (Fin 2) :=
    Finset.univ.filter fun c ↦
      c ∉ A_I ∧ (∀ k : Fin 2, ∀ a ∈ A_I, a ∈ R k → c ∉ R k) ∧ (∀ a ∈ A_I, c ∉ threat a)
  constructor
  · rw [QuboForm.eval_add]
    have h1 : (regionTargetQubo (R 1 ∩ naiveAC) ((1 : ℕ) : ℝ)).eval (fun _ ↦ true) = 0 := by
      rw [regionExactQubo_eq_zero_iff]; decide
    have h2 : (attackQubo (fun u ↦ if u ∈ naiveAC then threat u ∩ naiveAC else ∅)).eval
        (fun _ ↦ true) = 0 := by
      rw [attackQubo_eq_zero_iff]; decide
    have hc1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    rw [hc1, h1, h2, add_zero]
  · intro hcol
    have hf := hcol.2.1 1 0 (by decide) rfl
    exact Bool.noConfusion hf

/-- Positive non-vacuity witness for `colouredChessInitReducedQubo_eq_zero_iff`: on a 3-cell
board with 2 regions `R 0 = {0}`, `R 1 = {1, 2}`, asymmetric threats (`1` threatens `0`, `0`
threatens nothing), and initial piece `A_I = {0}`, cell `1` is eliminated by the backward threat
filter and `x = {0, 2}` satisfies all hypotheses with zero reduced QUBO energy. -/
theorem colouredChessInitReducedQubo_nonvacuity :
    let R : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then {0} else {1, 2}
    let threat : Fin 3 → Finset (Fin 3) := fun u ↦ if u = 1 then {0} else ∅
    let A_I : Finset (Fin 3) := {0}
    let x : Fin 3 → Bool := fun u ↦ u == 0 || u == 2
    let A_C := colouredChessFreeCells R threat A_I
    let uninitRegs : Finset (Fin 2) := Finset.univ.filter fun k ↦ ∀ a ∈ A_I, a ∉ R k
    let Qred : QuboForm (Fin 3) :=
      (∑ k ∈ uninitRegs, regionTargetQubo (R k ∩ A_C) 1) +
      attackQubo (fun u ↦ if u ∈ A_C then threat u ∩ A_C else ∅)
    (∀ k : Fin 2, ∀ a ∈ A_I, ∀ b ∈ A_I, a ∈ R k → b ∈ R k → a = b) ∧
    (∀ a ∈ A_I, ∀ b ∈ A_I, b ∈ threat a → False) ∧
    (∀ a ∈ A_I, x a = true) ∧
    (∀ c, c ∉ A_I → c ∉ A_C → x c = false) ∧
    IsColouredChess R threat A_I x ∧
    Qred.eval x = 0 := by
  dsimp only
  let R : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then {0} else {1, 2}
  let threat : Fin 3 → Finset (Fin 3) := fun u ↦ if u = 1 then {0} else ∅
  let A_I : Finset (Fin 3) := {0}
  let x : Fin 3 → Bool := fun u ↦ u == 0 || u == 2
  have h1 : ∀ k : Fin 2, ∀ a ∈ A_I, ∀ b ∈ A_I, a ∈ R k → b ∈ R k → a = b := by decide
  have h2 : ∀ a ∈ A_I, ∀ b ∈ A_I, b ∈ threat a → False := by decide
  have h3 : ∀ a ∈ A_I, x a = true := by decide
  have h4 : ∀ c, c ∉ A_I → c ∉ colouredChessFreeCells R threat A_I → x c = false := by
    intro c hcI hcC
    have hcC' : ¬(c ∉ A_I ∧ (∀ k : Fin 2, ∀ a ∈ A_I, a ∈ R k → c ∉ R k) ∧
        (∀ a ∈ A_I, c ∉ threat a ∧ a ∉ threat c)) := by
      simpa [colouredChessFreeCells] using hcC
    revert c hcI hcC'; decide
  have h5 : IsColouredChess R threat A_I x := by
    refine ⟨by decide, by decide, by decide⟩
  exact ⟨h1, h2, h3, h4, h5,
    (colouredChessInitReducedQubo_eq_zero_iff R threat A_I h1 h2 h3 h4).mpr h5⟩

/-! ### Section 2.6b: Max Chess Pieces Problem -/

/-- Threat-free predicate: no occupied cell threatens another occupied cell (`main.tex:417`). -/
def IsThreatFree {ι : Type*} (threat : ι → Finset ι) (x : ι → Bool) : Prop :=
  ∀ u, ∀ v ∈ threat u, x u = true → x v = false

instance {ι : Type*} [Fintype ι] (threat : ι → Finset ι) (x : ι → Bool) :
    Decidable (IsThreatFree threat x) :=
  inferInstanceAs (Decidable (∀ u, ∀ v ∈ threat u, x u = true → x v = false))

/-- Undirected conflict graph associated with an irreflexive threat relation `threat`:
two cells are adjacent iff either threatens the other. -/
def threatGraph {ι : Type*} (threat : ι → Finset ι) (hirr : ∀ u, u ∉ threat u) :
    SimpleGraph ι where
  Adj u v := v ∈ threat u ∨ u ∈ threat v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ h.elim (hirr u) (hirr u)⟩

/-- Bridge to Mathlib's `SimpleGraph.IsIndepSet`: a binary configuration `x` is threat-free iff
its support `{u | x u = true}` is an independent set in `threatGraph threat hirr`. -/
theorem isThreatFree_iff_isIndepSet {ι : Type*} (threat : ι → Finset ι)
    (hirr : ∀ u, u ∉ threat u) (x : ι → Bool) :
    IsThreatFree threat x ↔
      (threatGraph threat hirr).IsIndepSet {u : ι | x u = true} := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu v hv _ hadj
    rcases hadj with hvu | huv
    · have hf := h u v hvu hu
      rw [hv] at hf; exact Bool.noConfusion hf
    · have hf := h v u huv hv
      rw [hu] at hf; exact Bool.noConfusion hf
  · intro h u v hvu hxu
    by_contra hxv
    have hxv' : x v = true := by cases h' : x v <;> simp_all
    have hne : u ≠ v := fun heq ↦ hirr u (heq ▸ hvu)
    exact h hxu hxv' hne (Or.inl hvu)

/-- Weighted Max Chess Pieces QUBO `Q = -∑_u w_u x_u + λ ∑_u ∑_{v ∈ C(u)} x_u x_v`
(Sec. 2.6, Eq. (22)–(23), `main.tex:425–433`, properly summing over all cells `u : ι`). -/
def maxChessWeightedQubo {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (threat : ι → Finset ι)
    (lam : ℝ) : QuboForm ι :=
  linearNegWeightQubo w + lam • attackQubo threat

/-- Unit-weight Max Chess Pieces QUBO `Q = -∑_u x_u + λ ∑_u ∑_{v ∈ C(u)} x_u x_v`
(`main.tex:431–433`). -/
def maxChessQubo {ι : Type*} [DecidableEq ι] (threat : ι → Finset ι) (lam : ℝ) : QuboForm ι :=
  maxChessWeightedQubo (fun _ ↦ 1) threat lam

/-- On any threat-free configuration, `maxChessWeightedQubo` equals `-∑ u, w u * bit (x u)`. -/
theorem maxChessWeightedQubo_eval_of_isThreatFree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (threat : ι → Finset ι) (lam : ℝ) {x : ι → Bool}
    (hfree : IsThreatFree threat x) :
    (maxChessWeightedQubo w threat lam).eval x = -(∑ u : ι, w u * bit (x u)) := by
  rw [maxChessWeightedQubo, QuboForm.eval_add, QuboForm.eval_smul, linearNegWeightQubo_eval,
    (attackQubo_eq_zero_iff threat x).mpr hfree, mul_zero, add_zero]

/-- Removing one threatening piece `u₀` (when `x u₀ = true`, `x v₀ = true`, `v₀ ∈ threat u₀`,
`u₀ ≠ v₀`) decreases the threat term by at least `1` and increases `-∑ w x` by `w u₀`, giving a
strict energy decrease whenever `w u₀ < lam` and `0 < lam`. -/
theorem maxChessWeightedQubo_flip_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (threat : ι → Finset ι) (lam : ℝ) (hlam_pos : 0 < lam)
    {x : ι → Bool} {u₀ v₀ : ι} (hne : u₀ ≠ v₀) (hv₀ : v₀ ∈ threat u₀)
    (hu₀ : x u₀ = true) (hv₀t : x v₀ = true) (hlam : w u₀ < lam) :
    let x' : ι → Bool := Function.update x u₀ false
    (maxChessWeightedQubo w threat lam).eval x' <
      (maxChessWeightedQubo w threat lam).eval x := by
  dsimp only
  set x' : ι → Bool := Function.update x u₀ false
  simp only [maxChessWeightedQubo, QuboForm.eval_add, QuboForm.eval_smul,
    linearNegWeightQubo_eval, attackQubo_eval]
  -- Linear term difference: `∑ w * bit x' = ∑ w * bit x - w u₀`.
  have hlin : (∑ u : ι, w u * bit (x' u)) = (∑ u : ι, w u * bit (x u)) - w u₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
    have heq_rest : ∑ u ∈ Finset.univ.erase u₀, w u * bit (x' u) =
        ∑ u ∈ Finset.univ.erase u₀, w u * bit (x u) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne' : u ≠ u₀ := (Finset.mem_erase.mp hu).1
      simp [x', hne']
    rw [heq_rest]
    simp [x', hu₀]
  -- Threat term drops by at least `1` (the `(u₀, v₀)` pair vanishes and all other terms `≤`).
  have hthr_le : (∑ u : ι, ∑ v ∈ threat u, bit (x' u) * bit (x' v)) + 1 ≤
      ∑ u : ι, ∑ v ∈ threat u, bit (x u) * bit (x v) := by
    have hbit_le : ∀ u : ι, bit (x' u) ≤ bit (x u) := by
      intro u
      by_cases hu : u = u₀
      · subst hu; simp [x', hu₀]
      · simp [x', hu]
    have hrow_le : ∀ u : ι,
        ∑ v ∈ threat u, bit (x' u) * bit (x' v) ≤ ∑ v ∈ threat u, bit (x u) * bit (x v) :=
      fun u ↦ Finset.sum_le_sum fun v _ ↦
        mul_le_mul (hbit_le u) (hbit_le v) (bit_nonneg _) (bit_nonneg _)
    have hu0_drop : (∑ v ∈ threat u₀, bit (x' u₀) * bit (x' v)) + 1 ≤
        ∑ v ∈ threat u₀, bit (x u₀) * bit (x v) := by
      have hleft : ∑ v ∈ threat u₀, bit (x' u₀) * bit (x' v) = 0 := by
        simp [x']
      rw [hleft, zero_add, ← Finset.add_sum_erase _ _ hv₀]
      have hrest_nn : 0 ≤ ∑ v ∈ (threat u₀).erase v₀, (1 : ℝ) * bit (x v) :=
        Finset.sum_nonneg fun v _ ↦ mul_nonneg zero_le_one (bit_nonneg _)
      rw [hu₀, hv₀t, bit_true, mul_one]
      linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
    have hrest := Finset.sum_le_sum (s := Finset.univ.erase u₀) fun u _ ↦ hrow_le u
    linarith
  rw [hlin]
  nlinarith

/-- **Exact Penalty Threshold Theorem for Weighted Max Chess Pieces** (Sec. 2.6,
`main.tex:428–433`): for any irreflexive threat relation `threat` and positive piece weights `w`
with `∀ u, w u < lam`, a binary configuration `x` is a global minimizer of
`maxChessWeightedQubo w threat lam` iff `x` is threat-free and achieves the maximum total weight
among all threat-free placements. -/
theorem maxChessWeightedQubo_minimizer_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (threat : ι → Finset ι) (hirr : ∀ u, u ∉ threat u) (lam : ℝ)
    (hw_pos : ∀ u, 0 < w u) (hlam : ∀ u, w u < lam) (x : ι → Bool) :
    (∀ y : ι → Bool,
        (maxChessWeightedQubo w threat lam).eval x ≤
          (maxChessWeightedQubo w threat lam).eval y) ↔
      IsThreatFree threat x ∧
      ∀ y : ι → Bool, IsThreatFree threat y →
        ∑ u : ι, w u * bit (y u) ≤ ∑ u : ι, w u * bit (x u) := by
  constructor
  · intro hmin
    have hfree : IsThreatFree threat x := by
      intro u v hv hxu
      by_contra hxv
      have hxv' : x v = true := by cases h' : x v <;> simp_all
      have hne : u ≠ v := fun heq ↦ hirr u (heq ▸ hv)
      have hlam_pos : 0 < lam := lt_trans (hw_pos u) (hlam u)
      have hlt := maxChessWeightedQubo_flip_lt w threat lam hlam_pos hne hv hxu hxv' (hlam u)
      exact not_lt_of_ge (hmin (Function.update x u false)) hlt
    refine ⟨hfree, fun y hy ↦ ?_⟩
    have hle := hmin y
    rw [maxChessWeightedQubo_eval_of_isThreatFree w threat lam hfree,
      maxChessWeightedQubo_eval_of_isThreatFree w threat lam hy] at hle
    linarith
  · rintro ⟨hfree, hopt⟩ y
    -- Repair any threat in `y` by strong induction on `totalTrue y` without increasing energy.
    suffices hrepair : ∀ n : ℕ, ∀ z : ι → Bool, totalTrue z ≤ n →
        ∃ z' : ι → Bool, IsThreatFree threat z' ∧
          (maxChessWeightedQubo w threat lam).eval z' ≤
            (maxChessWeightedQubo w threat lam).eval z by
      rcases hrepair (totalTrue y) y le_rfl with ⟨y', hy'free, hy'le⟩
      have hxy' : (maxChessWeightedQubo w threat lam).eval x ≤
          (maxChessWeightedQubo w threat lam).eval y' := by
        rw [maxChessWeightedQubo_eval_of_isThreatFree w threat lam hfree,
          maxChessWeightedQubo_eval_of_isThreatFree w threat lam hy'free]
        linarith [hopt y' hy'free]
      exact le_trans hxy' hy'le
    intro n
    induction n with
    | zero =>
      intro z hz
      have hfalse : ∀ u, z u = false := by
        intro u
        by_contra hu
        have hu' : z u = true := by cases h' : z u <;> simp_all
        have hpos : 0 < totalTrue z := by
          rw [totalTrue_eq_card_filter]
          exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩⟩
        omega
      refine ⟨z, fun u _ _ hu ↦ by rw [hfalse u] at hu; exact Bool.noConfusion hu, le_rfl⟩
    | succ m ih =>
      intro z hz
      by_cases hzf : IsThreatFree threat z
      · exact ⟨z, hzf, le_rfl⟩
      · simp only [IsThreatFree, not_forall] at hzf
        rcases hzf with ⟨u₀, v₀, hv₀, hu₀, hv₀ne⟩
        have hv₀t : z v₀ = true := by cases h' : z v₀ <;> simp_all
        have hne : u₀ ≠ v₀ := fun heq ↦ hirr u₀ (heq ▸ hv₀)
        have hlam_pos : 0 < lam := lt_trans (hw_pos u₀) (hlam u₀)
        let z₁ := Function.update z u₀ false
        have hlt := maxChessWeightedQubo_flip_lt w threat lam hlam_pos hne hv₀ hu₀ hv₀t (hlam u₀)
        have hcard : totalTrue z₁ + 1 = totalTrue z := by
          rw [totalTrue_eq_card_filter, totalTrue_eq_card_filter]
          have hset : (Finset.univ.filter fun u ↦ z u = true) =
              insert u₀ (Finset.univ.filter fun u ↦ z₁ u = true) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hu : u = u₀
            · subst hu; simp [hu₀]
            · simp [z₁, hu]
          have hnotmem : u₀ ∉ (Finset.univ.filter fun u ↦ z₁ u = true) := by
            simp [z₁]
          rw [hset, Finset.card_insert_of_notMem hnotmem]
        rcases ih z₁ (by omega) with ⟨z', hz'free, hz'le⟩
        exact ⟨z', hz'free, le_trans hz'le (le_of_lt hlt)⟩

/-- **Unit-Weight Max Chess Pieces & Independence Number Theorem**:
for any irreflexive threat relation `threat` and any penalty `λ > 1`, a configuration `x` is a
global minimizer of `maxChessQubo threat λ` iff `x` is threat-free and places the maximum possible
number of pieces, equal to Mathlib's `SimpleGraph.indepNum` of `threatGraph threat hirr`. -/
theorem maxChessQubo_minimizer_iff_indepNum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (threat : ι → Finset ι) (hirr : ∀ u, u ∉ threat u) {lam : ℝ} (hlam : 1 < lam)
    (x : ι → Bool) :
    (∀ y : ι → Bool, (maxChessQubo threat lam).eval x ≤ (maxChessQubo threat lam).eval y) ↔
      IsThreatFree threat x ∧ totalTrue x = (threatGraph threat hirr).indepNum := by
  rw [maxChessQubo,
    maxChessWeightedQubo_minimizer_iff (fun _ ↦ 1) threat hirr lam (fun _ ↦ zero_lt_one)
      (fun _ ↦ hlam)]
  simp only [one_mul, sum_bit_univ_eq_totalTrue, Nat.cast_le]
  refine and_congr_right fun hfree ↦ ?_
  have hle_indep : ∀ z : ι → Bool, IsThreatFree threat z →
      totalTrue z ≤ (threatGraph threat hirr).indepNum := by
    intro z hz
    let t : Finset ι := Finset.univ.filter fun u ↦ z u = true
    have ht_indep : (threatGraph threat hirr).IsIndepSet (t : Set ι) := by
      have hset : (t : Set ι) = {u : ι | z u = true} := by ext u; simp [t]
      rw [hset]
      exact (isThreatFree_iff_isIndepSet threat hirr z).mp hz
    have hcard := ht_indep.card_le_indepNum
    rwa [totalTrue_eq_card_filter]
  constructor
  · intro hopt
    apply le_antisymm (hle_indep x hfree)
    rcases (threatGraph threat hirr).exists_isNIndepSet_indepNum with ⟨s, hs⟩
    let y : ι → Bool := fun u ↦ decide (u ∈ s)
    have hy_free : IsThreatFree threat y := by
      rw [isThreatFree_iff_isIndepSet threat hirr y]
      have hset : {u : ι | y u = true} = (s : Set ι) := by ext u; simp [y]
      rw [hset]
      exact hs.1
    have hy_card : totalTrue y = (threatGraph threat hirr).indepNum := by
      rw [totalTrue_eq_card_filter]
      have hflt : Finset.univ.filter (fun u ↦ y u = true) = s := by ext u; simp [y]
      rw [hflt, hs.2]
    rw [← hy_card]
    exact hopt y hy_free
  · intro heq y hy
    rw [heq]
    exact hle_indep y hy

/-- Sharp boundary counterexample at `λ = 1` (`main.tex:428`): when `0` threatens `1`
(asymmetrically), at `λ = 1` the infeasible configuration `(true, true)` achieves the same energy
`-1` as the optimal threat-free placement `(true, false)`. -/
theorem maxChessQubo_lambda_one_tie_counterexample :
    let threat : Fin 2 → Finset (Fin 2) := fun u ↦ if u = 0 then {1} else ∅
    let x_feas : Fin 2 → Bool := fun i ↦ i == 0
    let x_infeas : Fin 2 → Bool := fun _ ↦ true
    IsThreatFree threat x_feas ∧
    ¬IsThreatFree threat x_infeas ∧
    (maxChessQubo threat 1).eval x_infeas = (maxChessQubo threat 1).eval x_feas ∧
    (maxChessQubo threat 1).eval x_infeas = -1 := by
  dsimp only
  set threat : Fin 2 → Finset (Fin 2) := fun u ↦ if u = 0 then {1} else ∅
  set x_feas : Fin 2 → Bool := fun i ↦ i == 0
  set x_infeas : Fin 2 → Bool := fun _ ↦ true
  have hfeas : (maxChessQubo threat 1).eval x_feas = -1 := by
    rw [maxChessQubo, maxChessWeightedQubo_eval_of_isThreatFree _ _ _ (by decide)]
    simp only [one_mul, sum_bit_univ_eq_totalTrue]
    have hc : totalTrue x_feas = 1 := by decide
    rw [hc]; norm_num
  have hinfeas : (maxChessQubo threat 1).eval x_infeas = -1 := by
    rw [maxChessQubo, maxChessWeightedQubo, QuboForm.eval_add, QuboForm.eval_smul,
      linearNegWeightQubo_eval, attackQubo_eval]
    have hsum1 : (∑ _u : Fin 2, (1 : ℝ) * bit true) = 2 := by
      simp [Finset.sum_const]
    have hsum2 : (∑ u : Fin 2, ∑ _v ∈ threat u, bit true * bit true) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp [threat]
      · intro u _ hu0; simp [threat, hu0]
      · intro h0; exact absurd (Finset.mem_univ (0 : Fin 2)) h0
    simp only [x_infeas, hsum1, hsum2]
    norm_num
  refine ⟨by decide, ?_, hinfeas.trans hfeas.symm, hinfeas⟩
  intro h
  have hf := h 0 1 (by decide) rfl
  exact Bool.noConfusion hf

/-- Concrete 3×3 Max Chess Pieces non-vacuity witness (4 non-attacking Kings on the 4 corners of a
3×3 board achieve the unique maximum piece count `4` and minimize `maxChessQubo` at `λ = 2`). -/
theorem maxChessQubo_kings3x3_nonvacuity :
    let threat : Fin 3 × Fin 3 → Finset (Fin 3 × Fin 3) :=
      fun c ↦ Finset.univ.filter (kingAdj c)
    let x : Fin 3 × Fin 3 → Bool := fun c ↦
      (c.1.val == 0 || c.1.val == 2) && (c.2.val == 0 || c.2.val == 2)
    IsThreatFree threat x ∧ totalTrue x = 4 ∧
      (∀ y : Fin 3 × Fin 3 → Bool,
        (maxChessQubo threat 2).eval x ≤ (maxChessQubo threat 2).eval y) := by
  dsimp only
  set threat : Fin 3 × Fin 3 → Finset (Fin 3 × Fin 3) := fun c ↦ Finset.univ.filter (kingAdj c)
  set x : Fin 3 × Fin 3 → Bool := fun c ↦
    (c.1.val == 0 || c.1.val == 2) && (c.2.val == 0 || c.2.val == 2)
  have hirr : ∀ u, u ∉ threat u := fun u h ↦ (Finset.mem_filter.mp h).2.1 rfl
  have hfree : IsThreatFree threat x := by decide
  have htot : totalTrue x = 4 := by decide
  -- Partition the 3×3 board into four 2×2 / 2×1 / 1×2 / 1×1 cliques under `kingAdj`:
  -- `{0,1}×{0,1}`, `{0,1}×{2}`, `{2}×{0,1}`, `{2}×{2}`, each holding at most 1 king.
  have hmax : ∀ y : Fin 3 × Fin 3 → Bool, IsThreatFree threat y → totalTrue y ≤ 4 := by
    intro y hy
    let q0 : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 0), (1, 1)}
    let q1 : Finset (Fin 3 × Fin 3) := {(0, 2), (1, 2)}
    let q2 : Finset (Fin 3 × Fin 3) := {(2, 0), (2, 1)}
    let q3 : Finset (Fin 3 × Fin 3) := {(2, 2)}
    have hle1 : ∀ S : Finset (Fin 3 × Fin 3),
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → b ∈ threat a) → countTrue S y ≤ 1 := by
      intro S hclq
      rw [countTrue_le_one_iff]
      intro a ha b hb hya hyb
      by_contra hne
      have hf := hy a b (hclq a ha b hb hne) hya
      rw [hyb] at hf; exact Bool.noConfusion hf
    have hc0 : countTrue q0 y ≤ 1 := hle1 q0 (by decide)
    have hc1 : countTrue q1 y ≤ 1 := hle1 q1 (by decide)
    have hc2 : countTrue q2 y ≤ 1 := hle1 q2 (by decide)
    have hc3 : countTrue q3 y ≤ 1 := hle1 q3 (by decide)
    have huniv : (Finset.univ : Finset (Fin 3 × Fin 3)) = q0 ∪ q1 ∪ q2 ∪ q3 := by decide
    have hd01 : Disjoint q0 q1 := by decide
    have hd012 : Disjoint (q0 ∪ q1) q2 := by decide
    have hd0123 : Disjoint (q0 ∪ q1 ∪ q2) q3 := by decide
    have hsplit : ∀ A B : Finset (Fin 3 × Fin 3), Disjoint A B →
        countTrue (A ∪ B) y = countTrue A y + countTrue B y := by
      intro A B hAB
      rw [countTrue_eq_card_filter, countTrue_eq_card_filter, countTrue_eq_card_filter,
        Finset.filter_union, Finset.card_union_of_disjoint]
      exact hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    change countTrue Finset.univ y ≤ 4
    rw [huniv, hsplit _ _ hd0123, hsplit _ _ hd012, hsplit _ _ hd01]
    omega
  refine ⟨hfree, htot, ?_⟩
  rw [maxChessQubo,
    maxChessWeightedQubo_minimizer_iff (fun _ ↦ 1) threat hirr 2 (fun _ ↦ zero_lt_one)
      (fun _ ↦ by norm_num)]
  refine ⟨hfree, fun y hy ↦ ?_⟩
  simp only [one_mul, sum_bit_univ_eq_totalTrue, htot]
  exact_mod_cast hmax y hy

end

end Papers.arxiv_2410_06429

end
