module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.GraphProps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Separators for `τ`-Lanky Geometric Graphs

This module proves an elementary deterministic `O(τ √n)` balanced separator theorem for `τ`-lanky
geometric graphs on `n` distinctly embedded vertices (`main.tex:333-335`, Le–Than), together with
the two-sided `(S, A, B)` balanced partition used to build the separator tree in Section 3.
-/

public section

namespace Papers.arxiv_2407_19304

/-- A vertex subset `S ⊆ V` is a `2/3`-balanced separator of a simple graph `G` (`main.tex:217-219`)
if every connected component of `G - S` has at most `2 * |V| / 3` vertices. -/
def IsBalancedSeparator {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ C : (G.induce Sᶜ).ConnectedComponent,
    ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3

theorem isBalancedSeparator_iff_fintypeCard {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Set V) :
    IsBalancedSeparator G S ↔
      ∀ C : (G.induce Sᶜ).ConnectedComponent,
        ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 := by
  simp only [IsBalancedSeparator, Nat.card_eq_fintype_card]

theorem isBalancedSeparator_univ {V : Type*} (G : SimpleGraph V) :
    IsBalancedSeparator G Set.univ := fun C ↦ by
  obtain ⟨⟨v, hv⟩, _⟩ := C.nonempty_supp
  exact absurd (Set.mem_univ v) hv

/-! ### Elementary `O(τ √n)` balanced separator for `τ`-lanky graphs (`main.tex:333-335`) -/

private def linfDist (a b : Point2) : ℝ := max |a 0 - b 0| |a 1 - b 1|

private theorem linfDist_le_dist (a b : Point2) : linfDist a b ≤ dist a b :=
  max_le (abs_sub_le_dist_point2 a b 0) (abs_sub_le_dist_point2 a b 1)

private theorem abs_linfDist_sub_le (a b c : Point2) :
    |linfDist a c - linfDist b c| ≤ dist a b := by
  have h1 : linfDist a c - linfDist b c ≤ dist a b := by
    have ha0 : |a 0 - c 0| ≤ |b 0 - c 0| + |a 0 - b 0| := by
      have : a 0 - c 0 = (b 0 - c 0) + (a 0 - b 0) := by ring
      rw [this]; exact abs_add_le _ _
    have ha1 : |a 1 - c 1| ≤ |b 1 - c 1| + |a 1 - b 1| := by
      have : a 1 - c 1 = (b 1 - c 1) + (a 1 - b 1) := by ring
      rw [this]; exact abs_add_le _ _
    have hd0 := abs_sub_le_dist_point2 a b 0
    have hd1 := abs_sub_le_dist_point2 a b 1
    simp only [linfDist]
    have hmax : max |a 0 - c 0| |a 1 - c 1| ≤ max |b 0 - c 0| |b 1 - c 1| + dist a b :=
      max_le (by linarith [le_max_left |b 0 - c 0| |b 1 - c 1|])
        (by linarith [le_max_right |b 0 - c 0| |b 1 - c 1|])
    linarith
  have h2 : linfDist b c - linfDist a c ≤ dist a b := by
    rw [dist_comm]
    have hb0 : |b 0 - c 0| ≤ |a 0 - c 0| + |b 0 - a 0| := by
      have : b 0 - c 0 = (a 0 - c 0) + (b 0 - a 0) := by ring
      rw [this]; exact abs_add_le _ _
    have hb1 : |b 1 - c 1| ≤ |a 1 - c 1| + |b 1 - a 1| := by
      have : b 1 - c 1 = (a 1 - c 1) + (b 1 - a 1) := by ring
      rw [this]; exact abs_add_le _ _
    have hd0 := abs_sub_le_dist_point2 b a 0
    have hd1 := abs_sub_le_dist_point2 b a 1
    simp only [linfDist]
    have hmax : max |b 0 - c 0| |b 1 - c 1| ≤ max |a 0 - c 0| |a 1 - c 1| + dist b a :=
      max_le (by linarith [le_max_left |a 0 - c 0| |a 1 - c 1|])
        (by linarith [le_max_right |a 0 - c 0| |a 1 - c 1|])
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Side length of the smallest axis-aligned bounding box of a nonempty finite set of vertices. -/
private noncomputable def boxSide {V : Type*} (P : GeometricGraph V) (W : Finset V) : ℝ :=
  if h : W.Nonempty then
    max ((W.image fun v ↦ P.pos v 0).max' (h.image _) -
        (W.image fun v ↦ P.pos v 0).min' (h.image _))
      ((W.image fun v ↦ P.pos v 1).max' (h.image _) -
        (W.image fun v ↦ P.pos v 1).min' (h.image _))
  else 0

private theorem boxSide_le_of_in_square {V : Type*} (P : GeometricGraph V) {W : Finset V}
    {x₀ y₀ s : ℝ} (hs : 0 ≤ s)
    (hW : ∀ v ∈ W, x₀ ≤ P.pos v 0 ∧ P.pos v 0 ≤ x₀ + s ∧ y₀ ≤ P.pos v 1 ∧ P.pos v 1 ≤ y₀ + s) :
    boxSide P W ≤ s := by
  by_cases hne : W.Nonempty
  · simp only [boxSide, hne, ↓reduceDIte]
    refine max_le ?_ ?_
    · have hmax : (W.image fun v ↦ P.pos v 0).max' (hne.image _) ≤ x₀ + s := by
        rw [Finset.max'_le_iff]
        rintro _ h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact (hW v hv).2.1
      have hmin : x₀ ≤ (W.image fun v ↦ P.pos v 0).min' (hne.image _) := by
        rw [Finset.le_min'_iff]
        rintro _ h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact (hW v hv).1
      linarith
    · have hmax : (W.image fun v ↦ P.pos v 1).max' (hne.image _) ≤ y₀ + s := by
        rw [Finset.max'_le_iff]
        rintro _ h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact (hW v hv).2.2.2
      have hmin : y₀ ≤ (W.image fun v ↦ P.pos v 1).min' (hne.image _) := by
        rw [Finset.le_min'_iff]
        rintro _ h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact (hW v hv).2.2.1
      linarith
  · simp only [boxSide, hne, ↓reduceDIte]; exact hs

/-- Existence of a concentric square pair `(c, L/2)` and `(c, L)` where `Q(c, L/2)` contains at
least `n / 10` vertices and `Q(c, L)` contains at most `9 * (n / 10 - 1)` vertices (`n ≥ 20`). -/
private theorem exists_balanced_square {V : Type*} [Fintype V]
    (P : GeometricGraph V) (hn : 20 ≤ Fintype.card V) :
    ∃ (c : Point2) (L : ℝ), 0 < L ∧
      Fintype.card V / 10 ≤ (Finset.univ.filter fun v ↦ linfDist (P.pos v) c ≤ L / 2).card ∧
      (Finset.univ.filter fun v ↦ linfDist (P.pos v) c ≤ L).card ≤
        9 * (Fintype.card V / 10 - 1) := by
  classical
  set n := Fintype.card V
  set k := n / 10
  have hk2 : 2 ≤ k := by omega
  have hkn : k ≤ n := by omega
  let F : Finset (Finset V) := Finset.powersetCard k Finset.univ
  have hFne : F.Nonempty := by
    rw [Finset.powersetCard_nonempty]; simpa [n] using hkn
  obtain ⟨W₀, hW₀_mem, hW₀_min⟩ := Finset.exists_min_image F (boxSide P) hFne
  have hW₀_card : W₀.card = k := (Finset.mem_powersetCard.mp hW₀_mem).2
  have hW₀_ne : W₀.Nonempty := Finset.card_pos.mp (by omega)
  set L : ℝ := boxSide P W₀
  have hLpos : 0 < L := by
    have htwo : 1 < W₀.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp htwo
    have hpos_ne : P.pos u ≠ P.pos v := fun h ↦ huv (P.pos_injective h)
    have hcoord : P.pos u 0 ≠ P.pos v 0 ∨ P.pos u 1 ≠ P.pos v 1 := by
      by_contra h
      push Not at h
      apply hpos_ne
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    simp only [L, boxSide, hW₀_ne, ↓reduceDIte]
    rcases hcoord with hx | hy
    · have hmax_u := Finset.le_max' (W₀.image fun w ↦ P.pos w 0) (P.pos u 0)
        (Finset.mem_image_of_mem _ hu)
      have hmax_v := Finset.le_max' (W₀.image fun w ↦ P.pos w 0) (P.pos v 0)
        (Finset.mem_image_of_mem _ hv)
      have hmin_u := Finset.min'_le (W₀.image fun w ↦ P.pos w 0) (P.pos u 0)
        (Finset.mem_image_of_mem _ hu)
      have hmin_v := Finset.min'_le (W₀.image fun w ↦ P.pos w 0) (P.pos v 0)
        (Finset.mem_image_of_mem _ hv)
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      rcases lt_or_gt_of_ne hx with h | h <;> linarith
    · have hmax_u := Finset.le_max' (W₀.image fun w ↦ P.pos w 1) (P.pos u 1)
        (Finset.mem_image_of_mem _ hu)
      have hmax_v := Finset.le_max' (W₀.image fun w ↦ P.pos w 1) (P.pos v 1)
        (Finset.mem_image_of_mem _ hv)
      have hmin_u := Finset.min'_le (W₀.image fun w ↦ P.pos w 1) (P.pos u 1)
        (Finset.mem_image_of_mem _ hu)
      have hmin_v := Finset.min'_le (W₀.image fun w ↦ P.pos w 1) (P.pos v 1)
        (Finset.mem_image_of_mem _ hv)
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rcases lt_or_gt_of_ne hy with h | h <;> linarith
  set xmin := (W₀.image fun v ↦ P.pos v 0).min' (hW₀_ne.image _)
  set ymin := (W₀.image fun v ↦ P.pos v 1).min' (hW₀_ne.image _)
  let c : Point2 := mkPt2 (xmin + L / 2) (ymin + L / 2)
  refine ⟨c, L, hLpos, ?_, ?_⟩
  · have hsub : W₀ ⊆ Finset.univ.filter fun v ↦ linfDist (P.pos v) c ≤ L / 2 := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, linfDist, c, mkPt2_apply_zero,
        mkPt2_apply_one]
      have hxlo : xmin ≤ P.pos v 0 :=
        Finset.min'_le (W₀.image fun w ↦ P.pos w 0) _ (Finset.mem_image_of_mem _ hv)
      have hxhi : P.pos v 0 ≤ xmin + L := by
        have h1 := Finset.le_max' (W₀.image fun w ↦ P.pos w 0) _ (Finset.mem_image_of_mem _ hv)
        have h2 : (W₀.image fun w ↦ P.pos w 0).max' (hW₀_ne.image _) - xmin ≤ L := by
          simpa only [L, boxSide, hW₀_ne, ↓reduceDIte] using le_max_left _ _
        linarith
      have hylo : ymin ≤ P.pos v 1 :=
        Finset.min'_le (W₀.image fun w ↦ P.pos w 1) _ (Finset.mem_image_of_mem _ hv)
      have hyhi : P.pos v 1 ≤ ymin + L := by
        have h1 := Finset.le_max' (W₀.image fun w ↦ P.pos w 1) _ (Finset.mem_image_of_mem _ hv)
        have h2 : (W₀.image fun w ↦ P.pos w 1).max' (hW₀_ne.image _) - ymin ≤ L := by
          simpa only [L, boxSide, hW₀_ne, ↓reduceDIte] using le_max_right _ _
        linarith
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [← hW₀_card]
    exact Finset.card_le_card hsub
  · let cell : Fin 3 × Fin 3 → Finset V := fun ij ↦
      Finset.univ.filter fun v ↦
        c 0 - L + (ij.1.1 : ℝ) * (2 * L / 3) ≤ P.pos v 0 ∧
        P.pos v 0 ≤ c 0 - L + (ij.1.1 : ℝ) * (2 * L / 3) + 2 * L / 3 ∧
        c 1 - L + (ij.2.1 : ℝ) * (2 * L / 3) ≤ P.pos v 1 ∧
        P.pos v 1 ≤ c 1 - L + (ij.2.1 : ℝ) * (2 * L / 3) + 2 * L / 3
    have hcell_lt : ∀ ij : Fin 3 × Fin 3, (cell ij).card ≤ k - 1 := by
      intro ij
      by_contra hgt
      push Not at hgt
      have hge : k ≤ (cell ij).card := by omega
      obtain ⟨W', hW'_sub, hW'_card⟩ := Finset.exists_subset_card_eq hge
      have hW'_mem : W' ∈ F := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW'_card⟩
      have hle_side : boxSide P W' ≤ 2 * L / 3 :=
        boxSide_le_of_in_square P (by linarith) fun v hv ↦
          (Finset.mem_filter.mp (hW'_sub hv)).2
      have hmin_le : L ≤ boxSide P W' := hW₀_min W' hW'_mem
      linarith
    have hcover : (Finset.univ.filter fun v ↦ linfDist (P.pos v) c ≤ L) ⊆
        Finset.univ.biUnion cell := by
      intro v hv
      have hv' : linfDist (P.pos v) c ≤ L := (Finset.mem_filter.mp hv).2
      simp only [linfDist] at hv'
      have hx : |P.pos v 0 - c 0| ≤ L := le_trans (le_max_left _ _) hv'
      have hy : |P.pos v 1 - c 1| ≤ L := le_trans (le_max_right _ _) hv'
      have hxlo : c 0 - L ≤ P.pos v 0 := by linarith [(abs_le.mp hx).1]
      have hxhi : P.pos v 0 ≤ c 0 + L := by linarith [(abs_le.mp hx).2]
      have hylo : c 1 - L ≤ P.pos v 1 := by linarith [(abs_le.mp hy).1]
      have hyhi : P.pos v 1 ≤ c 1 + L := by linarith [(abs_le.mp hy).2]
      have hex3 : ∀ z a : ℝ, a - L ≤ z → z ≤ a + L →
          ∃ i : Fin 3, a - L + (i.1 : ℝ) * (2 * L / 3) ≤ z ∧
            z ≤ a - L + (i.1 : ℝ) * (2 * L / 3) + 2 * L / 3 := by
        intro z a hlo hhi
        by_cases h1 : z ≤ a - L + 2 * L / 3
        · exact ⟨0, by simp; linarith, by simp; linarith⟩
        · by_cases h2 : z ≤ a - L + 4 * L / 3
          · exact ⟨1, by simp; linarith, by simp; linarith⟩
          · exact ⟨2, by simp; linarith, by simp; linarith⟩
      obtain ⟨i, hi1, hi2⟩ := hex3 (P.pos v 0) (c 0) hxlo hxhi
      obtain ⟨j, hj1, hj2⟩ := hex3 (P.pos v 1) (c 1) hylo hyhi
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2, hj1, hj2⟩⟩
    calc (Finset.univ.filter fun v ↦ linfDist (P.pos v) c ≤ L).card
        ≤ (Finset.univ.biUnion cell).card := Finset.card_le_card hcover
      _ ≤ ∑ ij : Fin 3 × Fin 3, (cell ij).card := Finset.card_biUnion_le
      _ ≤ ∑ _ij : Fin 3 × Fin 3, (k - 1) := Finset.sum_le_sum fun ij _ ↦ hcell_lt ij
      _ = 9 * (k - 1) := by simp

private theorem card_edges_in_scale_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) [DecidableRel P.graph.Adj] {tau : ℕ} (hlanky : P.IsLanky tau)
    (c : Point2) {L : ℝ} (hL : 0 < L) {d : ℝ} (hd : 0 < d) :
    let M : ℕ := Nat.ceil (10 * L / d)
    ({ e ∈ P.graph.edgeFinset |
        d < P.edgeLength e ∧
          ∃ u ∈ e, linfDist (P.pos u) c ≤ L } : Finset (Sym2 V)).card ≤ M ^ 2 * tau := by
  classical
  rw [GeometricGraph.isLanky_iff] at hlanky
  intro M
  set w : ℝ := d / 5
  have hw : 0 < w := by positivity
  have hMpos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hMw : 2 * L ≤ (M : ℝ) * w := by
    have h1 : 10 * L / d ≤ (M : ℝ) := Nat.le_ceil _
    have h2 : 10 * L / d * (d / 5) ≤ (M : ℝ) * (d / 5) := mul_le_mul_of_nonneg_right h1 hw.le
    have h3 : 10 * L / d * (d / 5) = 2 * L := by field_simp [hd.ne']; ring
    dsimp only [w]
    linarith
  let cellV : Fin M × Fin M → Finset V := fun ij ↦
    Finset.univ.filter fun u ↦
      linfDist (P.pos u) c ≤ L ∧
      (ij.1.1 : ℝ) * w ≤ P.pos u 0 - (c 0 - L) ∧
      P.pos u 0 - (c 0 - L) ≤ ((ij.1.1 + 1 : ℕ) : ℝ) * w ∧
      (ij.2.1 : ℝ) * w ≤ P.pos u 1 - (c 1 - L) ∧
      P.pos u 1 - (c 1 - L) ≤ ((ij.2.1 + 1 : ℕ) : ℝ) * w
  let cellE : Fin M × Fin M → Finset (Sym2 V) := fun ij ↦
    P.graph.edgeFinset.filter fun e ↦ d < P.edgeLength e ∧ ∃ u ∈ e, u ∈ cellV ij
  have hcover : (P.graph.edgeFinset.filter fun e ↦
      d < P.edgeLength e ∧ ∃ u ∈ e, linfDist (P.pos u) c ≤ L) ⊆
      Finset.univ.biUnion cellE := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hedge, hlen, u, hue, huL⟩
    have hax : ∀ z : ℝ, 0 ≤ z → z ≤ 2 * L →
        ∃ i : Fin M, (i.1 : ℝ) * w ≤ z ∧ z ≤ ((i.1 + 1 : ℕ) : ℝ) * w := by
      intro z hz0 hz2L
      set idx := min (Nat.floor (z / w)) (M - 1)
      have hidx : idx < M := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt hMpos.ne')
      refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
      · have h1 : (idx : ℝ) ≤ z / w :=
          le_trans (Nat.cast_le.mpr (Nat.min_le_left _ _)) (Nat.floor_le (div_nonneg hz0 hw.le))
        exact (le_div_iff₀ hw).mp h1
      · dsimp only
        by_cases hfl : Nat.floor (z / w) ≤ M - 1
        · have heq : idx = Nat.floor (z / w) := Nat.min_eq_left hfl
          rw [heq, Nat.cast_add, Nat.cast_one]
          exact (div_le_iff₀ hw).mp (Nat.lt_floor_add_one (z / w)).le
        · have heq : idx = M - 1 := Nat.min_eq_right (by omega)
          rw [heq, Nat.sub_add_cancel hMpos]
          linarith
    have hx0 : 0 ≤ P.pos u 0 - (c 0 - L) := by
      have := (abs_le.mp (le_trans (le_max_left _ _) huL)).1; linarith
    have hx1 : P.pos u 0 - (c 0 - L) ≤ 2 * L := by
      have := (abs_le.mp (le_trans (le_max_left _ _) huL)).2; linarith
    have hy0 : 0 ≤ P.pos u 1 - (c 1 - L) := by
      have := (abs_le.mp (le_trans (le_max_right _ _) huL)).1; linarith
    have hy1 : P.pos u 1 - (c 1 - L) ≤ 2 * L := by
      have := (abs_le.mp (le_trans (le_max_right _ _) huL)).2; linarith
    obtain ⟨i, hi1, hi2⟩ := hax (P.pos u 0 - (c 0 - L)) hx0 hx1
    obtain ⟨j, hj1, hj2⟩ := hax (P.pos u 1 - (c 1 - L)) hy0 hy1
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hedge, hlen, u, hue,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huL, hi1, hi2, hj1, hj2⟩⟩⟩
  have hcell_le : ∀ ij : Fin M × Fin M, (cellE ij).card ≤ tau := by
    intro ij
    by_cases hne : (cellV ij).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hv₀_prop := (Finset.mem_filter.mp hv₀).2
      set R : ℝ := d / 2
      have hR : 0 < R := half_pos hd
      set Ecut := { e ∈ P.graph.edgeSet |
        R ≤ P.edgeLength e ∧ P.IsCutBy (Metric.closedBall (P.pos v₀) R) e }
      have hsub : (cellE ij : Set (Sym2 V)) ⊆ Ecut := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨hedge, hlen, u, hue, hu_cell⟩
        have hu_prop := (Finset.mem_filter.mp hu_cell).2
        have hdu : dist (P.pos u) (P.pos v₀) ≤ 2 * w := by
          have hx : |P.pos u 0 - P.pos v₀ 0| ≤ w := by
            rw [abs_le]
            have hadd : ((ij.1.1 + 1 : ℕ) : ℝ) * w = (ij.1.1 : ℝ) * w + w := by
              rw [Nat.cast_add, Nat.cast_one]; ring
            constructor <;> linarith [hu_prop.2.1, hu_prop.2.2.1, hv₀_prop.2.1, hv₀_prop.2.2.1]
          have hy : |P.pos u 1 - P.pos v₀ 1| ≤ w := by
            rw [abs_le]
            have hadd : ((ij.2.1 + 1 : ℕ) : ℝ) * w = (ij.2.1 : ℝ) * w + w := by
              rw [Nat.cast_add, Nat.cast_one]; ring
            constructor <;> linarith [hu_prop.2.2.2.1, hu_prop.2.2.2.2,
              hv₀_prop.2.2.2.1, hv₀_prop.2.2.2.2]
          linarith [dist_point2_le_abs_add (P.pos u) (P.pos v₀)]
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : P.graph.Adj a b := SimpleGraph.mem_edgeFinset.mp hedge
          have hdist_ab : d < dist (P.pos a) (P.pos b) := by
            simpa [GeometricGraph.edgeLength_mk] using hlen
          refine ⟨hadj, by rw [GeometricGraph.edgeLength_mk]; dsimp only [R]; linarith, ?_⟩
          rw [GeometricGraph.isCutBy_mk_iff]
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · left
            refine ⟨by rw [Metric.mem_closedBall]; dsimp only [R, w] at *; linarith, ?_⟩
            rw [Metric.mem_closedBall, not_le]
            have htri := dist_triangle (P.pos u) (P.pos v₀) (P.pos b)
            rw [dist_comm (P.pos v₀) (P.pos b)] at htri
            dsimp only [R, w] at *; linarith
          · right
            refine ⟨by rw [Metric.mem_closedBall]; dsimp only [R, w] at *; linarith, ?_⟩
            rw [Metric.mem_closedBall, not_le]
            have htri := dist_triangle (P.pos u) (P.pos v₀) (P.pos a)
            rw [dist_comm (P.pos v₀) (P.pos a)] at htri
            rw [dist_comm (P.pos u) (P.pos a)] at htri
            dsimp only [R, w] at *; linarith
      rw [← Set.ncard_coe_finset]
      exact le_trans (Set.ncard_le_ncard hsub (hlanky v₀ R hR).1) (hlanky v₀ R hR).2
    · have hemp : cellE ij = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨-, -, u, -, hu⟩ := Finset.mem_filter.mp he
        exact hne ⟨u, hu⟩
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  calc (P.graph.edgeFinset.filter fun e ↦
        d < P.edgeLength e ∧ ∃ u ∈ e, linfDist (P.pos u) c ≤ L).card
      ≤ (Finset.univ.biUnion cellE).card := Finset.card_le_card hcover
    _ ≤ ∑ ij : Fin M × Fin M, (cellE ij).card := Finset.card_biUnion_le
    _ ≤ ∑ _ij : Fin M × Fin M, tau := Finset.sum_le_sum fun ij _ ↦ hcell_le ij
    _ = M ^ 2 * tau := by simp [sq]

/-- Helper: an edge of length `≤ B` crosses at most `s` concentric boundaries spaced by `Δ`
whenever `B ≤ s * Δ`. -/
private theorem card_crossed_radii_le {V : Type*} (P : GeometricGraph V) (c : Point2)
    (L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (K s : ℕ) {a b : V}
    (hlen : dist (P.pos a) (P.pos b) ≤ (s : ℝ) * Δ)
    (J : Finset (Fin K))
    (hJ : ∀ j ∈ J,
      let r := L / 2 + ((j.1 + 1 : ℕ) : ℝ) * Δ
      (linfDist (P.pos a) c ≤ r ∧ r < linfDist (P.pos b) c) ∨
      (linfDist (P.pos b) c ≤ r ∧ r < linfDist (P.pos a) c)) :
    J.card ≤ s := by
  by_cases hne : J.Nonempty
  · obtain ⟨jmin, hjmin_mem, hjmin_le⟩ := Finset.exists_min_image J (fun j : Fin K ↦ j.1) hne
    have hsub : J.image Fin.val ⊆ Finset.Ico jmin.1 (jmin.1 + s) := by
      intro x hx
      obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hx
      have hge : jmin.1 ≤ j.1 := hjmin_le j hj_mem
      have hjmin_c := hJ jmin hjmin_mem
      have hj_c := hJ j hj_mem
      have hdiff_lt : ((j.1 : ℝ) - (jmin.1 : ℝ)) * Δ < (s : ℝ) * Δ := by
        have hlinf := abs_linfDist_sub_le (P.pos a) (P.pos b) c
        have h1 : (L / 2 + ((j.1 + 1 : ℕ) : ℝ) * Δ) -
            (L / 2 + ((jmin.1 + 1 : ℕ) : ℝ) * Δ) = ((j.1 : ℝ) - (jmin.1 : ℝ)) * Δ := by
          push_cast; ring
        have h2 : (L / 2 + ((j.1 + 1 : ℕ) : ℝ) * Δ) -
            (L / 2 + ((jmin.1 + 1 : ℕ) : ℝ) * Δ) <
            |linfDist (P.pos a) c - linfDist (P.pos b) c| := by
          rcases hjmin_c with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
            rcases hj_c with ⟨hlo', hhi'⟩ | ⟨hlo', hhi'⟩
          · rw [abs_of_neg (by linarith)]; linarith
          · linarith
          · linarith
          · rw [abs_of_pos (by linarith)]; linarith
        linarith
      have hltR : (j.1 : ℝ) - (jmin.1 : ℝ) < (s : ℝ) := lt_of_mul_lt_mul_right hdiff_lt hΔ.le
      have hlt : j.1 < jmin.1 + s := by
        have : (j.1 : ℝ) < ((jmin.1 + s : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact Finset.mem_Ico.mpr ⟨hge, hlt⟩
    calc J.card = (J.image Fin.val).card :=
          (Finset.card_image_of_injective J Fin.val_injective).symm
      _ ≤ (Finset.Ico jmin.1 (jmin.1 + s)).card := Finset.card_le_card hsub
      _ = s := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Very long edges (`> 8L`) incident to `B_∞(c, L)` are all cut by a ball of radius `4L` around
any vertex `v₀ ∈ B_∞(c, L)`, hence there are at most `τ` of them. -/
private theorem card_very_long_edges_le {V : Type*}
    (P : GeometricGraph V) {tau : ℕ} (hlanky : P.IsLanky tau)
    (c : Point2) {L : ℝ} (hLpos : 0 < L)
    (v₀ : V) (hv₀L : linfDist (P.pos v₀) c ≤ L)
    (Elong : Finset (Sym2 V))
    (hElong : ∀ e ∈ Elong, e ∈ P.graph.edgeSet ∧ 8 * L < P.edgeLength e ∧
      ∃ u ∈ e, linfDist (P.pos u) c ≤ L) :
    Elong.card ≤ tau := by
  have hlanky' := (GeometricGraph.isLanky_iff P).mp hlanky
  let Ecut0 := { e ∈ P.graph.edgeSet |
    4 * L ≤ P.edgeLength e ∧ P.IsCutBy (Metric.closedBall (P.pos v₀) (4 * L)) e }
  have hsub0 : (Elong : Set (Sym2 V)) ⊆ Ecut0 := by
    intro e he
    rcases hElong e (Finset.mem_coe.mp he) with ⟨hadj_mem, hlen, u, hue, huL⟩
    have hdu : dist (P.pos u) (P.pos v₀) ≤ 4 * L := by
      have hx : |P.pos u 0 - P.pos v₀ 0| ≤ 2 * L := by
        have h1 := abs_le.mp (le_trans (le_max_left _ _) huL)
        have h2 := abs_le.mp (le_trans (le_max_left _ _) hv₀L)
        rw [abs_le]; constructor <;> linarith
      have hy : |P.pos u 1 - P.pos v₀ 1| ≤ 2 * L := by
        have h1 := abs_le.mp (le_trans (le_max_right _ _) huL)
        have h2 := abs_le.mp (le_trans (le_max_right _ _) hv₀L)
        rw [abs_le]; constructor <;> linarith
      linarith [dist_point2_le_abs_add (P.pos u) (P.pos v₀)]
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : P.graph.Adj a b := hadj_mem
      have hdist_ab : 8 * L < dist (P.pos a) (P.pos b) := by
        simpa [GeometricGraph.edgeLength_mk] using hlen
      refine ⟨hadj, by rw [GeometricGraph.edgeLength_mk]; linarith, ?_⟩
      rw [GeometricGraph.isCutBy_mk_iff]
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · left
        refine ⟨by rw [Metric.mem_closedBall]; linarith, ?_⟩
        rw [Metric.mem_closedBall, not_le]
        have htri := dist_triangle (P.pos u) (P.pos v₀) (P.pos b)
        rw [dist_comm (P.pos v₀) (P.pos b)] at htri
        linarith
      · right
        refine ⟨by rw [Metric.mem_closedBall]; linarith, ?_⟩
        rw [Metric.mem_closedBall, not_le]
        have htri := dist_triangle (P.pos u) (P.pos v₀) (P.pos a)
        rw [dist_comm (P.pos v₀) (P.pos a)] at htri
        rw [dist_comm (P.pos u) (P.pos a)] at htri
        linarith
  rw [← Set.ncard_coe_finset]
  exact le_trans (Set.ncard_le_ncard hsub0 (hlanky' v₀ (4 * L) (by positivity)).1)
    (hlanky' v₀ (4 * L) (by positivity)).2

/-- Medium dyadic-scale edge crossing sum bound: `∑ q, |Emed q| * 2^(q+1) ≤ 5184 * τ * (K+1)^2`. -/
private theorem sum_med_edges_le {V : Type*} [Finite V]
    (P : GeometricGraph V) {tau : ℕ} (hlanky : P.IsLanky tau)
    (c : Point2) {L : ℝ} (hLpos : 0 < L) (K : ℕ)
    (Emed : Fin (Nat.log 2 (16 * (K + 1)) + 1) → Finset (Sym2 V))
    (hEmed : ∀ q e, e ∈ Emed q →
      e ∈ P.graph.edgeSet ∧
      (2 ^ q.1 : ℝ) * (L / (2 * ((K + 1 : ℕ) : ℝ))) < P.edgeLength e ∧
      ∃ u ∈ e, linfDist (P.pos u) c ≤ L) :
    ∑ q : Fin (Nat.log 2 (16 * (K + 1)) + 1), ((Emed q).card : ℝ) * (2 ^ (q.1 + 1) : ℝ) ≤
      5184 * (tau : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Δ : ℝ := L / (2 * ((K + 1 : ℕ) : ℝ))
  let Qmax : ℕ := Nat.log 2 (16 * (K + 1)) + 1
  have hΔpos : 0 < Δ := by positivity
  have hq_bound : ∀ q : Fin Qmax,
      ((Emed q).card : ℝ) * (2 ^ (q.1 + 1) : ℝ) ≤
        2592 * (tau : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ q.1) := by
    intro q
    let dq : ℝ := (2 ^ q.1 : ℝ) * Δ
    have hdq : 0 < dq := by positivity
    have hsub_q : Emed q ⊆ P.graph.edgeFinset.filter fun e ↦
        dq < P.edgeLength e ∧ ∃ u ∈ e, linfDist (P.pos u) c ≤ L := by
      intro e he
      rcases hEmed q e he with ⟨hedge, hlo, hu⟩
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hedge, hlo, hu⟩
    have hcard_q := le_trans (Finset.card_le_card hsub_q)
      (card_edges_in_scale_le P hlanky c hLpos hdq)
    let Mq := Nat.ceil (10 * L / dq)
    have h2q_le : (2 ^ q.1 : ℝ) ≤ 16 * ((K + 1 : ℕ) : ℝ) := by
      have hq_nat : q.1 ≤ Nat.log 2 (16 * (K + 1)) := by omega
      have h1 : 2 ^ q.1 ≤ 16 * (K + 1) :=
        le_trans (Nat.pow_le_pow_right (by norm_num) hq_nat)
          (Nat.pow_log_le_self 2 (by omega))
      exact_mod_cast h1
    have hMq_le : (Mq : ℝ) ≤ 36 * ((K + 1 : ℕ) : ℝ) / (2 ^ q.1 : ℝ) := by
      have hceil : (Mq : ℝ) < 10 * L / dq + 1 := Nat.ceil_lt_add_one (by positivity)
      have hratio : 10 * L / dq = 20 * ((K + 1 : ℕ) : ℝ) / (2 ^ q.1 : ℝ) := by
        simp only [dq, Δ]
        have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2ne : (2 ^ q.1 : ℝ) ≠ 0 := by positivity
        field_simp [hLpos.ne', hK1, h2ne]; ring
      have h1le : (1 : ℝ) ≤ 16 * ((K + 1 : ℕ) : ℝ) / (2 ^ q.1 : ℝ) :=
        (one_le_div (by positivity)).mpr h2q_le
      have hsum36 : 20 * ((K + 1 : ℕ) : ℝ) / (2 ^ q.1 : ℝ) +
          16 * ((K + 1 : ℕ) : ℝ) / (2 ^ q.1 : ℝ) =
          36 * ((K + 1 : ℕ) : ℝ) / (2 ^ q.1 : ℝ) := by ring
      linarith
    have hcard_R : ((Emed q).card : ℝ) ≤ (Mq : ℝ) ^ 2 * (tau : ℝ) := by exact_mod_cast hcard_q
    have hMq2 : (Mq : ℝ) ^ 2 ≤ (36 * ((K + 1 : ℕ) : ℝ) / (2 ^ q.1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg Mq) hMq_le 2
    calc ((Emed q).card : ℝ) * (2 ^ (q.1 + 1) : ℝ)
        ≤ (Mq : ℝ) ^ 2 * (tau : ℝ) * (2 ^ (q.1 + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_R (by positivity)
      _ ≤ (36 * ((K + 1 : ℕ) : ℝ) / (2 ^ q.1 : ℝ)) ^ 2 * (tau : ℝ) * (2 ^ (q.1 + 1) : ℝ) := by
          gcongr
      _ = 2592 * (tau : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ q.1) := by
          rw [pow_succ, one_div, inv_pow]
          have h2ne : (2 ^ q.1 : ℝ) ≠ 0 := by positivity
          field_simp [h2ne]; ring
  have hgeom : ∑ q : Fin Qmax, ((1 / 2 : ℝ) ^ q.1) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (1 / 2 : ℝ) ^ i) Qmax]
    have hsum_eq : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hsum_eq Qmax]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Qmax := by positivity
    linarith
  calc ∑ q : Fin Qmax, ((Emed q).card : ℝ) * (2 ^ (q.1 + 1) : ℝ)
      ≤ ∑ q : Fin Qmax,
          (2592 * (tau : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ q.1)) :=
        Finset.sum_le_sum fun q _ ↦ hq_bound q
    _ = 2592 * (tau : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 * ∑ q : Fin Qmax, ((1 / 2 : ℝ) ^ q.1) := by
        rw [Finset.mul_sum]
    _ ≤ 2592 * (tau : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 * 2 := by gcongr
    _ = 5184 * (tau : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 := by ring

/-- Edge crossing predicate against concentric `L_∞` square boundary of radius `r` around `c`. -/
private def isCrossRad {V : Type*} (P : GeometricGraph V) (c : Point2) (r : ℝ)
    (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun a b ↦
    (linfDist (P.pos a) c ≤ r ∧ r < linfDist (P.pos b) c) ∨
    (linfDist (P.pos b) c ≤ r ∧ r < linfDist (P.pos a) c),
    fun a b ↦ by simp only [or_comm]⟩ e

/-- Total crossing count across `K` concentric squares in `[L/2, L]` is `≤ 10400 * τ * n`. -/
private theorem sum_crossings_le {V : Type*} [Fintype V]
    (P : GeometricGraph V) {tau : ℕ} (hlanky : P.IsLanky tau)
    (c : Point2) {L : ℝ} (hLpos : 0 < L)
    (v₀ : V) (hv₀L : linfDist (P.pos v₀) c ≤ L)
    {K : ℕ} (hK4 : 4 ≤ K) (hK2_le : K * K ≤ Fintype.card V)
    (cutE : Fin K → Finset (Sym2 V))
    (hcutE : ∀ j e, e ∈ cutE j →
      e ∈ P.graph.edgeSet ∧
      isCrossRad P c (L / 2 + ((j.1 + 1 : ℕ) : ℝ) * (L / (2 * ((K + 1 : ℕ) : ℝ)))) e) :
    (∑ j : Fin K, ((cutE j).card : ℝ)) ≤ 10400 * (tau : ℝ) * (Fintype.card V : ℝ) := by
  classical
  set n := Fintype.card V
  let Δ : ℝ := L / (2 * ((K + 1 : ℕ) : ℝ))
  have hΔpos : 0 < Δ := by positivity
  let rad : Fin K → ℝ := fun j ↦ L / 2 + ((j.1 + 1 : ℕ) : ℝ) * Δ
  have hrad_hi : ∀ j : Fin K, rad j ≤ L := fun j ↦ by
    simp only [rad, Δ]
    have hj : ((j.1 + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt j.2)
    have hposK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have h1 : ((j.1 + 1 : ℕ) : ℝ) * (L / (2 * ((K + 1 : ℕ) : ℝ))) ≤ L / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hcut_sub : ∀ j : Fin K,
      cutE j ⊆ P.graph.edgeFinset.filter fun e ↦ isCrossRad P c (rad j) e := by
    intro j e he
    rcases hcutE j e he with ⟨hedge, hcr⟩
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hedge, hcr⟩
  have hsum_cut_le : (∑ j : Fin K, ((cutE j).card : ℝ)) ≤
      ∑ e ∈ P.graph.edgeFinset,
        ((Finset.univ.filter fun j : Fin K ↦ isCrossRad P c (rad j) e).card : ℝ) := by
    have h1 : ∑ j : Fin K, (cutE j).card ≤
        ∑ j : Fin K, (P.graph.edgeFinset.filter fun e ↦ isCrossRad P c (rad j) e).card :=
      Finset.sum_le_sum fun j _ ↦ Finset.card_le_card (hcut_sub j)
    have hswap : ∑ j : Fin K, (P.graph.edgeFinset.filter fun e ↦ isCrossRad P c (rad j) e).card =
        ∑ e ∈ P.graph.edgeFinset,
          (Finset.univ.filter fun j : Fin K ↦ isCrossRad P c (rad j) e).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have hnat : ∑ j : Fin K, (cutE j).card ≤
        ∑ e ∈ P.graph.edgeFinset,
          (Finset.univ.filter fun j : Fin K ↦ isCrossRad P c (rad j) e).card := hswap ▸ h1
    exact_mod_cast hnat
  set Eshort := P.graph.edgeFinset.filter fun e ↦ P.edgeLength e ≤ Δ
  set Elong := P.graph.edgeFinset.filter fun e ↦ 8 * L < P.edgeLength e ∧
    ∃ u ∈ e, linfDist (P.pos u) c ≤ L
  let Qmax : ℕ := Nat.log 2 (16 * (K + 1)) + 1
  let Emed : Fin Qmax → Finset (Sym2 V) := fun q ↦
    P.graph.edgeFinset.filter fun e ↦
      (2 ^ q.1 : ℝ) * Δ < P.edgeLength e ∧ P.edgeLength e ≤ (2 ^ (q.1 + 1) : ℝ) * Δ ∧
      ∃ u ∈ e, linfDist (P.pos u) c ≤ L
  have hcross_in_Q1 : ∀ e ∈ P.graph.edgeFinset, ∀ j : Fin K, isCrossRad P c (rad j) e →
      ∃ u ∈ e, linfDist (P.pos u) c ≤ L := by
    intro e _ j hj
    induction e using Sym2.ind with
    | _ a b =>
      rcases hj with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact ⟨a, Sym2.mem_mk_left a b, le_trans ha (hrad_hi j)⟩
      · exact ⟨b, Sym2.mem_mk_right a b, le_trans hb (hrad_hi j)⟩
  have h2Q : 8 * L < (2 ^ Qmax : ℝ) * Δ := by
    have hlt : 16 * (K + 1) < 2 ^ Qmax := Nat.lt_pow_succ_log_self (by norm_num) _
    have hltR : (16 * (K + 1 : ℕ) : ℝ) < (2 ^ Qmax : ℝ) := by exact_mod_cast hlt
    have hposK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    simp only [Δ]
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith
  have hterm : ∀ e ∈ P.graph.edgeFinset,
      ((Finset.univ.filter fun j : Fin K ↦ isCrossRad P c (rad j) e).card : ℝ) ≤
      (if e ∈ Eshort then (1 : ℝ) else 0) +
      (if e ∈ Elong then (K : ℝ) else 0) +
      ∑ q : Fin Qmax, (if e ∈ Emed q then (2 ^ (q.1 + 1) : ℝ) else 0) := by
    intro e he
    by_cases hcross : (Finset.univ.filter fun j : Fin K ↦ isCrossRad P c (rad j) e).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hcross
      have huQ1 := hcross_in_Q1 e he j₀ (Finset.mem_filter.mp hj₀).2
      induction e using Sym2.ind with
      | _ a b =>
        have hlen_eq : P.edgeLength s(a, b) = dist (P.pos a) (P.pos b) :=
          GeometricGraph.edgeLength_mk P a b
        by_cases hsh : P.edgeLength s(a, b) ≤ Δ
        · have hmem : s(a, b) ∈ Eshort := Finset.mem_filter.mpr ⟨he, hsh⟩
          have hle1 :
              (Finset.univ.filter fun j : Fin K ↦ isCrossRad P c (rad j) s(a, b)).card ≤ 1 := by
            have hlen1 : dist (P.pos a) (P.pos b) ≤ ((1 : ℕ) : ℝ) * Δ := by
              simpa [hlen_eq] using hsh
            exact card_crossed_radii_le P c L hΔpos K 1 hlen1 _ fun j hj ↦
              (Finset.mem_filter.mp hj).2
          have hsum_nn : 0 ≤ ∑ q : Fin Qmax,
              (if s(a, b) ∈ Emed q then (2 ^ (q.1 + 1) : ℝ) else 0) :=
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
          have hlong_nn : 0 ≤ (if s(a, b) ∈ Elong then (K : ℝ) else 0) := by
            split_ifs <;> positivity
          simp only [hmem, ↓reduceIte]
          have hle1R : ((Finset.univ.filter fun j : Fin K ↦
              isCrossRad P c (rad j) s(a, b)).card : ℝ) ≤ 1 := by exact_mod_cast hle1
          linarith only [hle1R, hsum_nn, hlong_nn]
        · push Not at hsh
          by_cases hlg : 8 * L < P.edgeLength s(a, b)
          · have hmem : s(a, b) ∈ Elong := Finset.mem_filter.mpr ⟨he, hlg, huQ1⟩
            have hleK : (Finset.univ.filter fun j : Fin K ↦
                isCrossRad P c (rad j) s(a, b)).card ≤ K :=
              le_trans (Finset.card_le_univ _) (by simp)
            have hsum_nn : 0 ≤ ∑ q : Fin Qmax,
                (if s(a, b) ∈ Emed q then (2 ^ (q.1 + 1) : ℝ) else 0) :=
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
            have hsh_nn : 0 ≤ (if s(a, b) ∈ Eshort then (1 : ℝ) else 0) := by
              split_ifs <;> positivity
            simp only [hmem, ↓reduceIte]
            have hleKR : ((Finset.univ.filter fun j : Fin K ↦
                isCrossRad P c (rad j) s(a, b)).card : ℝ) ≤ K := by exact_mod_cast hleK
            linarith only [hleKR, hsum_nn, hsh_nn]
          · push Not at hlg
            have hex_q : ∃ q : Fin Qmax, s(a, b) ∈ Emed q := by
              let S_q := Finset.univ.filter fun q : Fin Qmax ↦
                (2 ^ q.1 : ℝ) * Δ < P.edgeLength s(a, b)
              have h0mem : ⟨0, Nat.succ_pos _⟩ ∈ S_q := by
                simp only [S_q, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, one_mul]
                exact hsh
              obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
                Finset.exists_max_image S_q (fun q : Fin Qmax ↦ q.1) ⟨_, h0mem⟩
              have hq₀_lt : (2 ^ q₀.1 : ℝ) * Δ < P.edgeLength s(a, b) :=
                (Finset.mem_filter.mp hq₀_mem).2
              have hq₀_hi : P.edgeLength s(a, b) ≤ (2 ^ (q₀.1 + 1) : ℝ) * Δ := by
                by_cases hlast : q₀.1 + 1 < Qmax
                · by_contra hgt
                  push Not at hgt
                  have hmem' : (⟨q₀.1 + 1, hlast⟩ : Fin Qmax) ∈ S_q :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
                  have hle' := hq₀_max ⟨q₀.1 + 1, hlast⟩ hmem'
                  dsimp only at hle'; omega
                · have heq : q₀.1 + 1 = Qmax := by omega
                  rw [heq]; exact le_trans hlg h2Q.le
              exact ⟨q₀, Finset.mem_filter.mpr ⟨he, hq₀_lt, hq₀_hi, huQ1⟩⟩
            obtain ⟨q₀, hq₀⟩ := hex_q
            have hle_q : (Finset.univ.filter fun j : Fin K ↦
                isCrossRad P c (rad j) s(a, b)).card ≤ 2 ^ (q₀.1 + 1) := by
              have hlen_q : dist (P.pos a) (P.pos b) ≤ ((2 ^ (q₀.1 + 1) : ℕ) : ℝ) * Δ := by
                have hhi := (Finset.mem_filter.mp hq₀).2.2.1
                rw [hlen_eq] at hhi
                simpa using hhi
              exact card_crossed_radii_le P c L hΔpos K (2 ^ (q₀.1 + 1)) hlen_q _ fun j hj ↦
                (Finset.mem_filter.mp hj).2
            have hsum_ge : (2 ^ (q₀.1 + 1) : ℝ) ≤
                ∑ q : Fin Qmax, (if s(a, b) ∈ Emed q then (2 ^ (q.1 + 1) : ℝ) else 0) := by
              have hsingle := Finset.single_le_sum (f := fun q : Fin Qmax ↦
                  if s(a, b) ∈ Emed q then (2 ^ (q.1 + 1) : ℝ) else 0)
                (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ q₀)
              simpa only [hq₀, ↓reduceIte] using hsingle
            have hsh_nn : 0 ≤ (if s(a, b) ∈ Eshort then (1 : ℝ) else 0) := by
              split_ifs <;> positivity
            have hlg_nn : 0 ≤ (if s(a, b) ∈ Elong then (K : ℝ) else 0) := by
              split_ifs <;> positivity
            have hle_qR : ((Finset.univ.filter fun j : Fin K ↦
                isCrossRad P c (rad j) s(a, b)).card : ℝ) ≤
                (2 ^ (q₀.1 + 1) : ℝ) := by exact_mod_cast hle_q
            linarith only [hle_qR, hsum_ge, hsh_nn, hlg_nn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hcross, Finset.card_empty, Nat.cast_zero]
      have h1 : 0 ≤ (if e ∈ Eshort then (1 : ℝ) else 0) := by split_ifs <;> positivity
      have h2 : 0 ≤ (if e ∈ Elong then (K : ℝ) else 0) := by split_ifs <;> positivity
      have h3 : 0 ≤ ∑ q : Fin Qmax, (if e ∈ Emed q then (2 ^ (q.1 + 1) : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      linarith only [h1, h2, h3]
  have hsum_le : (∑ e ∈ P.graph.edgeFinset,
        ((Finset.univ.filter fun j : Fin K ↦ isCrossRad P c (rad j) e).card : ℝ)) ≤
      (Eshort.card : ℝ) + (Elong.card : ℝ) * (K : ℝ) +
        ∑ q : Fin Qmax, ((Emed q).card : ℝ) * (2 ^ (q.1 + 1) : ℝ) := by
    calc ∑ e ∈ P.graph.edgeFinset,
          ((Finset.univ.filter fun j : Fin K ↦ isCrossRad P c (rad j) e).card : ℝ)
        ≤ ∑ e ∈ P.graph.edgeFinset, ((if e ∈ Eshort then (1 : ℝ) else 0) +
            (if e ∈ Elong then (K : ℝ) else 0) +
            ∑ q : Fin Qmax, (if e ∈ Emed q then (2 ^ (q.1 + 1) : ℝ) else 0)) :=
          Finset.sum_le_sum fun e he ↦ hterm e he
      _ = (∑ e ∈ P.graph.edgeFinset, if e ∈ Eshort then (1 : ℝ) else 0) +
          (∑ e ∈ P.graph.edgeFinset, if e ∈ Elong then (K : ℝ) else 0) +
          ∑ e ∈ P.graph.edgeFinset,
            ∑ q : Fin Qmax, (if e ∈ Emed q then (2 ^ (q.1 + 1) : ℝ) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = (Eshort.card : ℝ) + (Elong.card : ℝ) * (K : ℝ) +
            ∑ q : Fin Qmax, ((Emed q).card : ℝ) * (2 ^ (q.1 + 1) : ℝ) := by
          congr 1
          · congr 1
            · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, nsmul_eq_mul, mul_one]
            · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, nsmul_eq_mul]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, nsmul_eq_mul]
  have hshort_le : (Eshort.card : ℝ) ≤ (tau : ℝ) * (n : ℝ) := by
    have h1 : Eshort.card ≤ P.graph.edgeSet.ncard := by
      calc Eshort.card ≤ P.graph.edgeFinset.card := Finset.card_filter_le _ _
        _ = P.graph.edgeSet.ncard := by rw [Set.ncard_eq_toFinset_card']; congr 1
    have h2 : 2 * P.graph.edgeSet.ncard ≤ tau * n := two_mul_edgeSet_ncard_le_of_isLanky P hlanky
    have h3 : Eshort.card ≤ tau * n := by omega
    exact_mod_cast h3
  have hlong_le : (Elong.card : ℝ) ≤ (tau : ℝ) := by
    have hcard0 := card_very_long_edges_le P hlanky c hLpos v₀ hv₀L Elong fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨hedge, hlen, hu⟩
      exact ⟨SimpleGraph.mem_edgeFinset.mp hedge, hlen, hu⟩
    exact_mod_cast hcard0
  have hmed_le : ∑ q : Fin Qmax, ((Emed q).card : ℝ) * (2 ^ (q.1 + 1) : ℝ) ≤
      5184 * (tau : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 :=
    sum_med_edges_le P hlanky c hLpos K Emed fun q e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨hedge, hlo, _, hu⟩
      exact ⟨SimpleGraph.mem_edgeFinset.mp hedge, hlo, hu⟩
  have hK1sq : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
    have h1 : (K + 1) ^ 2 ≤ 2 * (K * K) := by rw [sq]; nlinarith [hK4]
    have h2 : (K + 1) ^ 2 ≤ 2 * n := le_trans h1 (Nat.mul_le_mul_left 2 hK2_le)
    exact_mod_cast h2
  have hKle : (K : ℝ) ≤ (n : ℝ) := by
    have : K ≤ n := le_trans (Nat.le_mul_self K) hK2_le
    exact_mod_cast this
  have hlongK : (Elong.card : ℝ) * (K : ℝ) ≤ (tau : ℝ) * (n : ℝ) :=
    mul_le_mul hlong_le hKle (Nat.cast_nonneg K) (Nat.cast_nonneg tau)
  have hmedN : 5184 * (tau : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 10368 * (tau : ℝ) * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hK1sq (show 0 ≤ 5184 * (tau : ℝ) by positivity)
    linarith only [h1]
  have hnn : 0 ≤ (tau : ℝ) * (n : ℝ) := by positivity
  calc (∑ j : Fin K, ((cutE j).card : ℝ))
      ≤ ∑ e ∈ P.graph.edgeFinset,
          ((Finset.univ.filter fun j : Fin K ↦ isCrossRad P c (rad j) e).card : ℝ) := hsum_cut_le
    _ ≤ (Eshort.card : ℝ) + (Elong.card : ℝ) * (K : ℝ) +
          ∑ q : Fin Qmax, ((Emed q).card : ℝ) * (2 ^ (q.1 + 1) : ℝ) := hsum_le
    _ ≤ (tau : ℝ) * (n : ℝ) + (tau : ℝ) * (n : ℝ) + 10368 * (tau : ℝ) * (n : ℝ) :=
          add_le_add (add_le_add hshort_le hlongK) (le_trans hmed_le hmedN)
    _ ≤ 10400 * (tau : ℝ) * (n : ℝ) := by linarith only [hnn]

/-- Core one-step geometric split for a `τ`-lanky graph on `n ≥ 20` distinctly embedded vertices:
there is a vertex separator `X` of size `≤ 21000 * τ * √n` splitting `V \ X` into disjoint `A, B`
with no edges between `A` and `B` and `|A|, |B| ≤ 19n / 20`. -/
private theorem exists_small_split_of_isLanky {V : Type*} [Fintype V]
    (P : GeometricGraph V) {tau : ℕ} (hlanky : P.IsLanky tau)
    (hn : 20 ≤ Fintype.card V) :
    ∃ (X A B : Finset V),
      Disjoint X A ∧ Disjoint X B ∧ Disjoint A B ∧
      (∀ v : V, v ∈ X ∨ v ∈ A ∨ v ∈ B) ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ P.graph.Adj u v) ∧
      A.card ≤ 19 * Fintype.card V / 20 ∧
      B.card ≤ 19 * Fintype.card V / 20 ∧
      (X.card : ℝ) ≤ 21000 * (tau : ℝ) * Real.sqrt (Fintype.card V) := by
  classical
  set n := Fintype.card V
  obtain ⟨c, L, hLpos, hQ0_card, hQ1_card⟩ := exists_balanced_square P hn
  set K : ℕ := Nat.sqrt n
  have hK4 : 4 ≤ K := by
    have : 4 ^ 2 ≤ n := by omega
    exact Nat.le_sqrt.mpr (by omega)
  have hKpos : 0 < K := by omega
  have hK2_le : K * K ≤ n := Nat.sqrt_le n
  have hK_gt : Real.sqrt n < (K : ℝ) + 1 := by
    have h1 : n < (K + 1) * (K + 1) := Nat.lt_succ_sqrt n
    have h2 : (n : ℝ) < ((K : ℝ) + 1) ^ 2 := by
      have : (n : ℝ) < ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; nlinarith
    have h3 : 0 ≤ (K : ℝ) + 1 := by positivity
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hK_half : Real.sqrt n / 2 ≤ (K : ℝ) := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
    linarith
  let Δ : ℝ := L / (2 * ((K + 1 : ℕ) : ℝ))
  have hΔpos : 0 < Δ := by positivity
  let rad : Fin K → ℝ := fun j ↦ L / 2 + ((j.1 + 1 : ℕ) : ℝ) * Δ
  have hrad_lo : ∀ j : Fin K, L / 2 ≤ rad j := fun j ↦ by
    simp only [rad]; linarith [mul_nonneg (Nat.cast_nonneg (j.1 + 1)) hΔpos.le]
  have hrad_hi : ∀ j : Fin K, rad j ≤ L := fun j ↦ by
    simp only [rad, Δ]
    have hj : ((j.1 + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt j.2)
    have hposK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have h1 : ((j.1 + 1 : ℕ) : ℝ) * (L / (2 * ((K + 1 : ℕ) : ℝ))) ≤ L / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  let cutE : Fin K → Finset (Sym2 V) := fun j ↦
    P.graph.edgeFinset.filter fun e ↦ isCrossRad P c (rad j) e
  have hneQ0 : (Finset.univ.filter fun v ↦ linfDist (P.pos v) c ≤ L / 2).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hneQ0
  have hv₀L : linfDist (P.pos v₀) c ≤ L := le_trans (Finset.mem_filter.mp hv₀).2 (by linarith)
  have htotal : (∑ j : Fin K, ((cutE j).card : ℝ)) ≤ 10400 * (tau : ℝ) * (n : ℝ) :=
    sum_crossings_le P hlanky c hLpos v₀ hv₀L hK4 hK2_le cutE fun j e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨hedge, hcr⟩
      exact ⟨SimpleGraph.mem_edgeFinset.mp hedge, hcr⟩
  -- Pigeonhole over `j : Fin K`
  have hex_j : ∃ j : Fin K, ((cutE j).card : ℝ) ≤ 10400 * (tau : ℝ) * (n : ℝ) / (K : ℝ) := by
    by_contra hall
    push Not at hall
    have hgt : 10400 * (tau : ℝ) * (n : ℝ) < ∑ j : Fin K, ((cutE j).card : ℝ) := by
      calc 10400 * (tau : ℝ) * (n : ℝ)
          = ∑ _j : Fin K, (10400 * (tau : ℝ) * (n : ℝ) / (K : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ (show (K : ℝ) ≠ 0 by positivity)]
        _ < ∑ j : Fin K, ((cutE j).card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hKpos⟩⟩)
              fun j _ ↦ hall j
    linarith only [hgt, htotal]
  obtain ⟨j₀, hj₀⟩ := hex_j
  let inside : Finset V := Finset.univ.filter fun v ↦ linfDist (P.pos v) c ≤ rad j₀
  let X : Finset V := inside.filter fun u ↦ ∃ v : V, P.graph.Adj u v ∧ v ∉ inside
  let A : Finset V := inside \ X
  let B : Finset V := Finset.univ \ inside
  refine ⟨X, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_sdiff
  · exact Disjoint.mono_left (Finset.filter_subset _ _) Finset.disjoint_sdiff
  · exact Disjoint.mono_left Finset.sdiff_subset Finset.disjoint_sdiff
  · intro v
    by_cases hv : v ∈ inside
    · by_cases hvX : v ∈ X
      · exact Or.inl hvX
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hv, hvX⟩))
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
  · intro u hu v hv hadj
    have hu_in : u ∈ inside := (Finset.mem_sdiff.mp hu).1
    have hu_notX : u ∉ X := (Finset.mem_sdiff.mp hu).2
    have hv_out : v ∉ inside := (Finset.mem_sdiff.mp hv).2
    exact hu_notX (Finset.mem_filter.mpr ⟨hu_in, v, hadj, hv_out⟩)
  · have hA_sub : A ⊆ Finset.univ.filter fun v ↦ linfDist (P.pos v) c ≤ L := fun v hv ↦ by
      have hv_in := (Finset.mem_sdiff.mp hv).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans (Finset.mem_filter.mp hv_in).2 (hrad_hi j₀)⟩
    have hA_le := le_trans (Finset.card_le_card hA_sub) hQ1_card
    omega
  · have hQ0_sub : (Finset.univ.filter fun v ↦ linfDist (P.pos v) c ≤ L / 2) ⊆ inside :=
      fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans (Finset.mem_filter.mp hv).2 (hrad_lo j₀)⟩
    have hin_ge : n / 10 ≤ inside.card := le_trans hQ0_card (Finset.card_le_card hQ0_sub)
    have hB_card : B.card = n - inside.card := by
      simp [B, Finset.card_sdiff, Finset.card_univ, n]
    omega
  · -- Each `u ∈ X` is an endpoint of a distinct cut edge in `cutE j₀`
    have hX_le : X.card ≤ (cutE j₀).card := by
      let f : V → Sym2 V := fun u ↦
        if h : ∃ v : V, P.graph.Adj u v ∧ v ∉ inside then s(u, Classical.choose h) else s(u, u)
      have hf_mem : ∀ u ∈ X, f u ∈ cutE j₀ := by
        intro u hu
        have hu_in := (Finset.mem_filter.mp hu).1
        have hex : ∃ v : V, P.graph.Adj u v ∧ v ∉ inside := (Finset.mem_filter.mp hu).2
        set v := Classical.choose hex
        have hv_spec : P.graph.Adj u v ∧ v ∉ inside := Classical.choose_spec hex
        simp only [f, hex, ↓reduceDIte, cutE, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨hv_spec.1, Or.inl ⟨(Finset.mem_filter.mp hu_in).2, ?_⟩⟩
        have hnot : ¬ linfDist (P.pos v) c ≤ rad j₀ := fun hle ↦
          hv_spec.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        exact lt_of_not_ge hnot
      have hf_inj : Set.InjOn f (X : Set V) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have h1_in := (Finset.mem_filter.mp hu₁).1
        have h2_in := (Finset.mem_filter.mp hu₂).1
        have hex1 : ∃ v : V, P.graph.Adj u₁ v ∧ v ∉ inside := (Finset.mem_filter.mp hu₁).2
        have hex2 : ∃ v : V, P.graph.Adj u₂ v ∧ v ∉ inside := (Finset.mem_filter.mp hu₂).2
        simp only [f, hex1, hex2, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h1, _⟩
        · exact h
        · exfalso
          exact (Classical.choose_spec hex2).2 (h1 ▸ h1_in)
      calc X.card = (X.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ (cutE j₀).card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
    have hX_R : (X.card : ℝ) ≤ 10400 * (tau : ℝ) * (n : ℝ) / (K : ℝ) :=
      le_trans (by exact_mod_cast hX_le) hj₀
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have hdiv_le : (n : ℝ) / (K : ℝ) ≤ 2 * Real.sqrt n := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      nlinarith
    calc (X.card : ℝ)
        ≤ 10400 * (tau : ℝ) * ((n : ℝ) / (K : ℝ)) := by rwa [← mul_div_assoc]
      _ ≤ 10400 * (tau : ℝ) * (2 * Real.sqrt n) := by gcongr
      _ ≤ 21000 * (tau : ℝ) * Real.sqrt n := by
          have hnn : 0 ≤ (tau : ℝ) * Real.sqrt n := by positivity
          linarith

/-- **Balanced separator theorem for `τ`-lanky graphs (`main.tex:333-335`, Le–Than)**:
Every `τ`-lanky geometric graph on `n ≥ 2` distinctly embedded vertices admits a `2/3`-balanced
separator (`SimpleGraph.IsBalancedSeparator`) of size at most `168000 * τ * √n`. -/
theorem exists_balanced_separator_of_isLanky {V : Type*} [Fintype V]
    (P : GeometricGraph V) {tau : ℕ} (hlanky : P.IsLanky tau)
    (hn : 2 ≤ Fintype.card V) :
    ∃ S : Finset V,
      IsBalancedSeparator P.graph (S : Set V) ∧
      (S.card : ℝ) ≤ 168000 * (tau : ℝ) * Real.sqrt (Fintype.card V) := by
  classical
  set n := Fintype.card V
  by_cases htau0 : tau = 0
  · subst htau0
    refine ⟨∅, ?_, by simp⟩
    rw [isBalancedSeparator_iff_fintypeCard]
    intro C
    have hcard1 : (Subtype.val '' C.supp).ncard ≤ 1 := by
      refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr ?_
      rintro x y ⟨⟨a, ha⟩, haC, rfl⟩ ⟨⟨b, hb⟩, hbC, rfl⟩
      have hreach : (P.graph.induce ((∅ : Finset V) : Set V)ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
        SimpleGraph.ConnectedComponent.exact (haC.trans hbC.symm)
      obtain ⟨w⟩ := hreach
      cases w with
      | nil => rfl
      | cons hadj _ =>
        have hdeg0 : P.graph.degree a = 0 :=
          Nat.eq_zero_of_le_zero (degree_le_of_isLanky P hlanky a)
        have hadj' : P.graph.Adj a _ := hadj
        have hpos : 0 < P.graph.degree a := by
          rw [← P.graph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨_, by simpa using hadj'⟩
        omega
    have h1R : ((Subtype.val '' C.supp).ncard : ℝ) ≤ 1 := by exact_mod_cast hcard1
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · have htau1 : (1 : ℝ) ≤ (tau : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero htau0
    by_cases hsmall : n < 30
    · refine ⟨Finset.univ, by simpa using isBalancedSeparator_univ P.graph, ?_⟩
      rw [Finset.card_univ]
      have hsqrt_ge : 1 ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hn30 : (n : ℝ) ≤ 30 := by exact_mod_cast hsmall.le
      nlinarith
    · push Not at hsmall
      -- Iteratively shrink any heavy component (> 2n/3) by factor 19/20; at most 8 rounds!
      have hiter : ∀ k : ℕ, ∃ S : Finset V,
          (S.card : ℝ) ≤ (k : ℝ) * (21000 * (tau : ℝ) * Real.sqrt n) ∧
          ∀ C : (P.graph.induce (S : Set V)ᶜ).ConnectedComponent,
            ((Subtype.val '' C.supp).ncard : ℝ) ≤
              max (2 * (n : ℝ) / 3) ((19 / 20 : ℝ) ^ k * (n : ℝ)) := by
        intro k
        induction k with
        | zero =>
          refine ⟨∅, by simp, fun C ↦ ?_⟩
          have hle : (Subtype.val '' C.supp).ncard ≤ n := by
            calc (Subtype.val '' C.supp).ncard ≤ (Set.univ : Set V).ncard :=
                  Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
              _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
          have hleR : ((Subtype.val '' C.supp).ncard : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
          simpa using le_trans hleR (le_max_right _ _)
        | succ k ih =>
          obtain ⟨S, hScard, hScomp⟩ := ih
          by_cases hbal : IsBalancedSeparator P.graph (S : Set V)
          · refine ⟨S, ?_, fun C ↦ ?_⟩
            · have hnn : 0 ≤ 21000 * (tau : ℝ) * Real.sqrt n := by positivity
              push_cast; nlinarith
            · exact le_trans ((isBalancedSeparator_iff_fintypeCard _ _).mp hbal C)
                (le_max_left _ _)
          · rw [isBalancedSeparator_iff_fintypeCard] at hbal
            push Not at hbal
            obtain ⟨C₀, hC₀_gt⟩ := hbal
            set U : Set V := Subtype.val '' C₀.supp
            have hU_gt : 2 * (n : ℝ) / 3 < (U.ncard : ℝ) := hC₀_gt
            have hU_card20 : 20 ≤ Fintype.card U := by
              have hcard_eq : Fintype.card U = U.ncard := by
                rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
              have : (20 : ℝ) ≤ (U.ncard : ℝ) := by
                have hn30 : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall
                linarith
              have : 20 ≤ U.ncard := by exact_mod_cast this
              omega
            have hU_le : (U.ncard : ℝ) ≤ (19 / 20 : ℝ) ^ k * (n : ℝ) := by
              have hle := hScomp C₀
              rcases le_max_iff.mp hle with h | h
              · linarith
              · exact h
            have hU_le_n : Fintype.card U ≤ n := by
              have hcard_eq : Fintype.card U = U.ncard := by
                rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
              rw [hcard_eq]
              calc U.ncard ≤ (Set.univ : Set V).ncard :=
                    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
                _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
            obtain ⟨Xsub, Asub, Bsub, _, _, hAB_disj, hcov, hno_edge, hAcard, hBcard, hXcard⟩ :=
              exists_small_split_of_isLanky (P.induce U) (isLanky_induce P hlanky U) hU_card20
            let X : Finset V := Xsub.image Subtype.val
            refine ⟨S ∪ X, ?_, ?_⟩
            · have hXle : (X.card : ℝ) ≤ 21000 * (tau : ℝ) * Real.sqrt n := by
                have h1 : X.card ≤ Xsub.card := Finset.card_image_le
                have h2 : Real.sqrt (Fintype.card U) ≤ Real.sqrt n :=
                  Real.sqrt_le_sqrt (by exact_mod_cast hU_le_n)
                have h1R : (X.card : ℝ) ≤ (Xsub.card : ℝ) := by exact_mod_cast h1
                nlinarith [Nat.cast_nonneg (α := ℝ) tau]
              have hu_le : ((S ∪ X).card : ℝ) ≤ (S.card : ℝ) + (X.card : ℝ) := by
                exact_mod_cast Finset.card_union_le S X
              push_cast; linarith
            · intro C'
              obtain ⟨⟨v', hv'⟩, hv'C⟩ := C'.nonempty_supp
              have hv'_notS : v' ∉ (S : Set V) := fun h ↦
                hv' (Finset.mem_coe.mpr (Finset.mem_union_left X (Finset.mem_coe.mp h)))
              -- C' maps into a single component `C_old` of `G - S`
              let C_old : (P.graph.induce (S : Set V)ᶜ).ConnectedComponent :=
                (P.graph.induce (S : Set V)ᶜ).connectedComponentMk ⟨v', hv'_notS⟩
              have hsub_old : Subtype.val '' C'.supp ⊆ Subtype.val '' C_old.supp := by
                rintro w ⟨⟨w, hw⟩, hwC', rfl⟩
                have hw_notS : w ∉ (S : Set V) := fun h ↦
                  hw (Finset.mem_coe.mpr (Finset.mem_union_left X (Finset.mem_coe.mp h)))
                refine ⟨⟨w, hw_notS⟩, ?_, rfl⟩
                have hreach : (P.graph.induce (S ∪ X : Finset V)ᶜ).Reachable ⟨w, hw⟩ ⟨v', hv'⟩ :=
                  SimpleGraph.ConnectedComponent.exact (hwC'.trans hv'C.symm)
                obtain ⟨walk⟩ := hreach
                have hreach_old :
                    (P.graph.induce (S : Set V)ᶜ).Reachable ⟨w, hw_notS⟩ ⟨v', hv'_notS⟩ := by
                  let φ : P.graph.induce (S ∪ X : Finset V)ᶜ →g P.graph.induce (S : Set V)ᶜ :=
                    ⟨fun z ↦ ⟨z.1, fun h ↦ z.2 (Finset.mem_coe.mpr
                      (Finset.mem_union_left X (Finset.mem_coe.mp h)))⟩, fun h ↦ h⟩
                  exact ⟨walk.map φ⟩
                exact SimpleGraph.ConnectedComponent.sound hreach_old
              by_cases hCeq : C_old = C₀
              · -- `C'` lies inside `U \ X`, hence wholly inside `Asub` or wholly inside `Bsub`
                have hv'_U : v' ∈ U := by
                  change v' ∈ Subtype.val '' C₀.supp
                  rw [← hCeq]
                  exact ⟨⟨v', hv'_notS⟩, rfl, rfl⟩
                have hv'_notX : (⟨v', hv'_U⟩ : U) ∉ Xsub := fun h ↦
                  hv' (Finset.mem_coe.mpr (Finset.mem_union_right S
                    (Finset.mem_image.mpr ⟨⟨v', hv'_U⟩, h, rfl⟩)))
                have hsame_side : ∀ (w : V) (hw : w ∈ Subtype.val '' C'.supp),
                    ∃ hwU : w ∈ U,
                      ((⟨v', hv'_U⟩ : U) ∈ Asub → (⟨w, hwU⟩ : U) ∈ Asub) ∧
                      ((⟨v', hv'_U⟩ : U) ∈ Bsub → (⟨w, hwU⟩ : U) ∈ Bsub) := by
                  rintro w ⟨⟨w, hw⟩, hwC', rfl⟩
                  have hwU : w ∈ U := by
                    change w ∈ Subtype.val '' C₀.supp
                    rw [← hCeq]
                    exact hsub_old ⟨⟨w, hw⟩, hwC', rfl⟩
                  refine ⟨hwU, ?_⟩
                  have hreach : (P.graph.induce (S ∪ X : Finset V)ᶜ).Reachable ⟨v', hv'⟩ ⟨w, hw⟩ :=
                    SimpleGraph.ConnectedComponent.exact (hv'C.trans hwC'.symm)
                  obtain ⟨walk⟩ := hreach
                  -- Induct along `walk` staying inside `U \ X`
                  have hwalk_U : ∀ (z : (((S ∪ X : Finset V) : Set V)ᶜ : Set V)),
                      (P.graph.induce (S ∪ X : Finset V)ᶜ).Reachable ⟨v', hv'⟩ z → z.1 ∈ U := by
                    intro z hz
                    change z.1 ∈ Subtype.val '' C₀.supp
                    rw [← hCeq]
                    have hcz :
                        (P.graph.induce (S ∪ X : Finset V)ᶜ).connectedComponentMk z = C' := by
                      rw [← hv'C]; exact SimpleGraph.ConnectedComponent.sound hz.symm
                    exact hsub_old ⟨z, hcz, rfl⟩
                  suffices hstep : ∀ {a b : (((S ∪ X : Finset V) : Set V)ᶜ : Set V)}
                      (p : (P.graph.induce (S ∪ X : Finset V)ᶜ).Walk a b)
                      (ha : a.1 ∈ U) (hb : b.1 ∈ U)
                      (hall : ∀ z ∈ p.support, z.1 ∈ U),
                      ((⟨a.1, ha⟩ : U) ∈ Asub → (⟨b.1, hb⟩ : U) ∈ Asub) ∧
                      ((⟨a.1, ha⟩ : U) ∈ Bsub → (⟨b.1, hb⟩ : U) ∈ Bsub) by
                    exact hstep walk hv'_U hwU fun z hz ↦
                      hwalk_U z ⟨walk.takeUntil z hz⟩
                  intro a b p
                  induction p with
                  | nil => intro ha hb _; exact ⟨id, id⟩
                  | @cons x y z hxy p' ih =>
                    intro hx hz hall
                    have hy : y.1 ∈ U := hall y (by simp)
                    have hy_notX : (⟨y.1, hy⟩ : U) ∉ Xsub := fun h ↦
                      y.2 (Finset.mem_coe.mpr (Finset.mem_union_right S
                        (Finset.mem_image.mpr ⟨⟨y.1, hy⟩, h, rfl⟩)))
                    have hih := ih hy hz fun q hq ↦ hall q (by simp [hq])
                    have hadjU : (P.induce U).graph.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hxy
                    constructor
                    · intro hxA
                      rcases hcov ⟨y.1, hy⟩ with hyX | hyA | hyB
                      · exact absurd hyX hy_notX
                      · exact hih.1 hyA
                      · exact absurd hadjU (hno_edge _ hxA _ hyB)
                    · intro hxB
                      rcases hcov ⟨y.1, hy⟩ with hyX | hyA | hyB
                      · exact absurd hyX hy_notX
                      · exact absurd hadjU.symm (hno_edge _ hyA _ hxB)
                      · exact hih.2 hyB
                have hU_card_eq : Fintype.card U = U.ncard := by
                  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
                have hbound_card : (Subtype.val '' C'.supp).ncard ≤ 19 * U.ncard / 20 := by
                  rcases hcov ⟨v', hv'_U⟩ with hvX | hvA | hvB
                  · exact absurd hvX hv'_notX
                  · have hsubA : Subtype.val '' C'.supp ⊆ Subtype.val '' (Asub : Set U) := by
                      intro w hw
                      obtain ⟨hwU, hA, _⟩ := hsame_side w hw
                      exact ⟨⟨w, hwU⟩, hA hvA, rfl⟩
                    calc (Subtype.val '' C'.supp).ncard
                        ≤ (Subtype.val '' (Asub : Set U)).ncard :=
                          Set.ncard_le_ncard hsubA (Set.toFinite _)
                      _ = Asub.card := by
                          rw [Set.ncard_image_of_injective _ Subtype.val_injective,
                            Set.ncard_coe_finset]
                      _ ≤ 19 * U.ncard / 20 := by rwa [hU_card_eq] at hAcard
                  · have hsubB : Subtype.val '' C'.supp ⊆ Subtype.val '' (Bsub : Set U) := by
                      intro w hw
                      obtain ⟨hwU, _, hB⟩ := hsame_side w hw
                      exact ⟨⟨w, hwU⟩, hB hvB, rfl⟩
                    calc (Subtype.val '' C'.supp).ncard
                        ≤ (Subtype.val '' (Bsub : Set U)).ncard :=
                          Set.ncard_le_ncard hsubB (Set.toFinite _)
                      _ = Bsub.card := by
                          rw [Set.ncard_image_of_injective _ Subtype.val_injective,
                            Set.ncard_coe_finset]
                      _ ≤ 19 * U.ncard / 20 := by rwa [hU_card_eq] at hBcard
                have hboundR : ((Subtype.val '' C'.supp).ncard : ℝ) ≤
                    (19 / 20 : ℝ) * (U.ncard : ℝ) := by
                  have h1 : 20 * (19 * U.ncard / 20) ≤ 19 * U.ncard := Nat.mul_div_le _ _
                  have h2 : 20 * (Subtype.val '' C'.supp).ncard ≤ 19 * U.ncard := by omega
                  have h3 : (20 : ℝ) * ((Subtype.val '' C'.supp).ncard : ℝ) ≤
                      19 * (U.ncard : ℝ) := by exact_mod_cast h2
                  linarith
                refine le_trans ?_ (le_max_right _ _)
                calc ((Subtype.val '' C'.supp).ncard : ℝ)
                    ≤ (19 / 20 : ℝ) * (U.ncard : ℝ) := hboundR
                  _ ≤ (19 / 20 : ℝ) * ((19 / 20 : ℝ) ^ k * (n : ℝ)) := by gcongr
                  _ = (19 / 20 : ℝ) ^ (k + 1) * (n : ℝ) := by rw [pow_succ']; ring
              · -- `C_old ≠ C₀`: disjoint from `C₀`, so `|C_old| ≤ n - |C₀| < n / 3 ≤ 2n / 3`!
                have hdisj : Disjoint (Subtype.val '' C_old.supp) U := by
                  rw [Set.disjoint_left]
                  rintro w ⟨⟨w, hw1⟩, hw1C, rfl⟩ ⟨⟨w', hw2⟩, hw2C, hww⟩
                  have heq : (⟨w, hw1⟩ : ((S : Set V)ᶜ : Set V)) = ⟨w', hw2⟩ := Subtype.ext hww.symm
                  rw [heq] at hw1C
                  exact hCeq (hw1C.symm.trans hw2C)
                have hsum_le : (Subtype.val '' C_old.supp).ncard + U.ncard ≤ n := by
                  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
                  calc ((Subtype.val '' C_old.supp) ∪ U).ncard ≤ (Set.univ : Set V).ncard :=
                        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
                    _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
                have hC'_le : (Subtype.val '' C'.supp).ncard ≤ (Subtype.val '' C_old.supp).ncard :=
                  Set.ncard_le_ncard hsub_old (Set.toFinite _)
                have hsumR : ((Subtype.val '' C_old.supp).ncard : ℝ) + (U.ncard : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast hsum_le
                have hC'R : ((Subtype.val '' C'.supp).ncard : ℝ) ≤
                    ((Subtype.val '' C_old.supp).ncard : ℝ) := by exact_mod_cast hC'_le
                refine le_trans ?_ (le_max_left _ _)
                linarith
      obtain ⟨S, hScard, hScomp⟩ := hiter 8
      refine ⟨S, ?_, by push_cast at hScard; linarith⟩
      rw [isBalancedSeparator_iff_fintypeCard]
      intro C
      have hpow : (19 / 20 : ℝ) ^ 8 ≤ 2 / 3 := by norm_num
      have hle := hScomp C
      change ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (n : ℝ) / 3
      rcases le_max_iff.mp hle with h | h
      · exact h
      · have h23 : (19 / 20 : ℝ) ^ 8 * (n : ℝ) ≤ 2 * (n : ℝ) / 3 := by
          calc (19 / 20 : ℝ) ^ 8 * (n : ℝ)
              ≤ (2 / 3 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg n)
            _ = 2 * (n : ℝ) / 3 := by ring
        exact le_trans h h23

/-- Two-part balanced partition derived from any `2/3`-balanced separator `S`: splits `V \ S` into
disjoint `A` and `B` with no edges between `A` and `B` and `|A|, |B| ≤ 2 * |V| / 3`. -/
theorem exists_balanced_partition_of_separator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (hbal : IsBalancedSeparator G (S : Set V)) :
    ∃ A B : Finset V,
      Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧
      S ∪ A ∪ B = Finset.univ ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
      (A.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 ∧
      (B.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 := by
  classical
  set n := Fintype.card V
  let compSet : (G.induce (S : Set V)ᶜ).ConnectedComponent → Finset V := fun C ↦
    Finset.univ.filter fun v ↦
      ∃ hv : v ∉ (S : Set V), (⟨v, hv⟩ : ((S : Set V)ᶜ : Set V)) ∈ C.supp
  have hcomp_card : ∀ C, ((compSet C).card : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    intro C
    have heq : (compSet C : Set V) = Subtype.val '' C.supp := by
      ext v
      simp only [Finset.mem_coe, compSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_image, Subtype.exists, Set.mem_compl_iff]
      constructor
      · rintro ⟨h, hc⟩; exact ⟨v, h, hc, rfl⟩
      · rintro ⟨a, h, hc, rfl⟩; exact ⟨h, hc⟩
    rw [← Set.ncard_coe_finset, heq]
    exact (isBalancedSeparator_iff_fintypeCard G (S : Set V)).mp hbal C
  have hcomp_disj_S : ∀ C, Disjoint S (compSet C) := fun C ↦
    Finset.disjoint_left.mpr fun v hvS hvC ↦ by
      obtain ⟨hvnot, _⟩ := (Finset.mem_filter.mp hvC).2
      exact hvnot hvS
  have hcomp_no_edge : ∀ {C₁ C₂}, C₁ ≠ C₂ → ∀ u ∈ compSet C₁, ∀ v ∈ compSet C₂, ¬ G.Adj u v := by
    intro C₁ C₂ hne u hu v hv hadj
    obtain ⟨huS, huC⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvS, hvC⟩ := (Finset.mem_filter.mp hv).2
    have hreach : (G.induce (S : Set V)ᶜ).Reachable ⟨u, huS⟩ ⟨v, hvS⟩ :=
      SimpleGraph.Adj.reachable hadj
    exact hne (huC.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans hvC))
  have hcomp_pw_disj : ∀ {C₁ C₂}, C₁ ≠ C₂ → Disjoint (compSet C₁) (compSet C₂) := by
    intro C₁ C₂ hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    obtain ⟨hvS, hvC1⟩ := (Finset.mem_filter.mp hv1).2
    obtain ⟨_, hvC2⟩ := (Finset.mem_filter.mp hv2).2
    exact hne (hvC1.symm.trans hvC2)
  have hcomp_cover : ∀ v ∉ S, ∃ C, v ∈ compSet C := fun v hv ↦
    ⟨(G.induce (S : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, rfl⟩⟩
  by_cases hbig : ∃ C : (G.induce (S : Set V)ᶜ).ConnectedComponent,
      (n : ℝ) / 3 < ((compSet C).card : ℝ)
  · obtain ⟨C₀, hC₀_gt⟩ := hbig
    let A := compSet C₀
    let B := (Finset.univ \ S) \ A
    refine ⟨A, B, hcomp_disj_S C₀, ?_, ?_, ?_, ?_, hcomp_card C₀, ?_⟩
    · exact Disjoint.mono_right Finset.sdiff_subset Finset.disjoint_sdiff
    · exact Finset.disjoint_sdiff
    · ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, B, Finset.mem_sdiff]
      by_cases hvS : v ∈ S
      · exact Or.inl (Or.inl hvS)
      · by_cases hvA : v ∈ A
        · exact Or.inl (Or.inr hvA)
        · exact Or.inr ⟨⟨trivial, hvS⟩, hvA⟩
    · intro u hu v hv hadj
      have hv_notS : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
      have hv_notA : v ∉ compSet C₀ := (Finset.mem_sdiff.mp hv).2
      obtain ⟨C₁, hvC₁⟩ := hcomp_cover v hv_notS
      have hne : C₀ ≠ C₁ := fun h ↦ hv_notA (h ▸ hvC₁)
      exact hcomp_no_edge hne u hu v hvC₁ hadj
    · have hdisjAB : Disjoint A B := Finset.disjoint_sdiff
      have hsum : A.card + B.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisjAB]
        exact Finset.card_le_univ _
      have hsumR : (A.card : ℝ) + (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsum
      linarith
  · push Not at hbig
    -- Every component has size `≤ n / 3`; greedily pack components into two bins `A, B`
    have : Fintype (G.induce (S : Set V)ᶜ).ConnectedComponent :=
      Fintype.ofFinite _
    have hpack : ∀ L : Finset (G.induce (S : Set V)ᶜ).ConnectedComponent,
        ∃ P₁ P₂ : Finset (G.induce (S : Set V)ᶜ).ConnectedComponent,
          Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = L ∧
          ((P₁.biUnion compSet).card : ℝ) ≤ 2 * (n : ℝ) / 3 ∧
          ((P₂.biUnion compSet).card : ℝ) ≤ 2 * (n : ℝ) / 3 := by
      intro L
      induction L using Finset.induction_on with
      | empty =>
        refine ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, ?_, ?_⟩
        · simp only [Finset.biUnion_empty, Finset.card_empty, CharP.cast_eq_zero]; positivity
        · simp only [Finset.biUnion_empty, Finset.card_empty, CharP.cast_eq_zero]; positivity
      | @insert C L' hCL' ih =>
        obtain ⟨P₁, P₂, hdisj, hunion, h1le, h2le⟩ := ih
        have hC_not1 : C ∉ P₁ := fun h ↦ hCL' (hunion ▸ Finset.mem_union_left P₂ h)
        have hC_not2 : C ∉ P₂ := fun h ↦ hCL' (hunion ▸ Finset.mem_union_right P₁ h)
        have hdisj_all : Disjoint (P₁.biUnion compSet) (P₂.biUnion compSet) ∧
            Disjoint (compSet C) (P₁.biUnion compSet) ∧
            Disjoint (compSet C) (P₂.biUnion compSet) := by
          refine ⟨Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_,
            Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_,
            Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_⟩
          · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv1
            obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv2
            exact Finset.disjoint_left.mp
              (hcomp_pw_disj fun h ↦ by subst h; exact Finset.disjoint_left.mp hdisj ha hb) hva hvb
          · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv2
            exact Finset.disjoint_left.mp
              (hcomp_pw_disj fun h ↦ by subst h; exact hC_not1 ha) hv1 hva
          · obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv2
            exact Finset.disjoint_left.mp
              (hcomp_pw_disj fun h ↦ by subst h; exact hC_not2 hb) hv1 hvb
        have hsum3 : ((compSet C).card : ℝ) + ((P₁.biUnion compSet).card : ℝ) +
            ((P₂.biUnion compSet).card : ℝ) ≤ (n : ℝ) := by
          have h1 : (compSet C).card + (P₁.biUnion compSet).card + (P₂.biUnion compSet).card =
              (compSet C ∪ (P₁.biUnion compSet ∪ P₂.biUnion compSet)).card := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
                ⟨hdisj_all.2.1, hdisj_all.2.2⟩),
              Finset.card_union_of_disjoint hdisj_all.1, add_assoc]
          have h2 : (compSet C ∪ (P₁.biUnion compSet ∪ P₂.biUnion compSet)).card ≤ n :=
            Finset.card_le_univ _
          exact_mod_cast (h1 ▸ h2)
        have hCle : ((compSet C).card : ℝ) ≤ (n : ℝ) / 3 := hbig C
        by_cases hcmp : (P₁.biUnion compSet).card ≤ (P₂.biUnion compSet).card
        · refine ⟨insert C P₁, P₂, Finset.disjoint_insert_left.mpr ⟨hC_not2, hdisj⟩,
            by rw [Finset.insert_union, hunion], ?_, h2le⟩
          rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj_all.2.1, Nat.cast_add]
          have hcmpR : ((P₁.biUnion compSet).card : ℝ) ≤ ((P₂.biUnion compSet).card : ℝ) := by
            exact_mod_cast hcmp
          linarith
        · refine ⟨P₁, insert C P₂, Finset.disjoint_insert_right.mpr ⟨hC_not1, hdisj⟩,
            by rw [Finset.union_insert, hunion], h1le, ?_⟩
          rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj_all.2.2, Nat.cast_add]
          have hcmpR : ((P₂.biUnion compSet).card : ℝ) ≤ ((P₁.biUnion compSet).card : ℝ) := by
            exact_mod_cast (le_of_not_ge hcmp)
          linarith
    obtain ⟨P₁, P₂, hdisjP, hunionP, hA_le, hB_le⟩ := hpack Finset.univ
    refine ⟨P₁.biUnion compSet, P₂.biUnion compSet,
      Finset.disjoint_left.mpr fun v hvS hv1 ↦ by
        obtain ⟨C, -, hvC⟩ := Finset.mem_biUnion.mp hv1
        exact Finset.disjoint_left.mp (hcomp_disj_S C) hvS hvC,
      Finset.disjoint_left.mpr fun v hvS hv2 ↦ by
        obtain ⟨C, -, hvC⟩ := Finset.mem_biUnion.mp hv2
        exact Finset.disjoint_left.mp (hcomp_disj_S C) hvS hvC,
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
        obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv1
        obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv2
        exact Finset.disjoint_left.mp
          (hcomp_pw_disj fun h ↦ by subst h; exact Finset.disjoint_left.mp hdisjP ha hb) hva hvb,
      ?_, ?_, hA_le, hB_le⟩
    · ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_biUnion]
      by_cases hvS : v ∈ S
      · exact Or.inl (Or.inl hvS)
      · obtain ⟨C, hvC⟩ := hcomp_cover v hvS
        have hCmem : C ∈ P₁ ∪ P₂ := by rw [hunionP]; exact Finset.mem_univ C
        rcases Finset.mem_union.mp hCmem with h1 | h2
        · exact Or.inl (Or.inr ⟨C, h1, hvC⟩)
        · exact Or.inr ⟨C, h2, hvC⟩
    · intro u hu v hv hadj
      obtain ⟨C₁, hC₁, huC₁⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨C₂, hC₂, hvC₂⟩ := Finset.mem_biUnion.mp hv
      have hne : C₁ ≠ C₂ := fun h ↦ Finset.disjoint_left.mp hdisjP hC₁ (h ▸ hC₂)
      exact hcomp_no_edge hne u huC₁ v hvC₂ hadj

/-- Full balanced partition theorem for `τ`-lanky graphs (`main.tex:333-335`, Le–Than):
for any `τ`-lanky graph on `n ≥ 2` distinctly embedded vertices, there exist disjoint `S, A, B`
covering `V` with no edges between `A` and `B`, `|A|, |B| ≤ 2n / 3`, and
`|S| ≤ 168000 * τ * √n`. -/
theorem exists_balanced_partition_of_isLanky {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) {tau : ℕ} (hlanky : P.IsLanky tau)
    (hn : 2 ≤ Fintype.card V) :
    ∃ S A B : Finset V,
      Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧
      S ∪ A ∪ B = Finset.univ ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ P.graph.Adj u v) ∧
      (A.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 ∧
      (B.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 ∧
      (S.card : ℝ) ≤ 168000 * (tau : ℝ) * Real.sqrt (Fintype.card V) := by
  obtain ⟨S, hbal, hScard⟩ := exists_balanced_separator_of_isLanky P hlanky hn
  obtain ⟨A, B, hSA, hSB, hAB, hcov, hno, hA, hB⟩ :=
    exists_balanced_partition_of_separator P.graph S hbal
  exact ⟨S, A, B, hSA, hSB, hAB, hcov, hno, hA, hB, hScard⟩

end Papers.arxiv_2407_19304
