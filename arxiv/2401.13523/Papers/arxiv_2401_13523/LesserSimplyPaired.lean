module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristen Mazur, Angelica M. Osorno,
   Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, Valentina Zapata Castro, "Uniquely
   compatible transfer systems for cyclic groups of order $p^rq^s$", arXiv:2401.13523,
   https://arxiv.org/abs/2401.13523v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13523.ComponentShapes
public import Papers.arxiv_2401_13523.SmallestCompatible

import Mathlib.Data.Fintype.Prod

/-!
# Classification of Lesser Simply Paired $C_{p^r q^s}$-Transfer Systems

Complete classification of lesser simply paired transfer systems on cyclic groups of order
$p^r q^s$ ($p \neq q$ primes) and on $(r + 1) \times (s + 1)$ grids for `arXiv:2401.13523v2`,
together with the second main theorem of the Introduction, diagrammatic grid examples, and
concrete witnesses on `Multiplicative (ZMod 36)`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_13523.grid_not_isLesserSimplyPaired_of_three_le_components`,
  `Papers.arxiv_2401_13523.not_isLesserSimplyPaired_of_three_le_components`,
  `Papers.arxiv_2401_13523.threeCompEx`: transfer systems on $C_{p^r q^s}$ with at least three
  connected components are never lesser simply paired, illustrated on $C_{p^3 q^2}$.
- `Papers.arxiv_2401_13523.grid_not_isLesserSimplyPaired_of_thick_rect`,
  `Papers.arxiv_2401_13523.not_isLesserSimplyPaired_of_thick_rect`,
  `Papers.arxiv_2401_13523.thickRectEx`: two-component transfer systems whose zero component
  is a thick rectangle $H_k$ ($k > 0$) or $V_\ell$ ($\ell > 0$) are not lesser simply paired.
- `Papers.arxiv_2401_13523.grid_not_isLesserSimplyPaired_of_lShape`,
  `Papers.arxiv_2401_13523.not_isLesserSimplyPaired_of_lShape`,
  `Papers.arxiv_2401_13523.lShapedEx`: two-component transfer systems whose zero component is
  an L-shape $L_{(\ell, k)}$ ($\ell < r$, $k < s$) are not lesser simply paired.
- `Papers.arxiv_2401_13523.grid_two_components_isLesserSimplyPaired_iff`,
  `Papers.arxiv_2401_13523.two_components_isLesserSimplyPaired_iff`,
  `Papers.arxiv_2401_13523.twoCompLspEx`: necessary and sufficient conditions for a
  two-component $C_{p^r q^s}$-transfer system to be lesser simply paired ($[(0, 0)]_T = V_0$ or
  $H_0$, equivalently $\{e, C_p, \dots, C_{p^r}\}$ or $\{e, C_q, \dots, C_{q^s}\}$).
- `Papers.arxiv_2401_13523.grid_isLesserSimplyPaired_iff_classification`,
  `Papers.arxiv_2401_13523.isLesserSimplyPaired_iff_classification`,
  `Papers.arxiv_2401_13523.distinct_trivial_pairs_and_only_compatible_iff`,
  `Papers.arxiv_2401_13523.exists_nontrivial_lesserSimplyPaired_zmod36`,
  `Papers.arxiv_2401_13523.exists_two_comp_not_lesserSimplyPaired_zmod36`: full classification
  across all component counts, second main theorem of the Introduction, and concrete witnesses
  on `Multiplicative (ZMod 36)`.

## Source correspondence

- Introduction, second `Theorem*` (`main.tex`, lines 350–352):
  `isLesserSimplyPaired_iff_classification`, `distinct_trivial_pairs_and_only_compatible_iff`.
- Section 4, Theorem  (lines 1558–1573) and Example
   / Figure  (lines 1578–1692):
  `grid_not_isLesserSimplyPaired_of_three_le_components`,
  `not_isLesserSimplyPaired_of_three_le_components`, `threeCompEx`,
  `natCard_component_threeCompEx`, `isGridLexMin_compl_threeCompEx`,
  `smallestCompatible_threeCompEx_ne_top`, `not_isLesserSimplyPaired_threeCompEx`.
- Section 4, Lemma  (lines 1799–1817) and Example
   / Figure  (lines 1824–1923):
  `grid_not_isLesserSimplyPaired_of_thick_rect`, `not_isLesserSimplyPaired_of_thick_rect`,
  `thickRectEx`, `natCard_component_thickRectEx`, `gridZeroComponent_thickRectEx`,
  `not_isLesserSimplyPaired_thickRectEx`.
- Section 4, Lemma  (lines 1930–1942) and Example  /
  Figure  (lines 1945–2043):
  `grid_not_isLesserSimplyPaired_of_lShape`, `not_isLesserSimplyPaired_of_lShape`, `lShapedEx`,
  `natCard_component_lShapedEx`, `gridZeroComponent_lShapedEx`,
  `not_isLesserSimplyPaired_lShapedEx`.
- Section 4, Theorem  (lines 2048–2074) and Example
   / Figure  (lines 2076–2225):
  `grid_two_components_isLesserSimplyPaired_iff`, `two_components_isLesserSimplyPaired_iff`,
  `twoCompLspEx`, `natCard_component_twoCompLspEx`, `gridZeroComponent_twoCompLspEx`,
  `isLesserSimplyPaired_twoCompLspEx`, `eq_top_of_isCompatiblePair_twoCompLspEx_rel`.

## Formalization Notes

- Section 4, Example 4.13  and Figure 11
  (`main.tex`, lines 1824–1923, `arXiv:2401.13523v2`): line 1824
  writes "$C_{p^3 q^3}$-transfer system" for the $3 \times 3$ vertex grid $\{0, 1, 2\}^2$ drawn in
  Figure 11 ($C_{p^2 q^2}$), and the ten non-reflexive black arrows drawn for $T$ in lines
  1875–1886 include $(0, 2) \to (2, 2)$ while omitting its restriction $(0, 1) \to (2, 1)$ along
  $(2, 1)$ (`not_isLatticeTransferSystem_thickRectExRawRel`,
  `not_isTransferSystem_thickRectExRawZMod36`). Adjoining $(0, 1) \to (2, 1)$ yields the valid
  transfer system `thickRectEx` with $[(0, 0)]_T = H_1$ (`not_isLesserSimplyPaired_thickRectEx`).
-/

public section

namespace Papers.arxiv_2401_13523

open AlgebraicTopology

/-! ### 1. Finite Grid Helpers and Three-or-More Components Theorem -/

private lemma natCard_le_two_of_eq_or_eq {α : Type*} [Finite α] (a b : α)
    (h : ∀ x : α, x = a ∨ x = b) : Nat.card α ≤ 2 := by
  classical
  cases nonempty_fintype α
  rw [Nat.card_eq_fintype_card]
  have hsub : (Finset.univ : Finset α) ⊆ {a, b} := fun x _ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h x
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le a {b}) (by simp))

private lemma not_saturatedHull_rel_bot_of_not_mem_gridZeroComponent {r s : ℕ}
    {T : GridTransferSystem r s} {v₀ : Fin (r + 1) × Fin (s + 1)}
    (hv₀ : v₀ ∉ gridZeroComponent T) :
    ¬ T.saturatedHull.rel (⊥ : Fin (r + 1) × Fin (s + 1)) v₀ := fun hhull ↦
  hv₀ ((mem_gridZeroComponent_iff T).mpr
    ((latticeSameComponent_iff_saturatedHull T (0, 0) v₀).mpr
      (LatticeSameComponent.of_rel hhull)))

private def gridRelBool {r s : ℕ}
    (edges : List ((Fin (r + 1) × Fin (s + 1)) × (Fin (r + 1) × Fin (s + 1))))
    (u v : Fin (r + 1) × Fin (s + 1)) : Bool :=
  decide (u = v ∨ (u, v) ∈ edges)

private def mkGridTS {r s : ℕ}
    (edges : List ((Fin (r + 1) × Fin (s + 1)) × (Fin (r + 1) × Fin (s + 1))))
    (hle : ∀ x y : Fin (r + 1) × Fin (s + 1), gridRelBool edges x y = true → x ≤ y)
    (htrans : ∀ x y z : Fin (r + 1) × Fin (s + 1),
      gridRelBool edges x y = true → gridRelBool edges y z = true →
        gridRelBool edges x z = true)
    (hres : ∀ x y z : Fin (r + 1) × Fin (s + 1),
      gridRelBool edges x y = true → gridRelBool edges (x ⊓ z) (y ⊓ z) = true) :
    GridTransferSystem r s :=
  LatticeTransferSystem.mk (fun u v ↦ u = v ∨ (u, v) ∈ edges)
    (fun {x y} h ↦ hle x y (decide_eq_true h)) (fun _ ↦ Or.inl rfl)
    (fun {x y z} hxy hyz ↦
      of_decide_eq_true (htrans x y z (decide_eq_true hxy) (decide_eq_true hyz)))
    (fun {x y} z hxy ↦ of_decide_eq_true (hres x y z (decide_eq_true hxy)))

private lemma mkGridTS_rel_iff {r s : ℕ}
    (edges : List ((Fin (r + 1) × Fin (s + 1)) × (Fin (r + 1) × Fin (s + 1))))
    (hle htrans hres) {u v : Fin (r + 1) × Fin (s + 1)} :
    (mkGridTS edges hle htrans hres).rel u v ↔ u = v ∨ (u, v) ∈ edges :=
  LatticeTransferSystem.mk_rel _ _ _ _ _

private lemma natCard_gridComponent_eq {r s k : ℕ} (T : GridTransferSystem r s)
    (f : Fin (r + 1) × Fin (s + 1) → Fin k)
    (hsurj : ∀ i : Fin k, ∃ u : Fin (r + 1) × Fin (s + 1), f u = i)
    (hiff : ∀ u v : Fin (r + 1) × Fin (s + 1), (∃ w, T.rel w u ∧ T.rel w v) ↔ f u = f v) :
    Nat.card (LatticeComponent T) = k := by
  have hcomp : ∀ u v : Fin (r + 1) × Fin (s + 1), LatticeSameComponent T u v ↔ f u = f v :=
    fun u v ↦ (latticeSameComponent_iff_exists_span T).trans (hiff u v)
  let g : LatticeComponent T → Fin k := LatticeComponent.lift T f fun u v h ↦ (hcomp u v).mp h
  have hinj : Function.Injective g :=
    LatticeComponent.ind T fun u ↦ LatticeComponent.ind T fun v h ↦ by
      simp only [g, LatticeComponent.lift_mk] at h
      exact (latticeComponentMk_eq_iff T).mpr ((hcomp u v).mpr h)
  have hsurj_g : Function.Surjective g := fun i ↦ by
    rcases hsurj i with ⟨u, rfl⟩
    exact ⟨latticeComponentMk T u, by simp only [g, LatticeComponent.lift_mk]⟩
  exact (Nat.card_congr (Equiv.ofBijective g ⟨hinj, hsurj_g⟩)).trans (Nat.card_fin k)

/-- If a $C_{p^r q^s}$-transfer system on the $(r + 1) \times (s + 1)$ grid has at least three
connected components, then it is not lesser simply paired. -/
theorem grid_not_isLesserSimplyPaired_of_three_le_components {r s : ℕ}
    (T : GridTransferSystem r s) (h3 : 3 ≤ Nat.card (LatticeComponent T)) :
    ¬ LatticeIsLesserSimplyPaired T := by
  have hnotconn : ¬ LatticeIsConnected T := by
    rw [latticeIsConnected_iff_natCard_eq_one]; omega
  have hne_same : ¬ LatticeSameComponent T (0, 0) (Fin.last r, Fin.last s) :=
    not_sameComponent_zero_last_of_not_isConnected hnotconn
  have hdisj : Disjoint (gridZeroComponent T) (gridTopComponent T) :=
    Set.disjoint_left.mpr fun _ h0 htop ↦ hne_same
      (((mem_gridZeroComponent_iff T).mp h0).trans ((mem_gridTopComponent_iff T).mp htop).symm)
  have hcompl_ne : (gridZeroComponent T)ᶜ.Nonempty := Set.nonempty_compl.mpr fun huniv ↦
    hnotconn ((gridZeroComponent_eq_univ_iff_isConnected T).mp huniv)
  obtain ⟨v₀, ⟨hv₀_not_zero, hv₀_min⟩, -⟩ := existsUnique_gridLexMin hcompl_ne
  have hv₀_not_top : v₀ ∉ gridTopComponent T := fun hv₀_top ↦ by
    have hsmallest : smallestVertex T (Fin.last r, Fin.last s) = v₀ := by
      rw [smallestVertex_eq_iff, ← gridTopComponent_def]
      exact ⟨hv₀_top, fun w hw ↦ hv₀_min w (Set.disjoint_right.mp hdisj hw)⟩
    have hrel_top : T.rel v₀ (Fin.last r, Fin.last s) := by
      rw [← hsmallest]; exact rel_smallestVertex T (Fin.last r, Fin.last s)
    have hcov : ∀ w : Fin (r + 1) × Fin (s + 1),
        latticeComponentMk T w = latticeComponentMk T (0, 0) ∨
          latticeComponentMk T w = latticeComponentMk T (Fin.last r, Fin.last s) := fun w ↦ by
      by_cases hw0 : w ∈ gridZeroComponent T
      · exact Or.inl ((latticeComponentMk_eq_iff T).mpr
          ((mem_gridZeroComponent_iff T).mp hw0).symm)
      · refine Or.inr ((latticeComponentMk_eq_iff T).mpr ?_)
        have hnotlex : ¬ GridLexLt w v₀ := hv₀_min w hw0
        have hv₀w1 : v₀.1 ≤ w.1 := not_lt.mp fun hlt ↦ hnotlex (gridLexLt_iff.mpr (Or.inl hlt))
        rcases le_or_gt v₀.2 w.2 with hv₀w2 | hw2v₀
        · have hrel_w : T.rel v₀ w := T.rel_of_le_of_rel ⟨hv₀w1, hv₀w2⟩
            ⟨Fin.le_last w.1, Fin.le_last w.2⟩ hrel_top
          exact (((mem_gridTopComponent_iff T).mp hv₀_top).trans
            (LatticeSameComponent.of_rel hrel_w)).symm
        · have hres : T.rel (v₀.1, w.2) w := by
            have h := T.res w hrel_top
            have h1 : v₀ ⊓ w = (v₀.1, w.2) :=
              Prod.ext (min_eq_left hv₀w1) (min_eq_right hw2v₀.le)
            have h2 : (Fin.last r, Fin.last s) ⊓ w = w :=
              inf_eq_right.mpr ⟨Fin.le_last w.1, Fin.le_last w.2⟩
            rwa [h1, h2] at h
          have hlex : GridLexLt (v₀.1, w.2) v₀ := gridLexLt_iff.mpr (Or.inr ⟨rfl, hw2v₀⟩)
          have hmem0 : (v₀.1, w.2) ∈ gridZeroComponent T := by
            by_contra hnot0; exact hv₀_min (v₀.1, w.2) hnot0 hlex
          exact absurd ((mem_gridZeroComponent_iff T).mpr
            (((mem_gridZeroComponent_iff T).mp hmem0).trans
              (LatticeSameComponent.of_rel hres))) hw0
    have hle2 : Nat.card (LatticeComponent T) ≤ 2 :=
      natCard_le_two_of_eq_or_eq (latticeComponentMk T (0, 0))
        (latticeComponentMk T (Fin.last r, Fin.last s)) (LatticeComponent.ind T hcov)
    omega
  refine not_latticeIsLesserSimplyPaired_of_bot_edge T
    (not_saturatedHull_rel_bot_of_not_mem_gridZeroComponent hv₀_not_zero) fun htop ↦ ?_
  have hrel : (latticeSmallestCompatibleBotEdge T v₀).rel ⊥ (Fin.last r, Fin.last s) :=
    htop.symm ▸ LatticeTransferSystem.top_rel_iff.mpr bot_le
  rcases (latticeSmallestCompatibleBotEdge_rel_iff T v₀).mp hrel with ⟨b, -, -, hTb, hbot⟩
  have hb_top : b ∈ gridTopComponent T :=
    (mem_gridTopComponent_iff T).mpr (LatticeSameComponent.of_rel_symm hTb)
  rw [inf_bot_eq] at hbot
  rcases hbot with hT0b | ⟨-, w, hw_le, hTwb⟩
  · exact Set.disjoint_left.mp hdisj
      ((mem_gridZeroComponent_iff T).mpr (LatticeSameComponent.of_rel hT0b)) hb_top
  · have hw_top : w ∈ gridTopComponent T := (mem_gridTopComponent_iff T).mpr
      (((mem_gridTopComponent_iff T).mp hb_top).trans (LatticeSameComponent.of_rel_symm hTwb))
    have hw_ne : w ≠ v₀ := fun h ↦ hv₀_not_top (h ▸ hw_top)
    have hw_lex : GridLexLt w v₀ := gridLexLt_of_le_of_ne hw_le hw_ne
    have hw_zero : w ∈ gridZeroComponent T := by
      by_contra hnot0; exact hv₀_min w hnot0 hw_lex
    exact Set.disjoint_left.mp hdisj hw_zero hw_top

/-- If a transfer system $T$ on a cyclic group $G$ of order $p^r q^s$ ($p \neq q$ primes) has at
least three connected components, then $T$ is not lesser simply paired. -/
theorem not_isLesserSimplyPaired_of_three_le_components {G : Type*} [Group G] [IsCyclic G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) (T : TransferSystem G)
    (h3 : 3 ≤ Nat.card (Component T)) : ¬ IsLesserSimplyPaired T := by
  rw [← latticeIsLesserSimplyPaired_transferSystemOrderIsoGrid_iff hp hq hpq hG]
  apply grid_not_isLesserSimplyPaired_of_three_le_components
  rwa [natCard_latticeComponent_transferSystemOrderIsoGrid]

/-- Concrete three-component $C_{p^3 q^2}$-transfer system on the $4 \times 3$ grid whose
lexicographically smallest vertex outside $[(0, 0)]_T$ is $(2, 0)$. -/
def threeCompEx : GridTransferSystem 3 2 :=
  mkGridTS [((0, 0), (0, 1)), ((0, 0), (0, 2)), ((0, 0), (1, 2)), ((0, 0), (1, 1)),
    ((0, 1), (1, 1)), ((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 0), (1, 2)),
    ((2, 0), (2, 1)), ((2, 0), (2, 2)), ((3, 0), (3, 1)), ((3, 0), (3, 2))]
    (by decide) (by decide) (by decide)

@[simp] theorem threeCompEx_rel_iff {u v : Fin 4 × Fin 3} :
    threeCompEx.rel u v ↔ u = v ∨ (u, v) ∈ [((0, 0), (0, 1)), ((0, 0), (0, 2)),
      ((0, 0), (1, 2)), ((0, 0), (1, 1)), ((0, 1), (1, 1)), ((0, 0), (1, 0)),
      ((1, 0), (1, 1)), ((1, 0), (1, 2)), ((2, 0), (2, 1)), ((2, 0), (2, 2)),
      ((3, 0), (3, 1)), ((3, 0), (3, 2))] :=
  mkGridTS_rel_iff _ _ _ _

private instance instDecidableRelThreeCompEx : DecidableRel threeCompEx.rel :=
  fun _ _ ↦ decidable_of_iff' _ threeCompEx_rel_iff

theorem natCard_component_threeCompEx : Nat.card (LatticeComponent threeCompEx) = 3 :=
  natCard_gridComponent_eq threeCompEx
    (fun u ↦ if (u.1 : ℕ) ≤ 1 then 0 else if (u.1 : ℕ) = 2 then 1 else 2)
    (by decide) (by decide)

theorem isGridLexMin_compl_threeCompEx :
    (2, 0) ∉ gridZeroComponent threeCompEx ∧
      ∀ v : Fin 4 × Fin 3, v ∉ gridZeroComponent threeCompEx → ¬ GridLexLt v (2, 0) := by
  simp only [mem_gridZeroComponent_iff, latticeSameComponent_iff_exists_span, gridLexLt_iff]
  decide

theorem smallestCompatible_threeCompEx_ne_top :
    latticeSmallestCompatibleBotEdge threeCompEx (2, 0) ≠ ⊤ := by
  intro htop
  have hrel : (latticeSmallestCompatibleBotEdge threeCompEx (2, 0)).rel (0, 0) (3, 2) :=
    htop.symm ▸ LatticeTransferSystem.top_rel_iff.mpr (by decide)
  rw [latticeSmallestCompatibleBotEdge_rel_iff] at hrel
  change ∃ b : Fin 4 × Fin 3, b ≤ (3, 2) ∧ ((0, 0) : Fin 4 × Fin 3) ≤ (3, 2) ∧
    threeCompEx.rel b (3, 2) ∧ (threeCompEx.rel (b ⊓ (0, 0)) b ∨
      (b ⊓ (0, 0) = (0, 0) ∧ ∃ w : Fin 4 × Fin 3, w ≤ (2, 0) ∧ threeCompEx.rel w b)) at hrel
  revert hrel; decide

theorem not_isLesserSimplyPaired_threeCompEx : ¬ LatticeIsLesserSimplyPaired threeCompEx :=
  grid_not_isLesserSimplyPaired_of_three_le_components threeCompEx
    (by rw [natCard_component_threeCompEx])

/-! ### 2. Thick Rectangular Components ($H_k$ with $k > 0$ and $V_\ell$ with $\ell > 0$) -/

private lemma grid_not_isLesserSimplyPaired_of_horizRect_pos {r s k : ℕ}
    (T : GridTransferSystem r s) (h2 : Nat.card (LatticeComponent T) = 2) (hk0 : 0 < k)
    (hH : gridZeroComponent T = horizRect r s k) : ¬ LatticeIsLesserSimplyPaired T := by
  have hks : k < s := by
    by_contra! hsk
    have huniv : gridZeroComponent T = Set.univ := by
      rw [hH, Set.eq_univ_iff_forall]
      exact fun v ↦ mem_horizRect_iff.mpr (by have := v.2.isLt; omega)
    have h1 : Nat.card (LatticeComponent T) = 1 :=
      (latticeIsConnected_iff_natCard_eq_one T).mp
        ((gridZeroComponent_eq_univ_iff_isConnected T).mp huniv)
    omega
  let v₀ : Fin (r + 1) × Fin (s + 1) := (0, ⟨k + 1, by omega⟩)
  have hv₀_not_zero : v₀ ∉ gridZeroComponent T := by
    rw [hH, mem_horizRect_iff]; change ¬ k + 1 ≤ k; omega
  refine not_latticeIsLesserSimplyPaired_of_bot_edge T
    (not_saturatedHull_rel_bot_of_not_mem_gridZeroComponent hv₀_not_zero) fun htop ↦ ?_
  let c : Fin (r + 1) × Fin (s + 1) := (0, ⟨1, by omega⟩)
  have hc_zero : c ∈ gridZeroComponent T := by
    rw [hH, mem_horizRect_iff]; change 1 ≤ k; omega
  have hrel : (latticeSmallestCompatibleBotEdge T v₀).rel c (Fin.last r, Fin.last s) :=
    htop.symm ▸ LatticeTransferSystem.top_rel_iff.mpr ⟨Fin.zero_le _, Fin.le_last _⟩
  rcases (latticeSmallestCompatibleBotEdge_rel_iff T v₀).mp hrel with ⟨b, -, -, hTb, hbot⟩
  have hb_top : b ∈ gridTopComponent T :=
    (mem_gridTopComponent_iff T).mpr (LatticeSameComponent.of_rel_symm hTb)
  have hb_not_zero : b ∉ gridZeroComponent T :=
    (mem_gridTopComponent_iff_not_mem_gridZeroComponent h2).mp hb_top
  have hkb : k < (b.2 : ℕ) := by
    rw [hH, mem_horizRect_iff, not_le] at hb_not_zero; exact hb_not_zero
  have hcb : c ≤ b := ⟨Fin.zero_le b.1, by change 1 ≤ (b.2 : ℕ); omega⟩
  rw [inf_eq_right.mpr hcb] at hbot
  rcases hbot with hTcb | ⟨hc_bot, -⟩
  · exact (two_components_partition h2).2.2.le_bot
      ⟨((mem_gridZeroComponent_iff T).mpr
        (((mem_gridZeroComponent_iff T).mp hc_zero).trans (LatticeSameComponent.of_rel hTcb))),
        hb_top⟩
  · have h10 : 1 = 0 := congrArg (fun x : Fin (r + 1) × Fin (s + 1) ↦ (x.2 : ℕ)) hc_bot
    omega

/-- If a two-component grid transfer system $T$ satisfies $[(0, 0)]_T = H_k$ for some $k > 0$ or
$[(0, 0)]_T = V_\ell$ for some $\ell > 0$, then $T$ is not lesser simply paired. -/
theorem grid_not_isLesserSimplyPaired_of_thick_rect {r s : ℕ} (T : GridTransferSystem r s)
    (h2 : Nat.card (LatticeComponent T) = 2)
    (hthick : (∃ k > 0, gridZeroComponent T = horizRect r s k) ∨
      (∃ ℓ > 0, gridZeroComponent T = vertRect r s ℓ)) :
    ¬ LatticeIsLesserSimplyPaired T := by
  rcases hthick with ⟨k, hk0, hH⟩ | ⟨ℓ, hℓ0, hV⟩
  · exact grid_not_isLesserSimplyPaired_of_horizRect_pos T h2 hk0 hH
  · rw [← latticeIsLesserSimplyPaired_gridSwapOrderIso_iff T]
    exact grid_not_isLesserSimplyPaired_of_horizRect_pos (gridSwapOrderIso r s T)
      ((natCard_latticeComponent_gridSwapOrderIso T).trans h2) hℓ0
      (gridZeroComponent_gridSwapOrderIso_eq_horizRect_iff.mpr hV)

/-- Group-level thick-rectangle non-LSP lemma: if a two-component transfer system $T$ on a
cyclic group $G$ of order $p^r q^s$ has grid zero component $H_k$ ($k > 0$) or $V_\ell$
($\ell > 0$), then $T$ is not lesser simply paired. -/
theorem not_isLesserSimplyPaired_of_thick_rect {G : Type*} [Group G] [IsCyclic G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) (T : TransferSystem G)
    (h2 : Nat.card (Component T) = 2)
    (hthick : (∃ k > 0,
        gridZeroComponent (transferSystemOrderIsoGrid hp hq hpq hG T) = horizRect r s k) ∨
      (∃ ℓ > 0,
        gridZeroComponent (transferSystemOrderIsoGrid hp hq hpq hG T) = vertRect r s ℓ)) :
    ¬ IsLesserSimplyPaired T := by
  rw [← latticeIsLesserSimplyPaired_transferSystemOrderIsoGrid_iff hp hq hpq hG]
  exact grid_not_isLesserSimplyPaired_of_thick_rect _
    ((natCard_latticeComponent_transferSystemOrderIsoGrid hp hq hpq hG T).trans h2) hthick

/-- Concrete two-component transfer system on the $3 \times 3$ grid with thick horizontal zero
component $[(0, 0)]_T = H_1$. -/
def thickRectEx : GridTransferSystem 2 2 :=
  mkGridTS [((0, 0), (0, 1)), ((0, 0), (2, 0)), ((0, 0), (1, 1)), ((0, 0), (2, 1)),
    ((0, 0), (1, 0)), ((1, 0), (1, 1)), ((2, 0), (2, 1)), ((0, 1), (1, 1)),
    ((0, 1), (2, 1)), ((0, 2), (1, 2)), ((0, 2), (2, 2))]
    (by decide) (by decide) (by decide)

@[simp] theorem thickRectEx_rel_iff {u v : Fin 3 × Fin 3} :
    thickRectEx.rel u v ↔ u = v ∨ (u, v) ∈ [((0, 0), (0, 1)), ((0, 0), (2, 0)),
      ((0, 0), (1, 1)), ((0, 0), (2, 1)), ((0, 0), (1, 0)), ((1, 0), (1, 1)),
      ((2, 0), (2, 1)), ((0, 1), (1, 1)), ((0, 1), (2, 1)), ((0, 2), (1, 2)),
      ((0, 2), (2, 2))] :=
  mkGridTS_rel_iff _ _ _ _

private instance instDecidableRelThickRectEx : DecidableRel thickRectEx.rel :=
  fun _ _ ↦ decidable_of_iff' _ thickRectEx_rel_iff

theorem natCard_component_thickRectEx : Nat.card (LatticeComponent thickRectEx) = 2 :=
  natCard_gridComponent_eq thickRectEx (fun u ↦ if (u.2 : ℕ) ≤ 1 then 0 else 1)
    (by decide) (by decide)

theorem gridZeroComponent_thickRectEx : gridZeroComponent thickRectEx = horizRect 2 2 1 := by
  ext v; rw [mem_gridZeroComponent_iff, latticeSameComponent_iff_exists_span, mem_horizRect_iff]
  revert v; decide

theorem not_isLesserSimplyPaired_thickRectEx : ¬ LatticeIsLesserSimplyPaired thickRectEx :=
  grid_not_isLesserSimplyPaired_of_thick_rect thickRectEx natCard_component_thickRectEx
    (Or.inl ⟨1, Nat.one_pos, gridZeroComponent_thickRectEx⟩)

/-! ### 3. L-Shaped Zero Components ($L_{(\ell, k)}$ with $\ell < r$ and $k < s$) -/

/-- If a two-component grid transfer system $T$ satisfies $[(0, 0)]_T = L_{(\ell, k)}$ for some
$\ell < r$ and $k < s$, then $T$ is not lesser simply paired. -/
theorem grid_not_isLesserSimplyPaired_of_lShape {r s ℓ k : ℕ} (T : GridTransferSystem r s)
    (h2 : Nat.card (LatticeComponent T) = 2) (hℓ : ℓ < r) (hk : k < s)
    (hL : gridZeroComponent T = lShape r s ℓ k) : ¬ LatticeIsLesserSimplyPaired T := by
  let v₀ : Fin (r + 1) × Fin (s + 1) := (⟨ℓ + 1, by omega⟩, ⟨k + 1, by omega⟩)
  have hv₀_not_zero : v₀ ∉ gridZeroComponent T := by
    rw [hL, mem_lShape_iff]; change ¬ (ℓ + 1 ≤ ℓ ∨ k + 1 ≤ k); omega
  refine not_latticeIsLesserSimplyPaired_of_bot_edge T
    (not_saturatedHull_rel_bot_of_not_mem_gridZeroComponent hv₀_not_zero) fun htop ↦ ?_
  let c : Fin (r + 1) × Fin (s + 1) := (Fin.last r, 0)
  have hrel : (latticeSmallestCompatibleBotEdge T v₀).rel c (Fin.last r, Fin.last s) :=
    htop.symm ▸ LatticeTransferSystem.top_rel_iff.mpr ⟨le_rfl, Fin.zero_le _⟩
  rcases (latticeSmallestCompatibleBotEdge_rel_iff T v₀).mp hrel with ⟨b, -, -, hTb, hbot⟩
  have hb_top : b ∈ gridTopComponent T :=
    (mem_gridTopComponent_iff T).mpr (LatticeSameComponent.of_rel_symm hTb)
  have hb_not_zero : b ∉ gridZeroComponent T :=
    (mem_gridTopComponent_iff_not_mem_gridZeroComponent h2).mp hb_top
  rw [hL, mem_lShape_iff, not_or, not_le, not_le] at hb_not_zero
  have hinf : b ⊓ c = (b.1, 0) :=
    Prod.ext (min_eq_left (Fin.le_last b.1)) (min_eq_right (Fin.zero_le b.2))
  rw [hinf] at hbot
  rcases hbot with hTbc | ⟨hbot_eq, -⟩
  · have hbc_zero : (b.1, (0 : Fin (s + 1))) ∈ gridZeroComponent T := by
      rw [hL, mem_lShape_iff]; exact Or.inr (Nat.zero_le k)
    exact (two_components_partition h2).2.2.le_bot
      ⟨(mem_gridZeroComponent_iff T).mpr
        (((mem_gridZeroComponent_iff T).mp hbc_zero).trans (LatticeSameComponent.of_rel hTbc)),
        hb_top⟩
  · have hb1_zero : (b.1 : ℕ) = 0 :=
      congrArg (fun x : Fin (r + 1) × Fin (s + 1) ↦ (x.1 : ℕ)) hbot_eq
    omega

/-- Group-level L-shaped non-LSP lemma: if a two-component transfer system $T$ on a cyclic group
$G$ of order $p^r q^s$ has grid zero component $L_{(\ell, k)}$ with $\ell < r$ and $k < s$, then
$T$ is not lesser simply paired. -/
theorem not_isLesserSimplyPaired_of_lShape {G : Type*} [Group G] [IsCyclic G]
    {p q r s ℓ k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) (T : TransferSystem G)
    (h2 : Nat.card (Component T) = 2) (hℓ : ℓ < r) (hk : k < s)
    (hL : gridZeroComponent (transferSystemOrderIsoGrid hp hq hpq hG T) = lShape r s ℓ k) :
    ¬ IsLesserSimplyPaired T := by
  rw [← latticeIsLesserSimplyPaired_transferSystemOrderIsoGrid_iff hp hq hpq hG]
  exact grid_not_isLesserSimplyPaired_of_lShape _
    ((natCard_latticeComponent_transferSystemOrderIsoGrid hp hq hpq hG T).trans h2) hℓ hk hL

/-- Concrete two-component $C_{p^2 q^2}$-transfer system on the $3 \times 3$ grid with L-shaped
zero component $[(0, 0)]_T = L_{(0, 0)}$. -/
def lShapedEx : GridTransferSystem 2 2 :=
  mkGridTS [((0, 0), (0, 1)), ((0, 0), (2, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 2)),
    ((1, 0), (2, 0)), ((0, 1), (0, 2)), ((1, 1), (1, 2)), ((1, 1), (2, 1)),
    ((1, 1), (2, 2))] (by decide) (by decide) (by decide)

@[simp] theorem lShapedEx_rel_iff {u v : Fin 3 × Fin 3} :
    lShapedEx.rel u v ↔ u = v ∨ (u, v) ∈ [((0, 0), (0, 1)), ((0, 0), (2, 0)),
      ((0, 0), (1, 0)), ((0, 0), (0, 2)), ((1, 0), (2, 0)), ((0, 1), (0, 2)),
      ((1, 1), (1, 2)), ((1, 1), (2, 1)), ((1, 1), (2, 2))] :=
  mkGridTS_rel_iff _ _ _ _

private instance instDecidableRelLShapedEx : DecidableRel lShapedEx.rel :=
  fun _ _ ↦ decidable_of_iff' _ lShapedEx_rel_iff

theorem natCard_component_lShapedEx : Nat.card (LatticeComponent lShapedEx) = 2 :=
  natCard_gridComponent_eq lShapedEx (fun u ↦ if u.1 = 0 ∨ u.2 = 0 then 0 else 1)
    (by decide) (by decide)

theorem gridZeroComponent_lShapedEx : gridZeroComponent lShapedEx = lShape 2 2 0 0 := by
  ext v; rw [mem_gridZeroComponent_iff, latticeSameComponent_iff_exists_span, mem_lShape_iff]
  revert v; decide

theorem not_isLesserSimplyPaired_lShapedEx : ¬ LatticeIsLesserSimplyPaired lShapedEx :=
  grid_not_isLesserSimplyPaired_of_lShape lShapedEx natCard_component_lShapedEx
    (by decide) (by decide) gridZeroComponent_lShapedEx

/-! ### 4. Two-Component Classification ($[(0, 0)]_T = V_0$ or $H_0$) -/

private lemma grid_isLesserSimplyPaired_of_horizRect_zero {r s : ℕ} (T : GridTransferSystem r s)
    (h2 : Nat.card (LatticeComponent T) = 2) (hH0 : gridZeroComponent T = horizRect r s 0) :
    LatticeIsLesserSimplyPaired T := by
  have hs : 0 < s := by
    by_contra! hs0
    have huniv : gridZeroComponent T = Set.univ := by
      rw [hH0, Set.eq_univ_iff_forall]
      exact fun v ↦ mem_horizRect_iff.mpr (by have := v.2.isLt; omega)
    have h1 : Nat.card (LatticeComponent T) = 1 :=
      (latticeIsConnected_iff_natCard_eq_one T).mp
        ((gridZeroComponent_eq_univ_iff_isConnected T).mp huniv)
    omega
  let e01 : Fin (r + 1) × Fin (s + 1) := (0, ⟨1, by omega⟩)
  have hmem_top : ∀ w : Fin (r + 1) × Fin (s + 1), w ∈ gridTopComponent T ↔ 1 ≤ (w.2 : ℕ) := by
    intro w
    rw [mem_gridTopComponent_iff_not_mem_gridZeroComponent h2, hH0, mem_horizRect_iff, not_le]
    omega
  have hsmallest : smallestVertex T (Fin.last r, Fin.last s) = e01 := by
    rw [smallestVertex_eq_iff, ← gridTopComponent_def]
    refine ⟨(hmem_top e01).mpr le_rfl, fun w hw hlt ↦ ?_⟩
    have hw1 : 1 ≤ (w.2 : ℕ) := (hmem_top w).mp hw
    rcases gridLexLt_iff.mp hlt with h1 | ⟨-, h2'⟩
    · exact Fin.not_lt_zero w.1 h1
    · change (w.2 : ℕ) < 1 at h2'; omega
  rw [latticeIsLesserSimplyPaired_iff]
  intro T'
  refine ⟨fun hc ↦ ?_, ?_⟩
  · by_cases hhull : T' = T.saturatedHull
    · exact Or.inl hhull
    · refine Or.inr ?_
      have hex : ∃ u v : Fin (r + 1) × Fin (s + 1), T'.rel u v ∧ ¬ T.saturatedHull.rel u v := by
        by_contra! hall
        exact hhull (le_antisymm hall hc.saturatedHull_le)
      rcases hex with ⟨u, v, hT'uv, hnothull⟩
      have huv_le : u ≤ v := T'.le_of_rel hT'uv
      have hnot_same : ¬ LatticeSameComponent T u v := fun hsame ↦
        hnothull (lattice_saturatedHull_rel_of_le_of_sameComponent T huv_le hsame)
      have hu_not_top : u ∉ gridTopComponent T := fun hutop ↦
        hnot_same (((mem_gridTopComponent_iff T).mp hutop).symm.trans
          ((mem_gridTopComponent_iff T).mp
            ((hmem_top v).mpr (le_trans ((hmem_top u).mp hutop) huv_le.2))))
      have hu0 : (u.2 : ℕ) = 0 := by have := mt (hmem_top u).mpr hu_not_top; omega
      have hv1 : 1 ≤ (v.2 : ℕ) := by
        by_contra! hv0
        have hu_z : u ∈ gridZeroComponent T := by rw [hH0, mem_horizRect_iff]; omega
        have hv_z : v ∈ gridZeroComponent T := by rw [hH0, mem_horizRect_iff]; omega
        exact hnot_same (((mem_gridZeroComponent_iff T).mp hu_z).symm.trans
          ((mem_gridZeroComponent_iff T).mp hv_z))
      have h00_01 : T'.rel (0, 0) e01 := by
        have hres := T'.res e01 hT'uv
        have h1 : u ⊓ e01 = (0, 0) := Prod.ext (min_eq_right (Fin.zero_le u.1))
          (Fin.ext (by change min (u.2 : ℕ) 1 = 0; omega))
        have h2' : v ⊓ e01 = e01 := Prod.ext (min_eq_right (Fin.zero_le v.1))
          (Fin.ext (by change min (v.2 : ℕ) 1 = 1; omega))
        rwa [h1, h2'] at hres
      let topRow1 : Fin (r + 1) × Fin (s + 1) := (Fin.last r, ⟨1, by omega⟩)
      have hT_topRow1 : T.rel e01 topRow1 := by
        rw [← hsmallest]
        exact rel_smallestVertex_of_mem T
          (gridTopComponent_def T ▸ (hmem_top topRow1).mpr le_rfl)
      have hinf_sq : e01 ⊓ (Fin.last r, 0) = (0, 0) :=
        Prod.ext (min_eq_left (Fin.zero_le _)) (min_eq_right (Fin.zero_le _))
      have hT'_last : T'.rel (Fin.last r, 0) topRow1 := by
        refine hc.compat (b := e01) ⟨Fin.zero_le _, le_rfl⟩ ⟨le_rfl, Fin.zero_le _⟩
          hT_topRow1 ?_
        rwa [hinf_sq]
      have hT'_col : ∀ i : Fin (r + 1), T'.rel (i, 0) (i, ⟨1, by omega⟩) := fun i ↦ by
        have hres := T'.res (i, ⟨1, by omega⟩) hT'_last
        have h1 : ((Fin.last r, 0) : Fin (r + 1) × Fin (s + 1)) ⊓ (i, ⟨1, by omega⟩) = (i, 0) :=
          Prod.ext (min_eq_right (Fin.le_last i)) (min_eq_left (Fin.zero_le _))
        have h2' : topRow1 ⊓ (i, ⟨1, by omega⟩) = (i, ⟨1, by omega⟩) :=
          Prod.ext (min_eq_right (Fin.le_last i)) (min_eq_left le_rfl)
        rwa [h1, h2'] at hres
      ext x y
      rw [LatticeTransferSystem.top_rel_iff]
      refine ⟨T'.le_of_rel, fun hxy ↦ ?_⟩
      by_cases hsame : LatticeSameComponent T x y
      · exact hc.saturatedHull_le (lattice_saturatedHull_rel_of_le_of_sameComponent T hxy hsame)
      · have hx_not_top : x ∉ gridTopComponent T := fun hxtop ↦
          hsame (((mem_gridTopComponent_iff T).mp hxtop).symm.trans
            ((mem_gridTopComponent_iff T).mp ((hmem_top y).mpr
              (le_trans ((hmem_top x).mp hxtop) hxy.2))))
        have hx2 : (x.2 : ℕ) = 0 := by have := mt (hmem_top x).mpr hx_not_top; omega
        have hx0 : x = (x.1, 0) := Prod.ext rfl (Fin.ext hx2)
        have hy1 : 1 ≤ (y.2 : ℕ) := by
          by_contra! hy0
          have hx_z : x ∈ gridZeroComponent T := by rw [hH0, mem_horizRect_iff]; omega
          have hy_z : y ∈ gridZeroComponent T := by rw [hH0, mem_horizRect_iff]; omega
          exact hsame (((mem_gridZeroComponent_iff T).mp hx_z).symm.trans
            ((mem_gridZeroComponent_iff T).mp hy_z))
        let m : Fin (r + 1) × Fin (s + 1) := (x.1, ⟨1, by omega⟩)
        have hmy_same : LatticeSameComponent T m y :=
          (((mem_gridTopComponent_iff T).mp ((hmem_top m).mpr le_rfl)).symm.trans
            ((mem_gridTopComponent_iff T).mp ((hmem_top y).mpr hy1)))
        have hT'my : T'.rel m y := hc.saturatedHull_le
          (lattice_saturatedHull_rel_of_le_of_sameComponent T ⟨hxy.1, hy1⟩ hmy_same)
        exact hx0 ▸ T'.trans (hT'_col x.1) hT'my
  · rintro (rfl | rfl)
    · exact lattice_isCompatiblePair_saturatedHull T
    · exact lattice_isCompatiblePair_top T

/-- A two-component $C_{p^r q^s}$-transfer system $T$ on the $(r + 1) \times (s + 1)$ grid is
lesser simply paired if and only if $[(0, 0)]_T = V_0$ or $[(0, 0)]_T = H_0$. -/
theorem grid_two_components_isLesserSimplyPaired_iff {r s : ℕ} (T : GridTransferSystem r s)
    (h2 : Nat.card (LatticeComponent T) = 2) :
    LatticeIsLesserSimplyPaired T ↔
      gridZeroComponent T = vertRect r s 0 ∨ gridZeroComponent T = horizRect r s 0 := by
  refine ⟨fun hLSP ↦ ?_, ?_⟩
  · rcases gridZeroComponent_two_components_shapes T h2 with
      ⟨ℓ, -, hV⟩ | ⟨k, -, hH⟩ | ⟨ℓ, hℓ, k, hk, hL⟩
    · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ0
      · exact Or.inl hV
      · exact absurd hLSP
          (grid_not_isLesserSimplyPaired_of_thick_rect T h2 (Or.inr ⟨ℓ, hℓ0, hV⟩))
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact Or.inr hH
      · exact absurd hLSP
          (grid_not_isLesserSimplyPaired_of_thick_rect T h2 (Or.inl ⟨k, hk0, hH⟩))
    · exact absurd hLSP (grid_not_isLesserSimplyPaired_of_lShape T h2 hℓ hk hL)
  · rintro (hV0 | hH0)
    · rw [← latticeIsLesserSimplyPaired_gridSwapOrderIso_iff T]
      exact grid_isLesserSimplyPaired_of_horizRect_zero (gridSwapOrderIso r s T)
        ((natCard_latticeComponent_gridSwapOrderIso T).trans h2)
        (gridZeroComponent_gridSwapOrderIso_eq_horizRect_iff.mpr hV0)
    · exact grid_isLesserSimplyPaired_of_horizRect_zero T h2 hH0

/-- Group-level two-component classification: for a cyclic group $G$ of order $p^r q^s$
($p \neq q$ primes), a two-component $G$-transfer system $T$ is lesser simply paired if and only
if the connected component of the trivial subgroup $\bot$ is $\{e, C_p, \dots, C_{p^r}\}$ or
$\{e, C_q, \dots, C_{q^s}\}$. -/
theorem two_components_isLesserSimplyPaired_iff {G : Type*} [Group G] [IsCyclic G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) (T : TransferSystem G)
    (h2 : Nat.card (Component T) = 2) :
    IsLesserSimplyPaired T ↔
      componentSet T ⊥ = pPowerSubgroups G p r ∨ componentSet T ⊥ = qPowerSubgroups G q s := by
  rw [← latticeIsLesserSimplyPaired_transferSystemOrderIsoGrid_iff hp hq hpq hG,
    grid_two_components_isLesserSimplyPaired_iff _
      ((natCard_latticeComponent_transferSystemOrderIsoGrid hp hq hpq hG T).trans h2),
    or_comm, ← componentSet_bot_eq_pPowerSubgroups_iff hp hq hpq hG,
    ← componentSet_bot_eq_qPowerSubgroups_iff hp hq hpq hG]

/-- Concrete lesser simply paired two-component $C_{p^2 q^2}$-transfer system on the
$3 \times 3$ grid with bottom-row zero component $[(0, 0)]_T = H_0$. -/
def twoCompLspEx : GridTransferSystem 2 2 :=
  mkGridTS [((0, 0), (1, 0)), ((0, 0), (2, 0)), ((0, 1), (0, 2)), ((0, 1), (1, 2)),
    ((0, 1), (1, 1)), ((0, 1), (2, 1)), ((1, 1), (1, 2)), ((0, 2), (1, 2)),
    ((0, 1), (2, 2))] (by decide) (by decide) (by decide)

@[simp] theorem twoCompLspEx_rel_iff {u v : Fin 3 × Fin 3} :
    twoCompLspEx.rel u v ↔ u = v ∨ (u, v) ∈ [((0, 0), (1, 0)), ((0, 0), (2, 0)),
      ((0, 1), (0, 2)), ((0, 1), (1, 2)), ((0, 1), (1, 1)), ((0, 1), (2, 1)),
      ((1, 1), (1, 2)), ((0, 2), (1, 2)), ((0, 1), (2, 2))] :=
  mkGridTS_rel_iff _ _ _ _

private instance instDecidableRelTwoCompLspEx : DecidableRel twoCompLspEx.rel :=
  fun _ _ ↦ decidable_of_iff' _ twoCompLspEx_rel_iff

theorem natCard_component_twoCompLspEx : Nat.card (LatticeComponent twoCompLspEx) = 2 :=
  natCard_gridComponent_eq twoCompLspEx (fun u ↦ if u.2 = 0 then 0 else 1)
    (by decide) (by decide)

theorem gridZeroComponent_twoCompLspEx : gridZeroComponent twoCompLspEx = horizRect 2 2 0 := by
  ext v; rw [mem_gridZeroComponent_iff, latticeSameComponent_iff_exists_span, mem_horizRect_iff]
  revert v; decide

theorem isLesserSimplyPaired_twoCompLspEx : LatticeIsLesserSimplyPaired twoCompLspEx :=
  (grid_two_components_isLesserSimplyPaired_iff twoCompLspEx natCard_component_twoCompLspEx).mpr
    (Or.inr gridZeroComponent_twoCompLspEx)

/-- Any transfer system $T'$ forming a compatible pair with `twoCompLspEx` and containing the
edge $(1, 0) \to (1, 2)$ between its two components must be the complete transfer system
$\top$. -/
theorem eq_top_of_isCompatiblePair_twoCompLspEx_rel {T' : GridTransferSystem 2 2}
    (hc : twoCompLspEx.IsCompatiblePair T') (hrel : T'.rel (1, 0) (1, 2)) : T' = ⊤ := by
  rcases ((latticeIsLesserSimplyPaired_iff twoCompLspEx).mp isLesserSimplyPaired_twoCompLspEx
    T').mp hc with rfl | htop
  · exfalso
    rcases (LatticeTransferSystem.saturatedHull_rel_iff twoCompLspEx).mp hrel with
      ⟨-, w, hw, hTw⟩
    revert w hw hTw; decide
  · exact htop

/-! ### 5. Full Classification, Second Main Theorem, and `Multiplicative (ZMod 36)` Witnesses -/

/-- Full grid classification: a $C_{p^r q^s}$-transfer system $T$ on the
$(r + 1) \times (s + 1)$ grid is lesser simply paired if and only if either $T$ is connected or
$T$ has exactly two connected components with $[(0, 0)]_T = V_0$ or $[(0, 0)]_T = H_0$. -/
theorem grid_isLesserSimplyPaired_iff_classification {r s : ℕ} (T : GridTransferSystem r s) :
    LatticeIsLesserSimplyPaired T ↔
      LatticeIsConnected T ∨
        (Nat.card (LatticeComponent T) = 2 ∧
          (gridZeroComponent T = vertRect r s 0 ∨ gridZeroComponent T = horizRect r s 0)) := by
  have hpos : 0 < Nat.card (LatticeComponent T) := Nat.card_pos
  rcases (by omega : Nat.card (LatticeComponent T) = 1 ∨
      Nat.card (LatticeComponent T) = 2 ∨ 3 ≤ Nat.card (LatticeComponent T)) with h1 | h2 | h3
  · have hconn : LatticeIsConnected T := (latticeIsConnected_iff_natCard_eq_one T).mpr h1
    exact ⟨fun _ ↦ Or.inl hconn, fun _ ↦ lattice_isLesserSimplyPaired_of_isConnected hconn⟩
  · have hnotconn : ¬ LatticeIsConnected T := by
      rw [latticeIsConnected_iff_natCard_eq_one, h2]; decide
    rw [grid_two_components_isLesserSimplyPaired_iff T h2]
    exact ⟨fun h ↦ Or.inr ⟨h2, h⟩, fun h ↦ (h.resolve_left hnotconn).2⟩
  · have hnotconn : ¬ LatticeIsConnected T := by
      rw [latticeIsConnected_iff_natCard_eq_one]; omega
    exact ⟨fun h ↦ absurd h (grid_not_isLesserSimplyPaired_of_three_le_components T h3),
      fun h ↦ absurd (h.resolve_left hnotconn).1 (by omega)⟩

/-- Full classification of lesser simply paired transfer systems on a cyclic group $G$ of order
$p^r q^s$ ($p \neq q$ primes) across all connected-component counts. -/
theorem isLesserSimplyPaired_iff_classification {G : Type*} [Group G] [IsCyclic G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) (T : TransferSystem G) :
    IsLesserSimplyPaired T ↔
      IsConnected T ∨
        (Nat.card (Component T) = 2 ∧
          (componentSet T ⊥ = pPowerSubgroups G p r ∨
            componentSet T ⊥ = qPowerSubgroups G q s)) := by
  rw [← latticeIsLesserSimplyPaired_transferSystemOrderIsoGrid_iff hp hq hpq hG,
    grid_isLesserSimplyPaired_iff_classification,
    latticeIsConnected_transferSystemOrderIsoGrid_iff,
    natCard_latticeComponent_transferSystemOrderIsoGrid,
    or_comm (a := gridZeroComponent _ = vertRect r s 0),
    ← componentSet_bot_eq_pPowerSubgroups_iff hp hq hpq hG,
    ← componentSet_bot_eq_qPowerSubgroups_iff hp hq hpq hG]

/-- Second main theorem: for a cyclic group $G$ of order $p^r q^s$ ($p \neq q$ primes) and a
$G$-transfer system $T$, the trivially compatible pairs $(T, T_c)$ and $(T, \mathrm{Hull}(T))$
are distinct and are the only compatible pairs with multiplicative part $T$ if and only if $T$
has exactly two connected components and the connected component of the trivial subgroup $\bot$
is $\{e, C_p, \dots, C_{p^r}\}$ or $\{e, C_q, \dots, C_{q^s}\}$. -/
theorem distinct_trivial_pairs_and_only_compatible_iff {G : Type*} [Group G] [IsCyclic G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) (T : TransferSystem G) :
    ((T, (⊤ : TransferSystem G)) ≠ (T, T.saturatedHull) ∧
        ∀ T' : TransferSystem G, T.IsCompatiblePair T' ↔ T' = T.saturatedHull ∨ T' = ⊤) ↔
      Nat.card (Component T) = 2 ∧
        (componentSet T ⊥ = pPowerSubgroups G p r ∨
          componentSet T ⊥ = qPowerSubgroups G q s) := by
  have hdist : (T, (⊤ : TransferSystem G)) ≠ (T, T.saturatedHull) ↔ ¬ IsConnected T := by
    rw [ne_eq, Prod.mk.injEq, and_iff_right rfl, eq_comm, saturatedHull_eq_top_iff_isConnected]
  rw [hdist, ← isLesserSimplyPaired_iff T,
    isLesserSimplyPaired_iff_classification hp hq hpq hG T]
  refine ⟨fun ⟨hnotconn, h⟩ ↦ h.resolve_left hnotconn,
    fun ⟨h2, hshape⟩ ↦ ⟨?_, Or.inr ⟨h2, hshape⟩⟩⟩
  rw [isConnected_iff_natCard_component_eq_one, h2]; decide

private lemma natCard_multiplicative_zmod_36 :
    Nat.card (Multiplicative (ZMod 36)) = 2 ^ 2 * 3 ^ 2 := by
  rw [Nat.card_congr Multiplicative.toAdd]; simp

/-- Non-vacuity witness on `Multiplicative (ZMod 36)` ($36 = 2^2 \cdot 3^2$): there exists a
lesser simply paired transfer system $T$ whose two trivially compatible pairs $(T, T_c)$ and
$(T, \mathrm{Hull}(T))$ are distinct. -/
theorem exists_nontrivial_lesserSimplyPaired_zmod36 :
    ∃ T : TransferSystem (Multiplicative (ZMod 36)),
      (T, (⊤ : TransferSystem (Multiplicative (ZMod 36)))) ≠ (T, T.saturatedHull) ∧
        IsLesserSimplyPaired T := by
  let e := transferSystemOrderIsoGrid (G := Multiplicative (ZMod 36))
    Nat.prime_two Nat.prime_three (by decide) natCard_multiplicative_zmod_36
  refine ⟨e.symm twoCompLspEx, ?_, ?_⟩
  · intro heq
    have hconn : IsConnected (e.symm twoCompLspEx) :=
      (saturatedHull_eq_top_iff_isConnected _).mp (Prod.mk.inj heq).2.symm
    have h1 : Nat.card (Component (e.symm twoCompLspEx)) = 1 :=
      (isConnected_iff_natCard_component_eq_one _).mp hconn
    have h2 : Nat.card (Component (e.symm twoCompLspEx)) = 2 := by
      rw [← natCard_latticeComponent_transferSystemOrderIsoGrid Nat.prime_two Nat.prime_three
        (by decide) natCard_multiplicative_zmod_36]
      change Nat.card (LatticeComponent (e (e.symm twoCompLspEx))) = 2
      rw [e.apply_symm_apply, natCard_component_twoCompLspEx]
    omega
  · rw [← latticeIsLesserSimplyPaired_transferSystemOrderIsoGrid_iff Nat.prime_two
      Nat.prime_three (by decide) natCard_multiplicative_zmod_36]
    change LatticeIsLesserSimplyPaired (e (e.symm twoCompLspEx))
    rw [e.apply_symm_apply]
    exact isLesserSimplyPaired_twoCompLspEx

/-- Non-vacuity witness on `Multiplicative (ZMod 36)` ($36 = 2^2 \cdot 3^2$): there exists a
two-component transfer system $T$ that is not lesser simply paired. -/
theorem exists_two_comp_not_lesserSimplyPaired_zmod36 :
    ∃ T : TransferSystem (Multiplicative (ZMod 36)),
      Nat.card (Component T) = 2 ∧ ¬ IsLesserSimplyPaired T := by
  let e := transferSystemOrderIsoGrid (G := Multiplicative (ZMod 36))
    Nat.prime_two Nat.prime_three (by decide) natCard_multiplicative_zmod_36
  refine ⟨e.symm thickRectEx, ?_, ?_⟩
  · rw [← natCard_latticeComponent_transferSystemOrderIsoGrid Nat.prime_two Nat.prime_three
      (by decide) natCard_multiplicative_zmod_36]
    change Nat.card (LatticeComponent (e (e.symm thickRectEx))) = 2
    rw [e.apply_symm_apply, natCard_component_thickRectEx]
  · rw [← latticeIsLesserSimplyPaired_transferSystemOrderIsoGrid_iff Nat.prime_two
      Nat.prime_three (by decide) natCard_multiplicative_zmod_36]
    change ¬ LatticeIsLesserSimplyPaired (e (e.symm thickRectEx))
    rw [e.apply_symm_apply]
    exact not_isLesserSimplyPaired_thickRectEx

/-- Raw relation on `Fin 3 × Fin 3` consisting of reflexivity together with the ten explicit
non-reflexive arrows of the thick-rectangle diagram (omitting $(0, 1) \to (2, 1)$). -/
def thickRectExRawRel (u v : Fin 3 × Fin 3) : Prop :=
  u = v ∨ (u, v) ∈ [((0, 0), (0, 1)), ((0, 0), (2, 0)), ((0, 0), (1, 1)), ((0, 0), (2, 1)),
    ((0, 0), (1, 0)), ((1, 0), (1, 1)), ((2, 0), (2, 1)), ((0, 1), (1, 1)),
    ((0, 2), (1, 2)), ((0, 2), (2, 2))]

@[simp]
theorem thickRectExRawRel_iff {u v : Fin 3 × Fin 3} :
    thickRectExRawRel u v ↔ u = v ∨ (u, v) ∈ [((0, 0), (0, 1)), ((0, 0), (2, 0)),
      ((0, 0), (1, 1)), ((0, 0), (2, 1)), ((0, 0), (1, 0)), ((1, 0), (1, 1)),
      ((2, 0), (2, 1)), ((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 2), (2, 2))] := by
  rfl

/-- Counterexample showing that the raw ten-arrow relation `thickRectExRawRel` fails the
restriction axiom of a grid transfer system: restricting $(0, 2) \to (2, 2)$ along $(2, 1)$ yields
$(0, 1) \to (2, 1)$, which is absent from `thickRectExRawRel`. -/
theorem not_isLatticeTransferSystem_thickRectExRawRel :
    ¬ IsLatticeTransferSystem thickRectExRawRel := by
  rw [isLatticeTransferSystem_def]
  rintro ⟨-, -, -, hres⟩
  have h02 : thickRectExRawRel (0, 2) (2, 2) := by simp
  have h01 := hres (x := (0, 2)) (y := (2, 2)) (2, 1) h02
  change thickRectExRawRel (min 0 2, min 2 1) (min 2 2, min 2 1) at h01
  simp at h01

/-- Genuine-carrier counterexample on `Subgroup (Multiplicative (ZMod 36))` ($36 = 2^2 \cdot 3^2$)
showing that transporting `thickRectExRawRel` without the restricted arrow $(0, 1) \to (2, 1)$
fails `IsTransferSystem`. -/
theorem not_isTransferSystem_thickRectExRawZMod36 :
    let eSub := IsCyclic.subgroupOrderIsoFinProd (G := Multiplicative (ZMod 36))
      Nat.prime_two Nat.prime_three (by decide)
      (by rw [Nat.card_congr Multiplicative.toAdd]; simp)
    ¬ IsTransferSystem (fun K H : Subgroup (Multiplicative (ZMod 36)) ↦
        thickRectExRawRel (eSub K) (eSub H)) := by
  intro eSub hTS
  rw [isTransferSystem_def] at hTS
  rcases hTS with ⟨-, -, -, hres, -⟩
  have h02 : thickRectExRawRel (eSub (eSub.symm (0, 2))) (eSub (eSub.symm (2, 2))) := by simp
  have h01 := hres (K := eSub.symm (0, 2)) (H := eSub.symm (2, 2)) (eSub.symm (2, 1)) h02
  rw [map_inf, map_inf, eSub.apply_symm_apply, eSub.apply_symm_apply,
    eSub.apply_symm_apply] at h01
  change thickRectExRawRel (min 0 2, min 2 1) (min 2 2, min 2 1) at h01
  simp at h01

end Papers.arxiv_2401_13523
