module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Galindo, Jessica McDonald, "On
   graphs with chromatic number and maximum degree both equal to nine", arXiv:2408.12693 (v1),
   https://arxiv.org/abs/2408.12693v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12693.ForbiddenSubstructures
public import Papers.arxiv_2408_12693.HStarFamily

import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conjecture Equivalences and Freeness of the Infinite Family `ℋ`

Formalization of Section 1's conjecture equivalences (`BorodinKostochkaConjecture`,
`CranstonRabernConjecture`, the nonexistence of `9`-vertex-critical graphs with `χ = Δ = 9`, and
the `C₅` triangle-blowup necessity example with `Δ = 8`) and Section 5's forbidden-substructure
freeness theorems for `GluedH` and `InInfiniteFamilyH` from Rachel Galindo and Jessica McDonald,
*"On graphs with chromatic number and maximum degree both equal to nine"* (`arXiv:2408.12693`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `not_isNClique_nine_of_isVertexCritical_of_maxDegree_eq_nine`,
  `borodinKostochkaConjecture_iff_no_nine_vertexCritical`,
  `cranstonRabernConjecture_of_no_nine_vertexCritical`,
  `borodinKostochkaConjecture_iff_forall_clique`: equivalence of the Borodin–Kostochka conjecture
  with both its literal `χ = Δ` clique-containment formulation and the nonexistence of finite
  `9`-vertex-critical graphs with maximum degree `9`, together with the reduction of the
  Cranston–Rabern conjecture to `9`-vertex-critical graphs.
- `c5BlowupK3`, `instDecidableRelC5BlowupK3`, `c5BlowupK3_degree`, `c5BlowupK3_maxDegree`,
  `c5BlowupK3_chromaticNumber`, `c5BlowupK3_cliqueFree_eight`: the `15`-vertex triangle blowup of
  `C₅`, showing necessity of `9 ≤ Δ` via `Δ = χ = 8` and `K₈`-freeness.
- `GluedH.not_containsR1`–`GluedH.not_containsR10`, `GluedH.not_containsQ`,
  `GluedH.not_containsS`, `GluedH.not_containsSOdd`: Section 5's `R₁–R₁₀, Q, S`-freeness lemma
  (`main.tex:764–776`) for every `GluedH cfg` (covering both readings of `S`).
- `GluedH.not_containsF`: `F`-freeness of every `GluedH cfg`.
- `inInfiniteFamilyH_properties`, `inInfiniteFamilyH_not_containsSOdd`,
  `exists_inInfiniteFamilyH_of_card_ge`: consolidated properties of every member of `ℋ` (`χ = Δ =
  9`, `8.75 < averageDegree`, non-vertex-criticality, and complete freeness from `F, R₁–R₁₀, Q,
  S`, including `ContainsSOdd`) together with arbitrarily large multi-copy witnesses retaining
  `χ = 9` after cut-vertex deletion.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (Conjecture 1, `C₅` triangle-blowup `Δ = 8` necessity example at line 87, lines
  82–100):
  `not_isNClique_nine_of_isVertexCritical_of_maxDegree_eq_nine`,
  `borodinKostochkaConjecture_iff_no_nine_vertexCritical`,
  `cranstonRabernConjecture_of_no_nine_vertexCritical`,
  `borodinKostochkaConjecture_iff_forall_clique`, `c5BlowupK3`, `c5BlowupK3_degree`,
  `c5BlowupK3_maxDegree`, `c5BlowupK3_chromaticNumber`, `c5BlowupK3_cliqueFree_eight`.
- Section 5 (`R₁–R₁₀, Q, S`-freeness lemma, `F`-freeness, and family properties,
  lines 757–779): `GluedH.not_containsR1`–`GluedH.not_containsR10`, `GluedH.not_containsQ`,
  `GluedH.not_containsS`, `GluedH.not_containsSOdd`, `GluedH.not_containsF`,
  `inInfiniteFamilyH_properties`, `inInfiniteFamilyH_not_containsSOdd`,
  `exists_inInfiniteFamilyH_of_card_ge`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2408_12693

public section

open scoped Finset

/-! ### 1. Conjecture Equivalences and Vertex-Critical Reduction -/

section ConjectureEquivalences

universe u

/-- A finite `9`-vertex-critical graph `G` with `G.maxDegree = 9` cannot contain a `9`-clique
(otherwise `G` would have only `9` vertices and hence `G.maxDegree ≤ 8`). -/
theorem not_isNClique_nine_of_isVertexCritical_of_maxDegree_eq_nine {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9) :
    G.CliqueFree 9 := by
  intro Q hQ
  have hle9 : Fintype.card V ≤ 9 := by
    by_contra hgt
    push Not at hgt
    have hfree := hG.isInducedSubgraphFree_top_fin_of_lt_card hgt
    let e : Q ≃ Fin 9 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hQ.2, Fintype.card_fin])
    let f : (⊤ : SimpleGraph (Fin 9)) ↪g G :=
      { toFun := fun i ↦ (e.symm i).1
        inj' := Subtype.val_injective.comp e.symm.injective
        map_rel_iff' := fun {i j} ↦ by
          simp only [SimpleGraph.top_adj, ne_eq]
          refine ⟨fun hadj hij ↦ G.ne_of_adj hadj (congrArg (fun k ↦ (e.symm k).1) hij), ?_⟩
          intro hij
          exact hQ.1 (e.symm i).2 (e.symm j).2
            (Subtype.val_injective.ne (e.symm.injective.ne hij)) }
    exact (SimpleGraph.isInducedSubgraphFree_iff G _).mp hfree |>.false f
  have hcard9 : Fintype.card V = 9 := le_antisymm hle9 (hQ.2 ▸ Q.card_le_univ)
  have hmax_le : G.maxDegree ≤ 8 :=
    G.maxDegree_le_of_forall_degree_le 8 fun v ↦ by
      have hlt := G.degree_lt_card_verts v
      omega
  omega

/-- The Borodin–Kostochka conjecture holds if and only if there are no finite `9`-vertex-critical
simple graphs with maximum degree `9`. -/
theorem borodinKostochkaConjecture_iff_no_nine_vertexCritical :
    SimpleGraph.BorodinKostochkaConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsVertexCritical 9 → G.maxDegree = 9 → False := by
  constructor
  · intro hBK V _ G _ hG hΔ
    have hsat :=
      (SimpleGraph.borodinKostochkaConjecture_iff_forall_fintype.{u}.mp hBK) G (by omega)
    rw [hG.chromaticNumber_eq, hΔ] at hsat
    have hmax : 9 ≤ max 8 G.cliqueNum := by exact_mod_cast hsat
    have hω : 9 ≤ G.cliqueNum := by omega
    obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨Q', hQ'Q, hQ'card⟩ := Finset.exists_subset_card_eq (hQ.2.symm ▸ hω)
    exact not_isNClique_nine_of_isVertexCritical_of_maxDegree_eq_nine hG hΔ Q'
      ⟨hQ.1.subset (Finset.coe_subset.mpr hQ'Q), hQ'card⟩
  · intro hno
    rw [SimpleGraph.borodinKostochkaConjecture_iff_forall_fintype.{u}]
    intro V _ G _
    exact SimpleGraph.satisfiesBorodinKostochka_of_no_nine_vertexCritical
      (ℋ := fun _ ↦ True) (fun _ _ ↦ trivial)
      (fun G _ _ hcrit _ hΔ _ ↦ hno G hcrit hΔ) G trivial

/-- If there are no finite `9`-vertex-critical simple graphs with maximum degree `9`, then the
Cranston–Rabern conjecture holds. -/
theorem cranstonRabernConjecture_of_no_nine_vertexCritical
    (hno : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsVertexCritical 9 → G.maxDegree = 9 → False) :
    SimpleGraph.CranstonRabernConjecture := by
  rw [SimpleGraph.cranstonRabernConjecture_iff_forall_isVertexCritical.{u}]
  intro V _ G _ hG hΔ
  exact False.elim (hno G hG hΔ)

/-- The Borodin–Kostochka conjecture is equivalent to its literal clique formulation: for every
finite graph `G` with `9 ≤ G.maxDegree` and `G.chromaticNumber = G.maxDegree`, `G` contains a
clique of size `G.maxDegree`. -/
theorem borodinKostochkaConjecture_iff_forall_clique :
    SimpleGraph.BorodinKostochkaConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        9 ≤ G.maxDegree → G.chromaticNumber = G.maxDegree →
        ∃ S : Finset V, G.IsNClique G.maxDegree S := by
  constructor
  · intro hBK V _ G _ hΔ hχ
    have hsat :=
      (SimpleGraph.borodinKostochkaConjecture_iff_forall_fintype.{u}.mp hBK) G hΔ
    rw [hχ] at hsat
    have hle : G.maxDegree ≤ max (G.maxDegree - 1) G.cliqueNum := by exact_mod_cast hsat
    have hω : G.maxDegree ≤ G.cliqueNum := by omega
    obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨S, hSQ, hScard⟩ := Finset.exists_subset_card_eq (hQ.2.symm ▸ hω)
    exact ⟨S, hQ.1.subset (Finset.coe_subset.mpr hSQ), hScard⟩
  · intro hclique
    rw [borodinKostochkaConjecture_iff_no_nine_vertexCritical.{u}]
    intro V _ G _ hcrit hΔ
    obtain ⟨S, hS⟩ :=
      hclique G (by omega) (hcrit.chromaticNumber_eq.trans (congrArg Nat.cast hΔ.symm))
    exact not_isNClique_nine_of_isVertexCritical_of_maxDegree_eq_nine hcrit hΔ S (hΔ ▸ hS)

/-- The `15`-vertex graph obtained by blowing up each vertex of `C₅` into a triangle `K₃` and each
edge of `C₅` into `K_{3,3}` (`Δ = χ = 8`, `K₈`-free), showing the necessity of `9 ≤ Δ` in the
Borodin–Kostochka conjecture. -/
@[expose] def c5BlowupK3 : SimpleGraph (Fin 5 × Fin 3) where
  Adj x y := (SimpleGraph.cycleGraph 5).Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun x h ↦
    h.elim (fun h1 ↦ (SimpleGraph.cycleGraph 5).loopless.irrefl x.1 h1) (fun ⟨_, h2⟩ ↦ h2 rfl)⟩

/-- Decidable adjacency instance for `c5BlowupK3`. -/
instance instDecidableRelC5BlowupK3 : DecidableRel c5BlowupK3.Adj := fun x y ↦
  inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 5).Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)))

private lemma c5BlowupK3_degree_aux (x : Fin 5 × Fin 3) :
    (Finset.univ.filter fun y : Fin 5 × Fin 3 ↦ c5BlowupK3.Adj x y).card = 8 := by
  fin_cases x <;> decide

/-- Every vertex of `c5BlowupK3` has degree `8`. -/
theorem c5BlowupK3_degree (x : Fin 5 × Fin 3) : c5BlowupK3.degree x = 8 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  convert c5BlowupK3_degree_aux x using 2
  ext y
  simp [SimpleGraph.mem_neighborFinset]

/-- The maximum degree of `c5BlowupK3` is `8`. -/
theorem c5BlowupK3_maxDegree : c5BlowupK3.maxDegree = 8 := by
  refine le_antisymm ?_ ?_
  · refine c5BlowupK3.maxDegree_le_of_forall_degree_le 8 fun x ↦ ?_
    rw [c5BlowupK3_degree]
  · exact (c5BlowupK3_degree (0, 0)) ▸ c5BlowupK3.degree_le_maxDegree (0, 0)

private lemma c5BlowupK3_coloring8_valid :
    ∀ x y : Fin 5 × Fin 3, c5BlowupK3.Adj x y →
      (⟨(3 * x.1.val + x.2.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) ≠
        ⟨(3 * y.1.val + y.2.val) % 8, Nat.mod_lt _ (by decide)⟩ := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

private lemma c5BlowupK3_no_indep_three :
    ∀ a b c : Fin 5 × Fin 3, a ≠ b → a ≠ c → b ≠ c →
      c5BlowupK3.Adj a b ∨ c5BlowupK3.Adj a c ∨ c5BlowupK3.Adj b c := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- The chromatic number of `c5BlowupK3` is `8`. -/
theorem c5BlowupK3_chromaticNumber : c5BlowupK3.chromaticNumber = 8 := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.Colorable.chromaticNumber_le ⟨SimpleGraph.Coloring.mk
      (fun x ↦ (⟨(3 * x.1.val + x.2.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))
      (fun {x y} hadj ↦ c5BlowupK3_coloring8_valid x y hadj)⟩
  · change ((8 : ℕ) : ℕ∞) ≤ c5BlowupK3.chromaticNumber
    rw [SimpleGraph.le_chromaticNumber_iff_coloring]
    intro k C
    have hfiber : ∀ c : Fin k, (Finset.univ.filter fun x : Fin 5 × Fin 3 ↦ C x = c).card ≤ 2 := by
      intro c
      by_contra hgt
      have h2lt : 2 < (Finset.univ.filter fun x : Fin 5 × Fin 3 ↦ C x = c).card := by omega
      obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp h2lt
      have hca : C a = c := (Finset.mem_filter.mp ha).2
      have hcb : C b = c := (Finset.mem_filter.mp hb).2
      have hcd : C d = c := (Finset.mem_filter.mp hd).2
      rcases c5BlowupK3_no_indep_three a b d hab had hbd with h | h | h
      · exact C.valid h (hca.trans hcb.symm)
      · exact C.valid h (hca.trans hcd.symm)
      · exact C.valid h (hcb.trans hcd.symm)
    have h15 : 15 = ∑ c : Fin k, (Finset.univ.filter fun x : Fin 5 × Fin 3 ↦ C x = c).card := by
      have huniv : (Finset.univ : Finset (Fin 5 × Fin 3)).card = 15 := by decide
      rw [← huniv]
      exact Finset.card_eq_sum_card_fiberwise (t := Finset.univ) fun x _ ↦ Finset.mem_univ (C x)
    have hsum : ∑ c : Fin k, (Finset.univ.filter fun x : Fin 5 × Fin 3 ↦ C x = c).card ≤ 2 * k := by
      calc ∑ c : Fin k, (Finset.univ.filter fun x : Fin 5 × Fin 3 ↦ C x = c).card
          ≤ ∑ _c : Fin k, 2 := Finset.sum_le_sum fun c _ ↦ hfiber c
        _ = 2 * k := by simp [Nat.mul_comm]
    omega

private lemma cycleGraph5_no_triangle :
    ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      ¬ ((SimpleGraph.cycleGraph 5).Adj a b ∧
        (SimpleGraph.cycleGraph 5).Adj a c ∧ (SimpleGraph.cycleGraph 5).Adj b c) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- `c5BlowupK3` contains no `8`-clique (in fact its clique number is `6`). -/
theorem c5BlowupK3_cliqueFree_eight : c5BlowupK3.CliqueFree 8 := by
  intro S hS
  have hfst : (S.image Prod.fst).card ≤ 2 := by
    by_contra hgt
    have h2lt : 2 < (S.image Prod.fst).card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h2lt
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hc
    have hxy : c5BlowupK3.Adj x y := hS.1 hxS hyS (fun heq ↦ hab (congrArg Prod.fst heq))
    have hxz : c5BlowupK3.Adj x z := hS.1 hxS hzS (fun heq ↦ hac (congrArg Prod.fst heq))
    have hyz : c5BlowupK3.Adj y z := hS.1 hyS hzS (fun heq ↦ hbc (congrArg Prod.fst heq))
    have hxy' : (SimpleGraph.cycleGraph 5).Adj x.1 y.1 := hxy.resolve_right fun h ↦ hab h.1
    have hxz' : (SimpleGraph.cycleGraph 5).Adj x.1 z.1 := hxz.resolve_right fun h ↦ hac h.1
    have hyz' : (SimpleGraph.cycleGraph 5).Adj y.1 z.1 := hyz.resolve_right fun h ↦ hbc h.1
    exact cycleGraph5_no_triangle x.1 y.1 z.1 hab hac hbc ⟨hxy', hxz', hyz'⟩
  have hsub : S ⊆ S.image Prod.fst ×ˢ Finset.univ := fun x hx ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hx, Finset.mem_univ x.2⟩
  have hcard : S.card ≤ 6 := by
    calc S.card ≤ (S.image Prod.fst ×ˢ Finset.univ).card := Finset.card_le_card hsub
      _ = (S.image Prod.fst).card * 3 := by simp [Finset.card_product]
      _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 hfst
  have := hS.2
  omega

end ConjectureEquivalences

/-! ### 2. Structural Freeness of `GluedH` from `R₁–R₁₀`, `Q`, `S`, and `F` -/

section GluedHFreeness

open scoped Fin.CommRing

private lemma hstarPortOffset_val (i : Fin 4) : hstarPortOffset i = 33 + 16 * i.val := rfl

private lemma gluedH_nbr_lt33 {n : ℕ} (cfg : HStarGluing n)
    {x y : Fin (n + 1) × Fin 97} (hx : x.2.val < 33) (hadj : (GluedH cfg).Adj x y) :
    y.1 = x.1 ∧ HStar.Adj x.2 y.2 := by
  by_cases hxy : x.1 = y.1
  · have hxy' : y.1 = x.1 := hxy.symm
    rcases x with ⟨b, ux⟩
    rcases y with ⟨by_, uy⟩
    dsimp only at hxy hxy'
    subst hxy
    exact ⟨rfl, gluedH_adj_same_block_of_adj cfg hadj⟩
  · exfalso
    obtain ⟨i₁, _, m, hx2, _, _⟩ := gluedH_cross_adj_spec cfg hadj hxy
    have h33 : 33 ≤ x.2.val := by rw [hx2, portVertex_val]; omega
    omega

private lemma gluedH_triangle_same_block {n : ℕ} (cfg : HStarGluing n)
    {x y z : Fin (n + 1) × Fin 97} (hxy : (GluedH cfg).Adj x y)
    (hxz : (GluedH cfg).Adj x z) (hyz : (GluedH cfg).Adj y z) :
    x.1 = y.1 ∧ x.1 = z.1 := by
  by_cases hxyb : x.1 = y.1
  · refine ⟨hxyb, ?_⟩
    by_contra hxzb
    have hzy : (GluedH cfg).Adj z y := hyz.symm
    have hzx : (GluedH cfg).Adj z x := hxz.symm
    have hyne : y.1 ≠ z.1 := hxyb ▸ hxzb
    have hxne : x.1 ≠ z.1 := hxzb
    exact hxy.ne (gluedH_cross_nbr_unique cfg hzx hzy hxne hyne)
  · exfalso
    by_cases hxzb : x.1 = z.1
    · have hyz' : (GluedH cfg).Adj y z := hyz
      have hyx' : (GluedH cfg).Adj y x := hxy.symm
      have hzxy := gluedH_cross_nbr_unique cfg hyx' hyz' hxyb (hxzb ▸ hxyb)
      exact hxz.ne hzxy
    · exact hyz.ne (gluedH_cross_nbr_unique cfg hxy hxz (Ne.symm hxyb) (Ne.symm hxzb))

private lemma prod_eq_fst {α β : Type*} {p : α × β} {a : α} (h : p.1 = a) :
    p = (a, p.2) := Prod.ext h rfl

private lemma prod_eq_pair {α β : Type*} {p : α × β} {a : α} {b : β}
    (h1 : p.1 = a) (h2 : p.2 = b) : p = (a, b) := Prod.ext h1 h2

private lemma fin_val_eq_one_ne_two {N : ℕ} [NeZero N] (hN : 5 ≤ N) {a : Fin N}
    (h : a = 2 ∨ a = -2) : a.val ≠ 1 := by
  intro ha1
  have ha_eq : a = 1 := Fin.ext (ha1.trans (Nat.mod_eq_of_lt (by omega)).symm)
  rcases h with rfl | hneg
  · have hv := congrArg Fin.val ha_eq
    change 2 % N = 1 % N at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have h3 : (3 : Fin N) = 0 := calc
      (3 : Fin N) = 2 + 1 := by ring
      _ = 2 + (-2) := by rw [← ha_eq, hneg]
      _ = 0 := by ring
    have hv := congrArg Fin.val h3
    change 3 % N = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega

private lemma fin_val_eq_one_ne_three {N : ℕ} [NeZero N] (hN : 5 ≤ N) {a : Fin N}
    (h : a = 3 ∨ a = -3) : a.val ≠ 1 := by
  intro ha1
  have ha_eq : a = 1 := Fin.ext (ha1.trans (Nat.mod_eq_of_lt (by omega)).symm)
  rcases h with rfl | hneg
  · have hv := congrArg Fin.val ha_eq
    change 3 % N = 1 % N at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have h4 : (4 : Fin N) = 0 := calc
      (4 : Fin N) = 3 + 1 := by ring
      _ = 3 + (-3) := by rw [← ha_eq, hneg]
      _ = 0 := by ring
    have hv := congrArg Fin.val h4
    change 4 % N = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega

private lemma cycle_adj_succ {N : ℕ} [NeZero N] (hN : 3 ≤ N) (t : Fin N) :
    (SimpleGraph.cycleGraph N).Adj t (t + 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  have h1 : t + 1 - t = (1 : Fin N) := by ring
  rw [h1]
  change 1 % N = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma cycle_adj_pred {N : ℕ} [NeZero N] (hN : 3 ≤ N) (t : Fin N) :
    (SimpleGraph.cycleGraph N).Adj t (t - 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  left
  have h1 : t - (t - 1) = (1 : Fin N) := by ring
  rw [h1]
  change 1 % N = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma cycle_step_ne {N : ℕ} [NeZero N] (hN : 5 ≤ N) (t : Fin N) :
    t - 1 ≠ t + 1 ∧ t - 1 ≠ t + 2 ∧ t ≠ t + 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : (2 : Fin N) = 0 := calc
      (2 : Fin N) = (t + 1) - (t - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
    have hv := congrArg Fin.val h2
    change 2 % N = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have h3 : (3 : Fin N) = 0 := calc
      (3 : Fin N) = (t + 2) - (t - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
    have hv := congrArg Fin.val h3
    change 3 % N = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have h2 : (2 : Fin N) = 0 := calc
      (2 : Fin N) = (t + 2) - t := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
    have hv := congrArg Fin.val h2
    change 2 % N = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega

private lemma cycle_not_adj_step2 {m : ℕ} (hm : 1 ≤ m) (t : Fin (2 * m + 3)) :
    ¬ (SimpleGraph.cycleGraph (2 * m + 3)).Adj (t - 1) (t + 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub1 : (t - 1) - (t + 1) = -(2 : Fin (2 * m + 3)) := by ring
  have hsub2 : (t + 1) - (t - 1) = (2 : Fin (2 * m + 3)) := by ring
  rw [hsub1, hsub2]
  rintro (h | h)
  · exact fin_val_eq_one_ne_two (by omega) (Or.inr rfl) h
  · exact fin_val_eq_one_ne_two (by omega) (Or.inl rfl) h

private lemma cycle_not_adj_step3 {m : ℕ} (hm : 1 ≤ m) (t : Fin (2 * m + 3)) :
    ¬ (SimpleGraph.cycleGraph (2 * m + 3)).Adj (t - 1) (t + 2) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub1 : (t - 1) - (t + 2) = -(3 : Fin (2 * m + 3)) := by ring
  have hsub2 : (t + 2) - (t - 1) = (3 : Fin (2 * m + 3)) := by ring
  rw [hsub1, hsub2]
  rintro (h | h)
  · exact fin_val_eq_one_ne_three (by omega) (Or.inr rfl) h
  · exact fin_val_eq_one_ne_three (by omega) (Or.inl rfl) h

private def revCycleAt {N : ℕ} [NeZero N] (c : Fin N) :
    SimpleGraph.cycleGraph N ↪g SimpleGraph.cycleGraph N where
  toFun i := c - i
  inj' := fun i j hij ↦ by
    have hsub : c - (c - i) = c - (c - j) := congrArg (c - ·) hij
    have hi : c - (c - i) = i := sub_sub_cancel c i
    have hj : c - (c - j) = j := sub_sub_cancel c j
    exact hi.symm.trans (hsub.trans hj)
  map_rel_iff' := fun {i j} ↦ by
    change (SimpleGraph.cycleGraph N).Adj (c - i) (c - j) ↔ (SimpleGraph.cycleGraph N).Adj i j
    rw [SimpleGraph.cycleGraph_adj', SimpleGraph.cycleGraph_adj']
    have h1 : (c - i) - (c - j) = j - i := by ring
    have h2 : (c - j) - (c - i) = i - j := by ring
    rw [h1, h2, or_comm]

private lemma gluedH_cycle_ge9_of_cut {n m : ℕ} (cfg : HStarGluing n) (hm : 1 ≤ m)
    (e : SimpleGraph.cycleGraph (2 * m + 3) ↪g GluedH cfg)
    {t : Fin (2 * m + 3)} {b : Fin (n + 1)}
    (ht : e t = (b, 8)) (ht1 : e (t + 1) = (b, 9)) : False := by
  let cutLeft : Fin (n + 1) × Fin 97 → Bool := fun x ↦ decide (x.1 = b ∧ x.2.val ≤ 8)
  have hcut_edge : ∀ {x y : Fin (n + 1) × Fin 97},
      cutLeft x = false → cutLeft y = true → (GluedH cfg).Adj x y →
      y = (b, 8) ∧ x = (b, 9) := by
    intro x y hxf hyt hadj
    simp only [cutLeft, decide_eq_true_eq, decide_eq_false_iff_not, not_and, not_le] at hxf hyt
    obtain ⟨hxb, hyx⟩ := gluedH_nbr_lt33 cfg (by omega) hadj.symm
    have hyx' : HStar.Adj y.2 x.2 := hyx
    rw [hstar_adj_le8_iff hyt.2] at hyx'
    have hxb' : x.1 = b := hxb.trans hyt.1
    have hgt8 := hxf hxb'
    rcases hyx' with ⟨hle8, _⟩ | ⟨hy8, hx9⟩
    · omega
    · exact ⟨Prod.ext hyt.1 (Fin.ext hy8), Prod.ext hxb' (Fin.ext hx9)⟩
  let step : ℕ → Fin (2 * m + 3) := fun j ↦
    t + ⟨j % (2 * m + 3), Nat.mod_lt _ (by omega)⟩
  let S : Finset ℕ := (Finset.Icc 1 (2 * m + 3)).filter (fun j ↦ cutLeft (e (step j)) = true)
  have hNS : 2 * m + 3 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
    have hstN : step (2 * m + 3) = t := by
      dsimp [step]
      have hmod : (⟨(2 * m + 3) % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * m + 3)) = 0 := by
        apply Fin.ext; simp
      rw [hmod, add_zero]
    rw [hstN, ht]
    simp [cutLeft]
  let j₀ := S.min' ⟨2 * m + 3, hNS⟩
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S ⟨2 * m + 3, hNS⟩
  have hj₀_icc : 1 ≤ j₀ ∧ j₀ ≤ 2 * m + 3 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1
  have hj₀_cut : cutLeft (e (step j₀)) = true := (Finset.mem_filter.mp hj₀_mem).2
  have h1_not : 1 ∉ S := by
    intro h1S
    have h1cut := (Finset.mem_filter.mp h1S).2
    have hst1 : step 1 = t + 1 := by
      apply Fin.ext
      simp [step, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 3)]
    rw [hst1, ht1] at h1cut
    simp [cutLeft] at h1cut
  have hj₀_ge2 : 2 ≤ j₀ := by
    rcases Nat.eq_or_lt_of_le hj₀_icc.1 with h1 | hgt
    · exact absurd (h1 ▸ hj₀_mem) h1_not
    · exact hgt
  have hj₁_not : j₀ - 1 ∉ S := fun h ↦
    Nat.not_le_of_gt (Nat.sub_lt (by omega) (by omega)) (Finset.min'_le S (j₀ - 1) h)
  have hj₁_cut : cutLeft (e (step (j₀ - 1))) = false := by
    have hmem : j₀ - 1 ∈ Finset.Icc 1 (2 * m + 3) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    cases hc : cutLeft (e (step (j₀ - 1)))
    · rfl
    · exfalso; exact hj₁_not (Finset.mem_filter.mpr ⟨hmem, hc⟩)
  have hstep_adj : (SimpleGraph.cycleGraph (2 * m + 3)).Adj (step (j₀ - 1)) (step j₀) := by
    have hsucc : step (j₀ - 1) + 1 = step j₀ := by
      dsimp [step]
      rw [add_assoc]
      congr 1
      apply Fin.ext
      change ((j₀ - 1) % (2 * m + 3) + 1 % (2 * m + 3)) % (2 * m + 3) = j₀ % (2 * m + 3)
      rw [← Nat.add_mod, Nat.sub_add_cancel (by omega)]
    rw [← hsucc]
    exact cycle_adj_succ (by omega) (step (j₀ - 1))
  have hadj_e := e.map_rel_iff.mpr hstep_adj
  obtain ⟨he_j₀, he_j₁⟩ := hcut_edge hj₁_cut hj₀_cut hadj_e
  have h_eq0 : step j₀ = t := e.injective (he_j₀.trans ht.symm)
  have h_eq1 : step (j₀ - 1) = t + 1 := e.injective (he_j₁.trans ht1.symm)
  have hmod0 : j₀ % (2 * m + 3) = 0 := by
    have h0 : (⟨j₀ % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 3)) = 0 :=
      add_left_cancel (h_eq0.trans (add_zero t).symm)
    exact congrArg Fin.val h0
  have hj₀_eq : j₀ = 2 * m + 3 := by
    have hdvd : (2 * m + 3) ∣ j₀ := Nat.dvd_of_mod_eq_zero hmod0
    exact Nat.le_antisymm hj₀_icc.2 (Nat.le_of_dvd (by omega) hdvd)
  have hmod1 : j₀ - 1 = 1 := by
    have h1 : (⟨(j₀ - 1) % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 3)) = 1 :=
      add_left_cancel h_eq1
    have hv := congrArg Fin.val h1
    change (j₀ - 1) % (2 * m + 3) = 1 % (2 * m + 3) at hv
    rwa [Nat.mod_eq_of_lt (by omega : j₀ - 1 < 2 * m + 3),
      Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 3)] at hv
  omega

private lemma gluedH_cycle_ge9 {n m : ℕ} (cfg : HStarGluing n) (hm : 1 ≤ m)
    (e : SimpleGraph.cycleGraph (2 * m + 3) ↪g GluedH cfg) (t : Fin (2 * m + 3)) :
    9 ≤ (e t).2.val := by
  by_contra hlt
  have hle8 : (e t).2.val ≤ 8 := by omega
  have hl := e.map_rel_iff.mpr (cycle_adj_pred (by omega) t)
  have hr := e.map_rel_iff.mpr (cycle_adj_succ (by omega) t)
  obtain ⟨hbl, hadjl⟩ := gluedH_nbr_lt33 cfg (by omega) hl
  obtain ⟨hbr, hadjr⟩ := gluedH_nbr_lt33 cfg (by omega) hr
  rw [hstar_adj_le8_iff hle8] at hadjl hadjr
  rcases hadjl with ⟨hl8, _⟩ | ⟨ht8, hl9⟩
  · rcases hadjr with ⟨hr8, _⟩ | ⟨ht8, hr9⟩
    · have hadj_lr : (GluedH cfg).Adj (e (t - 1)) (e (t + 1)) := by
        rw [prod_eq_fst hbl, prod_eq_fst hbr,
          gluedH_adj_same_block_of_lt33 cfg (e t).1 (by omega), hstar_adj_le8_iff hl8]
        left
        refine ⟨hr8, fun heq ↦ (cycle_step_ne (by omega) t).1 (e.injective ?_)⟩
        exact Prod.ext (hbl.trans hbr.symm) heq
      exact cycle_not_adj_step2 hm t (e.map_rel_iff.mp hadj_lr)
    · exact gluedH_cycle_ge9_of_cut cfg hm e
        (Prod.ext rfl (Fin.ext ht8)) (Prod.ext hbr (Fin.ext hr9))
  · let e' := e.comp (revCycleAt (2 * t))
    have he'0 : e' t = ((e t).1, 8) := by
      have h2t : 2 * t - t = t := by ring
      change e (2 * t - t) = _
      rw [h2t]
      exact Prod.ext rfl (Fin.ext ht8)
    have he'1 : e' (t + 1) = ((e t).1, 9) := by
      have h2t1 : 2 * t - (t + 1) = t - 1 := by ring
      change e (2 * t - (t + 1)) = _
      rw [h2t1]
      exact Prod.ext hbl (Fin.ext hl9)
    exact gluedH_cycle_ge9_of_cut cfg hm e' he'0 he'1

private lemma hstar_adj_9_16 {u v : Fin 97} (hu1 : 9 ≤ u.val) (hu2 : u.val ≤ 16)
    (hv1 : 9 ≤ v.val) (hv2 : v.val ≤ 16) (hne : u ≠ v) : HStar.Adj u v := by
  by_cases hu9 : u.val = 9
  · have hu_eq : u = 9 := Fin.ext hu9
    rw [hu_eq, hstar_adj_nine_iff]
    right
    have hvne : v.val ≠ 9 := fun h ↦ hne (hu_eq.trans (Fin.ext h).symm)
    omega
  · by_cases hu16 : u.val = 16
    · have hu_eq : u = 16 := Fin.ext hu16
      rw [hu_eq, hstar_adj_16_iff]
      left
      have hvne : v.val ≠ 16 := fun h ↦ hne (hu_eq.trans (Fin.ext h).symm)
      omega
    · rw [hstar_adj_ten_fifteen_iff (by omega) (by omega)]
      left
      exact ⟨hv1, hv2, hne⟩

private lemma hstar_nbr_9_16_spec {u v : Fin 97} (hu1 : 9 ≤ u.val) (hu2 : u.val ≤ 16)
    (hv9 : 9 ≤ v.val) (hadj : HStar.Adj u v) : v.val ≤ 20 := by
  by_cases hu9 : u.val = 9
  · have hu_eq : u = 9 := Fin.ext hu9
    rw [hu_eq, hstar_adj_nine_iff] at hadj
    omega
  · by_cases hu16 : u.val = 16
    · have hu_eq : u = 16 := Fin.ext hu16
      rw [hu_eq, hstar_adj_16_iff] at hadj
      omega
    · rw [hstar_adj_ten_fifteen_iff (by omega) (by omega)] at hadj
      omega

private lemma gluedH_cycle_ge17 {n m : ℕ} (cfg : HStarGluing n) (hm : 1 ≤ m)
    (e : SimpleGraph.cycleGraph (2 * m + 3) ↪g GluedH cfg) (t : Fin (2 * m + 3)) :
    17 ≤ (e t).2.val := by
  have step_nbr : ∀ (f : SimpleGraph.cycleGraph (2 * m + 3) ↪g GluedH cfg)
      (s s' : Fin (2 * m + 3)),
      (SimpleGraph.cycleGraph (2 * m + 3)).Adj s s' →
      9 ≤ (f s).2.val → (f s).2.val ≤ 16 →
      (f s').1 = (f s).1 ∧ 9 ≤ (f s').2.val ∧ (f s').2.val ≤ 20 := by
    intro f s s' hadj hs9 hs16
    obtain ⟨hb, hadjH⟩ := gluedH_nbr_lt33 cfg (by omega) (f.map_rel_iff.mpr hadj)
    have hs'9 := gluedH_cycle_ge9 cfg hm f s'
    exact ⟨hb, hs'9, hstar_nbr_9_16_spec hs9 hs16 hs'9 hadjH⟩
  have hsplit : ∀ (f : SimpleGraph.cycleGraph (2 * m + 3) ↪g GluedH cfg)
      (s : Fin (2 * m + 3)),
      9 ≤ (f s).2.val → (f s).2.val ≤ 16 →
      ((f (s - 1)).2.val ≤ 16 ∧ 17 ≤ (f (s + 1)).2.val) ∨
        (17 ≤ (f (s - 1)).2.val ∧ (f (s + 1)).2.val ≤ 16) := by
    intro f s hs9 hs16
    obtain ⟨hbl, hl9, hl20⟩ := step_nbr f s (s - 1) (cycle_adj_pred (by omega) s) hs9 hs16
    obtain ⟨hbr, hr9, hr20⟩ := step_nbr f s (s + 1) (cycle_adj_succ (by omega) s) hs9 hs16
    have hne_lr : (f (s - 1)).2 ≠ (f (s + 1)).2 := fun heq ↦
      (cycle_step_ne (by omega) s).1 (f.injective (Prod.ext (hbl.trans hbr.symm) heq))
    by_cases hl16 : (f (s - 1)).2.val ≤ 16
    · by_cases hr16 : (f (s + 1)).2.val ≤ 16
      · exfalso
        have hadj_f : (GluedH cfg).Adj (f (s - 1)) (f (s + 1)) := by
          rw [prod_eq_fst hbl, prod_eq_fst hbr,
            gluedH_adj_same_block_of_lt33 cfg (f s).1 (by omega)]
          exact hstar_adj_9_16 hl9 hl16 hr9 hr16 hne_lr
        exact cycle_not_adj_step2 hm s (f.map_rel_iff.mp hadj_f)
      · exact Or.inl ⟨hl16, by omega⟩
    · by_cases hr16 : (f (s + 1)).2.val ≤ 16
      · exact Or.inr ⟨by omega, hr16⟩
      · exfalso
        have hadj_f : (GluedH cfg).Adj (f (s - 1)) (f (s + 1)) := by
          rw [prod_eq_fst hbl, prod_eq_fst hbr,
            gluedH_adj_same_block_of_lt33 cfg (f s).1 (by omega)]
          exact hstar_adj_17_20 (by omega) hl20 (by omega) hr20 hne_lr
        exact cycle_not_adj_step2 hm s (f.map_rel_iff.mp hadj_f)
  by_contra hlt17
  have ht9 := gluedH_cycle_ge9 cfg hm e t
  have ht16 : (e t).2.val ≤ 16 := by omega
  have close_dir : ∀ (f : SimpleGraph.cycleGraph (2 * m + 3) ↪g GluedH cfg),
      9 ≤ (f t).2.val → (f t).2.val ≤ 16 →
      17 ≤ (f (t - 1)).2.val → (f (t + 1)).2.val ≤ 16 → False := by
    intro f hft9 hft16 h17_prev h16_next
    obtain ⟨hb_prev, _, h20_prev⟩ := step_nbr f t (t - 1) (cycle_adj_pred (by omega) t) hft9 hft16
    obtain ⟨hb_next, h9_next, _⟩ := step_nbr f t (t + 1) (cycle_adj_succ (by omega) t) hft9 hft16
    have hadj12c : (SimpleGraph.cycleGraph (2 * m + 3)).Adj (t + 1) (t + 2) := by
      rw [show t + 2 = t + 1 + 1 by ring]
      exact cycle_adj_succ (by omega) (t + 1)
    obtain ⟨hb2, h9_2, h20_2⟩ :=
      step_nbr f (t + 1) (t + 2) hadj12c h9_next h16_next
    have hnot_16 : ¬ (f (t + 2)).2.val ≤ 16 := by
      intro h16_2
      have hne02 : (f t).2 ≠ (f (t + 2)).2 := fun heq ↦
        (cycle_step_ne (by omega) t).2.2
          (f.injective (Prod.ext (hb2.trans hb_next).symm heq))
      have hadj02 : (GluedH cfg).Adj (f t) (f (t + 2)) := by
        rw [prod_eq_fst (hb2.trans hb_next),
          gluedH_adj_same_block_of_lt33 cfg (f t).1 (by omega)]
        exact hstar_adj_9_16 hft9 hft16 h9_2 h16_2 hne02
      have hcyc02 : (SimpleGraph.cycleGraph (2 * m + 3)).Adj ((t + 1) - 1) ((t + 1) + 1) := by
        rw [show (t + 1) - 1 = t by ring, show (t + 1) + 1 = t + 2 by ring]
        exact f.map_rel_iff.mp hadj02
      exact cycle_not_adj_step2 hm (t + 1) hcyc02
    have h17_2 : 17 ≤ (f (t + 2)).2.val := by omega
    have hne_12 : (f (t - 1)).2 ≠ (f (t + 2)).2 := fun heq ↦
      (cycle_step_ne (by omega) t).2.1
        (f.injective (Prod.ext (hb_prev.trans (hb2.trans hb_next).symm) heq))
    have hadj12 : (GluedH cfg).Adj (f (t - 1)) (f (t + 2)) := by
      rw [prod_eq_fst hb_prev, prod_eq_fst (hb2.trans hb_next),
        gluedH_adj_same_block_of_lt33 cfg (f t).1 (by omega)]
      exact hstar_adj_17_20 h17_prev h20_prev h17_2 h20_2 hne_12
    exact cycle_not_adj_step3 hm t (f.map_rel_iff.mp hadj12)
  rcases hsplit e t ht9 ht16 with ⟨hl16, hr17⟩ | ⟨hl17, hr16⟩
  · let e' := e.comp (revCycleAt (2 * t))
    have h2t : 2 * t - t = t := by ring
    have h2tl : 2 * t - (t - 1) = t + 1 := by ring
    have h2tr : 2 * t - (t + 1) = t - 1 := by ring
    refine close_dir e' ?_ ?_ ?_ ?_
    · change 9 ≤ (e (2 * t - t)).2.val; rwa [h2t]
    · change (e (2 * t - t)).2.val ≤ 16; rwa [h2t]
    · change 17 ≤ (e (2 * t - (t - 1))).2.val; rwa [h2tl]
    · change (e (2 * t - (t + 1))).2.val ≤ 16; rwa [h2tr]
  · exact close_dir e ht9 ht16 hl17 hr16

private lemma gluedH_no_mono_edge_dir {n m : ℕ} (cfg : HStarGluing n) (hm : 1 ≤ m)
    (e : SimpleGraph.cycleGraph (2 * m + 3) ↪g GluedH cfg) (t : Fin (2 * m + 3))
    (hb : (e t).1 = (e (t + 1)).1)
    (hcase : ((e t).2.val = 19 ∧ (e (t + 1)).2.val = 17) ∨
      ((e t).2.val = 20 ∧ (e (t + 1)).2.val = 18) ∨
      (∃ i < 4, ∃ q < 4,
        (e t).2.val = 33 + 16 * i + 2 * q ∧
        (e (t + 1)).2.val = 33 + 16 * i + 2 * q + 1)) : False := by
  have h17_prev := gluedH_cycle_ge17 cfg hm e (t - 1)
  have h17_next := gluedH_cycle_ge17 cfg hm e (t + 2)
  have hadj_left : (GluedH cfg).Adj (e t) (e (t - 1)) :=
    e.map_rel_iff.mpr (cycle_adj_pred (by omega) t)
  have hadj_right : (GluedH cfg).Adj (e (t + 1)) (e (t + 2)) := by
    apply e.map_rel_iff.mpr
    rw [show t + 2 = t + 1 + 1 by ring]
    exact cycle_adj_succ (by omega) (t + 1)
  have hadj_left_cyc := cycle_not_adj_step2 hm t
  have hadj_right_cyc : ¬ (SimpleGraph.cycleGraph (2 * m + 3)).Adj t (t + 2) := fun hadj ↦
    cycle_not_adj_step2 hm (t + 1) (by
      rw [show (t + 1) - 1 = t by ring, show (t + 1) + 1 = t + 2 by ring]
      exact hadj)
  rcases hcase with ⟨ht19, ht17⟩ | ⟨ht20, ht18⟩ | ⟨i, hi, q, hq, htu, htv⟩
  · have ht_eq : (e t).2 = 19 := Fin.ext ht19
    have ht1_eq : (e (t + 1)).2 = 17 := Fin.ext ht17
    obtain ⟨hb_l, hadjH⟩ := gluedH_nbr_lt33 cfg (by rw [ht19]; decide) hadj_left
    rw [ht_eq] at hadjH
    have hne17 : (e (t - 1)).2.val ≠ 17 := fun h ↦
      (cycle_step_ne (by omega) t).1
        (e.injective (Prod.ext (hb_l.trans hb) (Fin.ext (h.trans ht17.symm))))
    have h17adj := hstar_17_adj_of_19_adj h17_prev hne17 hadjH
    have hbad : (GluedH cfg).Adj (e (t + 1)) (e (t - 1)) := by
      rw [prod_eq_pair hb.symm ht1_eq, prod_eq_fst hb_l,
        gluedH_adj_same_block_of_lt33 cfg (e t).1 (by decide)]
      exact h17adj
    exact hadj_left_cyc (e.map_rel_iff.mp hbad).symm
  · have ht_eq : (e t).2 = 20 := Fin.ext ht20
    have ht1_eq : (e (t + 1)).2 = 18 := Fin.ext ht18
    obtain ⟨hb_l, hadjH⟩ := gluedH_nbr_lt33 cfg (by rw [ht20]; decide) hadj_left
    rw [ht_eq] at hadjH
    have hne18 : (e (t - 1)).2.val ≠ 18 := fun h ↦
      (cycle_step_ne (by omega) t).1
        (e.injective (Prod.ext (hb_l.trans hb) (Fin.ext (h.trans ht18.symm))))
    have h18adj := hstar_18_adj_of_20_adj h17_prev hne18 hadjH
    have hbad : (GluedH cfg).Adj (e (t + 1)) (e (t - 1)) := by
      rw [prod_eq_pair hb.symm ht1_eq, prod_eq_fst hb_l,
        gluedH_adj_same_block_of_lt33 cfg (e t).1 (by decide)]
      exact h18adj
    exact hadj_left_cyc (e.map_rel_iff.mp hbad).symm
  · let b := (e t).1
    let i₄ : Fin 4 := ⟨i, hi⟩
    let q₄ : Fin 4 := ⟨q, hq⟩
    have het_eq : e t = (b, portVertex i₄ ⟨2 * q, by omega⟩) :=
      Prod.ext rfl (Fin.ext (by simp only [portVertex_val]; exact htu))
    have het1_eq : e (t + 1) = (b, portVertex i₄ ⟨2 * q + 1, by omega⟩) :=
      Prod.ext hb.symm (Fin.ext (by simp only [portVertex_val]; exact htv))
    by_cases hbl : (e (t - 1)).1 = b
    · have hadjHl : HStar.Adj ⟨33 + 16 * i + 2 * q, by omega⟩ (e (t - 1)).2 := by
        have h' : (GluedH cfg).Adj (b, ⟨33 + 16 * i + 2 * q, by omega⟩) (b, (e (t - 1)).2) := by
          rw [show (b, ⟨33 + 16 * i + 2 * q, by omega⟩) = e t from
                Prod.ext rfl (Fin.ext htu.symm),
              show (b, (e (t - 1)).2) = e (t - 1) from Prod.ext hbl.symm rfl]
          exact hadj_left
        exact gluedH_adj_same_block_of_adj cfg h'
      rcases hstar_twin_nbr_left hi hq hadjHl with htwin | hmatch | hshared
      · exfalso
        exact (cycle_step_ne (by omega) t).1
          (e.injective (Prod.ext (hbl.trans hb) (Fin.ext (htwin.trans htv.symm))))
      · have het_m : e (t - 1) =
            (b, portVertex i₄ (portMatchIndex ⟨2 * q, by omega⟩)) := by
          refine Prod.ext hbl (Fin.ext ?_)
          simp only [portVertex_val, portMatchIndex_val, i₄]
          exact hmatch
        have hfree : gluedPortMap cfg b i₄ = none := by
          cases hmap : gluedPortMap cfg b i₄ with
          | none => rfl
          | some p =>
            exfalso
            have hadj_gl := hadj_left
            rw [het_eq, het_m, gluedH_adj_same_block_iff] at hadj_gl
            exact hadj_gl.2 ⟨i₄, ⟨2 * q, by omega⟩, rfl, rfl, by simp [hmap]⟩
        have hbr : (e (t + 2)).1 = b := by
          by_contra hne
          obtain ⟨j₁, _, _, hx2, _, hmap⟩ :=
            gluedH_cross_adj_spec cfg hadj_right (fun h ↦ hne (h.symm.trans hb.symm))
          rw [het1_eq] at hx2
          obtain ⟨rfl, _⟩ := portVertex_prod_injective hx2
          have hfree' : gluedPortMap cfg (e (t + 1)).1 i₄ = none := by
            rw [← hb]; exact hfree
          rw [hfree'] at hmap
          cases hmap
        have hadjHr : HStar.Adj ⟨33 + 16 * i + 2 * q + 1, by omega⟩ (e (t + 2)).2 := by
          have h' : (GluedH cfg).Adj (b, ⟨33 + 16 * i + 2 * q + 1, by omega⟩)
              (b, (e (t + 2)).2) := by
            rw [show (b, ⟨33 + 16 * i + 2 * q + 1, by omega⟩) = e (t + 1) from
                  Prod.ext hb (Fin.ext htv.symm),
                show (b, (e (t + 2)).2) = e (t + 2) from Prod.ext hbr.symm rfl]
            exact hadj_right
          exact gluedH_adj_same_block_of_adj cfg h'
        rcases hstar_twin_nbr_right hi hq hadjHr with htwin2 | hmatch2 | hshared2
        · exfalso
          exact (cycle_step_ne (by omega) t).2.2
            (e.injective (Prod.ext hbr.symm (Fin.ext (htu.trans htwin2.symm))))
        · let q' : Fin 4 := ⟨(q + 2) % 4, Nat.mod_lt _ (by decide)⟩
          have hq'2 : (2 * q + 4) % 8 = 2 * q'.val := by dsimp [q']; omega
          have hq'21 : (2 * q + 5) % 8 = 2 * q'.val + 1 := by dsimp [q']; omega
          have hq1 : (e (t - 1)).2 = portVertex i₄ ⟨2 * q'.val, by have := q'.isLt; omega⟩ :=
            Fin.ext (by simp only [portVertex_val]; dsimp [i₄]; omega)
          have hq2 : (e (t + 2)).2 =
              portVertex i₄ ⟨2 * q'.val + 1, by have := q'.isLt; omega⟩ :=
            Fin.ext (by simp only [portVertex_val]; dsimp [i₄]; omega)
          have hbad : (GluedH cfg).Adj (e (t - 1)) (e (t + 2)) := by
            rw [prod_eq_pair hbl hq1, prod_eq_pair hbr hq2]
            exact gluedH_adj_same_block_of_twin cfg b i₄ q'
          exact cycle_not_adj_step3 hm t (e.map_rel_iff.mp hbad)
        · have hne_g : ¬ (GluedH cfg).Adj (e t) (e (t + 2)) :=
            fun hadj ↦ hadj_right_cyc (e.map_rel_iff.mp hadj)
          rw [het_eq, prod_eq_fst hbr, gluedH_adj_same_block_iff] at hne_g
          apply hne_g
          refine ⟨?_, ?_⟩
          · rw [show portVertex i₄ ⟨2 * q, by omega⟩ =
                ⟨33 + 16 * i + 2 * q, by omega⟩ from Fin.ext (by simp [portVertex_val, i₄])]
            exact hshared2
          · rintro ⟨_, _, h1, _, hsome⟩
            obtain ⟨rfl, _⟩ := portVertex_prod_injective h1
            rw [hfree] at hsome
            simp at hsome
      · have hne_g : ¬ (GluedH cfg).Adj (e (t + 1)) (e (t - 1)) :=
          fun hadj ↦ hadj_left_cyc (e.map_rel_iff.mp hadj).symm
        rw [het1_eq, prod_eq_fst hbl, gluedH_adj_same_block_iff] at hne_g
        apply hne_g
        refine ⟨?_, ?_⟩
        · rw [show portVertex i₄ ⟨2 * q + 1, by omega⟩ =
              ⟨33 + 16 * i + 2 * q + 1, by omega⟩ from
              Fin.ext (by simp only [portVertex_val]; dsimp [i₄]; omega)]
          exact hshared
        · rintro ⟨i', m', h1, h2, _⟩
          obtain ⟨rfl, hm'⟩ := portVertex_prod_injective h1
          have hv2 := congrArg Fin.val h2
          simp only [portVertex_val, portMatchIndex_val, i₄] at hv2
          have hm'_val : m'.val = 2 * q + 1 := congrArg Fin.val hm'.symm
          have h1_eq : (⟨hstarPortOffset i₄ + 2 * q₄.val, by
              rw [hstarPortOffset_val]; omega⟩ : Fin 97) =
              ⟨33 + 16 * i + 2 * q, by omega⟩ := by
            apply Fin.ext; simp only [hstarPortOffset_val, i₄, q₄]
          have h2_eq : (e (t - 1)).2 =
              ⟨hstarPortOffset i₄ + (2 * q₄.val + 5) % 8, by
                rw [hstarPortOffset_val]; omega⟩ := by
            apply Fin.ext; simp only [hstarPortOffset_val, i₄, q₄]; omega
          exact hstar_not_adj_twin_match_left i₄ q₄ (by rw [h1_eq, ← h2_eq]; exact hadjHl)
    · obtain ⟨j₁, j₂, m₁, hx2, hy2, hmap⟩ :=
        gluedH_cross_adj_spec cfg hadj_left (Ne.symm hbl)
      rw [het_eq] at hx2
      obtain ⟨rfl, rfl⟩ := portVertex_prod_injective hx2
      let b' := (e (t - 1)).1
      by_cases hbr : (e (t + 2)).1 = b
      · have hadjHr : HStar.Adj ⟨33 + 16 * i + 2 * q + 1, by omega⟩ (e (t + 2)).2 := by
          have h' : (GluedH cfg).Adj (b, ⟨33 + 16 * i + 2 * q + 1, by omega⟩)
              (b, (e (t + 2)).2) := by
            rw [show (b, ⟨33 + 16 * i + 2 * q + 1, by omega⟩) = e (t + 1) from
                  Prod.ext hb (Fin.ext htv.symm),
                show (b, (e (t + 2)).2) = e (t + 2) from Prod.ext hbr.symm rfl]
            exact hadj_right
          exact gluedH_adj_same_block_of_adj cfg h'
        rcases hstar_twin_nbr_right hi hq hadjHr with htwin2 | hmatch2 | hshared2
        · exfalso
          exact (cycle_step_ne (by omega) t).2.2
            (e.injective (Prod.ext hbr.symm (Fin.ext (htu.trans htwin2.symm))))
        · have het2_m : e (t + 2) =
              (b, portVertex i₄ (portMatchIndex ⟨2 * q + 1, by omega⟩)) := by
            refine Prod.ext hbr (Fin.ext ?_)
            simp only [portVertex_val, portMatchIndex_val, i₄]
            exact hmatch2
          have hadj_gl := hadj_right
          rw [het1_eq, het2_m, gluedH_adj_same_block_iff] at hadj_gl
          have hsome : (gluedPortMap cfg b i₄).isSome = true := by
            change (gluedPortMap cfg (e t).1 i₄).isSome = true
            rw [hmap]
            rfl
          exact hadj_gl.2 ⟨i₄, ⟨2 * q + 1, by omega⟩, rfl, rfl, hsome⟩
        · have hne_g : ¬ (GluedH cfg).Adj (e t) (e (t + 2)) :=
            fun hadj ↦ hadj_right_cyc (e.map_rel_iff.mp hadj)
          rw [het_eq, prod_eq_fst hbr, gluedH_adj_same_block_iff] at hne_g
          apply hne_g
          refine ⟨?_, ?_⟩
          · rw [show portVertex i₄ ⟨2 * q, by omega⟩ =
                ⟨33 + 16 * i + 2 * q, by omega⟩ from Fin.ext (by simp [portVertex_val, i₄])]
            exact hshared2
          · rintro ⟨i', m', h1, h2, _⟩
            obtain ⟨rfl, hm'⟩ := portVertex_prod_injective h1
            have hv2 := congrArg Fin.val h2
            simp only [portVertex_val, portMatchIndex_val, i₄] at hv2
            have hm'_val : m'.val = 2 * q := congrArg Fin.val hm'.symm
            have h1_eq : (⟨hstarPortOffset i₄ + 2 * q₄.val + 1, by
                rw [hstarPortOffset_val]; omega⟩ : Fin 97) =
                ⟨33 + 16 * i + 2 * q + 1, by omega⟩ := by
              apply Fin.ext; simp only [hstarPortOffset_val, i₄, q₄]
            have h2_eq : (e (t + 2)).2 =
                ⟨hstarPortOffset i₄ + (2 * q₄.val + 4) % 8, by
                  rw [hstarPortOffset_val]; omega⟩ := by
              apply Fin.ext; simp only [hstarPortOffset_val, i₄, q₄]; omega
            exact hstar_not_adj_twin_match_right i₄ q₄ (by rw [h1_eq, ← h2_eq]; exact hadjHr)
      · obtain ⟨k₁, k₂, m₂, hx2', hy2', hmap'⟩ :=
          gluedH_cross_adj_spec cfg hadj_right (fun h ↦ hbr (h.symm.trans hb.symm))
        rw [het1_eq] at hx2'
        obtain ⟨rfl, rfl⟩ := portVertex_prod_injective hx2'
        rw [← hb] at hmap'
        rw [hmap] at hmap'
        obtain ⟨hb_eq, hj_eq⟩ := Prod.mk.inj (Option.some.inj hmap')
        have het_l : e (t - 1) = (b', portVertex j₂ ⟨2 * q, by omega⟩) :=
          Prod.ext rfl hy2
        have het_r : e (t + 2) = (b', portVertex j₂ ⟨2 * q + 1, by omega⟩) :=
          Prod.ext hb_eq.symm (by rw [hy2', hj_eq])
        have hbad : (GluedH cfg).Adj (e (t - 1)) (e (t + 2)) := by
          rw [het_l, het_r]
          exact gluedH_adj_same_block_of_twin cfg b' j₂ q₄
        exact cycle_not_adj_step3 hm t (e.map_rel_iff.mp hbad)

private lemma gluedH_no_inducedOddCycle_ge5 {n m : ℕ} (cfg : HStarGluing n) (hm : 1 ≤ m)
    (e : SimpleGraph.cycleGraph (2 * m + 3) ↪g GluedH cfg) : False := by
  let col : Fin (2 * m + 3) → Bool := fun t ↦
    xor (blockParity cfg (e t).1) (hstarColor2 (e t).2)
  have hex : ∃ t : Fin (2 * m + 3), col t = col (t + 1) := by
    by_contra hnone
    push Not at hnone
    have hk : ∀ k : ℕ, col ⟨k % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ =
        if k % 2 = 0 then col 0 else !(col 0) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hsucc : (⟨(k + 1) % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 3)) =
            ⟨k % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ + 1 := by
          apply Fin.ext
          change (k + 1) % (2 * m + 3) = (k % (2 * m + 3) + 1 % (2 * m + 3)) % (2 * m + 3)
          rw [← Nat.add_mod]
        rw [hsucc]
        have hne := hnone ⟨k % (2 * m + 3), Nat.mod_lt _ (by omega)⟩
        have hflip : col (⟨k % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ + 1) =
            !(col ⟨k % (2 * m + 3), Nat.mod_lt _ (by omega)⟩) := by
          cases hc1 : col ⟨k % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ <;>
            cases hc2 : col (⟨k % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ + 1)
          · exfalso; exact hne (hc1.trans hc2.symm)
          · rfl
          · rfl
          · exfalso; exact hne (hc1.trans hc2.symm)
        rw [hflip, ih]
        by_cases hk2 : k % 2 = 0
        · have hk12 : (k + 1) % 2 ≠ 0 := by omega
          simp [hk2, hk12]
        · have hk12 : (k + 1) % 2 = 0 := by omega
          simp [hk2, hk12]
    have hfin := hk (2 * m + 3)
    simp at hfin
  obtain ⟨t, ht_eq⟩ := hex
  have hadj : (GluedH cfg).Adj (e t) (e (t + 1)) :=
    e.map_rel_iff.mpr (cycle_adj_succ (by omega) t)
  have hsame : (e t).1 = (e (t + 1)).1 := by
    by_contra hdiff
    have hpar := gluedH_blockParity_ne_of_adj cfg hadj hdiff
    obtain ⟨i₁, i₂, m', hx2, hy2, _⟩ := gluedH_cross_adj_spec cfg hadj hdiff
    have hc2_eq : hstarColor2 (e t).2 = hstarColor2 (e (t + 1)).2 := by
      have hx_mk : (e t).2 = ⟨hstarPortOffset i₁ + m'.val, by
          have := i₁.isLt; have := m'.isLt; rw [hstarPortOffset_val]; omega⟩ := by
        apply Fin.ext; simp only [hx2, portVertex_val, hstarPortOffset_val]
      have hy_mk : (e (t + 1)).2 = ⟨hstarPortOffset i₂ + m'.val, by
          have := i₂.isLt; have := m'.isLt; rw [hstarPortOffset_val]; omega⟩ := by
        apply Fin.ext; simp only [hy2, portVertex_val, hstarPortOffset_val]
      rw [hx_mk, hy_mk]
      exact hstarColor2_port_eq i₁ i₂ m'
    dsimp [col] at ht_eq
    rw [hc2_eq] at ht_eq
    cases hb1 : blockParity cfg (e t).1 <;> cases hb2 : blockParity cfg (e (t + 1)).1 <;>
      cases hc2 : hstarColor2 (e (t + 1)).2 <;> simp [hb1, hb2, hc2] at ht_eq hpar
  have hu17 := gluedH_cycle_ge17 cfg hm e t
  have hv17 := gluedH_cycle_ge17 cfg hm e (t + 1)
  have hadjH : HStar.Adj (e t).2 (e (t + 1)).2 := by
    rw [prod_eq_fst hsame.symm] at hadj
    exact gluedH_adj_same_block_of_adj cfg hadj
  have hcolH : hstarColor2 (e t).2 = hstarColor2 (e (t + 1)).2 := by
    dsimp [col] at ht_eq
    rw [hsame] at ht_eq
    cases hb : blockParity cfg (e (t + 1)).1 <;>
      cases h1 : hstarColor2 (e t).2 <;> cases h2 : hstarColor2 (e (t + 1)).2 <;>
      simp [hb, h1, h2] at ht_eq ⊢
  let e' := e.comp (revCycleAt (2 * t + 1))
  have he'0 : e' t = e (t + 1) := by
    change e (2 * t + 1 - t) = e (t + 1)
    rw [show 2 * t + 1 - t = t + 1 by ring]
  have he'1 : e' (t + 1) = e t := by
    change e (2 * t + 1 - (t + 1)) = e t
    rw [show 2 * t + 1 - (t + 1) = t by ring]
  rcases hstar_high_mono_edges hu17 hv17 hadjH hcolH with
      ⟨h17, h19⟩ | ⟨h19, h17⟩ | ⟨h18, h20⟩ | ⟨h20, h18⟩ | ⟨i, hi, q, hq, hlr | hrl⟩
  · exact gluedH_no_mono_edge_dir cfg hm e' t (by rw [he'0, he'1, hsame])
      (Or.inl ⟨by rw [he'0]; exact h19, by rw [he'1]; exact h17⟩)
  · exact gluedH_no_mono_edge_dir cfg hm e t hsame (Or.inl ⟨h19, h17⟩)
  · exact gluedH_no_mono_edge_dir cfg hm e' t (by rw [he'0, he'1, hsame])
      (Or.inr (Or.inl ⟨by rw [he'0]; exact h20, by rw [he'1]; exact h18⟩))
  · exact gluedH_no_mono_edge_dir cfg hm e t hsame (Or.inr (Or.inl ⟨h20, h18⟩))
  · exact gluedH_no_mono_edge_dir cfg hm e t hsame (Or.inr (Or.inr ⟨i, hi, q, hq, hlr⟩))
  · exact gluedH_no_mono_edge_dir cfg hm e' t (by rw [he'0, he'1, hsame])
      (Or.inr (Or.inr ⟨i, hi, q, hq, by rw [he'0, he'1]; exact hrl.symm⟩))

private lemma gluedH_no_low_center_on_inducedOddCycle {n : ℕ} (cfg : HStarGluing n)
    {x y z : Fin (n + 1) × Fin 97}
    (hcyc : OnInducedOddCycle (GluedH cfg) y x z)
    (hx : (GluedH cfg).degree x = 8)
    (hy : (GluedH cfg).degree y = 9)
    (hz : (GluedH cfg).degree z = 9) : False := by
  rw [GluedH.degree_eq cfg, hstar_degree_eq] at hx hy hz
  have hx_low : x.2.val < 8 ∨ (9 ≤ x.2.val ∧ x.2.val ≤ 15) := by
    by_contra hnot; simp [hnot] at hx
  have hy_high : y.2.val = 8 ∨ 16 ≤ y.2.val := by
    by_contra hnot
    have hlow : y.2.val < 8 ∨ (9 ≤ y.2.val ∧ y.2.val ≤ 15) := by omega
    simp [hlow] at hy
  have hz_high : z.2.val = 8 ∨ 16 ≤ z.2.val := by
    by_contra hnot
    have hlow : z.2.val < 8 ∨ (9 ≤ z.2.val ∧ z.2.val ≤ 15) := by omega
    simp [hlow] at hz
  have hcyc' : OnInducedOddCycle (GluedH cfg) y x z := hcyc
  obtain ⟨m, e, he0, he1, he2⟩ := hcyc
  cases m with
  | zero =>
    have hx33 : x.2.val < 33 := by omega
    obtain ⟨hby, hxyH⟩ := gluedH_nbr_lt33 cfg hx33 hcyc'.adj_left.symm
    obtain ⟨hbz, hxzH⟩ := gluedH_nbr_lt33 cfg hx33 hcyc'.adj_right
    have hyz : (GluedH cfg).Adj y z := by
      rw [← he0, ← he2]
      exact e.map_rel_iff.mpr (by decide)
    have hyzH : HStar.Adj y.2 z.2 := by
      rw [prod_eq_fst hby, prod_eq_fst hbz] at hyz
      exact gluedH_adj_same_block_of_adj cfg hyz
    have hne2 : y.2 ≠ z.2 := fun heq ↦
      hcyc'.ne_ends (Prod.ext (hby.trans hbz.symm) heq)
    rcases hx_low with hx8 | ⟨hx9, hx15⟩
    · rw [hstar_adj_le8_iff (by omega)] at hxyH hxzH
      have hy8 : y.2.val = 8 := by rcases hxyH with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hz8 : z.2.val = 8 := by rcases hxzH with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      exact hne2 (Fin.ext (hy8.trans hz8.symm))
    · have hadj16_8 : ¬ HStar.Adj 16 8 := by rw [hstar_adj_16_iff]; decide
      have hadj16_19 : ¬ HStar.Adj 16 19 := by rw [hstar_adj_16_iff]; decide
      have hadj16_20 : ¬ HStar.Adj 16 20 := by rw [hstar_adj_16_iff]; decide
      by_cases hx9e : x.2.val = 9
      · rw [show x.2 = 9 from Fin.ext hx9e, hstar_adj_nine_iff] at hxyH hxzH
        rcases hy_high with hy8 | hy16 <;> rcases hz_high with hz8 | hz16
        · exact hne2 (Fin.ext (hy8.trans hz8.symm))
        · have hz_eq : z.2 = 16 := Fin.ext (by omega)
          have hy_eq : y.2 = 8 := Fin.ext hy8
          rw [hz_eq, hy_eq] at hyzH
          exact hadj16_8 hyzH.symm
        · have hy_eq : y.2 = 16 := Fin.ext (by omega)
          have hz_eq : z.2 = 8 := Fin.ext hz8
          rw [hy_eq, hz_eq] at hyzH
          exact hadj16_8 hyzH
        · have hy_eq : y.2 = 16 := Fin.ext (by omega)
          have hz_eq : z.2 = 16 := Fin.ext (by omega)
          exact hne2 (hy_eq.trans hz_eq.symm)
      · by_cases hx12 : x.2.val ≤ 12
        · rw [hstar_adj_ten_fifteen_iff (by omega) (by omega)] at hxyH hxzH
          have hy16_19 : y.2.val = 16 ∨ y.2.val = 19 := by omega
          have hz16_19 : z.2.val = 16 ∨ z.2.val = 19 := by omega
          rcases hy16_19 with hy16 | hy19 <;> rcases hz16_19 with hz16 | hz19
          · exact hne2 (Fin.ext (hy16.trans hz16.symm))
          · rw [show y.2 = 16 from Fin.ext hy16, show z.2 = 19 from Fin.ext hz19] at hyzH
            exact hadj16_19 hyzH
          · rw [show y.2 = 19 from Fin.ext hy19, show z.2 = 16 from Fin.ext hz16] at hyzH
            exact hadj16_19 hyzH.symm
          · exact hne2 (Fin.ext (hy19.trans hz19.symm))
        · rw [hstar_adj_ten_fifteen_iff (by omega) hx15] at hxyH hxzH
          have hy16_20 : y.2.val = 16 ∨ y.2.val = 20 := by omega
          have hz16_20 : z.2.val = 16 ∨ z.2.val = 20 := by omega
          rcases hy16_20 with hy16 | hy20 <;> rcases hz16_20 with hz16 | hz20
          · exact hne2 (Fin.ext (hy16.trans hz16.symm))
          · rw [show y.2 = 16 from Fin.ext hy16, show z.2 = 20 from Fin.ext hz20] at hyzH
            exact hadj16_20 hyzH
          · rw [show y.2 = 20 from Fin.ext hy20, show z.2 = 16 from Fin.ext hz16] at hyzH
            exact hadj16_20 hyzH.symm
          · exact hne2 (Fin.ext (hy20.trans hz20.symm))
  | succ m' =>
    exact gluedH_no_inducedOddCycle_ge5 cfg (Nat.succ_pos m') e

/-- No member `GluedH cfg` contains the forbidden substructure `Q`. -/
theorem GluedH.not_containsQ {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsQ (GluedH cfg) := by
  rintro ⟨v1, v2, v3, v4, v5, v6, ⟨_, hcyc, _⟩, hd1, hd2, _, _, _, hd6⟩
  rw [GluedH.maxDegree_eq cfg] at hd1 hd2 hd6
  exact gluedH_no_low_center_on_inducedOddCycle cfg hcyc hd6 hd1 hd2

/-- No member `GluedH cfg` contains the forbidden substructure `S`. -/
theorem GluedH.not_containsS {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsS (GluedH cfg) := by
  rintro ⟨v3, v4, v5, v6, v7, v8, ⟨hnodup, hcl34, _, _⟩, hd3, hd4, _, hd6⟩
  rw [GluedH.maxDegree_eq cfg] at hd3 hd4 hd6
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨h34, _, h36, _, _⟩, ⟨_, h46, _, _⟩, _⟩
  have h36a : (GluedH cfg).Adj v3 v6 := hcl34 (by simp) (by simp) h36
  have h64a : (GluedH cfg).Adj v6 v4 := hcl34 (by simp) (by simp) (Ne.symm h46)
  have h34a : (GluedH cfg).Adj v3 v4 := hcl34 (by simp) (by simp) h34
  exact gluedH_no_low_center_on_inducedOddCycle cfg
    (onInducedOddCycle_of_triangle h36a h64a h34a) hd6 hd3 hd4

/-- No member `GluedH cfg` contains the induced-odd-cycle substructure `S` (`ContainsSOdd`). -/
theorem GluedH.not_containsSOdd {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsSOdd (GluedH cfg) := by
  rintro ⟨v1, v2, v3, v4, v5, v6, v7, ⟨_, _, hcyc, _⟩, hd3, hd4, _, hd6⟩
  rw [GluedH.maxDegree_eq cfg] at hd3 hd4 hd6
  exact gluedH_no_low_center_on_inducedOddCycle cfg hcyc hd6 hd3 hd4

/-- No member `GluedH cfg` contains the forbidden substructure `R₆`. -/
theorem GluedH.not_containsR6 {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsR6 (GluedH cfg) := by
  rintro ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, ⟨hnodup, _, hcl1, _⟩, hd3, hd4, _, hd6⟩
  rw [GluedH.maxDegree_eq cfg] at hd3 hd4 hd6
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨_, _, ⟨h34, _, h36, _⟩, ⟨_, h46, _⟩, _⟩
  have h36a : (GluedH cfg).Adj v3 v6 := hcl1 (by simp) (by simp) h36
  have h64a : (GluedH cfg).Adj v6 v4 := hcl1 (by simp) (by simp) (Ne.symm h46)
  have h34a : (GluedH cfg).Adj v3 v4 := hcl1 (by simp) (by simp) h34
  exact gluedH_no_low_center_on_inducedOddCycle cfg
    (onInducedOddCycle_of_triangle h36a h64a h34a) hd6 hd3 hd4

/-- No member `GluedH cfg` contains the forbidden substructure `R₁`. -/
theorem GluedH.not_containsR1 {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsR1 (GluedH cfg) :=
  fun h ↦ GluedH.not_containsQ cfg (containsQ_of_containsR1 h)

/-- No member `GluedH cfg` contains the forbidden substructure `R₂`. -/
theorem GluedH.not_containsR2 {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsR2 (GluedH cfg) :=
  fun h ↦ GluedH.not_containsR6 cfg (containsR6_of_containsR2 h)

/-- No member `GluedH cfg` contains the forbidden substructure `R₃`. -/
theorem GluedH.not_containsR3 {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsR3 (GluedH cfg) :=
  fun h ↦ GluedH.not_containsQ cfg (containsQ_of_containsR3 h)

/-- No member `GluedH cfg` contains the forbidden substructure `R₄`. -/
theorem GluedH.not_containsR4 {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsR4 (GluedH cfg) := by
  rintro ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, hR, hd3, hd4, hd5, _, hd6⟩
  exact GluedH.not_containsR6 cfg ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, hR, hd3, hd4, hd5, hd6⟩

/-- No member `GluedH cfg` contains the forbidden substructure `R₅`. -/
theorem GluedH.not_containsR5 {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsR5 (GluedH cfg) :=
  fun h ↦ GluedH.not_containsR6 cfg (containsR6_of_containsR5 h)

/-- No member `GluedH cfg` contains the forbidden substructure `R₇`. -/
theorem GluedH.not_containsR7 {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsR7 (GluedH cfg) := by
  rintro ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, ⟨_, hcyc, _, _⟩, hd1, hd2, hd6, _⟩
  rw [GluedH.maxDegree_eq cfg] at hd1 hd2 hd6
  exact gluedH_no_low_center_on_inducedOddCycle cfg hcyc hd6 hd1 hd2

/-- No member `GluedH cfg` contains the forbidden substructure `R₈`. -/
theorem GluedH.not_containsR8 {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsR8 (GluedH cfg) :=
  fun h ↦ GluedH.not_containsS cfg (containsS_of_containsR8 h)

/-- No member `GluedH cfg` contains the forbidden substructure `R₉`. -/
theorem GluedH.not_containsR9 {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsR9 (GluedH cfg) :=
  fun h ↦ GluedH.not_containsS cfg (containsS_of_containsR9 h)

/-- No member `GluedH cfg` contains the forbidden substructure `R₁₀`. -/
theorem GluedH.not_containsR10 {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsR10 (GluedH cfg) :=
  fun h ↦ GluedH.not_containsQ cfg (containsQ_of_containsR10 h)

/-- No member `GluedH cfg` contains the forbidden substructure `F`. -/
theorem GluedH.not_containsF {n : ℕ} (cfg : HStarGluing n) : ¬ ContainsF (GluedH cfg) := by
  rintro ⟨v1, v2, v3, v4, v5, v6, ⟨hnodup, ⟨m, e, he0, he1, he2⟩, hcl⟩,
    hd1, hd2, hd3, hd4, hd5, hd6⟩
  cases m with
  | zero =>
    rw [GluedH.maxDegree_eq cfg] at hd1 hd2 hd3 hd4 hd5 hd6
    have to_high : ∀ x : Fin (n + 1) × Fin 97,
        (GluedH cfg).degree x = 9 → x.2.val = 8 ∨ 16 ≤ x.2.val := by
      intro x hx
      rw [GluedH.degree_eq cfg, hstar_degree_eq] at hx
      by_contra hnot
      have hlow : x.2.val < 8 ∨ (9 ≤ x.2.val ∧ x.2.val ≤ 15) := by omega
      simp [hlow] at hx
    have hh1 := to_high v1 hd1
    have hh2 := to_high v2 hd2
    have hh3 := to_high v3 hd3
    have hh4 := to_high v4 hd4
    have hh5 := to_high v5 hd5
    have hh6 := to_high v6 hd6
    have hv13 : (GluedH cfg).Adj v1 v3 := by
      rw [← he0, ← he1]; exact e.map_rel_iff.mpr (by decide)
    have hv32 : (GluedH cfg).Adj v3 v2 := by
      rw [← he1, ← he2]; exact e.map_rel_iff.mpr (by decide)
    have hv12 : (GluedH cfg).Adj v1 v2 := by
      rw [← he0, ← he2]; exact e.map_rel_iff.mpr (by decide)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    rcases hnodup with ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
      ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56, _⟩
    have h34a : (GluedH cfg).Adj v3 v4 := hcl (by simp) (by simp) h34
    have h35a : (GluedH cfg).Adj v3 v5 := hcl (by simp) (by simp) h35
    have h36a : (GluedH cfg).Adj v3 v6 := hcl (by simp) (by simp) h36
    have h45a : (GluedH cfg).Adj v4 v5 := hcl (by simp) (by simp) h45
    have h46a : (GluedH cfg).Adj v4 v6 := hcl (by simp) (by simp) h46
    have h56a : (GluedH cfg).Adj v5 v6 := hcl (by simp) (by simp) h56
    obtain ⟨hb31, hb32⟩ := gluedH_triangle_same_block cfg hv13.symm hv32 hv12
    obtain ⟨hb34, hb35⟩ := gluedH_triangle_same_block cfg h34a h35a h45a
    obtain ⟨_, hb36⟩ := gluedH_triangle_same_block cfg h34a h36a h46a
    have h12_H : HStar.Adj v1.2 v2.2 := by
      rw [prod_eq_fst hb31.symm, prod_eq_fst hb32.symm] at hv12
      exact gluedH_adj_same_block_of_adj cfg hv12
    have h31_H : HStar.Adj v3.2 v1.2 := by
      rw [prod_eq_fst hb31.symm] at hv13
      exact gluedH_adj_same_block_of_adj cfg hv13.symm
    have h32_H : HStar.Adj v3.2 v2.2 := by
      rw [prod_eq_fst hb32.symm] at hv32
      exact gluedH_adj_same_block_of_adj cfg hv32
    have h34_H : HStar.Adj v3.2 v4.2 := by
      rw [prod_eq_fst hb34.symm] at h34a
      exact gluedH_adj_same_block_of_adj cfg h34a
    have h35_H : HStar.Adj v3.2 v5.2 := by
      rw [prod_eq_fst hb35.symm] at h35a
      exact gluedH_adj_same_block_of_adj cfg h35a
    have h36_H : HStar.Adj v3.2 v6.2 := by
      rw [prod_eq_fst hb36.symm] at h36a
      exact gluedH_adj_same_block_of_adj cfg h36a
    have h45_H : HStar.Adj v4.2 v5.2 := by
      rw [prod_eq_fst hb34.symm, prod_eq_fst hb35.symm] at h45a
      exact gluedH_adj_same_block_of_adj cfg h45a
    have h46_H : HStar.Adj v4.2 v6.2 := by
      rw [prod_eq_fst hb34.symm, prod_eq_fst hb36.symm] at h46a
      exact gluedH_adj_same_block_of_adj cfg h46a
    have h56_H : HStar.Adj v5.2 v6.2 := by
      rw [prod_eq_fst hb35.symm, prod_eq_fst hb36.symm] at h56a
      exact gluedH_adj_same_block_of_adj cfg h56a
    have hcl_H : HStar.IsClique {v3.2, v4.2, v5.2, v6.2} := by
      intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact h34_H
      · exact h35_H
      · exact h36_H
      · exact h34_H.symm
      · exact absurd rfl hxy
      · exact h45_H
      · exact h46_H
      · exact h35_H.symm
      · exact h45_H.symm
      · exact absurd rfl hxy
      · exact h56_H
      · exact h36_H.symm
      · exact h46_H.symm
      · exact h56_H.symm
      · exact absurd rfl hxy
    have h12_2 : v1.2 ≠ v2.2 := fun h ↦ h12 (Prod.ext (hb31.symm.trans hb32) h)
    have h13_2 : v1.2 ≠ v3.2 := fun h ↦ h13 (Prod.ext hb31.symm h)
    have h14_2 : v1.2 ≠ v4.2 := fun h ↦ h14 (Prod.ext (hb31.symm.trans hb34) h)
    have h15_2 : v1.2 ≠ v5.2 := fun h ↦ h15 (Prod.ext (hb31.symm.trans hb35) h)
    have h16_2 : v1.2 ≠ v6.2 := fun h ↦ h16 (Prod.ext (hb31.symm.trans hb36) h)
    have h23_2 : v2.2 ≠ v3.2 := fun h ↦ h23 (Prod.ext hb32.symm h)
    have h24_2 : v2.2 ≠ v4.2 := fun h ↦ h24 (Prod.ext (hb32.symm.trans hb34) h)
    have h25_2 : v2.2 ≠ v5.2 := fun h ↦ h25 (Prod.ext (hb32.symm.trans hb35) h)
    have h26_2 : v2.2 ≠ v6.2 := fun h ↦ h26 (Prod.ext (hb32.symm.trans hb36) h)
    have h34_2 : v3.2 ≠ v4.2 := fun h ↦ h34 (Prod.ext hb34 h)
    have h35_2 : v3.2 ≠ v5.2 := fun h ↦ h35 (Prod.ext hb35 h)
    have h36_2 : v3.2 ≠ v6.2 := fun h ↦ h36 (Prod.ext hb36 h)
    have h45_2 : v4.2 ≠ v5.2 := fun h ↦ h45 (Prod.ext (hb34.symm.trans hb35) h)
    have h46_2 : v4.2 ≠ v6.2 := fun h ↦ h46 (Prod.ext (hb34.symm.trans hb36) h)
    have h56_2 : v5.2 ≠ v6.2 := fun h ↦ h56 (Prod.ext (hb35.symm.trans hb36) h)
    have hnodup_2 : [v1.2, v2.2, v3.2, v4.2, v5.2, v6.2].Nodup := by
      simp [h12_2, h13_2, h14_2, h15_2, h16_2, h23_2, h24_2, h25_2, h26_2,
        h34_2, h35_2, h36_2, h45_2, h46_2, h56_2]
    exact hstar_no_high_triangle_and_K4 hnodup_2 hh1 hh2 hh3 hh4 hh5 hh6 h12_H h31_H h32_H hcl_H
  | succ m' =>
    exact gluedH_no_inducedOddCycle_ge5 cfg (Nat.succ_pos m') e

end GluedHFreeness

/-! ### 3. Properties of `InInfiniteFamilyH` and Arbitrarily Large Witnesses -/

section InfiniteFamilyTheorems

private lemma isClique_three_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {a b c : V} (h : G.IsClique {a, b, c}) : H.IsClique {φ a, φ b, φ c} := by
  intro x hx y hy hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact absurd rfl hne
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact absurd rfl hne

private lemma isClique_four_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {a b c d : V} (h : G.IsClique {a, b, c, d}) :
    H.IsClique {φ a, φ b, φ c, φ d} := by
  intro x hx y hy hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact absurd rfl hne
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact absurd rfl hne
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact φ.map_rel_iff.mpr (h (by simp) (by simp) fun heq ↦ hne (congrArg φ heq))
  · exact absurd rfl hne

private lemma onInducedOddCycle_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {a b c : V} (h : OnInducedOddCycle G a b c) :
    OnInducedOddCycle H (φ a) (φ b) (φ c) := by
  obtain ⟨m, e, rfl, rfl, rfl⟩ := h
  exact ⟨m, e.trans φ.toRelEmbedding, rfl, rfl, rfl⟩

private lemma isRConfig_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (h : IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9) :
    IsRConfig H (φ v1) (φ v2) (φ v3) (φ v4) (φ v5) (φ v6) (φ v7) (φ v8) (φ v9) := by
  obtain ⟨hnodup, hcyc, hcl1, hcl2⟩ := h
  exact ⟨hnodup.map φ.injective, onInducedOddCycle_map φ hcyc,
    isClique_four_iso φ hcl1, isClique_four_iso φ hcl2⟩

/-- Every graph `G` in `InInfiniteFamilyH` satisfies `χ(G) = Δ(G) = 9`, `8.75 < G.averageDegree`,
`¬ G.IsVertexCritical 9`, and contains none of `F, R₁–R₁₀, Q, S`. -/
theorem inInfiniteFamilyH_properties {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : InInfiniteFamilyH G) :
    G.chromaticNumber = 9 ∧
    G.maxDegree = 9 ∧
    (35 : ℝ) / 4 < G.averageDegree ∧
    ¬ G.IsVertexCritical 9 ∧
    ¬ ContainsF G ∧
    ¬ ContainsR1 G ∧ ¬ ContainsR2 G ∧ ¬ ContainsR3 G ∧ ¬ ContainsR4 G ∧ ¬ ContainsR5 G ∧
    ¬ ContainsR6 G ∧ ¬ ContainsR7 G ∧ ¬ ContainsR8 G ∧ ¬ ContainsR9 G ∧ ¬ ContainsR10 G ∧
    ¬ ContainsQ G ∧ ¬ ContainsS G := by
  obtain ⟨n, cfg, ⟨φ⟩⟩ := hG
  have hχ : G.chromaticNumber = 9 :=
    (SimpleGraph.chromaticNumber_congr φ).trans (GluedH.chromaticNumber_eq cfg)
  have hΔ : G.maxDegree = 9 := φ.maxDegree_eq.trans (GluedH.maxDegree_eq cfg)
  have havg : (35 : ℝ) / 4 < G.averageDegree :=
    φ.averageDegree_eq ▸ GluedH.averageDegree_gt cfg
  have hncrit : ¬ G.IsVertexCritical 9 := fun hc ↦
    GluedH.not_isVertexCritical cfg (φ.isVertexCritical_iff.mp hc)
  have hdeg : ∀ u : V, (GluedH cfg).degree (φ u) = G.degree u := fun u ↦ φ.degree_eq u
  have hmax : (GluedH cfg).maxDegree = G.maxDegree := φ.maxDegree_eq.symm
  have hF : ¬ ContainsF G := by
    rintro ⟨v1, v2, v3, v4, v5, v6, ⟨hnodup, hcyc, hcl⟩, hd1, hd2, hd3, hd4, hd5, hd6⟩
    exact GluedH.not_containsF cfg
      ⟨φ v1, φ v2, φ v3, φ v4, φ v5, φ v6,
        ⟨hnodup.map φ.injective, onInducedOddCycle_map φ hcyc, isClique_four_iso φ hcl⟩,
        by rw [hdeg, hd1, hmax], by rw [hdeg, hd2, hmax], by rw [hdeg, hd3, hmax],
        by rw [hdeg, hd4, hmax], by rw [hdeg, hd5, hmax], by rw [hdeg, hd6, hmax]⟩
  have hR6 : ¬ ContainsR6 G := by
    rintro ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, hR, hd3, hd4, hd5, hd6⟩
    exact GluedH.not_containsR6 cfg
      ⟨φ v1, φ v2, φ v3, φ v4, φ v5, φ v6, φ v7, φ v8, φ v9, isRConfig_map φ hR,
        by rw [hdeg, hd3, hmax], by rw [hdeg, hd4, hmax],
        by rw [hdeg, hd5, hmax], by rw [hdeg, hd6, hmax]⟩
  have hR4 : ¬ ContainsR4 G := by
    rintro ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, hR, hd3, hd4, hd5, _, hd6⟩
    exact hR6 ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, hR, hd3, hd4, hd5, hd6⟩
  have hR7 : ¬ ContainsR7 G := by
    rintro ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, hR, hd1, hd2, hd6, hd7⟩
    exact GluedH.not_containsR7 cfg
      ⟨φ v1, φ v2, φ v3, φ v4, φ v5, φ v6, φ v7, φ v8, φ v9, isRConfig_map φ hR,
        by rw [hdeg, hd1, hmax], by rw [hdeg, hd2, hmax],
        by rw [hdeg, hd6, hmax], by rw [hdeg, hd7, hmax]⟩
  have hQ : ¬ ContainsQ G := by
    rintro ⟨v1, v2, v3, v4, v5, v6, ⟨hnodup, hcyc, hcl⟩, hd1, hd2, hd3, hd4, hd5, hd6⟩
    exact GluedH.not_containsQ cfg
      ⟨φ v1, φ v2, φ v3, φ v4, φ v5, φ v6,
        ⟨hnodup.map φ.injective, onInducedOddCycle_map φ hcyc, isClique_four_iso φ hcl⟩,
        by rw [hdeg, hd1, hmax], by rw [hdeg, hd2, hmax], by rw [hdeg, hd3, hmax],
        by rw [hdeg, hd4, hmax], by rw [hdeg, hd5, hmax], by rw [hdeg, hd6, hmax]⟩
  have hS : ¬ ContainsS G := by
    rintro ⟨v3, v4, v5, v6, v7, v8, ⟨hnodup, hcl1, hcl2, hcl3⟩, hd3, hd4, hd5, hd6⟩
    exact GluedH.not_containsS cfg
      ⟨φ v3, φ v4, φ v5, φ v6, φ v7, φ v8,
        ⟨hnodup.map φ.injective, isClique_three_iso φ hcl1,
          isClique_three_iso φ hcl2, isClique_three_iso φ hcl3⟩,
        by rw [hdeg, hd3, hmax], by rw [hdeg, hd4, hmax],
        by rw [hdeg, hd5, hmax], by rw [hdeg, hd6, hmax]⟩
  exact ⟨hχ, hΔ, havg, hncrit, hF,
    fun h ↦ hQ (containsQ_of_containsR1 h),
    fun h ↦ hR6 (containsR6_of_containsR2 h),
    fun h ↦ hQ (containsQ_of_containsR3 h),
    hR4,
    fun h ↦ hR6 (containsR6_of_containsR5 h),
    hR6, hR7,
    fun h ↦ hS (containsS_of_containsR8 h),
    fun h ↦ hS (containsS_of_containsR9 h),
    fun h ↦ hQ (containsQ_of_containsR10 h),
    hQ, hS⟩

/-- Every graph `G` in `InInfiniteFamilyH` also avoids `ContainsSOdd`. -/
theorem inInfiniteFamilyH_not_containsSOdd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : InInfiniteFamilyH G) : ¬ ContainsSOdd G := by
  obtain ⟨n, cfg, ⟨φ⟩⟩ := hG
  rintro ⟨v1, v2, v3, v4, v5, v6, v7, ⟨hnodup, hc1, hc2, hc3⟩, hd3, hd4, hd5, hd6⟩
  have hdeg : ∀ u : V, (GluedH cfg).degree (φ u) = G.degree u := fun u ↦ φ.degree_eq u
  have hmax : (GluedH cfg).maxDegree = G.maxDegree := φ.maxDegree_eq.symm
  exact GluedH.not_containsSOdd cfg
    ⟨φ v1, φ v2, φ v3, φ v4, φ v5, φ v6, φ v7,
      ⟨hnodup.map φ.injective, onInducedOddCycle_map φ hc1,
        onInducedOddCycle_map φ hc2, onInducedOddCycle_map φ hc3⟩,
      by rw [hdeg, hd3, hmax], by rw [hdeg, hd4, hmax],
      by rw [hdeg, hd5, hmax], by rw [hdeg, hd6, hmax]⟩

/-- For every `N : ℕ`, there exists a multi-copy member `GluedH cfg` (`0 < n`) of
`InInfiniteFamilyH` with at least `N` vertices, satisfying all properties of
`inInfiniteFamilyH_properties` and retaining chromatic number `9` after deleting any copy's cut
vertex `(b, 8)`. -/
theorem exists_inInfiniteFamilyH_of_card_ge (N : ℕ) :
    ∃ (n : ℕ) (cfg : HStarGluing n),
      0 < n ∧
      N ≤ Fintype.card (Fin (n + 1) × Fin 97) ∧
      InInfiniteFamilyH (GluedH cfg) ∧
      (GluedH cfg).chromaticNumber = 9 ∧
      (GluedH cfg).maxDegree = 9 ∧
      (35 : ℝ) / 4 < (GluedH cfg).averageDegree ∧
      ¬ (GluedH cfg).IsVertexCritical 9 ∧
      (∀ b : Fin (n + 1),
        ((GluedH cfg).induce ({(b, (8 : Fin 97))}ᶜ :
          Set (Fin (n + 1) × Fin 97))).chromaticNumber = 9) ∧
      ¬ ContainsF (GluedH cfg) ∧
      ¬ ContainsR1 (GluedH cfg) ∧ ¬ ContainsR2 (GluedH cfg) ∧ ¬ ContainsR3 (GluedH cfg) ∧
      ¬ ContainsR4 (GluedH cfg) ∧ ¬ ContainsR5 (GluedH cfg) ∧ ¬ ContainsR6 (GluedH cfg) ∧
      ¬ ContainsR7 (GluedH cfg) ∧ ¬ ContainsR8 (GluedH cfg) ∧ ¬ ContainsR9 (GluedH cfg) ∧
      ¬ ContainsR10 (GluedH cfg) ∧ ¬ ContainsQ (GluedH cfg) ∧ ¬ ContainsS (GluedH cfg) := by
  let n : ℕ := N + 1
  let cfg : HStarGluing n := HStarGluing.linear n
  have hmem : InInfiniteFamilyH (GluedH cfg) := ⟨n, cfg, ⟨SimpleGraph.Iso.refl⟩⟩
  obtain ⟨hχ, hΔ, havg, hnc, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hQ, hS⟩ :=
    inInfiniteFamilyH_properties hmem
  refine ⟨n, cfg, Nat.succ_pos N, ?_, hmem, hχ, hΔ, havg, hnc,
    fun b ↦ GluedH.chromaticNumber_induce_compl_cut_of_pos cfg (Nat.succ_pos N) b,
    hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hQ, hS⟩
  dsimp [n]
  simp only [Fintype.card_prod, Fintype.card_fin]
  omega

end InfiniteFamilyTheorems

end

end Papers.arxiv_2408_12693

