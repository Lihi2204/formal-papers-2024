module

public import Papers.arxiv_2410_07721.Basic
public import Papers.arxiv_2410_07721.NeighborhoodStructure
public import Papers.arxiv_2410_07721.SpectralExtremal

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absence of $C_4$ in $G[U]$ and $e(W) = 0$

Formalizes Section 3 of `arXiv:2410.07721` (Jing Gao and Xueliang Li, "The maximum spectral
radius of $\theta_{1,3,3}$-free graphs with given size"): `Claim \ref{no four cycle}`,
inequality `(2)`, `e(W) = 1` equality properties, and `Claim (e(W) = 0)`.

## Main declarations
- `Papers.arxiv_2410_07721.eta_lt_of_hasCycleFour`
- `Papers.arxiv_2410_07721.no_four_cycle`
- `Papers.arxiv_2410_07721.inequality_two`
- `Papers.arxiv_2410_07721.card_edgeFinset_induce_extVerts_le_one`
- `Papers.arxiv_2410_07721.card_nontrivialTreeComps_le_one`
- `Papers.arxiv_2410_07721.eq_of_card_edgeFinset_induce_extVerts_eq_one`
- `Papers.arxiv_2410_07721.card_edgeFinset_induce_extVerts_eq_zero`

## Source correspondence
`main.tex`, Section 3, lines 161--308.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2410_07721

public section

open SimpleGraph
open scoped Matrix

/-! ### 1. Component Bound and Absence of $C_4$ in $G[U]$ -/

private lemma eig_eq_sum_neighborFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (v : V) :
    G.adjSpectralRadius * x v = ∑ z ∈ G.neighborFinset v, x z := by
  classical
  have h : ∑ z : V, (if G.Adj v z then x z else 0) = G.adjSpectralRadius * x v := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hx_eig v
  rw [← h, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext z; simp [mem_neighborFinset]) fun _ _ ↦ rfl

private lemma degree_ext_eq_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (uStar : V) {w : V} (hw : w ∈ extVerts G uStar) :
    G.degree w = ((G.neighborFinset uStar).filter fun u ↦ G.Adj u w).card +
      (G.induce (extVerts G uStar : Set V)).degree ⟨w, hw⟩ := by
  classical
  have hpart : G.neighborFinset w = (G.neighborFinset uStar).filter (fun u ↦ G.Adj u w) ∪
      (extVerts G uStar).filter (G.Adj w) := by
    ext z; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset, mem_extVerts_iff]
    exact ⟨fun hwz ↦ if huz : G.Adj uStar z then .inl ⟨huz, hwz.symm⟩ else .inr
      ⟨⟨fun h ↦ ((mem_extVerts_iff G uStar w).mp hw).2 (h ▸ hwz).symm, huz⟩, hwz⟩,
      fun h ↦ h.elim (·.2.symm) (·.2)⟩
  have hdisj : Disjoint ((G.neighborFinset uStar).filter fun u ↦ G.Adj u w)
      ((extVerts G uStar).filter (G.Adj w)) := Finset.disjoint_left.mpr fun z h1 h2 ↦
    ((mem_extVerts_iff G uStar z).mp (Finset.mem_filter.mp h2).1).2
      ((mem_neighborFinset G uStar z).mp (Finset.mem_filter.mp h1).1)
  have hdegW : ((extVerts G uStar).filter (G.Adj w)).card =
      (G.induce (extVerts G uStar : Set V)).degree ⟨w, hw⟩ := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun z hz ↦ ⟨z, Finset.mem_coe.mpr (Finset.mem_filter.mp hz).1⟩)
      (fun _ hz ↦ (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hz).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun z hz ↦ ⟨z.1, Finset.mem_filter.mpr
        ⟨z.2, (SimpleGraph.mem_neighborFinset _ ⟨w, hw⟩ z).mp hz⟩, rfl⟩
  rw [← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj, hdegW]

private lemma eig_comp_vert {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (uStar : V)
    (H : (induceU G uStar).ConnectedComponent) [Fintype H.supp] (u : H.supp) :
    G.adjSpectralRadius * x u.1.1 = x uStar +
      (∑ v ∈ (compInduce G uStar H).neighborFinset u, x v.1.1) +
      ∑ w ∈ (compExtNbrs G uStar H).filter (G.Adj u.1.1), x w := by
  classical
  rw [eig_eq_sum_neighborFinset hx_eig u.1.1]
  let S₁ : Finset V := ((compInduce G uStar H).neighborFinset u).image fun v : H.supp ↦ v.1.1
  let S₂ : Finset V := (compExtNbrs G uStar H).filter (G.Adj u.1.1)
  have hpart : G.neighborFinset u.1.1 = insert uStar (S₁ ∪ S₂) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      mem_neighborFinset, mem_compExtNbrs_iff, S₁, S₂]
    exact ⟨fun huz ↦ if hzu : z = uStar then .inl hzu else if hadj : G.Adj uStar z then
      .inr (.inl ⟨⟨⟨z, hadj⟩, H.mem_supp_of_adj_mem_supp u.2 huz⟩, huz, rfl⟩) else
      .inr (.inr ⟨⟨hzu, hadj, u.1, u.2, huz⟩, huz⟩),
      fun h ↦ by rcases h with rfl | ⟨v, hv, rfl⟩ | ⟨_, huz⟩; exacts [u.1.2.symm, hv, huz]⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
    exact ((mem_compExtNbrs_iff G uStar H v.1.1).mp (Finset.mem_filter.mp h2).1).2.1 v.1.2
  have hu_not : uStar ∉ S₁ ∪ S₂ := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨v, _, hv⟩; exact v.1.2.ne hv.symm
    · exact ((mem_compExtNbrs_iff G uStar H uStar).mp (Finset.mem_filter.mp h2).1).1 rfl
  rw [hpart, Finset.sum_insert hu_not, Finset.sum_union hdisj,
    Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)]; ring

/-- Component bound for a `4`-cycle component `H` of `G[U]`:
`η(H) < (e(H) - 1) x_{u^\ast} + 2 (∑ w ∈ W_H, x_w) / (λ - 3)`. -/
theorem eta_lt_of_hasCycleFour {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : theta133.Free G) (hlam : (7 : ℝ) ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar)
    (H : (induceU G uStar).ConnectedComponent) [Fintype H.supp]
    (hC4 : HasCycleFour (compInduce G uStar H)) :
    eta G uStar x H <
      (((compInduce G uStar H).edgeFinset.card : ℝ) - 1) * x uStar +
        2 * (∑ w ∈ compExtNbrs G uStar H, x w) / (G.adjSpectralRadius - 3) := by
  classical
  let K := compInduce G uStar H
  have hcard4 : Fintype.card H.supp = 4 := card_supp_eq_four_of_hasCycleFour hfree hC4
  obtain ⟨he_lo, _, hdeg_bounds⟩ := card_edgeFinset_and_degree_bounds_of_hasCycleFour hfree hC4
  have hdeg_sum : ∑ u : H.supp, (K.degree u : ℝ) = 2 * (K.edgeFinset.card : ℝ) := by
    exact_mod_cast (by convert K.sum_degrees_eq_twice_card_edges)
  have hsum_deg1 : ∑ u : H.supp, ((K.degree u : ℝ) - 1) = 2 * (K.edgeFinset.card : ℝ) - 4 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard4,
      nsmul_eq_mul, mul_one, hdeg_sum]; norm_num
  have hdeg1_ge (u : H.supp) : (0 : ℝ) ≤ (K.degree u : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ K.degree u by exact_mod_cast (hdeg_bounds u).1]
  have he_loR : (4 : ℝ) ≤ K.edgeFinset.card := by exact_mod_cast he_lo
  have hx_uStar_pos : 0 < x uStar := hx_pos uStar
  have hlam3_pos : 0 < G.adjSpectralRadius - 3 := by linarith
  have hW_nn : 0 ≤ 2 * (∑ w ∈ compExtNbrs G uStar H, x w) / (G.adjSpectralRadius - 3) :=
    div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun w _ ↦ (hx_pos w).le))
      hlam3_pos.le
  by_cases hW : compExtNbrs G uStar H = ∅
  · obtain ⟨u₁, _, hu₁_max⟩ := (Finset.univ : Finset H.supp).exists_max_image
      (fun u ↦ x u.1.1) (Finset.card_pos.mp (by rw [Finset.card_univ, hcard4]; decide))
    have heig1 := eig_comp_vert hx_eig uStar H u₁
    rw [show (compExtNbrs G uStar H).filter (G.Adj u₁.1.1) = ∅ by simp [hW],
      Finset.sum_empty, add_zero] at heig1
    have hsum1 : ∑ v ∈ K.neighborFinset u₁, x v.1.1 ≤ 3 * x u₁.1.1 := by
      have hle := Finset.sum_le_sum fun v (_ : v ∈ K.neighborFinset u₁) ↦
        hu₁_max v (Finset.mem_univ v)
      rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul] at hle
      have : (K.degree u₁ : ℝ) ≤ 3 := by exact_mod_cast (hdeg_bounds u₁).2
      nlinarith [hx_pos u₁.1.1]
    have hx1_lt : x u₁.1.1 < (1 / 2 : ℝ) * x uStar := by nlinarith [hx_pos u₁.1.1]
    have heta_le : eta G uStar x H ≤ (2 * (K.edgeFinset.card : ℝ) - 4) * x u₁.1.1 := by
      rw [eta_eq_sum_compInduce, ← hsum_deg1, Finset.sum_mul]
      exact Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (hu₁_max u (Finset.mem_univ u)) (hdeg1_ge u)
    have hlt1 := mul_lt_mul_of_pos_left hx1_lt (by linarith : (0 : ℝ) < 2 * K.edgeFinset.card - 4)
    simp only [hW, Finset.sum_empty, mul_zero, zero_div, add_zero]; linarith
  · by_cases hC1 : ∃ u₁ : H.supp, ∀ w ∈ compExtNbrs G uStar H,
        ∀ u : H.supp, G.Adj u.1.1 w → u = u₁
    · obtain ⟨u₁, hu₁⟩ := hC1
      obtain ⟨u₂, hu₂_mem, hu₂_max⟩ := (Finset.univ.erase u₁ : Finset H.supp).exists_max_image
        (fun u ↦ x u.1.1) (Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, hcard4]; decide))
      have hu₂_ne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_mem).1
      have hfilt2 : (compExtNbrs G uStar H).filter (G.Adj u₂.1.1) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hw hadj ↦ hu₂_ne (hu₁ w hw u₂ hadj)
      have heig2 := eig_comp_vert hx_eig uStar H u₂
      rw [hfilt2, Finset.sum_empty, add_zero] at heig2
      have hnbr2 : ∑ v ∈ K.neighborFinset u₂, x v.1.1 ≤ x uStar + 2 * x u₂.1.1 := by
        have hle0 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v : H.supp ↦ x v.1.1)
          (fun v hv ↦ Finset.mem_erase.mpr ⟨((K.mem_neighborFinset u₂ v).mp hv).ne.symm,
            Finset.mem_univ v⟩) fun _ _ _ ↦ (hx_pos _).le
        have hu1_er : u₁ ∈ Finset.univ.erase u₂ :=
          Finset.mem_erase.mpr ⟨hu₂_ne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hu1_er] at hle0
        have hc2 : ((Finset.univ.erase u₂).erase u₁ : Finset H.supp).card = 2 := by
          rw [Finset.card_erase_of_mem hu1_er, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hcard4]
        have hle2 : ∑ v ∈ (Finset.univ.erase u₂).erase u₁, x v.1.1 ≤ 2 * x u₂.1.1 :=
          (Finset.sum_le_sum fun v hv ↦ hu₂_max v (Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ _⟩)).trans_eq
            (by rw [Finset.sum_const, hc2, nsmul_eq_mul]; norm_num)
        linarith [hx_ext u₁.1.1]
      have hx2_le : x u₂.1.1 ≤ (2 / 5 : ℝ) * x uStar := by nlinarith [hx_pos u₂.1.1]
      have heta_eq : eta G uStar x H = ((K.degree u₁ : ℝ) - 1) * x u₁.1.1 +
          ∑ u ∈ Finset.univ.erase u₁, ((K.degree u : ℝ) - 1) * x u.1.1 := by
        rw [eta_eq_sum_compInduce, ← Finset.add_sum_erase _ _ (Finset.mem_univ u₁)]
      have hc2_eq : ∑ u ∈ Finset.univ.erase u₁, ((K.degree u : ℝ) - 1) =
          2 * (K.edgeFinset.card : ℝ) - (K.degree u₁ : ℝ) - 3 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁)] at hsum_deg1; linarith
      have hd1_leR : (K.degree u₁ : ℝ) ≤ 3 := by exact_mod_cast (hdeg_bounds u₁).2
      have ht2 : ∑ u ∈ Finset.univ.erase u₁, ((K.degree u : ℝ) - 1) * x u.1.1 ≤
          (2 * (K.edgeFinset.card : ℝ) - (K.degree u₁ : ℝ) - 3) * ((2 / 5 : ℝ) * x uStar) :=
        (Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hu₂_max u hu) (hdeg1_ge u)).trans
          (by rw [← Finset.sum_mul, hc2_eq]; exact mul_le_mul_of_nonneg_left hx2_le (by linarith))
      nlinarith [mul_le_mul_of_nonneg_left (hx_ext u₁.1.1) (hdeg1_ge u₁),
        show ((K.degree u₁ : ℝ) - 1) * x uStar + (2 * (K.edgeFinset.card : ℝ) -
          (K.degree u₁ : ℝ) - 3) * ((2 / 5 : ℝ) * x uStar) =
          (4 / 5 * (K.edgeFinset.card : ℝ) + 3 / 5 * (K.degree u₁ : ℝ) - 11 / 5) * x uStar by
            ring,
        show (4 / 5 * (K.edgeFinset.card : ℝ) + 3 / 5 * (K.degree u₁ : ℝ) - 11 / 5) * x uStar ≤
          (4 / 5 * (K.edgeFinset.card : ℝ) - 2 / 5) * x uStar by nlinarith]
    · have hsum_eig : G.adjSpectralRadius * (∑ u : H.supp, x u.1.1) = 4 * x uStar +
          (∑ u : H.supp, ∑ v ∈ (compInduce G uStar H).neighborFinset u, x v.1.1) +
            ∑ u : H.supp, ∑ w ∈ (compExtNbrs G uStar H).filter (G.Adj u.1.1), x w := by
        rw [Finset.mul_sum]; simp_rw [eig_comp_vert hx_eig uStar H, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, hcard4, nsmul_eq_mul]; norm_num
      have hmid : ∑ u : H.supp, ∑ v ∈ (compInduce G uStar H).neighborFinset u, x v.1.1 ≤
          3 * ∑ u : H.supp, x u.1.1 := by
        have hswap : ∑ u : H.supp, ∑ v ∈ K.neighborFinset u, x v.1.1 =
            ∑ v : H.supp, (K.degree v : ℝ) * x v.1.1 := by
          calc ∑ u : H.supp, ∑ v ∈ K.neighborFinset u, x v.1.1
              = ∑ u : H.supp, ∑ v : H.supp, if K.Adj u v then x v.1.1 else 0 :=
                Finset.sum_congr rfl fun u _ ↦ by
                  rw [← Finset.sum_filter]
                  exact Finset.sum_congr (by ext v; simp [K.mem_neighborFinset]) fun _ _ ↦ rfl
            _ = ∑ v : H.supp, ∑ u : H.supp, if K.Adj v u then x v.1.1 else 0 := by
                rw [Finset.sum_comm]; simp_rw [K.adj_comm]
            _ = ∑ v : H.supp, (K.degree v : ℝ) * x v.1.1 := Finset.sum_congr rfl fun v _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, show Finset.univ.filter (K.Adj v) =
                  K.neighborFinset v from by ext u; simp [K.mem_neighborFinset],
                  K.card_neighborFinset_eq_degree, nsmul_eq_mul]
        rw [hswap, Finset.mul_sum]
        exact Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast (hdeg_bounds v).2) (hx_pos v.1.1).le
      have hthird : ∑ u : H.supp, ∑ w ∈ (compExtNbrs G uStar H).filter (G.Adj u.1.1), x w ≤
          ∑ w ∈ compExtNbrs G uStar H, x w := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hc1 : ((Finset.univ : Finset H.supp).filter fun u ↦ G.Adj u.1.1 w).card ≤ 1 := by
          rw [← card_neighborFinset_filter_adj_eq_one_of_mem_compExtNbrs_of_hasCycleFour
            hfree hC4 hw]
          refine Finset.card_le_card_of_injOn (fun u : H.supp ↦ u.1.1) (fun u hu ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset] at hu ⊢
            exact ⟨u.1.2, hu.2⟩) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left (hx_pos w).le (by exact_mod_cast hc1)
      have hsum_le : ∑ u : H.supp, x u.1.1 ≤
          x uStar + (∑ w ∈ compExtNbrs G uStar H, x w) / (G.adjSpectralRadius - 3) := by
        rw [← mul_div_cancel_right₀ (x uStar) hlam3_pos.ne', ← add_div, le_div_iff₀ hlam3_pos]
        nlinarith
      have heta_le2 : eta G uStar x H ≤ 2 * ∑ u : H.supp, x u.1.1 := by
        rw [eta_eq_sum_compInduce, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (hx_pos u.1.1).le
        linarith [show (K.degree u : ℝ) ≤ 3 by exact_mod_cast (hdeg_bounds u).2]
      nlinarith [show 2 * (x uStar + (∑ w ∈ compExtNbrs G uStar H, x w) /
        (G.adjSpectralRadius - 3)) = 2 * x uStar +
        2 * (∑ w ∈ compExtNbrs G uStar H, x w) / (G.adjSpectralRadius - 3) by ring, he_loR]

/-- Absence of `4`-cycles in `G[U]`: when `m ≥ 43`, every nontrivial component of `G[U]` is
`C₄`-free. -/
theorem no_four_cycle {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar) :
    ∀ H ∈ nontrivialComps G uStar, ¬ HasCycleFour (compInduce G uStar H) := by
  classical
  have hlam : (7 : ℝ) ≤ G.adjSpectralRadius := (seven_le_extremal_bound hm).trans hbound
  have hlam3_pos : 0 < G.adjSpectralRadius - 3 := by linarith
  have hx_uStar_pos : 0 < x uStar := hx_pos uStar
  by_contra hcon; push Not at hcon
  let ℋ := nontrivialComps G uStar
  let ℋ' := ℋ.filter fun H ↦ HasCycleFour (compInduce G uStar H)
  have hℋ'_ne : ℋ'.Nonempty := let ⟨H, hH, hC4⟩ := hcon; ⟨H, Finset.mem_filter.mpr ⟨hH, hC4⟩⟩
  have hsum_ℋ' : ∑ H ∈ ℋ', eta G uStar x H <
      ∑ H ∈ ℋ', ((((compInduce G uStar H).edgeSet.ncard : ℝ) - 1) * x uStar +
        2 * (∑ w ∈ compExtNbrs G uStar H, x w) / (G.adjSpectralRadius - 3)) :=
    Finset.sum_lt_sum_of_nonempty hℋ'_ne fun H hH ↦ by
      simpa only [compInduce_edgeSet_ncard] using
        eta_lt_of_hasCycleFour hmax.free hlam hx_pos hx_eig hx_ext H (Finset.mem_filter.mp hH).2
  have hsum_other : ∑ H ∈ ℋ \ ℋ', eta G uStar x H ≤
      ∑ H ∈ ℋ \ ℋ', ((compInduce G uStar H).edgeSet.ncard : ℝ) * x uStar :=
    Finset.sum_le_sum fun H hH ↦ by
      obtain ⟨hHm, hHn⟩ := Finset.mem_sdiff.mp hH
      rw [compInduce_edgeSet_ncard]
      exact eta_le_of_not_hasC4 hmax.free (fun v ↦ (hx_pos v).le) hx_ext H
        ((mem_nontrivialComps_iff G uStar H).mp hHm) fun hC4 ↦
          hHn (Finset.mem_filter.mpr ⟨hHm, hC4⟩)
  have hsum_lt_all : ∑ H ∈ ℋ, eta G uStar x H <
      (((induceU G uStar).edgeFinset.card : ℝ) - (ℋ'.card : ℝ)) * x uStar +
        ∑ H ∈ ℋ', 2 * (∑ w ∈ compExtNbrs G uStar H, x w) / (G.adjSpectralRadius - 3) := by
    have hlt := add_lt_add_of_lt_of_le hsum_ℋ' hsum_other
    rw [add_comm (∑ H ∈ ℋ', eta G uStar x H), Finset.sum_sdiff (Finset.filter_subset _ ℋ),
      Finset.sum_add_distrib] at hlt
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul] at hlt
    have hedges : (∑ H ∈ ℋ', ((compInduce G uStar H).edgeSet.ncard : ℝ)) +
        ∑ H ∈ ℋ \ ℋ', ((compInduce G uStar H).edgeSet.ncard : ℝ) =
        ((induceU G uStar).edgeFinset.card : ℝ) := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ ℋ), ← Nat.cast_sum,
        ← card_edgeFinset_induceU_eq_sum_nontrivialComps]
    linarith [show (∑ H ∈ ℋ', ((compInduce G uStar H).edgeSet.ncard : ℝ)) * x uStar +
      (∑ H ∈ ℋ \ ℋ', ((compInduce G uStar H).edgeSet.ncard : ℝ)) * x uStar =
      ((induceU G uStar).edgeFinset.card : ℝ) * x uStar by rw [← add_mul, hedges]]
  have hW_bound : ∑ H ∈ ℋ', ∑ w ∈ compExtNbrs G uStar H, x w ≤
      2 * ((G.induce (extVerts G uStar : Set V)).edgeFinset.card : ℝ) * x uStar := by
    rw [← Finset.sum_biUnion fun _ h₁ _ _ hne ↦
      disjoint_compExtNbrs_of_hasCycleFour hmax.free (Finset.mem_filter.mp h₁).2 hne]
    let T : Finset (extVerts G uStar : Set V) :=
      Finset.univ.filter fun w ↦ w.1 ∈ ℋ'.biUnion (compExtNbrs G uStar)
    have hcardT : (ℋ'.biUnion (compExtNbrs G uStar)).card = T.card := Finset.card_bij
      (fun w hw ↦ ⟨w, Finset.mem_coe.mpr
        (Finset.biUnion_subset.mpr (fun H _ ↦ compExtNbrs_subset_extVerts G uStar H) hw)⟩)
      (fun _ hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun w hw ↦ by
        dsimp only [T] at hw; exact ⟨w.1, (Finset.mem_filter.mp hw).2, rfl⟩
    have hdeg_sum_T : T.card ≤ 2 * (G.induce (extVerts G uStar : Set V)).edgeFinset.card := by
      have h1 : T.card ≤ ∑ w ∈ T, (G.induce (extVerts G uStar : Set V)).degree w := by
        rw [Finset.card_eq_sum_ones]; refine Finset.sum_le_sum fun w hw ↦ ?_
        dsimp only [T] at hw
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hw).2 with ⟨H, hH, hwH⟩
        have hw_ext : w.1 ∈ extVerts G uStar := compExtNbrs_subset_extVerts G uStar H hwH
        have := hmax.two_le_degree_of_not_adj_extremal (by omega) theta133_isBiconnected hx_pos
          hx_eig hx_ext ((mem_extVerts_iff G uStar w.1).mp hw_ext).1
          ((mem_extVerts_iff G uStar w.1).mp hw_ext).2
        have := card_neighborFinset_filter_adj_eq_one_of_mem_compExtNbrs_of_hasCycleFour
          hmax.free (Finset.mem_filter.mp hH).2 hwH
        have := degree_ext_eq_add G uStar hw_ext
        change _ ≤ (G.induce (extVerts G uStar : Set V)).degree ⟨w.1, hw_ext⟩; omega
      exact h1.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ T)).trans
        (G.induce (extVerts G uStar : Set V)).sum_degrees_eq_twice_card_edges.le)
    exact (Finset.sum_le_sum fun w _ ↦ hx_ext w).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardT ▸ hdeg_sum_T) hx_uStar_pos.le
  have hW_term : ∑ H ∈ ℋ', 2 * (∑ w ∈ compExtNbrs G uStar H, x w) / (G.adjSpectralRadius - 3) ≤
      ((G.induce (extVerts G uStar : Set V)).edgeFinset.card : ℝ) * x uStar := by
    rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ hlam3_pos]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ)
      (G.induce (extVerts G uStar : Set V)).edgeFinset.card) hx_uStar_pos.le]
  have hℋ'_card : (1 : ℝ) ≤ (ℋ'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hℋ'_ne
  have hineq1 := inequality_one hmax.card_edgeFinset (by omega) hx_pos hx_eig hx_ext hbound
  have hU0_nn : 0 ≤ ∑ u ∈ isolatedNbrs G uStar, x u := Finset.sum_nonneg fun u _ ↦ (hx_pos u).le
  nlinarith

/-! ### 2. Inequality (2) and Equality Analysis at $e(W) = 1$ -/

/-- Combined upper bound on external edges `e(W)` in terms of nontrivial tree components `c` and
isolated neighbor weights: `e(W) ≤ 1 - c - ∑ u ∈ U₀, x_u / x_{u^\ast}`. -/
theorem inequality_two {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar) :
    ((G.induce (extVerts G uStar : Set V)).edgeFinset.card : ℝ) ≤
      1 - (nontrivialTreeComps G uStar).card -
        ∑ u ∈ isolatedNbrs G uStar, x u / x uStar := by
  have hsum := sum_eta_le_of_forall_not_hasCycleFour hmax.free hx_ext
    (no_four_cycle hm hmax hbound hx_pos hx_eig hx_ext)
  have hineq1 := inequality_one_div hmax.card_edgeFinset (by omega) hx_pos hx_eig hx_ext hbound
  linarith [le_of_mul_le_mul_right (hineq1.trans hsum) (hx_pos uStar)]

/-- Consequence of Inequality `(2)`: `e(W) ≤ 1`. -/
theorem card_edgeFinset_induce_extVerts_le_one {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar) :
    (G.induce (extVerts G uStar : Set V)).edgeFinset.card ≤ 1 := by
  have hineq2 := inequality_two hm hmax hbound hx_pos hx_eig hx_ext
  have hsum_nn : 0 ≤ ∑ u ∈ isolatedNbrs G uStar, x u / x uStar :=
    Finset.sum_nonneg fun u _ ↦ div_nonneg (hx_pos u).le (hx_pos uStar).le
  have hc_nn : (0 : ℝ) ≤ (nontrivialTreeComps G uStar).card := Nat.cast_nonneg _
  exact_mod_cast (by linarith : ((G.induce (extVerts G uStar : Set V)).edgeFinset.card : ℝ) ≤ 1)

/-- Consequence of Inequality `(2)`: the number `c` of nontrivial tree components is ≤ `1`. -/
theorem card_nontrivialTreeComps_le_one {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar) :
    (nontrivialTreeComps G uStar).card ≤ 1 := by
  have hineq2 := inequality_two hm hmax hbound hx_pos hx_eig hx_ext
  have hsum_nn : 0 ≤ ∑ u ∈ isolatedNbrs G uStar, x u / x uStar :=
    Finset.sum_nonneg fun u _ ↦ div_nonneg (hx_pos u).le (hx_pos uStar).le
  have heW_nn : (0 : ℝ) ≤ (G.induce (extVerts G uStar : Set V)).edgeFinset.card :=
    Nat.cast_nonneg _
  exact_mod_cast (by linarith : ((nontrivialTreeComps G uStar).card : ℝ) ≤ 1)

/-- Equality properties when `e(W) = 1`: `c = 0`, `U₀ = ∅`, `λ^2 - λ = m - 1`, `x_w = x_{u^\ast}`
for `w ∈ W` with `d_U(w) ≥ 1`, and `x_u = x_{u^\ast}` for `u ∈ V(H)` with `d_H(u) ≥ 2`. -/
theorem eq_of_card_edgeFinset_induce_extVerts_eq_one {V : Type*} [Fintype V] {m : ℕ}
    (hm : 43 ≤ m) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar)
    (heW : (G.induce (extVerts G uStar : Set V)).edgeFinset.card = 1) :
    (nontrivialTreeComps G uStar).card = 0 ∧
      isolatedNbrs G uStar = ∅ ∧
      G.adjSpectralRadius ^ 2 - G.adjSpectralRadius = (m : ℝ) - 1 ∧
      (∀ w ∈ extVerts G uStar,
        1 ≤ ((G.neighborFinset uStar).filter fun u ↦ G.Adj u w).card → x w = x uStar) ∧
      (∀ H ∈ nontrivialComps G uStar, ∀ [Fintype H.supp] (u : H.supp),
        2 ≤ (compInduce G uStar H).degree u → x u.1.1 = x uStar) := by
  classical
  have hineq2 := inequality_two hm hmax hbound hx_pos hx_eig hx_ext
  have heW_R : ((G.induce (extVerts G uStar : Set V)).edgeFinset.card : ℝ) = 1 := by
    exact_mod_cast heW
  have hsum_nn : 0 ≤ ∑ u ∈ isolatedNbrs G uStar, x u / x uStar :=
    Finset.sum_nonneg fun u _ ↦ div_nonneg (hx_pos u).le (hx_pos uStar).le
  have hc_nn : (0 : ℝ) ≤ (nontrivialTreeComps G uStar).card := Nat.cast_nonneg _
  have hc_zero_R : ((nontrivialTreeComps G uStar).card : ℝ) = 0 := by linarith
  have hc_zero : (nontrivialTreeComps G uStar).card = 0 := by exact_mod_cast hc_zero_R
  have hU0_empty : isolatedNbrs G uStar = ∅ := by
    have h0 : ∑ u ∈ isolatedNbrs G uStar, x u / x uStar = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      div_nonneg (hx_pos u).le (hx_pos uStar).le] at h0
    ext u; simp only [Finset.notMem_empty, iff_false]
    exact fun hu ↦ (div_pos (hx_pos u) (hx_pos uStar)).ne' (h0 u hu)
  have hnoC4 := no_four_cycle hm hmax hbound hx_pos hx_eig hx_ext
  have hsum_eta := sum_eta_le_of_forall_not_hasCycleFour hmax.free hx_ext hnoC4
  have hineq1 := inequality_one hmax.card_edgeFinset (by omega) hx_pos hx_eig hx_ext hbound
  have hU0_sum : ∑ u ∈ isolatedNbrs G uStar, x u = 0 := by simp [hU0_empty]
  have heq_eta : ∑ H ∈ nontrivialComps G uStar, eta G uStar x H =
      (((induceU G uStar).edgeFinset.card : ℝ) +
        ((G.induce (extVerts G uStar : Set V)).edgeFinset.card : ℝ) - 1) * x uStar +
        ∑ u ∈ isolatedNbrs G uStar, x u := by
    rw [heW_R, hU0_sum] at hineq1 ⊢; rw [hc_zero_R] at hsum_eta; linarith
  obtain ⟨hlam_eq, hw_eq⟩ :=
    (inequality_one_eq_iff hmax.card_edgeFinset (by omega) hx_pos hx_eig hx_ext hbound).mp heq_eta
  refine ⟨hc_zero, hU0_empty, hlam_eq, hw_eq, ?_⟩
  have heq_eta2 : ∑ H ∈ nontrivialComps G uStar, eta G uStar x H =
      ∑ H ∈ nontrivialComps G uStar, ((compInduce G uStar H).edgeSet.ncard : ℝ) * x uStar := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← card_edgeFinset_induceU_eq_sum_nontrivialComps]
    rw [heW_R, hU0_sum] at heq_eta; linarith
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun H hH ↦ by
    rw [compInduce_edgeSet_ncard]
    exact eta_le_of_not_hasC4 hmax.free (fun v ↦ (hx_pos v).le) hx_ext H
      ((mem_nontrivialComps_iff G uStar H).mp hH) (hnoC4 H hH)).mp heq_eta2
  intro H hH _ u hdeg
  have hnt : IsNontrivialComp G uStar H := (mem_nontrivialComps_iff G uStar H).mp hH
  have hnotTree : ¬ (compInduce G uStar H).IsTree := fun ht ↦ by
    have := Finset.card_pos.mpr ⟨H, (mem_nontrivialTreeComps_iff G uStar H).mpr ⟨hnt, ht⟩⟩; omega
  have huni := (unicyclic_star_plus_edge_of_not_isTree hmax.free (hnoC4 H hH) hnotTree).1
  have hH_eq : ∑ v : H.supp, (((compInduce G uStar H).degree v : ℝ) - 1) * x v.1.1 =
      ((compInduce G uStar H).edgeFinset.card : ℝ) * x uStar := by
    rw [← eta_eq_sum_compInduce, ← compInduce_edgeSet_ncard]; exact hterm_eq H hH
  have hdeg_pos (v : H.supp) : 1 ≤ (compInduce G uStar H).degree v := by
    have := (isNontrivialComp_iff_forall_degree_pos G uStar H).mp hnt v.1 v.2
    rwa [← compInduce_degree_eq G uStar H v] at this
  have hsum_rhs : ∑ v : H.supp, (((compInduce G uStar H).degree v : ℝ) - 1) * x uStar =
      ((compInduce G uStar H).edgeFinset.card : ℝ) * x uStar := by
    have h2 : ∑ v : H.supp, ((compInduce G uStar H).degree v : ℝ) =
        2 * ((compInduce G uStar H).edgeFinset.card : ℝ) := by
      exact_mod_cast (by convert (compInduce G uStar H).sum_degrees_eq_twice_card_edges)
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, h2, ← (isUnicyclic_iff.mp huni).2]; ring
  have hpt := (Finset.sum_eq_sum_iff_of_le fun v _ ↦ mul_le_mul_of_nonneg_left (hx_ext v.1.1)
    (sub_nonneg.mpr (by exact_mod_cast hdeg_pos v))).mp (hH_eq.trans hsum_rhs.symm)
  exact mul_left_cancel₀ (by
    linarith [show (2 : ℝ) ≤ (compInduce G uStar H).degree u by exact_mod_cast hdeg])
    (hpt u (Finset.mem_univ u))

/-! ### 3. Proof of $e(W) = 0$ -/

private lemma filter_extVerts_adj_eq_singleton {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {uStar : V}
    {a b : (extVerts G uStar : Set V)}
    (he : (G.induce (extVerts G uStar : Set V)).edgeFinset = {s(a, b)})
    (hab : (G.induce (extVerts G uStar : Set V)).Adj a b) :
    (extVerts G uStar).filter (G.Adj a.1) = {b.1} ∧
      (G.induce (extVerts G uStar : Set V)).degree a = 1 := by
  classical
  have hnb : (G.induce (extVerts G uStar : Set V)).neighborFinset a = {b} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(mem_neighborFinset _ _ _).mpr hab, fun z hz ↦ ?_⟩
    have haz : (G.induce (extVerts G uStar : Set V)).Adj a z := (mem_neighborFinset _ _ _).mp hz
    have hmem : s(a, z) ∈ (G.induce (extVerts G uStar : Set V)).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr haz
    rw [he, Finset.mem_singleton, Sym2.eq_iff] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [rfl, absurd rfl haz.ne]
  have hfilt : (extVerts G uStar).filter (G.Adj a.1) = {b.1} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hz, haz⟩ ↦ ?_, fun h ↦ h ▸ ⟨Finset.mem_coe.mp b.2, hab⟩⟩
    have hz' : (⟨z, hz⟩ : (extVerts G uStar : Set V)) ∈ (G.induce
        (extVerts G uStar : Set V)).neighborFinset a := (mem_neighborFinset _ _ _).mpr haz
    rw [hnb, Finset.mem_singleton] at hz'; exact congrArg Subtype.val hz'
  exact ⟨hfilt, by rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]⟩

private lemma tri_ext_degree_sum_le_three {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : theta133.Free G)
    {uStar w₁ w₂ p₁ p₂ p₃ : V}
    (hp1 : G.Adj uStar p₁) (hp2 : G.Adj uStar p₂) (hp3 : G.Adj uStar p₃)
    (hpnd : [p₁, p₂, p₃].Nodup) (h12 : G.Adj p₁ p₂) (h23 : G.Adj p₂ p₃) (h31 : G.Adj p₃ p₁)
    (hw1_ne : w₁ ≠ uStar) (hw1_na : ¬ G.Adj uStar w₁)
    (hw2_ne : w₂ ≠ uStar) (hw2_na : ¬ G.Adj uStar w₂) (hw12 : G.Adj w₁ w₂) :
    (({p₁, p₂, p₃} : Finset V).filter (G.Adj w₁)).card +
      (({p₁, p₂, p₃} : Finset V).filter (G.Adj w₂)).card ≤ 3 := by
  let C₃ : Finset V := {p₁, p₂, p₃}
  by_contra hgt
  have hgt' : 4 ≤ (C₃.filter (G.Adj w₁)).card + (C₃.filter (G.Adj w₂)).card := by
    dsimp [C₃]; omega
  have hle (w : V) : (C₃.filter (G.Adj w)).card ≤ 3 :=
    (Finset.card_filter_le _ _).trans Finset.card_le_three
  have pick_ne {s t : Finset V} (hs : 2 ≤ s.card) (ht : 1 ≤ t.card) :
      ∃ x ∈ s, ∃ y ∈ t, x ≠ y := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp ht
    have hsub : 1 ≤ (s.erase y).card := by
      by_cases hy' : y ∈ s <;>
        [rw [Finset.card_erase_of_mem hy']; rw [Finset.erase_eq_of_notMem hy']] <;> omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hsub
    exact ⟨x, (Finset.mem_erase.mp hx).2, y, hy, (Finset.mem_erase.mp hx).1⟩
  have hpair : ∃ a ∈ C₃, ∃ b ∈ C₃, a ≠ b ∧ G.Adj w₁ a ∧ G.Adj w₂ b := by
    have h1 := hle w₁; have h2 := hle w₂
    rcases le_or_gt 2 (C₃.filter (G.Adj w₁)).card with hw | hw
    · obtain ⟨a, ha, b, hb, hab⟩ := pick_ne hw (by omega : 1 ≤ (C₃.filter (G.Adj w₂)).card)
      exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1,
        hab, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    · obtain ⟨b, hb, a, ha, hba⟩ := pick_ne (by omega : 2 ≤ (C₃.filter (G.Adj w₂)).card)
        (by omega : 1 ≤ (C₃.filter (G.Adj w₁)).card)
      exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1,
        hba.symm, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
  obtain ⟨a, ha, b, hb, hab, hw1a, hw2b⟩ := hpair
  have ⟨hn12, hn13, hn23⟩ : p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by simp at hpnd; tauto
  have hC3_card : C₃.card = 3 := by simp [C₃, Finset.card_insert_of_notMem, hn12, hn13, hn23]
  obtain ⟨c, hc, hc2⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, b} : Finset V).card < C₃.card by rw [Finset.card_pair hab, hC3_card]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc2
  have hadj_tri {x y : V} (hx : x ∈ C₃) (hy : y ∈ C₃) (hxy : x ≠ y) : G.Adj x y := by
    simp only [C₃, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      (first | exact absurd rfl hxy | exact h12 | exact h12.symm | exact h23 |
        exact h23.symm | exact h31 | exact h31.symm)
  have hu_tri {x : V} (hx : x ∈ C₃) : G.Adj uStar x := by
    simp only [C₃, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hnw {w p : V} (hnw : ¬ G.Adj uStar w) (hp : G.Adj uStar p) : p ≠ w := fun h ↦ hnw (h ▸ hp)
  exact not_theta133_free_of_paths a b w₁ w₂ uStar c
    (by simp [hab, Ne.symm hc2.1, Ne.symm hc2.2, (hu_tri ha).ne.symm, (hu_tri hb).ne.symm,
      (hu_tri hc).ne, hw12.ne, hw1_ne, hw2_ne, hnw hw1_na (hu_tri ha), hnw hw2_na (hu_tri ha),
      hnw hw1_na (hu_tri hb), hnw hw2_na (hu_tri hb),
      (hnw hw1_na (hu_tri hc)).symm, (hnw hw2_na (hu_tri hc)).symm])
    (hadj_tri ha hb hab) hw1a.symm hw12 hw2b (hu_tri ha).symm (hu_tri hc)
    (hadj_tri hb hc (Ne.symm hc2.2)).symm hfree

/-- There are no edges inside the external vertex set `W` when `m ≥ 43`. -/
theorem card_edgeFinset_induce_extVerts_eq_zero {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar) :
    (G.induce (extVerts G uStar : Set V)).edgeFinset.card = 0 := by
  classical
  have heW_le := card_edgeFinset_induce_extVerts_le_one hm hmax hbound hx_pos hx_eig hx_ext
  by_contra heW_ne
  have heW1 : (G.induce (extVerts G uStar : Set V)).edgeFinset.card = 1 := by omega
  obtain ⟨hc_zero, hU0_empty, _, hw_eq, hu_eq⟩ :=
    eq_of_card_edgeFinset_induce_extVerts_eq_one hm hmax hbound hx_pos hx_eig hx_ext heW1
  obtain ⟨e, he_singleton⟩ := Finset.card_eq_one.mp heW1
  induction e using Sym2.ind with | _ w₁' w₂' =>
  have hw12_ind : (G.induce (extVerts G uStar : Set V)).Adj w₁' w₂' :=
    SimpleGraph.mem_edgeFinset.mp (he_singleton ▸ Finset.mem_singleton_self _)
  let w₁ : V := w₁'.1; let w₂ : V := w₂'.1
  have hw1_ext : w₁ ∈ extVerts G uStar := Finset.mem_coe.mp w₁'.2
  have hw2_ext : w₂ ∈ extVerts G uStar := Finset.mem_coe.mp w₂'.2
  obtain ⟨hw1_ne, hw1_na⟩ := (mem_extVerts_iff G uStar w₁).mp hw1_ext
  obtain ⟨hw2_ne, hw2_na⟩ := (mem_extVerts_iff G uStar w₂).mp hw2_ext
  obtain ⟨hfiltW1, hdegW1⟩ := filter_extVerts_adj_eq_singleton he_singleton hw12_ind
  obtain ⟨hfiltW2, hdegW2⟩ := filter_extVerts_adj_eq_singleton
    (Sym2.eq_swap ▸ he_singleton) hw12_ind.symm
  have hdU_of {w : V} (hw_ext : w ∈ extVerts G uStar)
      (hdegW : (G.induce (extVerts G uStar : Set V)).degree ⟨w, hw_ext⟩ = 1) :
      1 ≤ ((G.neighborFinset uStar).filter fun u ↦ G.Adj u w).card := by
    have := hmax.two_le_degree_of_not_adj_extremal (by omega) theta133_isBiconnected hx_pos hx_eig
      hx_ext ((mem_extVerts_iff G uStar w).mp hw_ext).1 ((mem_extVerts_iff G uStar w).mp hw_ext).2
    have := degree_ext_eq_add G uStar hw_ext; omega
  have hxw1 : x w₁ = x uStar := hw_eq w₁ hw1_ext (hdU_of hw1_ext hdegW1)
  have hxw2 : x w₂ = x uStar := hw_eq w₂ hw2_ext (hdU_of hw2_ext hdegW2)
  obtain ⟨H, hH⟩ : (nontrivialComps G uStar).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hmax.hasNoIsolatedVertices uStar
    obtain ⟨v₀, hv₀⟩ := (degree_pos_iff_exists_adj (induceU G uStar) ⟨u₀, hu₀⟩).mp (by
      have := (mem_isolatedNbrs_iff_degree_eq_zero G uStar ⟨u₀, hu₀⟩).not.mp
        (by rw [hU0_empty]; simp); omega)
    let H₀ := (induceU G uStar).connectedComponentMk ⟨u₀, hu₀⟩
    exact ⟨H₀, (mem_nontrivialComps_iff G uStar H₀).mpr ⟨⟨⟨⟨u₀, hu₀⟩, rfl⟩,
      ⟨v₀, H₀.mem_supp_of_adj_mem_supp rfl hv₀⟩, fun h ↦ hv₀.ne (congrArg Subtype.val h)⟩⟩⟩
  have hnt : IsNontrivialComp G uStar H := (mem_nontrivialComps_iff G uStar H).mp hH
  have hnoC4 := no_four_cycle hm hmax hbound hx_pos hx_eig hx_ext H hH
  have hnotTree : ¬ (compInduce G uStar H).IsTree := fun ht ↦ by
    have := Finset.card_pos.mpr ⟨H, (mem_nontrivialTreeComps_iff G uStar H).mpr ⟨hnt, ht⟩⟩; omega
  obtain ⟨_, hcard3, u₁, u₂, u₃, hu123, h12, h23, h31, hd1, hd2, hd3, _⟩ :=
    unicyclic_star_plus_edge_of_not_isTree hmax.free hnoC4 hnotTree
  let p₁ : V := u₁.1.1; let p₂ : V := u₂.1.1; let p₃ : V := u₃.1.1
  have hxu1 : x p₁ = x uStar := hu_eq H hH u₁ (by omega)
  have hxu2 : x p₂ = x uStar := hu_eq H hH u₂ (by omega)
  have hxu3 : x p₃ = x uStar := hu_eq H hH u₃ (by omega)
  have hpnd : [p₁, p₂, p₃].Nodup := hu123.map fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have htri_sum := tri_ext_degree_sum_le_three hmax.free u₁.1.2 u₂.1.2 u₃.1.2 hpnd
    h12 h23 h31 hw1_ne hw1_na hw2_ne hw2_na hw12_ind
  let C₃ : Finset V := {p₁, p₂, p₃}
  have hC3_sub : C₃ ⊆ G.neighborFinset uStar := fun u hu ↦ by
    simp only [C₃, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> rw [mem_neighborFinset]; exacts [u₁.1.2, u₂.1.2, u₃.1.2]
  have hx_C3 : ∀ u ∈ C₃, x u = x uStar := fun u hu ↦ by
    simp only [C₃, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have heig_w {w w' : V} (hw : w ∈ extVerts G uStar)
      (hfiltW : (extVerts G uStar).filter (G.Adj w) = {w'}) :
      G.adjSpectralRadius * x w = x w' + (∑ u ∈ C₃, if G.Adj w u then x u else 0) +
        ∑ u ∈ G.neighborFinset uStar \ C₃, if G.Adj w u then x u else 0 := by
    have hwna : ¬ G.Adj w uStar := fun h ↦ ((mem_extVerts_iff G uStar w).mp hw).2 h.symm
    have hsplit : G.neighborFinset w = {w'} ∪ (G.neighborFinset uStar).filter (G.Adj w) := by
      rw [← hfiltW]; ext z
      simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset, mem_extVerts_iff]
      exact ⟨fun hwz ↦ if huz : G.Adj uStar z then .inr ⟨huz, hwz⟩
        else .inl ⟨⟨fun h ↦ hwna (h ▸ hwz), huz⟩, hwz⟩, fun h ↦ h.elim (·.2) (·.2)⟩
    have hdisj : Disjoint ({w'} : Finset V) ((G.neighborFinset uStar).filter (G.Adj w)) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ((mem_extVerts_iff G uStar z).mp
        (Finset.mem_filter.mp (hfiltW ▸ hz1 : z ∈ (extVerts G uStar).filter (G.Adj w))).1).2
        ((mem_neighborFinset G uStar z).mp (Finset.mem_filter.mp hz2).1)
    rw [eig_eq_sum_neighborFinset hx_eig w, hsplit, Finset.sum_union hdisj, Finset.sum_singleton,
      Finset.sum_filter, ← Finset.sum_sdiff hC3_sub]; ring
  have heig1 := heig_w hw1_ext hfiltW1; have heig2 := heig_w hw2_ext hfiltW2
  rw [hxw1, hxw2] at heig1 heig2
  have hCw (w : V) : (∑ u ∈ C₃, if G.Adj w u then x u else 0) =
      ((C₃.filter (G.Adj w)).card : ℝ) * x uStar := by
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun u hu ↦ hx_C3 u (Finset.mem_filter.mp hu).1,
      Finset.sum_const, nsmul_eq_mul]
  have hC3_le : (∑ u ∈ C₃, if G.Adj w₁ u then x u else 0) +
      (∑ u ∈ C₃, if G.Adj w₂ u then x u else 0) ≤ 3 * x uStar := by
    rw [hCw w₁, hCw w₂, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast htri_sum) (hx_pos uStar).le
  have hrest_le (w : V) : (∑ u ∈ G.neighborFinset uStar \ C₃, if G.Adj w u then x u else 0) ≤
      ∑ u ∈ G.neighborFinset uStar \ C₃, x u :=
    Finset.sum_le_sum fun u _ ↦ by split_ifs <;> [exact le_rfl; exact (hx_pos u).le]
  have heig_uStar : G.adjSpectralRadius * x uStar =
      3 * x uStar + ∑ u ∈ G.neighborFinset uStar \ C₃, x u := by
    have ⟨hn12, hn13, hn23⟩ : p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by simp at hpnd; tauto
    have hC3_card : C₃.card = 3 := by simp [C₃, Finset.card_insert_of_notMem, hn12, hn13, hn23]
    rw [eig_eq_sum_neighborFinset hx_eig uStar, ← Finset.sum_sdiff hC3_sub, add_comm,
      Finset.sum_congr rfl hx_C3, Finset.sum_const, hC3_card, nsmul_eq_mul]; norm_num
  linarith [hx_pos uStar, hrest_le w₁, hrest_le w₂]

end

end Papers.arxiv_2410_07721
