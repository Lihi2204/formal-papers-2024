module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.Defs
public import Papers.arxiv_2403_04905.HananiTutteK33
public import PaperLib.Combinatorics.SpectralGraph.BoundaryFlow

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Flow–Metric Duality for Planar Region Intersection Graphs

Establishes the degree-weighted convex flow–metric duality step in Lee's $O(\sqrt{m})$ separator
theorem for finite region intersection graphs over topologically planar host graphs:

1. Six-subset double-counting over `exists_disjoint_crossing_k33_of_planar` shows that every
   integral routing of $K_{|U|}$ incurs at least $|U|^4 / 1500$ vertex-disjoint region-crossing
   edge pairs.
2. Independent path rounding and Cauchy–Schwarz yield a degree-weighted congestion lower bound
   $|U|^4 / 750 \le \sum_u (\deg(u) + 1) C_F(u)^2$.
3. Minimizing this convex functional over unit complete boundary flows produces a nonnegative
   vertex weight $s : U \to \mathbb{R}_{\ge 0}$ with $\sum_u s(u) \le 2\sqrt{|E(H)|}$ and
   $\sum_{a, b} d_s(a, b) \ge |U|^2 / 15$.

## Main results

- `exists_weight_sum_le_and_dist_ge`: existence of the dual vertex metric weight `s`.

## References

- J. R. Lee, *Separators in region intersection graphs*, ITCS 2017, arXiv:1602.07642.
-/

public section

namespace Papers.arxiv_2403_04905

open SimpleGraph Finset
open scoped BigOperators

/-! ### 1. Six-Subset $K_{3,3}$ Crossing Lower Bound and Degree-Weighted Congestion -/

section WeightedCongestion

variable {U V₀ : Type*} [Fintype U] [DecidableEq U] [DecidableEq V₀]

private lemma fifteen_mul_choose_six (k : ℕ) :
    15 * k.choose 6 = k.choose 4 * (k - 4).choose 2 := by
  have h1 := Nat.choose_mul (n := k) (k := 6) (s := 4) (by omega)
  -- `k.choose 6 * (6).choose 4 = k.choose 4 * (k - 4).choose (6 - 4)`
  have h64 : (6 : ℕ).choose 4 = 15 := by decide
  rw [h64, show 6 - 4 = 2 by omega] at h1
  linarith

private lemma pow_four_div_100_le_choose_four {k : ℕ} (hk : 6 ≤ k) :
    (k : ℝ) ^ 4 / 100 ≤ (k.choose 4 : ℝ) := by
  have hmul : 24 * k.choose 4 = k * (k - 1) * (k - 2) * (k - 3) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose k 4
    have hfact : Nat.factorial 4 = 24 := by decide
    rw [hfact] at hdesc
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero] at hdesc
    rw [← hdesc]; ring
  have hreal : 24 * (k.choose 4 : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    have hcast : (24 * k.choose 4 : ℝ) = ((k * (k - 1) * (k - 2) * (k - 3) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
    push_cast at hcast ⊢
    linarith
  have hk' : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (5 / 6 : ℝ) * k ≤ k - 1 := by linarith
  have h2 : (2 / 3 : ℝ) * k ≤ k - 2 := by linarith
  have h3 : (1 / 2 : ℝ) * k ≤ k - 3 := by linarith
  have hprod : (5 / 18 : ℝ) * (k : ℝ) ^ 4 ≤
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    have ha : (0 : ℝ) ≤ k := by linarith
    have hb : (0 : ℝ) ≤ (5 / 6 : ℝ) * k := by positivity
    have hc : (0 : ℝ) ≤ (2 / 3 : ℝ) * k := by positivity
    have hd : (0 : ℝ) ≤ (1 / 2 : ℝ) * k := by positivity
    have hp1 : (k : ℝ) * ((5 / 6 : ℝ) * k) ≤ (k : ℝ) * ((k : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left h1 ha
    have hp2 : ((k : ℝ) * ((5 / 6 : ℝ) * k)) * ((2 / 3 : ℝ) * k) ≤
        ((k : ℝ) * ((k : ℝ) - 1)) * ((k : ℝ) - 2) :=
      mul_le_mul hp1 h2 hc (by nlinarith)
    have hp3 : (((k : ℝ) * ((5 / 6 : ℝ) * k)) * ((2 / 3 : ℝ) * k)) * ((1 / 2 : ℝ) * k) ≤
        (((k : ℝ) * ((k : ℝ) - 1)) * ((k : ℝ) - 2)) * ((k : ℝ) - 3) :=
      mul_le_mul hp2 h3 hd (by nlinarith)
    linarith
  have hk4 : 0 ≤ (k : ℝ) ^ 4 := by positivity
  linarith

private abbrev completeEdgeFinset (W : Type*) [Fintype W] [DecidableEq W] :=
  (⊤ : SimpleGraph (Finset.univ : Finset W)).edgeFinset

private noncomputable def routeRegion {H : SimpleGraph U} (R : U → Finset V₀)
    (choice : ∀ e : completeEdgeFinset U, H.Path (e.1.out.1 : U) (e.1.out.2 : U))
    (e : completeEdgeFinset U) : Finset V₀ :=
  (choice e).1.support.toFinset.biUnion R

private noncomputable def disjointCrossPairs {H : SimpleGraph U} (R : U → Finset V₀)
    (choice : ∀ e : completeEdgeFinset U, H.Path (e.1.out.1 : U) (e.1.out.2 : U)) :
    Finset (Sym2 (completeEdgeFinset U)) :=
  @Finset.filter (Sym2 (completeEdgeFinset U))
    (fun p ↦ ∃ e₁ e₂ : completeEdgeFinset U,
      p = s(e₁, e₂) ∧ Disjoint (e₁.1.toFinset) (e₂.1.toFinset) ∧
      (routeRegion R choice e₁ ∩ routeRegion R choice e₂).Nonempty)
    (Classical.decPred _) Finset.univ

private lemma card_disjointCrossPairs_ge {H : SimpleGraph U} {G₀ : SimpleGraph V₀}
    {R : U → Finset V₀} (hR : IsRegionIntersectionGraph H G₀ R)
    (hPlan : G₀.IsTopologicallyPlanar) (hcard : 6 ≤ Fintype.card U)
    (choice : ∀ e : completeEdgeFinset U, H.Path (e.1.out.1 : U) (e.1.out.2 : U)) :
    (Fintype.card U : ℝ) ^ 4 / 1500 ≤ (#(disjointCrossPairs R choice) : ℝ) := by
  classical
  let K6 := (Finset.univ : Finset U).powersetCard 6
  let C := disjointCrossPairs R choice
  let ep : Sym2 (completeEdgeFinset U) → Finset U := fun p ↦
    p.toFinset.biUnion fun e ↦ e.1.toFinset.image Subtype.val
  -- Every 6-subset `T ∈ K6` contains the 4 endpoints of some crossing pair `p ∈ C`!
  have hhit : ∀ T ∈ K6, ∃ p ∈ C, ep p ⊆ T := by
    intro T hT
    have hTcard : T.card = 6 := (Finset.mem_powersetCard.mp hT).2
    have hcard_eq : Fintype.card (Fin 3 ⊕ Fin 3) = Fintype.card T := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hTcard]
    let σ : Fin 3 ⊕ Fin 3 ≃ T := Fintype.equivOfCardEq hcard_eq
    let a : Fin 3 → U := fun i ↦ (σ (Sum.inl i)).1
    let b : Fin 3 → U := fun j ↦ (σ (Sum.inr j)).1
    have hab_ne : ∀ i j : Fin 3, a i ≠ b j := fun i j h ↦ by
      have h' : σ (Sum.inl i) = σ (Sum.inr j) := Subtype.ext h
      exact Sum.inl_ne_inr (σ.injective h')
    let edgeOf : Fin 3 → Fin 3 → completeEdgeFinset U := fun i j ↦
      ⟨s(⟨a i, Finset.mem_univ _⟩, ⟨b j, Finset.mem_univ _⟩), by
        rw [mem_edgeFinset, mem_edgeSet, top_adj]
        exact fun h ↦ hab_ne i j (congrArg (fun x : (Finset.univ : Finset U) ↦ x.1) h)⟩
    let Q : Fin 3 → Fin 3 → Finset V₀ := fun i j ↦ routeRegion R choice (edgeOf i j)
    have hQ_sub : ∀ i j : Fin 3, R (a i) ⊆ Q i j ∧ R (b j) ⊆ Q i j := fun i j ↦ by
      have hpair : s((edgeOf i j).1.out.1, (edgeOf i j).1.out.2) =
          s(⟨a i, Finset.mem_univ _⟩, ⟨b j, Finset.mem_univ _⟩) :=
        Sym2.mk_fst_out_snd_out _
      have hs := (choice (edgeOf i j)).1.start_mem_support
      have ht := (choice (edgeOf i j)).1.end_mem_support
      rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : ((edgeOf i j).1.out.1 : U) = a i := congrArg Subtype.val h1
        have h2' : ((edgeOf i j).1.out.2 : U) = b j := congrArg Subtype.val h2
        exact ⟨fun z hz ↦ Finset.mem_biUnion.mpr ⟨a i, List.mem_toFinset.mpr (h1' ▸ hs), hz⟩,
          fun z hz ↦ Finset.mem_biUnion.mpr ⟨b j, List.mem_toFinset.mpr (h2' ▸ ht), hz⟩⟩
      · have h1' : ((edgeOf i j).1.out.1 : U) = b j := congrArg Subtype.val h1
        have h2' : ((edgeOf i j).1.out.2 : U) = a i := congrArg Subtype.val h2
        exact ⟨fun z hz ↦ Finset.mem_biUnion.mpr ⟨a i, List.mem_toFinset.mpr (h2' ▸ ht), hz⟩,
          fun z hz ↦ Finset.mem_biUnion.mpr ⟨b j, List.mem_toFinset.mpr (h1' ▸ hs), hz⟩⟩
    obtain ⟨i₁, j₁, i₂, j₂, hi, hj, hinter⟩ := exists_disjoint_crossing_k33_of_planar hPlan
      (fun i ↦ R (a i)) (fun j ↦ R (b j)) Q (fun i ↦ hR.1 (a i)) (fun j ↦ hR.1 (b j))
      (fun i j ↦ (hQ_sub i j).1) (fun i j ↦ (hQ_sub i j).2)
      (fun i j ↦ hR.connected_biUnion_support (choice (edgeOf i j)).1)
    let e₁ := edgeOf i₁ j₁
    let e₂ := edgeOf i₂ j₂
    have hdisj_e : Disjoint e₁.1.toFinset e₂.1.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [e₁, e₂, edgeOf, Sym2.mem_toFinset, Sym2.mem_iff] at hx₁ hx₂
      rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2
      · have hval : (σ (Sum.inl i₁)).1 = (σ (Sum.inl i₂)).1 :=
          congrArg (fun z : (Finset.univ : Finset U) ↦ z.1) (h1.symm.trans h2)
        exact hi (Sum.inl.inj (σ.injective (Subtype.ext hval)))
      · exact hab_ne i₁ j₂
          (congrArg (fun z : (Finset.univ : Finset U) ↦ z.1) (h1.symm.trans h2))
      · exact hab_ne i₂ j₁
          (congrArg (fun z : (Finset.univ : Finset U) ↦ z.1) (h2.symm.trans h1))
      · have hval : (σ (Sum.inr j₁)).1 = (σ (Sum.inr j₂)).1 :=
          congrArg (fun z : (Finset.univ : Finset U) ↦ z.1) (h1.symm.trans h2)
        exact hj (Sum.inr.inj (σ.injective (Subtype.ext hval)))
    refine ⟨s(e₁, e₂), ?_, ?_⟩
    · dsimp only [C, disjointCrossPairs]
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨Finset.mem_univ _, e₁, e₂, rfl, hdisj_e, hinter⟩
    · intro u hu
      obtain ⟨e, he, hu'⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu'
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at he
      rcases he with rfl | rfl
      · simp only [e₁, edgeOf, Sym2.mem_toFinset, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact (σ (Sum.inl i₁)).2
        · exact (σ (Sum.inr j₁)).2
      · simp only [e₂, edgeOf, Sym2.mem_toFinset, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact (σ (Sum.inl i₂)).2
        · exact (σ (Sum.inr j₂)).2
  -- Each `p ∈ C` has `|ep p| = 4`, so lies in `(k - 4).choose 2` sets `T ∈ K6`.
  have hep_card : ∀ p ∈ C, (ep p).card = 4 := by
    intro p hp
    obtain ⟨e₁, e₂, rfl, hdisj, _⟩ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
    have hcard_e : ∀ e : completeEdgeFinset U, (e.1.toFinset.image Subtype.val).card = 2 := by
      intro ⟨e, he⟩
      induction e using Sym2.ind with | _ x y =>
      have hne : x ≠ y := (mem_edgeFinset.mp he)
      have hset : s(x, y).toFinset.image Subtype.val = {x.1, y.1} := by
        ext z; simp [Sym2.mem_iff, eq_comm]
      rw [hset, Finset.card_pair (fun h ↦ hne (Subtype.ext h))]
    have hne12 : e₁ ≠ e₂ := fun h ↦ by
      subst h
      have hne_set : e₁.1.toFinset.Nonempty := by
        induction e₁.1 using Sym2.ind with | _ x y => exact ⟨x, by simp⟩
      obtain ⟨x, hx⟩ := hne_set
      exact Finset.disjoint_left.mp hdisj hx hx
    have hdisj_img : Disjoint (e₁.1.toFinset.image Subtype.val)
        (e₂.1.toFinset.image Subtype.val) := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hu₂
      have : x₁ = x₂ := Subtype.ext heq.symm
      exact Finset.disjoint_left.mp hdisj hx₁ (this ▸ hx₂)
    have hto : s(e₁, e₂).toFinset = {e₁, e₂} := by ext x; simp
    rw [show ep s(e₁, e₂) = (e₁.1.toFinset.image Subtype.val) ∪ (e₂.1.toFinset.image Subtype.val) by
        dsimp only [ep]; rw [hto, Finset.biUnion_insert, Finset.singleton_biUnion],
      Finset.card_union_of_disjoint hdisj_img, hcard_e e₁, hcard_e e₂]
  -- Double counting `{(T, p) : T ∈ K6, p ∈ C, ep p ⊆ T}`:
  have hdouble : #K6 ≤ #C * (Fintype.card U - 4).choose 2 := by
    have h1 : #K6 ≤ ∑ T ∈ K6, #(C.filter fun p ↦ ep p ⊆ T) := by
      calc #K6 = ∑ _T ∈ K6, 1 := by simp
        _ ≤ ∑ T ∈ K6, #(C.filter fun p ↦ ep p ⊆ T) := Finset.sum_le_sum fun T hT ↦ by
            obtain ⟨p, hp, hsub⟩ := hhit T hT
            exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hsub⟩⟩
    have h2 : ∑ T ∈ K6, #(C.filter fun p ↦ ep p ⊆ T) =
        ∑ p ∈ C, #(K6.filter fun T ↦ ep p ⊆ T) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have h3 : ∀ p ∈ C, #(K6.filter fun T ↦ ep p ⊆ T) = (Fintype.card U - 4).choose 2 := by
      intro p hp
      have hcard4 := hep_card p hp
      let Rest := (Finset.univ : Finset U) \ ep p
      have hRest_card : #Rest = Fintype.card U - 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard4]
      rw [← hRest_card, ← Finset.card_powersetCard 2 Rest]
      refine Finset.card_bij (fun T _ ↦ T \ ep p) (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
        (fun S hS ↦ ?_)
      · obtain ⟨hTK, hsub⟩ := Finset.mem_filter.mp hT
        have hT6 := (Finset.mem_powersetCard.mp hTK).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
        rw [Finset.card_sdiff_of_subset hsub, hT6, hcard4]
      · have hsub₁ := (Finset.mem_filter.mp hT₁).2
        have hsub₂ := (Finset.mem_filter.mp hT₂).2
        rw [← Finset.sdiff_union_of_subset hsub₁, ← Finset.sdiff_union_of_subset hsub₂, heq]
      · obtain ⟨hSRest, hS2⟩ := Finset.mem_powersetCard.mp hS
        have hdisjS : Disjoint S (ep p) := Finset.disjoint_left.mpr fun x hxS hxp ↦
          (Finset.mem_sdiff.mp (hSRest hxS)).2 hxp
        refine ⟨S ∪ ep p, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisjS, hS2, hcard4]⟩,
          Finset.subset_union_right⟩, ?_⟩
        exact Finset.union_sdiff_cancel_right hdisjS
    rw [h2] at h1
    calc #K6 ≤ ∑ p ∈ C, #(K6.filter fun T ↦ ep p ⊆ T) := h1
      _ = ∑ _p ∈ C, (Fintype.card U - 4).choose 2 := Finset.sum_congr rfl h3
      _ = #C * (Fintype.card U - 4).choose 2 := by rw [Finset.sum_const, smul_eq_mul]
  have hK6_card : #K6 = (Fintype.card U).choose 6 := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  rw [hK6_card] at hdouble
  have hch_pos : 0 < (Fintype.card U - 4).choose 2 :=
    Nat.choose_pos (by omega)
  have h15 : (Fintype.card U).choose 4 ≤ 15 * #C := by
    have hm1 := fifteen_mul_choose_six (Fintype.card U)
    have hm2 : 15 * (Fintype.card U).choose 6 ≤ (15 * #C) * (Fintype.card U - 4).choose 2 := by
      have := Nat.mul_le_mul_left 15 hdouble
      linarith
    rw [hm1] at hm2
    exact Nat.le_of_mul_le_mul_right hm2 hch_pos
  have h15r : ((Fintype.card U).choose 4 : ℝ) ≤ 15 * (#C : ℝ) := by exact_mod_cast h15
  have hpow := pow_four_div_100_le_choose_four hcard
  linarith

private lemma sum_prod_choice_eq_one {H : SimpleGraph U} [DecidableRel H.Adj]
    {F : BoundaryFlow H Finset.univ ⊤} (hsum : ∀ e, ∑ p, F e p = 1) :
    (∑ c : ∀ e : completeEdgeFinset U, H.Path (e.1.out.1 : U) (e.1.out.2 : U),
      ∏ e : completeEdgeFinset U, F e (c e)) = 1 := by
  simpa only [hsum, Finset.prod_const_one] using
    (Fintype.prod_sum (fun (e : completeEdgeFinset U) p ↦ F e p)).symm

private lemma sum_prod_choice_indicator_pair {H : SimpleGraph U} [DecidableRel H.Adj]
    {F : BoundaryFlow H Finset.univ ⊤} (hsum : ∀ e, ∑ p, F e p = 1)
    {e₁ e₂ : completeEdgeFinset U} (hne : e₁ ≠ e₂) (u₁ u₂ : U) :
    (∑ c : ∀ e : completeEdgeFinset U, H.Path (e.1.out.1 : U) (e.1.out.2 : U),
      (∏ e : completeEdgeFinset U, F e (c e)) *
        ((if u₁ ∈ (c e₁).1.support then (1 : ℝ) else 0) *
          (if u₂ ∈ (c e₂).1.support then (1 : ℝ) else 0))) =
      (∑ p, if u₁ ∈ p.1.support then F e₁ p else 0) *
        (∑ p, if u₂ ∈ p.1.support then F e₂ p else 0) := by
  let g : ∀ e : completeEdgeFinset U, H.Path (e.1.out.1 : U) (e.1.out.2 : U) → ℝ :=
    fun e p ↦
      if e = e₁ then (if u₁ ∈ p.1.support then F e p else 0)
      else if e = e₂ then (if u₂ ∈ p.1.support then F e p else 0)
      else F e p
  have he₂_mem : e₂ ∈ Finset.univ.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hpoint : ∀ c : ∀ e : completeEdgeFinset U, H.Path (e.1.out.1 : U) (e.1.out.2 : U),
      (∏ e : completeEdgeFinset U, F e (c e)) *
        ((if u₁ ∈ (c e₁).1.support then (1 : ℝ) else 0) *
          (if u₂ ∈ (c e₂).1.support then (1 : ℝ) else 0)) =
        ∏ e : completeEdgeFinset U, g e (c e) := fun c ↦ by
    have hprod_eq : ∏ e ∈ (Finset.univ.erase e₁).erase e₂, F e (c e) =
        ∏ e ∈ (Finset.univ.erase e₁).erase e₂, g e (c e) :=
      Finset.prod_congr rfl fun e he ↦ by
        have h2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
        have h1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
        simp [g, h1, h2]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e₁),
      ← Finset.prod_erase_mul (Finset.univ.erase e₁) _ he₂_mem,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ e₁),
      ← Finset.prod_erase_mul (Finset.univ.erase e₁) _ he₂_mem, hprod_eq]
    simp only [g, ↓reduceIte, hne.symm]; split_ifs <;> ring
  simp_rw [hpoint, ← Fintype.prod_sum]
  have hprod1 : ∏ e ∈ (Finset.univ.erase e₁).erase e₂, (∑ p, g e p) = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      have h2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
      have h1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      simp only [g, h1, h2, ↓reduceIte]
      exact hsum e
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e₁),
    ← Finset.prod_erase_mul (Finset.univ.erase e₁) _ he₂_mem, hprod1, one_mul, mul_comm]
  simp [g, hne.symm]

/-- **Degree-weighted vertex $2$-congestion lower bound** for planar region intersection graphs:
for every connected region intersection graph `H` on `U` (`|U| ≥ 2`) over a topologically planar
host graph `G₀`, every unit complete boundary flow `F` satisfies
`|U| ^ 4 / 750 ≤ ∑ u : U, (H.degree u + 1) * C_F(u) ^ 2`. -/
private lemma weighted_congestion_sq_ge {H : SimpleGraph U} [DecidableRel H.Adj]
    {G₀ : SimpleGraph V₀} {R : U → Finset V₀}
    (hR : IsRegionIntersectionGraph H G₀ R) (hPlan : G₀.IsTopologicallyPlanar)
    (hcard : 2 ≤ Fintype.card U) {F : BoundaryFlow H Finset.univ ⊤}
    (hF : IsUnitCompleteBoundaryFlow H Finset.univ F) :
    (Fintype.card U : ℝ) ^ 4 / 750 ≤
      ∑ u : U, ((H.degree u : ℝ) + 1) * vertexCongestion H Finset.univ ⊤ F u ^ 2 := by
  by_cases h6 : 6 ≤ Fintype.card U
  · obtain ⟨hnn, hsum⟩ := hF
    let w : (∀ e : completeEdgeFinset U, H.Path (e.1.out.1 : U) (e.1.out.2 : U)) → ℝ :=
      fun c ↦ ∏ e : completeEdgeFinset U, F e (c e)
    have hw_nn : ∀ c, 0 ≤ w c := fun c ↦ Finset.prod_nonneg fun e _ ↦ hnn e (c e)
    have hw_sum : ∑ c, w c = 1 := sum_prod_choice_eq_one hsum
    let ind : (∀ e : completeEdgeFinset U, H.Path (e.1.out.1 : U) (e.1.out.2 : U)) →
        U → completeEdgeFinset U → ℝ := fun c u e ↦ if u ∈ (c e).1.support then 1 else 0
    -- For every deterministic `choice`, `2 * #(disjointCrossPairs) ≤ ∑ u₁, ∑ u₂ ∈ N[u₁], ∑ e₁ ≠ e₂,
    -- ...`!
    have hdet_bound : ∀ c : ∀ e : completeEdgeFinset U, H.Path (e.1.out.1 : U) (e.1.out.2 : U),
        2 * (#(disjointCrossPairs R c) : ℝ) ≤
          ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁),
            ∑ e₁ : completeEdgeFinset U, ∑ e₂ : completeEdgeFinset U,
              if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂ := by
      intro c
      let OrdCross := (Finset.univ : Finset (completeEdgeFinset U × completeEdgeFinset U)).filter
        fun p ↦ p.1 ≠ p.2 ∧ (routeRegion R c p.1 ∩ routeRegion R c p.2).Nonempty
      have h2_le_ord : 2 * #(disjointCrossPairs R c) ≤ #OrdCross := by
        -- Each `p = s(e₁, e₂) ∈ disjointCrossPairs` maps to two distinct ordered pairs `(e₁, e₂),
        -- (e₂, e₁)`!
        let fpair : Sym2 (completeEdgeFinset U) →
            Finset (completeEdgeFinset U × completeEdgeFinset U) :=
          fun p ↦ Finset.univ.filter fun q ↦ q.1 ≠ q.2 ∧ s(q.1, q.2) = p
        have hdisj_f : (disjointCrossPairs R c : Set (Sym2 (completeEdgeFinset U))).PairwiseDisjoint
            fpair := fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦
          hne ((Finset.mem_filter.mp hq₁).2.2.symm.trans (Finset.mem_filter.mp hq₂).2.2)
        have hsub_ord : (disjointCrossPairs R c).biUnion fpair ⊆ OrdCross := by
          intro q hq
          obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
          obtain ⟨e₁, e₂, rfl, hdisj, hinter⟩ :=
            ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
          obtain ⟨hqne, hqeq⟩ := (Finset.mem_filter.mp hqp).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hqne, ?_⟩
          rcases Sym2.eq_iff.mp hqeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hinter
          · rwa [Finset.inter_comm]
        have hcard2 : ∀ p ∈ disjointCrossPairs R c, 2 ≤ #(fpair p) := fun p hp ↦ by
          obtain ⟨e₁, e₂, rfl, hdisj, _⟩ :=
            ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
          have hne12 : e₁ ≠ e₂ := fun h ↦ by
            subst h
            have hne_set : e₁.1.toFinset.Nonempty := by
              induction e₁.1 using Sym2.ind with | _ x y => exact ⟨x, by simp⟩
            obtain ⟨x, hx⟩ := hne_set
            exact Finset.disjoint_left.mp hdisj hx hx
          have hsub2 : ({(e₁, e₂), (e₂, e₁)} : Finset _) ⊆ fpair s(e₁, e₂) := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne12, rfl⟩
            · rw [Finset.mem_singleton.mp hq']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne12.symm, Sym2.eq_swap⟩
          calc 2 = #({(e₁, e₂), (e₂, e₁)} : Finset _) :=
                (Finset.card_pair fun h ↦ hne12 (Prod.mk.inj h).1).symm
            _ ≤ #(fpair s(e₁, e₂)) := Finset.card_le_card hsub2
        calc 2 * #(disjointCrossPairs R c)
            = ∑ _p ∈ disjointCrossPairs R c, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ disjointCrossPairs R c, #(fpair p) := Finset.sum_le_sum hcard2
          _ = #((disjointCrossPairs R c).biUnion fpair) := (Finset.card_biUnion hdisj_f).symm
          _ ≤ #OrdCross := Finset.card_le_card hsub_ord
      have hord_le : (#OrdCross : ℝ) ≤
          ∑ e₁ : completeEdgeFinset U, ∑ e₂ : completeEdgeFinset U,
            if e₁ = e₂ then (0 : ℝ) else
              ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), ind c u₁ e₁ * ind c u₂ e₂ := by
        have hsum_ord : (#OrdCross : ℝ) = ∑ e₁ : completeEdgeFinset U, ∑ e₂ : completeEdgeFinset U,
            if e₁ ≠ e₂ ∧ (routeRegion R c e₁ ∩ routeRegion R c e₂).Nonempty
            then (1 : ℝ) else 0 := by
          rw [← Finset.sum_product', Finset.univ_product_univ]
          simp [OrdCross, Finset.sum_boole]
        rw [hsum_ord]
        refine Finset.sum_le_sum fun e₁ _ ↦ Finset.sum_le_sum fun e₂ _ ↦ ?_
        by_cases heq : e₁ = e₂
        · simp [heq]
        · simp only [heq, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
          by_cases hint : (routeRegion R c e₁ ∩ routeRegion R c e₂).Nonempty
          · simp only [hint, ↓reduceIte]
            obtain ⟨z, hz⟩ := hint
            obtain ⟨u₁, hu₁, hzu₁⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).1
            obtain ⟨u₂, hu₂, hzu₂⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).2
            have hu₂_mem : u₂ ∈ insert u₁ (H.neighborFinset u₁) := by
              by_cases hu12 : u₁ = u₂
              · subst hu12; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem ((mem_neighborFinset H u₁ u₂).mpr
                  ((hR.2.2 u₁ u₂).mpr ⟨hu12, ⟨z, Finset.mem_inter.mpr ⟨hzu₁, hzu₂⟩⟩⟩))
            have hterm1 : ind c u₁ e₁ * ind c u₂ e₂ = 1 := by
              simp [ind, List.mem_toFinset.mp hu₁, List.mem_toFinset.mp hu₂]
            have hind_nn : ∀ u₁' u₂', 0 ≤ ind c u₁' e₁ * ind c u₂' e₂ := fun u₁' u₂' ↦ by
              dsimp only [ind]; split_ifs <;> norm_num
            calc (1 : ℝ) = ind c u₁ e₁ * ind c u₂ e₂ := hterm1.symm
              _ ≤ ∑ u₂' ∈ insert u₁ (H.neighborFinset u₁), ind c u₁ e₁ * ind c u₂' e₂ :=
                  Finset.single_le_sum (f := fun u₂' ↦ ind c u₁ e₁ * ind c u₂' e₂)
                    (fun u₂' _ ↦ hind_nn u₁ u₂') hu₂_mem
              _ ≤ ∑ u₁' : U, ∑ u₂' ∈ insert u₁' (H.neighborFinset u₁'),
                    ind c u₁' e₁ * ind c u₂' e₂ :=
                  Finset.single_le_sum
                    (f := fun u₁' ↦ ∑ u₂' ∈ insert u₁' (H.neighborFinset u₁'),
                      ind c u₁' e₁ * ind c u₂' e₂)
                    (fun u₁' _ ↦ Finset.sum_nonneg fun u₂' _ ↦ hind_nn u₁' u₂')
                    (Finset.mem_univ u₁)
          · simp only [hint, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
              dsimp only [ind]; split_ifs <;> norm_num
      have hcomm' :
          (∑ e₁ : completeEdgeFinset U, ∑ e₂ : completeEdgeFinset U,
            if e₁ = e₂ then (0 : ℝ) else
              ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), ind c u₁ e₁ * ind c u₂ e₂) =
          ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁),
            ∑ e₁ : completeEdgeFinset U, ∑ e₂ : completeEdgeFinset U,
              if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂ := by
        have hpush : ∀ e₁ e₂ : completeEdgeFinset U,
            (if e₁ = e₂ then (0 : ℝ) else
              ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), ind c u₁ e₁ * ind c u₂ e₂) =
            ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁),
              if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂ := fun e₁ e₂ ↦ by
          by_cases h : e₁ = e₂ <;> simp [h]
        simp_rw [hpush]
        calc ∑ e₁, ∑ e₂, ∑ u₁, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), _
            = ∑ e₁, ∑ u₁, ∑ e₂, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ u₁, ∑ e₁, ∑ e₂, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), _ := Finset.sum_comm
          _ = ∑ u₁, ∑ e₁, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), ∑ e₂, _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ u₁, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), ∑ e₁, ∑ e₂, _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have h2r : 2 * (#(disjointCrossPairs R c) : ℝ) ≤ (#OrdCross : ℝ) := by
        exact_mod_cast h2_le_ord
      exact h2r.trans (hord_le.trans_eq hcomm')
    -- Expectation of the RHS over independent path rounding `w c = ∏ F e (c e)`:
    have hexp_pair : ∀ u₁ u₂ : U,
        (∑ c, w c * ∑ e₁ : completeEdgeFinset U, ∑ e₂ : completeEdgeFinset U,
          if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂) ≤
            vertexCongestion H Finset.univ ⊤ F u₁ * vertexCongestion H Finset.univ ⊤ F u₂ := by
      intro u₁ u₂
      let f1 : completeEdgeFinset U → ℝ := fun e ↦ ∑ p, if u₁ ∈ p.1.support then F e p else 0
      let f2 : completeEdgeFinset U → ℝ := fun e ↦ ∑ p, if u₂ ∈ p.1.support then F e p else 0
      have hf1_nn : ∀ e, 0 ≤ f1 e := fun e ↦
        Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact hnn e p; exact le_rfl]
      have hf2_nn : ∀ e, 0 ≤ f2 e := fun e ↦
        Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact hnn e p; exact le_rfl]
      have hexp :
          (∑ c, w c * ∑ e₁ : completeEdgeFinset U, ∑ e₂ : completeEdgeFinset U,
            if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂) =
          ∑ e₁ : completeEdgeFinset U, ∑ e₂ : completeEdgeFinset U,
            if e₁ = e₂ then (0 : ℝ) else ∑ c, w c * (ind c u₁ e₁ * ind c u₂ e₂) := by
        calc _ = ∑ c, ∑ e₁, ∑ e₂,
                w c * (if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂) :=
              Finset.sum_congr rfl fun c _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          _ = ∑ e₁, ∑ e₂, ∑ c,
                w c * (if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ by
              by_cases heq : e₁ = e₂ <;> simp [heq]
      rw [hexp, vertexCongestion_def, vertexCongestion_def, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun e₁ _ ↦ Finset.sum_le_sum fun e₂ _ ↦ ?_
      by_cases heq : e₁ = e₂
      · subst heq; simp only [↓reduceIte]
        exact mul_nonneg (hf1_nn e₁) (hf2_nn e₁)
      · simp only [heq, ↓reduceIte]
        exact le_of_eq (sum_prod_choice_indicator_pair hsum heq u₁ u₂)
    -- AM-GM: `∑ u₁, ∑ u₂ ∈ N[u₁], C(u₁) * C(u₂) ≤ ∑ u, (deg u + 1) * C(u)^2`!
    have hamgm :
        (∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁),
          vertexCongestion H Finset.univ ⊤ F u₁ * vertexCongestion H Finset.univ ⊤ F u₂) ≤
        ∑ u : U, ((H.degree u : ℝ) + 1) * vertexCongestion H Finset.univ ⊤ F u ^ 2 := by
      let C : U → ℝ := vertexCongestion H Finset.univ ⊤ F
      have hsymm_sum :
          (∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), C u₂ ^ 2) =
          ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), C u₁ ^ 2 := by
        have h1 : ∀ f : U → U → ℝ,
            (∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), f u₁ u₂) =
            ∑ u₁ : U, ∑ u₂ : U, if u₁ = u₂ ∨ H.Adj u₁ u₂ then f u₁ u₂ else 0 := fun f ↦
          Finset.sum_congr rfl fun u₁ _ ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by
              ext u₂; simp only [Finset.mem_insert, mem_neighborFinset, Finset.mem_filter,
                Finset.mem_univ, true_and]; exact ⟨fun h ↦ h.imp Eq.symm id,
                  fun h ↦ h.imp Eq.symm id⟩)
              fun _ _ ↦ rfl
        rw [h1 (fun _ u₂ ↦ C u₂ ^ 2), h1 (fun u₁ _ ↦ C u₁ ^ 2), Finset.sum_comm]
        exact Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ by
          have hiff : (u₂ = u₁ ∨ H.Adj u₂ u₁) ↔ (u₁ = u₂ ∨ H.Adj u₁ u₂) :=
            ⟨fun h ↦ h.imp Eq.symm SimpleGraph.Adj.symm, fun h ↦ h.imp Eq.symm SimpleGraph.Adj.symm⟩
          simp [hiff]
      have hcard_ins : ∀ u₁ : U, (#(insert u₁ (H.neighborFinset u₁)) : ℝ) = (H.degree u₁ : ℝ) + 1 :=
        fun u₁ ↦ by
          rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]), Nat.cast_add,
            Nat.cast_one]
          rfl
      have hsq_eq :
          (∑ u₁ : U, ∑ _u₂ ∈ insert u₁ (H.neighborFinset u₁), C u₁ ^ 2) =
          ∑ u : U, ((H.degree u : ℝ) + 1) * C u ^ 2 :=
        Finset.sum_congr rfl fun u₁ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul, hcard_ins u₁]
      have hpt :
          2 * (∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), C u₁ * C u₂) ≤
          (∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), C u₁ ^ 2) +
            (∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁), C u₂ ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u₁ _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun u₂ _ ↦ by nlinarith [sq_nonneg (C u₁ - C u₂)]
      linarith
    -- Combine deterministic lower bound (`k^4 / 750`) with expectation upper bound!
    calc (Fintype.card U : ℝ) ^ 4 / 750
        = (∑ c, w c) * ((Fintype.card U : ℝ) ^ 4 / 750) := by rw [hw_sum, one_mul]
      _ = ∑ c, w c * (2 * ((Fintype.card U : ℝ) ^ 4 / 1500)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ c, w c * (2 * (#(disjointCrossPairs R c) : ℝ)) :=
          Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (card_disjointCrossPairs_ge hR hPlan h6 c) zero_le_two) (hw_nn c)
      _ ≤ ∑ c, w c * ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁),
            ∑ e₁ : completeEdgeFinset U, ∑ e₂ : completeEdgeFinset U,
              if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂ :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hdet_bound c) (hw_nn c)
      _ = ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁),
            ∑ c, w c * ∑ e₁ : completeEdgeFinset U, ∑ e₂ : completeEdgeFinset U,
              if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂ := by
          calc _ = ∑ c, ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁),
                  w c * ∑ e₁, ∑ e₂, if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂ :=
                Finset.sum_congr rfl fun c _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
            _ = ∑ u₁ : U, ∑ c, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁),
                  w c * ∑ e₁, ∑ e₂, if e₁ = e₂ then (0 : ℝ) else ind c u₁ e₁ * ind c u₂ e₂ :=
                Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ u₁ : U, ∑ u₂ ∈ insert u₁ (H.neighborFinset u₁),
            vertexCongestion H Finset.univ ⊤ F u₁ * vertexCongestion H Finset.univ ⊤ F u₂ :=
          Finset.sum_le_sum fun u₁ _ ↦ Finset.sum_le_sum fun u₂ _ ↦ hexp_pair u₁ u₂
      _ ≤ ∑ u : U, ((H.degree u : ℝ) + 1) * vertexCongestion H Finset.univ ⊤ F u ^ 2 := hamgm
  · -- Small graph (`2 ≤ |U| ≤ 5`): endpoint congestion gives `|U| * (|U| - 1)^2 ≥ |U|^4 / 750`.
    have hend := card_mul_sq_sub_one_le_sq_flowCongestionTwo (G := H) (B := Finset.univ) hF (by
      rw [Finset.card_univ]; omega)
    rw [Finset.card_univ, flowCongestionTwo_sq] at hend
    have hdeg_ge : ∑ u : U, vertexCongestion H Finset.univ ⊤ F u ^ 2 ≤
        ∑ u : U, ((H.degree u : ℝ) + 1) * vertexCongestion H Finset.univ ⊤ F u ^ 2 :=
      Finset.sum_le_sum fun u _ ↦ by
        have hd : (1 : ℝ) ≤ (H.degree u : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
        nlinarith [sq_nonneg (vertexCongestion H Finset.univ ⊤ F u)]
    have hk2 : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hcard
    have hk5 : (Fintype.card U : ℝ) ≤ 5 := by exact_mod_cast (show Fintype.card U ≤ 5 by omega)
    have hpoly : (Fintype.card U : ℝ) ^ 4 / 750 ≤
        (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) ^ 2 := by
      have hsq : ((Fintype.card U : ℝ) / 2) ^ 2 ≤ ((Fintype.card U : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 : (Fintype.card U : ℝ) ^ 3 / 4 ≤
          (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) ^ 2 := by
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card U) 2]
      have h4 : (Fintype.card U : ℝ) ^ 4 ≤ 5 * (Fintype.card U : ℝ) ^ 3 := by
        rw [show (Fintype.card U : ℝ) ^ 4 = (Fintype.card U : ℝ) * (Fintype.card U : ℝ) ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right hk5 (by positivity)
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card U) 3]
    exact hpoly.trans (hend.trans hdeg_ge)

private lemma continuous_finsetSum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Degree-weighted flow–metric duality**: for any connected planar region intersection graph
`H` on `U` (`|U| ≥ 2`), there exists a nonnegative vertex weight `s : U → ℝ` with
`∑ u, s u ≤ 2 * √|E(H)|` and `|U|^2 / 15 ≤ ∑ a, ∑ b, H.vertexWeightDist s a b`. -/
theorem exists_weight_sum_le_and_dist_ge {H : SimpleGraph U}
    {G₀ : SimpleGraph V₀} {R : U → Finset V₀}
    (hR : IsRegionIntersectionGraph H G₀ R) (hConn : H.Connected)
    (hPlan : G₀.IsTopologicallyPlanar) (hcard : 2 ≤ Fintype.card U) :
    ∃ s : U → ℝ, (∀ u, 0 ≤ s u) ∧
      (∑ u : U, s u) ≤ 2 * Real.sqrt (H.edgeSet.ncard : ℝ) ∧
      (Fintype.card U : ℝ) ^ 2 / 15 ≤ ∑ a : U, ∑ b : U, H.vertexWeightDist s a b := by
  classical
  let w : U → ℝ := fun u ↦ (H.degree u : ℝ) + 1
  have hw_pos : ∀ u, 0 < w u := fun u ↦ by dsimp [w]; positivity
  let S : Set (BoundaryFlow H Finset.univ ⊤) := {F | IsUnitCompleteBoundaryFlow H Finset.univ F}
  let K : Set (BoundaryFlow H Finset.univ ⊤) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hS_sub : S ⊆ K := fun F hF e _ p _ ↦ ⟨hF.1 e p, by
    have := Finset.single_le_sum (fun q _ ↦ hF.1 e q) (Finset.mem_univ p); linarith [hF.2 e]⟩
  have hS_closed : IsClosed S := by
    have hS_eq : S =
        (⋂ (e : completeEdgeFinset U) (p : H.Path (e.1.out.1 : U) (e.1.out.2 : U)),
          {F : BoundaryFlow H Finset.univ ⊤ | 0 ≤ F e p}) ∩
        (⋂ e : completeEdgeFinset U, {F : BoundaryFlow H Finset.univ ⊤ | ∑ p, F e p = 1}) := by
      ext F
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun hF ↦ ⟨hF.1, hF.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hS_eq]; exact IsClosed.inter
      (isClosed_iInter fun e ↦ isClosed_iInter fun p ↦
        isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply e)))
      (isClosed_iInter fun e ↦ isClosed_eq
        (continuous_finsetSum_real _ _ fun p _ ↦ (continuous_apply p).comp (continuous_apply e))
        continuous_const)
  have hS_comp : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hS_closed hS_sub
  have hpath_ex : ∀ e : completeEdgeFinset U,
      ∃ p : H.Path (e.1.out.1 : U) (e.1.out.2 : U), True := fun e ↦
    let ⟨q⟩ := hConn.preconnected e.1.out.1 e.1.out.2; ⟨⟨q.bypass, q.bypass_isPath⟩, trivial⟩
  choose c₀ _ using hpath_ex
  have hS_ne : S.Nonempty := ⟨indicatorBoundaryFlow H Finset.univ ⊤ c₀,
    (isIntegralHBoundaryFlow_indicatorBoundaryFlow H Finset.univ ⊤ c₀).1⟩
  let Φ : BoundaryFlow H Finset.univ ⊤ → ℝ :=
    fun F ↦ ∑ u : U, w u * vertexCongestion H Finset.univ ⊤ F u ^ 2
  have hΦ_cont : Continuous Φ := continuous_finsetSum_real _ _ fun u _ ↦
    continuous_const.mul (Continuous.pow
      (continuous_finsetSum_real _ _ fun e _ ↦ continuous_finsetSum_real _ _ fun p _ ↦ by
        by_cases hu : u ∈ p.1.support <;> simp only [hu, ↓reduceIte]
        · exact (continuous_apply p).comp (continuous_apply e)
        · exact continuous_const) 2)
  obtain ⟨Fstar, hFstar_S, hmin⟩ := hS_comp.exists_isMinOn hS_ne hΦ_cont.continuousOn
  have hFstar : IsUnitCompleteBoundaryFlow H Finset.univ Fstar := hFstar_S
  have hΦ_ge : (Fintype.card U : ℝ) ^ 4 / 750 ≤ Φ Fstar :=
    weighted_congestion_sq_ge hR hPlan hcard hFstar
  have hΦ_pos : 0 < Φ Fstar := by
    have hk2 : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hcard
    have : (0 : ℝ) < (Fintype.card U : ℝ) ^ 4 / 750 := by positivity
    linarith
  let s₀ : U → ℝ := fun u ↦ w u * vertexCongestion H Finset.univ ⊤ Fstar u
  have hs₀_nn : ∀ u, 0 ≤ s₀ u :=
    fun u ↦ mul_nonneg (hw_pos u).le (vertexCongestion_nonneg hFstar.1 u)
  -- First-order optimality condition: `∑ p, Fstar e₀ p * pathWeight s₀ p ≤ pathWeight s₀ q₀`!
  have hdir : ∀ (e₀ : completeEdgeFinset U) (q₀ : H.Path (e₀.1.out.1 : U) (e₀.1.out.2 : U)),
      (∑ p, Fstar e₀ p * pathWeight s₀ p) ≤ pathWeight s₀ q₀ := fun e₀ q₀ ↦ by
    let F₁ : BoundaryFlow H Finset.univ ⊤ := fun e p ↦
      if h : e = e₀ then (if p = h ▸ q₀ then 1 else 0) else Fstar e p
    have hF₁ : IsUnitCompleteBoundaryFlow H Finset.univ F₁ := ⟨fun e p ↦ by
      dsimp only [F₁]; split_ifs <;> [norm_num; norm_num; exact hFstar.1 e p], fun e ↦ by
      dsimp only [F₁]; split_ifs with h
      · subst h; simp
      · exact hFstar.2 e⟩
    have hdiff_cong : ∀ u : U,
        vertexCongestion H Finset.univ ⊤ F₁ u - vertexCongestion H Finset.univ ⊤ Fstar u =
          (if u ∈ q₀.1.support then 1 else 0) - ∑ p, if u ∈ p.1.support then Fstar e₀ p else 0 :=
      fun u ↦ by
        rw [vertexCongestion_def, vertexCongestion_def, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single e₀]
        · simp only [F₁, ↓reduceDIte]
          have h1 : (∑ p, if u ∈ p.1.support then (if p = q₀ then (1 : ℝ) else 0) else 0) =
              if u ∈ q₀.1.support then 1 else 0 := by
            rw [Finset.sum_eq_single q₀]
            · simp
            · intro p _ hp; simp [hp]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [h1]
        · intro e _ he; simp [F₁, he]
        · intro h; exact (h (Finset.mem_univ _)).elim
    -- For every `t ∈ (0, 1]`, `F_t = (1 - t) Fstar + t F₁ ∈ S`, so `0 ≤ (Φ F_t - Φ Fstar) / t`.
    let Δ : U → ℝ := fun u ↦
      vertexCongestion H Finset.univ ⊤ F₁ u - vertexCongestion H Finset.univ ⊤ Fstar u
    have hquad : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ 2 * (∑ u : U, s₀ u * Δ u) + t * (∑ u : U, w u * Δ u ^ 2) := fun t ht0 ht1 ↦ by
      let Ft : BoundaryFlow H Finset.univ ⊤ := fun e p ↦ (1 - t) * Fstar e p + t * F₁ e p
      have hFt_S : Ft ∈ S := ⟨fun e p ↦ add_nonneg (mul_nonneg (by linarith) (hFstar.1 e p))
        (mul_nonneg ht0.le (hF₁.1 e p)), fun e ↦ by
          dsimp only [Ft]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hFstar.2 e, hF₁.2 e]
          ring⟩
      have hCt : ∀ u : U, vertexCongestion H Finset.univ ⊤ Ft u =
          vertexCongestion H Finset.univ ⊤ Fstar u + t * Δ u := fun u ↦ by
        have hlin : vertexCongestion H Finset.univ ⊤ Ft u =
            (1 - t) * vertexCongestion H Finset.univ ⊤ Fstar u +
              t * vertexCongestion H Finset.univ ⊤ F₁ u := by
          simp only [vertexCongestion_def, Ft]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
        dsimp only [Δ]; linarith
      have hle := hmin hFt_S
      have hexp : Φ Ft - Φ Fstar =
          t * (2 * (∑ u : U, s₀ u * Δ u) + t * (∑ u : U, w u * Δ u ^ 2)) := by
        dsimp only [Φ, s₀]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hCt u]; ring
      have hdiff_nn : 0 ≤ Φ Ft - Φ Fstar := sub_nonneg.mpr hle
      rw [hexp] at hdiff_nn
      exact nonneg_of_mul_nonneg_right hdiff_nn ht0
    have hgrad_nn : 0 ≤ ∑ u : U, s₀ u * Δ u := by
      by_contra hlt; push Not at hlt
      let A := ∑ u : U, w u * Δ u ^ 2
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw_pos u).le (sq_nonneg _)
      let t := min 1 (-(∑ u : U, s₀ u * Δ u) / (A + 1))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
      have hq := hquad t ht0 (min_le_left _ _)
      have ht_le : t ≤ -(∑ u : U, s₀ u * Δ u) / (A + 1) := min_le_right _ _
      have hprod : t * A ≤ -(∑ u : U, s₀ u * Δ u) := by
        calc t * A ≤ (-(∑ u : U, s₀ u * Δ u) / (A + 1)) * A :=
          mul_le_mul_of_nonneg_right ht_le hA_nn
          _ ≤ (-(∑ u : U, s₀ u * Δ u) / (A + 1)) * (A + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
          _ = -(∑ u : U, s₀ u * Δ u) := div_mul_cancel₀ _ (by linarith)
      linarith
    have hrew : (∑ u : U, s₀ u * Δ u) = pathWeight s₀ q₀ - ∑ p, Fstar e₀ p * pathWeight s₀ p := by
      have h1 : (∑ u : U, s₀ u * (if u ∈ q₀.1.support then (1 : ℝ) else 0)) = pathWeight s₀ q₀ := by
        rw [pathWeight_eq_sum_univ]
        exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
      have h2 : (∑ u : U, s₀ u * ∑ p, if u ∈ p.1.support then Fstar e₀ p else 0) =
          ∑ p, Fstar e₀ p * pathWeight s₀ p := by
        calc _ = ∑ u : U, ∑ p, s₀ u * (if u ∈ p.1.support then Fstar e₀ p else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          _ = ∑ p, ∑ u : U, s₀ u * (if u ∈ p.1.support then Fstar e₀ p else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun p _ ↦ by
              rw [pathWeight_eq_sum_univ, Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
      have h3 : (∑ u : U, s₀ u * Δ u) =
          (∑ u : U, s₀ u * (if u ∈ q₀.1.support then (1 : ℝ) else 0)) -
          (∑ u : U, s₀ u * ∑ p, if u ∈ p.1.support then Fstar e₀ p else 0) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [show Δ u = _ from hdiff_cong u]; ring
      rw [h3, h1, h2]
    linarith
  -- Sum `hdir` over all demand edges `e₀`!
  have hsum_e : Φ Fstar ≤ ∑ e₀ : completeEdgeFinset U,
      H.vertexWeightDist s₀ (e₀.1.out.1 : U) (e₀.1.out.2 : U) := by
    have hbilin : Φ Fstar = ∑ e₀ : completeEdgeFinset U, ∑ p, Fstar e₀ p * pathWeight s₀ p := by
      calc Φ Fstar = ∑ u : U, vertexCongestion H Finset.univ ⊤ Fstar u * s₀ u :=
            Finset.sum_congr rfl fun u _ ↦ by dsimp only [s₀]; ring
        _ = ∑ u : U, ∑ e₀, ∑ p, (if u ∈ p.1.support then Fstar e₀ p else 0) * s₀ u :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [vertexCongestion_def, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
        _ = ∑ e₀, ∑ u : U, ∑ p, (if u ∈ p.1.support then Fstar e₀ p else 0) * s₀ u :=
          Finset.sum_comm
        _ = ∑ e₀, ∑ p, ∑ u : U, (if u ∈ p.1.support then Fstar e₀ p else 0) * s₀ u :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun e₀ _ ↦ Finset.sum_congr rfl fun p _ ↦ by
            rw [pathWeight_eq_sum_univ, Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    rw [hbilin]
    refine Finset.sum_le_sum fun e₀ _ ↦ ?_
    have hne : (e₀.1.out.1 : U) ≠ (e₀.1.out.2 : U) := by
      have hadj : (⊤ : SimpleGraph (Finset.univ : Finset U)).Adj e₀.1.out.1 e₀.1.out.2 := by
        have := mem_edgeFinset.mp e₀.2
        rwa [← Sym2.mk_fst_out_snd_out e₀.1] at this
      exact fun h ↦ hadj (Subtype.ext h)
    obtain ⟨q₀, hq₀⟩ := H.exists_path_pathWeight_eq_vertexWeightDist s₀ hne
      (hConn.preconnected _ _)
    rw [← hq₀]; exact hdir e₀ q₀
  -- Rescale `s u := s₀ u / √(Φ Fstar)`.
  let scale : ℝ := (Real.sqrt (Φ Fstar))⁻¹
  have hscale_pos : 0 < scale := inv_pos.mpr (Real.sqrt_pos.mpr hΦ_pos)
  let s : U → ℝ := fun u ↦ scale * s₀ u
  refine ⟨s, fun u ↦ mul_nonneg hscale_pos.le (hs₀_nn u), ?_, ?_⟩
  · -- Cauchy–Schwarz: `∑ u, s u ≤ √(∑ u, w u) ≤ 2 * √|E(H)|`!
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U)
      (fun u ↦ Real.sqrt (w u)) (fun u ↦ s u / Real.sqrt (w u))
    have hlhs : (∑ u : U, Real.sqrt (w u) * (s u / Real.sqrt (w u))) = ∑ u : U, s u :=
      Finset.sum_congr rfl fun u _ ↦ mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw_pos u)).ne'
    have hrhs1 : (∑ u : U, Real.sqrt (w u) ^ 2) = ∑ u : U, w u :=
      Finset.sum_congr rfl fun u _ ↦ Real.sq_sqrt (hw_pos u).le
    have hrhs2 : (∑ u : U, (s u / Real.sqrt (w u)) ^ 2) = 1 := by
      have h1 : ∀ u : U, (s u / Real.sqrt (w u)) ^ 2 =
          (w u * vertexCongestion H Finset.univ ⊤ Fstar u ^ 2) / Φ Fstar := fun u ↦ by
        rw [div_pow, Real.sq_sqrt (hw_pos u).le]
        dsimp only [s, s₀, scale]
        rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hΦ_pos.le]
        field_simp [hΦ_pos.ne', (hw_pos u).ne']
      simp_rw [h1, ← Finset.sum_div]
      exact div_self hΦ_pos.ne'
    rw [hlhs, hrhs1, hrhs2, mul_one] at hcs
    -- Bound `∑ u, w u = 2 * |E(H)| + |U| ≤ 4 * |E(H)|`!
    have hdeg_pos : ∀ u : U, 1 ≤ H.degree u := fun u ↦ by
      have hex : ∃ v : U, v ≠ u := by
        by_contra hall; push Not at hall
        have hle1 : Fintype.card U ≤ 1 := by
          rw [Fintype.card_le_one_iff]; intro a b; rw [hall a, hall b]
        omega
      obtain ⟨v, hvu⟩ := hex
      obtain ⟨p⟩ := hConn.preconnected u v
      cases p with
      | nil => exact (hvu rfl).elim
      | @cons _ b _ hab _ =>
        exact Finset.card_pos.mpr ⟨b, (mem_neighborFinset H u b).mpr hab⟩
    have hsum_deg : ∑ u : U, H.degree u = 2 * H.edgeSet.ncard := by
      have hhs := H.sum_degrees_eq_twice_card_edges
      rw [← Set.ncard_coe_finset, coe_edgeFinset] at hhs
      exact hhs
    have hcard_le_2m : Fintype.card U ≤ 2 * H.edgeSet.ncard := by
      calc Fintype.card U = ∑ _u : U, 1 := by simp
        _ ≤ ∑ u : U, H.degree u := Finset.sum_le_sum fun u _ ↦ hdeg_pos u
        _ = 2 * H.edgeSet.ncard := hsum_deg
    have hsum_w : (∑ u : U, w u) ≤ 4 * (H.edgeSet.ncard : ℝ) := by
      have h1 : (∑ u : U, w u) = (∑ u : U, (H.degree u : ℝ)) + (Fintype.card U : ℝ) := by
        simp [w, Finset.sum_add_distrib]
      have h2 : (∑ u : U, (H.degree u : ℝ)) = 2 * (H.edgeSet.ncard : ℝ) := by
        exact_mod_cast hsum_deg
      have h3 : (Fintype.card U : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hcard_le_2m
      linarith
    have hsq_le : (∑ u : U, s u) ^ 2 ≤ (2 * Real.sqrt (H.edgeSet.ncard : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  · -- Distance sum: `∑ a, ∑ b, d_s(a, b) = 2 * scale * ∑ e₀, d_{s₀}(e₀) ≥ |U|^2 / 15`.
    have h2sum := H.sum_boundary_vertexWeightDist_eq_two_mul Finset.univ s
    have hscale_sum :
        (∑ e₀ : completeEdgeFinset U, H.vertexWeightDist s (e₀.1.out.1 : U) (e₀.1.out.2 : U)) =
        scale * ∑ e₀ : completeEdgeFinset U,
          H.vertexWeightDist s₀ (e₀.1.out.1 : U) (e₀.1.out.2 : U) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e₀ _ ↦ H.vertexWeightDist_smul hs₀_nn hscale_pos.le _ _
    have hge_sqrt : 2 * Real.sqrt (Φ Fstar) ≤ ∑ a : U, ∑ b : U, H.vertexWeightDist s a b := by
      rw [h2sum, hscale_sum]
      have h1 : scale * Φ Fstar = Real.sqrt (Φ Fstar) := by
        dsimp only [scale]
        rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hΦ_pos).ne', Real.mul_self_sqrt hΦ_pos.le]
      have h2 := mul_le_mul_of_nonneg_left hsum_e hscale_pos.le
      linarith
    have hsq_lb : ((Fintype.card U : ℝ) ^ 2 / 15) ^ 2 ≤ (2 * Real.sqrt (Φ Fstar)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hΦ_pos.le]
      have hk4 : 0 ≤ (Fintype.card U : ℝ) ^ 4 := by positivity
      have : ((Fintype.card U : ℝ) ^ 2 / 15) ^ 2 = (Fintype.card U : ℝ) ^ 4 / 225 := by ring
      linarith
    exact (le_of_sq_le_sq hsq_lb (by positivity)).trans hge_sqrt

end WeightedCongestion


end Papers.arxiv_2403_04905

end
