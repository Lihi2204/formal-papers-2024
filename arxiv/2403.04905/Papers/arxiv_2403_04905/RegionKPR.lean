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

public import Papers.arxiv_2403_04905.RegionCoverMetric

import Mathlib.Tactic.FinCases

/-!
# Three-Round Fattened KPR Padded Decomposition on Active Host Graphs

Constructs the three-round fattened Klein–Plotkin–Rao padded partition `kprCluster₃` on the active
host graph `(activeHostGraph G₀ R, coverDist)` of any region intersection graph `G` over a
$K_{3,3}$-minor-free host graph `G₀`, proving diameter `< 50 * Δ` and padding probability `≥ 1/2`.

## Main definitions

- `compIn`, `kprOmega`, `kprCluster₃`: connected-component slicing and three-round KPR clusters.

## Main results

- `kprCluster₃_diam_lt`: every three-round cluster has `coverDist`-diameter `< 50 * Δ`.
- `kprCluster₃_padded_count`: every `coverBall` of radius `10 * Emax` is padded in at least half
  of `kprOmega Δ`.

## References

- J. R. Lee, *Separators in region intersection graphs*, ITCS 2017, arXiv:1602.07642.
- P. Klein, S. A. Plotkin, S. Rao, *Excluded minors, network decomposition, and multicommodity
  flow*, STOC 1993.
-/

public section

namespace Papers.arxiv_2403_04905

open SimpleGraph Finset
open scoped BigOperators

/-! ### 1. Connected-Component Partition Helpers and Offset Arithmetic -/

section KPRHelpers

variable {V₀ : Type*}

/-- Connected component of `x` inside the induced subgraph `H[S]`. -/
noncomputable def compIn (H : SimpleGraph V₀) (S : Finset V₀) (x : V₀) : Finset V₀ :=
  @Finset.filter V₀
    (fun y ↦ ∃ (hx : x ∈ S) (hy : y ∈ S), (H.induce (S : Set V₀)).Reachable ⟨x, hx⟩ ⟨y, hy⟩)
    (Classical.decPred _) S

/-- Membership in `compIn H S x`. -/
theorem mem_compIn_iff {H : SimpleGraph V₀} {S : Finset V₀} {x y : V₀} :
    y ∈ compIn H S x ↔
      ∃ (hx : x ∈ S) (hy : y ∈ S), (H.induce (S : Set V₀)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [compIn, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hx, hy, hr⟩ ↦ ⟨hy, hx, hy, hr⟩⟩

/-- The component `compIn H S x` is contained in `S`. -/
theorem compIn_subset (H : SimpleGraph V₀) (S : Finset V₀) (x : V₀) :
    compIn H S x ⊆ S := @Finset.filter_subset _ _ (Classical.decPred _) _

/-- Every `x ∈ S` lies in its own induced component `compIn H S x`. -/
theorem self_mem_compIn {H : SimpleGraph V₀} {S : Finset V₀} {x : V₀} (hx : x ∈ S) :
    x ∈ compIn H S x := by
  rw [compIn, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨hx, hx, hx, SimpleGraph.Reachable.refl _⟩

/-- Induced components partition `S`: membership implies equality of components. -/
theorem compIn_eq_of_mem {H : SimpleGraph V₀} {S : Finset V₀} {x y : V₀}
    (hy : y ∈ compIn H S x) : compIn H S y = compIn H S x := by
  rw [compIn, @Finset.mem_filter _ _ (Classical.decPred _)] at hy
  obtain ⟨_, hxS, hyS, hxy⟩ := hy
  ext z
  simp only [compIn, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨hzS, _, _, hyz⟩ ↦ ⟨hzS, hxS, hzS, hxy.trans hyz⟩,
    fun ⟨hzS, _, _, hxz⟩ ↦ ⟨hzS, hyS, hzS, hxy.symm.trans hxz⟩⟩

/-- For `x ∈ S`, the subgraph induced by `compIn H S x` is connected. -/
theorem connected_induce_compIn {H : SimpleGraph V₀} {S : Finset V₀} {x : V₀}
    (hx : x ∈ S) : (H.induce (compIn H S x : Set V₀)).Connected := by
  classical
  have hreach : ∀ y : (compIn H S x : Set V₀),
      (H.induce (compIn H S x : Set V₀)).Reachable ⟨x, self_mem_compIn hx⟩ y := by
    intro ⟨y, hy⟩
    have hy' : y ∈ compIn H S x := hy
    rw [compIn, @Finset.mem_filter _ _ (Classical.decPred _)] at hy'
    obtain ⟨_, hxS, hyS, ⟨w⟩⟩ := hy'
    have hstay : ∀ z ∈ w.support, z.1 ∈ compIn H S x := fun z hz ↦ by
      rw [compIn, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨z.2, hxS, z.2, ⟨w.takeUntil z hz⟩⟩
    let f : (H.induce (S : Set V₀)).induce {z : (S : Set V₀) | z.1 ∈ compIn H S x} →g
        H.induce (compIn H S x : Set V₀) :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := fun h ↦ h }
    exact ⟨(w.induce {z : (S : Set V₀) | z.1 ∈ compIn H S x} hstay).map f⟩
  have hpre : (H.induce (compIn H S x : Set V₀)).Preconnected :=
    fun a b ↦ (hreach a).symm.trans (hreach b)
  exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨x, self_mem_compIn hx⟩⟩

private lemma subset_compIn_of_connected {H : SimpleGraph V₀} {S T : Finset V₀} {x : V₀}
    (hTS : T ⊆ S) (hT : (H.induce (T : Set V₀)).Connected) (hx : x ∈ T) :
    T ⊆ compIn H S x := by
  intro y hy
  rw [compIn, @Finset.mem_filter _ _ (Classical.decPred _)]
  refine ⟨hTS hy, hTS hx, hTS hy, ?_⟩
  obtain ⟨w⟩ := hT.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  let f : H.induce (T : Set V₀) →g H.induce (S : Set V₀) :=
    { toFun := fun z ↦ ⟨z.1, hTS z.2⟩, map_rel' := fun h ↦ h }
  exact ⟨w.map f⟩

private lemma connected_induce_union_of_mem [DecidableEq V₀] {H : SimpleGraph V₀}
    {A B : Finset V₀} {x : V₀}
    (hA : (H.induce (A : Set V₀)).Connected) (hB : (H.induce (B : Set V₀)).Connected)
    (hxA : x ∈ A) (hxB : x ∈ B) : (H.induce ((A ∪ B : Finset V₀) : Set V₀)).Connected := by
  let fA : H.induce (A : Set V₀) →g H.induce ((A ∪ B : Finset V₀) : Set V₀) :=
    { toFun := fun z ↦ ⟨z.1, Finset.mem_union_left B z.2⟩, map_rel' := fun h ↦ h }
  let fB : H.induce (B : Set V₀) →g H.induce ((A ∪ B : Finset V₀) : Set V₀) :=
    { toFun := fun z ↦ ⟨z.1, Finset.mem_union_right A z.2⟩, map_rel' := fun h ↦ h }
  have hreach : ∀ y : ((A ∪ B : Finset V₀) : Set V₀),
      (H.induce ((A ∪ B : Finset V₀) : Set V₀)).Reachable
        ⟨x, Finset.mem_union_left B hxA⟩ y := by
    intro ⟨y, hy⟩
    rcases Finset.mem_union.mp hy with hyA | hyB
    · obtain ⟨w⟩ := hA.preconnected ⟨x, hxA⟩ ⟨y, hyA⟩; exact ⟨w.map fA⟩
    · obtain ⟨w⟩ := hB.preconnected ⟨x, hxB⟩ ⟨y, hyB⟩; exact ⟨w.map fB⟩
  have hpre : (H.induce ((A ∪ B : Finset V₀) : Set V₀)).Preconnected :=
    fun a b ↦ (hreach a).symm.trans (hreach b)
  exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨x, Finset.mem_union_left B hxA⟩⟩

private lemma div_eq_of_spread_le {a b W o ρ : ℕ}
    (h : ((a - ρ) + o) / W = ((a + ρ) + o) / W) (hlo : a ≤ b + ρ) (hhi : b ≤ a + ρ) :
    (b + o) / W = (a + o) / W := by
  have h1 : (a - ρ) + o ≤ b + o := by omega
  have h2 : b + o ≤ (a + ρ) + o := by omega
  have h3 : (a - ρ) + o ≤ a + o := by omega
  have h4 : a + o ≤ (a + ρ) + o := by omega
  have hb1 : ((a - ρ) + o) / W ≤ (b + o) / W := Nat.div_le_div_right h1
  have hb2 : (b + o) / W ≤ ((a + ρ) + o) / W := Nat.div_le_div_right h2
  have ha1 : ((a - ρ) + o) / W ≤ (a + o) / W := Nat.div_le_div_right h3
  have ha2 : (a + o) / W ≤ ((a + ρ) + o) / W := Nat.div_le_div_right h4
  omega

private lemma card_good_offsets_ge (a ρ W : ℕ) (hW : 2 * ρ < W) :
    W - 2 * ρ ≤ #(Finset.univ.filter fun o : Fin W ↦
      ((a - ρ) + o.1) / W = ((a + ρ) + o.1) / W) := by
  let lo : ℕ := a - ρ
  let hi : ℕ := a + ρ
  have hdiff : hi - lo ≤ 2 * ρ := by omega
  let Bad : Finset (Fin W) :=
    Finset.univ.filter fun o : Fin W ↦ ¬ (lo + o.1) / W = (hi + o.1) / W
  have hbad_le : #Bad ≤ 2 * ρ := by
    let shift : Fin W → Fin W := fun o ↦ ⟨(lo + o.1) % W, Nat.mod_lt _ (by omega)⟩
    have hshift_inj : Function.Injective shift := by
      intro o₁ o₂ h
      have hmod : (lo + o₁.1) % W = (lo + o₂.1) % W := congrArg Fin.val h
      apply Fin.ext
      have hWpos : 0 < W := by omega
      have hq₁ := Nat.div_add_mod (lo + o₁.1) W
      have hq₂ := Nat.div_add_mod (lo + o₂.1) W
      have h1 : o₁.1 < W := o₁.2
      have h2 : o₂.1 < W := o₂.2
      have hdiv_eq : (lo + o₁.1) / W = (lo + o₂.1) / W := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : W * ((lo + o₁.1) / W + 1) ≤ W * ((lo + o₂.1) / W) :=
            Nat.mul_le_mul_left W hlt
          rw [Nat.mul_add, mul_one] at this
          omega
        · have : W * ((lo + o₂.1) / W + 1) ≤ W * ((lo + o₁.1) / W) :=
            Nat.mul_le_mul_left W hgt
          rw [Nat.mul_add, mul_one] at this
          omega
      rw [hdiv_eq] at hq₁
      omega
    let BadImg : Finset (Fin W) := Finset.univ.filter fun r : Fin W ↦ W - 2 * ρ ≤ r.1
    have hsub : Bad.image shift ⊆ BadImg := by
      intro r hr
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hr
      have hne : (lo + o.1) / W ≠ (hi + o.1) / W := (Finset.mem_filter.mp ho).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt; push Not at hlt
      dsimp only [shift] at hlt
      have h1 : (lo + o.1) % W + (hi - lo) < W := by omega
      have h2 : hi + o.1 = W * ((lo + o.1) / W) + ((lo + o.1) % W + (hi - lo)) := by
        have := Nat.div_add_mod (lo + o.1) W; omega
      have hdiv : (hi + o.1) / W = (lo + o.1) / W := by
        rw [h2, Nat.mul_add_div (by omega : 0 < W), Nat.div_eq_of_lt h1, add_zero]
      exact hne hdiv.symm
    have hcard_img : #BadImg ≤ 2 * ρ := by
      have hmap : BadImg.image (fun r : Fin W ↦ r.1 - (W - 2 * ρ)) ⊆ Finset.range (2 * ρ) := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
        have hr_ge : W - 2 * ρ ≤ r.1 := (Finset.mem_filter.mp hr).2
        rw [Finset.mem_range]; omega
      have hinj : Set.InjOn (fun r : Fin W ↦ r.1 - (W - 2 * ρ)) (BadImg : Set (Fin W)) := by
        intro r₁ hr₁ r₂ hr₂ h
        dsimp only at h
        have h1 : W - 2 * ρ ≤ r₁.1 := (Finset.mem_filter.mp hr₁).2
        have h2 : W - 2 * ρ ≤ r₂.1 := (Finset.mem_filter.mp hr₂).2
        exact Fin.ext (by omega)
      calc #BadImg = #(BadImg.image (fun r : Fin W ↦ r.1 - (W - 2 * ρ))) :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(Finset.range (2 * ρ)) := Finset.card_le_card hmap
        _ = 2 * ρ := Finset.card_range _
    calc #Bad = #(Bad.image shift) := (Finset.card_image_of_injective _ hshift_inj).symm
      _ ≤ #BadImg := Finset.card_le_card hsub
      _ ≤ 2 * ρ := hcard_img
  let Good : Finset (Fin W) := Finset.univ.filter fun o : Fin W ↦ (lo + o.1) / W = (hi + o.1) / W
  have hcompl : #Good + #Bad = W := by
    have hdisj : Disjoint Good Bad :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : Good ∪ Bad = Finset.univ := by
      ext o; simp [Good, Bad, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  change W - 2 * ρ ≤ #Good
  omega

private noncomputable def canonRoot (C : Finset V₀) (hC : C.Nonempty) : V₀ := hC.choose

private lemma canonRoot_mem (C : Finset V₀) (hC : C.Nonempty) : canonRoot C hC ∈ C :=
  hC.choose_spec

end KPRHelpers

/-! ### 2. Three-Round Fattened KPR on `(activeHostGraph G₀ R, coverDist)` -/

section HostKPR

variable {V V₀ : Type*} [DecidableEq V₀]

/-- Finite sample space of three-round KPR random offsets `(o₁, o₂, o₃)`. -/
abbrev kprOmega (Δ : ℕ) := Fin Δ × Fin (2 * Δ) × Fin (6 * Δ)

/-- Cardinality of the three-round KPR offset sample space `kprOmega Δ`. -/
theorem card_kprOmega (Δ : ℕ) : Fintype.card (kprOmega Δ) = 12 * Δ ^ 3 := by
  simp only [kprOmega, Fintype.card_prod, Fintype.card_fin]
  ring

private def prodMk₃Emb {Δ : ℕ} (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) :
    Fin (6 * Δ) ↪ kprOmega Δ :=
  ⟨fun o₃ ↦ (o₁, o₂, o₃), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩

private noncomputable def kprSlab₁ (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (Z₀ : Finset V₀) (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (k₁ : ℕ) : Finset V₀ :=
  @Finset.filter V₀ (fun u ↦ (coverDist G₀ R k Z₀ (canonRoot Z₀ hZ₀) u + o₁.1) / Δ = k₁)
    (Classical.decPred _) Z₀

private noncomputable def kprCluster₁ (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (Z₀ : Finset V₀) (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (x : V₀) : Finset V₀ :=
  compIn (activeHostGraph G₀ R)
    (kprSlab₁ G₀ R k Z₀ hZ₀ Δ o₁ ((coverDist G₀ R k Z₀ (canonRoot Z₀ hZ₀) x + o₁.1) / Δ)) x

private noncomputable def kprSlab₂ (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (C₁ : Finset V₀) (hC₁ : C₁.Nonempty) (Δ : ℕ) (o₂ : Fin (2 * Δ)) (k₂ : ℕ) : Finset V₀ :=
  @Finset.filter V₀ (fun u ↦ (coverDist G₀ R k C₁ (canonRoot C₁ hC₁) u + o₂.1) / (2 * Δ) = k₂)
    (Classical.decPred _) C₁

private noncomputable def kprFatSlab₂ (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (C₁ : Finset V₀) (hC₁ : C₁.Nonempty) (Δ : ℕ) (o₂ : Fin (2 * Δ)) (k₂ : ℕ) : Finset V₀ :=
  @Finset.filter V₀ (fun u ↦
      (if k₂ < 2 then 0 else (k₂ - 1) * (2 * Δ) - o₂.1) ≤ coverDist G₀ R k C₁ (canonRoot C₁ hC₁) u ∧
      coverDist G₀ R k C₁ (canonRoot C₁ hC₁) u < k₂ * (2 * Δ) - o₂.1 + 4 * Δ)
    (Classical.decPred _) C₁

private noncomputable def kprCluster₂ (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (Z₀ : Finset V₀) (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ))
    (x : V₀) : Finset V₀ :=
  if hx : x ∈ Z₀ then
    let C₁ := kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x
    have hC₁ : C₁.Nonempty := ⟨x, self_mem_compIn (by
      dsimp only [kprSlab₁]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨hx, rfl⟩)⟩
    compIn (activeHostGraph G₀ R)
      (kprSlab₂ G₀ R k C₁ hC₁ Δ o₂ ((coverDist G₀ R k C₁ (canonRoot C₁ hC₁) x + o₂.1) / (2 * Δ))) x
  else ∅

private noncomputable def kprFatCluster₂ (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (Z₀ : Finset V₀) (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ))
    (x : V₀) : Finset V₀ :=
  if hx : x ∈ Z₀ then
    let C₁ := kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x
    have hC₁ : C₁.Nonempty := ⟨x, self_mem_compIn (by
      dsimp only [kprSlab₁]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨hx, rfl⟩)⟩
    compIn (activeHostGraph G₀ R)
      (kprFatSlab₂ G₀ R k C₁ hC₁ Δ o₂
        ((coverDist G₀ R k C₁ (canonRoot C₁ hC₁) x + o₂.1) / (2 * Δ))) x
  else ∅

private noncomputable def kprSlab₃ (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (C₂ C₂_fat : Finset V₀) (hC₂ : C₂.Nonempty) (Δ : ℕ) (o₃ : Fin (6 * Δ)) (k₃ : ℕ) : Finset V₀ :=
  @Finset.filter V₀
    (fun u ↦ (coverDist G₀ R k C₂_fat (canonRoot C₂ hC₂) u + o₃.1) / (6 * Δ) = k₃)
    (Classical.decPred _) C₂

/-- Three-round fattened KPR cluster of `x` on `(activeHostGraph G₀ R, coverDist)`. -/
noncomputable def kprCluster₃ (G₀ : SimpleGraph V₀) (R : V → Finset V₀) (k : V → ℕ)
    (Z₀ : Finset V₀) (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ))
    (o₃ : Fin (6 * Δ)) (x : V₀) : Finset V₀ :=
  if hx : x ∈ Z₀ then
    let C₂ := kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x
    let C₂_fat := kprFatCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x
    have hC₂ : C₂.Nonempty := ⟨x, by
      dsimp only [C₂, kprCluster₂]; simp only [hx, ↓reduceDIte]
      exact self_mem_compIn (by
        dsimp only [kprSlab₂]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨self_mem_compIn (by
          dsimp only [kprSlab₁]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨hx,
            rfl⟩), rfl⟩)⟩
    compIn (activeHostGraph G₀ R)
      (kprSlab₃ G₀ R k C₂ C₂_fat hC₂ Δ o₃
        ((coverDist G₀ R k C₂_fat (canonRoot C₂ hC₂) x + o₃.1) / (6 * Δ))) x
  else ∅

private lemma self_mem_kprCluster₁ {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) {x : V₀} (hx : x ∈ Z₀) :
    x ∈ kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x :=
  self_mem_compIn (by
    dsimp only [kprSlab₁]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨hx, rfl⟩)

private lemma kprCluster₁_subset {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (x : V₀) :
    kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x ⊆ Z₀ :=
  (compIn_subset _ _ _).trans (@Finset.filter_subset _ _ (Classical.decPred _) _)

private lemma kprCluster₁_eq_of_mem {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) {x y : V₀}
    (hy : y ∈ kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x) :
    kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ y = kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x := by
  have hy_slab : y ∈ kprSlab₁ G₀ R k Z₀ hZ₀ Δ o₁
      ((coverDist G₀ R k Z₀ (canonRoot Z₀ hZ₀) x + o₁.1) / Δ) := compIn_subset _ _ _ hy
  have hk_eq : (coverDist G₀ R k Z₀ (canonRoot Z₀ hZ₀) y + o₁.1) / Δ =
      (coverDist G₀ R k Z₀ (canonRoot Z₀ hZ₀) x + o₁.1) / Δ := by
    dsimp only [kprSlab₁] at hy_slab
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hy_slab; exact hy_slab.2
  dsimp only [kprCluster₁]
  rw [hk_eq]
  exact compIn_eq_of_mem hy

private lemma self_mem_kprCluster₂ {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ))
    {x : V₀} (hx : x ∈ Z₀) :
    x ∈ kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x := by
  dsimp only [kprCluster₂]; simp only [hx, ↓reduceDIte]
  exact self_mem_compIn (by
    dsimp only [kprSlab₂]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨self_mem_kprCluster₁ hZ₀ Δ o₁ hx, rfl⟩)

private lemma kprCluster₂_subset_kprCluster₁ {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ))
    (x : V₀) : kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x ⊆ kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x := by
  dsimp only [kprCluster₂]
  split_ifs with hx
  · exact (compIn_subset _ _ _).trans (@Finset.filter_subset _ _ (Classical.decPred _) _)
  · exact Finset.empty_subset _

private lemma kprCluster₂_eq_of_mem {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) {x y : V₀}
    (hy : y ∈ kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x) :
    kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ y = kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x := by
  have hx : x ∈ Z₀ := by
    by_contra h; dsimp only [kprCluster₂] at hy; simp only [h, ↓reduceDIte] at hy; simp at hy
  have hyC₁ : y ∈ kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x :=
    kprCluster₂_subset_kprCluster₁ hZ₀ Δ o₁ o₂ x hy
  have hyZ : y ∈ Z₀ := kprCluster₁_subset hZ₀ Δ o₁ x hyC₁
  have hC₁_eq : kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ y = kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x :=
    kprCluster₁_eq_of_mem hZ₀ Δ o₁ hyC₁
  dsimp only [kprCluster₂] at hy ⊢
  simp only [hx, ↓reduceDIte] at hy
  simp only [hyZ, hx, ↓reduceDIte]
  have hy_slab := compIn_subset _ _ _ hy
  dsimp only [kprSlab₂] at hy_slab; rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hy_slab
  have hroot_eq : canonRoot (kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ y) ⟨y,
    self_mem_kprCluster₁ hZ₀ Δ o₁ hyZ⟩ =
      canonRoot (kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x) ⟨x, self_mem_kprCluster₁ hZ₀ Δ o₁ hx⟩ := by
    congr 1
  simp only [hC₁_eq] at hroot_eq ⊢
  rw [hy_slab.2]
  exact compIn_eq_of_mem hy

private lemma kprSlab₂_subset_fatSlab₂ {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {C₁ : Finset V₀} (hC₁ : C₁.Nonempty) {Δ : ℕ} (hΔ : 1 ≤ Δ) (o₂ : Fin (2 * Δ)) (k₂ : ℕ) :
    kprSlab₂ G₀ R k C₁ hC₁ Δ o₂ k₂ ⊆ kprFatSlab₂ G₀ R k C₁ hC₁ Δ o₂ k₂ := by
  intro u hu
  dsimp only [kprSlab₂] at hu; rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hu
  dsimp only [kprFatSlab₂]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  refine ⟨hu.1, ?_, ?_⟩
  · have hmul := Nat.div_mul_le_self (coverDist G₀ R k C₁ (canonRoot C₁ hC₁) u + o₂.1) (2 * Δ)
    rw [hu.2] at hmul
    split_ifs with hk₂
    · exact Nat.zero_le _
    · have h1 : (k₂ - 1) * (2 * Δ) ≤ k₂ * (2 * Δ) := Nat.mul_le_mul_right _ (by omega)
      omega
  · have hlt := Nat.lt_div_mul_add (a := coverDist G₀ R k C₁ (canonRoot C₁ hC₁) u + o₂.1)
      (b := 2 * Δ) (by omega)
    rw [hu.2] at hlt
    have ho₂ : o₂.1 < 2 * Δ := o₂.2
    omega

private lemma kprCluster₂_subset_fatCluster₂ {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) {Δ : ℕ} (hΔ : 1 ≤ Δ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ))
    (x : V₀) : kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x ⊆ kprFatCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x := by
  dsimp only [kprCluster₂, kprFatCluster₂]
  split_ifs with hx
  · have hx_s2 : x ∈ kprSlab₂ G₀ R k (kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x)
        ⟨x, self_mem_kprCluster₁ hZ₀ Δ o₁ hx⟩ Δ o₂
        ((coverDist G₀ R k (kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x)
          (canonRoot (kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x) ⟨x, self_mem_kprCluster₁ hZ₀ Δ o₁ hx⟩) x +
            o₂.1) / (2 * Δ)) := by
      dsimp only [kprSlab₂]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨self_mem_kprCluster₁ hZ₀ Δ o₁ hx, rfl⟩
    exact subset_compIn_of_connected
      ((compIn_subset _ _ _).trans (kprSlab₂_subset_fatSlab₂ _ hΔ o₂ _))
      (connected_induce_compIn hx_s2) (self_mem_compIn hx_s2)
  · exact Subset.rfl

private lemma kprFatCluster₂_eq_of_mem_cluster₂ {G₀ : SimpleGraph V₀} {R : V → Finset V₀}
    {k : V → ℕ} {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) {x y : V₀}
    (hy : y ∈ kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x) :
    kprFatCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ y = kprFatCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x := by
  have hx : x ∈ Z₀ := by
    by_contra h; dsimp only [kprCluster₂] at hy; simp only [h, ↓reduceDIte] at hy; simp at hy
  have hyC₁ : y ∈ kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x :=
    kprCluster₂_subset_kprCluster₁ hZ₀ Δ o₁ o₂ x hy
  have hyZ : y ∈ Z₀ := kprCluster₁_subset hZ₀ Δ o₁ x hyC₁
  have hC₁_eq : kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ y = kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x :=
    kprCluster₁_eq_of_mem hZ₀ Δ o₁ hyC₁
  have hy_fat : y ∈ kprFatCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x :=
    kprCluster₂_subset_fatCluster₂ hZ₀ hΔ o₁ o₂ x hy
  have hy_slab : y ∈ kprSlab₂ G₀ R k (kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x)
      ⟨x, self_mem_kprCluster₁ hZ₀ Δ o₁ hx⟩ Δ o₂
      ((coverDist G₀ R k (kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x)
        (canonRoot (kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x) ⟨x, self_mem_kprCluster₁ hZ₀ Δ o₁ hx⟩) x +
          o₂.1) / (2 * Δ)) := by
    dsimp only [kprCluster₂] at hy; simp only [hx, ↓reduceDIte] at hy
    exact compIn_subset _ _ _ hy
  dsimp only [kprSlab₂] at hy_slab; rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hy_slab
  dsimp only [kprFatCluster₂] at hy_fat ⊢
  simp only [hx, ↓reduceDIte] at hy_fat
  simp only [hyZ, hx, ↓reduceDIte]
  simp only [hC₁_eq]
  rw [hy_slab.2]
  exact compIn_eq_of_mem hy_fat

/-- Every vertex `x ∈ Z₀` belongs to its own three-round KPR cluster `kprCluster₃`. -/
theorem self_mem_kprCluster₃ {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ))
    (o₃ : Fin (6 * Δ)) {x : V₀} (hx : x ∈ Z₀) :
    x ∈ kprCluster₃ G₀ R k Z₀ hZ₀ Δ o₁ o₂ o₃ x := by
  dsimp only [kprCluster₃]; simp only [hx, ↓reduceDIte]
  exact self_mem_compIn (by
    dsimp only [kprSlab₃]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨self_mem_kprCluster₂ hZ₀ Δ o₁ o₂ hx, rfl⟩)

private lemma kprCluster₃_subset_cluster₂ {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) (Δ : ℕ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ))
    (o₃ : Fin (6 * Δ)) (x : V₀) :
    kprCluster₃ G₀ R k Z₀ hZ₀ Δ o₁ o₂ o₃ x ⊆ kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x := by
  dsimp only [kprCluster₃]
  split_ifs with hx
  · exact (compIn_subset _ _ _).trans (@Finset.filter_subset _ _ (Classical.decPred _) _)
  · exact Finset.empty_subset _

/-- Three-round KPR clusters partition `Z₀`: membership implies cluster equality. -/
theorem kprCluster₃_eq_of_mem {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (o₃ : Fin (6 * Δ)) {x y : V₀}
    (hy : y ∈ kprCluster₃ G₀ R k Z₀ hZ₀ Δ o₁ o₂ o₃ x) :
    kprCluster₃ G₀ R k Z₀ hZ₀ Δ o₁ o₂ o₃ y = kprCluster₃ G₀ R k Z₀ hZ₀ Δ o₁ o₂ o₃ x := by
  have hx : x ∈ Z₀ := by
    by_contra h; dsimp only [kprCluster₃] at hy; simp only [h, ↓reduceDIte] at hy; simp at hy
  have hyC₂ : y ∈ kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x :=
    kprCluster₃_subset_cluster₂ hZ₀ Δ o₁ o₂ o₃ x hy
  have hyZ : y ∈ Z₀ :=
    kprCluster₁_subset hZ₀ Δ o₁ x (kprCluster₂_subset_kprCluster₁ hZ₀ Δ o₁ o₂ x hyC₂)
  have hC₂_eq := kprCluster₂_eq_of_mem hZ₀ Δ o₁ o₂ hyC₂
  have hfat_eq := kprFatCluster₂_eq_of_mem_cluster₂ hZ₀ hΔ o₁ o₂ hyC₂
  dsimp only [kprCluster₃] at hy ⊢
  simp only [hx, ↓reduceDIte] at hy
  simp only [hyZ, hx, ↓reduceDIte]
  have hy_slab := compIn_subset _ _ _ hy
  dsimp only [kprSlab₃] at hy_slab; rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hy_slab
  simp only [hC₂_eq, hfat_eq]
  rw [hy_slab.2]
  exact compIn_eq_of_mem hy

private lemma three_points_sep_cover {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ C : Finset V₀} {Emax Δ : ℕ} (hk : ∀ u, k u ≤ Emax) (hEΔ : Emax < Δ)
    (hZ₀_conn : ((activeHostGraph G₀ R).induce (Z₀ : Set V₀)).Connected)
    (hC_sub : C ⊆ Z₀) (hC_conn : ((activeHostGraph G₀ R).induce (C : Set V₀)).Connected)
    {p q : V₀} (hp : p ∈ C) (hq : q ∈ C) (hge : 50 * Δ ≤ coverDist G₀ R k Z₀ p q) :
    ∃ pt : Fin 3 → V₀,
      (∀ j, pt j ∈ C) ∧ ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
        24 * Δ ≤ coverDist G₀ R k Z₀ (pt j₁) (pt j₂) := by
  obtain ⟨w⟩ := hC_conn.preconnected ⟨p, hp⟩ ⟨q, hq⟩
  -- Walk along `w` to find the first vertex with `coverDist Z₀ p z ≥ 25 * Δ`.
  have hmid : ∀ {u v : (C : Set V₀)} (q' : ((activeHostGraph G₀ R).induce (C : Set V₀)).Walk u v),
      coverDist G₀ R k Z₀ p u.1 < 25 * Δ → 25 * Δ ≤ coverDist G₀ R k Z₀ p v.1 →
      ∃ m ∈ C, 25 * Δ ≤ coverDist G₀ R k Z₀ p m ∧ coverDist G₀ R k Z₀ p m < 26 * Δ := by
    intro u v q'
    induction q' with
    | nil => intro h1 h2; omega
    | @cons a b d hab q' ih =>
      intro ha hd
      by_cases hb : 25 * Δ ≤ coverDist G₀ R k Z₀ p b.1
      · refine ⟨b.1, b.2, hb, ?_⟩
        have htri := coverDist_triangle (k := k) (hC_sub hp) (hC_sub a.2) (hC_sub b.2)
          (hZ₀_conn.preconnected ⟨p, hC_sub hp⟩ ⟨a.1, hC_sub a.2⟩)
          (hZ₀_conn.preconnected ⟨a.1, hC_sub a.2⟩ ⟨b.1, hC_sub b.2⟩)
        have hstep := coverDist_le_of_adj hk (hC_sub a.2) (hC_sub b.2) hab
        omega
      · exact ih (by omega) hd
  obtain ⟨m, hmC, hpm_lo, hpm_hi⟩ :=
    hmid w (by dsimp only; rw [coverDist_self]; omega) (by dsimp only; omega)
  have hmq : 24 * Δ ≤ coverDist G₀ R k Z₀ m q := by
    have htri := coverDist_triangle (k := k) (hC_sub hp) (hC_sub hmC) (hC_sub hq)
      (hZ₀_conn.preconnected ⟨p, hC_sub hp⟩ ⟨m, hC_sub hmC⟩)
      (hZ₀_conn.preconnected ⟨m, hC_sub hmC⟩ ⟨q, hC_sub hq⟩)
    omega
  refine ⟨![p, m, q], fun j ↦ by fin_cases j <;> assumption, fun j₁ j₂ hne ↦ ?_⟩
  fin_cases j₁ <;> fin_cases j₂ <;> dsimp
  · exact (hne rfl).elim
  · omega
  · omega
  · rw [coverDist_symm]; omega
  · exact (hne rfl).elim
  · exact hmq
  · rw [coverDist_symm]; omega
  · rw [coverDist_symm]; exact hmq
  · exact (hne rfl).elim

/-- **KPR diameter bound on `(G₀', Z₀, coverDist)`**: if `¬ IsMinor K_{3,3} G₀` and `10 * Emax ≤ Δ`,
every 3-round fattened KPR cluster has `coverDist`-diameter `< 50 * Δ`. -/
theorem kprCluster₃_diam_lt {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty)
    (hZ₀_conn : ((activeHostGraph G₀ R).induce (Z₀ : Set V₀)).Connected)
    (hNoK33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G₀)
    {Emax Δ : ℕ} (hk : ∀ u, k u ≤ Emax) (hEmax : 1 ≤ Emax) (hΔ : 10 * Emax ≤ Δ)
    (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (o₃ : Fin (6 * Δ))
    {z p q : V₀} (hp : p ∈ kprCluster₃ G₀ R k Z₀ hZ₀ Δ o₁ o₂ o₃ z)
    (hq : q ∈ kprCluster₃ G₀ R k Z₀ hZ₀ Δ o₁ o₂ o₃ z) :
    coverDist G₀ R k Z₀ p q < 50 * Δ := by
  have hΔ1 : 1 ≤ Δ := by omega
  have hC₃_eq := kprCluster₃_eq_of_mem hZ₀ hΔ1 o₁ o₂ o₃ hp
  rw [← hC₃_eq] at hp hq
  have hpZ : p ∈ Z₀ :=
    kprCluster₁_subset hZ₀ Δ o₁ p (kprCluster₂_subset_kprCluster₁ hZ₀ Δ o₁ o₂ p
      (kprCluster₃_subset_cluster₂ hZ₀ Δ o₁ o₂ o₃ p hp))
  have hqZ : q ∈ Z₀ :=
    kprCluster₁_subset hZ₀ Δ o₁ p (kprCluster₂_subset_kprCluster₁ hZ₀ Δ o₁ o₂ p
      (kprCluster₃_subset_cluster₂ hZ₀ Δ o₁ o₂ o₃ p hq))
  let H := activeHostGraph G₀ R
  have hNoK33' : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) H :=
    activeHostGraph_not_isMinor_k33 R hNoK33
  let r₁ := canonRoot Z₀ hZ₀
  have hr₁Z : r₁ ∈ Z₀ := canonRoot_mem Z₀ hZ₀
  let C₁ := kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ p
  have hC₁_ne : C₁.Nonempty := ⟨p, self_mem_kprCluster₁ hZ₀ Δ o₁ hpZ⟩
  let r₂ := canonRoot C₁ hC₁_ne
  have hr₂C₁ : r₂ ∈ C₁ := canonRoot_mem C₁ hC₁_ne
  let C₂ := kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ p
  have hC₂_ne : C₂.Nonempty := ⟨p, self_mem_kprCluster₂ hZ₀ Δ o₁ o₂ hpZ⟩
  let r₃ := canonRoot C₂ hC₂_ne
  let C₂_fat := kprFatCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ p
  let C₃ := kprCluster₃ G₀ R k Z₀ hZ₀ Δ o₁ o₂ o₃ p
  have hC₁_sub_Z₀ : C₁ ⊆ Z₀ := kprCluster₁_subset hZ₀ Δ o₁ p
  have hC₂_sub_C₁ : C₂ ⊆ C₁ := kprCluster₂_subset_kprCluster₁ hZ₀ Δ o₁ o₂ p
  have hC₂_sub_fat : C₂ ⊆ C₂_fat := kprCluster₂_subset_fatCluster₂ hZ₀ hΔ1 o₁ o₂ p
  have hC₃_sub_C₂ : C₃ ⊆ C₂ := kprCluster₃_subset_cluster₂ hZ₀ Δ o₁ o₂ o₃ p
  have hC₃_sub_fat : C₃ ⊆ C₂_fat := hC₃_sub_C₂.trans hC₂_sub_fat
  have hfat_sub_C₁ : C₂_fat ⊆ C₁ := by
    dsimp only [C₂_fat, kprFatCluster₂]; simp only [hpZ, ↓reduceDIte]
    exact (compIn_subset _ _ _).trans (@Finset.filter_subset _ _ (Classical.decPred _) _)
  have hr₃_fat : r₃ ∈ C₂_fat := hC₂_sub_fat (canonRoot_mem C₂ hC₂_ne)
  have hC₁_conn : (H.induce (C₁ : Set V₀)).Connected :=
    connected_induce_compIn (by
      dsimp only [kprSlab₁]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨hpZ, rfl⟩)
  have hfat_conn : (H.induce (C₂_fat : Set V₀)).Connected := by
    have hC₂f_eq : C₂_fat = compIn H (kprFatSlab₂ G₀ R k C₁ hC₁_ne Δ o₂
        ((coverDist G₀ R k C₁ r₂ p + o₂.1) / (2 * Δ))) p := by
      dsimp only [C₂_fat, kprFatCluster₂]; simp only [hpZ, ↓reduceDIte]; rfl
    rw [hC₂f_eq]
    have hp_s2 : p ∈ kprSlab₂ G₀ R k C₁ hC₁_ne Δ o₂
        ((coverDist G₀ R k C₁ r₂ p + o₂.1) / (2 * Δ)) := by
      dsimp only [kprSlab₂]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨self_mem_kprCluster₁ hZ₀ Δ o₁ hpZ, rfl⟩
    exact connected_induce_compIn (kprSlab₂_subset_fatSlab₂ hC₁_ne hΔ1 o₂ _ hp_s2)
  have hC₃_conn : (H.induce (C₃ : Set V₀)).Connected := by
    have hC₃_eq : C₃ = compIn H (kprSlab₃ G₀ R k C₂ C₂_fat hC₂_ne Δ o₃
        ((coverDist G₀ R k C₂_fat r₃ p + o₃.1) / (6 * Δ))) p := by
      dsimp only [C₃, kprCluster₃]; simp only [hpZ, ↓reduceDIte]; rfl
    rw [hC₃_eq]
    exact connected_induce_compIn (by
      dsimp only [kprSlab₃]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨self_mem_kprCluster₂ hZ₀ Δ o₁ o₂ hpZ, rfl⟩)
  let k₁ : ℕ := (coverDist G₀ R k Z₀ r₁ p + o₁.1) / Δ
  let k₂ : ℕ := (coverDist G₀ R k C₁ r₂ p + o₂.1) / (2 * Δ)
  let k₃ : ℕ := (coverDist G₀ R k C₂_fat r₃ p + o₃.1) / (6 * Δ)
  have hC₁_div : ∀ u ∈ C₁, (coverDist G₀ R k Z₀ r₁ u + o₁.1) / Δ = k₁ := fun u hu ↦ by
    have hs := compIn_subset _ _ _ hu
    dsimp only [kprSlab₁] at hs; rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hs; exact hs.2
  have hC₂_div : ∀ u ∈ C₂, (coverDist G₀ R k C₁ r₂ u + o₂.1) / (2 * Δ) = k₂ := fun u hu ↦ by
    dsimp only [C₂, kprCluster₂] at hu; simp only [hpZ, ↓reduceDIte] at hu
    have hs := compIn_subset _ _ _ hu
    dsimp only [kprSlab₂] at hs; rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hs; exact hs.2
  have hC₃_div : ∀ u ∈ C₃, (coverDist G₀ R k C₂_fat r₃ u + o₃.1) / (6 * Δ) = k₃ := fun u hu ↦ by
    dsimp only [C₃, kprCluster₃] at hu; simp only [hpZ, ↓reduceDIte] at hu
    have hs := compIn_subset _ _ _ hu
    dsimp only [kprSlab₃] at hs; rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hs; exact hs.2
  -- Handle small slab indices `k₁ < 2`, `k₂ < 2`, `k₃ < 2` directly by triangle inequality.
  by_cases hk₁ : k₁ < 2
  · have hbd : ∀ u ∈ C₃, coverDist G₀ R k Z₀ r₁ u < 2 * Δ := fun u hu ↦ by
      have hd := hC₁_div u (hC₂_sub_C₁ (hC₃_sub_C₂ hu))
      have hlt := Nat.lt_div_mul_add (a := coverDist G₀ R k Z₀ r₁ u + o₁.1) (b := Δ) (by omega)
      rw [hd] at hlt
      have hmul : k₁ * Δ ≤ 1 * Δ := Nat.mul_le_mul_right Δ (by omega)
      omega
    have htri := coverDist_triangle (k := k) hpZ hr₁Z hqZ
      (hZ₀_conn.preconnected ⟨p, hpZ⟩ ⟨r₁, hr₁Z⟩) (hZ₀_conn.preconnected ⟨r₁, hr₁Z⟩ ⟨q, hqZ⟩)
    rw [coverDist_symm (x := p) (y := r₁)] at htri
    have := hbd p hp; have := hbd q hq; omega
  by_cases hk₂ : k₂ < 2
  · have hbd : ∀ u ∈ C₃, coverDist G₀ R k C₁ r₂ u < 4 * Δ := fun u hu ↦ by
      have hd := hC₂_div u (hC₃_sub_C₂ hu)
      have hlt := Nat.lt_div_mul_add (a := coverDist G₀ R k C₁ r₂ u + o₂.1) (b := 2 * Δ) (by omega)
      rw [hd] at hlt
      have hmul : k₂ * (2 * Δ) ≤ 1 * (2 * Δ) := Nat.mul_le_mul_right (2 * Δ) (by omega)
      omega
    have htri := coverDist_triangle (k := k) (hC₂_sub_C₁ (hC₃_sub_C₂ hp)) hr₂C₁
      (hC₂_sub_C₁ (hC₃_sub_C₂ hq))
      (hC₁_conn.preconnected ⟨p, _⟩ ⟨r₂, hr₂C₁⟩) (hC₁_conn.preconnected ⟨r₂, hr₂C₁⟩ ⟨q, _⟩)
    rw [coverDist_symm (x := p) (y := r₂)] at htri
    have hmono := coverDist_mono_subset (k := k) hC₁_sub_Z₀ (hC₂_sub_C₁ (hC₃_sub_C₂ hp))
      (hC₂_sub_C₁ (hC₃_sub_C₂ hq)) (hC₁_conn.preconnected _ _)
    have := hbd p hp; have := hbd q hq; omega
  by_cases hk₃ : k₃ < 2
  · have hbd : ∀ u ∈ C₃, coverDist G₀ R k C₂_fat r₃ u < 12 * Δ := fun u hu ↦ by
      have hd := hC₃_div u hu
      have hlt := Nat.lt_div_mul_add (a := coverDist G₀ R k C₂_fat r₃ u + o₃.1)
        (b := 6 * Δ) (by omega)
      rw [hd] at hlt
      have hmul : k₃ * (6 * Δ) ≤ 1 * (6 * Δ) := Nat.mul_le_mul_right (6 * Δ) (by omega)
      omega
    have htri := coverDist_triangle (k := k) (hC₃_sub_fat hp) hr₃_fat (hC₃_sub_fat hq)
      (hfat_conn.preconnected ⟨p, _⟩ ⟨r₃, hr₃_fat⟩) (hfat_conn.preconnected ⟨r₃, hr₃_fat⟩ ⟨q, _⟩)
    rw [coverDist_symm (x := p) (y := r₃)] at htri
    have hmono := coverDist_mono_subset (k := k) (hfat_sub_C₁.trans hC₁_sub_Z₀)
      (hC₃_sub_fat hp) (hC₃_sub_fat hq) (hfat_conn.preconnected _ _)
    have := hbd p hp; have := hbd q hq; omega
  -- Main case: `k₁ ≥ 2`, `k₂ ≥ 2`, `k₃ ≥ 2`. Assume `50 * Δ ≤ coverDist Z₀ p q` for contradiction!
  push Not at hk₁ hk₂ hk₃
  by_contra hge; push Not at hge
  obtain ⟨pt, hpt_C₃, hpt_sep⟩ :=
    three_points_sep_cover hk (by omega) hZ₀_conn (hC₃_sub_fat.trans (hfat_sub_C₁.trans hC₁_sub_Z₀))
      hC₃_conn hp hq hge
  let a₁ : ℕ := k₁ * Δ - o₁.1
  let a₂ : ℕ := k₂ * (2 * Δ) - o₂.1
  let a₃ : ℕ := k₃ * (6 * Δ) - o₃.1
  have ho₁ : o₁.1 < Δ := o₁.2
  have ho₂ : o₂.1 < 2 * Δ := o₂.2
  have ho₃ : o₃.1 < 6 * Δ := o₃.2
  have ha₁ : Δ < a₁ := by
    have : 2 * Δ ≤ k₁ * Δ := Nat.mul_le_mul_right Δ hk₁; omega
  have ha₂ : 2 * Δ < a₂ := by
    have : 2 * (2 * Δ) ≤ k₂ * (2 * Δ) := Nat.mul_le_mul_right (2 * Δ) hk₂; omega
  have ha₃ : 6 * Δ < a₃ := by
    have : 2 * (6 * Δ) ≤ k₃ * (6 * Δ) := Nat.mul_le_mul_right (6 * Δ) hk₃; omega
  have hC₁_bounds : ∀ u ∈ C₁, a₁ ≤ coverDist G₀ R k Z₀ r₁ u ∧
    coverDist G₀ R k Z₀ r₁ u < a₁ + Δ := by
    intro u hu
    have hd := hC₁_div u hu
    have hlo := Nat.div_mul_le_self (coverDist G₀ R k Z₀ r₁ u + o₁.1) Δ
    have hhi := Nat.lt_div_mul_add (a := coverDist G₀ R k Z₀ r₁ u + o₁.1) (b := Δ) (by omega)
    rw [hd] at hlo hhi; omega
  have hfat_bounds : ∀ u ∈ C₂_fat,
      a₂ - 2 * Δ ≤ coverDist G₀ R k C₁ r₂ u ∧ coverDist G₀ R k C₁ r₂ u < a₂ + 4 * Δ := by
    intro u hu
    dsimp only [C₂_fat, kprFatCluster₂] at hu; simp only [hpZ, ↓reduceDIte] at hu
    have hs := compIn_subset _ _ _ hu
    dsimp only [kprFatSlab₂] at hs; rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hs
    have hnot : ¬ k₂ < 2 := by omega
    have hk₂_eq : (coverDist G₀ R k C₁ (canonRoot C₁ hC₁_ne) p + o₂.1) / (2 * Δ) = k₂ := rfl
    have hr₂_eq : canonRoot C₁ hC₁_ne = r₂ := rfl
    change u ∈ C₁ ∧ (if k₂ < 2 then 0 else (k₂ - 1) * (2 * Δ) - o₂.1) ≤ coverDist G₀ R k C₁ r₂ u ∧
      coverDist G₀ R k C₁ r₂ u < k₂ * (2 * Δ) - o₂.1 + 4 * Δ at hs
    simp only [hnot, ↓reduceIte] at hs
    have hmul : (k₂ - 1) * (2 * Δ) + 2 * Δ = k₂ * (2 * Δ) := by
      have : (k₂ - 1) * (2 * Δ) + 2 * Δ = ((k₂ - 1) + 1) * (2 * Δ) := by ring
      rw [this, Nat.sub_add_cancel (by omega)]
    exact ⟨by omega, hs.2.2⟩
  have hC₂_bounds : ∀ u ∈ C₂,
      a₂ ≤ coverDist G₀ R k C₁ r₂ u ∧ coverDist G₀ R k C₁ r₂ u < a₂ + 2 * Δ := by
    intro u hu
    have hd := hC₂_div u hu
    have hlo := Nat.div_mul_le_self (coverDist G₀ R k C₁ r₂ u + o₂.1) (2 * Δ)
    have hhi := Nat.lt_div_mul_add (a := coverDist G₀ R k C₁ r₂ u + o₂.1) (b := 2 * Δ) (by omega)
    rw [hd] at hlo hhi; omega
  have hC₃_bounds : ∀ u ∈ C₃,
      a₃ ≤ coverDist G₀ R k C₂_fat r₃ u ∧ coverDist G₀ R k C₂_fat r₃ u < a₃ + 6 * Δ := by
    intro u hu
    have hd := hC₃_div u hu
    have hlo := Nat.div_mul_le_self (coverDist G₀ R k C₂_fat r₃ u + o₃.1) (6 * Δ)
    have hhi := Nat.lt_div_mul_add (a := coverDist G₀ R k C₂_fat r₃ u + o₃.1)
      (b := 6 * Δ) (by omega)
    rw [hd] at hlo hhi; omega
  -- Define the 3 left branch sets `A₁, A₂, A₃` as connected `coverBall`s in `H = activeHostGraph G₀
  -- R`!
  let A₁ : Finset V₀ := coverBall G₀ R k Z₀ r₁ (a₁ - 1)
  let A₂ : Finset V₀ := coverBall G₀ R k C₁ r₂ (a₂ - 2 * Δ - 1)
  let A₃ : Finset V₀ := coverBall G₀ R k C₂_fat r₃ (a₃ - 5 * Δ - 1)
  -- For each `j : Fin 3`, construct the 3 short legs `Q₁, Q₂, Q₃` from `pt j ∈ C₃` to `A₁, A₂, A₃`.
  have hleg : ∀ j : Fin 3, ∃ B : Finset V₀,
      pt j ∈ B ∧ (H.induce (B : Set V₀)).Connected ∧
      Disjoint A₁ B ∧ Disjoint A₂ B ∧ Disjoint A₃ B ∧
      (∀ w ∈ B, w ∈ Z₀ ∧ coverDist G₀ R k Z₀ (pt j) w < 12 * Δ) ∧
      (∃ u ∈ A₁, ∃ w ∈ B, H.Adj u w) ∧
      (∃ u ∈ A₂, ∃ w ∈ B, H.Adj u w) ∧
      (∃ u ∈ A₃, ∃ w ∈ B, H.Adj u w) := by
    intro j
    let x := pt j
    have hxC₃ : x ∈ C₃ := hpt_C₃ j
    have hxC₂ : x ∈ C₂ := hC₃_sub_C₂ hxC₃
    have hx_fat : x ∈ C₂_fat := hC₃_sub_fat hxC₃
    have hxC₁ : x ∈ C₁ := hC₂_sub_C₁ hxC₂
    have hxZ : x ∈ Z₀ := hC₁_sub_Z₀ hxC₁
    obtain ⟨Q₁, hxQ₁, hQ₁_Z, hQ₁_conn, hQ₁_d1, hQ₁_in, u₁, hu₁Z, hu₁_lt, w₁, hw₁Q₁, hadj₁⟩ :=
      exists_short_leg_cover hk hr₁Z hxZ (hZ₀_conn.preconnected ⟨r₁, hr₁Z⟩ ⟨x, hxZ⟩)
        (t := a₁) (M := a₁ + Δ) (by omega) (hC₁_bounds x hxC₁).1 (hC₁_bounds x hxC₁).2
    have hQ₁_sub_C₁ : Q₁ ⊆ C₁ := by
      have hsub_slab : Q₁ ⊆ kprSlab₁ G₀ R k Z₀ hZ₀ Δ o₁ k₁ := fun w hw ↦ by
        dsimp only [kprSlab₁]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        refine ⟨hQ₁_Z hw, ?_⟩
        have hb := hQ₁_d1 w hw
        have hxhi := (hC₁_bounds x hxC₁).2
        have hlo_div : k₁ * Δ ≤ coverDist G₀ R k Z₀ r₁ w + o₁.1 := by omega
        have hhi_div : coverDist G₀ R k Z₀ r₁ w + o₁.1 < (k₁ + 1) * Δ := by
          have : (k₁ + 1) * Δ = k₁ * Δ + Δ := by ring
          omega
        have h1 : k₁ ≤ (coverDist G₀ R k Z₀ r₁ w + o₁.1) / Δ :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hlo_div
        have h2 : (coverDist G₀ R k Z₀ r₁ w + o₁.1) / Δ < k₁ + 1 :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi_div
        change (coverDist G₀ R k Z₀ r₁ w + o₁.1) / Δ = k₁
        omega
      have hC₁_eq_x : compIn H (kprSlab₁ G₀ R k Z₀ hZ₀ Δ o₁ k₁) x = C₁ := by
        have hx_eq : (coverDist G₀ R k Z₀ r₁ x + o₁.1) / Δ = k₁ := hC₁_div x hxC₁
        have hC₁_x := kprCluster₁_eq_of_mem hZ₀ Δ o₁ hxC₁
        dsimp only [C₁, kprCluster₁] at hC₁_x ⊢
        rw [hx_eq] at hC₁_x
        exact hC₁_x
      rw [← hC₁_eq_x]
      exact subset_compIn_of_connected hsub_slab hQ₁_conn hxQ₁
    have hQ₁_sub_fat : Q₁ ⊆ C₂_fat := by
      have hsub_fs : Q₁ ⊆ kprFatSlab₂ G₀ R k C₁ hC₁_ne Δ o₂ k₂ := fun w hw ↦ by
        dsimp only [kprFatSlab₂]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        have hwC₁ : w ∈ C₁ := hQ₁_sub_C₁ hw
        have hdw : coverDist G₀ R k C₁ w x ≤ Δ + Emax := by
          simpa [Nat.add_sub_cancel_left] using hQ₁_in C₁ hQ₁_sub_C₁ hC₁_sub_Z₀ w hw
        have htri₁ := coverDist_triangle (k := k) hr₂C₁ hwC₁ hxC₁
          (hC₁_conn.preconnected ⟨r₂, hr₂C₁⟩ ⟨w, hwC₁⟩) (hC₁_conn.preconnected ⟨w, hwC₁⟩ ⟨x, hxC₁⟩)
        have htri₂ := coverDist_triangle (k := k) hr₂C₁ hxC₁ hwC₁
          (hC₁_conn.preconnected ⟨r₂, hr₂C₁⟩ ⟨x, hxC₁⟩) (hC₁_conn.preconnected ⟨x, hxC₁⟩ ⟨w, hwC₁⟩)
        rw [coverDist_symm (x := x) (y := w)] at htri₂
        have hx₂ := hC₂_bounds x hxC₂
        have hnot : ¬ k₂ < 2 := by omega
        have hr₂_eq : canonRoot C₁ hC₁_ne = r₂ := rfl
        simp only [hnot, ↓reduceIte, hr₂_eq]
        have hmul : (k₂ - 1) * (2 * Δ) + 2 * Δ = k₂ * (2 * Δ) := by
          have : (k₂ - 1) * (2 * Δ) + 2 * Δ = ((k₂ - 1) + 1) * (2 * Δ) := by ring
          rw [this, Nat.sub_add_cancel (by omega)]
        exact ⟨hwC₁, by omega, by omega⟩
      have hfat_eq_x : compIn H (kprFatSlab₂ G₀ R k C₁ hC₁_ne Δ o₂ k₂) x = C₂_fat := by
        have hfeq := kprFatCluster₂_eq_of_mem_cluster₂ hZ₀ hΔ1 o₁ o₂ hxC₂
        dsimp only [C₂_fat]
        rw [← hfeq]; dsimp only [kprFatCluster₂]; simp only [hxZ, ↓reduceDIte]
        have hC₁_x := kprCluster₁_eq_of_mem hZ₀ Δ o₁ hxC₁
        have hk₂_x := hC₂_div x hxC₂
        simp only [hC₁_x]; rw [hk₂_x]
      rw [← hfat_eq_x]
      exact subset_compIn_of_connected hsub_fs hQ₁_conn hxQ₁
    obtain ⟨Q₂, hxQ₂, hQ₂_C₁, hQ₂_conn, hQ₂_d2, hQ₂_in, u₂, hu₂C₁, hu₂_lt, w₂, hw₂Q₂, hadj₂⟩ :=
      exists_short_leg_cover hk hr₂C₁ hxC₁ (hC₁_conn.preconnected ⟨r₂, hr₂C₁⟩ ⟨x, hxC₁⟩)
        (t := a₂ - 2 * Δ) (M := a₂ + 2 * Δ) (by omega)
        (by have := (hC₂_bounds x hxC₂).1; omega) (hC₂_bounds x hxC₂).2
    have hQ₂_sub_fat : Q₂ ⊆ C₂_fat := by
      have hsub_fs : Q₂ ⊆ kprFatSlab₂ G₀ R k C₁ hC₁_ne Δ o₂ k₂ := fun w hw ↦ by
        dsimp only [kprFatSlab₂]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        have hb := hQ₂_d2 w hw
        have hx₂ := (hC₂_bounds x hxC₂).2
        have hnot : ¬ k₂ < 2 := by omega
        have hr₂_eq : canonRoot C₁ hC₁_ne = r₂ := rfl
        simp only [hnot, ↓reduceIte, hr₂_eq]
        have hmul : (k₂ - 1) * (2 * Δ) + 2 * Δ = k₂ * (2 * Δ) := by
          have : (k₂ - 1) * (2 * Δ) + 2 * Δ = ((k₂ - 1) + 1) * (2 * Δ) := by ring
          rw [this, Nat.sub_add_cancel (by omega)]
        exact ⟨hQ₂_C₁ hw, by omega, by omega⟩
      have hfat_eq_x : compIn H (kprFatSlab₂ G₀ R k C₁ hC₁_ne Δ o₂ k₂) x = C₂_fat := by
        have hfeq := kprFatCluster₂_eq_of_mem_cluster₂ hZ₀ hΔ1 o₁ o₂ hxC₂
        dsimp only [C₂_fat]
        rw [← hfeq]; dsimp only [kprFatCluster₂]; simp only [hxZ, ↓reduceDIte]
        have hC₁_x := kprCluster₁_eq_of_mem hZ₀ Δ o₁ hxC₁
        have hk₂_x := hC₂_div x hxC₂
        simp only [hC₁_x]; rw [hk₂_x]
      rw [← hfat_eq_x]
      exact subset_compIn_of_connected hsub_fs hQ₂_conn hxQ₂
    obtain ⟨Q₃, hxQ₃, hQ₃_fat, hQ₃_conn, hQ₃_d3, hQ₃_in, u₃, hu₃_fat, hu₃_lt, w₃, hw₃Q₃, hadj₃⟩ :=
      exists_short_leg_cover hk hr₃_fat hx_fat (hfat_conn.preconnected ⟨r₃, hr₃_fat⟩ ⟨x, hx_fat⟩)
        (t := a₃ - 5 * Δ) (M := a₃ + 6 * Δ) (by omega)
        (by have := (hC₃_bounds x hxC₃).1; omega) (hC₃_bounds x hxC₃).2
    let B : Finset V₀ := (Q₁ ∪ Q₂) ∪ Q₃
    have hB_sub_fat : B ⊆ C₂_fat :=
      Finset.union_subset (Finset.union_subset hQ₁_sub_fat hQ₂_sub_fat) hQ₃_fat
    refine ⟨B, Finset.mem_union_left _ (Finset.mem_union_left _ hxQ₁),
      connected_induce_union_of_mem
        (connected_induce_union_of_mem hQ₁_conn hQ₂_conn hxQ₁ hxQ₂) hQ₃_conn
        (Finset.mem_union_left _ hxQ₁) hxQ₃,
      Finset.disjoint_left.mpr fun w hwA₁ hwB ↦ by
        have h1 := (mem_coverBall_iff.mp hwA₁).2
        have h2 := (hC₁_bounds w (hfat_sub_C₁ (hB_sub_fat hwB))).1; omega,
      Finset.disjoint_left.mpr fun w hwA₂ hwB ↦ by
        have h1 := (mem_coverBall_iff.mp hwA₂).2
        have h2 := (hfat_bounds w (hB_sub_fat hwB)).1; omega,
      Finset.disjoint_left.mpr fun w hwA₃ hwB ↦ ?_,
      ?_,
      ⟨u₁, mem_coverBall_iff.mpr ⟨hu₁Z, by omega⟩, w₁,
        Finset.mem_union_left _ (Finset.mem_union_left _ hw₁Q₁), hadj₁⟩,
      ⟨u₂, mem_coverBall_iff.mpr ⟨hu₂C₁, by omega⟩, w₂,
        Finset.mem_union_left _ (Finset.mem_union_right _ hw₂Q₂), hadj₂⟩,
      ⟨u₃, mem_coverBall_iff.mpr ⟨hu₃_fat, by omega⟩, w₃,
        Finset.mem_union_right _ hw₃Q₃, hadj₃⟩⟩
    · have h1 := (mem_coverBall_iff.mp hwA₃).2
      rcases Finset.mem_union.mp hwB with hw12 | hw₃
      · rcases Finset.mem_union.mp hw12 with hw₁ | hw₂
        · have hdw : coverDist G₀ R k C₂_fat w x ≤ Δ + Emax := by
            simpa [Nat.add_sub_cancel_left] using
              hQ₁_in C₂_fat hQ₁_sub_fat (hfat_sub_C₁.trans hC₁_sub_Z₀) w hw₁
          have htri := coverDist_triangle (k := k) hr₃_fat (hQ₁_sub_fat hw₁) hx_fat
            (hfat_conn.preconnected _ _) (hfat_conn.preconnected _ _)
          have hx₃ := (hC₃_bounds x hxC₃).1; omega
        · have hdw : coverDist G₀ R k C₂_fat w x ≤ 4 * Δ + Emax := by
            have hsub : (a₂ + 2 * Δ) - (a₂ - 2 * Δ) = 4 * Δ := by omega
            simpa [hsub] using hQ₂_in C₂_fat hQ₂_sub_fat hfat_sub_C₁ w hw₂
          have htri := coverDist_triangle (k := k) hr₃_fat (hQ₂_sub_fat hw₂) hx_fat
            (hfat_conn.preconnected _ _) (hfat_conn.preconnected _ _)
          have hx₃ := (hC₃_bounds x hxC₃).1; omega
      · have := (hQ₃_d3 w hw₃).1; omega
    · intro w hwB
      have hw_fat : w ∈ C₂_fat := hB_sub_fat hwB
      refine ⟨hC₁_sub_Z₀ (hfat_sub_C₁ hw_fat), ?_⟩
      rw [coverDist_symm]
      rcases Finset.mem_union.mp hwB with hw12 | hw₃
      · rcases Finset.mem_union.mp hw12 with hw₁ | hw₂
        · have hdw : coverDist G₀ R k Z₀ w x ≤ Δ + Emax := by
            simpa [Nat.add_sub_cancel_left] using hQ₁_in Z₀ hQ₁_Z Subset.rfl w hw₁
          dsimp only [x] at hdw; omega
        · have hdw : coverDist G₀ R k C₁ w x ≤ 4 * Δ + Emax := by
            have hsub : (a₂ + 2 * Δ) - (a₂ - 2 * Δ) = 4 * Δ := by omega
            simpa [hsub] using hQ₂_in C₁ hQ₂_C₁ Subset.rfl w hw₂
          have hmono := coverDist_mono_subset (k := k) hC₁_sub_Z₀ (hQ₂_C₁ hw₂) hxC₁
            (hC₁_conn.preconnected _ _)
          dsimp only [x] at hdw hmono; omega
      · have hdw : coverDist G₀ R k C₂_fat w x ≤ 11 * Δ + Emax := by
          have hsub : (a₃ + 6 * Δ) - (a₃ - 5 * Δ) = 11 * Δ := by omega
          simpa [hsub] using hQ₃_in C₂_fat hQ₃_fat Subset.rfl w hw₃
        have hmono := coverDist_mono_subset (k := k) (hfat_sub_C₁.trans hC₁_sub_Z₀)
          (hQ₃_fat hw₃) hx_fat (hfat_conn.preconnected _ _)
        dsimp only [x] at hdw hmono; omega
  choose B_leg hB_leg using hleg
  -- Assemble the `K_{3,3}` minor model directly in `H = activeHostGraph G₀ R`!
  let leftSet : Fin 3 → Set V₀ := fun
    | 0 => (A₁ : Set V₀)
    | 1 => (A₂ : Set V₀)
    | 2 => (A₃ : Set V₀)
  let rightSet : Fin 3 → Set V₀ := fun j ↦ (B_leg j : Set V₀)
  let model : Fin 3 ⊕ Fin 3 → Set V₀ := Sum.elim leftSet rightSet
  apply hNoK33'
  rw [isMinor_iff]
  refine ⟨model, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · fin_cases i
      · exact ⟨r₁, mem_coverBall_iff.mpr ⟨hr₁Z, by rw [coverDist_self]; exact Nat.zero_le _⟩⟩
      · exact ⟨r₂, mem_coverBall_iff.mpr ⟨hr₂C₁, by rw [coverDist_self]; exact Nat.zero_le _⟩⟩
      · exact ⟨r₃, mem_coverBall_iff.mpr ⟨hr₃_fat, by rw [coverDist_self]; exact Nat.zero_le _⟩⟩
    · exact ⟨pt j, (hB_leg j).1⟩
  · rintro (i | j)
    · fin_cases i
      · exact connected_coverBall hZ₀_conn hr₁Z _
      · exact connected_coverBall hC₁_conn hr₂C₁ _
      · exact connected_coverBall hfat_conn hr₃_fat _
    · exact (hB_leg j).2.1
  · intro u v hne
    have hA12 : Disjoint (A₁ : Set V₀) (A₂ : Set V₀) :=
      Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
        have h1 := (mem_coverBall_iff.mp hw₁).2
        have h2 := (hC₁_bounds w (mem_coverBall_iff.mp hw₂).1).1; omega
    have hA13 : Disjoint (A₁ : Set V₀) (A₃ : Set V₀) :=
      Set.disjoint_left.mpr fun w hw₁ hw₃ ↦ by
        have h1 := (mem_coverBall_iff.mp hw₁).2
        have h2 := (hC₁_bounds w (hfat_sub_C₁ (mem_coverBall_iff.mp hw₃).1)).1; omega
    have hA23 : Disjoint (A₂ : Set V₀) (A₃ : Set V₀) :=
      Set.disjoint_left.mpr fun w hw₂ hw₃ ↦ by
        have h1 := (mem_coverBall_iff.mp hw₂).2
        have h2 := (hfat_bounds w (mem_coverBall_iff.mp hw₃).1).1; omega
    rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i <;> fin_cases i' <;>
        first
          | exact (hne rfl).elim
          | exact hA12 | exact hA12.symm
          | exact hA13 | exact hA13.symm
          | exact hA23 | exact hA23.symm
    · fin_cases i
      · exact Finset.disjoint_coe.mpr (hB_leg j').2.2.1
      · exact Finset.disjoint_coe.mpr (hB_leg j').2.2.2.1
      · exact Finset.disjoint_coe.mpr (hB_leg j').2.2.2.2.1
    · fin_cases i'
      · exact (Finset.disjoint_coe.mpr (hB_leg j).2.2.1).symm
      · exact (Finset.disjoint_coe.mpr (hB_leg j).2.2.2.1).symm
      · exact (Finset.disjoint_coe.mpr (hB_leg j).2.2.2.2.1).symm
    · have hjne : j ≠ j' := fun h ↦ hne (congrArg Sum.inr h)
      refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      have hd₁ := (hB_leg j).2.2.2.2.2.1 w hw₁
      have hd₂ := (hB_leg j').2.2.2.2.2.1 w hw₂
      have hsep := hpt_sep j j' hjne
      have htri := coverDist_triangle (k := k)
        (hC₁_sub_Z₀ (hfat_sub_C₁ (hC₃_sub_fat (hpt_C₃ j)))) hd₁.1
        (hC₁_sub_Z₀ (hfat_sub_C₁ (hC₃_sub_fat (hpt_C₃ j'))))
        (hZ₀_conn.preconnected _ _) (hZ₀_conn.preconnected _ _)
      rw [coverDist_symm (x := w) (y := pt j')] at htri
      omega
  · intro u v hadj
    have hpair : ∀ (i j : Fin 3), ∃ x ∈ leftSet i, ∃ y ∈ rightSet j, H.Adj x y := fun i j ↦ by
      fin_cases i
      · exact (hB_leg j).2.2.2.2.2.2.1
      · exact (hB_leg j).2.2.2.2.2.2.2.1
      · exact (hB_leg j).2.2.2.2.2.2.2.2
    rcases u with i | j <;> rcases v with i' | j'
    · simp [completeBipartiteGraph] at hadj
    · exact hpair i j'
    · obtain ⟨x, hx, y, hy, hxy⟩ := hpair i' j
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · simp [completeBipartiteGraph] at hadj

/-- Padding count for `kprCluster₃` with `Δ = 100 * Emax` and radius `ρ = 10 * Emax`:
at least half of all `(o₁, o₂, o₃)` pad the closed `ρ`-ball around any `x₀ ∈ Z₀`. -/
theorem kprCluster₃_padded_count {G₀ : SimpleGraph V₀} {R : V → Finset V₀} {k : V → ℕ}
    {Z₀ : Finset V₀} (hZ₀ : Z₀.Nonempty)
    (hZ₀_conn : ((activeHostGraph G₀ R).induce (Z₀ : Set V₀)).Connected)
    {Emax : ℕ} (hEmax : 1 ≤ Emax) {x₀ : V₀} (hx₀ : x₀ ∈ Z₀) :
    Fintype.card (kprOmega (100 * Emax)) ≤
      2 * #(@Finset.filter (kprOmega (100 * Emax))
        (fun ω ↦ coverBall G₀ R k Z₀ x₀ (10 * Emax) ⊆
          kprCluster₃ G₀ R k Z₀ hZ₀ (100 * Emax) ω.1 ω.2.1 ω.2.2 x₀)
        (Classical.decPred _) Finset.univ) := by
  let Δ := 100 * Emax
  let ρ := 10 * Emax
  have hΔ1 : 1 ≤ Δ := by omega
  let ball := coverBall G₀ R k Z₀ x₀ ρ
  have hx₀_ball : x₀ ∈ ball :=
    mem_coverBall_iff.mpr ⟨hx₀, by rw [coverDist_self]; exact Nat.zero_le _⟩
  have hball_conn : ((activeHostGraph G₀ R).induce (ball : Set V₀)).Connected :=
    connected_coverBall hZ₀_conn hx₀ ρ
  let r₁ := canonRoot Z₀ hZ₀
  have hr₁Z : r₁ ∈ Z₀ := canonRoot_mem Z₀ hZ₀
  let a₁ : ℕ := coverDist G₀ R k Z₀ r₁ x₀
  let S₁ : Finset (Fin Δ) :=
    Finset.univ.filter fun o₁ ↦ ((a₁ - ρ) + o₁.1) / Δ = ((a₁ + ρ) + o₁.1) / Δ
  have hS₁_card : 80 * Emax ≤ #S₁ := by
    have hc := card_good_offsets_ge a₁ ρ Δ (by omega)
    dsimp only [S₁, Δ, ρ] at hc ⊢; omega
  have hS₁_pad : ∀ o₁ ∈ S₁, ball ⊆ kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x₀ := by
    intro o₁ ho₁
    have ho₁_eq := (Finset.mem_filter.mp ho₁).2
    refine subset_compIn_of_connected (fun z hz ↦ ?_) hball_conn hx₀_ball
    obtain ⟨hzZ, hxz⟩ := mem_coverBall_iff.mp hz
    have hlo : a₁ ≤ coverDist G₀ R k Z₀ r₁ z + ρ := by
      have ht := coverDist_triangle (k := k) hr₁Z hzZ hx₀
        (hZ₀_conn.preconnected ⟨r₁, hr₁Z⟩ ⟨z, hzZ⟩) (hZ₀_conn.preconnected ⟨z, hzZ⟩ ⟨x₀, hx₀⟩)
      rw [coverDist_symm (x := z) (y := x₀)] at ht; omega
    have hhi : coverDist G₀ R k Z₀ r₁ z ≤ a₁ + ρ := by
      have ht := coverDist_triangle (k := k) hr₁Z hx₀ hzZ
        (hZ₀_conn.preconnected ⟨r₁, hr₁Z⟩ ⟨x₀, hx₀⟩) (hZ₀_conn.preconnected ⟨x₀, hx₀⟩ ⟨z, hzZ⟩)
      omega
    dsimp only [kprSlab₁]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨hzZ, div_eq_of_spread_le ho₁_eq hlo hhi⟩
  let a₂_fn : Fin Δ → ℕ := fun o₁ ↦
    let C₁ := kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x₀
    coverDist G₀ R k C₁ (canonRoot C₁ ⟨x₀, self_mem_kprCluster₁ hZ₀ Δ o₁ hx₀⟩) x₀
  let S₂ : Fin Δ → Finset (Fin (2 * Δ)) := fun o₁ ↦
    Finset.univ.filter fun o₂ ↦
      ((a₂_fn o₁ - ρ) + o₂.1) / (2 * Δ) = ((a₂_fn o₁ + ρ) + o₂.1) / (2 * Δ)
  have hS₂_card : ∀ o₁, 180 * Emax ≤ #(S₂ o₁) := fun o₁ ↦ by
    have hc := card_good_offsets_ge (a₂_fn o₁) ρ (2 * Δ) (by omega)
    dsimp only [S₂, Δ, ρ] at hc ⊢; omega
  have hS₂_pad : ∀ o₁ ∈ S₁, ∀ o₂ ∈ S₂ o₁, ball ⊆ kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x₀ := by
    intro o₁ ho₁ o₂ ho₂
    have hpad₁ := hS₁_pad o₁ ho₁
    have ho₂_eq := (Finset.mem_filter.mp ho₂).2
    let C₁ := kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x₀
    have hC₁ : C₁.Nonempty := ⟨x₀, self_mem_kprCluster₁ hZ₀ Δ o₁ hx₀⟩
    have hC₁_sub : C₁ ⊆ Z₀ := kprCluster₁_subset hZ₀ Δ o₁ x₀
    have hC₁_conn : ((activeHostGraph G₀ R).induce (C₁ : Set V₀)).Connected :=
      connected_induce_compIn (by
        dsimp only [kprSlab₁]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨hx₀, rfl⟩)
    have hr₂_C₁ : canonRoot C₁ hC₁ ∈ C₁ := canonRoot_mem C₁ hC₁
    have hx₀_C₁ : x₀ ∈ C₁ := self_mem_kprCluster₁ hZ₀ Δ o₁ hx₀
    dsimp only [kprCluster₂]; simp only [hx₀, ↓reduceDIte]
    refine subset_compIn_of_connected (fun z hz ↦ ?_) hball_conn hx₀_ball
    have hzC₁ : z ∈ C₁ := hpad₁ hz
    have hxz : coverDist G₀ R k C₁ x₀ z ≤ ρ :=
      coverDist_le_of_ball_subset hC₁_sub hZ₀_conn hx₀ hpad₁ hz
    have hlo : a₂_fn o₁ ≤ coverDist G₀ R k C₁ (canonRoot C₁ hC₁) z + ρ := by
      have ht := coverDist_triangle (k := k) hr₂_C₁ hzC₁ hx₀_C₁
        (hC₁_conn.preconnected _ _) (hC₁_conn.preconnected _ _)
      rw [coverDist_symm (x := z) (y := x₀)] at ht
      change coverDist G₀ R k C₁ (canonRoot C₁ hC₁) x₀ ≤ _
      omega
    have hhi : coverDist G₀ R k C₁ (canonRoot C₁ hC₁) z ≤ a₂_fn o₁ + ρ := by
      have ht := coverDist_triangle (k := k) hr₂_C₁ hx₀_C₁ hzC₁
        (hC₁_conn.preconnected _ _) (hC₁_conn.preconnected _ _)
      change _ ≤ coverDist G₀ R k C₁ (canonRoot C₁ hC₁) x₀ + ρ
      omega
    dsimp only [kprSlab₂]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨hzC₁, div_eq_of_spread_le ho₂_eq hlo hhi⟩
  let a₃_fn : Fin Δ → Fin (2 * Δ) → ℕ := fun o₁ o₂ ↦
    let C₂ := kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x₀
    let C₂_fat := kprFatCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x₀
    coverDist G₀ R k C₂_fat (canonRoot C₂ ⟨x₀, self_mem_kprCluster₂ hZ₀ Δ o₁ o₂ hx₀⟩) x₀
  let S₃ : Fin Δ → Fin (2 * Δ) → Finset (Fin (6 * Δ)) := fun o₁ o₂ ↦
    Finset.univ.filter fun o₃ ↦
      ((a₃_fn o₁ o₂ - ρ) + o₃.1) / (6 * Δ) = ((a₃_fn o₁ o₂ + ρ) + o₃.1) / (6 * Δ)
  have hS₃_card : ∀ o₁ o₂, 580 * Emax ≤ #(S₃ o₁ o₂) := fun o₁ o₂ ↦ by
    have hc := card_good_offsets_ge (a₃_fn o₁ o₂) ρ (6 * Δ) (by omega)
    dsimp only [S₃, Δ, ρ] at hc ⊢; omega
  have hS₃_pad : ∀ o₁ ∈ S₁, ∀ o₂ ∈ S₂ o₁, ∀ o₃ ∈ S₃ o₁ o₂,
      ball ⊆ kprCluster₃ G₀ R k Z₀ hZ₀ Δ o₁ o₂ o₃ x₀ := by
    intro o₁ ho₁ o₂ ho₂ o₃ ho₃
    have hpad₂ := hS₂_pad o₁ ho₁ o₂ ho₂
    have ho₃_eq := (Finset.mem_filter.mp ho₃).2
    let C₂ := kprCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x₀
    have hC₂ : C₂.Nonempty := ⟨x₀, self_mem_kprCluster₂ hZ₀ Δ o₁ o₂ hx₀⟩
    let C₂_fat := kprFatCluster₂ G₀ R k Z₀ hZ₀ Δ o₁ o₂ x₀
    have hC₂_sub_fat : C₂ ⊆ C₂_fat := kprCluster₂_subset_fatCluster₂ hZ₀ hΔ1 o₁ o₂ x₀
    have hpad_fat : ball ⊆ C₂_fat := hpad₂.trans hC₂_sub_fat
    have hfat_sub_Z₀ : C₂_fat ⊆ Z₀ := by
      have h1 : C₂_fat ⊆ kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x₀ := by
        dsimp only [C₂_fat, kprFatCluster₂]; simp only [hx₀, ↓reduceDIte]
        exact (compIn_subset _ _ _).trans (@Finset.filter_subset _ _ (Classical.decPred _) _)
      exact h1.trans (kprCluster₁_subset hZ₀ Δ o₁ x₀)
    have hr₃_fat : canonRoot C₂ hC₂ ∈ C₂_fat := hC₂_sub_fat (canonRoot_mem C₂ hC₂)
    have hfat_conn : ((activeHostGraph G₀ R).induce (C₂_fat : Set V₀)).Connected := by
      let C₁ := kprCluster₁ G₀ R k Z₀ hZ₀ Δ o₁ x₀
      have hC₁ : C₁.Nonempty := ⟨x₀, self_mem_kprCluster₁ hZ₀ Δ o₁ hx₀⟩
      have hC₂f_eq : C₂_fat = compIn (activeHostGraph G₀ R) (kprFatSlab₂ G₀ R k C₁ hC₁ Δ o₂
          ((coverDist G₀ R k C₁ (canonRoot C₁ hC₁) x₀ + o₂.1) / (2 * Δ))) x₀ := by
        dsimp only [C₂_fat, kprFatCluster₂]; simp only [hx₀, ↓reduceDIte]; rfl
      rw [hC₂f_eq]
      have hx_s2 : x₀ ∈ kprSlab₂ G₀ R k C₁ hC₁ Δ o₂
          ((coverDist G₀ R k C₁ (canonRoot C₁ hC₁) x₀ + o₂.1) / (2 * Δ)) := by
        dsimp only [kprSlab₂]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨self_mem_kprCluster₁ hZ₀ Δ o₁ hx₀, rfl⟩
      exact connected_induce_compIn (kprSlab₂_subset_fatSlab₂ hC₁ hΔ1 o₂ _ hx_s2)
    have hx₀_fat : x₀ ∈ C₂_fat := hpad_fat hx₀_ball
    dsimp only [kprCluster₃]; simp only [hx₀, ↓reduceDIte]
    refine subset_compIn_of_connected (fun z hz ↦ ?_) hball_conn hx₀_ball
    have hzC₂ : z ∈ C₂ := hpad₂ hz
    have hz_fat : z ∈ C₂_fat := hpad_fat hz
    have hxz : coverDist G₀ R k C₂_fat x₀ z ≤ ρ :=
      coverDist_le_of_ball_subset hfat_sub_Z₀ hZ₀_conn hx₀ hpad_fat hz
    have hlo : a₃_fn o₁ o₂ ≤ coverDist G₀ R k C₂_fat (canonRoot C₂ hC₂) z + ρ := by
      have ht := coverDist_triangle (k := k) hr₃_fat hz_fat hx₀_fat
        (hfat_conn.preconnected _ _) (hfat_conn.preconnected _ _)
      rw [coverDist_symm (x := z) (y := x₀)] at ht
      change coverDist G₀ R k C₂_fat (canonRoot C₂ hC₂) x₀ ≤ _
      omega
    have hhi : coverDist G₀ R k C₂_fat (canonRoot C₂ hC₂) z ≤ a₃_fn o₁ o₂ + ρ := by
      have ht := coverDist_triangle (k := k) hr₃_fat hx₀_fat hz_fat
        (hfat_conn.preconnected _ _) (hfat_conn.preconnected _ _)
      change _ ≤ coverDist G₀ R k C₂_fat (canonRoot C₂ hC₂) x₀ + ρ
      omega
    dsimp only [kprSlab₃]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨hzC₂, div_eq_of_spread_le ho₃_eq hlo hhi⟩
  let fiber₂ : Fin Δ → Fin (2 * Δ) → Finset (kprOmega Δ) :=
    fun o₁ o₂ ↦ (S₃ o₁ o₂).map (prodMk₃Emb o₁ o₂)
  let fiber₁ : Fin Δ → Finset (kprOmega Δ) := fun o₁ ↦ (S₂ o₁).biUnion (fiber₂ o₁)
  let G₃ : Finset (kprOmega Δ) := S₁.biUnion fiber₁
  have hG₃_sub : G₃ ⊆ @Finset.filter (kprOmega Δ)
      (fun ω ↦ ball ⊆ kprCluster₃ G₀ R k Z₀ hZ₀ Δ ω.1 ω.2.1 ω.2.2 x₀)
      (Classical.decPred _) Finset.univ := by
    intro ω hω
    rcases Finset.mem_biUnion.mp hω with ⟨o₁, ho₁, hω₂⟩
    rcases Finset.mem_biUnion.mp hω₂ with ⟨o₂, ho₂, hω₃⟩
    rcases Finset.mem_map.mp hω₃ with ⟨o₃, ho₃, rfl⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨Finset.mem_univ _, hS₃_pad o₁ ho₁ o₂ ho₂ o₃ ho₃⟩
  have hG₃_card : 8352000 * Emax ^ 3 ≤ #G₃ := by
    have hdisj₁ : (S₁ : Set (Fin Δ)).PairwiseDisjoint fiber₁ := by
      intro a _ b _ hab
      change Disjoint (fiber₁ a) (fiber₁ b)
      rw [Finset.disjoint_left]
      intro ω hωa hωb
      rcases Finset.mem_biUnion.mp hωa with ⟨_, _, ha'⟩
      rcases Finset.mem_biUnion.mp hωb with ⟨_, _, hb'⟩
      rcases Finset.mem_map.mp ha' with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hb' with ⟨_, _, heq⟩
      exact hab (Prod.mk.inj heq).1.symm
    have hinner : ∀ o₁ ∈ S₁, 104400 * Emax ^ 2 ≤ #(fiber₁ o₁) := by
      intro o₁ _
      have hdisj₂ : (S₂ o₁ : Set (Fin (2 * Δ))).PairwiseDisjoint (fiber₂ o₁) := by
        intro a _ b _ hab
        change Disjoint (fiber₂ o₁ a) (fiber₂ o₁ b)
        rw [Finset.disjoint_left]
        intro ω ha' hb'
        rcases Finset.mem_map.mp ha' with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hb' with ⟨_, _, heq⟩
        exact hab (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      dsimp only [fiber₁]
      rw [Finset.card_biUnion hdisj₂]
      calc 104400 * Emax ^ 2
          = (180 * Emax) * (580 * Emax) := by ring
        _ ≤ #(S₂ o₁) * (580 * Emax) := Nat.mul_le_mul_right _ (hS₂_card o₁)
        _ = ∑ _o₂ ∈ S₂ o₁, 580 * Emax := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ o₂ ∈ S₂ o₁, #(fiber₂ o₁ o₂) := Finset.sum_le_sum fun o₂ _ ↦ by
            rw [Finset.card_map]; exact hS₃_card o₁ o₂
    dsimp only [G₃]
    rw [Finset.card_biUnion hdisj₁]
    calc 8352000 * Emax ^ 3
        = (80 * Emax) * (104400 * Emax ^ 2) := by ring
      _ ≤ #S₁ * (104400 * Emax ^ 2) := Nat.mul_le_mul_right _ hS₁_card
      _ = ∑ _o₁ ∈ S₁, 104400 * Emax ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ o₁ ∈ S₁, #(fiber₁ o₁) := Finset.sum_le_sum hinner
  have hcard_omega : Fintype.card (kprOmega Δ) = 12000000 * Emax ^ 3 := by
    simp only [kprOmega, Fintype.card_prod, Fintype.card_fin, Δ]
    ring
  have hle_good := Finset.card_le_card hG₃_sub
  dsimp only [ball, Δ, ρ] at hle_good hcard_omega
  rw [hcard_omega]
  omega

end HostKPR


end Papers.arxiv_2403_04905

end
