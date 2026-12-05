module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hualin Miao, Xiaoyong Xi, Xiaodong Jia,
   Qingguo Li, Dongsheng Zhao, "Products of two sober dcpo's need not be sober",
   arXiv:2408.08587, https://arxiv.org/abs/2408.08587. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_08587/README.md.
-/

public import Papers.arxiv_2408_08587.DcpoConstructions

import Mathlib.Data.Set.Finite.Lattice

/-!
# Products of Sober DCPOs: Sobriety of `Σ P₁` and `Σ P₂`

This module formalizes `Lemma \ref{P1}` and `Lemma \ref{P2}` of Section 4 of `arXiv:2408.08587`
("Products of two sober dcpo's need not be sober", Hualin Miao, Xiaoyong Xi, Xiaodong Jia,
Qingguo Li, and Dongsheng Zhao, `CC0 1.0`), proving that the Scott topological spaces
`Topology.WithScott DcpoP1` ($\Sigma P_1$) and `Topology.WithScott DcpoP2` ($\Sigma P_2$) are
sober (`QuasiSober` and `T0Space`).

The common base-poset layer analysis (Claims 1 and 2 of `Lemma \ref{P1}`, reused at the start of
`Lemma \ref{P2}`) is factored through `PosetB`-embeddings `emb : PosetB → P` satisfying
`BaseIrreducibleCtx emb A`, avoiding duplication across `DcpoP1` and `DcpoP2`.

## Main declarations

- `infinite_strict_upper_in_set`, `same_layer_lt_top_spec`,
  `exists_two_ne_fst_of_infinite_same_layer`
- `quasiSober_withScott_dcpoP1`, `soberSpace_withScott_dcpoP1`
- `quasiSober_withScott_dcpoP2`, `soberSpace_withScott_dcpoP2`

## Source correspondence

- `products_of_sober_dcpos.tex` (`arXiv:2408.08587`, Section 4):
  - `Lemma \ref{P1}` (L337–L454): `quasiSober_withScott_dcpoP1`, `soberSpace_withScott_dcpoP1`
  - `Lemma \ref{P2}` (L457–L505): `quasiSober_withScott_dcpoP2`, `soberSpace_withScott_dcpoP2`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_08587

open Set TopologicalSpace Topology

/-! ### 1. Generic Base-Layer Engine for `PosetB` Inside a DCPO -/

section BaseLayerEngine

/-- If a non-trivial directed subset `DB ⊆ PosetB` with least upper bound `⟨m₀, n₀, top⟩` lies
inside `⋃ q ∈ S, Iic q` where every `q ∈ S` has `q.trd = top` and `⟨m₀, n₀, top⟩ ∉ S`, then there
are infinitely many distinct `q ∈ S` strictly above elements of `DB`. -/
theorem infinite_strict_upper_in_set {DB S : Set PosetB}
    (hDBne : DB.Nonempty) (hDBdir : DirectedOn (· ≤ ·) DB)
    (hDBnomax : ∀ u ∈ DB, ∃ v ∈ DB, u < v)
    (htopS : ∀ q ∈ S, q.trd = PosetL.top)
    (hsub : DB ⊆ ⋃ q ∈ S, Iic q)
    {m₀ n₀ : ℕ} (hlub : IsLUB DB ⟨m₀, n₀, PosetL.top⟩)
    (hnot_in : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ∉ S) :
    {q ∈ S | ∃ u ∈ DB, u < q}.Infinite := by
  let S' : Set PosetB := {q ∈ S | ∃ u ∈ DB, u < q}
  intro hfin
  have hDB_sub : DB ⊆ ⋃ q ∈ S', Iic q := by
    intro u hu
    have huS := hsub hu
    simp only [mem_iUnion, mem_Iic, exists_prop] at huS ⊢
    obtain ⟨q, hqS, huq⟩ := huS
    have hlt : u < q := by
      refine lt_of_le_of_ne huq ?_
      rintro rfl
      obtain ⟨v, _, huv⟩ := hDBnomax u hu
      exact PosetB.not_strictRel_of_top_left (htopS u hqS) huv
    exact ⟨q, ⟨hqS, u, hu, hlt⟩, huq⟩
  have hcl : IsClosed (WithScott.toScott '' (⋃ q ∈ S', Iic q) : Set (WithScott PosetB)) :=
    isClosed_withScott_bUnion_Iic_of_finite hfin
  have hmem := (isClosed_withScott_iff_no_max.mp hcl).2 hDBne hDBdir hDBnomax hDB_sub hlub
  simp only [mem_iUnion, mem_Iic, exists_prop] at hmem
  obtain ⟨q, ⟨hqS, _⟩, hle⟩ := hmem
  have heq : q = ⟨m₀, n₀, PosetL.top⟩ := by
    rcases hle with rfl | hstr
    · rfl
    · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
  exact hnot_in (heq ▸ hqS)

/-- Same-layer strict bounds above a single fiber `(m₀, n₀, p₀)` of `PosetB`. -/
theorem same_layer_lt_top_spec {m₀ m' n₀ : ℕ} {p₀ : OrderedNatPair} {x : PosetM}
    (hm : m₀ ≠ m')
    (hlt : (⟨m₀, n₀, PosetL.embed p₀ x⟩ : PosetB) < ⟨m', n₀, PosetL.top⟩) :
    ∃ (s : PosetWord) (k y : ℕ), x = PosetM.nat k ∧ m₀ = fWord p₀ s ∧
      m' = fWord p₀ (s.snoc y) ∧ k ≤ y := by
  have hrel4 := PosetB.rel4_or_comp_of_lt_same_snd_ne_fst hm hlt
  obtain ⟨p, s, k, y, hm₀, _, hm', hx, hky⟩ := PosetB.rel4_or_comp_spec hrel4
  cases hx
  exact ⟨s, k, y, rfl, hm₀, hm', hky⟩

/-- If `S ⊆ PosetB` has `q.trd = top` and `q.snd = n` for all `q ∈ S` and `S` is infinite, then
there exist `q₁, q₂ ∈ S` with `q₁.fst ≠ q₂.fst`. -/
theorem exists_two_ne_fst_of_infinite_same_layer {S : Set PosetB} {n : ℕ}
    (hinf : S.Infinite) (htop : ∀ q ∈ S, q.trd = PosetL.top)
    (hsnd : ∀ q ∈ S, q.snd = n) :
    ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁.fst ≠ q₂.fst := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := hinf.nontrivial
  refine ⟨q₁, hq₁, q₂, hq₂, fun hfst ↦ hne ?_⟩
  exact PosetB.ext hfst ((hsnd q₁ hq₁).trans (hsnd q₂ hq₂).symm)
    ((htop q₁ hq₁).trans (htop q₂ hq₂).symm)

/-- Lower layer union `↓ (⋃_{k < n} L_k)` with respect to an order embedding `emb : PosetB → P`. -/
private def lowerLayers {P : Type*} [PartialOrder P] (emb : PosetB → P) (n : ℕ) : Set P :=
  {y : P | ∃ m k : ℕ, k < n ∧ y ≤ emb ⟨m, k, PosetL.top⟩}

private lemma isLowerSet_lowerLayers {P : Type*} [PartialOrder P] (emb : PosetB → P) (n : ℕ) :
    IsLowerSet (lowerLayers emb n) := by
  rintro x y hxy ⟨m, k, hk, hxk⟩
  exact ⟨m, k, hk, hxy.trans hxk⟩

/-- Branch cone `A_{p, w}` in layer `n` with respect to `emb : PosetB → P`. -/
private def branchCone {P : Type*} [PartialOrder P] (emb : PosetB → P) (A : Set P)
    (p : OrderedNatPair) (w : PosetWord) (n : ℕ) : Set P :=
  (⋃ s ∈ {s : PosetWord | w ≤ s ∧ Maximal (· ∈ A) (emb ⟨fWord p s, n, PosetL.top⟩)},
    Iic (emb ⟨fWord p s, n, PosetL.top⟩)) ∪ (A ∩ lowerLayers emb n)

/-- Hypothesis bundle carried inside proofs for an irreducible Scott-closed set `A ⊆ P` whose
non-trivial directed subsets all live in an order-embedded copy `emb : PosetB → P` and converge to
maximal elements `emb ⟨m₀, n₀, top⟩`. -/
private structure BaseIrreducibleCtx {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    (emb : PosetB → P) (A : Set P) : Prop where
  emb_inj : Function.Injective emb
  emb_le_iff : ∀ {b₁ b₂ : PosetB}, emb b₁ ≤ emb b₂ ↔ b₁ ≤ b₂
  irr : IsIrreducible (WithScott.toScott '' A : Set (WithScott P))
  closed : IsClosed (WithScott.toScott '' A : Set (WithScott P))
  not_pt : ∀ p : P, A ≠ Iic p
  dir_base : ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → (∀ u ∈ D, ∃ v ∈ D, u < v) →
    D ⊆ A → ∃ (DB : Set PosetB) (m₀ n₀ : ℕ) (p₀ : OrderedNatPair),
      DB.Nonempty ∧ DirectedOn (· ≤ ·) DB ∧ (∀ u ∈ DB, ∃ v ∈ DB, u < v) ∧
      D = emb '' DB ∧
      (∀ u ∈ DB, ∃ x : PosetM, u = ⟨m₀, n₀, PosetL.embed p₀ x⟩) ∧
      IsLUB DB ⟨m₀, n₀, PosetL.top⟩ ∧
      IsLUB D (emb ⟨m₀, n₀, PosetL.top⟩) ∧
      emb ⟨m₀, n₀, PosetL.top⟩ ∈ A ∧
      Maximal (· ∈ A) (emb ⟨m₀, n₀, PosetL.top⟩)

private lemma isClosed_inter_lowerLayers {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {emb : PosetB → P} {A : Set P} (ctx : BaseIrreducibleCtx emb A) (n : ℕ) :
    IsClosed (WithScott.toScott '' (A ∩ lowerLayers emb n) : Set (WithScott P)) := by
  obtain ⟨hAlow, _⟩ := isClosed_withScott_iff_no_max.mp ctx.closed
  refine isClosed_withScott_iff_no_max.mpr ⟨hAlow.inter (isLowerSet_lowerLayers emb n), ?_⟩
  intro D hne hdir hnomax hD z hz
  obtain ⟨DB, m₀, n₀, p₀, hDBne, _, _, hDeq, hfib, _, hlubD, hzA, _⟩ :=
    ctx.dir_base hne hdir hnomax (hD.trans inter_subset_left)
  have hzeq : z = emb ⟨m₀, n₀, PosetL.top⟩ := hz.unique hlubD
  subst hzeq
  obtain ⟨b₀, hb₀DB⟩ := hDBne
  obtain ⟨x₀, rfl⟩ := hfib b₀ hb₀DB
  have hb₀D : emb ⟨m₀, n₀, PosetL.embed p₀ x₀⟩ ∈ D := by rw [hDeq]; exact ⟨_, hb₀DB, rfl⟩
  obtain ⟨_, m, k, hk, hle⟩ := hD hb₀D
  have hn₀k : n₀ ≤ k := (PosetB.snd_le_and_le_succ_of_le (ctx.emb_le_iff.mp hle)).1
  exact ⟨hzA, m₀, n₀, lt_of_le_of_lt hn₀k hk, le_rfl⟩

private lemma isClosed_branchCone {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {emb : PosetB → P} {A : Set P} (ctx : BaseIrreducibleCtx emb A)
    (p₁ : OrderedNatPair) (s₀ : PosetWord) (z₁ n : ℕ) :
    IsClosed (WithScott.toScott '' branchCone emb A p₁ (s₀.snoc z₁) n : Set (WithScott P)) := by
  let S : Set PosetB :=
    {q : PosetB | ∃ s : PosetWord, s₀.snoc z₁ ≤ s ∧
      Maximal (· ∈ A) (emb ⟨fWord p₁ s, n, PosetL.top⟩) ∧ q = ⟨fWord p₁ s, n, PosetL.top⟩}
  let C₁ : Set P := ⋃ q ∈ S, Iic (emb q)
  let C₂ : Set P := A ∩ lowerLayers emb n
  have hCone_eq : branchCone emb A p₁ (s₀.snoc z₁) n = C₁ ∪ C₂ := by
    ext x
    simp only [branchCone, C₁, C₂, S, mem_union, mem_iUnion, mem_ofPred_eq, mem_Iic, exists_prop]
    exact ⟨fun h ↦ h.elim (fun ⟨s, ⟨hws, hm⟩, hle⟩ ↦ Or.inl ⟨_, ⟨s, hws, hm, rfl⟩, hle⟩) Or.inr,
      fun h ↦ h.elim (fun ⟨_, ⟨s, hws, hm, rfl⟩, hle⟩ ↦ Or.inl ⟨s, ⟨hws, hm⟩, hle⟩) Or.inr⟩
  rw [hCone_eq]
  obtain ⟨hAlow, _⟩ := isClosed_withScott_iff_no_max.mp ctx.closed
  have hlow1 : IsLowerSet C₁ := fun _ _ hab ha ↦ by
    simp only [C₁, mem_iUnion, mem_Iic, exists_prop] at ha ⊢
    obtain ⟨q, hq, haq⟩ := ha; exact ⟨q, hq, hab.trans haq⟩
  refine isClosed_withScott_iff_no_max.mpr
    ⟨hlow1.union (hAlow.inter (isLowerSet_lowerLayers emb n)), ?_⟩
  intro D hne hdir hnomax hD z hz
  rcases directed_no_max_cofinal_split hne hdir hnomax hD with
    ⟨D', hD'sub, hD'ne, hD'dir, hD'nomax, hD'lub⟩ |
    ⟨D', hD'sub, hD'ne, hD'dir, hD'nomax, hD'lub⟩
  · have hC₁subA : C₁ ⊆ A := by
      intro y hy
      simp only [C₁, S, mem_iUnion, mem_Iic, exists_prop] at hy
      obtain ⟨_, ⟨_, _, hmax, rfl⟩, hle⟩ := hy
      exact hAlow hle hmax.prop
    obtain ⟨DB, m₀, n₀, p₀, hDBne, hDBdir, hDBnomax, hD'eq, hfib, hlubB, hlubD', hzA, hzmax⟩ :=
      ctx.dir_base hD'ne hD'dir hD'nomax ((hD'sub.trans inter_subset_right).trans hC₁subA)
    have hzeq : z = emb ⟨m₀, n₀, PosetL.top⟩ := (hD'lub hz).unique hlubD'
    subst hzeq
    have hDBsub : DB ⊆ ⋃ q ∈ S, Iic q := by
      intro u hu
      have huD' : emb u ∈ D' := by rw [hD'eq]; exact ⟨u, hu, rfl⟩
      have huC₁ : emb u ∈ C₁ := (hD'sub huD').2
      simpa only [C₁, mem_iUnion, mem_Iic, ctx.emb_le_iff, exists_prop] using huC₁
    obtain ⟨b₀, hb₀DB⟩ := hDBne
    obtain ⟨x₀, hbx₀⟩ := hfib b₀ hb₀DB
    have hb₀S := hDBsub hb₀DB
    simp only [mem_iUnion, mem_Iic, exists_prop] at hb₀S
    obtain ⟨_, ⟨_, _, _, rfl⟩, hb₀q₀⟩ := hb₀S
    have hn₀le : n₀ ≤ n := by
      have := (PosetB.snd_le_and_le_succ_of_le hb₀q₀).1
      rwa [hbx₀] at this
    rcases lt_or_eq_of_le hn₀le with hn₀lt | hn₀eq
    · exact Or.inr ⟨hzA, m₀, n₀, hn₀lt, le_rfl⟩
    · subst hn₀eq
      by_cases hinS : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ∈ S
      · exact Or.inl (mem_biUnion hinS (mem_Iic.mpr le_rfl))
      · have htopS : ∀ q ∈ S, q.trd = PosetL.top := by rintro _ ⟨_, _, _, rfl⟩; rfl
        have hinf :=
          infinite_strict_upper_in_set ⟨b₀, hb₀DB⟩ hDBdir hDBnomax htopS hDBsub hlubB hinS
        obtain ⟨q₁, ⟨hq₁S, u₁, hu₁DB, hu₁lt⟩, q₂, ⟨hq₂S, u₂, hu₂DB, hu₂lt⟩, hqne⟩ :=
          exists_two_ne_fst_of_infinite_same_layer (n := n₀) hinf
            (fun q hq ↦ htopS q hq.1) (by rintro _ ⟨⟨_, _, _, rfl⟩, _⟩; rfl)
        obtain ⟨x₁, rfl⟩ := hfib u₁ hu₁DB
        obtain ⟨x₂, rfl⟩ := hfib u₂ hu₂DB
        obtain ⟨w₁, hw₁le, hw₁Max, rfl⟩ := hq₁S
        obtain ⟨w₂, hw₂le, hw₂Max, rfl⟩ := hq₂S
        have hm₀ne₁ : m₀ ≠ fWord p₁ w₁ :=
          fun h ↦ hinS ⟨w₁, hw₁le, hw₁Max, PosetB.ext h rfl rfl⟩
        have hm₀ne₂ : m₀ ≠ fWord p₁ w₂ :=
          fun h ↦ hinS ⟨w₂, hw₂le, hw₂Max, PosetB.ext h rfl rfl⟩
        obtain ⟨s₁, _, b₁, _, hm₀_1, hmw₁, _⟩ := same_layer_lt_top_spec hm₀ne₁ hu₁lt
        obtain ⟨s₂, _, b₂, _, hm₀_2, hmw₂, _⟩ := same_layer_lt_top_spec hm₀ne₂ hu₂lt
        have hs₁₂ : s₁ = s₂ := fWord_injective p₀ (hm₀_1.symm.trans hm₀_2)
        subst hs₁₂
        obtain ⟨hp₀₁, hw₁eq⟩ := fWord_eq_iff.mp hmw₁.symm
        obtain ⟨_, hw₂eq⟩ := fWord_eq_iff.mp hmw₂.symm
        subst hp₀₁
        have hbne : b₁ ≠ b₂ := by
          intro hbeq; apply hqne; dsimp; rw [← hw₁eq, ← hw₂eq, hbeq]
        have hc₁ : s₀.snoc z₁ ≤ s₁ := by
          rcases PosetWord.le_snoc_iff.mp (hw₁eq ▸ hw₁le) with heq1 | hle1
          · rcases PosetWord.le_snoc_iff.mp (hw₂eq ▸ hw₂le) with heq2 | hle2
            · exact False.elim (hbne (PosetWord.snoc_inj (heq1.symm.trans heq2)).2)
            · exact hle2
          · exact hle1
        have hinS' : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ∈ S :=
          ⟨s₁, hc₁, hm₀_1 ▸ hzmax, PosetB.ext hm₀_1 rfl rfl⟩
        exact Or.inl (mem_biUnion hinS' (mem_Iic.mpr le_rfl))
  · have hcl₂ := isClosed_inter_lowerLayers ctx n
    exact Or.inr ((isClosed_withScott_iff_no_max.mp hcl₂).2 hD'ne hD'dir hD'nomax
      (hD'sub.trans inter_subset_right) (hD'lub hz))

private lemma isClosed_complementCone {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {emb : PosetB → P} {A : Set P} {n : ℕ} (ctx : BaseIrreducibleCtx emb A)
    (hmax_layer : ∀ x : P, Maximal (· ∈ A) x →
      ∃ m k : ℕ, k ≤ n ∧ x = emb ⟨m, k, PosetL.top⟩)
    (p₁ : OrderedNatPair) (s₀ : PosetWord) (z₁ z₂ : ℕ) :
    let K₁ := branchCone emb A p₁ (s₀.snoc z₁) n
    let K₂ := branchCone emb A p₁ (s₀.snoc z₂) n
    let R := (⋃ m ∈ {m : P | Maximal (· ∈ A) m} \ (K₁ ∪ K₂), Iic m) ∪ (A ∩ lowerLayers emb n)
    IsClosed (WithScott.toScott '' R : Set (WithScott P)) := by
  intro K₁ K₂ R
  let S : Set PosetB := {q : PosetB | Maximal (· ∈ A) (emb q) ∧ emb q ∉ K₁ ∪ K₂}
  have htopS : ∀ q ∈ S, q.trd = PosetL.top := by
    intro q hq
    obtain ⟨m, k, _, heq⟩ := hmax_layer _ hq.1
    exact congrArg PosetB.trd (ctx.emb_inj heq)
  have hsndS : ∀ q ∈ S, q.snd ≤ n := by
    intro q hq
    obtain ⟨m, k, hk, heq⟩ := hmax_layer _ hq.1
    have : q.snd = k := congrArg PosetB.snd (ctx.emb_inj heq)
    omega
  have hReq : R = (⋃ q ∈ S, Iic (emb q)) ∪ (A ∩ lowerLayers emb n) := by
    ext x
    simp only [R, S, mem_union, mem_iUnion, mem_sdiff, mem_ofPred_eq, mem_Iic, exists_prop]
    constructor
    · rintro (⟨y, ⟨hyMax, hyNot⟩, hxy⟩ | hx2)
      · obtain ⟨m, k, _, rfl⟩ := hmax_layer y hyMax
        exact Or.inl ⟨⟨m, k, PosetL.top⟩, ⟨hyMax, hyNot⟩, hxy⟩
      · exact Or.inr hx2
    · rintro (⟨q, ⟨hqMax, hqNot⟩, hxq⟩ | hx2)
      · exact Or.inl ⟨emb q, ⟨hqMax, hqNot⟩, hxq⟩
      · exact Or.inr hx2
  rw [hReq]
  obtain ⟨hAlow, _⟩ := isClosed_withScott_iff_no_max.mp ctx.closed
  have hlowS : IsLowerSet (⋃ q ∈ S, Iic (emb q)) := fun _ _ hab ha ↦ by
    simp only [mem_iUnion, mem_Iic, exists_prop] at ha ⊢
    obtain ⟨q, hq, haq⟩ := ha; exact ⟨q, hq, hab.trans haq⟩
  refine isClosed_withScott_iff_no_max.mpr
    ⟨hlowS.union (hAlow.inter (isLowerSet_lowerLayers emb n)), ?_⟩
  intro D hne hdir hnomax hD z hz
  rcases directed_no_max_cofinal_split hne hdir hnomax hD with
    ⟨D', hD'sub, hD'ne, hD'dir, hD'nomax, hD'lub⟩ |
    ⟨D', hD'sub, hD'ne, hD'dir, hD'nomax, hD'lub⟩
  · have hSsubA : (⋃ q ∈ S, Iic (emb q)) ⊆ A := by
      intro y hy
      simp only [mem_iUnion, mem_Iic, exists_prop] at hy
      obtain ⟨q, hq, hyq⟩ := hy
      exact hAlow hyq hq.1.prop
    obtain ⟨DB, m₀, n₀, p₀, hDBne, hDBdir, hDBnomax, hD'eq, hfib, hlubB, hlubD', hzA, hzmax⟩ :=
      ctx.dir_base hD'ne hD'dir hD'nomax ((hD'sub.trans inter_subset_right).trans hSsubA)
    have hzeq : z = emb ⟨m₀, n₀, PosetL.top⟩ := (hD'lub hz).unique hlubD'
    subst hzeq
    obtain ⟨_, k_z, hk_z, hz_eq⟩ := hmax_layer _ hzmax
    have hn₀_eq_kz : n₀ = k_z := congrArg PosetB.snd (ctx.emb_inj hz_eq)
    subst hn₀_eq_kz
    rcases lt_or_eq_of_le hk_z with hn₀lt | hn₀eq
    · exact Or.inr ⟨hzA, m₀, n₀, hn₀lt, le_rfl⟩
    · subst hn₀eq
      by_cases hzNot : emb ⟨m₀, n₀, PosetL.top⟩ ∉ K₁ ∪ K₂
      · exact Or.inl (mem_biUnion ⟨hzmax, hzNot⟩ (mem_Iic.mpr le_rfl))
      · exfalso
        push Not at hzNot
        have hinS_neg : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ∉ S := fun h ↦ h.2 hzNot
        have hDBsub : DB ⊆ ⋃ q ∈ S, Iic q := by
          intro u hu
          have huD' : emb u ∈ D' := by rw [hD'eq]; exact ⟨u, hu, rfl⟩
          have hu' := (hD'sub huD').2
          simpa only [mem_iUnion, mem_Iic, ctx.emb_le_iff, exists_prop] using hu'
        have hinf := infinite_strict_upper_in_set hDBne hDBdir hDBnomax htopS hDBsub hlubB hinS_neg
        obtain ⟨q₁, ⟨hq₁S, u₁, hu₁DB, hu₁lt⟩⟩ := hinf.nonempty
        obtain ⟨x₁, rfl⟩ := hfib u₁ hu₁DB
        have hq₁snd : q₁.snd = n₀ :=
          le_antisymm (hsndS q₁ hq₁S) (PosetB.snd_le_and_le_succ_of_le hu₁lt.le).1
        have hq₁eq : q₁ = ⟨q₁.fst, n₀, PosetL.top⟩ := PosetB.ext rfl hq₁snd (htopS q₁ hq₁S)
        rw [hq₁eq] at hu₁lt hq₁S
        have hm₀ne : m₀ ≠ q₁.fst := fun hm ↦ hinS_neg (hm ▸ hq₁S)
        obtain ⟨s₁, _, b₁, _, hm₀_eq, hqf_eq, _⟩ := same_layer_lt_top_spec hm₀ne hu₁lt
        have check_cone : ∀ z_i : ℕ, emb ⟨m₀, n₀, PosetL.top⟩ ∈
            branchCone emb A p₁ (s₀.snoc z_i) n₀ →
            emb ⟨q₁.fst, n₀, PosetL.top⟩ ∈ branchCone emb A p₁ (s₀.snoc z_i) n₀ := by
          intro z_i hmem
          rcases hmem with hbranch | ⟨_, m', k', hk', hle'⟩
          · simp only [mem_iUnion, mem_ofPred_eq, mem_Iic, exists_prop] at hbranch
            obtain ⟨s, ⟨hws, _⟩, hle⟩ := hbranch
            have hble := ctx.emb_le_iff.mp hle
            have hm_eq : m₀ = fWord p₁ s := by
              rcases hble with h_eq | hstr
              · exact congrArg PosetB.fst h_eq
              · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
            obtain ⟨hp, hseq⟩ := fWord_eq_iff.mp (hm₀_eq.symm.trans hm_eq)
            subst hp hseq
            have hle_snoc : s₀.snoc z_i ≤ s₁.snoc b₁ := hws.trans (PosetWord.lt_snoc s₁ b₁).le
            exact Or.inl (mem_biUnion ⟨hle_snoc, hqf_eq ▸ hq₁S.1⟩ (mem_Iic.mpr (hqf_eq ▸ le_rfl)))
          · have hble := ctx.emb_le_iff.mp hle'
            have hn_eq : n₀ = k' := by
              rcases hble with h_eq | hstr
              · exact congrArg PosetB.snd h_eq
              · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
            omega
        rcases hzNot with hK₁ | hK₂
        · exact hq₁S.2 (Or.inl (check_cone z₁ hK₁))
        · exact hq₁S.2 (Or.inr (check_cone z₂ hK₂))
  · have hcl₂ := isClosed_inter_lowerLayers ctx n
    exact Or.inr ((isClosed_withScott_iff_no_max.mp hcl₂).2 hD'ne hD'dir hD'nomax
      (hD'sub.trans inter_subset_right) (hD'lub hz))

/-- Shared core of `Lemma \ref{P1}` (Claims 1 & 2) and `Lemma \ref{P2}`: under `BaseIrreducibleCtx`,
every maximal element of `A` has the form `emb ⟨m, n, PosetL.top⟩`, every maximal element is the
supremum of a non-trivial directed subset in `↓ (max A \ {x})`, and the set of active layer indices
`F = {n | ∃ m, Maximal (· ∈ A) (emb ⟨m, n, top⟩)}` is infinite. -/
private lemma baseIrreducible_layers_infinite {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {emb : PosetB → P} {A : Set P}
    (ctx : BaseIrreducibleCtx emb A) :
    (∀ x : P, Maximal (· ∈ A) x → ∃ m n : ℕ, x = emb ⟨m, n, PosetL.top⟩) ∧
    (∀ x : P, Maximal (· ∈ A) x →
      ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ (∀ u ∈ D, ∃ v ∈ D, u < v) ∧
        D ⊆ (⋃ m ∈ {m : P | Maximal (· ∈ A) m} \ {x}, Iic m) ∧ IsLUB D x) ∧
    {n : ℕ | ∃ m : ℕ, Maximal (· ∈ A) (emb ⟨m, n, PosetL.top⟩)}.Infinite := by
  have hsup_max : ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      (∀ u ∈ D, ∃ v ∈ D, u < v) → D ⊆ A → ∀ ⦃z : P⦄, IsLUB D z → Maximal (· ∈ A) z := by
    intro D hne hdir hnomax hDA z hz
    obtain ⟨_, m₀, n₀, _, _, _, _, _, _, _, hlubD, _, hzmax⟩ :=
      ctx.dir_base hne hdir hnomax hDA
    exact (hz.unique hlubD) ▸ hzmax
  obtain ⟨hMinf, hClaim1⟩ :=
    maximal_infinite_and_sup_below_of_irreducible ctx.irr ctx.closed ctx.not_pt hsup_max
  have hM_base : ∀ x : P, Maximal (· ∈ A) x →
      ∃ m n : ℕ, x = emb ⟨m, n, PosetL.top⟩ := by
    intro x hxM
    obtain ⟨D, hne, hdir, hnomax, hDB₀, hzLUB⟩ := hClaim1 x hxM
    have hDA : D ⊆ A := by
      intro u hu
      have hu' := hDB₀ hu
      simp only [mem_iUnion, mem_sdiff, mem_ofPred_eq, mem_Iic, exists_prop] at hu'
      obtain ⟨m, ⟨hm, _⟩, hum⟩ := hu'
      exact (isClosed_withScott_iff_no_max.mp ctx.closed).1 hum hm.prop
    obtain ⟨_, m₀, n₀, _, _, _, _, _, _, _, hlubD, _, _⟩ :=
      ctx.dir_base hne hdir hnomax hDA
    exact ⟨m₀, n₀, hzLUB.unique hlubD⟩
  refine ⟨hM_base, hClaim1, ?_⟩
  let F : Set ℕ := {n : ℕ | ∃ m : ℕ, Maximal (· ∈ A) (emb ⟨m, n, PosetL.top⟩)}
  intro hFfin
  have hFne : F.Nonempty := by
    obtain ⟨x, hxM⟩ := hMinf.nonempty
    obtain ⟨m, n, rfl⟩ := hM_base x hxM
    exact ⟨n, m, hxM⟩
  classical
  let sF : Finset ℕ := hFfin.toFinset
  have hsFne : sF.Nonempty := by
    obtain ⟨n, hn⟩ := hFne
    exact ⟨n, hFfin.mem_toFinset.mpr hn⟩
  let nStar : ℕ := sF.max' hsFne
  have hnStar_mem : nStar ∈ F := hFfin.mem_toFinset.mp (Finset.max'_mem sF hsFne)
  have hnStar_ub : ∀ n ∈ F, n ≤ nStar :=
    fun n hn ↦ Finset.le_max' sF n (hFfin.mem_toFinset.mpr hn)
  have hmax_layer : ∀ x : P, Maximal (· ∈ A) x →
      ∃ m k : ℕ, k ≤ nStar ∧ x = emb ⟨m, k, PosetL.top⟩ := by
    intro x hxM
    obtain ⟨m, k, rfl⟩ := hM_base x hxM
    exact ⟨m, k, hnStar_ub k ⟨m, hxM⟩, rfl⟩
  obtain ⟨m₁, hm₁Max⟩ := hnStar_mem
  obtain ⟨D₁, hD₁ne, hD₁dir, hD₁nomax, hD₁sub, hD₁lub⟩ :=
    hClaim1 (emb ⟨m₁, nStar, PosetL.top⟩) hm₁Max
  have hD₁A : D₁ ⊆ A := by
    intro u hu
    have hu' := hD₁sub hu
    simp only [mem_iUnion, mem_sdiff, mem_ofPred_eq, mem_Iic, exists_prop] at hu'
    obtain ⟨m, ⟨hm, _⟩, hum⟩ := hu'
    exact (isClosed_withScott_iff_no_max.mp ctx.closed).1 hum hm.prop
  obtain ⟨DB₁, m₁', n₁', p₁, hDB₁ne, hDB₁dir, hDB₁nomax, hD₁eq, hfib₁, hlubB₁, hlubD₁, _, _⟩ :=
    ctx.dir_base hD₁ne hD₁dir hD₁nomax hD₁A
  have heq_m₁ : (⟨m₁', n₁', PosetL.top⟩ : PosetB) = ⟨m₁, nStar, PosetL.top⟩ :=
    ctx.emb_inj (hlubD₁.unique hD₁lub)
  have hm₁_eq : m₁ = m₁' := by cases heq_m₁; rfl
  have hn₁_eq : n₁' = nStar := by cases heq_m₁; rfl
  subst hm₁_eq hn₁_eq
  let S₁ : Set PosetB :=
    {q : PosetB | Maximal (· ∈ A) (emb q) ∧ q ≠ ⟨m₁, nStar, PosetL.top⟩ ∧ q.snd = nStar}
  have htopS₁ : ∀ q ∈ S₁, q.trd = PosetL.top := by
    intro q hq
    obtain ⟨_, _, _, heq⟩ := hmax_layer _ hq.1
    exact congrArg PosetB.trd (ctx.emb_inj heq)
  have hsndS₁ : ∀ q ∈ S₁, q.snd = nStar := fun _ hq ↦ hq.2.2
  have hDB₁_sub : DB₁ ⊆ ⋃ q ∈ S₁, Iic q := by
    intro u hu
    obtain ⟨x, rfl⟩ := hfib₁ u hu
    have huD₁ : emb ⟨m₁, nStar, PosetL.embed p₁ x⟩ ∈ D₁ := by rw [hD₁eq]; exact ⟨_, hu, rfl⟩
    have hu' := hD₁sub huD₁
    simp only [mem_iUnion, mem_sdiff, mem_singleton_iff, mem_ofPred_eq, mem_Iic,
      exists_prop] at hu' ⊢
    obtain ⟨y, ⟨hyMax, hyNe⟩, huy⟩ := hu'
    obtain ⟨m_y, k_y, hk_y, rfl⟩ := hmax_layer y hyMax
    have hn_le : nStar ≤ k_y := (PosetB.snd_le_and_le_succ_of_le (ctx.emb_le_iff.mp huy)).1
    have hk_eq : k_y = nStar := le_antisymm hk_y hn_le
    subst hk_eq
    exact ⟨⟨m_y, nStar, PosetL.top⟩,
      ⟨hyMax, fun h ↦ hyNe (congrArg emb h), rfl⟩, ctx.emb_le_iff.mp huy⟩
  have hinS₁_neg : (⟨m₁, nStar, PosetL.top⟩ : PosetB) ∉ S₁ := fun h ↦ h.2.1 rfl
  have hinf₁ :=
    infinite_strict_upper_in_set hDB₁ne hDB₁dir hDB₁nomax htopS₁ hDB₁_sub hlubB₁ hinS₁_neg
  obtain ⟨q₁, ⟨hq₁S₁, u₁, hu₁DB₁, hu₁lt⟩, q₂, ⟨hq₂S₁, u₂, hu₂DB₁, hu₂lt⟩, hqne⟩ :=
    exists_two_ne_fst_of_infinite_same_layer (n := nStar) hinf₁
      (fun q hq ↦ htopS₁ q hq.1) (fun q hq ↦ hsndS₁ q hq.1)
  obtain ⟨x₁, rfl⟩ := hfib₁ u₁ hu₁DB₁
  obtain ⟨x₂, rfl⟩ := hfib₁ u₂ hu₂DB₁
  have hq₁eq : q₁ = ⟨q₁.fst, nStar, PosetL.top⟩ :=
    PosetB.ext rfl (hsndS₁ q₁ hq₁S₁) (htopS₁ q₁ hq₁S₁)
  have hq₂eq : q₂ = ⟨q₂.fst, nStar, PosetL.top⟩ :=
    PosetB.ext rfl (hsndS₁ q₂ hq₂S₁) (htopS₁ q₂ hq₂S₁)
  rw [hq₁eq] at hu₁lt hq₁S₁
  rw [hq₂eq] at hu₂lt hq₂S₁
  have hm₁ne₁ : m₁ ≠ q₁.fst := fun h ↦ hq₁S₁.2.1 (PosetB.ext h.symm rfl rfl)
  have hm₁ne₂ : m₁ ≠ q₂.fst := fun h ↦ hq₂S₁.2.1 (PosetB.ext h.symm rfl rfl)
  obtain ⟨s₀, _, z₁, _, hm₁_s₀, hq₁f, _⟩ := same_layer_lt_top_spec hm₁ne₁ hu₁lt
  obtain ⟨s₀', _, z₂, _, hm₁_s₀', hq₂f, _⟩ := same_layer_lt_top_spec hm₁ne₂ hu₂lt
  have hs₀eq : s₀ = s₀' := fWord_injective p₁ (hm₁_s₀.symm.trans hm₁_s₀')
  subst hs₀eq
  have hz₁₂ne : z₁ ≠ z₂ := by intro hzeq; apply hqne; rw [hq₁f, hq₂f, hzeq]
  let K₁ := branchCone emb A p₁ (s₀.snoc z₁) nStar
  let K₂ := branchCone emb A p₁ (s₀.snoc z₂) nStar
  let R :=
    (⋃ m ∈ {m : P | Maximal (· ∈ A) m} \ (K₁ ∪ K₂), Iic m) ∪ (A ∩ lowerLayers emb nStar)
  have hK₁cl := isClosed_branchCone ctx p₁ s₀ z₁ nStar
  have hK₂cl := isClosed_branchCone ctx p₁ s₀ z₂ nStar
  have hRcl := isClosed_complementCone ctx hmax_layer p₁ s₀ z₁ z₂
  have hAeq : A = ⋃ m ∈ {m : P | Maximal (· ∈ A) m}, Iic m :=
    eq_bUnion_Iic_maximal_of_isClosed_withScott ctx.closed
  have hlowBranch : ∀ z_i : ℕ, IsLowerSet (branchCone emb A p₁ (s₀.snoc z_i) nStar) := by
    intro z_i c d hcd hc
    rcases hc with hc1 | hc2
    · simp only [mem_iUnion, mem_ofPred_eq, mem_Iic, exists_prop] at hc1
      obtain ⟨s, hs, hcs⟩ := hc1
      exact Or.inl (mem_biUnion hs (mem_Iic.mpr (hcd.trans hcs)))
    · exact Or.inr ⟨(isClosed_withScott_iff_no_max.mp ctx.closed).1 hcd hc2.1,
        isLowerSet_lowerLayers emb nStar hcd hc2.2⟩
  have hcov_sc : (WithScott.toScott '' A : Set (WithScott P)) ⊆
      ((WithScott.toScott '' K₁) ∪ (WithScott.toScott '' K₂)) ∪ (WithScott.toScott '' R) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hAeq] at ha
    simp only [mem_iUnion, mem_ofPred_eq, mem_Iic, exists_prop] at ha
    obtain ⟨m, hmMax, ham⟩ := ha
    by_cases hmK : m ∈ K₁ ∪ K₂
    · rcases hmK with hmK₁ | hmK₂
      · exact Or.inl (Or.inl ⟨a, hlowBranch z₁ ham hmK₁, rfl⟩)
      · exact Or.inl (Or.inr ⟨a, hlowBranch z₂ ham hmK₂, rfl⟩)
    · exact Or.inr ⟨a, Or.inl (mem_biUnion ⟨hmMax, hmK⟩ (mem_Iic.mpr ham)), rfl⟩
  have hq₁_in_A : emb ⟨fWord p₁ (s₀.snoc z₁), nStar, PosetL.top⟩ ∈ A := hq₁f ▸ hq₁S₁.1.prop
  have hq₂_in_A : emb ⟨fWord p₁ (s₀.snoc z₂), nStar, PosetL.top⟩ ∈ A := hq₂f ▸ hq₂S₁.1.prop
  have hq₁_in_K₁ : emb ⟨fWord p₁ (s₀.snoc z₁), nStar, PosetL.top⟩ ∈ K₁ :=
    Or.inl (mem_biUnion ⟨le_rfl, hq₁f ▸ hq₁S₁.1⟩ (mem_Iic.mpr le_rfl))
  have check_not_in_cone : ∀ {u v : ℕ}, u ≠ v →
      emb ⟨fWord p₁ (s₀.snoc u), nStar, PosetL.top⟩ ∉
        branchCone emb A p₁ (s₀.snoc v) nStar := by
    rintro u v huv (hbranch | ⟨_, m', k', hk', hle'⟩)
    · simp only [mem_iUnion, mem_ofPred_eq, mem_Iic, ctx.emb_le_iff, exists_prop] at hbranch
      obtain ⟨s, ⟨hvs, _⟩, hle⟩ := hbranch
      have hfeq : fWord p₁ (s₀.snoc u) = fWord p₁ s := by
        rcases hle with heq | hstr
        · exact congrArg PosetB.fst heq
        · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      have hseq : s₀.snoc u = s := fWord_injective p₁ hfeq
      exact huv (PosetWord.snoc_le_snoc_iff.mp (hseq ▸ hvs)).symm
    · have hble := ctx.emb_le_iff.mp hle'
      have hn_eq : nStar = k' := by
        rcases hble with heq | hstr
        · exact congrArg PosetB.snd heq
        · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      omega
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp ctx.irr.2 _ _
      (hK₁cl.union hK₂cl) hRcl hcov_sc with hK₁₂ | hRsub
  · rcases isPreirreducible_iff_isClosed_union_isClosed.mp ctx.irr.2 _ _
        hK₁cl hK₂cl hK₁₂ with hsub1 | hsub2
    · obtain ⟨b, hbK₁, hbeq⟩ := hsub1 ⟨_, hq₂_in_A, rfl⟩
      have : b = _ := WithScott.toScott.injective hbeq
      exact check_not_in_cone hz₁₂ne.symm (this ▸ hbK₁)
    · obtain ⟨b, hbK₂, hbeq⟩ := hsub2 ⟨_, hq₁_in_A, rfl⟩
      have : b = _ := WithScott.toScott.injective hbeq
      exact check_not_in_cone hz₁₂ne (this ▸ hbK₂)
  · obtain ⟨b, hbR, hbeq⟩ := hRsub ⟨_, hq₁_in_A, rfl⟩
    have hb_eq : b = emb ⟨fWord p₁ (s₀.snoc z₁), nStar, PosetL.top⟩ :=
      WithScott.toScott.injective hbeq
    rw [hb_eq] at hbR
    rcases hbR with hmaxR | ⟨_, m', k', hk', hle'⟩
    · simp only [mem_iUnion, mem_sdiff, mem_ofPred_eq, mem_Iic, exists_prop] at hmaxR
      obtain ⟨y, ⟨hyMax, hyNot⟩, hle⟩ := hmaxR
      obtain ⟨m_y, k_y, _, rfl⟩ := hM_base y hyMax
      have hy_eq : emb ⟨fWord p₁ (s₀.snoc z₁), nStar, PosetL.top⟩ =
          emb ⟨m_y, k_y, PosetL.top⟩ := by
        rcases ctx.emb_le_iff.mp hle with h_eq | hstr
        · exact congrArg emb h_eq
        · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      exact hyNot (hy_eq ▸ Or.inl hq₁_in_K₁)
    · have hble := ctx.emb_le_iff.mp hle'
      have hn_eq : nStar = k' := by
        rcases hble with heq | hstr
        · exact congrArg PosetB.snd heq
        · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      omega

end BaseLayerEngine

/-! ### 2. Sobriety of `Σ P₁` -/

section SoberP1

private lemma dcpoP1_base_ctx {A : Set DcpoP1}
    (hAirr : IsIrreducible (WithScott.toScott '' A : Set (WithScott DcpoP1)))
    (hAcl : IsClosed (WithScott.toScott '' A : Set (WithScott DcpoP1)))
    (hnot_pt : ∀ p : DcpoP1, A ≠ Iic p) (htop : DcpoP1.top ∉ A) :
    BaseIrreducibleCtx DcpoP1.base A where
  emb_inj _ _ h := by cases h; rfl
  emb_le_iff := DcpoP1.base_le_base
  irr := hAirr
  closed := hAcl
  not_pt := hnot_pt
  dir_base := by
    obtain ⟨_, hAsup⟩ := isClosed_withScott_iff_no_max.mp hAcl
    intro D hne hdir hnomax hDA
    rcases DcpoP1.directed_no_max_classification hne hdir hnomax with
      ⟨_, _, _, _, hlubTop⟩ | ⟨DB, hDBne, hDBdir, hDBnomax, hDeq, m₀, n₀, hlubD⟩
    · exact False.elim (htop (hAsup hne hdir hnomax hDA hlubTop))
    · obtain ⟨m₁, n₁, p₀, hfib, _, _, hlubB⟩ :=
        PosetB.directed_no_max_classification hDBne hDBdir hDBnomax
      have hlubD' : IsLUB D (DcpoP1.base ⟨m₁, n₁, PosetL.top⟩) := by
        refine ⟨?_, ?_⟩
        · rw [hDeq]; rintro _ ⟨b, hb, rfl⟩; exact DcpoP1.base_le_base.mpr (hlubB.1 hb)
        · intro y hy
          cases y with
          | top => exact DcpoP1.le_top _
          | seq f n =>
            obtain ⟨b₀, hb₀⟩ := hDBne
            have hb₀D : DcpoP1.base b₀ ∈ D := by rw [hDeq]; exact ⟨b₀, hb₀, rfl⟩
            exact False.elim (DcpoP1.not_base_le_seq (hy hb₀D))
          | base b =>
            refine DcpoP1.base_le_base.mpr (hlubB.2 fun d hd ↦ ?_)
            have hdD : DcpoP1.base d ∈ D := by rw [hDeq]; exact ⟨d, hd, rfl⟩
            exact DcpoP1.base_le_base.mp (hy hdD)
      have heq := hlubD'.unique hlubD
      have hm_eq : m₁ = m₀ := by cases heq; rfl
      have hn_eq : n₁ = n₀ := by cases heq; rfl
      subst hm_eq hn_eq
      have hzA : DcpoP1.base ⟨m₁, n₁, PosetL.top⟩ ∈ A := hAsup hne hdir hnomax hDA hlubD
      have hzmax : Maximal (· ∈ A) (DcpoP1.base ⟨m₁, n₁, PosetL.top⟩) := by
        refine ⟨hzA, fun y hyA hzy ↦ ?_⟩
        cases y with
        | top => exact False.elim (htop hyA)
        | seq _ _ => exact False.elim (DcpoP1.not_base_le_seq hzy)
        | base b =>
          rcases DcpoP1.base_le_base.mp hzy with rfl | hstr
          · exact le_rfl
          · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      exact ⟨DB, m₁, n₁, p₀, hDBne, hDBdir, hDBnomax, hDeq, hfib, hlubB, hlubD, hzA, hzmax⟩

/-- `Topology.WithScott DcpoP1` ($\Sigma P_1$) is quasi-sober. -/
theorem quasiSober_withScott_dcpoP1 : QuasiSober (WithScott DcpoP1) where
  sober {S_sc} hSirr hScl := by
    have _ : IsScott (WithScott DcpoP1) univ := ⟨rfl⟩
    let A : Set DcpoP1 := WithScott.ofScott '' S_sc
    have hSim : WithScott.toScott '' A = S_sc := by ext x; simp [A]
    have hAirr : IsIrreducible (WithScott.toScott '' A : Set (WithScott DcpoP1)) := hSim ▸ hSirr
    have hAcl : IsClosed (WithScott.toScott '' A : Set (WithScott DcpoP1)) := hSim ▸ hScl
    by_contra hno_gen
    have hnot_pt : ∀ p : DcpoP1, A ≠ Iic p := by
      intro p hp
      apply hno_gen
      refine ⟨WithScott.toScott p, ?_⟩
      rw [isGenericPoint_def, IsScott.closure_singleton, ← hSim, hp]
      ext x
      simp only [mem_Iic, mem_image]
      exact ⟨fun h ↦ ⟨WithScott.ofScott x, h, rfl⟩, fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy⟩
    have htop_not_A : DcpoP1.top ∉ A := by
      intro htopA
      obtain ⟨hAlow, _⟩ := isClosed_withScott_iff_no_max.mp hAcl
      exact hnot_pt DcpoP1.top (Subset.antisymm (fun x _ ↦ DcpoP1.le_top x)
        fun x _ ↦ hAlow (DcpoP1.le_top x) htopA)
    obtain ⟨_, _, hFinf⟩ :=
      baseIrreducible_layers_infinite (dcpoP1_base_ctx hAirr hAcl hnot_pt htop_not_A)
    let F : Set ℕ := {n : ℕ | ∃ m : ℕ, Maximal (· ∈ A) (DcpoP1.base ⟨m, n, PosetL.top⟩)}
    classical
    let f : ℕ → ℕ := fun n ↦ if h : n ∈ F then Classical.choose h else 1
    let Dseq : Set DcpoP1 := (fun n ↦ DcpoP1.seq f n) '' F
    have hDseq_ne : Dseq.Nonempty := hFinf.nonempty.image _
    have hDseq_dir : DirectedOn (· ≤ ·) Dseq := by
      rintro _ ⟨n₁, _, rfl⟩ _ ⟨n₂, _, rfl⟩
      obtain ⟨n₃, hn₃, hlt₃⟩ := hFinf.exists_gt (max n₁ n₂)
      exact ⟨DcpoP1.seq f n₃, ⟨n₃, hn₃, rfl⟩,
        DcpoP1.seq_le_seq.mpr ⟨rfl, (le_max_left n₁ n₂).trans hlt₃.le⟩,
        DcpoP1.seq_le_seq.mpr ⟨rfl, (le_max_right n₁ n₂).trans hlt₃.le⟩⟩
    have hDseq_nomax : ∀ u ∈ Dseq, ∃ v ∈ Dseq, u < v := by
      rintro _ ⟨n₁, _, rfl⟩
      obtain ⟨n₂, hn₂, hlt₂⟩ := hFinf.exists_gt n₁
      exact ⟨DcpoP1.seq f n₂, ⟨n₂, hn₂, rfl⟩, DcpoP1.seq_lt_seq.mpr ⟨rfl, hlt₂⟩⟩
    have hDseq_sub : Dseq ⊆ A := by
      rintro _ ⟨n, hnF, rfl⟩
      have hmMax : Maximal (· ∈ A) (DcpoP1.base ⟨Classical.choose hnF, n, PosetL.top⟩) :=
        Classical.choose_spec hnF
      have hfn : f n = Classical.choose hnF := by simp [f, hnF]
      have hle : DcpoP1.seq f n ≤ DcpoP1.base ⟨Classical.choose hnF, n, PosetL.top⟩ :=
        DcpoP1.seq_le_base.mpr ⟨n, le_rfl, by rw [hfn]⟩
      exact (isClosed_withScott_iff_no_max.mp hAcl).1 hle hmMax.prop
    have hlub_top : IsLUB Dseq DcpoP1.top := by
      obtain ⟨_, _, _, _, hlub⟩ | ⟨DB, hDBne, _, _, hDeq, _⟩ :=
        DcpoP1.directed_no_max_classification hDseq_ne hDseq_dir hDseq_nomax
      · exact hlub
      · exfalso
        obtain ⟨b₀, hb₀⟩ := hDBne
        have hb₀D : DcpoP1.base b₀ ∈ Dseq := by rw [hDeq]; exact ⟨b₀, hb₀, rfl⟩
        obtain ⟨_, _, h_eq⟩ := hb₀D
        cases h_eq
    exact htop_not_A ((isClosed_withScott_iff_no_max.mp hAcl).2
      hDseq_ne hDseq_dir hDseq_nomax hDseq_sub hlub_top)

/-- The Scott space `Σ P₁` is sober (`QuasiSober` and `T0Space`). -/
theorem soberSpace_withScott_dcpoP1 :
    QuasiSober (WithScott DcpoP1) ∧ T0Space (WithScott DcpoP1) :=
  ⟨quasiSober_withScott_dcpoP1, inferInstance⟩

end SoberP1

/-! ### 3. Sobriety of `Σ P₂` -/

section SoberP2

private lemma dcpoP2_base_ctx {A : Set DcpoP2}
    (hAirr : IsIrreducible (WithScott.toScott '' A : Set (WithScott DcpoP2)))
    (hAcl : IsClosed (WithScott.toScott '' A : Set (WithScott DcpoP2)))
    (hnot_pt : ∀ p : DcpoP2, A ≠ Iic p) (htop : DcpoP2.top ∉ A) :
    BaseIrreducibleCtx DcpoP2.base A where
  emb_inj _ _ h := by cases h; rfl
  emb_le_iff := DcpoP2.base_le_base
  irr := hAirr
  closed := hAcl
  not_pt := hnot_pt
  dir_base := by
    obtain ⟨_, hAsup⟩ := isClosed_withScott_iff_no_max.mp hAcl
    intro D hne hdir hnomax hDA
    rcases DcpoP2.directed_no_max_classification hne hdir hnomax with
      ⟨_, _, _, _, _, hlubTop⟩ | ⟨DB, hDBne, hDBdir, hDBnomax, hDeq, m₀, n₀, hlubD⟩
    · exact False.elim (htop (hAsup hne hdir hnomax hDA hlubTop))
    · obtain ⟨m₁, n₁, p₀, hfib, _, _, hlubB⟩ :=
        PosetB.directed_no_max_classification hDBne hDBdir hDBnomax
      have hlubD' : IsLUB D (DcpoP2.base ⟨m₁, n₁, PosetL.top⟩) := by
        refine ⟨?_, ?_⟩
        · rw [hDeq]; rintro _ ⟨b, hb, rfl⟩; exact DcpoP2.base_le_base.mpr (hlubB.1 hb)
        · intro y hy
          cases y with
          | top => exact DcpoP2.le_top _
          | seq f n k =>
            obtain ⟨b₀, hb₀⟩ := hDBne
            have hb₀D : DcpoP2.base b₀ ∈ D := by rw [hDeq]; exact ⟨b₀, hb₀, rfl⟩
            exact False.elim (DcpoP2.not_base_le_seq (hy hb₀D))
          | base b =>
            refine DcpoP2.base_le_base.mpr (hlubB.2 fun d hd ↦ ?_)
            have hdD : DcpoP2.base d ∈ D := by rw [hDeq]; exact ⟨d, hd, rfl⟩
            exact DcpoP2.base_le_base.mp (hy hdD)
      have heq := hlubD'.unique hlubD
      have hm_eq : m₁ = m₀ := by cases heq; rfl
      have hn_eq : n₁ = n₀ := by cases heq; rfl
      subst hm_eq hn_eq
      have hzA : DcpoP2.base ⟨m₁, n₁, PosetL.top⟩ ∈ A := hAsup hne hdir hnomax hDA hlubD
      have hzmax : Maximal (· ∈ A) (DcpoP2.base ⟨m₁, n₁, PosetL.top⟩) := by
        refine ⟨hzA, fun y hyA hzy ↦ ?_⟩
        cases y with
        | top => exact False.elim (htop hyA)
        | seq _ _ _ => exact False.elim (DcpoP2.not_base_le_seq hzy)
        | base b =>
          rcases DcpoP2.base_le_base.mp hzy with rfl | hstr
          · exact le_rfl
          · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      exact ⟨DB, m₁, n₁, p₀, hDBne, hDBdir, hDBnomax, hDeq, hfib, hlubB, hlubD, hzA, hzmax⟩

/-- `Topology.WithScott DcpoP2` ($\Sigma P_2$) is quasi-sober. -/
theorem quasiSober_withScott_dcpoP2 : QuasiSober (WithScott DcpoP2) where
  sober {S_sc} hSirr hScl := by
    have _ : IsScott (WithScott DcpoP2) univ := ⟨rfl⟩
    let A : Set DcpoP2 := WithScott.ofScott '' S_sc
    have hSim : WithScott.toScott '' A = S_sc := by ext x; simp [A]
    have hAirr : IsIrreducible (WithScott.toScott '' A : Set (WithScott DcpoP2)) := hSim ▸ hSirr
    have hAcl : IsClosed (WithScott.toScott '' A : Set (WithScott DcpoP2)) := hSim ▸ hScl
    by_contra hno_gen
    have hnot_pt : ∀ p : DcpoP2, A ≠ Iic p := by
      intro p hp
      apply hno_gen
      refine ⟨WithScott.toScott p, ?_⟩
      rw [isGenericPoint_def, IsScott.closure_singleton, ← hSim, hp]
      ext x
      simp only [mem_Iic, mem_image]
      exact ⟨fun h ↦ ⟨WithScott.ofScott x, h, rfl⟩, fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy⟩
    have htop_not_A : DcpoP2.top ∉ A := by
      intro htopA
      obtain ⟨hAlow, _⟩ := isClosed_withScott_iff_no_max.mp hAcl
      exact hnot_pt DcpoP2.top (Subset.antisymm (fun x _ ↦ DcpoP2.le_top x)
        fun x _ ↦ hAlow (DcpoP2.le_top x) htopA)
    let ctx := dcpoP2_base_ctx hAirr hAcl hnot_pt htop_not_A
    obtain ⟨hM_base, hClaim1, hFinf⟩ := baseIrreducible_layers_infinite ctx
    -- Claim 1 of Lemma \ref{P2}: ∃ n₁ ≥ 2 such that {m | base ⟨m, n₁, top⟩ ∈ max A} is infinite
    have hClaim1_P2 : ∃ n₁ ≥ 2,
        {m : ℕ | Maximal (· ∈ A) (DcpoP2.base ⟨m, n₁, PosetL.top⟩)}.Infinite := by
      obtain ⟨n, hnF, hn2⟩ := hFinf.exists_gt 1
      obtain ⟨m, hmMax⟩ := hnF
      obtain ⟨D₀, hD₀ne, hD₀dir, hD₀nomax, hD₀sub, hD₀lub⟩ :=
        hClaim1 (DcpoP2.base ⟨m, n, PosetL.top⟩) hmMax
      have hD₀A : D₀ ⊆ A := by
        intro u hu
        have hu' := hD₀sub hu
        simp only [mem_iUnion, mem_sdiff, mem_ofPred_eq, mem_Iic, exists_prop] at hu'
        obtain ⟨y, ⟨hy, _⟩, huy⟩ := hu'
        exact (isClosed_withScott_iff_no_max.mp hAcl).1 huy hy.prop
      obtain ⟨DB₀, m', n', p₀, hDB₀ne, hDB₀dir, hDB₀nomax, hD₀eq, hfib₀, hlubB₀, hlubD₀, _, _⟩ :=
        ctx.dir_base hD₀ne hD₀dir hD₀nomax hD₀A
      have heq₀ : (⟨m', n', PosetL.top⟩ : PosetB) = ⟨m, n, PosetL.top⟩ :=
        ctx.emb_inj (hlubD₀.unique hD₀lub)
      have hm'_eq : m = m' := by cases heq₀; rfl
      have hn'_eq : n = n' := by cases heq₀; rfl
      subst hm'_eq hn'_eq
      let S₀ : Set PosetB :=
        {q : PosetB | Maximal (· ∈ A) (DcpoP2.base q) ∧ q ≠ ⟨m, n, PosetL.top⟩}
      have htopS₀ : ∀ q ∈ S₀, q.trd = PosetL.top := by
        intro q hq
        obtain ⟨_, _, heq⟩ := hM_base _ hq.1
        cases heq; rfl
      have hDB₀sub : DB₀ ⊆ ⋃ q ∈ S₀, Iic q := by
        intro u hu
        have huD₀ : DcpoP2.base u ∈ D₀ := by rw [hD₀eq]; exact ⟨u, hu, rfl⟩
        have hu' := hD₀sub huD₀
        simp only [mem_iUnion, mem_sdiff, mem_singleton_iff, mem_ofPred_eq, mem_Iic,
          exists_prop] at hu' ⊢
        obtain ⟨y, ⟨hyMax, hyNe⟩, huy⟩ := hu'
        obtain ⟨m_y, k_y, rfl⟩ := hM_base y hyMax
        exact ⟨⟨m_y, k_y, PosetL.top⟩,
          ⟨hyMax, fun h ↦ hyNe (congrArg DcpoP2.base h)⟩, DcpoP2.base_le_base.mp huy⟩
      have hinS₀_neg : (⟨m, n, PosetL.top⟩ : PosetB) ∉ S₀ := fun h ↦ h.2 rfl
      have hinf₀ :=
        infinite_strict_upper_in_set hDB₀ne hDB₀dir hDB₀nomax htopS₀ hDB₀sub hlubB₀ hinS₀_neg
      let U₀ : Set PosetB := {q ∈ S₀ | ∃ u ∈ DB₀, u < q}
      have hU₀cov : U₀ ⊆ {q ∈ U₀ | q.snd = n} ∪ {q ∈ U₀ | q.snd = n + 1} := by
        rintro q ⟨hqS₀, u, huDB₀, hult⟩
        obtain ⟨x, rfl⟩ := hfib₀ u huDB₀
        obtain ⟨h1, h2⟩ := PosetB.snd_le_and_le_succ_of_le hult.le
        dsimp at h1 h2
        rcases eq_or_lt_of_le h1 with h_eq | h_lt
        · exact Or.inl ⟨⟨hqS₀, _, huDB₀, hult⟩, h_eq.symm⟩
        · exact Or.inr ⟨⟨hqS₀, _, huDB₀, hult⟩, by omega⟩
      have hU₀inf_or : {q ∈ U₀ | q.snd = n}.Infinite ∨ {q ∈ U₀ | q.snd = n + 1}.Infinite := by
        by_contra hboth
        push Not at hboth
        exact hinf₀ ((hboth.1.union hboth.2).subset hU₀cov)
      rcases hU₀inf_or with hinf_n | hinf_succ
      · refine ⟨n, by omega, ?_⟩
        have hinj : InjOn PosetB.fst {q ∈ U₀ | q.snd = n} := fun q₁ hq₁ q₂ hq₂ hfeq ↦
          PosetB.ext hfeq (hq₁.2.trans hq₂.2.symm)
            ((htopS₀ q₁ hq₁.1.1).trans (htopS₀ q₂ hq₂.1.1).symm)
        refine Set.Infinite.mono ?_ (hinf_n.image hinj)
        rintro _ ⟨q, ⟨⟨hqS₀, _⟩, hqsnd⟩, rfl⟩
        have hqeq : q = ⟨q.fst, n, PosetL.top⟩ := PosetB.ext rfl hqsnd (htopS₀ q hqS₀)
        exact hqeq ▸ hqS₀.1
      · refine ⟨n + 1, by omega, ?_⟩
        have hinj : InjOn PosetB.fst {q ∈ U₀ | q.snd = n + 1} := fun q₁ hq₁ q₂ hq₂ hfeq ↦
          PosetB.ext hfeq (hq₁.2.trans hq₂.2.symm)
            ((htopS₀ q₁ hq₁.1.1).trans (htopS₀ q₂ hq₂.1.1).symm)
        refine Set.Infinite.mono ?_ (hinf_succ.image hinj)
        rintro _ ⟨q, ⟨⟨hqS₀, _⟩, hqsnd⟩, rfl⟩
        have hqeq : q = ⟨q.fst, n + 1, PosetL.top⟩ := PosetB.ext rfl hqsnd (htopS₀ q hqS₀)
        exact hqeq ▸ hqS₀.1
    obtain ⟨n₁, hn₁ge2, hn₁Inf⟩ := hClaim1_P2
    let E : ℕ → Set ℕ := fun n ↦
      {idx : ℕ | ∃ m ∈ eSet idx, Maximal (· ∈ A) (DcpoP2.base ⟨m, n, PosetL.top⟩)}
    -- Claim 2 of Lemma \ref{P2}: ∃ n₂, (E n₂).Infinite
    have hClaim2_P2 : ∃ n₂ : ℕ, (E n₂).Infinite := by
      by_contra hEall_fin
      push Not at hEall_fin
      let PSet : ℕ → ℕ → Set PosetB := fun idx l ↦
        {⟨(orderedNatPairEquiv idx).fst, l, PosetL.top⟩,
         ⟨(orderedNatPairEquiv idx).snd, l, PosetL.top⟩}
      let Q₁ : Set PosetB := ⋃ idx ∈ E n₁, PSet idx (n₁ - 1)
      let Q₂ : Set PosetB := ⋃ idx ∈ E (n₁ + 1), PSet idx n₁
      have hQ₁fin : Q₁.Finite :=
        (hEall_fin n₁).biUnion fun _ _ ↦ (Set.finite_singleton _).insert _
      have hQ₂fin : Q₂.Finite :=
        (hEall_fin (n₁ + 1)).biUnion fun _ _ ↦ (Set.finite_singleton _).insert _
      let S_L1 : Set PosetB :=
        {q : PosetB | Maximal (· ∈ A) (DcpoP2.base q) ∧ q.snd = n₁}
      let S_notL1 : Set PosetB :=
        {q : PosetB | Maximal (· ∈ A) (DcpoP2.base q) ∧ q.snd ≠ n₁}
      let F₁ : Set DcpoP2 :=
        (⋃ q ∈ S_L1, Iic (DcpoP2.base q)) ∪ (⋃ q ∈ Q₁, Iic (DcpoP2.base q))
      let F₂ : Set DcpoP2 :=
        (⋃ q ∈ S_notL1, Iic (DcpoP2.base q)) ∪ (⋃ q ∈ Q₂, Iic (DcpoP2.base q))
      obtain ⟨hAlow, _⟩ := isClosed_withScott_iff_no_max.mp hAcl
      have hF₁cl : IsClosed (WithScott.toScott '' F₁ : Set (WithScott DcpoP2)) := by
        have hlow1 : IsLowerSet F₁ := by
          intro a b hab ha
          rcases ha with ha1 | ha2
          · simp only [mem_iUnion, mem_Iic, exists_prop] at ha1
            obtain ⟨q, hq, haq⟩ := ha1
            exact Or.inl (mem_biUnion hq (mem_Iic.mpr (hab.trans haq)))
          · simp only [mem_iUnion, mem_Iic, exists_prop] at ha2
            obtain ⟨q, hq, haq⟩ := ha2
            exact Or.inr (mem_biUnion hq (mem_Iic.mpr (hab.trans haq)))
        refine isClosed_withScott_iff_no_max.mpr ⟨hlow1, ?_⟩
        intro D hne hdir hnomax hDF₁ z hz
        rcases directed_no_max_cofinal_split hne hdir hnomax hDF₁ with
          ⟨D', hD'sub, hD'ne, hD'dir, hD'nomax, hD'lub⟩ |
          ⟨D', hD'sub, hD'ne, hD'dir, hD'nomax, hD'lub⟩
        · have hsubA : (⋃ q ∈ S_L1, Iic (DcpoP2.base q)) ⊆ A := by
            intro y hy
            simp only [mem_iUnion, mem_Iic, exists_prop] at hy
            obtain ⟨q, hq, hyq⟩ := hy
            exact hAlow hyq hq.1.prop
          obtain ⟨DB, m₀, n₀, p₀, hDBne, hDBdir, hDBnomax, hD'eq, hfib, hlubB, hlubD', _, hzmax⟩ :=
            ctx.dir_base hD'ne hD'dir hD'nomax ((hD'sub.trans inter_subset_right).trans hsubA)
          have hzeq : z = DcpoP2.base ⟨m₀, n₀, PosetL.top⟩ := (hD'lub hz).unique hlubD'
          subst hzeq
          by_cases hn₀eq : n₀ = n₁
          · subst hn₀eq
            exact Or.inl (mem_biUnion ⟨hzmax, rfl⟩ (mem_Iic.mpr le_rfl))
          · have htopSL1 : ∀ q ∈ S_L1, q.trd = PosetL.top := by
              intro q hq
              obtain ⟨_, _, heq⟩ := hM_base _ hq.1
              cases heq; rfl
            have hDBsub : DB ⊆ ⋃ q ∈ S_L1, Iic q := by
              intro u hu
              have huD' : DcpoP2.base u ∈ D' := by rw [hD'eq]; exact ⟨u, hu, rfl⟩
              have hu' := (hD'sub huD').2
              simpa only [mem_iUnion, mem_Iic, DcpoP2.base_le_base, exists_prop] using hu'
            have hin_neg : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ∉ S_L1 := fun h ↦ hn₀eq h.2
            have hinf :=
              infinite_strict_upper_in_set hDBne hDBdir hDBnomax htopSL1 hDBsub hlubB hin_neg
            obtain ⟨q, hqSL1, u, huDB, hult⟩ := hinf.nonempty
            obtain ⟨x, rfl⟩ := hfib u huDB
            have hqeq : q = ⟨q.fst, n₁, PosetL.top⟩ :=
              PosetB.ext rfl hqSL1.2 (htopSL1 q hqSL1)
            have hlt' : (⟨m₀, n₀, PosetL.embed p₀ x⟩ : PosetB) < ⟨q.fst, n₁, PosetL.top⟩ :=
              hqeq ▸ hult
            obtain ⟨hn₁_succ, h23⟩ := PosetB.rel23_or_comp_of_lt_ne_snd hn₀eq hlt'
            have hn₀_pred : n₀ = n₁ - 1 := by omega
            let idx : ℕ := orderedNatPairEquiv.symm p₀
            have hp₀_idx : orderedNatPairEquiv idx = p₀ := orderedNatPairEquiv.apply_symm_apply p₀
            rcases h23 with h2 | h3
            · obtain ⟨_, _, y, hm₀, _, hqfst, hx_eq, _⟩ := PosetB.rel2_or_comp_spec h2
              cases hx_eq
              have hidxE : idx ∈ E n₁ := by
                refine ⟨q.fst, ?_, hqeq ▸ hqSL1.1⟩
                rw [eSet_def, hp₀_idx, hqfst]
                exact fWord_mem_iPair p₀ y
              have hmemQ₁ : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ∈ Q₁ := by
                refine mem_biUnion hidxE ?_
                dsimp [PSet]
                rw [hp₀_idx, hm₀, hn₀_pred]
                exact mem_insert _ _
              exact Or.inr (mem_biUnion hmemQ₁ (mem_Iic.mpr le_rfl))
            · obtain ⟨_, _, y, hm₀, _, hqfst, hx_eq, _⟩ := PosetB.rel3_or_comp_spec h3
              cases hx_eq
              have hidxE : idx ∈ E n₁ := by
                refine ⟨q.fst, ?_, hqeq ▸ hqSL1.1⟩
                rw [eSet_def, hp₀_idx, hqfst]
                exact fWord_mem_iPair p₀ _
              have hmemQ₁ : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ∈ Q₁ := by
                refine mem_biUnion hidxE ?_
                dsimp [PSet]
                rw [hp₀_idx, hm₀, hn₀_pred]
                exact mem_insert_of_mem _ (mem_singleton _)
              exact Or.inr (mem_biUnion hmemQ₁ (mem_Iic.mpr le_rfl))
        · have hQ₁cl : IsClosed
              (WithScott.toScott '' (⋃ q ∈ Q₁, Iic (DcpoP2.base q)) : Set (WithScott DcpoP2)) := by
            have heq : (⋃ q ∈ Q₁, Iic (DcpoP2.base q)) = ⋃ m ∈ DcpoP2.base '' Q₁, Iic m := by
              ext w; simp
            rw [heq]
            exact isClosed_withScott_bUnion_Iic_of_finite (hQ₁fin.image _)
          exact Or.inr ((isClosed_withScott_iff_no_max.mp hQ₁cl).2 hD'ne hD'dir hD'nomax
            (hD'sub.trans inter_subset_right) (hD'lub hz))
      have hF₂cl : IsClosed (WithScott.toScott '' F₂ : Set (WithScott DcpoP2)) := by
        have hlow2 : IsLowerSet F₂ := by
          intro a b hab ha
          rcases ha with ha1 | ha2
          · simp only [mem_iUnion, mem_Iic, exists_prop] at ha1
            obtain ⟨q, hq, haq⟩ := ha1
            exact Or.inl (mem_biUnion hq (mem_Iic.mpr (hab.trans haq)))
          · simp only [mem_iUnion, mem_Iic, exists_prop] at ha2
            obtain ⟨q, hq, haq⟩ := ha2
            exact Or.inr (mem_biUnion hq (mem_Iic.mpr (hab.trans haq)))
        refine isClosed_withScott_iff_no_max.mpr ⟨hlow2, ?_⟩
        intro D hne hdir hnomax hDF₂ z hz
        rcases directed_no_max_cofinal_split hne hdir hnomax hDF₂ with
          ⟨D', hD'sub, hD'ne, hD'dir, hD'nomax, hD'lub⟩ |
          ⟨D', hD'sub, hD'ne, hD'dir, hD'nomax, hD'lub⟩
        · have hsubA : (⋃ q ∈ S_notL1, Iic (DcpoP2.base q)) ⊆ A := by
            intro y hy
            simp only [mem_iUnion, mem_Iic, exists_prop] at hy
            obtain ⟨q, hq, hyq⟩ := hy
            exact hAlow hyq hq.1.prop
          obtain ⟨DB, m₀, n₀, p₀, hDBne, hDBdir, hDBnomax, hD'eq, hfib, hlubB, hlubD', _, hzmax⟩ :=
            ctx.dir_base hD'ne hD'dir hD'nomax ((hD'sub.trans inter_subset_right).trans hsubA)
          have hzeq : z = DcpoP2.base ⟨m₀, n₀, PosetL.top⟩ := (hD'lub hz).unique hlubD'
          subst hzeq
          by_cases hn₀ne : n₀ ≠ n₁
          · exact Or.inl (mem_biUnion ⟨hzmax, hn₀ne⟩ (mem_Iic.mpr le_rfl))
          · push Not at hn₀ne
            subst hn₀ne
            have htopSnot : ∀ q ∈ S_notL1, q.trd = PosetL.top := by
              intro q hq
              obtain ⟨_, _, heq⟩ := hM_base _ hq.1
              cases heq; rfl
            have hDBsub : DB ⊆ ⋃ q ∈ S_notL1, Iic q := by
              intro u hu
              have huD' : DcpoP2.base u ∈ D' := by rw [hD'eq]; exact ⟨u, hu, rfl⟩
              have hu' := (hD'sub huD').2
              simpa only [mem_iUnion, mem_Iic, DcpoP2.base_le_base, exists_prop] using hu'
            have hin_neg : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ∉ S_notL1 := fun h ↦ h.2 rfl
            have hinf :=
              infinite_strict_upper_in_set hDBne hDBdir hDBnomax htopSnot hDBsub hlubB hin_neg
            obtain ⟨q, hqSnot, u, huDB, hult⟩ := hinf.nonempty
            obtain ⟨x, rfl⟩ := hfib u huDB
            have hqeq : q = ⟨q.fst, q.snd, PosetL.top⟩ :=
              PosetB.ext rfl rfl (htopSnot q hqSnot)
            have hlt' : (⟨m₀, n₀, PosetL.embed p₀ x⟩ : PosetB) < ⟨q.fst, q.snd, PosetL.top⟩ :=
              hqeq ▸ hult
            obtain ⟨hqsnd_succ, h23⟩ := PosetB.rel23_or_comp_of_lt_ne_snd hqSnot.2.symm hlt'
            let idx : ℕ := orderedNatPairEquiv.symm p₀
            have hp₀_idx : orderedNatPairEquiv idx = p₀ := orderedNatPairEquiv.apply_symm_apply p₀
            rcases h23 with h2 | h3
            · obtain ⟨_, _, y, hm₀, _, hqfst, hx_eq, _⟩ := PosetB.rel2_or_comp_spec h2
              cases hx_eq
              have hidxE : idx ∈ E (n₀ + 1) := by
                refine ⟨q.fst, ?_, hqsnd_succ ▸ hqeq ▸ hqSnot.1⟩
                rw [eSet_def, hp₀_idx, hqfst]
                exact fWord_mem_iPair p₀ y
              have hmemQ₂ : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ∈ Q₂ := by
                refine mem_biUnion hidxE ?_
                dsimp [PSet]
                rw [hp₀_idx, hm₀]
                exact mem_insert _ _
              exact Or.inr (mem_biUnion hmemQ₂ (mem_Iic.mpr le_rfl))
            · obtain ⟨_, _, y, hm₀, _, hqfst, hx_eq, _⟩ := PosetB.rel3_or_comp_spec h3
              cases hx_eq
              have hidxE : idx ∈ E (n₀ + 1) := by
                refine ⟨q.fst, ?_, hqsnd_succ ▸ hqeq ▸ hqSnot.1⟩
                rw [eSet_def, hp₀_idx, hqfst]
                exact fWord_mem_iPair p₀ _
              have hmemQ₂ : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ∈ Q₂ := by
                refine mem_biUnion hidxE ?_
                dsimp [PSet]
                rw [hp₀_idx, hm₀]
                exact mem_insert_of_mem _ (mem_singleton _)
              exact Or.inr (mem_biUnion hmemQ₂ (mem_Iic.mpr le_rfl))
        · have hQ₂cl : IsClosed
              (WithScott.toScott '' (⋃ q ∈ Q₂, Iic (DcpoP2.base q)) : Set (WithScott DcpoP2)) := by
            have heq : (⋃ q ∈ Q₂, Iic (DcpoP2.base q)) = ⋃ m ∈ DcpoP2.base '' Q₂, Iic m := by
              ext w; simp
            rw [heq]
            exact isClosed_withScott_bUnion_Iic_of_finite (hQ₂fin.image _)
          exact Or.inr ((isClosed_withScott_iff_no_max.mp hQ₂cl).2 hD'ne hD'dir hD'nomax
            (hD'sub.trans inter_subset_right) (hD'lub hz))
      have hAeq : A = ⋃ m ∈ {m : DcpoP2 | Maximal (· ∈ A) m}, Iic m :=
        eq_bUnion_Iic_maximal_of_isClosed_withScott hAcl
      have hAcov : (WithScott.toScott '' A : Set (WithScott DcpoP2)) ⊆
          (WithScott.toScott '' F₁) ∪ (WithScott.toScott '' F₂) := by
        rintro _ ⟨a, ha, rfl⟩
        rw [hAeq] at ha
        simp only [mem_iUnion, mem_ofPred_eq, mem_Iic, exists_prop] at ha
        obtain ⟨y, hyMax, hay⟩ := ha
        obtain ⟨m_y, k_y, rfl⟩ := hM_base y hyMax
        by_cases hk : k_y = n₁
        · subst hk
          exact Or.inl ⟨a, Or.inl (mem_biUnion ⟨hyMax, rfl⟩ (mem_Iic.mpr hay)), rfl⟩
        · exact Or.inr ⟨a, Or.inl (mem_biUnion ⟨hyMax, hk⟩ (mem_Iic.mpr hay)), rfl⟩
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hAirr.2 _ _ hF₁cl hF₂cl hAcov with
        hsubF₁ | hsubF₂
      · obtain ⟨nStar, hnStarF, hgt⟩ := hFinf.exists_gt n₁
        obtain ⟨mStar, hmStarMax⟩ := hnStarF
        obtain ⟨b, hbF₁, hbeq⟩ := hsubF₁ ⟨_, hmStarMax.prop, rfl⟩
        have hb_eq : b = DcpoP2.base ⟨mStar, nStar, PosetL.top⟩ :=
          WithScott.toScott.injective hbeq
        rw [hb_eq] at hbF₁
        rcases hbF₁ with hb1 | hb2
        · simp only [mem_iUnion, mem_Iic, DcpoP2.base_le_base, exists_prop] at hb1
          obtain ⟨q, hqSL1, hle⟩ := hb1
          have hle_snd := (PosetB.snd_le_and_le_succ_of_le hle).1
          dsimp at hle_snd
          rw [hqSL1.2] at hle_snd
          omega
        · simp only [mem_iUnion, mem_Iic, DcpoP2.base_le_base, exists_prop] at hb2
          obtain ⟨q, hqQ₁, hle⟩ := hb2
          simp only [Q₁, PSet, mem_iUnion, mem_insert_iff, mem_singleton_iff,
            exists_prop] at hqQ₁
          obtain ⟨idx, _, hqpair⟩ := hqQ₁
          rcases hqpair with rfl | rfl
          · have hle_snd := (PosetB.snd_le_and_le_succ_of_le hle).1
            dsimp at hle_snd; omega
          · have hle_snd := (PosetB.snd_le_and_le_succ_of_le hle).1
            dsimp at hle_snd; omega
      · have hsub_fin : {m : ℕ | Maximal (· ∈ A) (DcpoP2.base ⟨m, n₁, PosetL.top⟩)} ⊆
            PosetB.fst '' Q₂ := by
          intro m hmMax
          obtain ⟨b, hbF₂, hbeq⟩ := hsubF₂ ⟨_, hmMax.prop, rfl⟩
          have hb_eq : b = DcpoP2.base ⟨m, n₁, PosetL.top⟩ :=
            WithScott.toScott.injective hbeq
          rw [hb_eq] at hbF₂
          rcases hbF₂ with hb1 | hb2
          · simp only [mem_iUnion, mem_Iic, DcpoP2.base_le_base, exists_prop] at hb1
            obtain ⟨q, hqSnot, hle⟩ := hb1
            rcases hle with rfl | hstr
            · exact False.elim (hqSnot.2 rfl)
            · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
          · simp only [mem_iUnion, mem_Iic, DcpoP2.base_le_base, exists_prop] at hb2
            obtain ⟨q, hqQ₂, hle⟩ := hb2
            rcases hle with rfl | hstr
            · exact ⟨_, hqQ₂, rfl⟩
            · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
        exact hn₁Inf ((hQ₂fin.image PosetB.fst).subset hsub_fin)
    obtain ⟨n₂, hEn₂_inf⟩ := hClaim2_P2
    classical
    let gFun : ℕ → ℕ := fun idx ↦
      if h : idx ∈ E n₂ then Classical.choose h else Classical.choose (eSet_nonempty idx)
    have hg_mem : ∀ idx : ℕ, gFun idx ∈ eSet idx := by
      intro idx
      by_cases h : idx ∈ E n₂
      · simp only [gFun, h, ↓reduceDIte]
        exact (Classical.choose_spec h).1
      · simp only [gFun, h, ↓reduceDIte]
        exact Classical.choose_spec (eSet_nonempty idx)
    let fX : SpaceX := ⟨gFun, hg_mem⟩
    let Dseq : Set DcpoP2 := (fun idx ↦ DcpoP2.seq fX idx n₂) '' E n₂
    have hDseq_ne : Dseq.Nonempty := hEn₂_inf.nonempty.image _
    have hDseq_dir : DirectedOn (· ≤ ·) Dseq := by
      rintro _ ⟨i₁, _, rfl⟩ _ ⟨i₂, _, rfl⟩
      obtain ⟨i₃, hi₃, hlt₃⟩ := hEn₂_inf.exists_gt (max i₁ i₂)
      exact ⟨DcpoP2.seq fX i₃ n₂, ⟨i₃, hi₃, rfl⟩,
        DcpoP2.seq_le_seq.mpr ⟨rfl, rfl, (le_max_left i₁ i₂).trans hlt₃.le⟩,
        DcpoP2.seq_le_seq.mpr ⟨rfl, rfl, (le_max_right i₁ i₂).trans hlt₃.le⟩⟩
    have hDseq_nomax : ∀ u ∈ Dseq, ∃ v ∈ Dseq, u < v := by
      rintro _ ⟨i₁, _, rfl⟩
      obtain ⟨i₂, hi₂, hlt₂⟩ := hEn₂_inf.exists_gt i₁
      exact ⟨DcpoP2.seq fX i₂ n₂, ⟨i₂, hi₂, rfl⟩, DcpoP2.seq_lt_seq.mpr ⟨rfl, rfl, hlt₂⟩⟩
    have hDseq_sub : Dseq ⊆ A := by
      rintro _ ⟨idx, hidx, rfl⟩
      have hmSpec := (Classical.choose_spec hidx).2
      have hfn : fX.toFun idx = Classical.choose hidx := by simp [fX, gFun, hidx]
      have hle : DcpoP2.seq fX idx n₂ ≤ DcpoP2.base ⟨Classical.choose hidx, n₂, PosetL.top⟩ :=
        DcpoP2.seq_le_base.mpr ⟨idx, le_rfl, by rw [hfn]⟩
      exact (isClosed_withScott_iff_no_max.mp hAcl).1 hle hmSpec.prop
    have hlub_top : IsLUB Dseq DcpoP2.top := by
      obtain ⟨_, _, _, _, _, hlub⟩ | ⟨DB, hDBne, _, _, hDeq, _⟩ :=
        DcpoP2.directed_no_max_classification hDseq_ne hDseq_dir hDseq_nomax
      · exact hlub
      · exfalso
        obtain ⟨b₀, hb₀⟩ := hDBne
        have hb₀D : DcpoP2.base b₀ ∈ Dseq := by rw [hDeq]; exact ⟨b₀, hb₀, rfl⟩
        obtain ⟨_, _, h_eq⟩ := hb₀D
        cases h_eq
    exact htop_not_A ((isClosed_withScott_iff_no_max.mp hAcl).2
      hDseq_ne hDseq_dir hDseq_nomax hDseq_sub hlub_top)

/-- The Scott space `Σ P₂` is sober (`QuasiSober` and `T0Space`). -/
theorem soberSpace_withScott_dcpoP2 :
    QuasiSober (WithScott DcpoP2) ∧ T0Space (WithScott DcpoP2) :=
  ⟨quasiSober_withScott_dcpoP2, inferInstance⟩

end SoberP2

end Papers.arxiv_2408_08587
