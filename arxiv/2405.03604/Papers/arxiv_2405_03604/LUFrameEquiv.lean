module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean B Nganou, "MV-frames",
   arXiv:2405.03604, https://arxiv.org/abs/2405.03604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Equivalence
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.UniversalGroup
public import PaperLib.Topology.Order.IntervalTopology
public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2405_03604.Defs

/-!
# Categorical Equivalence Between MV-Frames and `ℓu`-Frames (`arXiv:2405.03604`, Section 4.1–4.3)

This module formalizes the first half of Section 4 of Jean B. Nganou, *"MV-frames"*
(`arXiv:2405.03604`, lines 326–378) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), strictly inside `namespace Papers.arxiv_2405_03604`:

1. **Infinite distributivity and interval topology on abelian `ℓ`-groups**:
   - `inf_sSup_eq_of_conditionallyComplete` and `sup_sInf_eq_of_conditionallyComplete`
     (Waaijers's infinite distributivity laws in conditionally complete abelian `ℓ`-groups),
     together with `LUFrame.inf_sSup_eq` and `LUFrame.sup_sInf_eq`.
   - `upperRay`, `lowerRay`, `interval_eq_generateFrom_rays`, `isClosed_upperRay_withInterval`,
     `isClosed_lowerRay_withInterval`, `isClosed_icc_withInterval`, and
     `addRightHomeomorphWithInterval`, connecting the closed-ray subbasis `{M(x), L(x) | x ∈ G}`
     to `Topology.interval G` and `Topology.WithInterval G`.
2. **Object correspondence between `ℓu`-frames and MV-frames**:
   - `gammaObj`, `coe_sSup_icc_of_nonempty`, and `coe_sInf_icc_of_nonempty`, equipping the unit
     interval `[0, u]` of an `ℓu`-frame `(G, u)` with its complete MV-frame structure whose
     nonempty suprema and infima coincide with those in `G`.
   - `conditionallyCompleteLattice_of_completeLattice_icc` and `phiObj`, proving by elementary
     positive-cone slice decomposition `[0, (N + 1) • u] → [0, u] × [0, N • u]` that any abelian
     `ℓu`-group whose unit interval `[0, u]` is complete is conditionally complete, and lifting
     every MV-frame `A` to its Chang–Mundici `ℓu`-frame `Φ(A)`.
   - `wright_divisibility_step_counterexample_int`, exhibiting on `(ℤ, 2)` with `S = {1, 3}` why
     the intermediate `N • b = sSup S` formula requires divisibility, whereas Proposition 4.1(2)
     and Proposition 4.2(2) hold unconditionally for all abelian `ℓu`-groups.
3. **Morphism correspondence and categorical equivalence**:
   - `gammaMap`, `map_sSup_of_map_sSup_icc`, and `phiMap`, proving that unit-interval restriction
     `Γ(f)` is an MV-frame homomorphism and Chang–Mundici lifting `Φ(φ)` preserves all nonempty
     bounded-above suprema.
   - `instCategoryMVFrameObj`, `instCategoryLUFrame`, `gammaFunctor`, `phiFunctor`, `unitIso`,
     `counitIso`, `equivalenceLUFrameMVFrame`, and `equivalenceMVFrameLUFrame`, establishing the
     categorical equivalence `LUFrame.{u} ≌ MVFrameObj.{u}` together with concrete witnesses.
-/

public section

namespace Papers.arxiv_2405_03604

universe u

open MVAlgebra CategoryTheory

/-! ### 1. Infinite Distributivity and Interval Topology in Abelian `ℓ`-Groups -/

private lemma inf_add_sub_sup_zero {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (x u : G) :
    (x ⊓ u) + ((x - u) ⊔ 0) = x := by
  have hsub : x - (x ⊓ u) = (x - u) ⊔ 0 := by
    rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg, sup_comm]
  rw [← hsub, add_sub_cancel]

/-- **Infinite distributivity in conditionally complete abelian `ℓ`-groups**: binary meet
distributes over every existing nonempty bounded-above supremum (`[LJMW, F.3]`). -/
theorem inf_sSup_eq_of_conditionallyComplete {G : Type*} [AddCommGroup G]
    [ConditionallyCompleteLattice G] [IsOrderedAddMonoid G] (a : G) {S : Set G}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    a ⊓ sSup S = sSup ((a ⊓ ·) '' S) := by
  have hbdd_inf : BddAbove ((a ⊓ ·) '' S) :=
    ⟨a, by rintro _ ⟨x, _, rfl⟩; exact inf_le_left⟩
  refine le_antisymm ?_ ?_
  · set w := sSup ((a ⊓ ·) '' S)
    set s := sSup S
    have hs_le : s ≤ w + ((s - a) ⊔ 0) := by
      refine csSup_le hne fun x hx ↦ ?_
      have hx1 : a ⊓ x ≤ w := le_csSup hbdd_inf ⟨x, hx, rfl⟩
      have hx2 : (x - a) ⊔ 0 ≤ (s - a) ⊔ 0 :=
        sup_le_sup_right (sub_le_sub_right (le_csSup hbdd hx) a) 0
      calc x = (x ⊓ a) + ((x - a) ⊔ 0) := (inf_add_sub_sup_zero x a).symm
        _ = (a ⊓ x) + ((x - a) ⊔ 0) := by rw [inf_comm]
        _ ≤ w + ((s - a) ⊔ 0) := add_le_add hx1 hx2
    have hadd : (a ⊓ s) + s ≤ w + s := by
      calc (a ⊓ s) + s ≤ (a ⊓ s) + (w + ((s - a) ⊔ 0)) := add_le_add le_rfl hs_le
        _ = w + ((s ⊓ a) + ((s - a) ⊔ 0)) := by rw [inf_comm a s]; abel
        _ = w + s := by rw [inf_add_sub_sup_zero]
    exact le_of_add_le_add_right hadd
  · refine csSup_le (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact inf_le_inf_left a (le_csSup hbdd hx)

private lemma csInf_eq_neg_csSup_neg {G : Type*} [AddCommGroup G]
    [ConditionallyCompleteLattice G] [IsOrderedAddMonoid G] {S : Set G}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    sInf S = -sSup (Neg.neg '' S) := by
  have hneg_ne : (Neg.neg '' S).Nonempty := Set.Nonempty.image _ hne
  have hneg_bdd : BddAbove (Neg.neg '' S) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm hx)⟩
  apply (isGLB_csInf hne hbdd).unique
  have hlub := isLUB_csSup hneg_ne hneg_bdd
  refine ⟨fun x hx ↦ neg_le.mp (hlub.1 ⟨x, hx, rfl⟩), fun b hb ↦ ?_⟩
  exact le_neg.mp (hlub.2 (by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hb hx)))

/-- Dual infinite distributivity law in conditionally complete abelian `ℓ`-groups: binary join
distributes over every existing nonempty bounded-below infimum. -/
theorem sup_sInf_eq_of_conditionallyComplete {G : Type*} [AddCommGroup G]
    [ConditionallyCompleteLattice G] [IsOrderedAddMonoid G] (a : G) {S : Set G}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    a ⊔ sInf S = sInf ((a ⊔ ·) '' S) := by
  have hneg_bdd : BddAbove (Neg.neg '' S) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm hx)⟩
  have hdist := inf_sSup_eq_of_conditionallyComplete (-a) (Set.Nonempty.image _ hne) hneg_bdd
  have himg : ((-a) ⊓ ·) '' (Neg.neg '' S) = Neg.neg '' ((a ⊔ ·) '' S) := by
    ext y; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨a ⊔ x, ⟨x, hx, rfl⟩, neg_sup a x⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨-x, ⟨x, hx, rfl⟩, (neg_sup a x).symm⟩⟩
  have hbdd_sup : BddBelow ((a ⊔ ·) '' S) := ⟨a, by rintro _ ⟨_, _, rfl⟩; exact le_sup_left⟩
  rw [csInf_eq_neg_csSup_neg hne hbdd, csInf_eq_neg_csSup_neg (Set.Nonempty.image _ hne) hbdd_sup,
    ← himg, ← hdist, neg_inf, neg_neg]

/-- Infinite distributivity of `⊓` over nonempty bounded-above suprema in an `ℓu`-frame. -/
theorem LUFrame.inf_sSup_eq (G : LUFrame.{u}) (a : G.carrier) {S : Set G.carrier}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    a ⊓ sSup S = sSup ((a ⊓ ·) '' S) :=
  inf_sSup_eq_of_conditionallyComplete a hne hbdd

/-- Dual infinite distributivity of `⊔` over nonempty bounded-below infima in an `ℓu`-frame. -/
theorem LUFrame.sup_sInf_eq (G : LUFrame.{u}) (a : G.carrier) {S : Set G.carrier}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    a ⊔ sInf S = sInf ((a ⊔ ·) '' S) :=
  sup_sInf_eq_of_conditionallyComplete a hne hbdd

/-- Closed upper ray `M(x) = {a ∈ G | x ≤ a}` in a preordered set `G`. -/
def upperRay {G : Type*} [Preorder G] (x : G) : Set G := {a : G | x ≤ a}

theorem upperRay_def {G : Type*} [Preorder G] (x : G) : upperRay x = Set.Ici x := by rfl

@[simp] theorem mem_upperRay {G : Type*} [Preorder G] {x a : G} :
    a ∈ upperRay x ↔ x ≤ a := by rfl

/-- Closed lower ray `L(x) = {a ∈ G | a ≤ x}` in a preordered set `G`. -/
def lowerRay {G : Type*} [Preorder G] (x : G) : Set G := {a : G | a ≤ x}

theorem lowerRay_def {G : Type*} [Preorder G] (x : G) : lowerRay x = Set.Iic x := by rfl

@[simp] theorem mem_lowerRay {G : Type*} [Preorder G] {x a : G} :
    a ∈ lowerRay x ↔ a ≤ x := by rfl

/-- The interval topology `Topology.interval G` on a preordered set `G` coincides with the
topology generated by taking `{M(x), L(x) | x ∈ G}` as a subbasis for the closed sets. -/
theorem interval_eq_generateFrom_rays (G : Type*) [Preorder G] :
    Topology.interval G =
      TopologicalSpace.generateFrom
        ({s : Set G | ∃ x : G, (upperRay x)ᶜ = s} ∪ {s : Set G | ∃ x : G, (lowerRay x)ᶜ = s}) :=
  Topology.interval_eq_generateFrom G

/-- Every upper ray `M(x)` is closed in `Topology.WithInterval G`. -/
theorem isClosed_upperRay_withInterval {G : Type*} [Preorder G] (x : G) :
    IsClosed (Topology.WithInterval.ofInterval ⁻¹' upperRay x) :=
  isClosed_Ici (a := Topology.WithInterval.toInterval x)

/-- Every lower ray `L(x)` is closed in `Topology.WithInterval G`. -/
theorem isClosed_lowerRay_withInterval {G : Type*} [Preorder G] (x : G) :
    IsClosed (Topology.WithInterval.ofInterval ⁻¹' lowerRay x) :=
  isClosed_Iic (a := Topology.WithInterval.toInterval x)

/-- Closed intervals `[a, b]` are closed in `Topology.WithInterval G`. -/
theorem isClosed_icc_withInterval {G : Type*} [Preorder G] (a b : G) :
    IsClosed (Topology.WithInterval.ofInterval ⁻¹' Set.Icc a b) :=
  Topology.IsInterval.isClosed_Icc
    (Topology.WithInterval.toInterval a) (Topology.WithInterval.toInterval b)

/-- Right group translation `x ↦ x + c` induces a self-homeomorphism of `Topology.WithInterval G`
for any abelian `ℓ`-group `G`. -/
def addRightHomeomorphWithInterval {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (c : G) :
    Topology.WithInterval G ≃ₜ Topology.WithInterval G :=
  OrderIso.toHomeomorphOfIsInterval
    { toEquiv :=
        { toFun x := Topology.WithInterval.toInterval (Topology.WithInterval.ofInterval x + c)
          invFun y := Topology.WithInterval.toInterval (Topology.WithInterval.ofInterval y - c)
          left_inv x := by simp
          right_inv y := by simp }
      map_rel_iff' := by
        intro x y
        change Topology.WithInterval.ofInterval x + c ≤ Topology.WithInterval.ofInterval y + c ↔
          x ≤ y
        rw [add_le_add_iff_right, Topology.WithInterval.ofInterval_le_ofInterval] }

@[simp] theorem addRightHomeomorphWithInterval_apply {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (c : G) (x : Topology.WithInterval G) :
    addRightHomeomorphWithInterval c x =
      Topology.WithInterval.toInterval (Topology.WithInterval.ofInterval x + c) := by rfl

/-! ### 2. Conditional Completeness of `ℓu`-Groups and Object Maps `Γ` and `Φ` -/

/-- For every `ℓu`-frame `G`, its unit interval `Γ(G, u) = Set.Icc (0 : G.carrier) G.unit`
forms an MV-frame (`MVFrameObj`). -/
@[expose] noncomputable def gammaObj (G : LUFrame.{u}) : MVFrameObj.{u} where
  carrier := Set.Icc (0 : G.carrier) G.unit
  mvAlgebra := inferInstance
  completeLattice := inferInstance
  isMVFrame := inferInstance

theorem gammaObj_def (G : LUFrame.{u}) :
    gammaObj G =
      { carrier := Set.Icc (0 : G.carrier) G.unit
        mvAlgebra := inferInstance
        completeLattice := inferInstance
        isMVFrame := inferInstance } :=
  rfl

theorem gammaObj_carrier (G : LUFrame.{u}) :
    (gammaObj G).carrier = Set.Icc (0 : G.carrier) G.unit := rfl

/-- Nonempty suprema in `Γ(G, u) = Set.Icc (0 : G.carrier) G.unit` coincide with suprema in `G`. -/
theorem coe_sSup_icc_of_nonempty {G : LUFrame.{u}}
    {S : Set (Set.Icc (0 : G.carrier) G.unit)} (hS : S.Nonempty) :
    ((sSup S : Set.Icc (0 : G.carrier) G.unit) : G.carrier) = sSup (Subtype.val '' S) :=
  Set.Icc.coe_sSup G.unit_nonneg hS

/-- Nonempty infima in `Γ(G, u) = Set.Icc (0 : G.carrier) G.unit` coincide with infima in `G`. -/
theorem coe_sInf_icc_of_nonempty {G : LUFrame.{u}}
    {S : Set (Set.Icc (0 : G.carrier) G.unit)} (hS : S.Nonempty) :
    ((sInf S : Set.Icc (0 : G.carrier) G.unit) : G.carrier) = sInf (Subtype.val '' S) :=
  Set.Icc.coe_sInf G.unit_nonneg hS

private lemma isLUB_add_of_icc_decomp {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} {S : Set G} {v₁ v₂ : G}
    (hv₁ : IsLUB ((· ⊓ u) '' S) v₁) (hv₂ : IsLUB ((fun x ↦ (x - u) ⊔ 0) '' S) v₂) :
    IsLUB S (v₁ + v₂) := by
  refine ⟨fun x hx ↦ ?_, fun w hw ↦ ?_⟩
  · calc x = (x ⊓ u) + ((x - u) ⊔ 0) := (inf_add_sub_sup_zero x u).symm
      _ ≤ v₁ + v₂ := add_le_add (hv₁.1 ⟨x, hx, rfl⟩) (hv₂.1 ⟨x, hx, rfl⟩)
  · have hw₁ : v₁ ≤ w ⊓ u := hv₁.2 (by rintro _ ⟨x, hx, rfl⟩; exact inf_le_inf_right u (hw hx))
    have hw₂ : v₂ ≤ (w - u) ⊔ 0 :=
      hv₂.2 (by rintro _ ⟨x, hx, rfl⟩; exact sup_le_sup_right (sub_le_sub_right (hw hx) u) 0)
    exact (add_le_add hw₁ hw₂).trans_eq (inf_add_sub_sup_zero w u)

private lemma isLUB_shift_of_mem {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {S : Set G} {s₀ : G} (hs₀ : s₀ ∈ S) {v' : G}
    (hv' : IsLUB ((fun x ↦ (x ⊔ s₀) - s₀) '' S) v') :
    IsLUB S (v' + s₀) := by
  refine ⟨fun x hx ↦ ?_, fun w hw ↦ ?_⟩
  · have hx' : x - s₀ ≤ v' :=
      (sub_le_sub_right le_sup_left s₀).trans (hv'.1 ⟨x, hx, rfl⟩)
    exact sub_le_iff_le_add.mp hx'
  · have hw' : v' ≤ w - s₀ := by
      refine hv'.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact sub_le_sub_right (sup_le (hw hx) (hw hs₀)) s₀
    exact add_le_of_le_sub_right hw'

private lemma subset_icc_nsmul_decomp {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} (hu : 0 ≤ u) {N : ℕ} {S : Set G}
    (hS : S ⊆ Set.Icc 0 ((N + 1) • u)) :
    (· ⊓ u) '' S ⊆ Set.Icc 0 u ∧
      (fun x ↦ (x - u) ⊔ 0) '' S ⊆ Set.Icc 0 (N • u) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨le_inf (hS hx).1 hu, inf_le_right⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx_le : x - u ≤ N • u := by
      rw [sub_le_iff_le_add, ← succ_nsmul]
      exact (hS hx).2
    exact ⟨le_sup_right, sup_le hx_le (nsmul_nonneg hu N)⟩

private lemma exists_isLUB_of_subset_icc_nsmul {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} (hu : 0 ≤ u)
    (hIcc : ∀ {T : Set G}, T.Nonempty → T ⊆ Set.Icc 0 u → ∃ v ∈ Set.Icc 0 u, IsLUB T v) :
    ∀ (N : ℕ) {S : Set G}, S.Nonempty → S ⊆ Set.Icc 0 (N • u) →
      ∃ v ∈ Set.Icc 0 (N • u), IsLUB S v
  | 0, S, ⟨s₀, hs₀⟩, hsub => by
    refine ⟨0, ⟨le_rfl, by simp⟩, fun x hx ↦ ?_, fun w hw ↦ ?_⟩
    · have hx' := hsub hx
      rw [zero_nsmul] at hx'
      exact hx'.2
    · have hs₀_eq : s₀ = 0 := by
        have hs₀' := hsub hs₀
        rw [zero_nsmul] at hs₀'
        exact le_antisymm hs₀'.2 hs₀'.1
      exact hs₀_eq ▸ hw hs₀
  | N + 1, S, hne, hsub => by
    obtain ⟨hsub₁, hsub₂⟩ := subset_icc_nsmul_decomp hu hsub
    obtain ⟨v₁, hv₁_mem, hv₁⟩ := hIcc (Set.Nonempty.image _ hne) hsub₁
    obtain ⟨v₂, hv₂_mem, hv₂⟩ :=
      exists_isLUB_of_subset_icc_nsmul hu hIcc N (Set.Nonempty.image _ hne) hsub₂
    refine ⟨v₁ + v₂, ⟨add_nonneg hv₁_mem.1 hv₂_mem.1, ?_⟩, isLUB_add_of_icc_decomp hv₁ hv₂⟩
    rw [succ_nsmul']
    exact add_le_add hv₁_mem.2 hv₂_mem.2

private lemma exists_isLUB_of_icc {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} (hu : Order.IsStrongOrderUnit u)
    (hIcc : ∀ {T : Set G}, T.Nonempty → T ⊆ Set.Icc 0 u → ∃ v ∈ Set.Icc 0 u, IsLUB T v)
    {S : Set G} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ v : G, IsLUB S v := by
  have ⟨s₀, hs₀⟩ := hne
  have ⟨B, hB⟩ := hbdd
  obtain ⟨hu0, hstrong⟩ := Order.isStrongOrderUnit_iff_exists_le.mp hu
  obtain ⟨N, hN⟩ := hstrong (B - s₀)
  let S' : Set G := (fun x ↦ (x ⊔ s₀) - s₀) '' S
  have hsub' : S' ⊆ Set.Icc 0 (N • u) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨sub_nonneg.mpr le_sup_right, ?_⟩
    exact (sub_le_sub_right (sup_le (hB hx) (hB hs₀)) s₀).trans hN
  obtain ⟨v', _, hv'⟩ :=
    exists_isLUB_of_subset_icc_nsmul hu0 hIcc N (Set.Nonempty.image _ hne) hsub'
  exact ⟨v' + s₀, isLUB_shift_of_mem hs₀ hv'⟩

/-- Existence of least upper bounds in an abelian `ℓu`-group `(G, u)` from an order-compatible
complete lattice structure on `Set.Icc (0 : G) u`. -/
theorem exists_isLUB_of_completeLattice_icc {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} (hu : Order.IsStrongOrderUnit u)
    (cl : CompleteLattice (Set.Icc (0 : G) u))
    (hle : ∀ x y : Set.Icc (0 : G) u, @LE.le _ cl.toLE x y ↔ (x : G) ≤ y)
    {S : Set G} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ v : G, IsLUB S v := by
  have hIcc : ∀ {T : Set G}, T.Nonempty → T ⊆ Set.Icc 0 u → ∃ v ∈ Set.Icc 0 u, IsLUB T v := by
    intro T hT hsub
    let T₀ : Set (Set.Icc (0 : G) u) := {x | (x : G) ∈ T}
    let b₀ : Set.Icc (0 : G) u := @sSup _ cl.toSupSet T₀
    have hb₀_lub : @IsLUB (Set.Icc (0 : G) u) cl.toLE T₀ b₀ :=
      @isLUB_sSup _ cl.toCompleteSemilatticeSup T₀
    refine ⟨b₀.1, b₀.2, fun x hx ↦ ?_, fun w hw ↦ ?_⟩
    · exact (hle ⟨x, hsub hx⟩ b₀).mp (hb₀_lub.1 hx)
    · obtain ⟨t₀, ht₀⟩ := hT
      have hw0 : 0 ≤ w := (hsub ht₀).1.trans (hw ht₀)
      let w₀ : Set.Icc (0 : G) u := ⟨w ⊓ u, le_inf hw0 hu.nonneg, inf_le_right⟩
      have hw₀_ub : ∀ z ∈ T₀, @LE.le _ cl.toLE z w₀ := fun z hz ↦
        (hle z w₀).mpr (le_inf (hw hz) z.2.2)
      exact ((hle b₀ w₀).mp (hb₀_lub.2 hw₀_ub)).trans inf_le_left
  exact exists_isLUB_of_icc hu hIcc hne hbdd

/-- Every abelian `ℓu`-group `(G, u)` whose unit interval `[0, u]` carries an order-compatible
`CompleteLattice` is conditionally complete. Its underlying `Lattice G` agrees definitionally
with the ambient lattice structure on `G`. -/
@[expose, instance_reducible]
noncomputable def conditionallyCompleteLattice_of_completeLattice_icc {G : Type*}
    [AddCommGroup G] [instL : Lattice G] [IsOrderedAddMonoid G] {u : G}
    (hu : Order.IsStrongOrderUnit u) (cl : CompleteLattice (Set.Icc (0 : G) u))
    (hle : ∀ x y : Set.Icc (0 : G) u, @LE.le _ cl.toLE x y ↔ (x : G) ≤ y) :
    ConditionallyCompleteLattice G :=
  @conditionallyCompleteLatticeOfLatticeOfsSup G instL
    ⟨fun S ↦ by
      classical
      exact if h : S.Nonempty ∧ BddAbove S then
        Classical.choose (exists_isLUB_of_completeLattice_icc hu cl hle h.1 h.2)
      else 0⟩
    (fun S hbdd hne ↦ by
      dsimp only [sSup]
      classical
      split_ifs with h
      · exact Classical.choose_spec (exists_isLUB_of_completeLattice_icc hu cl hle h.1 h.2)
      · exact absurd ⟨hne, hbdd⟩ h)

/-- Concrete counterexample on the non-divisible `ℓu`-frame `(ℤ, 2)` showing that for `S = {1, 3}`
and `N = 2` (the least `n ≥ 1` with `S ⊆ [0, n • u]`), the elements
`b_x = sSup {a ∈ [0, 2] | 2 • a ≤ x}` satisfy `b_1 = 0`, `b_3 = 1`, and
`N • (b_1 ⊔ b_3) = 2 ≠ 3 = sSup {1, 3}`. -/
theorem wright_divisibility_step_counterexample_int :
    let u : ℤ := 2
    let N : ℕ := 2
    let b₁ : ℤ := sSup {a : ℤ | a ∈ Set.Icc 0 u ∧ N • a ≤ 1}
    let b₃ : ℤ := sSup {a : ℤ | a ∈ Set.Icc 0 u ∧ N • a ≤ 3}
    (∀ x ∈ ({1, 3} : Set ℤ), x ≤ N • u) ∧
      (¬ ∀ x ∈ ({1, 3} : Set ℤ), x ≤ (1 : ℕ) • u) ∧
      b₁ = 0 ∧ b₃ = 1 ∧ N • (b₁ ⊔ b₃) = 2 ∧ sSup ({1, 3} : Set ℤ) = 3 ∧
      N • (b₁ ⊔ b₃) ≠ sSup ({1, 3} : Set ℤ) := by
  dsimp only
  have hb₁ : sSup {a : ℤ | a ∈ Set.Icc (0 : ℤ) 2 ∧ (2 : ℕ) • a ≤ 1} = 0 := by
    have hset : {a : ℤ | a ∈ Set.Icc (0 : ℤ) 2 ∧ (2 : ℕ) • a ≤ 1} = {0} := by
      ext a
      simp only [Set.mem_ofPred, Set.mem_Icc, nsmul_eq_mul, Nat.cast_ofNat, Set.mem_singleton_iff]
      omega
    rw [hset, csSup_singleton]
  have hb₃ : sSup {a : ℤ | a ∈ Set.Icc (0 : ℤ) 2 ∧ (2 : ℕ) • a ≤ 3} = 1 := by
    have hgr : IsGreatest {a : ℤ | a ∈ Set.Icc (0 : ℤ) 2 ∧ (2 : ℕ) • a ≤ 3} 1 := by
      refine ⟨⟨⟨by omega, by omega⟩, by decide⟩, fun a ha ↦ ?_⟩
      simp only [Set.mem_ofPred, Set.mem_Icc, nsmul_eq_mul, Nat.cast_ofNat] at ha; omega
    exact hgr.isLUB.csSup_eq ⟨0, ⟨by omega, by omega⟩, by decide⟩
  have hsSup : sSup ({1, 3} : Set ℤ) = 3 :=
    (show IsGreatest ({1, 3} : Set ℤ) 3 from
      ⟨by simp, by rintro x (rfl | rfl) <;> omega⟩).isLUB.csSup_eq ⟨1, by simp⟩
  refine ⟨by rintro x (rfl | rfl) <;> decide, fun h ↦ ?_, hb₁, hb₃,
    by rw [hb₁, hb₃]; decide, hsSup, by rw [hb₁, hb₃, hsSup]; decide⟩
  have h3 := h 3 (by simp)
  simp only [one_nsmul] at h3; omega

/-! ### 3. Universal `ℓu`-Group Bridge for Commutative MV-Algebras -/

/-- Underlying Chang–Mundici universal group of a commutative `MVAlgebra M`, obtained as
`PseudoMVAlgebra.UniversalGroup M` via `MVAlgebra.toPseudoMVAlgebra M`. -/
abbrev UniversalGroupMV (M : Type u) [MVAlgebra M] : Type u :=
  @PseudoMVAlgebra.UniversalGroup M (MVAlgebra.toPseudoMVAlgebra M)

/-- Commutative group structure on `UniversalGroupMV M`. -/
@[expose, instance_reducible]
noncomputable def univAddCommGroup (M : Type u) [MVAlgebra M] :
    AddCommGroup (UniversalGroupMV M) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  PseudoMVAlgebra.UniversalGroup.toAddCommGroup mvAdd_comm

/-- Lattice structure on `UniversalGroupMV M`. -/
@[expose, instance_reducible]
noncomputable def univLattice (M : Type u) [MVAlgebra M] :
    Lattice (UniversalGroupMV M) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  inferInstance

/-- Ordered additive monoid compatibility on `UniversalGroupMV M`. -/
theorem univIsOrderedAddMonoid (M : Type u) [MVAlgebra M] :
    @IsOrderedAddMonoid (UniversalGroupMV M)
      (univAddCommGroup M).toAddCommMonoid (univLattice M).toPartialOrder.toPreorder := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  exact @IsOrderedAddMonoid.mk (UniversalGroupMV M)
    (univAddCommGroup M).toAddCommMonoid (univLattice M).toPartialOrder.toPreorder
    (fun _ _ h c ↦ (inferInstance : AddRightMono (UniversalGroupMV M)).elim c h)
    (fun _ _ h c ↦ (inferInstance : AddLeftMono (UniversalGroupMV M)).elim c h)

/-- Distinguished strong order unit `u_M` of `UniversalGroupMV M`. -/
noncomputable abbrev universalUnitMV (M : Type u) [MVAlgebra M] : UniversalGroupMV M :=
  @PseudoMVAlgebra.universalUnit M (MVAlgebra.toPseudoMVAlgebra M)

/-- Nonnegativity `0 ≤ universalUnitMV M`. -/
theorem universalUnitMV_nonneg (M : Type u) [MVAlgebra M] :
    @LE.le (UniversalGroupMV M) (univLattice M).toLE
      (@OfNat.ofNat (UniversalGroupMV M) 0 (@Zero.toOfNat0 _ (univAddCommGroup M).toZero))
      (universalUnitMV M) := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  exact PseudoMVAlgebra.universalUnit_nonneg M

/-- `universalUnitMV M` is a strong order unit of `UniversalGroupMV M`. -/
theorem universalUnitMV_isStrongOrderUnit (M : Type u) [MVAlgebra M] :
    @Order.IsStrongOrderUnit (UniversalGroupMV M)
      (univAddCommGroup M).toAddGroup (univLattice M) (universalUnitMV M) := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  exact PseudoMVAlgebra.isStrongOrderUnit_universalUnit M

/-- Chang–Mundici MV-isomorphism `M ≃_{MV} Set.Icc 0 (universalUnitMV M)` for any commutative
MV-algebra `M`. -/
@[expose] noncomputable def mvEquivUniversalIcc (M : Type u) [MVAlgebra M] :
    let _ : AddCommGroup (UniversalGroupMV M) := univAddCommGroup M
    let _ : Lattice (UniversalGroupMV M) := univLattice M
    let _ : IsOrderedAddMonoid (UniversalGroupMV M) := univIsOrderedAddMonoid M
    let _ : Fact ((0 : UniversalGroupMV M) ≤ universalUnitMV M) := ⟨universalUnitMV_nonneg M⟩
    MVEquiv M (Set.Icc (0 : UniversalGroupMV M) (universalUnitMV M)) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  let _ : AddCommGroup (UniversalGroupMV M) := univAddCommGroup M
  let _ : Lattice (UniversalGroupMV M) := univLattice M
  let _ : IsOrderedAddMonoid (UniversalGroupMV M) := univIsOrderedAddMonoid M
  let _ : Fact ((0 : UniversalGroupMV M) ≤ universalUnitMV M) := ⟨universalUnitMV_nonneg M⟩
  let ev := PseudoMVAlgebra.universalUnitIntervalEquiv M
  { toEquiv := ev.toEquiv.trans UnitIntervalPseudoMV.iccEquiv
    map_mvZero' := by
      change UnitIntervalPseudoMV.iccEquiv (ev 0) = MVAlgebra.mvZero
      rw [map_zero ev]
      exact MVHom.map_mvZero UnitIntervalPseudoMV.iccMVHom
    map_mvNeg' x := by
      change UnitIntervalPseudoMV.iccEquiv (ev.toFun (PseudoMVAlgebra.pNegL x)) = _
      rw [ev.map_pNegL' x]
      exact MVHom.map_mvNeg UnitIntervalPseudoMV.iccMVHom (ev.toFun x)
    map_mvAdd' x y := by
      change UnitIntervalPseudoMV.iccEquiv (ev (x + y)) = _
      rw [map_add ev x y]
      exact MVHom.map_mvAdd UnitIntervalPseudoMV.iccMVHom (ev x) (ev y) }

/-- Complete lattice structure on `[0, universalUnitMV A.carrier]` induced from `A`. -/
@[expose, instance_reducible]
noncomputable def universalIccCompleteLattice (A : MVFrameObj.{u}) :
    let _ : AddCommGroup (UniversalGroupMV A.carrier) := univAddCommGroup A.carrier
    let _ : Lattice (UniversalGroupMV A.carrier) := univLattice A.carrier
    CompleteLattice (Set.Icc (0 : UniversalGroupMV A.carrier) (universalUnitMV A.carrier)) :=
  let _ : AddCommGroup (UniversalGroupMV A.carrier) := univAddCommGroup A.carrier
  let _ : Lattice (UniversalGroupMV A.carrier) := univLattice A.carrier
  let _ : IsOrderedAddMonoid (UniversalGroupMV A.carrier) := univIsOrderedAddMonoid A.carrier
  let _ : Fact ((0 : UniversalGroupMV A.carrier) ≤ universalUnitMV A.carrier) :=
    ⟨universalUnitMV_nonneg A.carrier⟩
  let e := mvEquivUniversalIcc A.carrier
  let oiso : A.carrier ≃o Set.Icc (0 : UniversalGroupMV A.carrier) (universalUnitMV A.carrier) :=
    { toEquiv := e.toEquiv
      map_rel_iff' {x y} := by
        change e x ≤ e y ↔ x ≤ y
        rw [← mvLe_icc_iff, e.map_mvLe_iff, ← IsMVFrame.le_iff] }
  { (inferInstance : Lattice (Set.Icc (0 : UniversalGroupMV A.carrier) (universalUnitMV A.carrier)))
    with
    top := oiso ⊤
    bot := oiso ⊥
    le_top x := oiso.symm_apply_le.mp le_top
    bot_le x := oiso.le_symm_apply.mp bot_le
    sSup S := oiso (sSup (oiso.symm '' S))
    sInf S := oiso (sInf (oiso.symm '' S))
    isLUB_sSup S := by
      refine ⟨fun x hx ↦ oiso.symm_apply_le.mp (le_sSup (Set.mem_image_of_mem oiso.symm hx)),
        fun b hb ↦ oiso.le_symm_apply.mp (sSup_le ?_)⟩
      rintro _ ⟨x, hx, rfl⟩; exact oiso.symm.monotone (hb hx)
    isGLB_sInf S := by
      refine ⟨fun x hx ↦ oiso.le_symm_apply.mp (sInf_le (Set.mem_image_of_mem oiso.symm hx)),
        fun b hb ↦ oiso.symm_apply_le.mp (le_sInf ?_)⟩
      rintro _ ⟨x, hx, rfl⟩; exact oiso.symm.monotone (hb hx) }

/-- Conditionally complete lattice structure on `UniversalGroupMV A.carrier` for an MV-frame `A`. -/
@[expose, instance_reducible]
noncomputable def phiCondCompleteLattice (A : MVFrameObj.{u}) :
    ConditionallyCompleteLattice (UniversalGroupMV A.carrier) :=
  @conditionallyCompleteLattice_of_completeLattice_icc (UniversalGroupMV A.carrier)
    (univAddCommGroup A.carrier) (univLattice A.carrier) (univIsOrderedAddMonoid A.carrier)
    (universalUnitMV A.carrier) (universalUnitMV_isStrongOrderUnit A.carrier)
    (universalIccCompleteLattice A) (fun _ _ ↦ Iff.rfl)

/-- For every MV-frame `A`, its Chang–Mundici universal group `Φ(A)` forms an `ℓu`-frame
(`LUFrame`). -/
@[expose] noncomputable def phiObj (A : MVFrameObj.{u}) : LUFrame.{u} where
  carrier := UniversalGroupMV A.carrier
  addCommGroup := univAddCommGroup A.carrier
  condCompleteLattice := phiCondCompleteLattice A
  isOrderedAddMonoid := univIsOrderedAddMonoid A.carrier
  unit := universalUnitMV A.carrier
  unit_nonneg := universalUnitMV_nonneg A.carrier
  isStrongOrderUnit := universalUnitMV_isStrongOrderUnit A.carrier

theorem phiObj_carrier (A : MVFrameObj.{u}) :
    (phiObj A).carrier = UniversalGroupMV A.carrier := rfl

theorem phiObj_unit (A : MVFrameObj.{u}) :
    (phiObj A).unit = universalUnitMV A.carrier := rfl

/-- Canonical MV-isomorphism `A.carrier ≃_{MV} Γ(Φ(A))` identifying any MV-frame `A` with the unit
interval `Set.Icc (0 : (phiObj A).carrier) (phiObj A).unit`. -/
@[expose] noncomputable def mvEquivGammaPhi (A : MVFrameObj.{u}) :
    MVEquiv A.carrier (Set.Icc (0 : (phiObj A).carrier) (phiObj A).unit) :=
  mvEquivUniversalIcc A.carrier

private def mvHomToUnitIntervalPseudoMVHom {M : Type*} [MVAlgebra M]
    {H : Type*} [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H] {v : H} [Fact (0 ≤ v)]
    (ψ : MVHom M (Set.Icc (0 : H) v)) :
    @PseudoMVHom M (UnitIntervalPseudoMV H v) (MVAlgebra.toPseudoMVAlgebra M) inferInstance :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  let uHom : MVHom M (UnitIntervalPseudoMV H v) := UnitIntervalPseudoMV.ofIccMVHom.comp ψ
  { toFun := uHom
    map_zero' := uHom.map_mvZero
    map_add' := uHom.map_mvAdd
    map_pNegL' := uHom.map_mvNeg
    map_pNegR' x := by
      change uHom (mvNeg x) = PseudoMVAlgebra.pNegR (uHom x)
      rw [uHom.map_mvNeg]
      exact UnitIntervalPseudoMV.ext (by
        rw [UnitIntervalPseudoMV.val_mvNeg, UnitIntervalPseudoMV.val_pNegR,
          sub_eq_add_neg, add_comm]) }

private noncomputable def liftMVHomPhi (A : MVFrameObj.{u}) (H : LUFrame.{u})
    (ψ : MVHom A.carrier (Set.Icc (0 : H.carrier) H.unit)) :
    UnitalLatticeAddMonoidHom (phiObj A).carrier H.carrier (phiObj A).unit H.unit :=
  let _ : PseudoMVAlgebra A.carrier := MVAlgebra.toPseudoMVAlgebra A.carrier
  PseudoMVAlgebra.UniversalGroup.liftUnitalHom (mvHomToUnitIntervalPseudoMVHom ψ)

private lemma liftMVHomPhi_icc (A : MVFrameObj.{u}) (H : LUFrame.{u})
    (ψ : MVHom A.carrier (Set.Icc (0 : H.carrier) H.unit)) (x : A.carrier) :
    liftMVHomPhi A H ψ (mvEquivGammaPhi A x).1 = (ψ x).1 := by
  let _ : PseudoMVAlgebra A.carrier := MVAlgebra.toPseudoMVAlgebra A.carrier
  exact PseudoMVAlgebra.UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv
    (mvHomToUnitIntervalPseudoMVHom ψ) x

private lemma liftMVHomPhi_unique (A : MVFrameObj.{u}) (H : LUFrame.{u})
    (ψ : MVHom A.carrier (Set.Icc (0 : H.carrier) H.unit))
    (g : UnitalLatticeAddMonoidHom (phiObj A).carrier H.carrier (phiObj A).unit H.unit)
    (hg : ∀ x : A.carrier, g (mvEquivGammaPhi A x).1 = (ψ x).1) :
    g = liftMVHomPhi A H ψ := by
  let _ : PseudoMVAlgebra A.carrier := MVAlgebra.toPseudoMVAlgebra A.carrier
  exact PseudoMVAlgebra.UniversalGroup.liftUnitalHom_unique
    (mvHomToUnitIntervalPseudoMVHom ψ) fun x ↦ hg x

private lemma orderIso_map_sSup_image {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) (S : Set α) :
    e (sSup S) = sSup (e '' S) := by
  rw [e.map_sSup, sSup_image]

/-! ### 4. Morphism Correspondence (`Γ(f)` and `Φ(φ)`) -/

/-- Every `MVFrameHom` also preserves arbitrary infima by De Morgan negation duality, so it is a
complete MV-homomorphism (`IsCompleteMVHom`). -/
theorem MVFrameHom.map_sInf {A B : MVFrameObj.{u}} (f : MVFrameHom A B) (S : Set A.carrier) :
    f (sInf S) = sInf (f '' S) := by
  rw [IsMVFrame.sInf_eq_mvNeg_sSup_mvNeg, f.toMVHom.map_mvNeg, f.map_sSup,
    IsMVFrame.sInf_eq_mvNeg_sSup_mvNeg]
  congr 2
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, (f.toMVHom.map_mvNeg x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨mvNeg x, ⟨x, hx, rfl⟩, f.toMVHom.map_mvNeg x⟩

theorem MVFrameHom.isCompleteMVHom {A B : MVFrameObj.{u}} (f : MVFrameHom A B) :
    IsCompleteMVHom f.toMVHom :=
  isCompleteMVHom_iff.mpr ⟨f.map_sSup, f.map_sInf⟩

/-- Identity morphism in `MV-Frm`. -/
def MVFrameHom.id (A : MVFrameObj.{u}) : MVFrameHom A A where
  toMVHom := MVHom.id A.carrier
  map_sSup' S := by simp

@[simp] theorem MVFrameHom.id_apply {A : MVFrameObj.{u}} (x : A.carrier) :
    MVFrameHom.id A x = x := by
  rfl

/-- Composition of morphisms in `MV-Frm`. -/
def MVFrameHom.comp {A B C : MVFrameObj.{u}} (g : MVFrameHom B C) (f : MVFrameHom A B) :
    MVFrameHom A C where
  toMVHom := g.toMVHom.comp f.toMVHom
  map_sSup' S := by
    change g (f (sSup S)) = sSup ((fun x ↦ g (f x)) '' S)
    rw [f.map_sSup, g.map_sSup, Set.image_image]

@[simp] theorem MVFrameHom.comp_apply {A B C : MVFrameObj.{u}}
    (g : MVFrameHom B C) (f : MVFrameHom A B) (x : A.carrier) :
    (g.comp f) x = g (f x) := by
  rfl

/-- Every `LUFrameHom` also preserves infima of nonempty bounded-below subsets by group negation
duality. -/
theorem LUFrameHom.map_sInf {G H : LUFrame.{u}} (f : LUFrameHom G H) {S : Set G.carrier}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    f (sInf S) = sInf (f '' S) := by
  have hneg_bdd : BddAbove (Neg.neg '' S) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm hx)⟩
  have himg : f '' (Neg.neg '' S) = Neg.neg '' (f '' S) := by
    ext y; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
              exact ⟨f x, ⟨x, hx, rfl⟩, (map_neg f.toUnitalHom x).symm⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨-x, ⟨x, hx, rfl⟩, map_neg f.toUnitalHom x⟩⟩
  have hbdd_f : BddBelow (f '' S) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨f m, by rintro _ ⟨x, hx, rfl⟩; exact OrderHomClass.mono f.toUnitalHom (hm hx)⟩
  change f.toUnitalHom (sInf S) = sInf (f '' S)
  rw [csInf_eq_neg_csSup_neg hne hbdd, map_neg f.toUnitalHom,
    f.map_sSup (Set.Nonempty.image _ hne) hneg_bdd, himg,
    csInf_eq_neg_csSup_neg (Set.Nonempty.image f hne) hbdd_f]

/-- Identity morphism in `ℓu-Frm`. -/
def LUFrameHom.id (G : LUFrame.{u}) : LUFrameHom G G where
  toUnitalHom := UnitalLatticeAddMonoidHom.id G.carrier G.unit
  map_sSup' S _ _ := by simp [UnitalLatticeAddMonoidHom.id_def]

@[simp] theorem LUFrameHom.id_apply {G : LUFrame.{u}} (x : G.carrier) :
    LUFrameHom.id G x = x := by rfl

/-- Composition of morphisms in `ℓu-Frm`. -/
def LUFrameHom.comp {G H K : LUFrame.{u}} (g : LUFrameHom H K) (f : LUFrameHom G H) :
    LUFrameHom G K where
  toUnitalHom := g.toUnitalHom.comp f.toUnitalHom
  map_sSup' S hne hbdd := by
    have hbdd_f : BddAbove (f '' S) := by
      obtain ⟨B, hB⟩ := hbdd
      exact ⟨f B, by rintro _ ⟨x, hx, rfl⟩; exact OrderHomClass.mono f.toUnitalHom (hB hx)⟩
    change g (f (sSup S)) = sSup ((fun x ↦ g (f x)) '' S)
    rw [f.map_sSup hne hbdd, g.map_sSup (Set.Nonempty.image f hne) hbdd_f, Set.image_image]

@[simp] theorem LUFrameHom.comp_apply {G H K : LUFrame.{u}}
    (g : LUFrameHom H K) (f : LUFrameHom G H) (x : G.carrier) :
    (g.comp f) x = g (f x) := by rfl

/-- Restricting an `ℓu`-frame morphism `f : G → H` to the unit interval `Γ(G) = [0, u_G]` yields
an MV-frame homomorphism `Γ(f) : Γ(G) → Γ(H)`. -/
noncomputable def gammaMap {G H : LUFrame.{u}} (f : LUFrameHom G H) :
    MVFrameHom (gammaObj G) (gammaObj H) :=
  let gHom : MVHom (Set.Icc (0 : G.carrier) G.unit) (Set.Icc (0 : H.carrier) H.unit) :=
    { toFun x :=
        ⟨f x.1,
         (map_zero f.toUnitalHom).symm.trans_le (OrderHomClass.mono f.toUnitalHom x.2.1),
         (OrderHomClass.mono f.toUnitalHom x.2.2).trans_eq f.toUnitalHom.map_unit⟩
      map_mvZero' := Subtype.ext (map_zero f.toUnitalHom)
      map_mvNeg' x := Subtype.ext <| by
        change f.toUnitalHom (G.unit - x.1) = H.unit - f.toUnitalHom x.1
        rw [map_sub f.toUnitalHom, f.toUnitalHom.map_unit]
      map_mvAdd' x y := Subtype.ext <| by
        change f.toUnitalHom ((x.1 + y.1) ⊓ G.unit) =
          (f.toUnitalHom x.1 + f.toUnitalHom y.1) ⊓ H.unit
        rw [map_inf f.toUnitalHom, map_add f.toUnitalHom, f.toUnitalHom.map_unit] }
  { toMVHom := gHom
    map_sSup' S := by
      let S₀ : Set (Set.Icc (0 : G.carrier) G.unit) := S
      change gHom (sSup S₀) = sSup (gHom '' S₀)
      by_cases hS : S₀.Nonempty
      · apply Subtype.ext
        have hsub_bdd : BddAbove (Subtype.val '' S₀) :=
          ⟨G.unit, by rintro _ ⟨x, _, rfl⟩; exact x.2.2⟩
        have hLHS : f.toUnitalHom ((sSup S₀ : Set.Icc (0 : G.carrier) G.unit) : G.carrier) =
            sSup (f '' (Subtype.val '' S₀)) := by
          rw [Set.Icc.coe_sSup G.unit_nonneg hS]
          exact f.map_sSup (Set.Nonempty.image _ hS) hsub_bdd
        have hRHS : ((sSup (gHom '' S₀) : Set.Icc (0 : H.carrier) H.unit) : H.carrier) =
            sSup (f '' (Subtype.val '' S₀)) := by
          rw [Set.Icc.coe_sSup H.unit_nonneg (Set.Nonempty.image gHom hS)]
          congr 1; ext y; simp only [Set.mem_image]
          exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩,
            by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨gHom x, ⟨x, hx, rfl⟩, rfl⟩⟩
        exact hLHS.trans hRHS.symm
      · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty, sSup_empty, sSup_empty]
        exact Subtype.ext (map_zero f.toUnitalHom) }

@[simp] theorem coe_gammaMap_apply {G H : LUFrame.{u}} (f : LUFrameHom G H)
    (x : (gammaObj G).carrier) :
    Subtype.val (gammaMap f x) = f (Subtype.val x) := by rfl

@[simp] theorem gammaMap_id (G : LUFrame.{u}) :
    gammaMap (LUFrameHom.id G) = MVFrameHom.id (gammaObj G) := by
  ext x; exact Subtype.ext rfl

@[simp] theorem gammaMap_comp {G H K : LUFrame.{u}} (g : LUFrameHom H K) (f : LUFrameHom G H) :
    gammaMap (g.comp f) = (gammaMap g).comp (gammaMap f) := by
  ext x; exact Subtype.ext rfl

/-- Any unital `ℓ`-group homomorphism `f : (G, u) → (H, v)` between `ℓu`-frames whose restriction
to `[0, u]` preserves all nonempty suprema automatically preserves suprema of all nonempty
bounded-above subsets of `G`. -/
theorem map_sSup_of_map_sSup_icc {G H : LUFrame.{u}}
    (f : UnitalLatticeAddMonoidHom G.carrier H.carrier G.unit H.unit)
    (hf_icc : ∀ {T : Set G.carrier}, T.Nonempty → T ⊆ Set.Icc 0 G.unit →
      f (sSup T) = sSup (f '' T))
    {S : Set G.carrier} (hne : S.Nonempty) (hbdd : BddAbove S) :
    f (sSup S) = sSup (f '' S) := by
  have hnsmul : ∀ (N : ℕ) {T : Set G.carrier}, T.Nonempty → T ⊆ Set.Icc 0 (N • G.unit) →
      f (sSup T) = sSup (f '' T) := by
    intro N
    induction N with
    | zero =>
      intro T ⟨t₀, ht₀⟩ hsub
      have hmem0 : ∀ {x}, x ∈ T → x = 0 := fun hx ↦ by
        have hx' := hsub hx
        rw [zero_nsmul] at hx'
        exact le_antisymm hx'.2 hx'.1
      have hTeq : T = {0} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hmem0 ht₀ ▸ ht₀, fun _ hx ↦ hmem0 hx⟩
      rw [hTeq, Set.image_singleton, csSup_singleton, csSup_singleton, map_zero]
    | succ N ih =>
      intro T hT hsub
      obtain ⟨hsub₁, hsub₂⟩ := subset_icc_nsmul_decomp G.unit_nonneg hsub
      set T₁ := (· ⊓ G.unit) '' T
      set T₂ := (fun x ↦ (x - G.unit) ⊔ 0) '' T
      have hT₁ : T₁.Nonempty := Set.Nonempty.image _ hT
      have hT₂ : T₂.Nonempty := Set.Nonempty.image _ hT
      have hbdd₁ : BddAbove T₁ := ⟨G.unit, fun _ hx ↦ (hsub₁ hx).2⟩
      have hbdd₂ : BddAbove T₂ := ⟨N • G.unit, fun _ hx ↦ (hsub₂ hx).2⟩
      have hlubT : IsLUB T (sSup T₁ + sSup T₂) :=
        isLUB_add_of_icc_decomp (isLUB_csSup hT₁ hbdd₁) (isLUB_csSup hT₂ hbdd₂)
      have hbddT : BddAbove T := ⟨(N + 1) • G.unit, fun _ hx ↦ (hsub hx).2⟩
      have hsSupT : sSup T = sSup T₁ + sSup T₂ :=
        (isLUB_csSup hT hbddT).unique hlubT
      have himg₁ : f '' T₁ = (· ⊓ H.unit) '' (f '' T) := by
        ext y
        simp only [T₁, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨f x, ⟨x, hx, rfl⟩, by rw [map_inf f, f.map_unit]⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x ⊓ G.unit, ⟨x, hx, rfl⟩, by rw [map_inf f, f.map_unit]⟩
      have himg₂ : f '' T₂ = (fun y ↦ (y - H.unit) ⊔ 0) '' (f '' T) := by
        ext y
        simp only [T₂, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨f x, ⟨x, hx, rfl⟩, by rw [map_sup f, map_sub f, map_zero f, f.map_unit]⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨(x - G.unit) ⊔ 0, ⟨x, hx, rfl⟩,
            by rw [map_sup f, map_sub f, map_zero f, f.map_unit]⟩
      have hbdd_f₁ : BddAbove ((· ⊓ H.unit) '' (f '' T)) :=
        ⟨H.unit, by rintro _ ⟨_, _, rfl⟩; exact inf_le_right⟩
      have hbdd_f₂ : BddAbove ((fun y ↦ (y - H.unit) ⊔ 0) '' (f '' T)) := by
        rw [← himg₂]
        exact ⟨f (N • G.unit), by
          rintro _ ⟨x, hx, rfl⟩
          exact OrderHomClass.mono f (hsub₂ hx).2⟩
      have hlub_fT : IsLUB (f '' T)
          (sSup ((· ⊓ H.unit) '' (f '' T)) + sSup ((fun y ↦ (y - H.unit) ⊔ 0) '' (f '' T))) :=
        isLUB_add_of_icc_decomp
          (isLUB_csSup (Set.Nonempty.image _ (Set.Nonempty.image f hT)) hbdd_f₁)
          (isLUB_csSup (Set.Nonempty.image _ (Set.Nonempty.image f hT)) hbdd_f₂)
      have hbdd_fT : BddAbove (f '' T) := ⟨_, hlub_fT.1⟩
      rw [hsSupT, map_add f, hf_icc hT₁ hsub₁, ih hT₂ hsub₂, himg₁, himg₂,
        (isLUB_csSup (Set.Nonempty.image f hT) hbdd_fT).unique hlub_fT]
  have ⟨s₀, hs₀⟩ := hne
  have ⟨B, hB⟩ := hbdd
  obtain ⟨_, hstrong⟩ := Order.isStrongOrderUnit_iff_exists_le.mp G.isStrongOrderUnit
  obtain ⟨N, hN⟩ := hstrong (B - s₀)
  let S' : Set G.carrier := (fun x ↦ (x ⊔ s₀) - s₀) '' S
  have hS' : S'.Nonempty := Set.Nonempty.image _ hne
  have hsub' : S' ⊆ Set.Icc 0 (N • G.unit) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨sub_nonneg.mpr le_sup_right,
      (sub_le_sub_right (sup_le (hB hx) (hB hs₀)) s₀).trans hN⟩
  have hbdd' : BddAbove S' := ⟨N • G.unit, fun _ hx ↦ (hsub' hx).2⟩
  have hlubS : IsLUB S (sSup S' + s₀) :=
    isLUB_shift_of_mem hs₀ (isLUB_csSup hS' hbdd')
  have hsSupS : sSup S = sSup S' + s₀ := (isLUB_csSup hne hbdd).unique hlubS
  have himg' : f '' S' = (fun y ↦ (y ⊔ f s₀) - f s₀) '' (f '' S) := by
    ext y
    simp only [S', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, by rw [map_sub f, map_sup f]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(x ⊔ s₀) - s₀, ⟨x, hx, rfl⟩, by rw [map_sub f, map_sup f]⟩
  have hbdd_f' : BddAbove ((fun y ↦ (y ⊔ f s₀) - f s₀) '' (f '' S)) := by
    rw [← himg']
    exact ⟨f (N • G.unit), by
      rintro _ ⟨x, hx, rfl⟩
      exact OrderHomClass.mono f (hsub' hx).2⟩
  have hlub_fS : IsLUB (f '' S)
      (sSup ((fun y ↦ (y ⊔ f s₀) - f s₀) '' (f '' S)) + f s₀) :=
    isLUB_shift_of_mem (Set.mem_image_of_mem f hs₀)
      (isLUB_csSup (Set.Nonempty.image _ (Set.Nonempty.image f hne)) hbdd_f')
  have hbdd_fS : BddAbove (f '' S) := ⟨_, hlub_fS.1⟩
  rw [hsSupS, map_add f, hnsmul N hS' hsub', himg',
    (isLUB_csSup (Set.Nonempty.image f hne) hbdd_fS).unique hlub_fS]

/-- Every MV-frame homomorphism `φ : A → B` lifts uniquely to an `ℓu`-frame morphism
`Φ(φ) : Φ(A) → Φ(B)`. -/
noncomputable def phiMap {A B : MVFrameObj.{u}} (φ : MVFrameHom A B) :
    LUFrameHom (phiObj A) (phiObj B) where
  toUnitalHom := liftMVHomPhi A (phiObj B) ((mvEquivGammaPhi B).toMVHom.comp φ.toMVHom)
  map_sSup' S hne hbdd := by
    let eA := mvEquivGammaPhi A
    let eB := mvEquivGammaPhi B
    let ψ : MVHom A.carrier (Set.Icc (0 : (phiObj B).carrier) (phiObj B).unit) :=
      eB.toMVHom.comp φ.toMVHom
    let f := liftMVHomPhi A (phiObj B) ψ
    have hf_val : ∀ x : A.carrier, f (eA x).1 = (eB (φ x)).1 := liftMVHomPhi_icc A (phiObj B) ψ
    refine map_sSup_of_map_sSup_icc f (fun {T} hT hsub ↦ ?_) hne hbdd
    let T₀ : Set (Set.Icc (0 : (phiObj A).carrier) (phiObj A).unit) := {z | z.1 ∈ T}
    have hT₀_ne : T₀.Nonempty := by
      obtain ⟨t, ht⟩ := hT
      exact ⟨⟨t, hsub ht⟩, ht⟩
    have hT_img : Subtype.val '' T₀ = T := by
      ext x
      exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hx ↦ ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
    let S_A : Set A.carrier := eA.symm '' T₀
    have hSA_eq : eA.orderIso '' S_A = T₀ := by
      ext z
      simp only [S_A, Set.mem_image, MVEquiv.orderIso_apply]
      exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact (eA.apply_symm_apply w).symm ▸ hw,
        fun hz ↦ ⟨eA.symm z, ⟨z, hz, rfl⟩, eA.apply_symm_apply z⟩⟩
    have hsSup_T₀ : sSup T₀ = eA (sSup S_A) := by
      rw [← hSA_eq, ← orderIso_map_sSup_image]
      rfl
    have hsSup_T : sSup T = (eA (sSup S_A)).1 := by
      rw [← hT_img, ← coe_sSup_icc_of_nonempty (G := phiObj A) hT₀_ne, hsSup_T₀]
    have hf_img : f '' T = Subtype.val '' (eB.orderIso '' (φ '' S_A)) := by
      ext y
      simp only [S_A, T₀, Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        let z₀ : Set.Icc (0 : (phiObj A).carrier) (phiObj A).unit := ⟨x, hsub hx⟩
        refine ⟨eB (φ (eA.symm z₀)),
          ⟨φ (eA.symm z₀), ⟨eA.symm z₀, ⟨z₀, hx, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        have h1 : f (eA (eA.symm z₀)).1 = (eB (φ (eA.symm z₀))).1 := hf_val (eA.symm z₀)
        have h2 : (eA (eA.symm z₀)).1 = x := congrArg Subtype.val (eA.apply_symm_apply z₀)
        exact h1.symm.trans (congrArg f h2)
      · rintro ⟨_, ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨z.1, hz, ?_⟩
        have h1 : f (eA (eA.symm z)).1 = (eB (φ (eA.symm z))).1 := hf_val (eA.symm z)
        have h2 : (eA (eA.symm z)).1 = z.1 := congrArg Subtype.val (eA.apply_symm_apply z)
        exact (congrArg f h2).symm.trans h1
    have hB_ne : (eB.orderIso '' (φ '' S_A)).Nonempty :=
      Set.Nonempty.image eB.orderIso (Set.Nonempty.image φ (Set.Nonempty.image eA.symm hT₀_ne))
    have hB_sup := coe_sSup_icc_of_nonempty (G := phiObj B) hB_ne
    have hB_ord : eB (sSup (φ '' S_A)) = sSup (eB.orderIso '' (φ '' S_A)) :=
      orderIso_map_sSup_image eB.orderIso (φ '' S_A)
    rw [hsSup_T, hf_val (sSup S_A), φ.map_sSup S_A, hf_img, ← hB_sup, ← hB_ord]

@[simp] theorem phiMap_mvEquivGammaPhi {A B : MVFrameObj.{u}} (φ : MVFrameHom A B)
    (x : A.carrier) :
    phiMap φ (mvEquivGammaPhi A x).1 = (mvEquivGammaPhi B (φ x)).1 := by
  exact liftMVHomPhi_icc A (phiObj B) ((mvEquivGammaPhi B).toMVHom.comp φ.toMVHom) x

@[simp] theorem phiMap_id (A : MVFrameObj.{u}) :
    phiMap (MVFrameHom.id A) = LUFrameHom.id (phiObj A) := by
  ext g
  have heq : (LUFrameHom.id (phiObj A)).toUnitalHom = (phiMap (MVFrameHom.id A)).toUnitalHom :=
    liftMVHomPhi_unique A (phiObj A) ((mvEquivGammaPhi A).toMVHom.comp (MVHom.id A.carrier))
      (LUFrameHom.id (phiObj A)).toUnitalHom fun _ ↦ rfl
  exact DFunLike.congr_fun heq.symm g

@[simp] theorem phiMap_comp {A B C : MVFrameObj.{u}}
    (ψ : MVFrameHom B C) (φ : MVFrameHom A B) :
    phiMap (ψ.comp φ) = (phiMap ψ).comp (phiMap φ) := by
  ext g
  have heq : ((phiMap ψ).comp (phiMap φ)).toUnitalHom = (phiMap (ψ.comp φ)).toUnitalHom :=
    liftMVHomPhi_unique A (phiObj C)
      ((mvEquivGammaPhi C).toMVHom.comp (ψ.toMVHom.comp φ.toMVHom))
      ((phiMap ψ).comp (phiMap φ)).toUnitalHom fun x ↦ by
        change phiMap ψ (phiMap φ (mvEquivGammaPhi A x).1) = (mvEquivGammaPhi C (ψ (φ x))).1
        rw [phiMap_mvEquivGammaPhi, phiMap_mvEquivGammaPhi]
  exact DFunLike.congr_fun heq.symm g

/-! ### 5. Categories `MV-Frm` and `ℓu-Frm` and Categorical Equivalence -/

/-- Category structure on `MVFrameObj.{u}` (`MV-Frm`), with morphisms `MVFrameHom`. -/
instance instCategoryMVFrameObj : Category MVFrameObj.{u} where
  Hom := MVFrameHom
  id := MVFrameHom.id
  comp f g := MVFrameHom.comp g f
  id_comp _ := by ext x; simp
  comp_id _ := by ext x; simp
  assoc _ _ _ := by ext x; simp

@[simp] theorem mvFrameCategory_id_apply {A : MVFrameObj.{u}} (x : A.carrier) :
    (𝟙 A : MVFrameHom A A).toMVHom x = x := by
  rfl

@[simp] theorem mvFrameCategory_comp_apply {A B C : MVFrameObj.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (x : A.carrier) :
    (f ≫ g).toMVHom x = g.toMVHom (f.toMVHom x) := by
  rfl

/-- Category structure on `LUFrame.{u}` (`ℓu-Frm`), with morphisms `LUFrameHom`. -/
instance instCategoryLUFrame : Category LUFrame.{u} where
  Hom := LUFrameHom
  id := LUFrameHom.id
  comp f g := LUFrameHom.comp g f
  id_comp _ := by ext x; simp
  comp_id _ := by ext x; simp
  assoc _ _ _ := by ext x; simp

@[simp] theorem luFrameCategory_id_apply {G : LUFrame.{u}} (x : G.carrier) :
    (𝟙 G : LUFrameHom G G).toUnitalHom x = x := by
  rfl

@[simp] theorem luFrameCategory_comp_apply {G H K : LUFrame.{u}}
    (f : G ⟶ H) (g : H ⟶ K) (x : G.carrier) :
    (f ≫ g).toUnitalHom x = g.toUnitalHom (f.toUnitalHom x) := by rfl

/-- Unit-interval functor `Γ : ℓu-Frm ⥤ MV-Frm` (`LUFrame.{u} ⥤ MVFrameObj.{u}`). -/
@[expose] noncomputable def gammaFunctor : LUFrame.{u} ⥤ MVFrameObj.{u} where
  obj := gammaObj
  map := gammaMap
  map_id := gammaMap_id
  map_comp f g := gammaMap_comp g f

@[simp] theorem gammaFunctor_obj (G : LUFrame.{u}) : gammaFunctor.obj G = gammaObj G := rfl

@[simp] theorem gammaFunctor_map {G H : LUFrame.{u}} (f : G ⟶ H) :
    gammaFunctor.map f = gammaMap f := rfl

/-- Chang–Mundici universal-group functor `Φ : MV-Frm ⥤ ℓu-Frm`
(`MVFrameObj.{u} ⥤ LUFrame.{u}`). -/
@[expose] noncomputable def phiFunctor : MVFrameObj.{u} ⥤ LUFrame.{u} where
  obj := phiObj
  map := phiMap
  map_id := phiMap_id
  map_comp φ ψ := phiMap_comp ψ φ

@[simp] theorem phiFunctor_obj (A : MVFrameObj.{u}) : phiFunctor.obj A = phiObj A := rfl

@[simp] theorem phiFunctor_map {A B : MVFrameObj.{u}} (φ : A ⟶ B) :
    phiFunctor.map φ = phiMap φ := rfl

private noncomputable def unitPseudoMVHom (G : LUFrame.{u}) :
    PseudoMVHom (UnitIntervalPseudoMV G.carrier G.unit)
      (UnitIntervalPseudoMV (phiObj (gammaObj G)).carrier (phiObj (gammaObj G)).unit) :=
  let uHom : MVHom (UnitIntervalPseudoMV G.carrier G.unit)
      (UnitIntervalPseudoMV (phiObj (gammaObj G)).carrier (phiObj (gammaObj G)).unit) :=
    UnitIntervalPseudoMV.ofIccMVHom.comp
      ((mvEquivGammaPhi (gammaObj G)).toMVHom.comp UnitIntervalPseudoMV.iccMVHom)
  { toFun := uHom
    map_zero' := uHom.map_mvZero
    map_add' := uHom.map_mvAdd
    map_pNegL' := uHom.map_mvNeg
    map_pNegR' x := by
      have h1 : PseudoMVAlgebra.pNegR x = mvNeg x :=
        UnitIntervalPseudoMV.ext (by
          rw [UnitIntervalPseudoMV.val_pNegR, UnitIntervalPseudoMV.val_mvNeg,
            sub_eq_add_neg, add_comm])
      have h2 : PseudoMVAlgebra.pNegR (uHom x) = mvNeg (uHom x) :=
        UnitIntervalPseudoMV.ext (by
          rw [UnitIntervalPseudoMV.val_pNegR, UnitIntervalPseudoMV.val_mvNeg,
            sub_eq_add_neg, add_comm])
      rw [h1, h2, uHom.map_mvNeg] }

private noncomputable def unitHomUnital (G : LUFrame.{u}) :
    UnitalLatticeAddMonoidHom G.carrier (phiObj (gammaObj G)).carrier
      G.unit (phiObj (gammaObj G)).unit :=
  UnitIntervalPseudoMV.liftUnitalHom G.isStrongOrderUnit (unitPseudoMVHom G)

private lemma unitHomUnital_icc (G : LUFrame.{u}) (x : (gammaObj G).carrier) :
    unitHomUnital G (Subtype.val x) = (mvEquivGammaPhi (gammaObj G) x).1 :=
  let x₀ : Set.Icc (0 : G.carrier) G.unit := x
  UnitIntervalPseudoMV.liftUnitalHom_val G.isStrongOrderUnit (unitPseudoMVHom G)
    ⟨x₀.1, x₀.2.1, x₀.2.2⟩

private noncomputable def unitInvUnital (G : LUFrame.{u}) :
    UnitalLatticeAddMonoidHom (phiObj (gammaObj G)).carrier G.carrier
      (phiObj (gammaObj G)).unit G.unit :=
  liftMVHomPhi (gammaObj G) G (MVHom.id (Set.Icc (0 : G.carrier) G.unit))

private lemma unitInvUnital_icc (G : LUFrame.{u}) (x : (gammaObj G).carrier) :
    unitInvUnital G (mvEquivGammaPhi (gammaObj G) x).1 = Subtype.val x :=
  liftMVHomPhi_icc (gammaObj G) G (MVHom.id (Set.Icc (0 : G.carrier) G.unit)) x

private lemma unitInv_comp_unitHom (G : LUFrame.{u}) :
    (unitInvUnital G).comp (unitHomUnital G) =
      UnitalLatticeAddMonoidHom.id G.carrier G.unit := by
  apply UnitIntervalPseudoMV.unitalLatticeAddMonoidHom_ext_of_mapHom G.isStrongOrderUnit
  ext x
  let x₀ : (gammaObj G).carrier := ⟨x.val, x.val_nonneg, x.val_le_unit⟩
  change unitInvUnital G (unitHomUnital G (Subtype.val x₀)) = Subtype.val x₀
  rw [unitHomUnital_icc G x₀, unitInvUnital_icc G x₀]

private lemma unitHom_comp_unitInv (G : LUFrame.{u}) :
    (unitHomUnital G).comp (unitInvUnital G) =
      UnitalLatticeAddMonoidHom.id (phiObj (gammaObj G)).carrier (phiObj (gammaObj G)).unit := by
  have h1 : (unitHomUnital G).comp (unitInvUnital G) =
      liftMVHomPhi (gammaObj G) (phiObj (gammaObj G)) (mvEquivGammaPhi (gammaObj G)).toMVHom := by
    apply liftMVHomPhi_unique (gammaObj G) (phiObj (gammaObj G))
      (mvEquivGammaPhi (gammaObj G)).toMVHom
    intro x
    change unitHomUnital G (unitInvUnital G (mvEquivGammaPhi (gammaObj G) x).1) =
      (mvEquivGammaPhi (gammaObj G) x).1
    rw [unitInvUnital_icc, unitHomUnital_icc]
  have h2 : UnitalLatticeAddMonoidHom.id (phiObj (gammaObj G)).carrier (phiObj (gammaObj G)).unit =
      liftMVHomPhi (gammaObj G) (phiObj (gammaObj G)) (mvEquivGammaPhi (gammaObj G)).toMVHom :=
    liftMVHomPhi_unique (gammaObj G) (phiObj (gammaObj G))
      (mvEquivGammaPhi (gammaObj G)).toMVHom _ fun _ ↦ rfl
  exact h1.trans h2.symm

private noncomputable def unitOrderIso (G : LUFrame.{u}) :
    G.carrier ≃o (phiObj (gammaObj G)).carrier where
  toEquiv :=
    { toFun := unitHomUnital G
      invFun := unitInvUnital G
      left_inv x := DFunLike.congr_fun (unitInv_comp_unitHom G) x
      right_inv y := DFunLike.congr_fun (unitHom_comp_unitInv G) y }
  map_rel_iff' {x y} := by
    change unitHomUnital G x ≤ unitHomUnital G y ↔ x ≤ y
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono (unitHomUnital G) h⟩
    have h' := OrderHomClass.mono (unitInvUnital G) h
    have hx : unitInvUnital G (unitHomUnital G x) = x :=
      DFunLike.congr_fun (unitInv_comp_unitHom G) x
    have hy : unitInvUnital G (unitHomUnital G y) = y :=
      DFunLike.congr_fun (unitInv_comp_unitHom G) y
    rwa [hx, hy] at h'

private lemma orderIso_map_csSup {α β : Type*} [ConditionallyCompleteLattice α]
    [ConditionallyCompleteLattice β] (e : α ≃o β) {S : Set α}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    e (sSup S) = sSup (e '' S) := by
  have hlub : IsLUB (e '' S) (e (sSup S)) := by
    refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact e.monotone (le_csSup hbdd hx), fun b hb ↦ ?_⟩
    exact e.le_symm_apply.mp (csSup_le hne fun x hx ↦ e.le_symm_apply.mpr (hb ⟨x, hx, rfl⟩))
  exact ((isLUB_csSup (Set.Nonempty.image e hne) ⟨e (sSup S), hlub.1⟩).unique hlub).symm

/-- Component `G ⟶ Φ(Γ(G))` of the unit isomorphism `unitIso`. -/
noncomputable def unitHom (G : LUFrame.{u}) : LUFrameHom G (phiObj (gammaObj G)) where
  toUnitalHom := unitHomUnital G
  map_sSup' _ hne hbdd := orderIso_map_csSup (unitOrderIso G) hne hbdd

/-- Inverse component `Φ(Γ(G)) ⟶ G` of the unit isomorphism `unitIso`. -/
noncomputable def unitInv (G : LUFrame.{u}) : LUFrameHom (phiObj (gammaObj G)) G where
  toUnitalHom := unitInvUnital G
  map_sSup' _ hne hbdd := orderIso_map_csSup (unitOrderIso G).symm hne hbdd

/-- Natural isomorphism `η : 𝟭 (ℓu-Frm) ≅ Γ ⋙ Φ` reconstructing every `ℓu`-frame `G` from
its unit-interval MV-frame `Γ(G)`. -/
noncomputable def unitIso : 𝟭 LUFrame.{u} ≅ gammaFunctor ⋙ phiFunctor :=
  NatIso.ofComponents
    (fun G ↦
      { hom := unitHom G
        inv := unitInv G
        hom_inv_id := LUFrameHom.ext (unitInv_comp_unitHom G)
        inv_hom_id := LUFrameHom.ext (unitHom_comp_unitInv G) })
    (fun {G H} f ↦ by
      apply LUFrameHom.ext
      apply UnitIntervalPseudoMV.unitalLatticeAddMonoidHom_ext_of_mapHom G.isStrongOrderUnit
      ext x
      change unitHomUnital H (f.toUnitalHom x.val) =
        phiMap (gammaMap f) (unitHomUnital G x.val)
      let x₀ : (gammaObj G).carrier := ⟨x.val, x.val_nonneg, x.val_le_unit⟩
      have hfx₀ : Subtype.val (gammaMap f x₀) = f.toUnitalHom x.val := rfl
      rw [← hfx₀, unitHomUnital_icc G x₀, unitHomUnital_icc H (gammaMap f x₀),
        phiMap_mvEquivGammaPhi])

/-- Component `Γ(Φ(A)) ⟶ A` of the counit isomorphism `counitIso`. -/
noncomputable def counitHom (A : MVFrameObj.{u}) : MVFrameHom (gammaObj (phiObj A)) A where
  toMVHom := (mvEquivGammaPhi A).symm.toMVHom
  map_sSup' S := orderIso_map_sSup_image (mvEquivGammaPhi A).symm.orderIso S

/-- Inverse component `A ⟶ Γ(Φ(A))` of the counit isomorphism `counitIso`. -/
noncomputable def counitInv (A : MVFrameObj.{u}) : MVFrameHom A (gammaObj (phiObj A)) where
  toMVHom := (mvEquivGammaPhi A).toMVHom
  map_sSup' S := orderIso_map_sSup_image (mvEquivGammaPhi A).orderIso S

/-- Natural isomorphism `ε : Φ ⋙ Γ ≅ 𝟭 (MV-Frm)` identifying `Γ(Φ(A))` with `A` for every
MV-frame `A`. -/
noncomputable def counitIso : phiFunctor ⋙ gammaFunctor ≅ 𝟭 MVFrameObj.{u} :=
  NatIso.ofComponents
    (fun A ↦
      { hom := counitHom A
        inv := counitInv A
        hom_inv_id := MVFrameHom.ext (MVHom.ext (mvEquivGammaPhi A).apply_symm_apply)
        inv_hom_id := MVFrameHom.ext (MVHom.ext (mvEquivGammaPhi A).symm_apply_apply) })
    (fun {A B} φ ↦ by
      apply MVFrameHom.ext
      apply MVHom.ext
      intro y
      let y₀ : Set.Icc (0 : (phiObj A).carrier) (phiObj A).unit := y
      have hmap : (show Set.Icc (0 : (phiObj B).carrier) (phiObj B).unit from
          gammaMap (phiMap φ) y) =
          mvEquivGammaPhi B (φ.toMVHom ((mvEquivGammaPhi A).symm y₀)) := by
        apply Subtype.ext
        have hy₀ : y₀.1 = (mvEquivGammaPhi A ((mvEquivGammaPhi A).symm y₀)).1 :=
          congrArg Subtype.val ((mvEquivGammaPhi A).apply_symm_apply y₀).symm
        change phiMap φ y₀.1 = (mvEquivGammaPhi B (φ.toMVHom ((mvEquivGammaPhi A).symm y₀))).1
        rw [hy₀, phiMap_mvEquivGammaPhi]
      exact (congrArg (mvEquivGammaPhi B).symm hmap).trans
        ((mvEquivGammaPhi B).symm_apply_apply _))

/-- **Categorical equivalence `ℓu-Frm ≌ MV-Frm`**: the unit-interval functor `gammaFunctor` and
the Chang–Mundici universal-group functor `phiFunctor` form an adjoint equivalence between
`LUFrame.{u}` and `MVFrameObj.{u}`. -/
noncomputable def equivalenceLUFrameMVFrame : LUFrame.{u} ≌ MVFrameObj.{u} where
  functor := gammaFunctor
  inverse := phiFunctor
  unitIso := unitIso
  counitIso := counitIso
  functor_unitIso_comp G := by
    apply MVFrameHom.ext
    apply MVHom.ext
    intro x
    have hx : (show Set.Icc (0 : (phiObj (gammaObj G)).carrier) (phiObj (gammaObj G)).unit from
        gammaMap (unitHom G) x) = mvEquivGammaPhi (gammaObj G) x :=
      Subtype.ext (unitHomUnital_icc G x)
    exact (congrArg (mvEquivGammaPhi (gammaObj G)).symm hx).trans
      ((mvEquivGammaPhi (gammaObj G)).symm_apply_apply x)

/-- Symmetric categorical equivalence `MV-Frm ≌ ℓu-Frm` (`MVFrameObj.{u} ≌ LUFrame.{u}`). -/
noncomputable def equivalenceMVFrameLUFrame : MVFrameObj.{u} ≌ LUFrame.{u} :=
  equivalenceLUFrameMVFrame.symm

@[simp] theorem equivalenceLUFrameMVFrame_functor :
    equivalenceLUFrameMVFrame.{u}.functor = gammaFunctor := by rfl

@[simp] theorem equivalenceLUFrameMVFrame_inverse :
    equivalenceLUFrameMVFrame.{u}.inverse = phiFunctor := by rfl

/-! ### 6. Concrete `ℓu`-Frame and MV-Frame Witnesses -/

/-- The integer `ℓu`-frame `(ℤ, 1)`, whose unit-interval MV-frame is the two-element Boolean
chain `Set.Icc (0 : ℤ) 1`. -/
@[expose] noncomputable def intLUFrame : LUFrame.{0} where
  carrier := ℤ
  addCommGroup := inferInstance
  condCompleteLattice := inferInstance
  isOrderedAddMonoid := inferInstance
  unit := 1
  unit_nonneg := zero_le_one
  isStrongOrderUnit := Order.isStrongOrderUnit_one_int

/-- The real `ℓu`-frame `(ℝ, 1)`, whose unit-interval MV-frame is the standard MV-algebra
`Set.Icc (0 : ℝ) 1`. -/
@[expose] noncomputable def realLUFrame : LUFrame.{0} where
  carrier := ℝ
  addCommGroup := inferInstance
  condCompleteLattice := inferInstance
  isOrderedAddMonoid := inferInstance
  unit := 1
  unit_nonneg := zero_le_one
  isStrongOrderUnit := by
    rw [Order.isStrongOrderUnit_iff_nonneg]
    refine ⟨zero_le_one, fun r _ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact ⟨n, by simpa using hn⟩

/-- Non-vacuity witness: `LUFrame.{0}` and `MVFrameObj.{0}` are inhabited and isomorphic under
`unitIso` and `counitIso`. -/
theorem nonempty_luFrame_and_mvFrameObj :
    Nonempty LUFrame.{0} ∧ Nonempty MVFrameObj.{0} ∧
      Nonempty (intLUFrame ≅ phiFunctor.obj (gammaFunctor.obj intLUFrame)) ∧
      Nonempty (gammaFunctor.obj (phiFunctor.obj (gammaObj realLUFrame)) ≅
        gammaObj realLUFrame) :=
  ⟨⟨intLUFrame⟩, ⟨gammaObj realLUFrame⟩,
    ⟨unitIso.app intLUFrame⟩, ⟨counitIso.app (gammaObj realLUFrame)⟩⟩

end Papers.arxiv_2405_03604
