module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Topology.CantorBendixson

import Mathlib.Topology.MetricSpace.Perfect

/-!
# Cantor–Bendixson Derived Degree and Kato–Park Countable Compacta Theorem

This module formalizes the Cantor–Bendixson derived degree machinery and the forward direction of
Kato–Park (1999, Theorem 2.2) from Section 5 of Alfonso Artigue, Luis Ferrari, and Jorge Groisman,
*Nonstandard analysis of asymptotic points of expansive systems* (`arXiv:2412.10201v1`, CC0 1.0):

1. **Derived degree and homeomorphism invariance of Cantor–Bendixson derivatives**:
   `derivedDegree` (the least ordinal `α` at which `(Set.univ : Set X)ᵈ[α]` is finite),
   `image_derivedSet`, `image_iteratedDerivedSet`, `image_iteratedDerivedSet_univ`, and
   `restrictIteratedDerivedSet`.
2. **Countable compact metric spaces and Kato–Park (1999, Theorem 2.2) forward direction**:
   vanishing of `CantorBendixson.perfectKernel Set.univ` on countable compact metric spaces
   (`perfectKernel_univ_eq_empty_of_countable`), nonemptiness at `derivedDegree X`
   (`iteratedDerivedSet_derivedDegree_nonempty`), and a direct proof under standard Lean axioms
   (`derivedDegree_eq_succ_of_isTwoSidedExpansive`) that every two-sided expansive homeomorphism
   on an infinite countable compact metric space forces `derivedDegree X = β + 1` with `Xᵈ[β]`
   infinite and `Xᵈ[β + 1]` finite and nonempty.

## Main declarations

- `Papers.arxiv_2412_10201.derivedDegree`, `derivedDegree_def`,
  `iteratedDerivedSet_derivedDegree_finite`, `derivedDegree_le_of_finite`,
  `infinite_of_lt_derivedDegree`.
- `Papers.arxiv_2412_10201.image_derivedSet`, `image_iteratedDerivedSet`,
  `image_iteratedDerivedSet_univ`, `restrictIteratedDerivedSet`, `restrictIteratedDerivedSet_apply`,
  `restrictIteratedDerivedSet_zpow_val`, `restrictIteratedDerivedSet_factorial_fix`.
- `Papers.arxiv_2412_10201.perfectKernel_univ_eq_empty_of_countable`,
  `iteratedDerivedSet_derivedDegree_nonempty`, `derivedDegree_eq_succ_of_isTwoSidedExpansive`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §5 (lines 754–767, 775–778): `derivedDegree`, `image_iteratedDerivedSet_univ`,
  `perfectKernel_univ_eq_empty_of_countable`, `derivedDegree_eq_succ_of_isTwoSidedExpansive`
  (Kato–Park 1999, Theorem 2.2 forward implication).
-/

public section

namespace Papers.arxiv_2412_10201

open Filter Set CantorBendixson Dynamics
open scoped CantorBendixson Topology

/-! ### 1. Derived degree and homeomorphism invariance of Cantor–Bendixson derivatives -/

section DerivedDegree

/-- The derived degree `deg(X)` of a topological space `X`: the least ordinal `α` such that
`(Set.univ : Set X)ᵈ[α]` is finite (defaulting to `0` if no such ordinal exists). -/
@[expose] noncomputable def derivedDegree (X : Type*) [TopologicalSpace X] : Ordinal :=
  sInf {α : Ordinal | ((Set.univ : Set X)ᵈ[α]).Finite}

/-- Definitional unfolding of `derivedDegree`. -/
lemma derivedDegree_def (X : Type*) [TopologicalSpace X] :
    derivedDegree X = sInf {α : Ordinal | ((Set.univ : Set X)ᵈ[α]).Finite} := rfl

/-- If some stage `(Set.univ : Set X)ᵈ[α]` is finite, then `(Set.univ : Set X)ᵈ[derivedDegree X]`
is finite. -/
theorem iteratedDerivedSet_derivedDegree_finite {X : Type*} [TopologicalSpace X]
    (hfin : ∃ α : Ordinal, ((Set.univ : Set X)ᵈ[α]).Finite) :
    ((Set.univ : Set X)ᵈ[derivedDegree X]).Finite :=
  csInf_mem (s := {α : Ordinal | ((Set.univ : Set X)ᵈ[α]).Finite}) hfin

/-- If `(Set.univ : Set X)ᵈ[α]` is finite, then `derivedDegree X ≤ α`. -/
theorem derivedDegree_le_of_finite {X : Type*} [TopologicalSpace X] {α : Ordinal}
    (hfin : ((Set.univ : Set X)ᵈ[α]).Finite) : derivedDegree X ≤ α :=
  csInf_le (OrderBot.bddBelow _) hfin

/-- For every ordinal `β < derivedDegree X`, `(Set.univ : Set X)ᵈ[β]` is infinite. -/
theorem infinite_of_lt_derivedDegree {X : Type*} [TopologicalSpace X] {β : Ordinal}
    (hβ : β < derivedDegree X) : ((Set.univ : Set X)ᵈ[β]).Infinite := by
  intro hfin
  exact not_le_of_gt hβ (derivedDegree_le_of_finite hfin)

/-- A homeomorphism commutes with taking `derivedSet`. -/
theorem image_derivedSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) (s : Set X) : f '' derivedSet s = derivedSet (f '' s) := by
  refine Subset.antisymm (f.continuous.image_derivedSet f.injective) fun y hy ↦ ?_
  have hy' : f.symm y ∈ derivedSet (f.symm '' (f '' s)) :=
    f.symm.continuous.image_derivedSet f.symm.injective (mem_image_of_mem f.symm hy)
  rw [Set.image_image] at hy'
  have himg : (fun x ↦ f.symm (f x)) '' s = s := by
    simp only [Homeomorph.symm_apply_apply, Set.image_id']
  rw [himg] at hy'
  exact ⟨f.symm y, hy', f.apply_symm_apply y⟩

private theorem image_relDerivedSet {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X ≃ₜ Y) (s : Set X) :
    f '' relDerivedSet s = relDerivedSet (f '' s) := by
  rw [relDerivedSet_apply, relDerivedSet_apply, Set.image_inter f.injective,
    image_derivedSet f s]

/-- A homeomorphism commutes with every transfinite Cantor–Bendixson derivative `sᵈ[α]`. -/
theorem image_iteratedDerivedSet.{u} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X ≃ₜ Y) (s : Set X) (α : Ordinal.{u}) :
    f '' (sᵈ[α]) = (f '' s)ᵈ[α] := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih =>
    rw [_root_.iteratedDerivedSet_succ, _root_.iteratedDerivedSet_succ, image_relDerivedSet f, ih]
  | limit α hlim ih =>
    rw [_root_.iteratedDerivedSet_limit hlim, _root_.iteratedDerivedSet_limit hlim,
      Set.image_iInter f.bijective]
    refine Set.iInter_congr fun β ↦ ?_
    rw [Set.image_iInter f.bijective]
    exact Set.iInter_congr fun hβ ↦ ih β hβ

/-- Any self-homeomorphism preserves `(Set.univ : Set X)ᵈ[α]`. -/
theorem image_iteratedDerivedSet_univ {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (α : Ordinal) :
    f '' ((Set.univ : Set X)ᵈ[α]) = (Set.univ : Set X)ᵈ[α] := by
  rw [image_iteratedDerivedSet f, Set.image_univ_of_surjective f.surjective]

/-- Restriction of a self-homeomorphism `f : X ≃ₜ X` to the invariant closed subspace
`(Set.univ : Set X)ᵈ[α]`. -/
@[expose] def restrictIteratedDerivedSet {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (α : Ordinal) :
    ((Set.univ : Set X)ᵈ[α] : Set X) ≃ₜ ((Set.univ : Set X)ᵈ[α] : Set X) where
  toFun x := ⟨f x.1, by
    have hx := mem_image_of_mem f x.2
    rwa [image_iteratedDerivedSet_univ f α] at hx⟩
  invFun x := ⟨f.symm x.1, by
    have hx := mem_image_of_mem f.symm x.2
    rwa [image_iteratedDerivedSet_univ f.symm α] at hx⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv x := Subtype.ext (f.apply_symm_apply x.1)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
lemma restrictIteratedDerivedSet_apply {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (α : Ordinal) (x : ((Set.univ : Set X)ᵈ[α] : Set X)) :
    (restrictIteratedDerivedSet f α x : X) = f x.1 := rfl

/-- Integer powers of `restrictIteratedDerivedSet f α` agree on underlying points with `(f ^ n)`. -/
theorem restrictIteratedDerivedSet_zpow_val {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (α : Ordinal) (n : ℤ) (w : ((Set.univ : Set X)ᵈ[α] : Set X)) :
    ((restrictIteratedDerivedSet f α ^ n) w : X) = (f ^ n) w.1 := by
  have hnat : ∀ (g : X ≃ₜ X)
      (h : ((Set.univ : Set X)ᵈ[α] : Set X) ≃ₜ ((Set.univ : Set X)ᵈ[α] : Set X)),
      (∀ u, (h u : X) = g u.1) → ∀ (m : ℕ) u, ((h ^ m) u : X) = (g ^ m) u.1 := by
    intro g h hg m u
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Homeomorph.mul_apply, pow_succ', Homeomorph.mul_apply, hg, ih]
  cases n with
  | ofNat m =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      hnat f (restrictIteratedDerivedSet f α) (fun _ ↦ rfl) m w
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl,
      ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply, zpow_natCast, zpow_natCast]
    exact hnat f.symm (restrictIteratedDerivedSet f α).symm (fun _ ↦ rfl) (m + 1) w

end DerivedDegree

/-! ### 2. Countable compact metric spaces and Kato–Park (Theorem 2.2 forward direction) -/

section KatoParkForward

/-- On any countable compact metric space, the perfect kernel of `Set.univ` is empty. -/
theorem perfectKernel_univ_eq_empty_of_countable {X : Type*} [MetricSpace X] [CompactSpace X]
    [Countable X] : _root_.perfectKernel (Set.univ : Set X) = ∅ := by
  by_contra hne
  have hne' : (_root_.perfectKernel (Set.univ : Set X)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨g, -, -, hg_inj⟩ :=
    (_root_.perfect_perfectKernel isClosed_univ).exists_nat_bool_injection hne'
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat X
  let embed : Set ℕ → ℕ := fun s ↦ by
    classical exact e (g fun n ↦ decide (n ∈ s))
  have hembed : Function.Injective embed := fun s t hst ↦ by
    classical
    have hbool : (fun n ↦ decide (n ∈ s)) = (fun n ↦ decide (n ∈ t)) :=
      hg_inj (he_inj hst)
    ext n
    simpa only [decide_eq_decide] using congrFun hbool n
  exact Function.cantor_injective embed hembed

private theorem exists_accPt_of_isClosed_infinite {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {K : Set X} (hK : IsClosed K) (hinf : K.Infinite) :
    (relDerivedSet K).Nonempty := by
  obtain ⟨x, hxK, hacc⟩ := hinf.exists_accPt_of_subset_isCompact hK.isCompact Subset.rfl
  exact ⟨x, hacc, hxK⟩

/-- On an infinite countable compact metric space, `0 < derivedDegree X` and
`(Set.univ : Set X)ᵈ[derivedDegree X]` is finite and nonempty. -/
theorem iteratedDerivedSet_derivedDegree_nonempty {X : Type*} [MetricSpace X] [CompactSpace X]
    [Countable X] [Infinite X] :
    0 < derivedDegree X ∧ ((Set.univ : Set X)ᵈ[derivedDegree X]).Nonempty ∧
      ((Set.univ : Set X)ᵈ[derivedDegree X]).Finite := by
  have hex_empty : ∃ a : Ordinal, (Set.univ : Set X)ᵈ[a] = ∅ := by
    obtain ⟨a, ha⟩ := _root_.iteratedDerivedSet_mem_fixedPoints (Set.univ : Set X)
    refine ⟨a, ?_⟩
    rw [← _root_.perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints ha]
    exact perfectKernel_univ_eq_empty_of_countable
  have hex_fin : ∃ a : Ordinal, ((Set.univ : Set X)ᵈ[a]).Finite :=
    let ⟨a, ha⟩ := hex_empty; ⟨a, ha ▸ Set.finite_empty⟩
  have hfin := iteratedDerivedSet_derivedDegree_finite hex_fin
  have hpos : 0 < derivedDegree X := by
    refine lt_of_le_of_ne bot_le fun h0 ↦ ?_
    have h0_fin : (Set.univ : Set X).Finite := by
      simpa only [h0.symm, _root_.iteratedDerivedSet_zero] using hfin
    exact Set.infinite_univ h0_fin
  refine ⟨hpos, ?_, hfin⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit (derivedDegree X) with h0 | hsucc | hlim
  · exact absurd h0 hpos.ne'
  · obtain ⟨β, hβ_eq⟩ := hsucc
    have hβ_eq' : derivedDegree X = β + 1 := by simpa [Order.succ_eq_add_one] using hβ_eq.symm
    have hβ_lt : β < derivedDegree X := by rw [hβ_eq']; exact lt_add_one β
    have hβ_inf := infinite_of_lt_derivedDegree hβ_lt
    rw [hβ_eq', _root_.iteratedDerivedSet_succ]
    exact exists_accPt_of_isClosed_infinite
      (_root_.isClosed_iteratedDerivedSet isClosed_univ β) hβ_inf
  · rw [_root_.iteratedDerivedSet_limit hlim]
    have hne_iio : Nonempty (Set.Iio (derivedDegree X)) := ⟨⟨0, hpos⟩⟩
    rw [show (⋂ β < derivedDegree X, (Set.univ : Set X)ᵈ[β]) =
        ⋂ β : Set.Iio (derivedDegree X), (Set.univ : Set X)ᵈ[β.1] by ext x; simp]
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun β : Set.Iio (derivedDegree X) ↦ (Set.univ : Set X)ᵈ[β.1]) ?_ ?_ ?_ ?_
    · intro β₁ β₂
      refine ⟨⟨max β₁.1 β₂.1, Set.mem_Iio.mpr (max_lt β₁.2 β₂.2)⟩, ?_, ?_⟩
      · exact _root_.iteratedDerivedSet_antitone _ (le_max_left _ _)
      · exact _root_.iteratedDerivedSet_antitone _ (le_max_right _ _)
    · intro β
      exact (infinite_of_lt_derivedDegree β.2).nonempty
    · intro β
      exact (_root_.isClosed_iteratedDerivedSet isClosed_univ β.1).isCompact
    · intro β
      exact _root_.isClosed_iteratedDerivedSet isClosed_univ β.1

private lemma finite_perm_factorial_fix {X : Type*} [TopologicalSpace X] {F : Set X}
    (hF : F.Finite) (g : F ≃ₜ F) : ∀ z : F, (g ^ (hF.toFinset.card.factorial)) z = z := by
  let _ : Fintype F := hF.fintype
  have hcard : Fintype.card F = hF.toFinset.card := Set.Finite.card_toFinset hF ▸ rfl
  intro z
  have hex_eq : ∃ i j : Fin (Fintype.card F + 1), i < j ∧
      (g ^ i.1) z = (g ^ j.1) z := by
    obtain ⟨i, j, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card F + 1) ↦ (g ^ k.1) z)
        (by simp)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hex_eq
  let p : ℕ := j.1 - i.1
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hij
  have hp_le : p ≤ hF.toFinset.card := by
    have hj : j.1 < Fintype.card F + 1 := j.2
    omega
  have hp_fix : (g ^ p) z = z := by
    have hmul : (g ^ p) ((g ^ i.1) z) = (g ^ i.1) z := by
      calc (g ^ p) ((g ^ i.1) z) = (g ^ (p + i.1)) z := by rw [pow_add, Homeomorph.mul_apply]
        _ = (g ^ j.1) z := by rw [Nat.sub_add_cancel hij.le]
        _ = (g ^ i.1) z := heq.symm
    have hcomm : (g ^ i.1) ((g ^ p) z) = (g ^ p) ((g ^ i.1) z) := by
      rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← pow_add, ← pow_add, add_comm]
    exact (g ^ i.1).injective (hcomm.trans hmul)
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hp_pos hp_le
  rw [hm, pow_mul]
  clear hcard hij heq hp_pos hp_le hm
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [pow_succ, Homeomorph.mul_apply, hp_fix, ihm]

/-- When `(Set.univ : Set X)ᵈ[α]` is finite of cardinality `n`, `(f ^ (n!))` fixes every point of
`(Set.univ : Set X)ᵈ[α]`. -/
theorem restrictIteratedDerivedSet_factorial_fix {X : Type*} [TopologicalSpace X]
    {α : Ordinal} (hF : ((Set.univ : Set X)ᵈ[α]).Finite) (f : X ≃ₜ X)
    {z : X} (hz : z ∈ (Set.univ : Set X)ᵈ[α]) :
    (f ^ (hF.toFinset.card.factorial : ℤ)) z = z := by
  have hfix := finite_perm_factorial_fix hF (restrictIteratedDerivedSet f α) ⟨z, hz⟩
  have hval :=
    restrictIteratedDerivedSet_zpow_val f α (hF.toFinset.card.factorial : ℤ) ⟨z, hz⟩
  rw [zpow_natCast] at hval
  exact hval.symm.trans (congrArg Subtype.val hfix)

/-- **Kato–Park (1999, Theorem 2.2, forward direction)**: if an infinite countable compact metric
space `X` admits a two-sided expansive homeomorphism `f : X ≃ₜ X`, then `derivedDegree X` is a
successor ordinal `β + 1`, `(Set.univ : Set X)ᵈ[β]` is infinite, and
`(Set.univ : Set X)ᵈ[β + 1]` is finite and nonempty. -/
theorem derivedDegree_eq_succ_of_isTwoSidedExpansive
    {X : Type*} [MetricSpace X] [CompactSpace X] [Countable X] [Infinite X]
    {f : X ≃ₜ X} (hf : IsTwoSidedExpansive f) :
    ∃ β : Ordinal, derivedDegree X = β + 1 ∧ ((Set.univ : Set X)ᵈ[β]).Infinite ∧
      ((Set.univ : Set X)ᵈ[β + 1]).Nonempty ∧ ((Set.univ : Set X)ᵈ[β + 1]).Finite := by
  classical
  obtain ⟨hpos, hF_ne, hF_fin⟩ := iteratedDerivedSet_derivedDegree_nonempty (X := X)
  set α : Ordinal := derivedDegree X
  set F : Set X := (Set.univ : Set X)ᵈ[α]
  have hnot_lim : ¬ Order.IsSuccLimit α := by
    intro hlim
    let k : ℕ := hF_fin.toFinset.card.factorial
    have hk_pos : 0 < k := Nat.factorial_pos _
    let g : X ≃ₜ X := f ^ k
    have hg_exp : IsTwoSidedExpansive g :=
      (isTwoSidedExpansive_pow_iff_of_compactSpace hk_pos).mpr hf
    have hg_fix : ∀ z ∈ F, g z = z := fun z hz ↦ by
      simpa only [g, ← zpow_natCast] using restrictIteratedDerivedSet_factorial_fix hF_fin f hz
    obtain ⟨c, hc_exp⟩ := isTwoSidedExpansive_iff.mp hg_exp
    have hc0 : 0 < c := (isTwoSidedExpansiveWith_iff.mp hc_exp).1
    let Ffin : Finset X := hF_fin.toFinset
    let offDiag := (Ffin.product Ffin).filter fun p : X × X ↦ p.1 ≠ p.2
    let r : ℝ := if h : offDiag.Nonempty then
      min c ((offDiag.image fun p : X × X ↦ dist p.1 p.2).min' (h.image _) / 2) else c
    have hr_pos : 0 < r := by
      dsimp only [r]
      split_ifs with h
      · refine lt_min hc0 (half_pos ?_)
        obtain ⟨p, hp, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem
          (offDiag.image fun p : X × X ↦ dist p.1 p.2) (h.image _))
        rw [← hmin]
        exact dist_pos.mpr (Finset.mem_filter.mp hp).2
      · exact hc0
    have hr_le_c : r ≤ c := by
      dsimp only [r]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hr_sep : ∀ z₁ ∈ F, ∀ z₂ ∈ F, z₁ ≠ z₂ → 2 * r ≤ dist z₁ z₂ := by
      intro z₁ hz₁ z₂ hz₂ hne
      have hmem : (z₁, z₂) ∈ offDiag := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hF_fin.mem_toFinset.mpr hz₁, hF_fin.mem_toFinset.mpr hz₂⟩, hne⟩
      have hne_off : offDiag.Nonempty := ⟨(z₁, z₂), hmem⟩
      have hr_le : r ≤ (offDiag.image fun p : X × X ↦ dist p.1 p.2).min' (hne_off.image _) / 2 := by
        dsimp only [r]
        rw [dite_eq_left hne_off]
        exact min_le_right _ _
      have hmin_le : (offDiag.image fun p : X × X ↦ dist p.1 p.2).min' (hne_off.image _) ≤
          dist z₁ z₂ :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
      linarith
    have hcont_pt : ∀ z ∈ Ffin, ∃ δ > 0, δ < r ∧
        ∀ y : X, dist y z < δ → dist (g y) z < r ∧ dist (g.symm y) z < r := by
      intro z hz
      have hzF : z ∈ F := hF_fin.mem_toFinset.mp hz
      have hgz : g z = z := hg_fix z hzF
      have hgsz : g.symm z = z := g.injective (by rw [g.apply_symm_apply, hgz])
      obtain ⟨δ₁, hδ₁, hg₁⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt r hr_pos
      obtain ⟨δ₂, hδ₂, hg₂⟩ := Metric.continuousAt_iff.mp g.symm.continuous.continuousAt r hr_pos
      refine ⟨min (r / 2) (min δ₁ δ₂), lt_min (half_pos hr_pos) (lt_min hδ₁ hδ₂),
        (min_le_left _ _).trans_lt (half_lt_self hr_pos), fun y hy ↦ ?_⟩
      exact ⟨by
          simpa only [hgz] using hg₁ (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
        by
          simpa only [hgsz] using hg₂ (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
    choose δ_fun hδ_pos hδ_lt_r hδ_map using fun z : Ffin ↦ hcont_pt z.1 z.2
    have hFfin_ne : Ffin.Nonempty := by
      obtain ⟨z, hz⟩ := hF_ne
      exact ⟨z, hF_fin.mem_toFinset.mpr hz⟩
    let δSet := Ffin.attach.image δ_fun
    have hδSet_ne : δSet.Nonempty := hFfin_ne.attach.image _
    let δ : ℝ := δSet.min' hδSet_ne
    have hδ0 : 0 < δ := by
      obtain ⟨z, _, hz_min⟩ := Finset.mem_image.mp (Finset.min'_mem δSet hδSet_ne)
      change 0 < δSet.min' hδSet_ne
      rw [← hz_min]
      exact hδ_pos z
    have hδr : δ < r := by
      obtain ⟨z, _⟩ := hFfin_ne.attach
      exact (Finset.min'_le δSet _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ z))).trans_lt
        (hδ_lt_r z)
    have hδ_step : ∀ z ∈ F, ∀ y : X, dist y z < δ →
        dist (g y) z < r ∧ dist (g.symm y) z < r := by
      intro z hz y hy
      let zf : Ffin := ⟨z, hF_fin.mem_toFinset.mpr hz⟩
      have hδ_le : δ ≤ δ_fun zf :=
        Finset.min'_le δSet _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ zf))
      exact hδ_map zf y (hy.trans_le hδ_le)
    let U : Set X := ⋃ z ∈ F, Metric.ball z δ
    have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hFU : F ⊆ U := fun z hz ↦ Set.mem_biUnion hz (Metric.mem_ball_self hδ0)
    have hex_beta : ∃ β : Set.Iio α, ((Set.univ : Set X)ᵈ[β.1]) ⊆ U := by
      by_contra! hnot
      have hne_diff : ∀ β : Set.Iio α, (((Set.univ : Set X)ᵈ[β.1]) \ U).Nonempty := fun β ↦ by
        obtain ⟨y, hy, hyU⟩ := Set.not_subset.mp (hnot β)
        exact ⟨y, hy, hyU⟩
      have hne_iio : Nonempty (Set.Iio α) := ⟨⟨0, hpos⟩⟩
      obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun β : Set.Iio α ↦ ((Set.univ : Set X)ᵈ[β.1]) \ U)
        (fun β₁ β₂ ↦ ⟨⟨max β₁.1 β₂.1, Set.mem_Iio.mpr (max_lt β₁.2 β₂.2)⟩,
          Set.sdiff_subset_sdiff_left (_root_.iteratedDerivedSet_antitone _ (le_max_left _ _)),
          Set.sdiff_subset_sdiff_left (_root_.iteratedDerivedSet_antitone _ (le_max_right _ _))⟩)
        hne_diff
        (fun β ↦ ((_root_.isClosed_iteratedDerivedSet isClosed_univ β.1).sdiff hU_open).isCompact)
        (fun β ↦ (_root_.isClosed_iteratedDerivedSet isClosed_univ β.1).sdiff hU_open)
      rw [Set.mem_iInter] at hy
      have hyF : y ∈ F := by
        change y ∈ (Set.univ : Set X)ᵈ[α]
        rw [_root_.iteratedDerivedSet_limit hlim, Set.mem_iInter₂]
        exact fun β hβ ↦ (hy ⟨β, hβ⟩).1
      exact (hy ⟨0, hpos⟩).2 (hFU hyF)
    obtain ⟨⟨β, hβ_lt⟩, hβ_sub⟩ := hex_beta
    have hβ_sub_F : (Set.univ : Set X)ᵈ[β] ⊆ F := fun y hy ↦ by
      have hyU : y ∈ U := hβ_sub hy
      simp only [U, Set.mem_iUnion, exists_prop] at hyU
      obtain ⟨z, hzF, hyz⟩ := hyU
      have horb_mem : ∀ n : ℤ, (g ^ n) y ∈ U := fun n ↦ by
        have hgn : (g ^ n) y ∈ (Set.univ : Set X)ᵈ[β] := by
          rw [← image_iteratedDerivedSet_univ (g ^ n) β]
          exact mem_image_of_mem (g ^ n) hy
        exact hβ_sub hgn
      have htrap : ∀ (hstep : X ≃ₜ X),
          (∀ w ∈ F, ∀ u : X, dist u w < δ → dist (hstep u) w < r) →
          (∀ n : ℕ, (hstep ^ (n : ℤ)) y ∈ U) →
          ∀ n : ℕ, dist ((hstep ^ (n : ℤ)) y) z < δ := by
        intro hstep hh_map hh_U n
        induction n with
        | zero => simpa using hyz
        | succ n ih =>
          have hsucc_eq : (hstep ^ ((n + 1 : ℕ) : ℤ)) y = hstep ((hstep ^ (n : ℤ)) y) := by
            rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
          have hlt_r : dist ((hstep ^ ((n + 1 : ℕ) : ℤ)) y) z < r := by
            rw [hsucc_eq]; exact hh_map z hzF _ ih
          have hU' := hh_U (n + 1)
          simp only [U, Set.mem_iUnion, exists_prop] at hU'
          obtain ⟨z', hz'F, hdist'⟩ := hU'
          have hz_eq : z = z' := by
            by_contra hne
            have htri := dist_triangle z ((hstep ^ ((n + 1 : ℕ) : ℤ)) y) z'
            rw [dist_comm z ((hstep ^ ((n + 1 : ℕ) : ℤ)) y)] at htri
            have hlt_d : dist ((hstep ^ ((n + 1 : ℕ) : ℤ)) y) z' < δ := hdist'
            linarith [hr_sep z hzF z' hz'F hne, hlt_r, hlt_d, hδr]
          rwa [hz_eq]
      have hfor : ∀ n : ℕ, dist ((g ^ (n : ℤ)) y) z < δ :=
        htrap g (fun w hw u hu ↦ (hδ_step w hw u hu).1) (fun n ↦ horb_mem n)
      have hback : ∀ n : ℕ, dist ((g ^ (-(n : ℤ))) y) z < δ := fun n ↦ by
        simpa only [homeomorph_symm_zpow_apply] using
          htrap g.symm (fun w hw u hu ↦ (hδ_step w hw u hu).2)
            (fun m ↦ by simpa only [homeomorph_symm_zpow_apply] using horb_mem (-m)) n
      have hall : ∀ n : ℤ, dist ((g ^ n) y) ((g ^ n) z) ≤ c := fun n ↦ by
        rw [homeomorph_zpow_fixed_of_fixed (hg_fix z hzF) n]
        cases n with
        | ofNat m => exact (hfor m).le.trans (hδr.le.trans hr_le_c)
        | negSucc m =>
          rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl]
          exact (hback (m + 1)).le.trans (hδr.le.trans hr_le_c)
      rwa [(isTwoSidedExpansiveWith_iff.mp hc_exp).2 hall]
    exact infinite_of_lt_derivedDegree hβ_lt (hF_fin.subset hβ_sub_F)
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with h0 | ⟨β, hβ_eq⟩ | hlim
  · exact absurd h0 hpos.ne'
  · have hα_eq : α = β + 1 := by simpa [Order.succ_eq_add_one] using hβ_eq.symm
    have hβ_lt : β < α := by rw [hα_eq]; exact lt_add_one β
    exact ⟨β, hα_eq, infinite_of_lt_derivedDegree hβ_lt, hα_eq ▸ hF_ne, hα_eq ▸ hF_fin⟩
  · exact absurd hlim hnot_lim

end KatoParkForward

end Papers.arxiv_2412_10201
