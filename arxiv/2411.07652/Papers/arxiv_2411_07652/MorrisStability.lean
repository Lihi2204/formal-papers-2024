module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.Twin
public import PaperLib.Combinatorics.SimpleGraph.DoubleCover
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.ZMod.Basic

/-!
# Morris's Odd-Order Abelian Cayley Graph Stability Theorem

This module formalizes Morris's odd-order abelian Cayley graph stability theorem
(`[Morris2021, Theorem 1.1]`) and its canonical bipartite double-cover bridges in Lean with
standard axioms:

1. **Symmetrized connection sets and basic Cayley automorphisms**:
   `mulCayleySymmSet`, left-translation automorphisms `mulCayleyLeftAut`, and inversion
   automorphisms `mulCayleyInvAut` on abelian groups.
2. **Morris's odd-order abelian Cayley graph stability theorem**:
   every connected Cayley graph on a nontrivial finite group of odd order is non-bipartite
   (`not_isBipartite_mulCayley_of_odd_card`), every twin-free Cayley graph on a finite abelian
   group of odd order has rigid double-cover pair automorphisms
   (`eq_of_isDoubleCoverPairAut_mulCayley_of_odd_card`), and every connected twin-free Cayley graph
   on a finite abelian group of odd order is stable (`isStable_mulCayley_of_odd_card`), proved via
   Schur-ring convolution invariance and modulo-`2` squaring refinement. We also establish pair
   automorphism rigidity for arbitrary self-inverse sets `S⁻¹ = S` allowing `1 ∈ S` or `1 ∉ S`
   (`eq_of_symmCayleyPairAut_of_odd_card`) and the canonical isomorphism
   `zmodTwoProdIsoDoubleCover` between `ZMod 2 × G` bipartite graphs and `bipartiteDoubleCover`.
3. **Concrete non-vacuity and hypothesis-sharpness witnesses**:
   stability of the `5`-cycle on `Multiplicative (ZMod 5)` (`isStable_mulCayley_zmod_five_cycle`)
   and instability of the connected non-bipartite twin-free `5`-regular circulant on
   `Multiplicative (ZMod 12)` (`not_isStable_mulCayley_zmod_twelve_circulant`), certifying
   sharpness of the odd-order hypothesis.

## Main declarations

* `Papers.«arxiv-2411.07652».mulCayleySymmSet`,
  `mulCayley_adj_of_loopless_symm`,
  `Papers.«arxiv-2411.07652».mulCayleyLeftAut`,
  `Papers.«arxiv-2411.07652».mulCayleyInvAut`:
  loopless symmetrized connection set and canonical Cayley automorphisms.
* `Papers.«arxiv-2411.07652».not_isBipartite_mulCayley_of_odd_card`,
  `Papers.«arxiv-2411.07652».eq_of_isDoubleCoverPairAut_mulCayley_of_odd_card`,
  `Papers.«arxiv-2411.07652».isStable_mulCayley_of_odd_card`,
  `Papers.«arxiv-2411.07652».eq_of_symmCayleyPairAut_of_odd_card`,
  `Papers.«arxiv-2411.07652».zmodTwoProdIsoDoubleCover`:
  Morris's stability theorem and bipartite double-cover bridges.
* `Papers.«arxiv-2411.07652».isStable_mulCayley_zmod_five_cycle`,
  `Papers.«arxiv-2411.07652».not_isStable_mulCayley_zmod_twelve_circulant`:
  non-vacuity and odd-order sharpness witnesses.

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 5, Theorem 5.7 (`\label{Daves result}`, `[Morris2021, Theorem 1.1]`):
    `isStable_mulCayley_of_odd_card`, `eq_of_symmCayleyPairAut_of_odd_card`,
    `zmodTwoProdIsoDoubleCover`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

/-! ### 1. Symmetrized Connection Sets and Basic Cayley Automorphisms -/

section CayleySymm
/-- The loopless symmetrized connection set `(S ∪ S⁻¹) \ {1}` governing adjacency in
`SimpleGraph.mulCayley S`. -/
def mulCayleySymmSet (G : Type*) [Group G] (S : Set G) : Set G := (S ∪ S⁻¹) \ {1}

/-- Definitional unfolding of `mulCayleySymmSet`. -/
lemma mulCayleySymmSet_def (G : Type*) [Group G] (S : Set G) :
    mulCayleySymmSet G S = (S ∪ S⁻¹) \ {1} := rfl

/-- Membership characterization for `mulCayleySymmSet`. -/
@[simp, grind =] theorem mem_mulCayleySymmSet_iff {G : Type*} [Group G] {S : Set G} {x : G} :
    x ∈ mulCayleySymmSet G S ↔ (x ∈ S ∨ x⁻¹ ∈ S) ∧ x ≠ 1 := by simp [mulCayleySymmSet]

/-- The identity element never belongs to `mulCayleySymmSet G S`. -/
theorem one_notMem_mulCayleySymmSet (G : Type*) [Group G] (S : Set G) :
    (1 : G) ∉ mulCayleySymmSet G S := by simp

/-- `mulCayleySymmSet G S` is closed under group inversion. -/
theorem inv_mem_mulCayleySymmSet_iff {G : Type*} [Group G] (S : Set G) (x : G) :
    x⁻¹ ∈ mulCayleySymmSet G S ↔ x ∈ mulCayleySymmSet G S := by simp [or_comm]

/-- Pointwise inverse of `mulCayleySymmSet G S` equals itself. -/
@[simp] theorem inv_mulCayleySymmSet (G : Type*) [Group G] (S : Set G) :
    (mulCayleySymmSet G S)⁻¹ = mulCayleySymmSet G S :=
  Set.ext (inv_mem_mulCayleySymmSet_iff S)

/-- When `1 ∉ S` and `S⁻¹ = S`, `mulCayleySymmSet G S` equals `S`. -/
theorem mulCayleySymmSet_eq_self {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hinv : S⁻¹ = S) : mulCayleySymmSet G S = S := by
  ext x
  have hxinv : x⁻¹ ∈ S ↔ x ∈ S := by simpa [Set.mem_inv] using Set.ext_iff.mp hinv x
  simp only [mem_mulCayleySymmSet_iff, hxinv, or_self]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun heq ↦ h1 (heq ▸ hx)⟩⟩

/-- Adjacency in `SimpleGraph.mulCayley S` is equivalent to `x⁻¹ * y ∈ mulCayleySymmSet G S`. -/
theorem mulCayley_adj_iff_mem_mulCayleySymmSet {G : Type*} [Group G] (S : Set G) (x y : G) :
    (SimpleGraph.mulCayley S).Adj x y ↔ x⁻¹ * y ∈ mulCayleySymmSet G S := by
  rw [SimpleGraph.mulCayley_adj, mem_mulCayleySymmSet_iff]
  have hne : x ≠ y ↔ x⁻¹ * y ≠ 1 := by rw [ne_eq, ne_eq, inv_mul_eq_one, eq_comm]
  have hinv : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by simp [mul_inv_rev]
  rw [hne, hinv, and_comm]

/-- Replacing `S` by `mulCayleySymmSet G S` leaves `SimpleGraph.mulCayley` unchanged. -/
@[simp] theorem mulCayley_mulCayleySymmSet (G : Type*) [Group G] (S : Set G) :
    SimpleGraph.mulCayley (mulCayleySymmSet G S) = SimpleGraph.mulCayley S := by
  ext x y
  rw [mulCayley_adj_iff_mem_mulCayleySymmSet, mulCayley_adj_iff_mem_mulCayleySymmSet,
    mulCayleySymmSet_eq_self (one_notMem_mulCayleySymmSet G S) (inv_mulCayleySymmSet G S)]

/-- When `1 ∉ S` and `S⁻¹ = S`, adjacency in `SimpleGraph.mulCayley S` reduces to `x⁻¹ * y ∈ S`. -/
theorem mulCayley_adj_of_loopless_symm {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hinv : S⁻¹ = S) (x y : G) :
    (SimpleGraph.mulCayley S).Adj x y ↔ x⁻¹ * y ∈ S := by
  rw [mulCayley_adj_iff_mem_mulCayleySymmSet, mulCayleySymmSet_eq_self h1 hinv]

/-- Left multiplication by `a : G` as a graph automorphism of `SimpleGraph.mulCayley S`. -/
def mulCayleyLeftAut (G : Type*) [Group G] (S : Set G) (a : G) :
    SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S where
  toEquiv := Equiv.mulLeft a
  map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right

/-- Definitional unfolding of `mulCayleyLeftAut`. -/
lemma mulCayleyLeftAut_def (G : Type*) [Group G] (S : Set G) (a : G) :
    (mulCayleyLeftAut G S a).toEquiv = Equiv.mulLeft a := rfl

/-- Evaluation of `mulCayleyLeftAut`. -/
@[simp, grind =] theorem mulCayleyLeftAut_apply {G : Type*} [Group G] (S : Set G) (a x : G) :
    mulCayleyLeftAut G S a x = a * x := rfl

/-- Group inversion `x ↦ x⁻¹` as a graph automorphism of `SimpleGraph.mulCayley S` on an abelian
group `A`. -/
def mulCayleyInvAut (A : Type*) [CommGroup A] (S : Set A) :
    SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S where
  toEquiv := Equiv.inv A
  map_rel_iff' {x y} := by
    rw [mulCayley_adj_iff_mem_mulCayleySymmSet, mulCayley_adj_iff_mem_mulCayleySymmSet]
    have heq : (Equiv.inv A x)⁻¹ * Equiv.inv A y = (x⁻¹ * y)⁻¹ := by
      change (x⁻¹)⁻¹ * y⁻¹ = (x⁻¹ * y)⁻¹; rw [inv_inv, mul_inv_rev, inv_inv, mul_comm]
    rw [heq, inv_mem_mulCayleySymmSet_iff]

/-- Definitional unfolding of `mulCayleyInvAut`. -/
lemma mulCayleyInvAut_def (A : Type*) [CommGroup A] (S : Set A) :
    (mulCayleyInvAut A S).toEquiv = Equiv.inv A := rfl

/-- Evaluation of `mulCayleyInvAut`. -/
@[simp, grind =] theorem mulCayleyInvAut_apply {A : Type*} [CommGroup A] (S : Set A) (x : A) :
    mulCayleyInvAut A S x = x⁻¹ := rfl

end CayleySymm

/-! ### 2. Morris's Odd-Order Abelian Cayley Graph Stability Theorem -/

section MorrisStability
private lemma zmod_two_eq_zero_or_one (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i; decide

/-- Every simple graph on a subsingleton vertex type is stable. -/
theorem isStable_of_subsingleton {V : Type*} [Subsingleton V] (Γ : SimpleGraph V) :
    Γ.IsStable := by
  rw [SimpleGraph.isStable_iff]
  intro φ
  rw [Γ.mem_canonicalDoubleCoverAut_iff]
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    rcases hφ : φ (.inl v₀) with u | u
    · refine ⟨1, Or.inl ?_⟩
      ext (v | v)
      · rw [Subsingleton.elim v v₀, hφ, Subsingleton.elim u v₀]; rfl
      · rcases hφr : φ (.inr v₀) with w | w
        · exact (Sum.inl_ne_inr (φ.injective (hφ.trans
            ((congrArg Sum.inl (Subsingleton.elim u w)).trans hφr.symm)))).elim
        · rw [Subsingleton.elim v v₀, hφr, Subsingleton.elim w v₀]; rfl
    · refine ⟨1, Or.inr ?_⟩
      ext (v | v)
      · rw [Subsingleton.elim v v₀, hφ, Subsingleton.elim u v₀]; rfl
      · rcases hφr : φ (.inr v₀) with w | w
        · rw [Subsingleton.elim v v₀, hφr, Subsingleton.elim w v₀]; rfl
        · exact (Sum.inl_ne_inr (φ.injective (hφ.trans
            ((congrArg Sum.inr (Subsingleton.elim u w)).trans hφr.symm)))).elim
  · rw [not_nonempty_iff] at hne
    exact ⟨1, Or.inl (by ext (v | v) <;> exact (hne.false v).elim)⟩

/-- Every connected Cayley graph on a nontrivial finite group of odd order is non-bipartite. -/
theorem not_isBipartite_mulCayley_of_odd_card {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (hnt : Nontrivial G) {S : Set G}
    (hconn : (SimpleGraph.mulCayley S).Connected) :
    ¬ (SimpleGraph.mulCayley S).IsBipartite := by
  classical
  let _ := Fintype.ofFinite G
  rintro ⟨col⟩
  let c := (SimpleGraph.mulCayley S).recolorOfEquiv finTwoEquiv col
  have hc_step : ∀ {u v : G}, (SimpleGraph.mulCayley S).Adj u v → c v = !(c u) :=
    fun {u v} hadj ↦ by
      have hne := c.valid hadj
      cases hcu : c u <;> cases hcv : c v <;> simp_all
  have hparity : ∀ (x y : G) (w : (SimpleGraph.mulCayley S).Walk x y),
      (Even w.length → c y = c x) ∧ (Odd w.length → c y = !(c x)) := by
    intro x y w
    induction w with
    | nil => simp
    | cons hadj _ ih =>
      refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
      · rw [SimpleGraph.Walk.length_cons, Nat.even_add_one] at he
        rw [ih.2 (Nat.not_even_iff_odd.mp he), hc_step hadj, Bool.not_not]
      · rw [SimpleGraph.Walk.length_cons, Nat.odd_add_one] at ho
        rw [ih.1 (Nat.not_odd_iff_even.mp ho), hc_step hadj]
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  obtain ⟨s, hs⟩ : ∃ s : G, (SimpleGraph.mulCayley S).Adj 1 s := by
    obtain ⟨p⟩ := hconn.preconnected 1 g₀
    cases p with
    | nil => exact absurd rfl hg₀.symm
    | cons hs _ => exact ⟨_, hs⟩
  let Ls := mulCayleyLeftAut G S s
  have h1 : ∀ x : G, c (s * x) = !(c x) := fun x ↦ by
    obtain ⟨w⟩ := hconn.preconnected 1 x
    have hw := hparity 1 x w
    have hws := hparity (Ls 1) (Ls x) (w.map Ls.toHom)
    have hlen : (w.map Ls.toHom).length = w.length := SimpleGraph.Walk.length_map _ _
    have hcs1 : c (Ls 1) = !(c 1) := by change c (s * 1) = !(c 1); rw [mul_one]; exact hc_step hs
    have hlx : Ls x = s * x := rfl
    rcases Nat.even_or_odd w.length with he | ho
    · have h1x := hw.1 he
      have h2x := hws.1 (hlen ▸ he)
      rw [h1x, ← hlx, h2x, hcs1]
    · have h1x := hw.2 ho
      have h2x := hws.2 (hlen ▸ ho)
      rw [h1x, ← hlx, h2x, hcs1]
  let T := Finset.univ.filter (fun x : G ↦ c x = true)
  let F := Finset.univ.filter (fun x : G ↦ c x = false)
  have hbij : T.card = F.card := Finset.card_bij (fun x _ ↦ s * x)
    (fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [h1, hx.2]; rfl⟩)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun y hy ↦ by
      rw [Finset.mem_filter] at hy
      refine ⟨s⁻¹ * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left s y⟩
      have hy' := h1 (s⁻¹ * y)
      rw [mul_inv_cancel_left, hy.2] at hy'
      cases hcx : c (s⁻¹ * y)
      · rw [hcx] at hy'; exact absurd hy' (by decide)
      · rfl)
  have hsum : Fintype.card G = T.card + F.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun x : G ↦ c x = true)
    have hF : (Finset.univ.filter (fun x : G ↦ ¬ c x = true)) = F := by ext x; simp [F]
    rw [hF, Finset.card_univ] at h
    exact h.symm
  have heven : Even (Nat.card G) := by
    rw [Nat.card_eq_fintype_card, hsum, hbij]
    exact ⟨F.card, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hodd) heven
private lemma even_card_of_invol_no_fixed {α : Type*} :
    ∀ (F : Finset α) (f : α → α),
      (∀ x ∈ F, f (f x) = x) → (∀ x ∈ F, f x ∈ F) → (∀ x ∈ F, f x ≠ x) → Even F.card := by
  classical
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro f hinv hmem hne
    by_cases hemp : F = ∅
    · subst hemp; exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let b := f a
      have ha' : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hne a ha, hmem a ha⟩
      let F' := (F.erase a).erase b
      have hcard : F'.card + 2 = F.card := by
        have hc1 : F'.card + 1 = (F.erase a).card := Finset.card_erase_add_one ha'
        have hc2 : (F.erase a).card + 1 = F.card := Finset.card_erase_add_one ha
        omega
      have hsub : F' ⊂ F := (Finset.erase_ssubset ha').trans (Finset.erase_ssubset ha)
      have hmem' : ∀ x ∈ F', f x ∈ F' := fun x hx ↦ by
        obtain ⟨hxb, hx2⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxa, hxF⟩ := Finset.mem_erase.mp hx2
        refine Finset.mem_erase.mpr ⟨fun hfb ↦ hxa ?_,
          Finset.mem_erase.mpr ⟨fun hfa ↦ hxb ?_, hmem x hxF⟩⟩
        · rw [← hinv x hxF, hfb, hinv a ha]
        · rw [← hinv x hxF, hfa]
      obtain ⟨k, hk⟩ := ih F' hsub f
        (fun x hx ↦ hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        hmem'
        (fun x hx ↦ hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      exact ⟨k + 1, by omega⟩
private lemma odd_card_iff_of_invol_unique_fixed {α : Type*}
    (F : Finset α) (f : α → α) (y₀ : α)
    (hinv : ∀ y ∈ F, f (f y) = y) (hmem : ∀ y ∈ F, f y ∈ F)
    (hfix : ∀ y : α, f y = y ↔ y = y₀) :
    Odd F.card ↔ y₀ ∈ F := by
  classical
  let Ffix := F.filter (fun y ↦ f y = y)
  let Fmov := F.filter (fun y ↦ ¬ f y = y)
  have hpart : F.card = Ffix.card + Fmov.card :=
    (Finset.card_filter_add_card_filter_not (s := F) (p := fun y ↦ f y = y)).symm
  have hev_mov : Even Fmov.card := even_card_of_invol_no_fixed Fmov f
    (fun y hy ↦ hinv y (Finset.mem_filter.mp hy).1)
    (fun y hy ↦ by
      obtain ⟨hyF, hyne⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hmem y hyF, fun hff ↦ hyne ?_⟩
      have h := hinv y hyF
      rw [hff] at h
      exact h)
    (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
  by_cases hy₀ : y₀ ∈ F
  · have hFfix : Ffix = {y₀} := by
      ext y
      simp only [Ffix, Finset.mem_filter, Finset.mem_singleton, hfix]
      exact ⟨fun h ↦ h.2, fun hy ↦ ⟨hy ▸ hy₀, hy⟩⟩
    rw [iff_true_intro hy₀, iff_true, hpart, hFfix, Finset.card_singleton]
    obtain ⟨m, hm⟩ := hev_mov
    exact ⟨m, by omega⟩
  · have hFfix : Ffix = ∅ := by
      ext y
      simp only [Ffix, Finset.mem_filter, Finset.notMem_empty, hfix, iff_false, not_and]
      exact fun hyF hy ↦ hy₀ (hy ▸ hyF)
    rw [iff_false_intro hy₀, iff_false, hpart, hFfix, Finset.card_empty, zero_add,
      Nat.not_odd_iff_even]
    exact hev_mov
private lemma pow_natCard_eq_one {A : Type*} [CommGroup A] [Finite A] (x : A) :
    x ^ Nat.card A = 1 := by
  let _ := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, pow_card_eq_one]
private noncomputable def oddGroupSqPerm {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) : Equiv.Perm A where
  toFun x := x ^ 2
  invFun x := x ^ (Nat.card A / 2 + 1)
  left_inv x := by
    change (x ^ 2) ^ (Nat.card A / 2 + 1) = x
    have hexp : 2 * (Nat.card A / 2 + 1) = Nat.card A + 1 := by
      obtain ⟨k, hk⟩ := hodd; omega
    rw [← pow_mul, hexp, pow_add, pow_natCard_eq_one, one_mul, pow_one]
  right_inv x := by
    change (x ^ (Nat.card A / 2 + 1)) ^ 2 = x
    have hexp : (Nat.card A / 2 + 1) * 2 = Nat.card A + 1 := by
      obtain ⟨k, hk⟩ := hodd; omega
    rw [← pow_mul, hexp, pow_add, pow_natCard_eq_one, one_mul, pow_one]
private lemma oddGroupSqPerm_apply {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) (x : A) :
    oddGroupSqPerm hodd x = x ^ 2 := rfl
private def natGroupConv {A : Type*} [Group A] [Fintype A] (f₁ f₂ : A → ℕ) (x : A) : ℕ :=
  ∑ y : A, f₁ y * f₂ (y⁻¹ * x)
private noncomputable def setNatInd {A : Type*} (T : Set A) (x : A) : ℕ :=
  @ite ℕ (x ∈ T) (Classical.propDecidable (x ∈ T)) 1 0
private lemma setNatInd_eq_of_iff {A : Type*} {T₁ T₂ : Set A} {x₁ x₂ : A}
    (h : x₁ ∈ T₁ ↔ x₂ ∈ T₂) : setNatInd T₁ x₁ = setNatInd T₂ x₂ := by
  classical
  change (if x₁ ∈ T₁ then 1 else 0) = (if x₂ ∈ T₂ then 1 else 0)
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.mp h1) h2
  · exact absurd (h.mpr h2) h1
  · rfl
private lemma natGroupConv_setNatInd_eq_card {A : Type*} [Group A] [Fintype A]
    (T : Set A) (x : A) [DecidablePred (fun y : A ↦ y ∈ T ∧ y⁻¹ * x ∈ T)] :
    natGroupConv (setNatInd T) (setNatInd T) x =
      (Finset.univ.filter (fun y : A ↦ y ∈ T ∧ y⁻¹ * x ∈ T)).card := by
  unfold natGroupConv setNatInd
  have hterm : ∀ y : A,
      (@ite ℕ (y ∈ T) (Classical.propDecidable _) 1 0) *
        (@ite ℕ (y⁻¹ * x ∈ T) (Classical.propDecidable _) 1 0) =
        if y ∈ T ∧ y⁻¹ * x ∈ T then 1 else 0 := fun y ↦ by split_ifs <;> simp_all
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.cast_id]
private lemma odd_natGroupConv_self_iff {A : Type*} [CommGroup A] [Fintype A]
    (hodd : Odd (Nat.card A)) (T : Set A) (x : A) :
    Odd (natGroupConv (setNatInd T) (setNatInd T) x) ↔ x ∈ oddGroupSqPerm hodd '' T := by
  classical
  let F := Finset.univ.filter (fun y : A ↦ y ∈ T ∧ y⁻¹ * x ∈ T)
  rw [natGroupConv_setNatInd_eq_card T x]
  let f : A → A := fun y ↦ y⁻¹ * x
  let y₀ : A := (oddGroupSqPerm hodd).symm x
  have hy₀_sq : y₀ ^ 2 = x := by
    have h := (oddGroupSqPerm hodd).apply_symm_apply x
    rwa [oddGroupSqPerm_apply] at h
  have hinv : ∀ y : A, f (f y) = y := fun y ↦ by
    change (y⁻¹ * x)⁻¹ * x = y
    rw [mul_inv_rev, inv_inv, mul_comm x⁻¹ y, inv_mul_cancel_right]
  have hmem : ∀ y ∈ F, f y ∈ F := fun y hy ↦ by
    obtain ⟨_, hy1, hy2⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2, ?_⟩
    change f (f y) ∈ T
    rwa [hinv y]
  have hfix : ∀ y : A, f y = y ↔ y = y₀ := fun y ↦ by
    change y⁻¹ * x = y ↔ y = y₀
    rw [inv_mul_eq_iff_eq_mul, ← sq]
    refine ⟨fun hxy ↦ (oddGroupSqPerm hodd).injective ?_, fun h ↦ by rw [h, hy₀_sq]⟩
    change y ^ 2 = y₀ ^ 2
    rw [← hxy, hy₀_sq]
  rw [odd_card_iff_of_invol_unique_fixed F f y₀ (fun y _ ↦ hinv y) hmem hfix]
  have hy₀_inv : y₀⁻¹ * x = y₀ := (hfix y₀).mpr rfl
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hy₀_inv, and_self, Set.mem_image]
  exact ⟨fun hy₀T ↦ ⟨y₀, hy₀T, (oddGroupSqPerm hodd).apply_symm_apply x⟩,
    fun ⟨z, hzT, hzx⟩ ↦ by
      have hz := congrArg (oddGroupSqPerm hodd).symm hzx
      rw [Equiv.symm_apply_apply] at hz
      have hyz : y₀ = z := hz.symm
      rwa [hyz]⟩

/-- **Pair-automorphism rigidity on twin-free odd-order abelian Cayley graphs**: for any finite
abelian group `A` of odd order and any `S : Set A` such that `SimpleGraph.mulCayley S` is twin-free
(without even assuming connectedness), every double-cover pair automorphism `(g₁, g₂)` of
`SimpleGraph.mulCayley S` satisfies `g₁ = g₂`. -/
theorem eq_of_isDoubleCoverPairAut_mulCayley_of_odd_card {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) {S : Set A}
    (htf : (SimpleGraph.mulCayley S).IsTwinFree) {g₁ g₂ : Equiv.Perm A}
    (hpair : (SimpleGraph.mulCayley S).IsDoubleCoverPairAut g₁ g₂) :
    g₁ = g₂ := by
  classical
  let _ := Fintype.ofFinite A
  let Γ := SimpleGraph.mulCayley S
  let S₀ := mulCayleySymmSet A S
  let G₀ : Subgroup (Equiv.Perm A × Equiv.Perm A) :=
    { carrier := {p | Γ.IsDoubleCoverPairAut p.1 p.2}
      one_mem' := Γ.isDoubleCoverPairAut_refl
      mul_mem' := fun hp hq ↦ hp.mul hq
      inv_mem' := fun hp ↦ hp.inv }
  let Stab₀ : Subgroup (Equiv.Perm A × Equiv.Perm A) :=
    { carrier := {p | Γ.IsDoubleCoverPairAut p.1 p.2 ∧ p.1 1 = 1}
      one_mem' := ⟨Γ.isDoubleCoverPairAut_refl, rfl⟩
      mul_mem' := fun {p q} hp hq ↦ ⟨hp.1.mul hq.1, by change p.1 (q.1 1) = 1; rw [hq.2, hp.2]⟩
      inv_mem' := fun {p} hp ↦ ⟨hp.1.inv, (Equiv.symm_apply_eq p.1).mpr hp.2.symm⟩ }
  have hmulL_mem : ∀ a : A, (Equiv.mulLeft a, Equiv.mulLeft a) ∈ G₀ := fun a ↦
    SimpleGraph.isDoubleCoverPairAut_of_iso (mulCayleyLeftAut A S a)
  have hinv_mem : (Equiv.inv A, Equiv.inv A) ∈ Stab₀ :=
    ⟨SimpleGraph.isDoubleCoverPairAut_of_iso (mulCayleyInvAut A S), inv_one⟩
  let IsLInv (f : A → ℕ) : Prop := ∀ p ∈ Stab₀, ∀ x : A, f (p.1 x) = f x
  let IsRInv (f : A → ℕ) : Prop := ∀ p ∈ Stab₀, ∀ x : A, f (p.2 x) = f x
  have hshift : ∀ {p : Equiv.Perm A × Equiv.Perm A}, p ∈ G₀ → ∀ u : A,
      ((Equiv.mulLeft (p.1 u)⁻¹, Equiv.mulLeft (p.1 u)⁻¹) * p *
        (Equiv.mulLeft u, Equiv.mulLeft u)) ∈ Stab₀ := fun {p} hp u ↦ by
    refine ⟨G₀.mul_mem (G₀.mul_mem (hmulL_mem (p.1 u)⁻¹) hp) (hmulL_mem u), ?_⟩
    change (p.1 u)⁻¹ * p.1 (u * 1) = 1
    rw [mul_one, inv_mul_cancel]
  have hL_pair : ∀ {f : A → ℕ}, IsLInv f → ∀ p ∈ G₀, ∀ u v : A,
      f ((p.1 u)⁻¹ * p.1 v) = f (u⁻¹ * v) := fun {f} hf p hp u v ↦ by
    have h := hf _ (hshift hp u) (u⁻¹ * v)
    change f ((p.1 u)⁻¹ * p.1 (u * (u⁻¹ * v))) = f (u⁻¹ * v) at h
    rwa [mul_inv_cancel_left] at h
  have hR_pair : ∀ {f : A → ℕ}, IsRInv f → ∀ p ∈ G₀, ∀ u v : A,
      f ((p.1 u)⁻¹ * p.2 v) = f (u⁻¹ * v) := fun {f} hf p hp u v ↦ by
    have h := hf _ (hshift hp u) (u⁻¹ * v)
    change f ((p.1 u)⁻¹ * p.2 (u * (u⁻¹ * v))) = f (u⁻¹ * v) at h
    rwa [mul_inv_cancel_left] at h
  have hconv_RR : ∀ {f₁ f₂ : A → ℕ}, IsRInv f₁ → IsRInv f₂ →
      IsLInv (natGroupConv f₁ f₂) := fun {f₁ f₂} h1 h2 p hp x ↦ by
    unfold natGroupConv; rw [← Equiv.sum_comp p.2]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [h1 p hp y, hR_pair h2 (p.2, p.1) hp.1.symm y x]
  have hconv_LL : ∀ {f₁ f₂ : A → ℕ}, IsLInv f₁ → IsLInv f₂ →
      IsLInv (natGroupConv f₁ f₂) := fun {f₁ f₂} h1 h2 p hp x ↦ by
    unfold natGroupConv; rw [← Equiv.sum_comp p.1]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [h1 p hp y, hL_pair h2 p hp.1 y x]
  have hconv_LR : ∀ {f₁ f₂ : A → ℕ}, IsLInv f₁ → IsRInv f₂ →
      IsRInv (natGroupConv f₁ f₂) := fun {f₁ f₂} h1 h2 p hp x ↦ by
    unfold natGroupConv; rw [← Equiv.sum_comp p.1]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [h1 p hp y, hR_pair h2 p hp.1 y x]
  let sqP := oddGroupSqPerm hodd
  have hsq_RtoL : ∀ {T : Set A}, IsRInv (setNatInd T) → IsLInv (setNatInd (sqP '' T)) :=
    fun {T} hT p hp x ↦ setNatInd_eq_of_iff (by
      rw [← odd_natGroupConv_self_iff hodd T (p.1 x), ← odd_natGroupConv_self_iff hodd T x,
        hconv_RR hT hT p hp x])
  have hsq_LtoL : ∀ {T : Set A}, IsLInv (setNatInd T) → IsLInv (setNatInd (sqP '' T)) :=
    fun {T} hT p hp x ↦ setNatInd_eq_of_iff (by
      rw [← odd_natGroupConv_self_iff hodd T (p.1 x), ← odd_natGroupConv_self_iff hodd T x,
        hconv_LL hT hT p hp x])
  have hrefine : ∀ {T : Set A}, IsRInv (setNatInd T) → IsLInv (setNatInd T) := fun {T} hT ↦ by
    have hpow : ∀ k : ℕ, IsLInv (setNatInd (((sqP ^ (k + 1) : Equiv.Perm A)) '' T)) := fun k ↦ by
      induction k with
      | zero => rw [zero_add, pow_one]; exact hsq_RtoL hT
      | succ k ih =>
        have himg : ((sqP ^ (k + 1 + 1) : Equiv.Perm A)) '' T =
            sqP '' (((sqP ^ (k + 1) : Equiv.Perm A)) '' T) := by
          ext z
          simp only [Set.mem_image, Equiv.Perm.coe_pow]
          exact ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨(sqP ^ (k + 1)) x, ⟨x, hx, rfl⟩,
              by rw [Function.iterate_succ_apply'] at hzx; exact hzx⟩,
            fun ⟨y, ⟨x, hx, hyx⟩, hzy⟩ ↦ ⟨x, hx,
              by rw [Function.iterate_succ_apply', hyx]; exact hzy⟩⟩
        rw [himg]; exact hsq_LtoL ih
    have hpos : 0 < orderOf sqP := orderOf_pos sqP
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = orderOf sqP := ⟨orderOf sqP - 1, by omega⟩
    have hm_inv := hpow m
    have hid : ((sqP ^ (m + 1) : Equiv.Perm A)) '' T = T := by
      rw [hm, pow_orderOf_eq_one, Equiv.Perm.coe_one, Set.image_id]
    rwa [hid] at hm_inv
  let W : A → Set A := fun a ↦ {y : A | ∃ p ∈ Stab₀, p.2 a = y}
  have hW_self : ∀ a : A, a ∈ W a := fun a ↦ ⟨1, Stab₀.one_mem, rfl⟩
  have hW_RInv : ∀ a : A, IsRInv (setNatInd (W a)) := fun a q hq x ↦ setNatInd_eq_of_iff
    ⟨fun ⟨p, hp, hpa⟩ ↦ ⟨q⁻¹ * p, Stab₀.mul_mem (Stab₀.inv_mem hq) hp, by
        change q.2⁻¹ (p.2 a) = x; rw [hpa]; exact q.2.symm_apply_apply x⟩,
     fun ⟨p, hp, hpa⟩ ↦ ⟨q * p, Stab₀.mul_mem hq hp, by
        change q.2 (p.2 a) = q.2 x; rw [hpa]⟩⟩
  have hW_inv : ∀ (a : A) {y : A}, y ∈ W a → y⁻¹ ∈ W a := fun a {y} ⟨p, hp, hpa⟩ ↦
    ⟨(Equiv.inv A, Equiv.inv A) * p, Stab₀.mul_mem hinv_mem hp, by
      change (p.2 a)⁻¹ = y⁻¹; rw [hpa]⟩
  have hW_trans : ∀ {h a : A}, h ∈ W 1 → h * a ∈ W a := fun {h a} hh ↦ by
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := hW_inv 1 hh
    have heval := hconv_LR (hrefine (hW_RInv a)) (hW_RInv a) p₀ hp₀ 1
    rw [hp₀_eq, natGroupConv_setNatInd_eq_card (W a) h⁻¹,
      natGroupConv_setNatInd_eq_card (W a) 1] at heval
    let F₁ := Finset.univ.filter (fun y : A ↦ y ∈ W a)
    let Fh := Finset.univ.filter (fun y : A ↦ y ∈ W a ∧ y⁻¹ * h⁻¹ ∈ W a)
    have hF1_eq : Finset.univ.filter (fun y : A ↦ y ∈ W a ∧ y⁻¹ * 1 ∈ W a) = F₁ := by
      ext y
      simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and, mul_one, and_iff_left_iff_imp]
      exact hW_inv a
    rw [hF1_eq] at heval
    have hsub : Fh ⊆ F₁ := fun y hy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
    have hFeq : Fh = F₁ := Finset.eq_of_subset_of_card_le hsub (le_of_eq heval.symm)
    have ha_mem : a ∈ Fh := hFeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_self a⟩
    have hprod := hW_inv a (Finset.mem_filter.mp ha_mem).2.2
    rwa [mul_inv_rev, inv_inv, inv_inv] at hprod
  have hS0_R : ∀ {p : Equiv.Perm A × Equiv.Perm A}, p ∈ Stab₀ → ∀ {z : A}, z ∈ S₀ → p.2 z ∈ S₀ :=
    fun {p} hp {z} hz ↦ by
      have hadj : Γ.Adj 1 z := by
        change (SimpleGraph.mulCayley S).Adj 1 z
        rw [mulCayley_adj_iff_mem_mulCayleySymmSet, inv_one, one_mul]; exact hz
      have hadj' : (SimpleGraph.mulCayley S).Adj (p.1 1) (p.2 z) := (hp.1 1 z).mpr hadj
      rwa [hp.2, mulCayley_adj_iff_mem_mulCayleySymmSet, inv_one, one_mul] at hadj'
  have hW1_triv : ∀ {h : A}, h ∈ W 1 → h = 1 := fun {h} hh ↦ by
    have hmem_iff : ∀ w : A, h * w ∈ S₀ ↔ w ∈ S₀ := fun w ↦
      ⟨fun hhw ↦ by
        obtain ⟨p, hp, hpa⟩ := hW_trans (hW_inv 1 hh) (a := h * w)
        rw [inv_mul_cancel_left] at hpa; exact hpa ▸ hS0_R hp hhw,
       fun hw ↦ by
        obtain ⟨p, hp, hpa⟩ := hW_trans hh (a := w)
        exact hpa ▸ hS0_R hp hw⟩
    have hN : (SimpleGraph.mulCayley S).neighborSet h⁻¹ =
        (SimpleGraph.mulCayley S).neighborSet 1 := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, mulCayley_adj_iff_mem_mulCayleySymmSet,
        inv_inv, inv_one, one_mul]
      exact hmem_iff w
    exact inv_eq_one.mp (htf hN)
  ext x
  have h1_eq := hW1_triv (h := ((Equiv.mulLeft (g₁ x)⁻¹, Equiv.mulLeft (g₁ x)⁻¹) * (g₁, g₂) *
    (Equiv.mulLeft x, Equiv.mulLeft x)).2 1) ⟨_, hshift hpair x, rfl⟩
  change (g₁ x)⁻¹ * g₂ (x * 1) = 1 at h1_eq
  rwa [mul_one, inv_mul_eq_one] at h1_eq

/-- **Morris's Theorem on Odd-Order Abelian Cayley Graphs**: if `A` is a finite abelian group
of odd order and `SimpleGraph.mulCayley S` is connected and twin-free, then
`SimpleGraph.mulCayley S` is stable (`(SimpleGraph.mulCayley S).IsStable`). -/
theorem isStable_mulCayley_of_odd_card {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) {S : Set A}
    (hconn : (SimpleGraph.mulCayley S).Connected)
    (htf : (SimpleGraph.mulCayley S).IsTwinFree) :
    (SimpleGraph.mulCayley S).IsStable := by
  by_cases hnt : Nontrivial A
  · have hnb := not_isBipartite_mulCayley_of_odd_card hodd hnt hconn
    by_contra hns
    obtain ⟨g₁, g₂, hne, hpair⟩ :=
      ((SimpleGraph.mulCayley S).not_isStable_iff_exists_pairAut hconn hnb).mp hns
    exact hne (eq_of_isDoubleCoverPairAut_mulCayley_of_odd_card hodd htf hpair)
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    exact isStable_of_subsingleton _

/-- Equivalence between `Digraph.IsTwinFree (Digraph.cayley G S)` and
`(SimpleGraph.mulCayley S).IsTwinFree` when `1 ∉ S` and `S⁻¹ = S`. -/
theorem isTwinFree_cayley_iff_mulCayley {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hinv : S⁻¹ = S) :
    (Digraph.cayley G S).IsTwinFree ↔ (SimpleGraph.mulCayley S).IsTwinFree := by
  rw [Digraph.isTwinFree_iff_sameNeighbor_eq, SimpleGraph.isTwinFree_iff]
  have hsame : ∀ u v : G, (Digraph.cayley G S).SameNeighbor u v ↔
      (SimpleGraph.mulCayley S).neighborSet u = (SimpleGraph.mulCayley S).neighborSet v := by
    intro u v
    rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff,
      Set.ext_iff]
    simp only [Digraph.cayley_adj, SimpleGraph.mem_neighborSet,
      mulCayley_adj_of_loopless_symm h1 hinv]
    have hinv_mem : ∀ z : G, z⁻¹ ∈ S ↔ z ∈ S := fun z ↦ by
      simpa [Set.mem_inv] using Set.ext_iff.mp hinv z
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun w ↦ ?_⟩⟩
    have hw := h w
    have hu : w⁻¹ * u ∈ S ↔ u⁻¹ * w ∈ S := by
      have : (u⁻¹ * w)⁻¹ = w⁻¹ * u := by simp [mul_inv_rev]
      rw [← this, hinv_mem]
    have hv : w⁻¹ * v ∈ S ↔ v⁻¹ * w ∈ S := by
      have : (v⁻¹ * w)⁻¹ = w⁻¹ * v := by simp [mul_inv_rev]
      rw [← this, hinv_mem]
    rwa [hu, hv]
  exact forall₂_congr fun u v ↦ imp_congr_left (hsame u v)

/-- **Pair-automorphism rigidity for arbitrary self-inverse connection sets (`S⁻¹ = S`)**: on a
finite abelian group `A` of odd order, if `S⁻¹ = S` (allowing either `1 ∉ S` or `1 ∈ S`) and
`Digraph.cayley A S` is twin-free, then every pair of permutations `(g₁, g₂)` satisfying
`(g₁ u)⁻¹ * g₂ v ∈ S ↔ u⁻¹ * v ∈ S` for all `u, v : A` obeys `g₁ = g₂`. -/
theorem eq_of_symmCayleyPairAut_of_odd_card {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S)
    (htf : (Digraph.cayley A S).IsTwinFree) {g₁ g₂ : Equiv.Perm A}
    (hpair : ∀ u v : A, (g₁ u)⁻¹ * g₂ v ∈ S ↔ u⁻¹ * v ∈ S) :
    g₁ = g₂ := by
  by_cases h1 : (1 : A) ∈ S
  · let T : Set A := Sᶜ
    have h1T : (1 : A) ∉ T := fun h ↦ h h1
    have hinvT : T⁻¹ = T := by
      ext x
      have hx : x⁻¹ ∈ S ↔ x ∈ S := by simpa [Set.mem_inv] using Set.ext_iff.mp hinv x
      simp [T, Set.mem_inv, hx]
    have htfT : (Digraph.cayley A T).IsTwinFree := by
      rw [Digraph.isTwinFree_iff_sameNeighbor_eq] at htf ⊢
      intro u v huv
      refine htf ?_
      rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff]
        at huv ⊢
      simp only [Digraph.cayley_adj, T, Set.mem_compl_iff, not_iff_not] at huv
      exact huv
    have htfG : (SimpleGraph.mulCayley T).IsTwinFree :=
      (isTwinFree_cayley_iff_mulCayley h1T hinvT).mp htfT
    have hpairT : (SimpleGraph.mulCayley T).IsDoubleCoverPairAut g₁ g₂ := fun u v ↦ by
      rw [mulCayley_adj_of_loopless_symm h1T hinvT, mulCayley_adj_of_loopless_symm h1T hinvT]
      exact not_iff_not.mpr (hpair u v)
    exact eq_of_isDoubleCoverPairAut_mulCayley_of_odd_card hodd htfG hpairT
  · have htfG : (SimpleGraph.mulCayley S).IsTwinFree :=
      (isTwinFree_cayley_iff_mulCayley h1 hinv).mp htf
    have hpairS : (SimpleGraph.mulCayley S).IsDoubleCoverPairAut g₁ g₂ := fun u v ↦ by
      rw [mulCayley_adj_of_loopless_symm h1 hinv, mulCayley_adj_of_loopless_symm h1 hinv]
      exact hpair u v
    exact eq_of_isDoubleCoverPairAut_mulCayley_of_odd_card hodd htfG hpairS

/-- Canonical vertex equivalence `(ZMod 2 × V) ≃ (V ⊕ V)` identifying `(0, v)` with `Sum.inl v`
and `(1, v)` with `Sum.inr v`. -/
def zmodTwoProdEquivSum (V : Type*) : ZMod 2 × V ≃ V ⊕ V where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun
    | .inl v => (0, v)
    | .inr v => (1, v)
  left_inv := fun ⟨i, v⟩ ↦ by rcases zmod_two_eq_zero_or_one i with rfl | rfl <;> rfl
  right_inv := fun x ↦ by rcases x with v | v <;> rfl

/-- Evaluation of `zmodTwoProdEquivSum` at `(0, v)`. -/
@[simp, grind =] theorem zmodTwoProdEquivSum_zero (V : Type*) (v : V) :
    zmodTwoProdEquivSum V (0, v) = .inl v := rfl

/-- Evaluation of `zmodTwoProdEquivSum` at `(1, v)`. -/
@[simp, grind =] theorem zmodTwoProdEquivSum_one (V : Type*) (v : V) :
    zmodTwoProdEquivSum V (1, v) = .inr v := rfl

/-- Evaluation of `(zmodTwoProdEquivSum V).symm` at `Sum.inl v`. -/
@[simp, grind =] theorem zmodTwoProdEquivSum_symm_inl (V : Type*) (v : V) :
    (zmodTwoProdEquivSum V).symm (.inl v) = (0, v) := rfl

/-- Evaluation of `(zmodTwoProdEquivSum V).symm` at `Sum.inr v`. -/
@[simp, grind =] theorem zmodTwoProdEquivSum_symm_inr (V : Type*) (v : V) :
    (zmodTwoProdEquivSum V).symm (.inr v) = (1, v) := rfl

/-- Canonical graph isomorphism identifying any `ZMod 2 × G` bipartite graph `B` having cross-edges
`B.Adj (0, x) (1, y) ↔ x⁻¹ * y ∈ S` (with `1 ∉ S` and `S⁻¹ = S`) with the canonical bipartite
double cover `(SimpleGraph.mulCayley S).bipartiteDoubleCover`. -/
def zmodTwoProdIsoDoubleCover {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hinv : S⁻¹ = S) (B : SimpleGraph (ZMod 2 × G))
    (h01 : ∀ x y : G, B.Adj (0, x) (1, y) ↔ x⁻¹ * y ∈ S)
    (hsame : ∀ (i : ZMod 2) (x y : G), ¬ B.Adj (i, x) (i, y)) :
    B ≃g (SimpleGraph.mulCayley S).bipartiteDoubleCover where
  toEquiv := zmodTwoProdEquivSum G
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    have hinv_mem : ∀ z : G, z⁻¹ ∈ S ↔ z ∈ S := fun z ↦ by
      simpa [Set.mem_inv] using Set.ext_iff.mp hinv z
    rcases zmod_two_eq_zero_or_one i with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one j with rfl | rfl
    · change False ↔ B.Adj (0, x) (0, y)
      exact ⟨False.elim, hsame 0 x y⟩
    · change (SimpleGraph.mulCayley S).Adj x y ↔ B.Adj (0, x) (1, y)
      rw [mulCayley_adj_of_loopless_symm h1 hinv, h01]
    · change (SimpleGraph.mulCayley S).Adj x y ↔ B.Adj (1, x) (0, y)
      rw [mulCayley_adj_of_loopless_symm h1 hinv, B.adj_comm, h01 y x]
      have : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by simp [mul_inv_rev]
      rw [← this, hinv_mem]
    · change False ↔ B.Adj (1, x) (1, y)
      exact ⟨False.elim, hsame 1 x y⟩

end MorrisStability


/-! ### 3. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses
private lemma zmod_mulCayley_adj_iff {n : ℕ} (J : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ J) (hsymm : ∀ x : ZMod n, -x ∈ J ↔ x ∈ J)
    (u v : Multiplicative (ZMod n)) :
    (SimpleGraph.mulCayley (Multiplicative.ofAdd '' (J : Set (ZMod n)))).Adj u v ↔
      v.toAdd - u.toAdd ∈ J := by
  have hmem : ∀ z : Multiplicative (ZMod n),
      z ∈ Multiplicative.ofAdd '' (J : Set (ZMod n)) ↔ z.toAdd ∈ J := fun z ↦
    ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hz ↦ ⟨z.toAdd, hz, rfl⟩⟩
  have h1 : (1 : Multiplicative (ZMod n)) ∉ Multiplicative.ofAdd '' (J : Set (ZMod n)) := by
    rw [hmem]; exact h0
  have hinv : (Multiplicative.ofAdd '' (J : Set (ZMod n)))⁻¹ =
      Multiplicative.ofAdd '' (J : Set (ZMod n)) := by
    ext z; rw [Set.mem_inv, hmem, hmem]; exact hsymm z.toAdd
  rw [mulCayley_adj_of_loopless_symm h1 hinv, hmem]
  change -u.toAdd + v.toAdd ∈ J ↔ v.toAdd - u.toAdd ∈ J
  rw [sub_eq_add_neg, add_comm]
private lemma zmod_mulCayley_connected {n : ℕ} [NeZero n] (J : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ J) (hsymm : ∀ x : ZMod n, -x ∈ J ↔ x ∈ J) (h1 : (1 : ZMod n) ∈ J) :
    (SimpleGraph.mulCayley (Multiplicative.ofAdd '' (J : Set (ZMod n)))).Connected := by
  let S := Multiplicative.ofAdd '' (J : Set (ZMod n))
  have hstep : ∀ x : ZMod n,
      (SimpleGraph.mulCayley S).Reachable (Multiplicative.ofAdd x)
        (Multiplicative.ofAdd (x + 1)) := fun x ↦
    SimpleGraph.Adj.reachable ((zmod_mulCayley_adj_iff J h0 hsymm _ _).mpr (by
      change (x + 1) - x ∈ J; have : (x + 1) - x = 1 := by ring
      rwa [this]))
  have hreach0 : ∀ k : ℕ, (SimpleGraph.mulCayley S).Reachable (Multiplicative.ofAdd 0)
      (Multiplicative.ofAdd (k : ZMod n)) := fun k ↦ by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ]; exact ih.trans (hstep k)
  refine ⟨fun u v ↦ ?_⟩
  have hu : u = Multiplicative.ofAdd (u.toAdd.val : ZMod n) := by rw [ZMod.natCast_zmod_val]; rfl
  have hv : v = Multiplicative.ofAdd (v.toAdd.val : ZMod n) := by rw [ZMod.natCast_zmod_val]; rfl
  rw [hu, hv]
  exact (hreach0 u.toAdd.val).symm.trans (hreach0 v.toAdd.val)
private lemma zmod_mulCayley_isTwinFree {n : ℕ} (J : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ J) (hsymm : ∀ x : ZMod n, -x ∈ J ↔ x ∈ J)
    (hcheck : ∀ a b : ZMod n, (∀ w : ZMod n, (w - a ∈ J ↔ w - b ∈ J)) → a = b) :
    (SimpleGraph.mulCayley (Multiplicative.ofAdd '' (J : Set (ZMod n)))).IsTwinFree := by
  rw [SimpleGraph.isTwinFree_iff]
  intro u v huv
  refine Multiplicative.toAdd.injective (hcheck u.toAdd v.toAdd fun w ↦ ?_)
  have hw := Set.ext_iff.mp huv (Multiplicative.ofAdd w)
  rwa [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet,
    zmod_mulCayley_adj_iff J h0 hsymm, zmod_mulCayley_adj_iff J h0 hsymm] at hw

/-- Intended-domain witness for Morris's odd-order abelian Cayley graph stability theorem:
the `5`-cycle Cayley graph on `Multiplicative (ZMod 5)` with jump set `{ofAdd 1, ofAdd 4}` is
connected, twin-free, non-complete, and stable. -/
theorem isStable_mulCayley_zmod_five_cycle :
    let S : Set (Multiplicative (ZMod 5)) :=
      Multiplicative.ofAdd '' (({1, 4} : Finset (ZMod 5)) : Set (ZMod 5))
    (SimpleGraph.mulCayley S).Connected ∧ (SimpleGraph.mulCayley S).IsTwinFree ∧
      SimpleGraph.mulCayley S ≠ ⊤ ∧ (SimpleGraph.mulCayley S).IsStable := by
  intro S
  let J : Finset (ZMod 5) := {1, 4}
  have h0 : (0 : ZMod 5) ∉ J := by decide
  have hsymm : ∀ x : ZMod 5, -x ∈ J ↔ x ∈ J := by decide
  have hodd : Odd (Nat.card (Multiplicative (ZMod 5))) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 5]; exact ⟨2, rfl⟩
  have hconn := zmod_mulCayley_connected J h0 hsymm (by decide)
  have htf := zmod_mulCayley_isTwinFree J h0 hsymm (by decide)
  have hnetop : SimpleGraph.mulCayley S ≠ ⊤ := fun htop ↦ by
    have hadj : (SimpleGraph.mulCayley S).Adj
        (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 2) := by
      rw [htop, SimpleGraph.top_adj]; decide
    rw [zmod_mulCayley_adj_iff J h0 hsymm] at hadj; exact absurd hadj (by decide)
  exact ⟨hconn, htf, hnetop, isStable_mulCayley_of_odd_card hodd hconn htf⟩

/-- Sharpness witness for the `Odd (Nat.card A)` hypothesis in `isStable_mulCayley_of_odd_card`:
on the finite abelian group `Multiplicative (ZMod 12)` of even order `12`, the `5`-regular Cayley
graph with jump set `{1, 2, 6, 10, 11}` is connected, non-bipartite, and twin-free, yet is
unstable. -/
theorem not_isStable_mulCayley_zmod_twelve_circulant :
    let S : Set (Multiplicative (ZMod 12)) :=
      Multiplicative.ofAdd '' (({1, 2, 6, 10, 11} : Finset (ZMod 12)) : Set (ZMod 12))
    (SimpleGraph.mulCayley S).Connected ∧ ¬ (SimpleGraph.mulCayley S).IsBipartite ∧
      (SimpleGraph.mulCayley S).IsTwinFree ∧ ¬ (SimpleGraph.mulCayley S).IsStable := by
  intro S
  let J : Finset (ZMod 12) := {1, 2, 6, 10, 11}
  have h0 : (0 : ZMod 12) ∉ J := by decide
  have hsymm : ∀ x : ZMod 12, -x ∈ J ↔ x ∈ J := by decide
  have hconn := zmod_mulCayley_connected J h0 hsymm (by decide)
  have htf := zmod_mulCayley_isTwinFree J h0 hsymm (by decide)
  have hnb : ¬ (SimpleGraph.mulCayley S).IsBipartite := fun ⟨c⟩ ↦ by
    have h01 := (zmod_mulCayley_adj_iff J h0 hsymm
      (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)).mpr (by decide)
    have h12 := (zmod_mulCayley_adj_iff J h0 hsymm
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)).mpr (by decide)
    have h02 := (zmod_mulCayley_adj_iff J h0 hsymm
      (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 2)).mpr (by decide)
    have ha : (c (Multiplicative.ofAdd 0)).val < 2 := (c (Multiplicative.ofAdd 0)).isLt
    have hb : (c (Multiplicative.ofAdd 1)).val < 2 := (c (Multiplicative.ofAdd 1)).isLt
    have hc : (c (Multiplicative.ofAdd 2)).val < 2 := (c (Multiplicative.ofAdd 2)).isLt
    have hne01 : (c (Multiplicative.ofAdd 0)).val ≠ (c (Multiplicative.ofAdd 1)).val :=
      fun h ↦ c.valid h01 (Fin.ext h)
    have hne12 : (c (Multiplicative.ofAdd 1)).val ≠ (c (Multiplicative.ofAdd 2)).val :=
      fun h ↦ c.valid h12 (Fin.ext h)
    have hne02 : (c (Multiplicative.ofAdd 0)).val ≠ (c (Multiplicative.ofAdd 2)).val :=
      fun h ↦ c.valid h02 (Fin.ext h)
    omega
  let g₁Add : Equiv.Perm (ZMod 12) :=
    { toFun := fun i ↦ if i.val % 2 = 0 then i + 4 else i
      invFun := fun i ↦ if i.val % 2 = 0 then i + 8 else i
      left_inv := by decide, right_inv := by decide }
  let g₂Add : Equiv.Perm (ZMod 12) :=
    { toFun := fun i ↦ if i.val % 2 = 0 then i else i + 4
      invFun := fun i ↦ if i.val % 2 = 0 then i else i + 8
      left_inv := by decide, right_inv := by decide }
  let g₁ := Multiplicative.toAdd.trans (g₁Add.trans Multiplicative.ofAdd)
  let g₂ := Multiplicative.toAdd.trans (g₂Add.trans Multiplicative.ofAdd)
  have hne : g₁ ≠ g₂ := fun heq ↦
    absurd (congrArg Multiplicative.toAdd (DFunLike.congr_fun heq (Multiplicative.ofAdd 0)))
      (by decide)
  have hpair : (SimpleGraph.mulCayley S).IsDoubleCoverPairAut g₁ g₂ := by
    have hcheck : ∀ a b : ZMod 12, g₂Add b - g₁Add a ∈ J ↔ b - a ∈ J := by decide
    intro u v; rw [zmod_mulCayley_adj_iff J h0 hsymm, zmod_mulCayley_adj_iff J h0 hsymm]
    exact hcheck u.toAdd v.toAdd
  exact ⟨hconn, hnb, htf,
    ((SimpleGraph.mulCayley S).not_isStable_iff_exists_pairAut hconn hnb).mpr ⟨g₁, g₂, hne, hpair⟩⟩

end Witnesses

end Papers.arxiv_2411_07652
