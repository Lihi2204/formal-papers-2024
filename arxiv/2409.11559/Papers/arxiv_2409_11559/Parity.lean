module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Benchmarks
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.ENSplitting
public import Papers.arxiv_2409_11559.Isos

import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Parity of $M + F$, Genus, and $\delta$-Invariant

This module formalizes the parity theorem $2 \mid (M(\mathcal{T}) + F(\mathcal{T}))$ and the
integer genus $g(\mathcal{T})$ and $\delta$-invariant $\delta(\mathcal{T})$ of decorated trees
under standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.even_M_add_F`,
  `Papers.arxiv_2409_11559.DecoratedTree.two_dvd_M_add_F`,
  `Papers.arxiv_2409_11559.DecoratedTree.modEq_M_add_F_zero`: for every decorated tree
  $\mathcal{T}$, $M(\mathcal{T}) + F(\mathcal{T})$ is even, proved by strong induction on
  $|\mathcal{V}|$ via Eisenbud–Neumann edge splitting and explicit modulo-$2$ analysis of
  zero-vertex and one-vertex trees.
* `Papers.arxiv_2409_11559.DecoratedTree.genus`,
  `Papers.arxiv_2409_11559.DecoratedTree.deltaInv`: the integer genus
  $g(\mathcal{T}) = (2 - M(\mathcal{T}) - F(\mathcal{T})) / 2$ and $\delta$-invariant
  $\delta(\mathcal{T}) = (F(\mathcal{T}) - M(\mathcal{T})) / 2$, together with exact linear
  identities, rational cast formulas, empty-tree evaluations, and isomorphism invariance
  (`DecoratedTree.Iso.genus_eq`, `DecoratedTree.Iso.deltaInv_eq`).

## Source correspondence

* Evenness of $M(\mathcal{T}) + F(\mathcal{T})$ — `DecoratedTree.even_M_add_F`,
  `DecoratedTree.two_dvd_M_add_F`, `DecoratedTree.modEq_M_add_F_zero`
* Genus $g(\mathcal{T})$ and $\delta$-invariant $\delta(\mathcal{T})$ — `DecoratedTree.genus`,
  `DecoratedTree.deltaInv`, `DecoratedTree.two_mul_genus`, `DecoratedTree.two_mul_deltaInv`,
  `DecoratedTree.genus_add_deltaInv`, `DecoratedTree.deltaInv_sub_genus`,
  `DecoratedTree.cast_genus_rat`, `DecoratedTree.cast_deltaInv_rat`,
  `emptyDecoratedTree_genus`, `emptyDecoratedTree_deltaInv`,
  `DecoratedTree.Iso.genus_eq`, `DecoratedTree.Iso.deltaInv_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u v

namespace DecoratedTree

/-! ### Modulo-`2` arithmetic helpers -/

section ModTwoHelpers

private theorem even_iff_modEq_zero {x : ℤ} : Even x ↔ x ≡ 0 [ZMOD 2] :=
  even_iff_two_dvd.trans Int.modEq_zero_iff_dvd.symm

private theorem modEq_two_dichotomy (x : ℤ) : x ≡ 0 [ZMOD 2] ∨ x ≡ 1 [ZMOD 2] := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · exact Or.inl h
  · exact Or.inr h

private theorem not_two_dvd_iff_modEq_one {x : ℤ} : ¬(2 : ℤ) ∣ x ↔ x ≡ 1 [ZMOD 2] := by
  rw [Int.dvd_iff_emod_eq_zero]
  change x % 2 ≠ 0 ↔ x % 2 = 1 % 2
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> omega

private theorem gcd_modEq_two {a a' b b' : ℤ} (ha : a ≡ a' [ZMOD 2]) (hb : b ≡ b' [ZMOD 2]) :
    (Int.gcd a b : ℤ) ≡ (Int.gcd a' b' : ℤ) [ZMOD 2] := by
  have hdvd_iff : ∀ x y : ℤ, (2 : ℤ) ∣ (Int.gcd x y : ℤ) ↔ (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y :=
    fun x y ↦ ⟨fun h ↦ ⟨dvd_trans h (Int.gcd_dvd_left x y), dvd_trans h (Int.gcd_dvd_right x y)⟩,
      fun ⟨hx, hy⟩ ↦ Int.dvd_coe_gcd hx hy⟩
  have hgcd : (2 : ℤ) ∣ (Int.gcd a b : ℤ) ↔ (2 : ℤ) ∣ (Int.gcd a' b' : ℤ) := by
    rw [hdvd_iff, hdvd_iff, ha.dvd_iff, hb.dvd_iff]
  simp only [Int.dvd_iff_emod_eq_zero] at hgcd
  change (Int.gcd a b : ℤ) % 2 = (Int.gcd a' b' : ℤ) % 2
  rcases Int.emod_two_eq_zero_or_one (Int.gcd a b : ℤ) with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one (Int.gcd a' b' : ℤ) with h2 | h2 <;> omega

private theorem gcd_zero_right_modEq_two (s : ℤ) : (Int.gcd s 0 : ℤ) ≡ s [ZMOD 2] := by
  rw [Int.gcd_zero_right]
  change (s.natAbs : ℤ) % 2 = s % 2
  rcases Int.natAbs_eq s with h | h <;> omega

private theorem gcd_zero_left_modEq_two (s : ℤ) : (Int.gcd 0 s : ℤ) ≡ s [ZMOD 2] := by
  rw [Int.gcd_comm]
  exact gcd_zero_right_modEq_two s

private theorem sum_modEq_two {ι : Type*} (S : Finset ι) {g₁ g₂ : ι → ℤ}
    (h : ∀ i ∈ S, g₁ i ≡ g₂ i [ZMOD 2]) :
    (∑ i ∈ S, g₁ i) ≡ (∑ i ∈ S, g₂ i) [ZMOD 2] := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem sum_modEq_zero {ι : Type*} (S : Finset ι) {g : ι → ℤ}
    (h : ∀ i ∈ S, g i ≡ 0 [ZMOD 2]) :
    (∑ i ∈ S, g i) ≡ 0 [ZMOD 2] := by
  simpa only [Finset.sum_const_zero] using sum_modEq_two S h

private theorem sum_modEq_const {ι : Type*} (S : Finset ι) {g : ι → ℤ} (c : ℤ)
    (h : ∀ i ∈ S, g i ≡ c [ZMOD 2]) :
    (∑ i ∈ S, g i) ≡ (S.card : ℤ) * c [ZMOD 2] := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using sum_modEq_two S h

private theorem prod_modEq_one {ι : Type*} (S : Finset ι) {g : ι → ℤ}
    (h : ∀ i ∈ S, g i ≡ 1 [ZMOD 2]) :
    (∏ i ∈ S, g i) ≡ 1 [ZMOD 2] := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa only [one_mul] using
      (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem prod_modEq_zero_of_mem {ι : Type*} (S : Finset ι) {g : ι → ℤ}
    {i₀ : ι} (hi₀ : i₀ ∈ S) (h0 : (2 : ℤ) ∣ g i₀) :
    (∏ i ∈ S, g i) ≡ 0 [ZMOD 2] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_trans h0 (Finset.dvd_prod_of_mem g hi₀))

private theorem star_M_modEq_two (m n : ℕ) (x : ℤ) :
    -x * ((m : ℤ) + (n : ℤ) - 2) + (m : ℤ) * x ≡ (n : ℤ) * x [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨((n : ℤ) - 1) * x, ?_⟩
  ring

private theorem gcd_sub_self_right (a b : ℤ) : Int.gcd a (b - a) = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · rw [← Int.ofNat_dvd]
    refine Int.dvd_coe_gcd (Int.gcd_dvd_left a (b - a)) ?_
    have h1 := Int.gcd_dvd_left a (b - a)
    have h2 := Int.gcd_dvd_right a (b - a)
    have hsum := dvd_add h2 h1
    rwa [sub_add_cancel] at hsum
  · rw [← Int.ofNat_dvd]
    exact Int.dvd_coe_gcd (Int.gcd_dvd_left a b)
      (dvd_sub (Int.gcd_dvd_right a b) (Int.gcd_dvd_left a b))

end ModTwoHelpers

/-! ### Zero-vertex base case (`|V| = 0`) -/

section ZeroVertices

private theorem even_M_add_F_of_card_eq_zero {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) (hV0 : Fintype.card V = 0) :
    Even (T.M + T.F) := by
  classical
  have hV_empty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
  rcases isEmpty_or_nonempty A with hA_empty | hA_ne
  · have hz : T.zeroCells = ∅ := by
      ext x
      rcases x with v | α
      · exact (hV_empty.false v).elim
      · exact (hA_empty.false α).elim
    have hnz : T.nonZeroArrows = ∅ := by
      ext α
      exact (hA_empty.false α).elim
    rw [T.M_def, T.F_def, hz, hnz]
    simp
  · obtain ⟨α₀⟩ := hA_ne
    obtain ⟨α₁, hα₁_eq⟩ : ∃ α₁ : A, T.arrowNeighbor α₀ = .inr α₁ := by
      rcases h : T.arrowNeighbor α₀ with v | α₁
      · exact (hV_empty.false v).elim
      · exact ⟨α₁, rfl⟩
    have hadj01 : T.graph.Adj (.inr α₀) (.inr α₁) := hα₁_eq ▸ T.arrowNeighbor_adj α₀
    have hne01 : α₀ ≠ α₁ := fun h ↦ hadj01.ne (congrArg Sum.inr h)
    have htwo : ∀ β : A, β = α₀ ∨ β = α₁ := by
      intro β
      by_cases hβ : β = α₀
      · exact Or.inl hβ
      · right
        have hne : (.inr α₀ : V ⊕ A) ≠ .inr β := Sum.inr_injective.ne (Ne.symm hβ)
        let p := T.uniquePath (.inr α₀) (.inr β)
        have hp : p.IsPath := T.uniquePath_isPath (.inr α₀) (.inr β)
        have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
        have hsnd : p.snd = .inr α₁ :=
          (T.adj_inr_iff.mp (p.adj_snd hnil)).trans hα₁_eq
        have hmem : Sum.inr α₁ ∈ p.support := hsnd ▸ p.getVert_mem_support 1
        rcases T.eq_endpoints_of_inr_mem_support hp hmem with h1 | h2
        · exact (hne01 (Sum.inr.inj h1).symm).elim
        · exact (Sum.inr.inj h2).symm
    let vEquiv : V ≃ Empty :=
      { toFun := fun v ↦ (hV_empty.false v).elim
        invFun := Empty.elim
        left_inv := fun v ↦ (hV_empty.false v).elim
        right_inv := fun e ↦ e.elim }
    let aEquiv : A ≃ Bool :=
      { toFun := fun β ↦ decide (β = α₁)
        invFun := fun b ↦ if b then α₁ else α₀
        left_inv := fun β ↦ by
          rcases htwo β with rfl | rfl
          · simp [hne01]
          · simp
        right_inv := fun b ↦ by
          cases b
          · simp [hne01]
          · simp }
    let φ : T.Iso (twoArrowTree (T.f α₀) (T.f α₁)) :=
      { vertEquiv := vEquiv
        arrowEquiv := aEquiv
        adj_iff := fun x y ↦ by
          rcases x with v | β₁
          · exact (hV_empty.false v).elim
          · rcases y with v | β₂
            · exact (hV_empty.false v).elim
            · change twoArrowGraph.Adj (.inr (decide (β₁ = α₁))) (.inr (decide (β₂ = α₁))) ↔
                T.graph.Adj (.inr β₁) (.inr β₂)
              rw [twoArrowGraph_adj_iff]
              rcases htwo β₁ with rfl | rfl <;> rcases htwo β₂ with rfl | rfl
              · simp [hne01]
              · simp [hne01, hadj01]
              · simp [hne01, hadj01.symm]
              · simp
        f_map := fun β ↦ by
          rcases htwo β with rfl | rfl
          · simp [aEquiv, hne01]
          · simp [aEquiv]
        adjDec_map := fun {x y} h₁ h₂ ↦ by
          rcases x with v | β₁
          · exact (hV_empty.false v).elim
          · rw [twoArrowTree_adjDec (T.f α₀) (T.f α₁) h₂, T.adjDec_inr h₁] }
    rw [← φ.M_eq, ← φ.F_eq]
    exact twoArrowTree_even_M_add_F (T.f α₀) (T.f α₁)

end ZeroVertices

/-! ### One-vertex star base case (`|V| = 1`) -/

section OneVertex

private theorem pVal_arrowEdge_eq_mult {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) (β : A) :
    T.pVal (.inr β) (T.arrowEdge β) = T.mult (.inr β) := by
  classical
  have hdir : ∀ γ : A, γ ∈ T.arrowDir (.inr β) (T.arrowEdge β) ↔
      γ ∈ T.nonZeroArrows ∧ (.inr β : V ⊕ A) ≠ .inr γ := by
    intro γ
    rw [T.mem_arrowDir]
    refine and_congr_right fun _ ↦ ⟨fun hm h ↦ ?_, fun hne ↦ ?_⟩
    · rw [← h, T.uniquePath_self] at hm
      exact List.not_mem_nil hm
    · have hnil : ¬(T.uniquePath (.inr β) (.inr γ)).Nil := SimpleGraph.Walk.not_nil_of_ne hne
      have hsnd : (T.uniquePath (.inr β) (.inr γ)).snd = T.arrowNeighbor β :=
        T.adj_inr_iff.mp ((T.uniquePath (.inr β) (.inr γ)).adj_snd hnil)
      have hm : s(.inr β, (T.uniquePath (.inr β) (.inr γ)).snd) ∈
          (T.uniquePath (.inr β) (.inr γ)).edges :=
        (T.uniquePath (.inr β) (.inr γ)).edge_firstDart hnil ▸
          List.mem_map_of_mem ((T.uniquePath (.inr β) (.inr γ)).firstDart_mem_darts hnil)
      rwa [hsnd, ← T.arrowEdge_def] at hm
  rw [T.pVal_def, T.mult_def]
  refine Finset.sum_bij
    (fun γ _ ↦ ⟨γ.1, (hdir γ.1).mp γ.2 |>.2⟩)
    (fun γ _ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (hdir γ.1).mp γ.2 |>.1)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
    (fun γ hγ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hγ
      exact ⟨⟨γ.1, (hdir γ.1).mpr ⟨hγ, γ.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    (fun γ _ ↦ by rw [T.xVal_eq_adjBigQ_mul_xHatVal, T.adjBigQ_inr, one_mul])

private theorem star_arrowNeighbor_eq_inl {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v : V} (hv_uniq : ∀ w : V, w = v) (γ : A) :
    T.arrowNeighbor γ = .inl v := by
  rcases hnb : T.arrowNeighbor γ with w | δ
  · exact congrArg Sum.inl (hv_uniq w)
  · exfalso
    have hγδ : T.graph.Adj (.inr γ) (.inr δ) := hnb ▸ T.arrowNeighbor_adj γ
    let p := T.uniquePath (.inr γ) (.inl v)
    have hp : p.IsPath := T.uniquePath_isPath (.inr γ) (.inl v)
    have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inr_ne_inl
    have hsnd : p.snd = .inr δ := (T.adj_inr_iff.mp (p.adj_snd hnil)).trans hnb
    have hmem : Sum.inr δ ∈ p.support := hsnd ▸ p.getVert_mem_support 1
    rcases T.eq_endpoints_of_inr_mem_support hp hmem with h1 | h2
    · exact hγδ.ne h1.symm
    · exact Sum.inr_ne_inl h2

private theorem star_adj_inl_iff {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v : V} (hv_uniq : ∀ w : V, w = v) (z : V ⊕ A) :
    T.graph.Adj (.inl v) z ↔ ∃ γ : A, z = .inr γ := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases z with w | γ
    · exact (hz.ne (congrArg Sum.inl (hv_uniq w)).symm).elim
    · exact ⟨γ, rfl⟩
  · rintro ⟨γ, rfl⟩
    exact (star_arrowNeighbor_eq_inl T hv_uniq γ ▸ T.arrowNeighbor_adj γ).symm

private theorem star_valency_inl {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v : V} (hv_uniq : ∀ w : V, w = v) :
    T.valency (.inl v) = T.zeroArrows.card + T.nonZeroArrows.card := by
  classical
  rw [T.valency_eq_ncard_neighborSet]
  have hnb : T.graph.neighborSet (.inl v) = Set.range (Sum.inr : A → V ⊕ A) := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, star_adj_inl_iff T hv_uniq, Set.mem_range, eq_comm]
  have hcardA : Fintype.card A = T.zeroArrows.card + T.nonZeroArrows.card := by
    have hunion : T.zeroArrows ∪ T.nonZeroArrows = Finset.univ := by
      ext γ
      simp only [Finset.mem_union, T.mem_zeroArrows, T.mem_nonZeroArrows, Finset.mem_univ,
        iff_true]
      exact em (T.f γ = 0)
    have hdisj : Disjoint T.zeroArrows T.nonZeroArrows :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ T.mem_nonZeroArrows.mp h2 (T.mem_zeroArrows.mp h1)
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  rw [hnb, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, hcardA]

private theorem star_M_eq {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v : V} (hv_uniq : ∀ w : V, w = v) :
    T.M = -T.mult (.inl v) * ((T.zeroArrows.card : ℤ) + (T.nonZeroArrows.card : ℤ) - 2) +
      ∑ α ∈ T.zeroArrows, T.mult (.inr α) := by
  classical
  have hz : T.zeroCells = insert (.inl v) (T.zeroArrows.image Sum.inr) := by
    ext x
    simp only [T.mem_zeroCells, Finset.mem_insert, Finset.mem_image]
    rcases x with w | α
    · simp [T.isZeroCell_inl, hv_uniq w]
    · simp [T.isZeroCell_inr]
  have hnotMem : (.inl v : V ⊕ A) ∉ T.zeroArrows.image Sum.inr := by simp
  rw [T.M_def, hz, Finset.sum_insert hnotMem,
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h), star_valency_inl T hv_uniq, Nat.cast_add]
  have hsum : (∑ α ∈ T.zeroArrows, T.mult (.inr α) * ((T.valency (.inr α) : ℤ) - 2)) =
      -∑ α ∈ T.zeroArrows, T.mult (.inr α) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [T.valency_inr]
    ring
  rw [hsum]
  ring

private theorem star_mult_inl {V A : Type u} [Fintype V] [Fintype A] [DecidableEq A]
    (T : DecoratedTree V A) {v : V} (hv_uniq : ∀ w : V, w = v)
    (hadj : ∀ γ : A, T.graph.Adj (.inl v) (.inr γ)) :
    T.mult (.inl v) =
      ∑ β ∈ T.nonZeroArrows, T.f β * ∏ δ ∈ Finset.univ.erase β, T.adjDec (hadj δ) := by
  classical
  rw [T.mult_eq_sum_nonZeroArrows (T.isZeroCell_inl v), ← Finset.sum_attach T.nonZeroArrows]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hpath : T.uniquePath (.inl v) (.inr β.1) = .cons (hadj β.1) .nil :=
    T.uniquePath_adj (hadj β.1)
  have hsnd : (T.uniquePath (.inl v) (.inr β.1)).snd = .inr β.1 := by
    rw [hpath, SimpleGraph.Walk.snd_cons]
  have hadj_eq : T.adjBigQ
      ((T.uniquePath (.inl v) (.inr β.1)).adj_snd (SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr)) =
      T.adjBigQ (hadj β.1) := by
    have hgen : ∀ (z : V ⊕ A) (hz : T.graph.Adj (.inl v) z), z = .inr β.1 →
        T.adjBigQ hz = T.adjBigQ (hadj β.1) := by rintro z hz rfl; rfl
    exact hgen _ _ hsnd
  have hbigQ : T.adjBigQ (hadj β.1) = ∏ δ ∈ Finset.univ.erase β.1, T.adjDec (hadj δ) := by
    rw [T.adjBigQ_def]
    symm
    refine Finset.prod_bij
      (fun δ _ ↦ ⟨.inr δ, hadj δ⟩)
      (fun δ hδ ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact Sum.inr_injective.ne (Finset.mem_erase.mp hδ).1)
      (fun _ _ _ _ heq ↦ Sum.inr.inj (congrArg Subtype.val heq))
      (fun z hz ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
        obtain ⟨δ, hδ⟩ := (star_adj_inl_iff T hv_uniq z.1).mp z.2
        refine ⟨δ, Finset.mem_erase.mpr ⟨fun h ↦ hz (hδ.trans (congrArg Sum.inr h)),
          Finset.mem_univ δ⟩, Subtype.ext hδ.symm⟩)
      (fun δ _ ↦ rfl)
  rw [T.xVal_eq_adjBigQ_mul_xHatVal, hadj_eq, hbigQ, T.xHatVal_eq_f_mul_pathQStar, hpath,
    T.pathQStar_adj, mul_one, mul_comm]

private theorem star_mult_inr {V A : Type u} [Fintype V] [Fintype A] [DecidableEq A]
    (T : DecoratedTree V A) {v : V} (hv_uniq : ∀ w : V, w = v)
    (hadj : ∀ γ : A, T.graph.Adj (.inl v) (.inr γ)) (γ : A) :
    T.mult (.inr γ) =
      ∑ β ∈ T.nonZeroArrows.erase γ,
        T.f β * ∏ δ ∈ (Finset.univ.erase γ).erase β, T.adjDec (hadj δ) := by
  classical
  rw [T.mult_def, ← Finset.sum_attach (T.nonZeroArrows.erase γ)]
  symm
  refine Finset.sum_bij
    (fun β _ ↦ ⟨β.1, Sum.inr_injective.ne (Finset.mem_erase.mp β.2).1.symm⟩)
    (fun β _ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (Finset.mem_erase.mp β.2).2)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
    (fun β hβ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hβ
      exact ⟨⟨β.1, Finset.mem_erase.mpr ⟨fun h ↦ β.2 (congrArg Sum.inr h.symm), hβ⟩⟩,
        Finset.mem_attach _ _, rfl⟩)
    (fun β _ ↦ ?_)
  have hβγ : β.1 ≠ γ := (Finset.mem_erase.mp β.2).1
  have hne : (.inr γ : V ⊕ A) ≠ .inr β.1 := Sum.inr_injective.ne hβγ.symm
  let p : T.graph.Walk (.inr γ) (.inr β.1) := .cons (hadj γ).symm (.cons (hadj β.1) .nil)
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p, hne]
  have hup : T.uniquePath (.inr γ) (.inr β.1) = p := T.uniquePath_eq_of_isPath hp
  rw [T.xVal_eq_adjBigQ_mul_xHatVal, T.adjBigQ_inr, one_mul,
    T.xHatVal_eq_f_mul_pathQStar, hup]
  congr 1
  have hIoo : Finset.Ioo 0 p.length = {1} := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_singleton, p, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil]
    omega
  have hv1 : p.getVert 1 = .inl v := rfl
  rw [T.pathQStar_def, hIoo, Finset.prod_singleton, hv1, T.pathBigQ_def]
  refine Finset.prod_bij
    (fun δ _ ↦ ⟨s(.inl v, .inr δ), T.graph.mem_edgeSet.mpr (hadj δ), Sym2.mem_mk_left _ _⟩)
    (fun δ hδ ↦ by
      obtain ⟨hδβ, hδγ⟩ := Finset.mem_erase.mp hδ
      have hδγ' : δ ≠ γ := (Finset.mem_erase.mp hδγ).1
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Sym2.eq_iff, reduceCtorEq, Sum.inr.injEq, and_false]
      tauto)
    (fun δ₁ _ δ₂ _ heq ↦ by
      have hval := congrArg Subtype.val heq
      dsimp only at hval
      rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h2
      · exact (Sum.inl_ne_inr h1).elim)
    (fun ε hε ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε
      let z := Sym2.Mem.other ε.2.2
      have hspec : s(.inl v, z) = ε.1 := Sym2.other_spec ε.2.2
      have hadj_z : T.graph.Adj (.inl v) z := T.graph.mem_edgeSet.mp (hspec.symm ▸ ε.2.1)
      obtain ⟨δ, hδ⟩ := (star_adj_inl_iff T hv_uniq z).mp hadj_z
      have hε_eq : ε.1 = s(.inl v, .inr δ) := hspec.symm.trans (by rw [hδ])
      have hnot : s(.inl v, .inr δ) ∉ p.edges := hε_eq ▸ hε
      have hδγ : δ ≠ γ := fun h ↦ hnot (by
        subst h
        simp [p, Sym2.eq_swap])
      have hδβ : δ ≠ β.1 := fun h ↦ hnot (by subst h; simp [p])
      exact ⟨δ, Finset.mem_erase.mpr ⟨hδβ, Finset.mem_erase.mpr ⟨hδγ, Finset.mem_univ δ⟩⟩,
        Subtype.ext hε_eq.symm⟩)
    (fun δ _ ↦ (T.incDec_mk (hadj δ)).symm)

private theorem star_odd_of_ne {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v : V} (hadj : ∀ γ : A, T.graph.Adj (.inl v) (.inr γ))
    {γ₀ δ : A} (h2 : (2 : ℤ) ∣ T.adjDec (hadj γ₀)) (hne : δ ≠ γ₀) :
    T.adjDec (hadj δ) ≡ 1 [ZMOD 2] := by
  rw [← not_two_dvd_iff_modEq_one]
  intro h2δ
  have hgcd : Int.gcd (T.adjDec (hadj γ₀)) (T.adjDec (hadj δ)) = 1 :=
    T.gcd_adjDec_eq_one (hadj γ₀) (hadj δ) (Sum.inr_injective.ne hne.symm)
  have hdvd : (2 : ℤ) ∣ (Int.gcd (T.adjDec (hadj γ₀)) (T.adjDec (hadj δ)) : ℤ) :=
    Int.dvd_coe_gcd h2 h2δ
  rw [hgcd] at hdvd
  omega

private theorem star_term_zero {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v : V} (hadj : ∀ γ : A, T.graph.Adj (.inl v) (.inr γ))
    {γ₀ : A} (h2 : (2 : ℤ) ∣ T.adjDec (hadj γ₀)) {S : Finset A} (hm : γ₀ ∈ S) (c : ℤ) :
    c * (∏ δ ∈ S, T.adjDec (hadj δ)) ≡ 0 [ZMOD 2] := by
  simpa only [mul_zero] using (Int.ModEq.refl c).mul (prod_modEq_zero_of_mem S hm h2)

private theorem star_term_self {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v : V} (hadj : ∀ γ : A, T.graph.Adj (.inl v) (.inr γ))
    {γ₀ : A} (h2 : (2 : ℤ) ∣ T.adjDec (hadj γ₀)) {S : Finset A} (hnot : γ₀ ∉ S) (c : ℤ) :
    c * (∏ δ ∈ S, T.adjDec (hadj δ)) ≡ c [ZMOD 2] := by
  simpa only [mul_one] using (Int.ModEq.refl c).mul
    (prod_modEq_one S fun δ hδ ↦ star_odd_of_ne T hadj h2 fun h ↦ hnot (h ▸ hδ))

private theorem star_case_zeroArrow {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v : V} (hv_uniq : ∀ w : V, w = v)
    (hadj : ∀ γ : A, T.graph.Adj (.inl v) (.inr γ))
    {α₁ : A} (hα₁ : α₁ ∈ T.zeroArrows) (h2 : (2 : ℤ) ∣ T.adjDec (hadj α₁)) :
    Even (T.M + T.F) := by
  classical
  let S : ℤ := ∑ β ∈ T.nonZeroArrows, T.f β
  have hne_nz : ∀ {β : A}, β ∈ T.nonZeroArrows → α₁ ≠ β := fun hβ h ↦
    T.mem_nonZeroArrows.mp hβ (h ▸ T.mem_zeroArrows.mp hα₁)
  have hNv : T.mult (.inl v) ≡ 0 [ZMOD 2] := by
    rw [star_mult_inl T hv_uniq hadj]
    exact sum_modEq_zero T.nonZeroArrows fun β hβ ↦
      star_term_zero T hadj h2 (Finset.mem_erase.mpr ⟨hne_nz hβ, Finset.mem_univ α₁⟩) (T.f β)
  have hNα₁ : T.mult (.inr α₁) ≡ S [ZMOD 2] := by
    rw [star_mult_inr T hv_uniq hadj α₁, Finset.erase_eq_of_notMem fun hm ↦ hne_nz hm rfl]
    exact sum_modEq_two T.nonZeroArrows fun β _ ↦
      star_term_self T hadj h2 (by simp) (T.f β)
  have hmult_ne : ∀ γ : A, γ ≠ α₁ → T.mult (.inr γ) ≡ 0 [ZMOD 2] := fun γ hγ ↦ by
    rw [star_mult_inr T hv_uniq hadj γ]
    exact sum_modEq_zero (T.nonZeroArrows.erase γ) fun β hβ ↦
      star_term_zero T hadj h2 (Finset.mem_erase.mpr
        ⟨hne_nz (Finset.mem_erase.mp hβ).2, Finset.mem_erase.mpr ⟨hγ.symm, Finset.mem_univ α₁⟩⟩)
        (T.f β)
  have hM : T.M ≡ S [ZMOD 2] := by
    rw [star_M_eq T hv_uniq, ← Finset.add_sum_erase T.zeroArrows (fun α ↦ T.mult (.inr α)) hα₁]
    have hsum0 := sum_modEq_zero (T.zeroArrows.erase α₁) fun α hα ↦
      hmult_ne α (Finset.mem_erase.mp hα).1
    simpa using ((hNv.neg).mul (Int.ModEq.refl _)).add (hNα₁.add hsum0)
  have hF : T.F ≡ S [ZMOD 2] := by
    rw [T.F_def]
    refine sum_modEq_two T.nonZeroArrows fun β hβ ↦ ?_
    rw [T.arrowF_def, pVal_arrowEdge_eq_mult]
    exact (gcd_modEq_two (Int.ModEq.refl (T.f β)) (hmult_ne β (hne_nz hβ).symm)).trans
      (gcd_zero_right_modEq_two (T.f β))
  rw [even_iff_modEq_zero]
  exact (hM.add hF).trans (Int.modEq_zero_iff_dvd.mpr ⟨S, by ring⟩)

private theorem star_case_nonZeroArrow {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v : V} (hv_uniq : ∀ w : V, w = v)
    (hadj : ∀ γ : A, T.graph.Adj (.inl v) (.inr γ))
    {β₁ : A} (hβ₁ : β₁ ∈ T.nonZeroArrows) (h2 : (2 : ℤ) ∣ T.adjDec (hadj β₁)) :
    Even (T.M + T.F) := by
  classical
  let s₁ : ℤ := T.f β₁
  let R : Finset A := T.nonZeroArrows.erase β₁
  have hNv : T.mult (.inl v) ≡ s₁ [ZMOD 2] := by
    rw [star_mult_inl T hv_uniq hadj,
      ← Finset.add_sum_erase T.nonZeroArrows
        (fun β ↦ T.f β * ∏ δ ∈ Finset.univ.erase β, T.adjDec (hadj δ)) hβ₁]
    have ht1 := star_term_self T hadj h2 (S := Finset.univ.erase β₁) (by simp) s₁
    have ht2 := sum_modEq_zero R fun β hβ ↦ star_term_zero T hadj h2
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hβ).1.symm, Finset.mem_univ β₁⟩) (T.f β)
    simpa only [add_zero] using ht1.add ht2
  have hmult_ne : ∀ γ : A, γ ≠ β₁ → T.mult (.inr γ) ≡ s₁ [ZMOD 2] := fun γ hγ ↦ by
    have hβ₁_mem : β₁ ∈ T.nonZeroArrows.erase γ := Finset.mem_erase.mpr ⟨hγ.symm, hβ₁⟩
    rw [star_mult_inr T hv_uniq hadj γ,
      ← Finset.add_sum_erase (T.nonZeroArrows.erase γ)
        (fun β ↦ T.f β * ∏ δ ∈ (Finset.univ.erase γ).erase β, T.adjDec (hadj δ)) hβ₁_mem]
    have ht1 := star_term_self T hadj h2 (S := (Finset.univ.erase γ).erase β₁) (by simp) s₁
    have ht2 := sum_modEq_zero ((T.nonZeroArrows.erase γ).erase β₁) fun β hβ ↦
      star_term_zero T hadj h2 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hβ).1.symm,
        Finset.mem_erase.mpr ⟨hγ.symm, Finset.mem_univ β₁⟩⟩) (T.f β)
    simpa only [add_zero] using ht1.add ht2
  have hM : T.M ≡ (T.nonZeroArrows.card : ℤ) * s₁ [ZMOD 2] := by
    rw [star_M_eq T hv_uniq]
    have hsumα := sum_modEq_const T.zeroArrows s₁ fun α hα ↦
      hmult_ne α fun h ↦ T.mem_nonZeroArrows.mp hβ₁ (h ▸ T.mem_zeroArrows.mp hα)
    exact (((hNv.neg).mul (Int.ModEq.refl _)).add hsumα).trans
      (star_M_modEq_two T.zeroArrows.card T.nonZeroArrows.card s₁)
  have hpβ₁ : T.pVal (.inr β₁) (T.arrowEdge β₁) ≡ ∑ β ∈ R, T.f β [ZMOD 2] := by
    rw [pVal_arrowEdge_eq_mult, star_mult_inr T hv_uniq hadj β₁]
    exact sum_modEq_two R fun β _ ↦ star_term_self T hadj h2 (by simp) (T.f β)
  have hF_split : T.F ≡
      (Int.gcd s₁ (∑ β ∈ R, T.f β) : ℤ) + ∑ β ∈ R, (Int.gcd (T.f β) s₁ : ℤ) [ZMOD 2] := by
    rw [T.F_def, ← Finset.add_sum_erase T.nonZeroArrows (fun β ↦ (T.arrowF β : ℤ)) hβ₁]
    have hF₁ : (T.arrowF β₁ : ℤ) ≡ (Int.gcd s₁ (∑ β ∈ R, T.f β) : ℤ) [ZMOD 2] := by
      rw [T.arrowF_def]; exact gcd_modEq_two (Int.ModEq.refl s₁) hpβ₁
    refine hF₁.add (sum_modEq_two R fun β hβ ↦ ?_)
    rw [T.arrowF_def, pVal_arrowEdge_eq_mult]
    exact gcd_modEq_two (Int.ModEq.refl (T.f β)) (hmult_ne β (Finset.mem_erase.mp hβ).1)
  have hcard_R : 1 + (R.card : ℤ) = (T.nonZeroArrows.card : ℤ) := by
    have hc : R.card + 1 = T.nonZeroArrows.card := Finset.card_erase_add_one hβ₁; omega
  have hF : T.F ≡ (T.nonZeroArrows.card : ℤ) * s₁ [ZMOD 2] := by
    rcases modEq_two_dichotomy s₁ with hs0 | hs1
    · have hg1 := (gcd_modEq_two hs0 (Int.ModEq.refl (∑ β ∈ R, T.f β))).trans
        (gcd_zero_left_modEq_two _)
      have hg2 := sum_modEq_two R fun β _ ↦
        (gcd_modEq_two (Int.ModEq.refl (T.f β)) hs0).trans (gcd_zero_right_modEq_two _)
      have h0 : (T.nonZeroArrows.card : ℤ) * s₁ ≡ 0 [ZMOD 2] := by
        simpa only [mul_zero] using (Int.ModEq.refl (T.nonZeroArrows.card : ℤ)).mul hs0
      exact (hF_split.trans (hg1.add hg2)).trans
        ((Int.modEq_zero_iff_dvd.mpr ⟨∑ β ∈ R, T.f β, by ring⟩).trans h0.symm)
    · have hg1 : (Int.gcd s₁ (∑ β ∈ R, T.f β) : ℤ) ≡ 1 [ZMOD 2] := by
        simpa using gcd_modEq_two hs1 (Int.ModEq.refl (∑ β ∈ R, T.f β))
      have hg2 : (∑ β ∈ R, (Int.gcd (T.f β) s₁ : ℤ)) ≡ (R.card : ℤ) [ZMOD 2] := by
        simpa only [mul_one] using sum_modEq_const R 1 fun β _ ↦ by
          simpa using gcd_modEq_two (Int.ModEq.refl (T.f β)) hs1
      have hn : (T.nonZeroArrows.card : ℤ) ≡ (T.nonZeroArrows.card : ℤ) * s₁ [ZMOD 2] := by
        simpa only [mul_one] using (Int.ModEq.refl (T.nonZeroArrows.card : ℤ)).mul hs1.symm
      exact (hF_split.trans (hg1.add hg2)).trans (hcard_R ▸ hn)
  rw [even_iff_modEq_zero]
  exact (hM.add hF).trans
    (Int.modEq_zero_iff_dvd.mpr ⟨(T.nonZeroArrows.card : ℤ) * s₁, by ring⟩)

private theorem star_case_all_odd {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v : V} (hv_uniq : ∀ w : V, w = v)
    (hadj : ∀ γ : A, T.graph.Adj (.inl v) (.inr γ))
    (hodd : ∀ γ : A, T.adjDec (hadj γ) ≡ 1 [ZMOD 2]) :
    Even (T.M + T.F) := by
  classical
  let S : ℤ := ∑ β ∈ T.nonZeroArrows, T.f β
  have hNv : T.mult (.inl v) ≡ S [ZMOD 2] := by
    rw [star_mult_inl T hv_uniq hadj]
    refine sum_modEq_two T.nonZeroArrows fun β _ ↦ ?_
    simpa only [mul_one] using (Int.ModEq.refl (T.f β)).mul
      (prod_modEq_one (Finset.univ.erase β) fun δ _ ↦ hodd δ)
  have hNα : ∀ α ∈ T.zeroArrows, T.mult (.inr α) ≡ S [ZMOD 2] := fun α hα ↦ by
    have herase : T.nonZeroArrows.erase α = T.nonZeroArrows :=
      Finset.erase_eq_of_notMem fun hm ↦
        T.mem_nonZeroArrows.mp hm (T.mem_zeroArrows.mp hα)
    rw [star_mult_inr T hv_uniq hadj α, herase]
    refine sum_modEq_two T.nonZeroArrows fun β _ ↦ ?_
    simpa only [mul_one] using (Int.ModEq.refl (T.f β)).mul
      (prod_modEq_one ((Finset.univ.erase α).erase β) fun δ _ ↦ hodd δ)
  have hM : T.M ≡ (T.nonZeroArrows.card : ℤ) * S [ZMOD 2] := by
    rw [star_M_eq T hv_uniq]
    exact (((hNv.neg).mul (Int.ModEq.refl _)).add (sum_modEq_const T.zeroArrows S hNα)).trans
      (star_M_modEq_two T.zeroArrows.card T.nonZeroArrows.card S)
  have hF_sum : T.F ≡ ∑ β ∈ T.nonZeroArrows, (Int.gcd (T.f β) S : ℤ) [ZMOD 2] := by
    rw [T.F_def]
    refine sum_modEq_two T.nonZeroArrows fun β hβ ↦ ?_
    have hpβ : T.pVal (.inr β) (T.arrowEdge β) ≡ S - T.f β [ZMOD 2] := by
      have hsub : (∑ β' ∈ T.nonZeroArrows.erase β, T.f β') = S - T.f β :=
        eq_sub_of_add_eq' (Finset.add_sum_erase T.nonZeroArrows T.f hβ)
      rw [pVal_arrowEdge_eq_mult, star_mult_inr T hv_uniq hadj β, ← hsub]
      refine sum_modEq_two (T.nonZeroArrows.erase β) fun β' _ ↦ ?_
      simpa only [mul_one] using (Int.ModEq.refl (T.f β')).mul
        (prod_modEq_one ((Finset.univ.erase β).erase β') fun δ _ ↦ hodd δ)
    rw [T.arrowF_def, ← gcd_sub_self_right (T.f β) S]
    exact gcd_modEq_two (Int.ModEq.refl (T.f β)) hpβ
  have hF : T.F ≡ (T.nonZeroArrows.card : ℤ) * S [ZMOD 2] := by
    rcases modEq_two_dichotomy S with hS0 | hS1
    · have hg : (∑ β ∈ T.nonZeroArrows, (Int.gcd (T.f β) S : ℤ)) ≡ S [ZMOD 2] :=
        sum_modEq_two T.nonZeroArrows fun β _ ↦
          (gcd_modEq_two (Int.ModEq.refl _) hS0).trans (gcd_zero_right_modEq_two _)
      have h0 : (T.nonZeroArrows.card : ℤ) * S ≡ 0 [ZMOD 2] := by
        simpa only [mul_zero] using (Int.ModEq.refl (T.nonZeroArrows.card : ℤ)).mul hS0
      exact (hF_sum.trans hg).trans (hS0.trans h0.symm)
    · have hg : (∑ β ∈ T.nonZeroArrows, (Int.gcd (T.f β) S : ℤ)) ≡
          (T.nonZeroArrows.card : ℤ) [ZMOD 2] := by
        simpa only [mul_one] using sum_modEq_const T.nonZeroArrows 1 fun β _ ↦ by
          simpa using gcd_modEq_two (Int.ModEq.refl (T.f β)) hS1
      have hn : (T.nonZeroArrows.card : ℤ) ≡ (T.nonZeroArrows.card : ℤ) * S [ZMOD 2] := by
        simpa only [mul_one] using (Int.ModEq.refl (T.nonZeroArrows.card : ℤ)).mul hS1.symm
      exact (hF_sum.trans hg).trans hn
  rw [even_iff_modEq_zero]
  exact (hM.add hF).trans
    (Int.modEq_zero_iff_dvd.mpr ⟨(T.nonZeroArrows.card : ℤ) * S, by ring⟩)

private theorem even_M_add_F_of_card_eq_one {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) (hV1 : Fintype.card V = 1) :
    Even (T.M + T.F) := by
  obtain ⟨v, hv_uniq⟩ := Fintype.card_eq_one_iff.mp hV1
  have hadj : ∀ γ : A, T.graph.Adj (.inl v) (.inr γ) :=
    fun γ ↦ (star_adj_inl_iff T hv_uniq (.inr γ)).mpr ⟨γ, rfl⟩
  by_cases heven : ∃ γ : A, (2 : ℤ) ∣ T.adjDec (hadj γ)
  · obtain ⟨γ, h2⟩ := heven
    by_cases hf0 : T.f γ = 0
    · exact star_case_zeroArrow T hv_uniq hadj (T.mem_zeroArrows.mpr hf0) h2
    · exact star_case_nonZeroArrow T hv_uniq hadj (T.mem_nonZeroArrows.mpr hf0) h2
  · push Not at heven
    exact star_case_all_odd T hv_uniq hadj fun γ ↦ not_two_dvd_iff_modEq_one.mp (heven γ)

end OneVertex

/-! ### Strong induction on `|V|` and evenness of $M + F$ -/

section ParityTheorem

private theorem exists_adj_inl_inl_of_one_lt_card {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) (hcard : 1 < Fintype.card V) :
    ∃ v₁ v₂ : V, T.graph.Adj (.inl v₁) (.inl v₂) := by
  obtain ⟨u, w, huw⟩ := Fintype.one_lt_card_iff.mp hcard
  have hp : (T.uniquePath (.inl u) (.inl w)).IsPath := T.uniquePath_isPath (.inl u) (.inl w)
  cases hwalk : T.uniquePath (.inl u) (.inl w) with
  | nil => exact (huw rfl).elim
  | @cons _ z _ hadj q =>
    have hp' : (SimpleGraph.Walk.cons hadj q).IsPath := hwalk ▸ hp
    rcases z with v₂ | α
    · exact ⟨u, v₂, hadj⟩
    · exfalso
      have hmem : Sum.inr α ∈ (SimpleGraph.Walk.cons hadj q).support := by
        simp [SimpleGraph.Walk.support_cons]
      rcases T.eq_endpoints_of_inr_mem_support hp' hmem with h1 | h2
      · exact Sum.inr_ne_inl h1
      · exact Sum.inr_ne_inl h2

private theorem even_M_add_F_aux :
    ∀ n : ℕ, ∀ {V A : Type u} [Fintype V] [Fintype A] (T : DecoratedTree V A),
      Fintype.card V = n → Even (T.M + T.F) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V A _ _ T hcard
    rcases n with _ | _ | m
    · exact even_M_add_F_of_card_eq_zero T hcard
    · exact even_M_add_F_of_card_eq_one T hcard
    · have hgt : 1 < Fintype.card V := by omega
      obtain ⟨v₁, v₂, hadj⟩ := exists_adj_inl_inl_of_one_lt_card T hgt
      have hlt₁ : Fintype.card (T.CutVert (.inl v₁) (.inl v₂)) < m + 2 :=
        hcard ▸ T.card_cutVert_lt hadj
      have hlt₂ : Fintype.card (T.CutVert (.inl v₂) (.inl v₁)) < m + 2 :=
        hcard ▸ T.card_cutVert_symm_lt hadj
      exact T.even_M_add_F_of_enSplitEdge hadj
        (ih _ hlt₁ (T.enSplitLeft hadj) rfl)
        (ih _ hlt₂ (T.enSplitRight hadj) rfl)

/-- For every decorated tree $\mathcal{T}$, $M(\mathcal{T}) + F(\mathcal{T})$ is even. -/
theorem even_M_add_F {V A : Type u} [Fintype V] [Fintype A] (T : DecoratedTree V A) :
    Even (T.M + T.F) :=
  even_M_add_F_aux (Fintype.card V) T rfl

/-- Equivalent divisibility formulation $2 \mid (M(\mathcal{T}) + F(\mathcal{T}))$. -/
theorem two_dvd_M_add_F {V A : Type u} [Fintype V] [Fintype A] (T : DecoratedTree V A) :
    (2 : ℤ) ∣ (T.M + T.F) :=
  even_iff_two_dvd.mp T.even_M_add_F

/-- Equivalent congruence formulation $M(\mathcal{T}) + F(\mathcal{T}) \equiv 0 \pmod{2}$. -/
theorem modEq_M_add_F_zero {V A : Type u} [Fintype V] [Fintype A] (T : DecoratedTree V A) :
    T.M + T.F ≡ 0 [ZMOD 2] :=
  Int.modEq_zero_iff_dvd.mpr T.two_dvd_M_add_F

end ParityTheorem

/-! ### Genus $g(\mathcal{T})$ and $\delta$-invariant $\delta(\mathcal{T})$ -/

section GenusAndDelta

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The genus $g(\mathcal{T}) = \frac{1}{2}(2 - M(\mathcal{T}) - F(\mathcal{T})) \in \mathbb{Z}$
of a decorated tree $\mathcal{T}$. -/
noncomputable def genus (T : DecoratedTree V A) : ℤ :=
  (2 - T.M - T.F) / 2

/-- The $\delta$-invariant $\delta(\mathcal{T}) = \frac{1}{2}(F(\mathcal{T}) - M(\mathcal{T}))
\in \mathbb{Z}$ of a decorated tree $\mathcal{T}$. -/
noncomputable def deltaInv (T : DecoratedTree V A) : ℤ :=
  (T.F - T.M) / 2

theorem genus_def (T : DecoratedTree V A) : T.genus = (2 - T.M - T.F) / 2 := by
  rfl

theorem deltaInv_def (T : DecoratedTree V A) : T.deltaInv = (T.F - T.M) / 2 := by
  rfl

@[simp]
theorem two_mul_genus (T : DecoratedTree V A) : 2 * T.genus = 2 - T.M - T.F := by
  obtain ⟨k, hk⟩ := T.two_dvd_M_add_F
  rw [T.genus_def]
  omega

@[simp]
theorem genus_mul_two (T : DecoratedTree V A) : T.genus * 2 = 2 - T.M - T.F := by
  rw [mul_comm, T.two_mul_genus]

@[simp]
theorem two_mul_deltaInv (T : DecoratedTree V A) : 2 * T.deltaInv = T.F - T.M := by
  obtain ⟨k, hk⟩ := T.two_dvd_M_add_F
  rw [T.deltaInv_def]
  omega

@[simp]
theorem deltaInv_mul_two (T : DecoratedTree V A) : T.deltaInv * 2 = T.F - T.M := by
  rw [mul_comm, T.two_mul_deltaInv]

theorem genus_add_deltaInv (T : DecoratedTree V A) : T.genus + T.deltaInv = 1 - T.M := by
  have h1 := T.two_mul_genus
  have h2 := T.two_mul_deltaInv
  omega

theorem deltaInv_sub_genus (T : DecoratedTree V A) : T.deltaInv - T.genus = T.F - 1 := by
  have h1 := T.two_mul_genus
  have h2 := T.two_mul_deltaInv
  omega

@[simp]
theorem cast_genus_rat (T : DecoratedTree V A) :
    (T.genus : ℚ) = (2 - (T.M : ℚ) - (T.F : ℚ)) / 2 := by
  have h : (2 : ℚ) * (T.genus : ℚ) = 2 - (T.M : ℚ) - (T.F : ℚ) := by
    exact_mod_cast T.two_mul_genus
  rw [← h, mul_div_cancel_left₀ _ two_ne_zero]

@[simp]
theorem cast_deltaInv_rat (T : DecoratedTree V A) :
    (T.deltaInv : ℚ) = ((T.F : ℚ) - (T.M : ℚ)) / 2 := by
  have h : (2 : ℚ) * (T.deltaInv : ℚ) = (T.F : ℚ) - (T.M : ℚ) := by
    exact_mod_cast T.two_mul_deltaInv
  rw [← h, mul_div_cancel_left₀ _ two_ne_zero]

/-- Isomorphic decorated trees have equal genus. -/
theorem Iso.genus_eq {V₁ A₁ : Type u} {V₂ A₂ : Type v}
    [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂]
    {T₁ : DecoratedTree V₁ A₁} {T₂ : DecoratedTree V₂ A₂} (e : T₁.Iso T₂) :
    T₁.genus = T₂.genus := by
  rw [T₁.genus_def, T₂.genus_def, e.M_eq, e.F_eq]

/-- Isomorphic decorated trees have equal $\delta$-invariant. -/
theorem Iso.deltaInv_eq {V₁ A₁ : Type u} {V₂ A₂ : Type v}
    [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂]
    {T₁ : DecoratedTree V₁ A₁} {T₂ : DecoratedTree V₂ A₂} (e : T₁.Iso T₂) :
    T₁.deltaInv = T₂.deltaInv := by
  rw [T₁.deltaInv_def, T₂.deltaInv_def, e.M_eq, e.F_eq]

end GenusAndDelta

end DecoratedTree

@[simp]
theorem emptyDecoratedTree_genus : emptyDecoratedTree.genus = 1 := by
  have h := emptyDecoratedTree.two_mul_genus
  simp only [emptyDecoratedTree_M, emptyDecoratedTree_F] at h
  omega

@[simp]
theorem emptyDecoratedTree_deltaInv : emptyDecoratedTree.deltaInv = 0 := by
  have h := emptyDecoratedTree.two_mul_deltaInv
  simp only [emptyDecoratedTree_M, emptyDecoratedTree_F] at h
  omega

end Papers.arxiv_2409_11559
