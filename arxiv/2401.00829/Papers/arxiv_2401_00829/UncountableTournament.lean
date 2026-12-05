module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, "A Simple Construction of
   Tournaments with Finite and Uncountable Dichromatic Number", arXiv:2401.00829,
   https://arxiv.org/abs/2401.00829v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.InfiniteColoring
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Uncountable Tournaments with Uncountable Dichromatic Number

This module formalizes Section 2.4 of Arpan Sadhukhan, *"A Simple Construction of Tournaments with
Finite and Uncountable Dichromatic Number"* (`arXiv:2401.00829`), constructing the tournament
`uncountableTournament` (`T⃗_{ℵ₁}`) on `ℝ × ℝ` and proving:

- `uncountableTournament`, `isTournament_uncountableTournament`: the tournament on `ℝ × ℝ`
  directing same-second-coordinate pairs forward in `toLex` and different-second-coordinate pairs
  backward in `toLex`.
- `countable_of_pairwise_disjoint_isOpen_nonempty`,
  `countable_of_pairwise_disjoint_ereal_interval`: there do not exist uncountably many pairwise
  disjoint nonempty open subsets or open intervals of `ℝ`.
- `not_exists_nat_acyclicColoring_uncountableTournament`,
  `aleph_one_le_cardinalDichromaticNumber_uncountableTournament`: unconditionally in Lean with
  standard axioms (without assuming the Continuum Hypothesis), `uncountableTournament` admits no
  acyclic `ℕ`-coloring (`ℵ₀`-acyclic coloring) and therefore has uncountable cardinal dichromatic
  number `ℵ₁ ≤ uncountableTournament.cardinalDichromaticNumber`.
- `mk_uncountableTournament_of_ch`, `cardinalDichromaticNumber_uncountableTournament_of_ch`:
  assuming `Cardinal.ContinuumHypothesis`, `#(ℝ × ℝ) = ℵ₁` and
  `uncountableTournament.cardinalDichromaticNumber = ℵ₁`.

## Source correspondence

- `Tournaments_with_fixed_dichromatic_number.tex`
  (`arXiv:2401.00829`), Section 2.4:
  - Construction of `T⃗_{ℵ₁}`: `uncountableTournament`, `isTournament_uncountableTournament`.
  - `\label{Interval}`: `countable_of_pairwise_disjoint_isOpen_nonempty`,
    `countable_of_pairwise_disjoint_ereal_interval`.
  - `\label{disjoint}` (pairwise disjointness of the intervals `(m_r, M_r)`): proved inside
    `not_exists_nat_acyclicColoring_uncountableTournament`.
  - Main theorem of Section 2.4: `not_exists_nat_acyclicColoring_uncountableTournament`,
    `aleph_one_le_cardinalDichromaticNumber_uncountableTournament`,
    `mk_uncountableTournament_of_ch`, `cardinalDichromaticNumber_uncountableTournament_of_ch`.

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Function

namespace Papers.arxiv_2401_00829

section UncountableTournament

/-- The uncountable tournament `T⃗_{ℵ₁}` on `ℝ × ℝ`: pairs on the same horizontal line
(`p.2 = q.2`) are directed forward (`toLex p < toLex q`), while pairs on distinct horizontal
lines (`p.2 ≠ q.2`) are directed backward (`toLex q < toLex p`). -/
def uncountableTournament : Digraph (ℝ × ℝ) where
  Adj p q := (p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p)

/-- Definitional unfolding of `uncountableTournament`. -/
lemma uncountableTournament_def :
    uncountableTournament =
      ⟨fun p q ↦ (p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p)⟩ := rfl

@[simp, grind =] theorem uncountableTournament_adj (p q : ℝ × ℝ) :
    uncountableTournament.Adj p q ↔
      (p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p) := .rfl

/-- `uncountableTournament` is a tournament on `ℝ × ℝ`. -/
theorem isTournament_uncountableTournament : uncountableTournament.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun p hp ↦ hp.elim (fun h ↦ lt_irrefl _ h.2) (fun h ↦ lt_irrefl _ h.2), ?_⟩
  intro p q hne
  have hlex : toLex p ≠ toLex q := fun h ↦ hne (ofLex.injective h)
  rcases lt_or_gt_of_ne hlex with hlt | hgt <;> by_cases hc : p.2 = q.2
  · simp [hlt, hlt.not_gt, hc]
  · simp [hlt, hlt.not_gt, hc, Ne.symm hc]
  · simp [hgt, hgt.not_gt, hc]
  · simp [hgt, hgt.not_gt, hc, Ne.symm hc]

/-- Openness of extended real open intervals `{x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}`. -/
private lemma isOpen_ereal_interval (a b : EReal) :
    IsOpen {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} := by
  have ha : IsOpen {x : ℝ | a < (x : EReal)} := by
    induction a using EReal.rec with
    | bot =>
      have : {x : ℝ | (⊥ : EReal) < (x : EReal)} = Set.univ := by
        ext x; simp [EReal.bot_lt_coe]
      rw [this]; exact isOpen_univ
    | coe r =>
      have : {x : ℝ | (r : EReal) < (x : EReal)} = Set.Ioi r := by
        ext x; exact EReal.coe_lt_coe_iff
      rw [this]; exact isOpen_Ioi
    | top =>
      have : {x : ℝ | (⊤ : EReal) < (x : EReal)} = ∅ := by
        ext x; simp [not_top_lt]
      rw [this]; exact isOpen_empty
  have hb : IsOpen {x : ℝ | (x : EReal) < b} := by
    induction b using EReal.rec with
    | bot =>
      have : {x : ℝ | (x : EReal) < (⊥ : EReal)} = ∅ := by
        ext x; simp [not_lt_bot]
      rw [this]; exact isOpen_empty
    | coe r =>
      have : {x : ℝ | (x : EReal) < (r : EReal)} = Set.Iio r := by
        ext x; exact EReal.coe_lt_coe_iff
      rw [this]; exact isOpen_Iio
    | top =>
      have : {x : ℝ | (x : EReal) < (⊤ : EReal)} = Set.univ := by
        ext x; simp [EReal.coe_lt_top]
      rw [this]; exact isOpen_univ
  exact ha.inter hb

/-- Any pairwise disjoint collection of nonempty open subsets of `ℝ` indexed on a set `S : Set ι`
is countable. -/
theorem countable_of_pairwise_disjoint_isOpen_nonempty {ι : Type*} {S : Set ι} (f : ι → Set ℝ)
    (hdisj : S.PairwiseDisjoint f) (hopen : ∀ i ∈ S, IsOpen (f i))
    (hne : ∀ i ∈ S, (f i).Nonempty) : S.Countable :=
  hdisj.countable_of_isOpen hopen hne

/-- Any pairwise disjoint family of nonempty open intervals
`{x : ℝ | a i < (x : EReal) ∧ (x : EReal) < b i}` indexed by `S : Set ι` is countable. -/
theorem countable_of_pairwise_disjoint_ereal_interval {ι : Type*} {S : Set ι} (a b : ι → EReal)
    (hdisj : S.PairwiseDisjoint fun i ↦ {x : ℝ | a i < (x : EReal) ∧ (x : EReal) < b i})
    (hne : ∀ i ∈ S, {x : ℝ | a i < (x : EReal) ∧ (x : EReal) < b i}.Nonempty) :
    S.Countable :=
  countable_of_pairwise_disjoint_isOpen_nonempty
    (fun i ↦ {x : ℝ | a i < (x : EReal) ∧ (x : EReal) < b i}) hdisj
    (fun i _ ↦ isOpen_ereal_interval (a i) (b i)) hne

private lemma not_countable_univ_real : ¬ (Set.univ : Set ℝ).Countable := by
  intro h
  have hle : #(Set.univ : Set ℝ) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr h
  rw [Cardinal.mk_univ, Cardinal.mk_real] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

/-- **Uncountable tournament lower bound (unconditional core)**: `uncountableTournament` admits no
acyclic `ℕ`-coloring (`ℵ₀`-acyclic coloring), proved unconditionally under standard Lean axioms.
-/
theorem not_exists_nat_acyclicColoring_uncountableTournament :
    ¬ ∃ c : (ℝ × ℝ) → ℕ, uncountableTournament.IsAcyclicColoring c := by
  rintro ⟨c, hc⟩
  have htri : uncountableTournament.IsTriangleFreeColoring c := hc.isTriangleFreeColoring
  have hf_exists : ∀ r : ℝ,
      ∃ j : ℕ, ∃ x₁ x₂ x₃ : ℝ,
        x₁ < x₂ ∧ x₂ < x₃ ∧ c (x₁, r) = j ∧ c (x₂, r) = j ∧ c (x₃, r) = j := by
    intro r
    by_contra hno
    push Not at hno
    have hfin : ∀ j : ℕ, ({x : ℝ | c (x, r) = j}).Countable := by
      intro j
      by_contra hunc
      have hne1 : ({x : ℝ | c (x, r) = j}).Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        exact hunc (he ▸ Set.countable_empty)
      obtain ⟨x₁, hx₁⟩ := hne1
      have hne2 : (({x : ℝ | c (x, r) = j}) \ {x₁}).Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at he
        exact hunc ((Set.countable_singleton x₁).mono he)
      obtain ⟨x₂, hx₂, hx₂_ne⟩ := hne2
      have hne3 : (({x : ℝ | c (x, r) = j}) \ {x₁, x₂}).Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at he
        exact hunc (((Set.countable_singleton x₂).insert x₁).mono he)
      obtain ⟨x₃, hx₃, hx₃_ne⟩ := hne3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx₃_ne
      rcases lt_trichotomy x₁ x₂ with h12 | rfl | h21
      · rcases lt_trichotomy x₂ x₃ with h23 | rfl | h32
        · exact absurd hx₃ (hno j x₁ x₂ x₃ h12 h23 hx₁ hx₂)
        · exact hx₃_ne.2 rfl
        · rcases lt_trichotomy x₁ x₃ with h13 | rfl | h31
          · exact absurd hx₂ (hno j x₁ x₃ x₂ h13 h32 hx₁ hx₃)
          · exact hx₃_ne.1 rfl
          · exact absurd hx₂ (hno j x₃ x₁ x₂ h31 h12 hx₃ hx₁)
      · exact hx₂_ne rfl
      · rcases lt_trichotomy x₁ x₃ with h13 | rfl | h31
        · exact absurd hx₃ (hno j x₂ x₁ x₃ h21 h13 hx₂ hx₁)
        · exact hx₃_ne.1 rfl
        · rcases lt_trichotomy x₂ x₃ with h23 | rfl | h32
          · exact absurd hx₁ (hno j x₂ x₃ x₁ h23 h31 hx₂ hx₃)
          · exact hx₃_ne.2 rfl
          · exact absurd hx₁ (hno j x₃ x₂ x₁ h32 h21 hx₃ hx₂)
    have huniv : (Set.univ : Set ℝ) = ⋃ j : ℕ, {x : ℝ | c (x, r) = j} := by
      ext x; simp
    exact not_countable_univ_real (huniv ▸ Set.countable_iUnion hfin)
  classical
  let f : ℝ → ℕ := fun r ↦ Nat.find (hf_exists r)
  have hf_spec : ∀ r : ℝ,
      ∃ x₁ x₂ x₃ : ℝ,
        x₁ < x₂ ∧ x₂ < x₃ ∧ c (x₁, r) = f r ∧ c (x₂, r) = f r ∧ c (x₃, r) = f r :=
    fun r ↦ Nat.find_spec (hf_exists r)
  have hex_i : ∃ i₀ : ℕ, ¬ ({r : ℝ | f r = i₀}).Countable := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℝ) = ⋃ i₀ : ℕ, {r : ℝ | f r = i₀} := by
      ext r; simp
    exact not_countable_univ_real (huniv ▸ Set.countable_iUnion hall)
  obtain ⟨i₀, hS_unc⟩ := hex_i
  let S : Set ℝ := {r : ℝ | f r = i₀}
  let X : ℝ → Set ℝ := fun r ↦ {x : ℝ | c (x, r) = i₀}
  let m : ℝ → EReal := fun r ↦ sInf ((fun x : ℝ ↦ (x : EReal)) '' X r)
  let M : ℝ → EReal := fun r ↦ sSup ((fun x : ℝ ↦ (x : EReal)) '' X r)
  let I : ℝ → Set ℝ := fun r ↦ {x : ℝ | m r < (x : EReal) ∧ (x : EReal) < M r}
  have h_mid : ∀ r ∈ S, ∃ x : ℝ, x ∈ X r ∧ x ∈ I r := by
    intro r hr
    have hfr : f r = i₀ := hr
    obtain ⟨x₁, x₂, x₃, h12, h23, hc1, hc2, hc3⟩ := hf_spec r
    rw [hfr] at hc1 hc2 hc3
    refine ⟨x₂, hc2, ?_, ?_⟩
    · exact lt_of_le_of_lt (sInf_le ⟨x₁, hc1, rfl⟩) (EReal.coe_lt_coe h12)
    · exact lt_of_lt_of_le (EReal.coe_lt_coe h23) (le_sSup ⟨x₃, hc3, rfl⟩)
  have hne : ∀ r ∈ S, (I r).Nonempty := fun r hr ↦
    let ⟨x, _, hxI⟩ := h_mid r hr; ⟨x, hxI⟩
  have hno_cross : ∀ {r r' : ℝ}, r ≠ r' → ∀ {x' : ℝ}, x' ∈ X r' → x' ∉ I r := by
    intro r r' hne_rr' x' hx' hx'I
    obtain ⟨hm_lt, hlt_M⟩ := hx'I
    obtain ⟨y₁, ⟨x₁, hx₁, rfl⟩, h1⟩ := sInf_lt_iff.mp hm_lt
    obtain ⟨y₂, ⟨x₂, hx₂, rfl⟩, h2⟩ := lt_sSup_iff.mp hlt_M
    rw [EReal.coe_lt_coe_iff] at h1 h2
    have hadj12 : uncountableTournament.Adj (x₁, r) (x₂, r) :=
      .inl ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (.inl (h1.trans h2))⟩
    have hadj2x : uncountableTournament.Adj (x₂, r) (x', r') :=
      .inr ⟨hne_rr', Prod.Lex.toLex_lt_toLex.mpr (.inl h2)⟩
    have hadjx1 : uncountableTournament.Adj (x', r') (x₁, r) :=
      .inr ⟨hne_rr'.symm, Prod.Lex.toLex_lt_toLex.mpr (.inl h1)⟩
    have htf :=
      isTournament_uncountableTournament.isOriented.isTriangleFreeColoring_iff_forall_not_adj.mp
        htri
    exact htf i₀ (x₁, r) (x₂, r) (x', r') hx₁ hx₂ hx' ⟨hadj12, hadj2x, hadjx1⟩
  have hdisj : S.PairwiseDisjoint I := by
    intro r hr r' hr' hne_rr'
    rw [Function.onFun, Set.disjoint_left]
    intro x₀ hx₀r hx₀r'
    have hsplit : ∀ y ∈ X r', (y : EReal) ≤ m r ∨ M r ≤ (y : EReal) := by
      intro y hy
      by_contra hnot
      push Not at hnot
      exact hno_cross hne_rr' hy hnot
    by_cases hleft : ∀ y ∈ X r', (y : EReal) ≤ m r
    · have hM' : M r' ≤ m r := sSup_le fun z ⟨y, hy, hz⟩ ↦ hz ▸ hleft y hy
      exact lt_irrefl _ ((hx₀r.1.trans hx₀r'.2).trans_le hM')
    · by_cases hright : ∀ y ∈ X r', M r ≤ (y : EReal)
      · have hm' : M r ≤ m r' := le_sInf fun z ⟨y, hy, hz⟩ ↦ hz ▸ hright y hy
        exact lt_irrefl _ ((hx₀r'.1.trans hx₀r.2).trans_le hm')
      · push Not at hleft hright
        obtain ⟨y₁, hy₁, hy₁_gt⟩ := hleft
        obtain ⟨y₂, hy₂, hy₂_lt⟩ := hright
        have hy₁_ge : M r ≤ (y₁ : EReal) := (hsplit y₁ hy₁).resolve_left hy₁_gt.not_ge
        have hy₂_le : (y₂ : EReal) ≤ m r := (hsplit y₂ hy₂).resolve_right hy₂_lt.not_ge
        have hm' : m r' ≤ m r := (sInf_le (Set.mem_image_of_mem _ hy₂)).trans hy₂_le
        have hM' : M r ≤ M r' := hy₁_ge.trans (le_sSup (Set.mem_image_of_mem _ hy₁))
        obtain ⟨xmid, hxmidX, hxmidI⟩ := h_mid r hr
        exact hno_cross hne_rr'.symm hxmidX ⟨hm'.trans_lt hxmidI.1, hxmidI.2.trans_le hM'⟩
  exact hS_unc (countable_of_pairwise_disjoint_ereal_interval m M hdisj hne)

/-- **Uncountable cardinal dichromatic bound**: `uncountableTournament` has uncountable cardinal
dichromatic number, i.e., `ℵ₁ ≤ uncountableTournament.cardinalDichromaticNumber`, proved under
standard Lean axioms without assuming the Continuum Hypothesis. -/
theorem aleph_one_le_cardinalDichromaticNumber_uncountableTournament :
    (ℵ₁ : Cardinal.{0}) ≤ uncountableTournament.cardinalDichromaticNumber :=
  Digraph.IsLoopless.aleph_one_le_cardinalDichromaticNumber_of_not_exists_nat
    isTournament_uncountableTournament.isLoopless
    not_exists_nat_acyclicColoring_uncountableTournament

/-- Under `Cardinal.ContinuumHypothesis`, the vertex set `ℝ × ℝ` of `uncountableTournament` has
cardinality `ℵ₁`. -/
theorem mk_uncountableTournament_of_ch (hch : Cardinal.ContinuumHypothesis) :
    #(ℝ × ℝ) = (ℵ₁ : Cardinal.{0}) := by
  have hch' : (𝔠 : Cardinal.{0}) = ℵ₁ :=
    Cardinal.continuumHypothesis_iff.mp hch
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real, hch']
  exact Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)

/-- **Cardinal dichromatic equality under CH**: assuming `Cardinal.ContinuumHypothesis`,
`uncountableTournament` is a tournament on `ℵ₁` vertices with cardinal dichromatic number equal
to `ℵ₁`. -/
theorem cardinalDichromaticNumber_uncountableTournament_of_ch
    (hch : Cardinal.ContinuumHypothesis) :
    uncountableTournament.cardinalDichromaticNumber = (ℵ₁ : Cardinal.{0}) := by
  refine le_antisymm ?_ aleph_one_le_cardinalDichromaticNumber_uncountableTournament
  calc
    uncountableTournament.cardinalDichromaticNumber
      ≤ #(ℝ × ℝ) := isTournament_uncountableTournament.isLoopless.cardinalDichromaticNumber_le_mk
    _ = ℵ₁ := mk_uncountableTournament_of_ch hch

end UncountableTournament

end Papers.arxiv_2401_00829
