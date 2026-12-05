module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Bootstrap percolation on a
   generalized Hamming cube", arXiv:2412.20982v4, https://arxiv.org/abs/2412.20982v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20982.Defs
public import Papers.arxiv_2412_20982.CritProbTwo
public import Papers.arxiv_2412_20982.TriangleCases
public import Papers.arxiv_2412_20982.CritProbThree
public import Papers.arxiv_2412_20982.ProbTools
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import PaperLib.Probability.Distributions.CountConvergence

import PaperLib.Probability.Combinatorics.SetBernoulli.Janson
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.Moments.Central
import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Moments.Variance

/-!
# Sharp Limit Laws, Supercritical/Subcritical Regimes, and Repaired `r = 3` Theorem

Proves the sharp asymptotic count of good triples in $Q_{n,k}$ ($k \ge 2$), the critical-window
percolation probability limit, the Poisson convergence law for `goodTripleCount`, the
supercritical/subcritical limits, the repaired combined Theorem `\label{thm: r=3}`
(`main.tex:219–231`, L1084–1167 of `arXiv:2412.20982v4`), and formal standard-Lean-axiom
disproofs of the published `v4` statements where $\binom{2k}{k}$ was misplaced into the
denominator (`c^3 / (6 * (2*k).choose k * (2*k)! * k!)` instead of `c^3 / (6 * (k!)^3)`).
-/

public section

namespace Papers.arxiv_2412_20982

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal NNReal Nat Topology

/-! ### Exact counting and asymptotics for `goodTriples n k` -/

private noncomputable def tripleIdx (k : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.range (2 * k + 1)) ×ˢ
      ((Finset.range (2 * k + 1)) ×ˢ (Finset.range (2 * k + 1)))).filter
    fun a ↦ 0 < a.1 + a.2.1 ∧ a.1 + a.2.1 ≤ 2 * k ∧ 0 < a.2.1 + a.2.2 ∧
      a.2.1 + a.2.2 ≤ 2 * k ∧ 0 < a.1 + a.2.2 ∧ a.1 + a.2.2 ≤ 2 * k

private lemma mem_tripleIdx_iff {k : ℕ} {a : ℕ × ℕ × ℕ} :
    a ∈ tripleIdx k ↔ 0 < a.1 + a.2.1 ∧ a.1 + a.2.1 ≤ 2 * k ∧
      0 < a.2.1 + a.2.2 ∧ a.2.1 + a.2.2 ≤ 2 * k ∧ 0 < a.1 + a.2.2 ∧ a.1 + a.2.2 ≤ 2 * k := by
  classical
  simp only [tripleIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega, by omega⟩, h⟩⟩

private lemma card_perm_triple_eq_six {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
      Finset (α × α × α)).card = 6 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, hbc]),
    Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hac, hbc]),
    Finset.card_insert_of_notMem (by simp [hbc]),
    Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]

private lemma symmDiff_union_middle {α : Type*} [DecidableEq α] {A₁ A₂ A₃ : Finset α}
    (d12 : Disjoint A₁ A₂) (d13 : Disjoint A₁ A₃) (d23 : Disjoint A₂ A₃) :
    symmDiff (A₁ ∪ A₂) (A₂ ∪ A₃) = A₁ ∪ A₃ := by
  ext i; simp only [Finset.mem_symmDiff, Finset.mem_union]
  have h12 : i ∈ A₁ → i ∉ A₂ := fun h ↦ Finset.disjoint_left.mp d12 h
  have h13 : i ∈ A₁ → i ∉ A₃ := fun h ↦ Finset.disjoint_left.mp d13 h
  have h23 : i ∈ A₂ → i ∉ A₃ := fun h ↦ Finset.disjoint_left.mp d23 h
  tauto

private lemma union_inter_sdiff_eq {α : Type*} [DecidableEq α] {X Y Z : Finset α}
    (d12 : Disjoint X Y) (d13 : Disjoint X Z) (d23 : Disjoint Y Z) :
    (X ∪ Y) ∩ (Y ∪ Z) = Y ∧ (X ∪ Y) \ Y = X ∧ (Y ∪ Z) \ Y = Z := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;>
    have h12 : i ∈ X → i ∉ Y := (fun h ↦ Finset.disjoint_left.mp d12 h) <;>
    have h13 : i ∈ X → i ∉ Z := (fun h ↦ Finset.disjoint_left.mp d13 h) <;>
    have h23 : i ∈ Y → i ∉ Z := (fun h ↦ Finset.disjoint_left.mp d23 h) <;>
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] <;> tauto

private noncomputable def orderedGoodTriples (n k : ℕ) :
    Finset ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) := by
  classical
  exact Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    hammingDist t.1 t.2.1 ≤ 2 * k ∧ hammingDist t.1 t.2.2 ≤ 2 * k ∧
      hammingDist t.2.1 t.2.2 ≤ 2 * k

private lemma card_orderedGoodTriples (n k : ℕ) :
    (orderedGoodTriples n k).card = 6 * (goodTriples n k).card := by
  classical
  let toSet (t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :
      Finset (Fin n → Bool) := {t.1, t.2.1, t.2.2}
  have hmaps : ∀ t ∈ orderedGoodTriples n k, toSet t ∈ goodTriples n k := fun t ht ↦ by
    simp only [orderedGoodTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact triple_mem_goodTriples ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
  have hfib : ∀ T ∈ goodTriples n k,
      #((orderedGoodTriples n k).filter fun t ↦ toSet t = T) = 6 := fun T hT ↦ by
    obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ :=
      Finset.card_eq_three.mp (card_eq_three_of_mem_goodTriples hT)
    have hmem : ∀ {x y z : Fin n → Bool}, x ∈ T → y ∈ T → z ∈ T → x ≠ y → x ≠ z → y ≠ z →
        (x, y, z) ∈ (orderedGoodTriples n k).filter (fun t ↦ toSet t = T) :=
      fun {x y z} hx hy hz hxy hxz hyz ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hxz, hyz,
          hammingDist_le_of_mem_goodTriples hT hx hy,
          hammingDist_le_of_mem_goodTriples hT hx hz,
          hammingDist_le_of_mem_goodTriples hT hy hz⟩,
          Finset.eq_of_subset_of_card_le (fun w hw ↦ by
            simp only [toSet, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption) (by
            rw [show (toSet (x, y, z)).card = 3 by
              rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz],
              card_eq_three_of_mem_goodTriples hT])⟩
    have hfa : a ∈ T := hTeq ▸ by simp
    have hfb : b ∈ T := hTeq ▸ by simp
    have hfc : c ∈ T := hTeq ▸ by simp
    rw [show (orderedGoodTriples n k).filter (fun t ↦ toSet t = T) =
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} by
      ext ⟨x₁, x₂, x₃⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        simp only [orderedGoodTriples, Finset.mem_filter, Finset.mem_univ, true_and] at h
        have hin : ∀ x ∈ toSet (x₁, x₂, x₃), x = a ∨ x = b ∨ x = c := fun x hx ↦ by
          have : x ∈ ({a, b, c} : Finset (Fin n → Bool)) := hTeq ▸ h.2 ▸ hx; simpa using this
        rcases h.1 with ⟨h12, h13, h23, _⟩
        rcases hin x₁ (by simp [toSet]) with rfl | rfl | rfl <;>
          rcases hin x₂ (by simp [toSet]) with rfl | rfl | rfl <;>
          rcases hin x₃ (by simp [toSet]) with rfl | rfl | rfl <;>
          first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23 |
            simp only [true_and, and_self, true_or, or_true]
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact hmem hfa hfb hfc hab hac hbc
        · exact hmem hfa hfc hfb hac hab hbc.symm
        · exact hmem hfb hfa hfc hab.symm hbc hac
        · exact hmem hfb hfc hfa hbc hab.symm hac.symm
        · exact hmem hfc hfa hfb hac.symm hbc.symm hab
        · exact hmem hfc hfb hfa hbc.symm hac.symm hab.symm]
    exact card_perm_triple_eq_six hab hac hbc
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

private noncomputable def tripleMaskSet (n : ℕ) (a : ℕ × ℕ × ℕ) :
    Finset ((_ : Fin n → Bool) × (_ : Finset (Fin n)) ×
      (_ : Finset (Fin n)) × Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n → Bool)).sigma fun _ ↦
    ((Finset.univ : Finset (Fin n)).powersetCard a.1).sigma fun A₁ ↦
      ((Finset.univ \ A₁).powersetCard a.2.1).sigma fun A₂ ↦
        (Finset.univ \ (A₁ ∪ A₂)).powersetCard a.2.2

private lemma mem_tripleMaskSet_iff {n : ℕ} {a : ℕ × ℕ × ℕ} {x₁ : Fin n → Bool}
    {A₁ A₂ A₃ : Finset (Fin n)} :
    (⟨x₁, A₁, A₂, A₃⟩ ∈ tripleMaskSet n a) ↔
      A₁.card = a.1 ∧ A₂.card = a.2.1 ∧ A₃.card = a.2.2 ∧
        Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ := by
  classical
  simp only [tripleMaskSet, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_sdiff, Finset.subset_univ, Finset.disjoint_union_right]
  exact ⟨fun ⟨c1, ⟨d12, c2⟩, ⟨⟨d13, d23⟩, c3⟩⟩ ↦ ⟨c1, c2, c3, d12.symm, d13.symm, d23.symm⟩,
    fun ⟨c1, c2, c3, d12, d13, d23⟩ ↦ ⟨c1, ⟨d12.symm, c2⟩, ⟨⟨d13.symm, d23.symm⟩, c3⟩⟩⟩

private lemma card_tripleMaskSet (n : ℕ) (a : ℕ × ℕ × ℕ) :
    (tripleMaskSet n a).card =
      2 ^ n * (n.choose a.1 * (n - a.1).choose a.2.1 * (n - (a.1 + a.2.1)).choose a.2.2) := by
  classical
  rcases a with ⟨a₁, a₂, a₃⟩; simp only [tripleMaskSet, Finset.card_sigma]
  have hinner : ∀ A₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard a₁,
      (∑ A₂ ∈ (Finset.univ \ A₁).powersetCard a₂,
        ((Finset.univ \ (A₁ ∪ A₂)).powersetCard a₃).card) =
      (n - a₁).choose a₂ * (n - (a₁ + a₂)).choose a₃ := fun A₁ hA₁ ↦ by
    have hA₁_c : A₁.card = a₁ := (Finset.mem_powersetCard.mp hA₁).2
    have hterm : ∀ A₂ ∈ (Finset.univ \ A₁).powersetCard a₂,
        ((Finset.univ \ (A₁ ∪ A₂)).powersetCard a₃).card = (n - (a₁ + a₂)).choose a₃ :=
      fun A₂ hA₂ ↦ by rw [Finset.mem_powersetCard, Finset.subset_sdiff] at hA₂; rw [
        Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hA₂.1.2.symm, hA₁_c,
        hA₂.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hA₁_c, smul_eq_mul]
  simp_rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_fin, mul_assoc]

private lemma six_mul_card_goodTriples (n k : ℕ) :
    6 * (goodTriples n k).card =
      2 ^ n * ∑ a ∈ tripleIdx k,
        n.choose a.1 * (n - a.1).choose a.2.1 * (n - (a.1 + a.2.1)).choose a.2.2 := by
  classical
  have hbij : ((tripleIdx k).sigma (tripleMaskSet n)).card = (orderedGoodTriples n k).card := by
    refine Finset.card_bij (fun w _ ↦ (w.2.1, flipMask w.2.1 (w.2.2.1 ∪ w.2.2.2.1),
        flipMask w.2.1 (w.2.2.2.1 ∪ w.2.2.2.2))) ?_ ?_ ?_
    · rintro ⟨⟨a₁, a₂, a₃⟩, ⟨x₁, A₁, A₂, A₃⟩⟩ hw
      rw [Finset.mem_sigma, mem_tripleIdx_iff, mem_tripleMaskSet_iff] at hw
      rcases hw with ⟨ha, hA₁c, hA₂c, hA₃c, hd12, hd13, hd23⟩
      have hc12 : hammingDist x₁ (flipMask x₁ (A₁ ∪ A₂)) = a₁ + a₂ := by
        rw [hammingDist_flipMask_left, Finset.card_union_of_disjoint hd12, hA₁c, hA₂c]
      have hc23 : hammingDist x₁ (flipMask x₁ (A₂ ∪ A₃)) = a₂ + a₃ := by
        rw [hammingDist_flipMask_left, Finset.card_union_of_disjoint hd23, hA₂c, hA₃c]
      have hc13 : hammingDist (flipMask x₁ (A₁ ∪ A₂)) (flipMask x₁ (A₂ ∪ A₃)) = a₁ + a₃ := by
        rw [hammingDist_flipMask_flipMask, symmDiff_union_middle hd12 hd13 hd23,
          Finset.card_union_of_disjoint hd13, hA₁c, hA₃c]
      simp only [orderedGoodTriples, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by rw [← h, hammingDist_self] at hc12; exact ha.1.ne hc12,
        fun h ↦ by rw [← h, hammingDist_self] at hc23; exact ha.2.2.1.ne hc23,
        fun h ↦ by rw [h, hammingDist_self] at hc13; exact ha.2.2.2.2.1.ne hc13,
        hc12.le.trans ha.2.1, hc23.le.trans ha.2.2.2.1, hc13.le.trans ha.2.2.2.2.2⟩
    · rintro ⟨a, ⟨x₁, A₁, A₂, A₃⟩⟩ hw ⟨a', ⟨x₁', A₁', A₂', A₃'⟩⟩ hw' heq
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, h12, h23⟩
      rw [Finset.mem_sigma, mem_tripleMaskSet_iff] at hw hw'
      have hp := union_inter_sdiff_eq hw.2.2.2.2.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
      have hp' := union_inter_sdiff_eq hw'.2.2.2.2.1 hw'.2.2.2.2.2.1 hw'.2.2.2.2.2.2
      have hU12 := flipMask_injective x₁ h12; have hU23 := flipMask_injective x₁ h23
      have hA₂ : A₂ = A₂' := by rw [← hp.1, ← hp'.1, hU12, hU23]
      have hA₁ : A₁ = A₁' := by rw [← hp.2.1, ← hp'.2.1, hU12, hA₂]
      have hA₃ : A₃ = A₃' := by rw [← hp.2.2, ← hp'.2.2, hU23, hA₂]
      have ha : a = a' := Prod.ext (hw.2.1.symm.trans (hA₁ ▸ hw'.2.1))
        (Prod.ext (hw.2.2.1.symm.trans (hA₂ ▸ hw'.2.2.1))
          (hw.2.2.2.1.symm.trans (hA₃ ▸ hw'.2.2.2.1)))
      subst ha hA₁ hA₂ hA₃; rfl
    · rintro ⟨x₁, x₂, x₃⟩ ht
      simp only [orderedGoodTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨h12, h13, h23, hd12, hd13, hd23⟩
      let A₁ := Finset.univ.filter fun i ↦ x₂ i ≠ x₁ i ∧ x₃ i = x₁ i
      let A₂ := Finset.univ.filter fun i ↦ x₂ i ≠ x₁ i ∧ x₃ i ≠ x₁ i
      let A₃ := Finset.univ.filter fun i ↦ x₂ i = x₁ i ∧ x₃ i ≠ x₁ i
      have hd₁₂ : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦
        (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hd₁₃ : Disjoint A₁ A₃ := Finset.disjoint_left.mpr fun i h1 h3 ↦
        (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h3).2.1
      have hd₂₃ : Disjoint A₂ A₃ := Finset.disjoint_left.mpr fun i h2 h3 ↦
        (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h3).2.1
      have hU12 : A₁ ∪ A₂ = Finset.univ.filter fun i : Fin n ↦ x₂ i ≠ x₁ i := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A₁, A₂]
        cases x₁ i <;> cases x₂ i <;> cases x₃ i <;> decide
      have hU23 : A₂ ∪ A₃ = Finset.univ.filter fun i : Fin n ↦ x₃ i ≠ x₁ i := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A₂, A₃]
        cases x₁ i <;> cases x₂ i <;> cases x₃ i <;> decide
      have hU13 : A₁ ∪ A₃ = Finset.univ.filter fun i : Fin n ↦ x₂ i ≠ x₃ i := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A₁, A₃]
        cases x₁ i <;> cases x₂ i <;> cases x₃ i <;> decide
      have hc12 : A₁.card + A₂.card = hammingDist x₁ x₂ := by
        rw [← Finset.card_union_of_disjoint hd₁₂, hU12, hammingDist]; congr 1; ext i
        simp [ne_comm]
      have hc23 : A₂.card + A₃.card = hammingDist x₁ x₃ := by
        rw [← Finset.card_union_of_disjoint hd₂₃, hU23, hammingDist]; congr 1; ext i
        simp [ne_comm]
      have hc13 : A₁.card + A₃.card = hammingDist x₂ x₃ := by
        rw [← Finset.card_union_of_disjoint hd₁₃, hU13, hammingDist]
      have hx₂ : flipMask x₁ (A₁ ∪ A₂) = x₂ := by
        ext i; simp only [flipMask_apply, hU12, Finset.mem_filter, Finset.mem_univ, true_and]
        cases x₁ i <;> cases x₂ i <;> decide
      have hx₃ : flipMask x₁ (A₂ ∪ A₃) = x₃ := by
        ext i; simp only [flipMask_apply, hU23, Finset.mem_filter, Finset.mem_univ, true_and]
        cases x₁ i <;> cases x₃ i <;> decide
      exact ⟨⟨(A₁.card, A₂.card, A₃.card), ⟨x₁, A₁, A₂, A₃⟩⟩,
        Finset.mem_sigma.mpr ⟨mem_tripleIdx_iff.mpr
          ⟨hc12 ▸ Nat.pos_of_ne_zero (hammingDist_eq_zero.not.mpr h12), hc12 ▸ hd12,
           hc23 ▸ Nat.pos_of_ne_zero (hammingDist_eq_zero.not.mpr h13), hc23 ▸ hd13,
           hc13 ▸ Nat.pos_of_ne_zero (hammingDist_eq_zero.not.mpr h23), hc13 ▸ hd23⟩,
          mem_tripleMaskSet_iff.mpr ⟨rfl, rfl, rfl, hd₁₂, hd₁₃, hd₂₃⟩⟩,
        by simp [hx₂, hx₃]⟩
  rw [← card_orderedGoodTriples, ← hbij, Finset.card_sigma,
    Finset.sum_congr rfl fun a _ ↦ card_tripleMaskSet n a, ← Finset.mul_sum]

/-- Exact asymptotic count of good triples:
`|(goodTriples n k)| / (2 ^ n * n ^ (3 * k)) → (6 * (k!) ^ 3)⁻¹` as `n → ∞`. -/
theorem tendsto_card_goodTriples_div {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((goodTriples n k).card : ℝ) / ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)))
      atTop (𝓝 ((6 * ((k.factorial : ℝ) ^ 3))⁻¹)) := by
  let term : (ℕ × ℕ × ℕ) → ℕ → ℝ := fun a n ↦
    ((n.choose a.1 : ℝ) * ((n - a.1).choose a.2.1 : ℝ) *
        ((n - (a.1 + a.2.1)).choose a.2.2 : ℝ)) / (n : ℝ) ^ (3 * k)
  have hkkk_mem : (k, k, k) ∈ tripleIdx k := mem_tripleIdx_iff.mpr
    (by dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
  have hterm_main : Tendsto (term (k, k, k)) atTop (𝓝 (((k.factorial : ℝ) ^ 3)⁻¹)) := by
    have hlim := ((tendsto_choose_sub_div_pow 0 k).mul (tendsto_choose_sub_div_pow k k)).mul
      (tendsto_choose_sub_div_pow (2 * k) k)
    rw [show (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ =
      ((k.factorial : ℝ) ^ 3)⁻¹ by ring] at hlim
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); dsimp only [term]
    rw [Nat.sub_zero, show k + k = 2 * k by omega, show 3 * k = k + k + k by omega, pow_add,
      pow_add]; field_simp [hn_ne]
  have hterm_zero : ∀ a ∈ tripleIdx k, a ≠ (k, k, k) → Tendsto (term a) atTop (𝓝 0) := by
    intro ⟨a₁, a₂, a₃⟩ ha hne; rw [mem_tripleIdx_iff] at ha; dsimp only at ha
    have hlt : a₁ + a₂ + a₃ < 3 * k := lt_of_le_of_ne (by omega) fun heq ↦ hne
      (by simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun n ↦ by dsimp only [term]; positivity)
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnum_le : (n.choose a₁ : ℝ) * ((n - a₁).choose a₂ : ℝ) *
        ((n - (a₁ + a₂)).choose a₃ : ℝ) ≤ (n : ℝ) ^ (a₁ + a₂ + a₃) := by
      have hc1 : (n.choose a₁ : ℝ) ≤ (n : ℝ) ^ a₁ := by exact_mod_cast Nat.choose_le_pow n a₁
      have hc2 : ((n - a₁).choose a₂ : ℝ) ≤ (n : ℝ) ^ a₂ := by
        exact_mod_cast (Nat.choose_le_pow _ a₂).trans (Nat.pow_le_pow_left (Nat.sub_le n a₁) a₂)
      have hc3 : ((n - (a₁ + a₂)).choose a₃ : ℝ) ≤ (n : ℝ) ^ a₃ := by
        exact_mod_cast (Nat.choose_le_pow _ a₃).trans (Nat.pow_le_pow_left (Nat.sub_le n _) a₃)
      exact (mul_le_mul (mul_le_mul hc1 hc2 (by positivity) (by positivity)) hc3 (by positivity)
        (by positivity)).trans_eq (by rw [← pow_add, ← pow_add])
    dsimp only [term, Function.comp_apply]
    refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans ?_
    rw [div_le_iff₀ (pow_pos hn_pos _), inv_mul_eq_div, le_div_iff₀ hn_pos, ← pow_succ]
    exact pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
  have hsum_tend : Tendsto (fun n : ℕ ↦ ∑ a ∈ tripleIdx k, term a n) atTop
      (𝓝 (((k.factorial : ℝ) ^ 3)⁻¹)) := by
    simpa [hkkk_mem] using tendsto_finsetSum (tripleIdx k) (f := fun a n ↦ term a n)
      (a := fun a ↦ if a = (k, k, k) then ((k.factorial : ℝ) ^ 3)⁻¹ else 0) fun a ha ↦ by
        split_ifs with h
        · subst h; exact hterm_main
        · exact hterm_zero a ha h
  have hmul := hsum_tend.const_mul (6⁻¹ : ℝ)
  rw [show (6⁻¹ : ℝ) * ((k.factorial : ℝ) ^ 3)⁻¹ =
    (6 * ((k.factorial : ℝ) ^ 3))⁻¹ by ring] at hmul
  refine hmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hcard : 6 * ((goodTriples n k).card : ℝ) = (2 ^ n : ℝ) * ∑ a ∈ tripleIdx k,
      (n.choose a.1 : ℝ) * ((n - a.1).choose a.2.1 : ℝ) *
        ((n - (a.1 + a.2.1)).choose a.2.2 : ℝ) := by exact_mod_cast six_mul_card_goodTriples n k
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hnk : (n : ℝ) ^ (3 * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  dsimp only [term]; rw [← Finset.sum_div]
  calc 6⁻¹ * ((∑ a ∈ tripleIdx k, _) / (n : ℝ) ^ (3 * k))
      = ((2 ^ n : ℝ) * ∑ a ∈ tripleIdx k, _) / (6 * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k))) := by
        field_simp [h2n, hnk]
    _ = ((goodTriples n k).card : ℝ) / ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)) := by
        rw [← hcard]; field_simp

/-! ### Poisson mean identities and non-vacuity of critical sequences -/

/-- Algebraic simplification of the repaired critical Poisson mean:
`c ^ 3 * (2 * k).choose k / (6 * (2 * k)! * k!) = c ^ 3 / (6 * (k!) ^ 3)`. -/
theorem critThreeMean_eq (c : ℝ) (k : ℕ) :
    (c ^ 3 * ((2 * k).choose k : ℝ)) / (6 * ((2 * k).factorial : ℝ) * (k.factorial : ℝ)) =
      c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3)) := by
  have hreal : ((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) =
      ((2 * k).factorial : ℝ) := by
    exact_mod_cast (by simpa [show 2 * k - k = k by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k))
  have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  have hch_ne : ((2 * k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2 * k)).ne'
  rw [← hreal]; field_simp [hk_ne, hch_ne]

/-- For `k ≥ 2` and `c > 0`, the repaired Poisson mean `c ^ 3 / (6 * (k!) ^ 3)` strictly differs
from the published `v4` formula `c ^ 3 / (6 * (2 * k).choose k * (2 * k)! * k!)`. -/
theorem critThreeMean_ne_published {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3)) ≠
      c ^ 3 / (6 * ((2 * k).choose k : ℝ) * ((2 * k).factorial : ℝ) * (k.factorial : ℝ)) := by
  have hreal : ((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) =
      ((2 * k).factorial : ℝ) := by
    exact_mod_cast (by simpa [show 2 * k - k = k by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k))
  have hch_gt1 : (1 : ℝ) < ((2 * k).choose k : ℝ) := by
    have hsplit := Nat.choose_succ_succ (2 * k - 1) (k - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show (2 * k - 1) + 1 = 2 * k by omega,
      show (k - 1) + 1 = k by omega] at hsplit
    have := Nat.choose_pos (by omega : k - 1 ≤ 2 * k - 1)
    have := Nat.choose_pos (by omega : k ≤ 2 * k - 1)
    exact_mod_cast (by omega : 1 < (2 * k).choose k)
  have hden_lt : 6 * ((k.factorial : ℝ) ^ 3) <
      6 * ((2 * k).choose k : ℝ) * ((2 * k).factorial : ℝ) * (k.factorial : ℝ) := by
    rw [← hreal]; have hsq : 1 < ((2 * k).choose k : ℝ) ^ 2 := by nlinarith
    exact (lt_mul_of_one_lt_right (by positivity) hsq).trans_eq (by ring)
  exact (div_lt_div_of_pos_left (pow_pos hc 3) (by positivity) hden_lt).ne'

private lemma tendsto_two_pow_neg_mul_pow_zero_nat {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(c * (n : ℝ))) * (n : ℝ) ^ d) atTop (𝓝 0) :=
  (tendsto_two_pow_neg_mul_pow_zero hc d).comp tendsto_natCast_atTop_atTop

/-- Unconditional existence of critical-window `unitInterval` sequences
`p n = c * 2 ^ (-n / 3) * n ^ (-k)` eventually in `n`. -/
theorem nonvacuity_crit_seq_three {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∃ p : ℕ → unitInterval, ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by
  let f : ℕ → ℝ := fun n ↦ c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ by dsimp only [f]; positivity
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ c * ((2 : ℝ) ^ (-((1 / 3 : ℝ) * (n : ℝ))) * (n : ℝ) ^ 0))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_two_pow_neg_mul_pow_zero_nat (by norm_num : (0 : ℝ) < 1 / 3) 0).const_mul c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall hf_nn) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hnk_le : (n : ℝ) ^ (-(k : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast hn) (neg_nonpos.mpr (le_trans (by norm_num : (0 : ℝ) ≤ 2)
        (Nat.cast_le.mpr hk)))
    rw [pow_zero, mul_one, show -((1 / 3 : ℝ) * (n : ℝ)) = -(n : ℝ) / 3 by ring]
    exact mul_le_of_le_one_right (by positivity) hnk_le
  exact ⟨fun n ↦ ⟨min 1 (f n), le_min zero_le_one (hf_nn n), min_le_left _ _⟩,
    (hf_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ hfn ↦
      min_eq_right hfn⟩

private lemma two_pow_npow_crit_cube (n k : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    (2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) *
      (c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) ^ 3 = c ^ 3 := by
  calc _ = c ^ 3 * ((2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ 3) *
        ((n : ℝ) ^ (3 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 3) := by ring
    _ = c ^ 3 := by
        rw [rpow_neg_third_cube_mul_two_pow, rpow_neg_k_cube_mul_pow hn, mul_one, mul_one]

/-! ### Shared 3-neighbor percolation and cover helpers -/

private lemma isNeighborPercolating_three_of_ge_two {n k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    {A₀ : Finset (Fin n → Bool)} :
    (qnkGraph n k).IsNeighborPercolating 3 A₀ ↔
      ∃ x₁ ∈ A₀, ∃ x₂ ∈ A₀, ∃ x₃ ∈ A₀, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        hammingDist x₁ x₂ ≤ 2 * k ∧ hammingDist x₁ x₃ ≤ 2 * k ∧
        hammingDist x₂ x₃ ≤ 2 * k := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simpa using isNeighborPercolating_three_k_two_iff hn (A₀ := A₀)
  · exact isNeighborPercolating_three_iff hk3 hn

private lemma card_goodTriples_inter_nonempty_le {n k : ℕ} (hn : 1 ≤ n)
    {T₁ : Finset (Fin n → Bool)} (hT₁ : T₁ ∈ goodTriples n k) :
    ((goodTriples n k).filter fun T₂ ↦ ¬ Disjoint T₁ T₂).card ≤
      3 * ((3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k)) := by
  classical
  have hsub : (goodTriples n k).filter (fun T₂ ↦ ¬ Disjoint T₁ T₂) ⊆
      T₁.biUnion (goodTriplesCover n k) := fun T₂ hT₂ ↦ by
    rw [Finset.mem_filter] at hT₂
    obtain ⟨x₁, hx₁₁, hx₁₂⟩ := Finset.not_disjoint_iff.mp hT₂.2
    exact Finset.mem_biUnion.mpr ⟨x₁, hx₁₁, subset_goodTriplesCover hT₂.1 hx₁₂⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun x₁ _ ↦ card_goodTriplesCover_le hn x₁).trans_eq
      (by rw [Finset.sum_const, card_eq_three_of_mem_goodTriples hT₁, smul_eq_mul])))

private lemma card_goodTriples_inter_two_le' {n k : ℕ} (hn : 1 ≤ n)
    {T₁ : Finset (Fin n → Bool)} (hT₁ : T₁ ∈ goodTriples n k) :
    ((goodTriples n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 2).card ≤
      9 * ((2 * k + 1) * n ^ (2 * k)) := by
  classical
  let U : Finset (Finset (Fin n → Bool)) := (T₁ ×ˢ T₁).biUnion fun q ↦
    (TauCeti.hammingBall q.1 (2 * k)).image fun w ↦ ({q.1, q.2, w} : Finset (Fin n → Bool))
  have hsub : (goodTriples n k).filter (fun T₂ ↦ T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 2) ⊆ U := by
    intro T₂ hT₂; simp only [Finset.mem_filter] at hT₂
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (T₁ ∩ T₂).card)
    rw [Finset.mem_inter] at hu hv; have hT₂_c := card_eq_three_of_mem_goodTriples hT₂.1
    have hsd : (T₂ \ {u, v}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact hu.2; exact hv.2]), hT₂_c, Finset.card_pair huv]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (T₂ \ {u, v}).card)
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
    have hTeq : ({u, v, w} : Finset (Fin n → Bool)) = T₂ :=
      Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> [exact hu.2; exact hv.2; exact hw.1])
        (by rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm (fun h ↦ hw.2 (Or.inl h))]),
          Finset.card_pair (Ne.symm (fun h ↦ hw.2 (Or.inr h))), hT₂_c])
    exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu.1, hv.1⟩,
      Finset.mem_image.mpr ⟨w, TauCeti.mem_hammingBall.mpr
        (hammingDist_le_of_mem_goodTriples hT₂.1 hu.2 hw.1), hTeq⟩⟩
  exact ((Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))).trans ((by
      rw [Finset.sum_congr rfl fun q _ ↦ by
        rw [TauCeti.card_hammingBall, Fintype.card_bool, Fintype.card_fin], Finset.sum_const,
        Finset.card_product, card_eq_three_of_mem_goodTriples hT₁, smul_eq_mul] :
      _ = 9 * TauCeti.hammingBallVolume 2 n (2 * k)).trans_le
    (Nat.mul_le_mul_left _ (hammingBallVolume_two_le hn)))

private lemma isUpperSet_subsetInfectedEvent {n : ℕ} (T : Finset (Fin n → Bool)) :
    IsUpperSet (subsetInfectedEvent T) := fun _ _ hle hω₁ ↦
  mem_subsetInfectedEvent.mpr fun v hv ↦ Bool.le_iff_imp.mp (hle v)
    (mem_subsetInfectedEvent.mp hω₁ v hv)

private lemma tendsto_crit_cube_zero {k : ℕ} (hk : 2 ≤ k) {c : ℝ} {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) :
    Tendsto (fun n : ℕ ↦ (p n : ℝ) ^ 3) atTop (𝓝 0) := by
  refine ((tendsto_const_nhds (x := c ^ 3)).div_atTop
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_atTop₀
      ((tendsto_pow_atTop (by omega : 3 * k ≠ 0)).comp
        tendsto_natCast_atTop_atTop))).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
  have hne : (2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) ≠ 0 :=
    (mul_pos (by positivity) (pow_pos (Nat.cast_pos.mpr hn) _)).ne'
  dsimp only [Function.comp_apply]; rw [hpn, ← two_pow_npow_crit_cube n k hn c]; field_simp [hne]

private lemma tendsto_crit_mean {k : ℕ} (hk : 2 ≤ k) {c : ℝ} {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) :
    Tendsto (fun n : ℕ ↦ ((goodTriples n k).card : ℝ) * (p n : ℝ) ^ 3) atTop
      (𝓝 (c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3)))) := by
  have hlim := (tendsto_card_goodTriples_div hk).const_mul (c ^ 3)
  rw [← div_eq_mul_inv] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
  have hne : (2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) ≠ 0 :=
    (mul_pos (by positivity) (pow_pos (Nat.cast_pos.mpr hn) _)).ne'
  rw [hpn, ← two_pow_npow_crit_cube n k hn c]; field_simp [hne]

private lemma tendsto_npow_mul_crit_p_pow {k b : ℕ} (hb : 0 < b) {c : ℝ} {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((b + 1) * k) * (p n : ℝ) ^ b) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ c ^ b * ((2 : ℝ) ^ (-((b : ℝ) / 3 * (n : ℝ))) * (n : ℝ) ^ k))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_two_pow_neg_mul_pow_zero_nat
      (div_pos (Nat.cast_pos.mpr hb) (by norm_num)) k).const_mul (c ^ b)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2eq : ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ b = (2 : ℝ) ^ (-((b : ℝ) / 3 * (n : ℝ))) := by
    rw [← Real.rpow_natCast _ b, ← Real.rpow_mul zero_le_two]; congr 1; ring
  have hneq : (n : ℝ) ^ ((b + 1) * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ b = (n : ℝ) ^ k := by
    rw [← Real.rpow_natCast _ b, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (n : ℝ) ((b + 1) * k), ← Real.rpow_add hn_pos,
      ← Real.rpow_natCast (n : ℝ) k]; congr 1; push_cast; ring
  rw [hpn, mul_pow, mul_pow, h2eq, ← hneq]; ring

/-! ### Critical-window percolation probability limit (repaired) -/

private lemma crit_jansonDelta_bound (n k : ℕ) (hn : 1 ≤ n) (p : unitInterval) :
    jansonDelta Set.univ p (goodTriples n k) id ≤
      ((goodTriples n k).card : ℝ) * (p : ℝ) ^ 3 *
        ((3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k))) * ((n : ℝ) ^ (3 * k) * (p : ℝ) ^ 2) +
         (9 * (2 * k + 1 : ℝ)) * ((n : ℝ) ^ (2 * k) * (p : ℝ))) := by
  let C₁ : ℝ := 3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k))
  let C₂ : ℝ := 9 * (2 * k + 1 : ℝ)
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  rw [jansonDelta_eq_sum_pow p (fun _ _ ↦ Set.subset_univ _)]; dsimp only [id_eq]
  have hrow : ∀ T₁ ∈ goodTriples n k,
      (∑ T₂ ∈ goodTriples n k,
        if T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂ then (p : ℝ) ^ (T₁ ∪ T₂).card else 0) ≤
        (p : ℝ) ^ 3 * (C₁ * ((n : ℝ) ^ (3 * k) * (p : ℝ) ^ 2) +
          C₂ * ((n : ℝ) ^ (2 * k) * (p : ℝ))) := fun T₁ hT₁ ↦ by
    have hterm : ∀ T₂ ∈ goodTriples n k,
        (if T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂ then (p : ℝ) ^ (T₁ ∪ T₂).card else 0) ≤
          (if ¬ Disjoint T₁ T₂ then (p : ℝ) ^ 5 else 0) +
          (if T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 2 then (p : ℝ) ^ 4 else 0) := fun T₂ hT₂ ↦ by
      by_cases hcond : T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂
      · have h1 := card_eq_three_of_mem_goodTriples hT₁
        have h2 := card_eq_three_of_mem_goodTriples hT₂
        have hpos := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hcond.2)
        have hle := (Finset.card_le_card
          (Finset.inter_subset_left (s₁ := T₁) (s₂ := T₂))).trans_eq h1
        have hne3 : (T₁ ∩ T₂).card ≠ 3 := fun heq3 ↦ hcond.1
          ((Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm.trans
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)))
        have hu := Finset.card_union_add_card_inter T₁ T₂
        by_cases h1_eq : (T₁ ∩ T₂).card = 1
        · simp only [hcond.1, hcond.2, h1_eq, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            show (T₁ ∪ T₂).card = 5 by omega, OfNat.one_ne_ofNat, and_false, add_zero, le_rfl]
        · simp only [hcond.1, hcond.2, show (T₁ ∩ T₂).card = 2 by omega, ne_eq, not_false_eq_true,
            and_self, ↓reduceIte, show (T₁ ∪ T₂).card = 4 by omega, le_add_iff_nonneg_left]
          exact pow_nonneg hp0 5
      · simp only [hcond, ↓reduceIte]
        exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    have hs1 : (∑ T₂ ∈ goodTriples n k, if ¬ Disjoint T₁ T₂ then (p : ℝ) ^ 5 else 0) ≤
        C₁ * (n : ℝ) ^ (3 * k) * (p : ℝ) ^ 5 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C₁]; exact_mod_cast
        (card_goodTriples_inter_nonempty_le hn hT₁).trans_eq (by ring)) (pow_nonneg hp0 5)
    have hs2 : (∑ T₂ ∈ goodTriples n k,
          if T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 2 then (p : ℝ) ^ 4 else 0) ≤
        C₂ * (n : ℝ) ^ (2 * k) * (p : ℝ) ^ 4 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C₂]; exact_mod_cast
        (card_goodTriples_inter_two_le' hn hT₁).trans_eq (by ring)) (pow_nonneg hp0 4)
    exact ((Finset.sum_le_sum hterm).trans_eq Finset.sum_add_distrib).trans
      ((add_le_add hs1 hs2).trans_eq (by ring))
  refine (Finset.sum_le_sum fun T₁ hT₁ ↦ by convert hrow T₁ hT₁).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]; ring)

/-- Repaired critical-window limit for $3$-neighbor bootstrap percolation on $Q_{n,k}$:
for $k \ge 2$, $c > 0$, and $p(n) = c 2^{-n/3} n^{-k}$,
$$\mathbb{P}_{p(n)}(\mathcal{A}_0 \text{ percolates}) \to
  1 - \exp\!\left(-\frac{c^3}{6(k!)^3}\right).$$ -/
theorem lemma_percolationProb_three_crit_repaired {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) :
    Tendsto (fun n ↦ percolationProb n k 3 (p n)) atTop
      (𝓝 (1 - Real.exp (-(c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3)))))) := by
  let lam : ℝ := c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3))
  have hmean_tend := tendsto_crit_mean hk hp
  have hp_nn : ∀ᶠ n in atTop, 0 ≤ (p n : ℝ) ^ 3 := hp.mono fun _ hpn ↦ by rw [hpn]; positivity
  have hlow_tend : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ) ^ 3) ^ (goodTriples n k).card)
      atTop (𝓝 (Real.exp (-lam))) :=
    tendsto_one_sub_pow_exp hp_nn (tendsto_crit_cube_zero hk hp) hmean_tend
  have hlow_le : ∀ n : ℕ, (1 - (p n : ℝ) ^ 3) ^ (goodTriples n k).card ≤
      (bernoulliHomMeasure (Fin n → Bool) (p n)).real
        (⋂ T ∈ goodTriples n k, (subsetInfectedEvent T)ᶜ) := fun n ↦ by
    have hfkg := lemma_fkg_biInter_lower (p n) (goodTriples n k)
      (B := fun T ↦ (subsetInfectedEvent T)ᶜ) (fun T _ ↦ (isUpperSet_subsetInfectedEvent T).compl)
    rwa [Finset.prod_congr rfl fun T hT ↦ by
      rw [probReal_compl_eq_one_sub (measurableSet_configEvent _),
        bernoulliHomMeasure_real_subsetInfectedEvent, card_eq_three_of_mem_goodTriples hT],
      Finset.prod_const] at hfkg
  let C₁ : ℝ := 3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k)); let C₂ : ℝ := 9 * (2 * k + 1 : ℝ)
  have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 * k) * (p n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [show (2 + 1) * k = 3 * k by ring] using
      tendsto_npow_mul_crit_p_pow (k := k) (b := 2) (by norm_num) hp
  have ht2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * k) * (p n : ℝ)) atTop (𝓝 0) := by
    simpa only [show (1 + 1) * k = 2 * k by ring, pow_one] using
      tendsto_npow_mul_crit_p_pow (k := k) (b := 1) (by norm_num) hp
  have hdelta_tend : Tendsto (fun n : ℕ ↦ jansonDelta Set.univ (p n) (goodTriples n k) id)
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero, add_zero] using hmean_tend.mul ((ht1.const_mul C₁).add
      (ht2.const_mul C₂)))
    (Eventually.of_forall fun n ↦ jansonDelta_nonneg Set.univ (p n) (goodTriples n k) id)
    ((eventually_ge_atTop 1).mono fun n hn ↦ crit_jansonDelta_bound n k hn (p n))
  have hjmean_tend : Tendsto (fun n : ℕ ↦ jansonMean Set.univ (p n) (goodTriples n k) id)
      atTop (𝓝 lam) := hmean_tend.congr fun n ↦ by
    rw [jansonMean_eq_sum_pow (p n) (fun _ _ ↦ Set.subset_univ _)]; dsimp only [id_eq]
    rw [Finset.sum_congr rfl fun T hT ↦ by rw [card_eq_three_of_mem_goodTriples hT],
      Finset.sum_const, nsmul_eq_mul]
  have hup_tend : Tendsto (fun n : ℕ ↦ Real.exp (-jansonMean Set.univ (p n) (goodTriples n k) id +
      jansonDelta Set.univ (p n) (goodTriples n k) id / 2)) atTop (𝓝 (Real.exp (-lam))) :=
    (Real.continuous_exp.tendsto (-lam)).comp
      (by simpa only [zero_div, add_zero] using hjmean_tend.neg.add (hdelta_tend.div_const 2))
  have hnot_perc : Tendsto (fun n : ℕ ↦ (bernoulliHomMeasure (Fin n → Bool) (p n)).real
      (⋂ T ∈ goodTriples n k, (subsetInfectedEvent T)ᶜ)) atTop (𝓝 (Real.exp (-lam))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hup_tend (Eventually.of_forall hlow_le)
      (Eventually.of_forall fun n ↦ lemma_janson_bernoulliHomMeasure (p n) (goodTriples n k))
  refine (tendsto_const_nhds.sub hnot_perc).congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  have hcompl :
      (⋂ T ∈ goodTriples n k, (subsetInfectedEvent T)ᶜ) = (percolationEvent n k 3)ᶜ := by
    ext ω; rw [Set.mem_compl_iff,
      ← goodTripleCount_eq_zero_iff_of_char (isNeighborPercolating_three_of_ge_two hk hn) ω,
      goodTripleCount_def, Finset.sum_eq_zero_iff]; simp only [Set.mem_iInter, Set.mem_compl_iff]
    exact forall₂_congr fun T _ ↦ by by_cases h : ω ∈ subsetInfectedEvent T <;> simp [h]
  dsimp only; rw [percolationProb_def, hcompl,
    probReal_compl_eq_one_sub (measurableSet_percolationEvent n k 3)]; ring

/-! ### Poisson limit law for `goodTripleCount` (repaired) -/

private noncomputable def compFinset {ℓ : ℕ} (H : SimpleGraph (Fin ℓ)) :
    Finset H.ConnectedComponent := by
  classical
  exact Finset.univ.image H.connectedComponentMk

private noncomputable def candSet (n k ℓ : ℕ) (H : SimpleGraph (Fin ℓ)) :
    Finset (Fin ℓ → Finset (Fin n → Bool)) := by
  classical
  exact (Fintype.piFinset fun _ : Fin ℓ ↦ goodTriples n k).filter fun f ↦
    ∀ u v, H.Adj u v → ¬ Disjoint (f u) (f v)

private lemma mem_candSet_iff {n k ℓ : ℕ} {H : SimpleGraph (Fin ℓ)}
    {f : Fin ℓ → Finset (Fin n → Bool)} :
    f ∈ candSet n k ℓ H ↔
      (∀ u, f u ∈ goodTriples n k) ∧ ∀ u v, H.Adj u v → ¬ Disjoint (f u) (f v) := by
  classical
  simp [candSet, Fintype.mem_piFinset]

private def candRestr {n ℓ : ℕ} (V : Finset (Fin ℓ))
    (f : Fin ℓ → Finset (Fin n → Bool)) (u : Fin ℓ) : Finset (Fin n → Bool) :=
  if u ∈ V then f u else ∅

private lemma candRestr_pos {n ℓ : ℕ} {V : Finset (Fin ℓ)}
    {f : Fin ℓ → Finset (Fin n → Bool)} {u : Fin ℓ} (hu : u ∈ V) :
    candRestr V f u = f u := by simp [candRestr, hu]

private lemma candRestr_neg {n ℓ : ℕ} {V : Finset (Fin ℓ)}
    {f : Fin ℓ → Finset (Fin n → Bool)} {u : Fin ℓ} (hu : u ∉ V) :
    candRestr V f u = ∅ := by simp [candRestr, hu]

private lemma card_biUnion_ge_of_adjBool {n ℓ : ℕ} {f : Fin ℓ → Finset (Fin n → Bool)}
    (hf_card : ∀ u, (f u).card = 3) (hf_inj : Function.Injective f)
    (H : SimpleGraph (Fin ℓ)) (hH : ∀ u v, H.Adj u v ↔ u ≠ v ∧ ¬ Disjoint (f u) (f v))
    (hHne : ∃ u₀ v₀, H.Adj u₀ v₀) :
    1 ≤ (compFinset H).card ∧ (compFinset H).card ≤ ℓ ∧
      3 * (compFinset H).card + 1 ≤ (Finset.univ.biUnion f).card := by
  classical
  let Comps := compFinset H
  let S : H.ConnectedComponent → Finset (Fin ℓ) :=
    fun C ↦ Finset.univ.filter fun u ↦ H.connectedComponentMk u = C
  have hpart : (Finset.univ : Finset (Fin ℓ)).biUnion f =
      Comps.biUnion fun C ↦ (S C).biUnion f := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Comps, compFinset,
      Finset.mem_image, S, Finset.mem_filter]
    exact ⟨fun ⟨u, hxu⟩ ↦ ⟨H.connectedComponentMk u, ⟨u, rfl⟩, u, rfl, hxu⟩,
      fun ⟨_, ⟨_, rfl⟩, u, _, hxu⟩ ↦ ⟨u, hxu⟩⟩
  have hdisj : Set.PairwiseDisjoint (Comps : Set H.ConnectedComponent)
      (fun C ↦ (S C).biUnion f) := fun C₁ _ C₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    simp only [Finset.mem_biUnion, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨u, rfl, hxu⟩; rcases hx₂ with ⟨v, rfl, hxv⟩
    exact hne (SimpleGraph.ConnectedComponent.eq.mpr ((hH u v).mpr
      ⟨fun h ↦ hne (congrArg H.connectedComponentMk h),
        Finset.not_disjoint_iff.mpr ⟨x, hxu, hxv⟩⟩).reachable)
  have hge3 : ∀ C ∈ Comps, 3 ≤ ((S C).biUnion f).card := fun C hC ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
    exact (hf_card u).symm.trans_le
      (Finset.card_le_card (Finset.subset_biUnion_of_mem f (by simp [S])))
  obtain ⟨u₀, v₀, hadj₀⟩ := hHne
  let C₀ := H.connectedComponentMk u₀
  have hC₀_mem : C₀ ∈ Comps := Finset.mem_image_of_mem _ (Finset.mem_univ u₀)
  have hC₀_pos : 1 ≤ Comps.card := Finset.card_pos.mpr ⟨C₀, hC₀_mem⟩
  have hge4 : 4 ≤ ((S C₀).biUnion f).card := by
    have hv₀ : v₀ ∈ S C₀ := by
      simp only [S, C₀, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.ConnectedComponent.eq]
      exact hadj₀.reachable.symm
    have hsub : f u₀ ∪ f v₀ ⊆ (S C₀).biUnion f := Finset.union_subset
      (Finset.subset_biUnion_of_mem f (by simp [S, C₀])) (Finset.subset_biUnion_of_mem f hv₀)
    have hlt3 : 3 < (f u₀ ∪ f v₀).card := by
      have hge3' : 3 ≤ (f u₀ ∪ f v₀).card :=
        (hf_card u₀).symm.trans_le (Finset.card_le_card Finset.subset_union_left)
      by_contra hle; have heq3 : (f u₀ ∪ f v₀).card = 3 := by omega
      have h1 : f u₀ = f u₀ ∪ f v₀ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [hf_card u₀, heq3])
      have h2 : f v₀ = f u₀ ∪ f v₀ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [hf_card v₀, heq3])
      exact hadj₀.ne (hf_inj (h1.trans h2.symm))
    exact hlt3.trans_le (Finset.card_le_card hsub)
  refine ⟨hC₀_pos, by simpa [Comps, compFinset, Fintype.card_fin] using
    Finset.card_image_le (f := H.connectedComponentMk) (s := Finset.univ), ?_⟩
  rw [hpart, Finset.card_biUnion hdisj, ← Finset.add_sum_erase Comps _ hC₀_mem]
  have hrest : 3 * (Comps.card - 1) ≤ ∑ C ∈ Comps.erase C₀, ((S C).biUnion f).card :=
    (by rw [Finset.sum_const, Finset.card_erase_of_mem hC₀_mem, smul_eq_mul, mul_comm] :
      3 * (Comps.card - 1) = ∑ _C ∈ Comps.erase C₀, 3).trans_le
      (Finset.sum_le_sum fun C hC ↦ hge3 C (Finset.erase_subset C₀ Comps hC))
  dsimp only [Comps] at hC₀_pos hrest ⊢; omega

private lemma card_cand_le {n k ℓ : ℕ} (hn : 1 ≤ n) (H : SimpleGraph (Fin ℓ)) :
    (candSet n k ℓ H).card ≤
      (goodTriples n k).card ^ (compFinset H).card *
        (3 * ((3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k))) ^ (ℓ - (compFinset H).card) := by classical
  let Comps := compFinset H; let Cand := candSet n k ℓ H
  let root : H.ConnectedComponent → Fin ℓ := fun C ↦ Classical.choose C.exists_rep
  have hroot : ∀ C, H.connectedComponentMk (root C) = C :=
    fun C ↦ Classical.choose_spec C.exists_rep
  let Roots : Finset (Fin ℓ) := Comps.image root
  have hRoots_card : Roots.card = Comps.card :=
    Finset.card_image_of_injective _ fun C₁ C₂ h ↦ by rw [← hroot C₁, ← hroot C₂, h]
  have hwalk_exit : ∀ {a b : Fin ℓ} (S : Finset (Fin ℓ)),
      H.Walk a b → a ∈ S → b ∉ S → ∃ x ∈ S, ∃ y ∉ S, H.Adj x y := fun {a b} S p ↦ by
    induction p with
    | nil => exact fun ha hb ↦ False.elim (hb ha)
    | @cons a c _ hadj _ ih =>
      intro ha hnot; by_cases hc : c ∈ S <;> [exact ih hc hnot; exact ⟨a, ha, c, hc, hadj⟩]
  let B : ℕ := 3 * ((3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k))
  have hstep : ∀ S : Finset (Fin ℓ), ∀ x ∈ S, ∀ y ∉ S, H.Adj x y →
      (Cand.image (candRestr (insert y S))).card ≤ (Cand.image (candRestr S)).card * B := by
    intro S x hxS y hyS hadj
    have hmaps : ∀ h ∈ Cand.image (candRestr (insert y S)),
        candRestr S h ∈ Cand.image (candRestr S) := fun h hh ↦ by
      rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩; exact Finset.mem_image.mpr
        ⟨f, hf, funext fun u ↦ by by_cases hu : u ∈ S <;> simp [candRestr, hu]⟩
    have hfib : ∀ g ∈ Cand.image (candRestr S),
        #{h ∈ Cand.image (candRestr (insert y S)) | candRestr S h = g} ≤ B := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨f₀, hf₀, rfl⟩
      refine (Finset.card_le_card_of_injOn (fun h ↦ h y) ?_ ?_).trans
        (card_goodTriples_inter_nonempty_le hn ((mem_candSet_iff.mp hf₀).1 x))
      · intro h hh; rw [Finset.mem_coe, Finset.mem_filter] at hh
        rcases Finset.mem_image.mp hh.1 with ⟨f, hf, rfl⟩
        have hf_mem := mem_candSet_iff.mp hf
        have hx_eq : f x = f₀ x := by simpa [candRestr, hxS] using congrFun hh.2 x
        dsimp only; rw [Finset.mem_coe, Finset.mem_filter,
          candRestr_pos (Finset.mem_insert_self y S)]
        exact ⟨hf_mem.1 y, hx_eq ▸ hf_mem.2 x y hadj⟩
      · intro h₁ hh₁ h₂ hh₂ hy_eq; rw [Finset.mem_coe, Finset.mem_filter] at hh₁ hh₂
        rcases Finset.mem_image.mp hh₁.1 with ⟨f₁, _, rfl⟩
        rcases Finset.mem_image.mp hh₂.1 with ⟨f₂, _, rfl⟩
        funext u; by_cases huy : u = y; · exact huy ▸ hy_eq
        · by_cases huS : u ∈ S
          · simpa [candRestr, huS] using (congrFun hh₁.2 u).trans (congrFun hh₂.2 u).symm
          · simp [candRestr, huy, huS]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hexists : ∀ m ≤ ℓ - Roots.card,
      ∃ S : Finset (Fin ℓ), Roots ⊆ S ∧ (S \ Roots).card = m ∧
        (Cand.image (candRestr S)).card ≤ (goodTriples n k).card ^ Comps.card * B ^ m := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨Roots, Finset.Subset.rfl, by simp, ?_⟩
      rw [pow_zero, mul_one, ← hRoots_card]
      let Box := Fintype.piFinset fun u : Fin ℓ ↦ if u ∈ Roots then goodTriples n k else {∅}
      have hsub : Cand.image (candRestr Roots) ⊆ Box := fun g hg ↦ by
        rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩; rw [Fintype.mem_piFinset]; intro u
        by_cases hu : u ∈ Roots <;>
          simp [candRestr_pos, candRestr_neg, hu, (mem_candSet_iff.mp hf).1 u]
      refine (Finset.card_le_card hsub).trans_eq ?_
      rw [Fintype.card_piFinset, Finset.prod_congr rfl fun u _ ↦ show (if u ∈ Roots then
          goodTriples n k else {∅}).card = if u ∈ Roots then (goodTriples n k).card else 1 by
          split_ifs <;> simp, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    | succ m ih =>
      intro hm; obtain ⟨S, hRS, hScard, hScard_le⟩ := ih (Nat.le_of_succ_le hm)
      have hS_lt : S.card < Fintype.card (Fin ℓ) := by
        have := Finset.card_sdiff_add_card_eq_card hRS; rw [Fintype.card_fin]; omega
      obtain ⟨w, hw⟩ : ∃ w : Fin ℓ, w ∉ S := by
        by_contra hnone; push Not at hnone
        rw [Finset.eq_univ_iff_forall.mpr hnone, Finset.card_univ] at hS_lt; exact hS_lt.false
      obtain ⟨x, hxS, y, hyS, hadj⟩ := hwalk_exit S
        (SimpleGraph.ConnectedComponent.eq.mp (hroot (H.connectedComponentMk w))).some
        (hRS (Finset.mem_image_of_mem root (Finset.mem_image_of_mem _ (Finset.mem_univ w)))) hw
      refine ⟨insert y S, hRS.trans (Finset.subset_insert y S), ?_,
        (hstep S x hxS y hyS hadj).trans
          ((Nat.mul_le_mul_right B hScard_le).trans_eq (by rw [mul_assoc, ← pow_succ]))⟩
      rw [Finset.insert_sdiff_of_notMem S fun h ↦ hyS (hRS h),
        Finset.card_insert_of_notMem fun h ↦ hyS (Finset.mem_sdiff.mp h).1, hScard]
  obtain ⟨S, hRS, _, hScard_le⟩ := hexists (ℓ - Roots.card) le_rfl
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by
    have := Finset.card_sdiff_add_card_eq_card hRS
    have := Roots.card_le_univ.trans_eq (Fintype.card_fin ℓ); rw [Fintype.card_fin]; omega)
  have hId : ∀ g : Fin ℓ → Finset (Fin n → Bool), candRestr S g = g := fun g ↦
    funext fun u ↦ candRestr_pos (hS_univ ▸ Finset.mem_univ u)
  have himg : Cand.image (candRestr S) = Cand := by ext f; simp [hId]
  simpa [himg, hRoots_card] using hScard_le

private noncomputable def allTriples (n k ℓ : ℕ) : Finset (Fin ℓ → Finset (Fin n → Bool)) :=
  by classical exact Fintype.piFinset fun _ : Fin ℓ ↦ goodTriples n k

private noncomputable def disjTriples (n k ℓ : ℕ) : Finset (Fin ℓ → Finset (Fin n → Bool)) :=
  by classical exact (allTriples n k ℓ).filter fun f ↦ Pairwise fun i j ↦ Disjoint (f i) (f j)

private noncomputable def overTriples (n k ℓ : ℕ) : Finset (Fin ℓ → Finset (Fin n → Bool)) := by
  classical
  exact ((allTriples n k ℓ).filter Function.Injective).filter
    fun f ↦ ¬ Pairwise fun i j ↦ Disjoint (f i) (f j)

private lemma factorialMoment_goodTripleCount_eq (n k ℓ : ℕ) (p : unitInterval) :
    factorialMoment (fun ω ↦ (goodTripleCount n k ω : ℝ)) ℓ
        (bernoulliHomMeasure (Fin n → Bool) p) =
      (∑ _f ∈ disjTriples n k ℓ, (p : ℝ) ^ (3 * ℓ)) +
        ∑ f ∈ overTriples n k ℓ, (p : ℝ) ^ (Finset.univ.biUnion f).card := by classical
  let μ := bernoulliHomMeasure (Fin n → Bool) p
  have hfun : (fun ω ↦ (goodTripleCount n k ω : ℝ)) = fun ω ↦ ((∑ T ∈ goodTriples n k,
      (subsetInfectedEvent T).indicator (1 : ((Fin n → Bool) → Bool) → ℕ) ω : ℕ) : ℝ) :=
    funext fun ω ↦ congrArg Nat.cast (goodTripleCount_def n k ω)
  rw [hfun, factorialMoment_sum_indicator_eq_inj μ (goodTriples n k)
    (fun T ↦ subsetInfectedEvent T) (fun _ _ ↦ measurableSet_configEvent _) ℓ]
  let Inj := (allTriples n k ℓ).filter Function.Injective
  have hterm : ∀ f ∈ Inj, μ.real (⋂ j : Fin ℓ, subsetInfectedEvent (f j)) =
      (p : ℝ) ^ (Finset.univ.biUnion f).card := fun f _ ↦ by
    rw [show (⋂ j : Fin ℓ, subsetInfectedEvent (f j)) =
        subsetInfectedEvent (Finset.univ.biUnion f) by
      ext ω; simp only [Set.mem_iInter, mem_subsetInfectedEvent, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      exact ⟨fun h v ⟨j, hv⟩ ↦ h j v hv, fun h j v hv ↦ h v ⟨j, hv⟩⟩,
      bernoulliHomMeasure_real_subsetInfectedEvent]
  have hDisj_eq : Inj.filter (fun f ↦ Pairwise fun i j ↦ Disjoint (f i) (f j)) =
      disjTriples n k ℓ := by
    ext f; simp only [Inj, disjTriples, allTriples, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun ⟨⟨hf, _⟩, hpw⟩ ↦ ⟨hf, hpw⟩, fun ⟨hf, hpw⟩ ↦ ⟨⟨hf, fun i j hij ↦ ?_⟩, hpw⟩⟩
    by_contra hne; have hc3 := card_eq_three_of_mem_goodTriples (hf i)
    have hdisj := hpw hne; dsimp only at hdisj
    rw [← hij, Finset.disjoint_self_iff_empty] at hdisj
    rw [hdisj, Finset.card_empty] at hc3; omega
  rw [show (Fintype.piFinset fun _ : Fin ℓ ↦ goodTriples n k).filter Function.Injective = Inj by
      ext f; simp [Inj, allTriples], Finset.sum_congr rfl hterm,
    ← Finset.sum_filter_add_sum_filter_not Inj
      (fun f ↦ Pairwise fun i j ↦ Disjoint (f i) (f j)), hDisj_eq,
    show Inj.filter (fun f ↦ ¬ Pairwise fun i j ↦ Disjoint (f i) (f j)) =
      overTriples n k ℓ by ext f; simp [Inj, overTriples, allTriples]]
  congr 1; refine Finset.sum_congr rfl fun f hf ↦ ?_
  simp only [disjTriples, allTriples, Finset.mem_filter, Fintype.mem_piFinset] at hf
  rw [Finset.card_biUnion (fun i _ j _ h ↦ hf.2 h),
    Finset.sum_congr rfl fun i _ ↦ card_eq_three_of_mem_goodTriples (hf.1 i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma tendsto_disj_goodTriples {k : ℕ} (hk : 2 ≤ k) {c : ℝ} {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)))
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Tendsto (fun n : ℕ ↦ ∑ _f ∈ disjTriples n k ℓ, (p n : ℝ) ^ (3 * ℓ)) atTop
      (𝓝 ((c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3))) ^ ℓ)) := by classical
  have hmean_tend := tendsto_crit_mean hk hp
  let C₁ : ℝ := 3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k))
  have hAll_card : ∀ n, (allTriples n k ℓ).card = (goodTriples n k).card ^ ℓ := fun n ↦ by
    simp [allTriples, Fintype.card_piFinset]
  have hlow_err : ∀ n : ℕ, 1 ≤ n → ((goodTriples n k).card : ℝ) ^ ℓ -
      (ℓ : ℝ) ^ 2 * ((goodTriples n k).card : ℝ) ^ (ℓ - 1) * (C₁ * (n : ℝ) ^ (3 * k)) ≤
        ((disjTriples n k ℓ).card : ℝ) := by
    intro n hn
    have hdiff_sub : allTriples n k ℓ \ disjTriples n k ℓ ⊆
        ((Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin ℓ))).biUnion fun ij ↦
          if ij.1 ≠ ij.2 then (allTriples n k ℓ).filter fun f ↦ ¬ Disjoint (f ij.1) (f ij.2)
          else ∅ := fun f hf ↦ by
      obtain ⟨hf1, hf2⟩ := Finset.mem_sdiff.mp hf
      have hnpw : ¬ Pairwise fun i j ↦ Disjoint (f i) (f j) := fun h ↦
        hf2 (by simpa [disjTriples] using ⟨hf1, h⟩)
      simp only [Pairwise, not_forall] at hnpw; obtain ⟨i, j, hij, hnd⟩ := hnpw
      exact Finset.mem_biUnion.mpr ⟨(i, j),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by
          simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter]
          exact ⟨hf1, hnd⟩⟩
    have hterm_le : ∀ ij ∈ (Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin ℓ)),
        (if ij.1 ≠ ij.2 then (allTriples n k ℓ).filter fun f ↦ ¬ Disjoint (f ij.1) (f ij.2)
         else ∅).card ≤
          (goodTriples n k).card ^ (ℓ - 1) * (3 * ((3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k))) := by
      rintro ⟨i, j⟩ _; by_cases hij : i = j; · simp [hij]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        let Rest := {m : Fin ℓ // m ≠ i ∧ m ≠ j}
        have hRest_c : Fintype.card Rest = ℓ - 2 := by
          rw [Fintype.card_subtype, show (Finset.univ.filter fun m : Fin ℓ ↦ m ≠ i ∧ m ≠ j) =
              Finset.univ \ {i, j} by ext m; simp [Finset.mem_sdiff],
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hij]
        let Box : Finset ((Σ _ : Finset (Fin n → Bool), Finset (Fin n → Bool)) ×
            (Rest → Finset (Fin n → Bool))) :=
          ((goodTriples n k).sigma fun T₁ ↦ (goodTriples n k).filter fun T₂ ↦ ¬ Disjoint T₁ T₂) ×ˢ
            (Fintype.piFinset fun _ : Rest ↦ goodTriples n k)
        have hℓ2 : 2 ≤ ℓ := by
          simpa [Finset.card_pair hij, Fintype.card_fin] using
            Finset.card_le_univ ({i, j} : Finset (Fin ℓ))
        refine (Finset.card_le_card_of_injOn (t := Box)
            (fun f ↦ ((⟨f i, f j⟩ : Σ _ : Finset (Fin n → Bool), Finset (Fin n → Bool)),
              fun m : Rest ↦ f m.1)) ?_ ?_).trans ?_
        · intro f hf; rw [Finset.mem_coe, Finset.mem_filter] at hf
          have hf_pi := Fintype.mem_piFinset.mp (by simpa [allTriples] using hf.1)
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
            Fintype.mem_piFinset]
          exact ⟨⟨hf_pi i, hf_pi j, hf.2⟩, fun m ↦ hf_pi m.1⟩
        · intro f₁ _ f₂ _ heq
          simp only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq] at heq; funext m
          by_cases hmi : m = i; · exact hmi ▸ heq.1.1
          · by_cases hmj : m = j; · exact hmj ▸ heq.1.2
            · exact congrFun heq.2 ⟨m, hmi, hmj⟩
        · rw [Finset.card_product, Finset.card_sigma, Fintype.card_piFinset, Finset.prod_const,
            Finset.card_univ, hRest_c]
          exact (Nat.mul_le_mul_right _
            ((Finset.sum_le_sum fun T₁ hT₁ ↦ card_goodTriples_inter_nonempty_le hn hT₁).trans_eq
              (by rw [Finset.sum_const, smul_eq_mul]))).trans_eq
            (by rw [mul_right_comm, ← pow_succ', show (ℓ - 2) + 1 = ℓ - 1 by omega])
    have hcard_nat : (allTriples n k ℓ).card ≤ (disjTriples n k ℓ).card + ℓ ^ 2 *
        (goodTriples n k).card ^ (ℓ - 1) * (3 * ((3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k))) := by
      rw [← Finset.card_sdiff_add_card_eq_card (s := disjTriples n k ℓ) (t := allTriples n k ℓ)
        (fun f hf ↦ by simpa [disjTriples] using (Finset.mem_filter.mp hf).1)]
      refine (Nat.add_le_add_right (((Finset.card_le_card hdiff_sub).trans
        Finset.card_biUnion_le).trans ((Finset.sum_le_sum hterm_le).trans_eq (by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]; ring))) _).trans_eq (Nat.add_comm _ _)
    have hcard_real : ((allTriples n k ℓ).card : ℝ) ≤ ((disjTriples n k ℓ).card : ℝ) +
        (ℓ : ℝ) ^ 2 * ((goodTriples n k).card : ℝ) ^ (ℓ - 1) * (C₁ * (n : ℝ) ^ (3 * k)) := by
      dsimp only [C₁]; exact_mod_cast hcard_nat.trans_eq (by ring)
    rw [hAll_card n, Nat.cast_pow] at hcard_real; linarith
  have herr_tend : Tendsto (fun n : ℕ ↦ ((ℓ : ℝ) ^ 2 * ((goodTriples n k).card : ℝ) ^ (ℓ - 1) *
      (C₁ * (n : ℝ) ^ (3 * k))) * (p n : ℝ) ^ (3 * ℓ)) atTop (𝓝 0) := by
    have hnk_p3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 * k) * (p n : ℝ) ^ 3) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ ↦ c ^ 3 * ((2 : ℝ) ^ (-((1 : ℝ) * (n : ℝ))) *
          (n : ℝ) ^ 0)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_two_pow_neg_mul_pow_zero_nat one_pos 0).const_mul (c ^ 3)
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
      have h2inv : (2 : ℝ) ^ (-((1 : ℝ) * (n : ℝ))) = (2 ^ n : ℝ)⁻¹ := by
        rw [one_mul, ← Real.rpow_natCast 2 n, Real.rpow_neg zero_le_two]
      rw [hpn, pow_zero, mul_one, h2inv, ← two_pow_npow_crit_cube n k hn c]; field_simp
    have hprod : Tendsto (fun n : ℕ ↦ (ℓ : ℝ) ^ 2 * C₁ *
        (((goodTriples n k).card : ℝ) * (p n : ℝ) ^ 3) ^ (ℓ - 1) *
        ((n : ℝ) ^ (3 * k) * (p n : ℝ) ^ 3)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((hmean_tend.pow (ℓ - 1)).const_mul ((ℓ : ℝ) ^ 2 * C₁)).mul hnk_p3
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [show 3 * ℓ = 3 * (ℓ - 1) + 3 by omega, pow_add, pow_mul, mul_pow]; ring
  have hmain_tend : Tendsto (fun n : ℕ ↦ ((goodTriples n k).card : ℝ) ^ ℓ * (p n : ℝ) ^ (3 * ℓ))
      atTop (𝓝 ((c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3))) ^ ℓ)) :=
    (hmean_tend.pow ℓ).congr fun n ↦ by rw [mul_pow, ← pow_mul, mul_comm 3 ℓ]
  simp_rw [Finset.sum_const, nsmul_eq_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hmain_tend.sub herr_tend) hmain_tend
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      simpa only [sub_mul] using
        mul_le_mul_of_nonneg_right (hlow_err n hn) (pow_nonneg (p n).2.1 (3 * ℓ)))
    (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast ((Finset.card_le_card fun f hf ↦ by
        simpa [disjTriples] using (Finset.mem_filter.mp hf).1).trans_eq (hAll_card n)))
      (pow_nonneg (p n).2.1 (3 * ℓ)))

private def adjMatrixOf {n ℓ : ℕ} (f : Fin ℓ → Finset (Fin n → Bool)) (u v : Fin ℓ) : Bool :=
  by classical exact decide (u ≠ v ∧ ¬ Disjoint (f u) (f v))

private lemma tendsto_over_goodTriples_fib (k ℓ : ℕ) {c : ℝ} (hc : 0 < c)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)))
    (M : Fin ℓ → Fin ℓ → Bool)
    (hM : (∀ u v, M u v = M v u) ∧ (∀ u, M u u = false) ∧ (∃ u v, M u v = true)) :
    Tendsto (fun n : ℕ ↦
        ∑ f ∈ (overTriples n k ℓ).filter (fun f ↦ adjMatrixOf f = M),
          (p n : ℝ) ^ (Finset.univ.biUnion f).card) atTop (𝓝 0) := by classical
  let H : SimpleGraph (Fin ℓ) :=
    { Adj := fun u v ↦ M u v = true
      symm := ⟨fun u v h ↦ by rw [← hM.1 u v]; exact h⟩
      loopless := ⟨fun u h ↦ by simp [hM.2.1 u] at h⟩ }
  let i : ℕ := (compFinset H).card
  let C_big : ℝ := 3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k))
  have hrhs : Tendsto (fun n : ℕ ↦ C_big ^ ℓ * c ^ (3 * i + 1) *
      ((2 : ℝ) ^ (-((1 / 3 : ℝ) * (n : ℝ))) * (n : ℝ) ^ (3 * k * ℓ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_two_pow_neg_mul_pow_zero_nat
      (by norm_num : (0 : ℝ) < 1 / 3) (3 * k * ℓ)).const_mul (C_big ^ ℓ * c ^ (3 * i + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (p n).2.1 _) ?_
  filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
  have hi_le : i ≤ ℓ := by
    simpa [i, compFinset, Fintype.card_fin] using
      Finset.card_image_le (f := H.connectedComponentMk) (s := Finset.univ)
  have hterm_le : ∀ f ∈ (overTriples n k ℓ).filter (fun f ↦ adjMatrixOf f = M),
      (p n : ℝ) ^ (Finset.univ.biUnion f).card ≤ (p n : ℝ) ^ (3 * i + 1) := fun f hf ↦ by
    rw [Finset.mem_filter] at hf
    simp only [overTriples, allTriples, Finset.mem_filter, Fintype.mem_piFinset] at hf
    have hH_iff : ∀ u v, H.Adj u v ↔ u ≠ v ∧ ¬ Disjoint (f u) (f v) := fun u v ↦ by
      have heq : adjMatrixOf f u v = M u v := congrFun (congrFun hf.2 u) v
      change M u v = true ↔ _; rw [← heq]; simp [adjMatrixOf]
    exact pow_le_pow_of_le_one (p n).2.1 (p n).2.2
      (card_biUnion_ge_of_adjBool (fun u ↦ card_eq_three_of_mem_goodTriples (hf.1.1.1 u))
        hf.1.1.2 H hH_iff hM.2.2).2.2
  have hfib_sub : (overTriples n k ℓ).filter (fun f ↦ adjMatrixOf f = M) ⊆ candSet n k ℓ H := by
    intro f hf; rw [Finset.mem_filter] at hf
    simp only [overTriples, allTriples, Finset.mem_filter, Fintype.mem_piFinset] at hf
    refine mem_candSet_iff.mpr ⟨hf.1.1.1, fun u v hadj ↦ ?_⟩
    have heq : adjMatrixOf f u v = true := (congrFun (congrFun hf.2 u) v).trans hadj
    change decide (u ≠ v ∧ ¬ Disjoint (f u) (f v)) = true at heq
    exact (decide_eq_true_eq.mp heq).2
  have hgood_le : ((goodTriples n k).card : ℝ) ≤ (2 ^ n : ℝ) * (C_big * (n : ℝ) ^ (3 * k)) := by
    have h1 : ((goodTriples n k).card : ℝ) ≤
        (2 ^ n : ℝ) * (((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k)) * (n : ℝ) ^ (3 * k)) := by
      exact_mod_cast (card_goodTriples_le (k := k) hn).trans_eq (by ring)
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity))
    dsimp only [C_big]
    linarith [show (0 : ℝ) ≤ (3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) by positivity]
  have hcard_big : (((overTriples n k ℓ).filter (fun f ↦ adjMatrixOf f = M)).card : ℝ) ≤
      (2 ^ n : ℝ) ^ i * (C_big * (n : ℝ) ^ (3 * k)) ^ ℓ :=
    ((show (((overTriples n k ℓ).filter (fun f ↦ adjMatrixOf f = M)).card : ℝ) ≤
        ((goodTriples n k).card : ℝ) ^ i * (C_big * (n : ℝ) ^ (3 * k)) ^ (ℓ - i) by
      dsimp only [C_big, i]
      exact_mod_cast ((Finset.card_le_card hfib_sub).trans (card_cand_le hn H)).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hgood_le i).trans_eq (mul_pow _ _ i))
      (by positivity))).trans_eq (by rw [mul_assoc, ← pow_add, show i + (ℓ - i) = ℓ by omega])
  have hpow_p : (2 ^ n : ℝ) ^ i * (p n : ℝ) ^ (3 * i + 1) ≤
      c ^ (3 * i + 1) * (2 : ℝ) ^ (-((1 / 3 : ℝ) * (n : ℝ))) := by
    have hcancel : (2 ^ n : ℝ) ^ i * ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ (3 * i) = 1 := by
      rw [pow_mul, ← mul_pow, rpow_neg_third_cube_mul_two_pow, one_pow]
    have hnk_le1 : ((n : ℝ) ^ (-(k : ℝ))) ^ (3 * i + 1) ≤ 1 := pow_le_one₀ (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hrew : (2 ^ n : ℝ) ^ i * (p n : ℝ) ^ (3 * i + 1) =
        c ^ (3 * i + 1) * (2 : ℝ) ^ (-((1 / 3 : ℝ) * (n : ℝ))) *
          ((n : ℝ) ^ (-(k : ℝ))) ^ (3 * i + 1) := by
      rw [hpn, mul_pow, mul_pow, pow_succ ((2 : ℝ) ^ (-(n : ℝ) / 3)) (3 * i)]
      calc _ = c ^ (3 * i + 1) * ((2 ^ n : ℝ) ^ i * ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ (3 * i)) *
            (2 : ℝ) ^ (-(n : ℝ) / 3) * ((n : ℝ) ^ (-(k : ℝ))) ^ (3 * i + 1) := by ring
        _ = _ := by rw [hcancel, mul_one, show -(n : ℝ) / 3 = -((1 / 3 : ℝ) * (n : ℝ)) by ring]
    exact hrew ▸ (mul_le_mul_of_nonneg_left hnk_le1 (by positivity)).trans_eq (mul_one _)
  refine ((Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
  refine (mul_le_mul_of_nonneg_right hcard_big (pow_nonneg (p n).2.1 _)).trans ?_
  rw [mul_pow, show ((n : ℝ) ^ (3 * k)) ^ ℓ = (n : ℝ) ^ (3 * k * ℓ) by rw [← pow_mul],
    mul_assoc, mul_left_comm ((2 ^ n : ℝ) ^ i)]
  exact (mul_le_mul_of_nonneg_left hpow_p (by positivity)).trans_eq (by ring)

private lemma tendsto_factorialMoment_goodTripleCount {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)))
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Tendsto (fun n ↦ factorialMoment (fun ω ↦ (goodTripleCount n k ω : ℝ)) ℓ
        (bernoulliHomMeasure (Fin n → Bool) (p n))) atTop
      (𝓝 ((c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3))) ^ ℓ)) := by classical
  let AdjMat := (Finset.univ : Finset (Fin ℓ → Fin ℓ → Bool)).filter fun M ↦
    (∀ u v, M u v = M v u) ∧ (∀ u, M u u = false) ∧ (∃ u v, M u v = true)
  have hadj_mem : ∀ n, ∀ f ∈ overTriples n k ℓ, adjMatrixOf f ∈ AdjMat := fun n f hf ↦ by
    have hnpw : ¬ Pairwise fun i j ↦ Disjoint (f i) (f j) := (by simpa [overTriples] using hf :
      (f ∈ allTriples n k ℓ ∧ Function.Injective f) ∧ ¬ Pairwise fun i j ↦ Disjoint (f i) (f j)).2
    simp only [Pairwise, not_forall] at hnpw; obtain ⟨u₀, v₀, huv₀, hnd₀⟩ := hnpw
    simp only [AdjMat, Finset.mem_filter, Finset.mem_univ, true_and, adjMatrixOf]
    refine ⟨fun u v ↦ ?_, fun u ↦ by simp, u₀, v₀, decide_eq_true ⟨huv₀, hnd₀⟩⟩
    by_cases h1 : u ≠ v ∧ ¬ Disjoint (f u) (f v)
    · have h2 : v ≠ u ∧ ¬ Disjoint (f v) (f u) := ⟨h1.1.symm, fun h ↦ h1.2 h.symm⟩; simp [h1, h2]
    · have h2 : ¬ (v ≠ u ∧ ¬ Disjoint (f v) (f u)) := fun h ↦ h1 ⟨h.1.symm, fun d ↦ h.2 d.symm⟩
      simp [h1, h2]
  have hOver_tend : Tendsto (fun n : ℕ ↦
      ∑ f ∈ overTriples n k ℓ, (p n : ℝ) ^ (Finset.univ.biUnion f).card) atTop (𝓝 0) := by
    simp_rw [fun n : ℕ ↦ (Finset.sum_fiberwise_of_maps_to (hadj_mem n)
      (fun f ↦ (p n : ℝ) ^ (Finset.univ.biUnion f).card)).symm]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum AdjMat
      fun M hM ↦ tendsto_over_goodTriples_fib k ℓ hc hp M (Finset.mem_filter.mp hM).2
  simpa only [add_zero] using ((tendsto_disj_goodTriples hk hp ℓ hℓ).add hOver_tend).congr
    fun n ↦ (factorialMoment_goodTripleCount_eq n k ℓ (p n)).symm

/-- Repaired Poisson limit law for `goodTripleCount n k` at the critical probability
`p(n) = c * 2 ^ (-n / 3) * n ^ (-k)` (`k ≥ 2`, `c > 0`). -/
theorem lemma_goodTripleCount_poisson_repaired {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) :
    let lam : ℝ≥0 := ⟨c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3)), by positivity⟩
    (∀ j : ℕ, Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Bool) (p n)).real
        {ω | goodTripleCount n k ω = j}) atTop
      (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ)))) ∧
    TendstoInDistribution (fun n ω ↦ goodTripleCount n k ω) atTop id
      (fun n ↦ bernoulliHomMeasure (Fin n → Bool) (p n)) (poissonMeasure lam) := by
  intro lam
  have hS : ∀ n, AEMeasurable (fun ω ↦ goodTripleCount n k ω)
      (bernoulliHomMeasure (Fin n → Bool) (p n)) := fun n ↦
    Measurable.aemeasurable fun s _ ↦ measurableSet_configEvent _
  have hint : ∀ ℓ ≥ 1, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ((goodTripleCount n k ω).descFactorial ℓ : ℝ))
        (bernoulliHomMeasure (Fin n → Bool) (p n)) := fun ℓ _ ↦ Eventually.of_forall fun n ↦ by
    refine (integrable_const (((goodTriples n k).card.descFactorial ℓ : ℝ))).mono'
      (Measurable.aemeasurable fun s _ ↦ measurableSet_configEvent _).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), goodTripleCount_def]
    exact_mod_cast Nat.descFactorial_le ℓ
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℕ)) fun T _ ↦ by
        by_cases h : ω ∈ subsetInfectedEvent T <;> simp [h]).trans_eq (by simp))
  exact rmk_random_graphs_factorial (fun n ↦ bernoulliHomMeasure (Fin n → Bool) (p n))
    (fun n ω ↦ goodTripleCount n k ω) hS hint lam
    (fun ℓ hℓ ↦ tendsto_factorialMoment_goodTripleCount hk hc hp ℓ hℓ)

/-! ### Supercritical, subcritical, and combined repaired `r = 3` theorem -/

private lemma tendsto_two_pow_mul_rpow_neg' {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (c * (n : ℝ)) * (n : ℝ) ^ (-(k : ℝ))) atTop atTop := by
  have hlim_pos : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(c * (n : ℝ))) * (n : ℝ) ^ k)
      atTop (𝓝[>] 0) :=
    tendsto_inf.mpr ⟨tendsto_two_pow_neg_mul_pow_zero_nat hc k, tendsto_principal.mpr
      (eventually_ge_atTop 1 |>.mono fun n hn ↦
        mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (pow_pos (Nat.cast_pos.mpr hn) k))⟩
  refine (tendsto_inv_nhdsGT_zero.comp hlim_pos).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; dsimp only [Function.comp_apply]
  rw [mul_inv, ← Real.rpow_neg zero_le_two, neg_neg,
    ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_neg hn_pos.le]

private lemma tendsto_min_atTop' {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ min (f x) (g x)) l atTop :=
  tendsto_atTop.mpr fun b ↦
    ((tendsto_atTop.mp hf b).and (tendsto_atTop.mp hg b)).mono fun _ h ↦ le_min h.1 h.2

/-- Supercritical limit for $3$-neighbor bootstrap percolation on $Q_{n,k}$:
if $p(n) / (2^{-n/3} n^{-k}) \to \infty$,
  then $\mathbb{P}_{p(n)}(\mathcal{A}_0 \text{ percolates}) \to 1$. -/
theorem percolationProb_three_tendsto_one_of_supercrit {k : ℕ} (hk : 2 ≤ k)
    {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))))
      atTop atTop) :
    Tendsto (fun n ↦ percolationProb n k 3 (p n)) atTop (𝓝 1) := by
  let ω : ℕ → ℝ := fun n ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)))
  have hω_pos : ∀ᶠ n in atTop, 0 < ω n := hp.eventually (eventually_gt_atTop 0)
  let q : ℕ → unitInterval := fun n ↦ ⟨min (1 / 2 : ℝ) (p n : ℝ), le_min (by norm_num) (p n).2.1,
    (min_le_left _ _).trans (by norm_num)⟩
  have hq_def : ∀ n, (q n : ℝ) = min (1 / 2 : ℝ) (p n : ℝ) := fun _ ↦ rfl
  have hqp : ∀ n, q n ≤ p n := fun n ↦ Subtype.coe_le_coe.mp (min_le_right _ _)
  have hne_den : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) ≠ 0 :=
    fun n hn ↦ (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).ne'
  let c_k : ℝ := (12 * ((k.factorial : ℝ) ^ 3))⁻¹
  have hc_k : 0 < c_k := by positivity
  have hcard_ge : ∀ᶠ n : ℕ in atTop,
      c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)) ≤ ((goodTriples n k).card : ℝ) := by
    have hlt : c_k < (6 * ((k.factorial : ℝ) ^ 3))⁻¹ := by
      dsimp only [c_k]; rw [inv_lt_inv₀ (by positivity) (by positivity)]
      linarith [show (0 : ℝ) < (k.factorial : ℝ) ^ 3 by positivity]
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      (tendsto_card_goodTriples_div hk).eventually (Ici_mem_nhds hlt)] with n hn hdiv
    exact (le_div_iff₀ (mul_pos (by positivity) (pow_pos (Nat.cast_pos.mpr hn) _))).mp hdiv
  have hcube_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) * (q n : ℝ) ^ 3)
      atTop atTop := by
    have hleft : Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) * (2 ^ n : ℝ) * (n : ℝ) ^ (3 * k))
        atTop atTop := by
      simpa only [mul_assoc, Function.comp_apply] using
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_atTop₀
          ((tendsto_pow_atTop (by omega : 3 * k ≠ 0)).comp
            tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_min_atTop' hleft ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hp))
    filter_upwards [eventually_ge_atTop 1] with n hn
    rcases le_total (1 / 2 : ℝ) (p n : ℝ) with hmin | hmin
    · rw [hq_def, min_eq_left hmin]; exact (min_le_left _ _).trans_eq (by ring)
    · rw [hq_def, min_eq_right hmin]; refine (min_le_right _ _).trans_eq ?_
      dsimp only [Function.comp_apply]
      rw [← two_pow_npow_crit_cube n k hn (ω n)]; dsimp only [ω]; field_simp [hne_den n hn]
  let μ : ∀ n : ℕ, Measure ((Fin n → Bool) → Bool) :=
    fun n ↦ bernoulliHomMeasure (Fin n → Bool) (q n)
  let X : ∀ n, ((Fin n → Bool) → Bool) → ℕ := fun n ↦ goodTripleCount n k
  have hmean : Tendsto (fun n ↦ ∫ x, (X n x : ℝ) ∂μ n) atTop atTop :=
    tendsto_atTop_mono' atTop (hcard_ge.mono fun n hcard ↦ by
      dsimp only [X, μ]; rw [integral_goodTripleCount]
      exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg (q n).2.1 3)).trans_eq' (by ring))
      (hcube_tend.const_mul_atTop hc_k)
  have hlin_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (q n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_min_atTop'
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2))
      (hp.atTop_mul_atTop₀ (tendsto_two_pow_mul_rpow_neg' (by norm_num : (0 : ℝ) < 2 / 3) k)))
    filter_upwards [eventually_ge_atTop 1] with n hn
    rcases le_total (1 / 2 : ℝ) (p n : ℝ) with hmin | hmin
    · rw [hq_def, min_eq_left hmin]; exact (min_le_left _ _).trans_eq (by ring)
    · rw [hq_def, min_eq_right hmin]; refine (min_le_right _ _).trans_eq ?_
      have h2p : (2 ^ n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 3) = (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) := by
        rw [← Real.rpow_natCast 2 n, ← Real.rpow_add zero_lt_two]; congr 1; ring
      rw [← h2p]; field_simp [hne_den n hn]
  have hsq_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (n : ℝ) ^ k * (q n : ℝ) ^ 2)
      atTop atTop := by
    have hleft : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (2 ^ n : ℝ) * (n : ℝ) ^ k) atTop atTop := by
      simpa only [mul_assoc, Function.comp_apply] using
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_atTop₀
          ((tendsto_pow_atTop (by omega : k ≠ 0)).comp
            tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ (tendsto_min_atTop' hleft
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hp).atTop_mul_atTop₀
        (tendsto_two_pow_mul_rpow_neg' (by norm_num : (0 : ℝ) < 1 / 3) k)))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rcases le_total (1 / 2 : ℝ) (p n : ℝ) with hmin | hmin
    · rw [hq_def, min_eq_left hmin]; exact (min_le_left _ _).trans_eq (by ring)
    · rw [hq_def, min_eq_right hmin]; refine (min_le_right _ _).trans_eq ?_
      dsimp only [Function.comp_apply]
      have h2pow : (2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ 2 =
          (2 : ℝ) ^ ((1 / 3 : ℝ) * (n : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast 2 n,
          ← Real.rpow_add zero_lt_two]; congr 1; ring
      have hnpow : (n : ℝ) ^ k * ((n : ℝ) ^ (-(k : ℝ))) ^ 2 = (n : ℝ) ^ (-(k : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) k,
          ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
      conv_lhs => arg 2; rw [← h2pow, ← hnpow]
      field_simp [hne_den n hn]
  let C₁ : ℝ := 3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k)) / c_k
  let C₂ : ℝ := 9 * (2 * k + 1 : ℝ) / c_k
  have hmean_pos := hmean.eventually (eventually_gt_atTop 0)
  have hbound_tend : Tendsto (fun n : ℕ ↦ (∫ x, (X n x : ℝ) ∂μ n)⁻¹ +
      C₁ / ((2 ^ n : ℝ) * (q n : ℝ)) + C₂ / ((2 ^ n : ℝ) * (n : ℝ) ^ k * (q n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_apply] using ((tendsto_inv_atTop_zero.comp hmean).add
      (tendsto_const_nhds.div_atTop hlin_tend)).add (tendsto_const_nhds.div_atTop hsq_tend)
  have hratio_tend : Tendsto (fun n : ℕ ↦
      Var[fun x ↦ (X n x : ℝ); μ n] / (∫ x, (X n x : ℝ) ∂μ n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
      (Eventually.of_forall fun n ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), hω_pos, hmean_pos, hcard_ge] with
        n hn hωn hm_pos hcard
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hq_pos : 0 < (q n : ℝ) := lt_min (by norm_num) (by
      have hne : 0 < (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) :=
        mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hn_pos _)
      simpa only [ω, div_mul_cancel₀ _ hne.ne'] using mul_pos hωn hne)
    have hm_ge : c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) * (q n : ℝ) ^ 3) ≤
        ∫ x, (X n x : ℝ) ∂μ n := by
      dsimp only [X, μ]; rw [integral_goodTripleCount]
      exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg hq_pos.le 3)).trans_eq' (by ring)
    have hvar_le : Var[fun x ↦ (X n x : ℝ); μ n] ≤ (∫ x, (X n x : ℝ) ∂μ n) +
        (∫ x, (X n x : ℝ) ∂μ n) *
          (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k)) * (q n : ℝ) ^ 2) +
        (∫ x, (X n x : ℝ) ∂μ n) * (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (q n : ℝ)) :=
      (variance_goodTripleCount_le (k := k) hn (q n)).trans_eq
        (by rw [integral_goodTripleCount]; ring)
    have hterm1 : (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k)) *
          (q n : ℝ) ^ 2) / (∫ x, (X n x : ℝ) ∂μ n) ≤ C₁ / ((2 ^ n : ℝ) * (q n : ℝ)) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge).trans_eq
        (by dsimp only [C₁]; field_simp [hc_k.ne', hn_pos.ne', hq_pos.ne'])
    have hterm2 : (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (q n : ℝ)) /
          (∫ x, (X n x : ℝ) ∂μ n) ≤ C₂ / ((2 ^ n : ℝ) * (n : ℝ) ^ k * (q n : ℝ) ^ 2) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge).trans_eq ?_
      dsimp only [C₂]; rw [show (n : ℝ) ^ (3 * k) = (n : ℝ) ^ (2 * k) * (n : ℝ) ^ k by
        rw [← pow_add]; congr 1; omega]; field_simp [hc_k.ne', hn_pos.ne', hq_pos.ne']
    exact ((div_le_div_of_nonneg_right hvar_le (sq_nonneg _)).trans_eq
      (by field_simp [hm_pos.ne'])).trans (add_le_add (add_le_add le_rfl hterm1) hterm2)
  have hzero_tend : Tendsto (fun n : ℕ ↦ (μ n).real {x | X n x = 0}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_tend
      (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg)
      (hmean_pos.mono fun n hm ↦ by
        rw [show ({x | X n x = 0} : Set _) = {x | (X n x : ℝ) = 0} by ext x; simp]
        exact ProbabilityTheory.measureReal_eq_zero_le_variance_div_sq
          (memLp_goodTripleCount n k (q n)) (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hm)
  have hq_perc : Tendsto (fun n ↦ percolationProb n k 3 (q n)) atTop (𝓝 1) := by
    have h1sub : Tendsto (fun n : ℕ ↦ 1 - (μ n).real {x | X n x = 0}) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero_tend
    refine h1sub.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ ?_)
    have hcompl : {x | X n x = 0} = (percolationEvent n k 3)ᶜ := by
      ext ω; exact goodTripleCount_eq_zero_iff_of_char
        (isNeighborPercolating_three_of_ge_two hk hn) ω
    dsimp only; rw [percolationProb_def, hcompl,
      probReal_compl_eq_one_sub (measurableSet_percolationEvent n k 3)]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hq_perc tendsto_const_nhds
    (Eventually.of_forall fun n ↦ percolationProb_mono n k 3 (hqp n))
    (Eventually.of_forall fun n ↦ percolationProb_le_one n k 3 (p n))

/-- Subcritical limit for $3$-neighbor bootstrap percolation on $Q_{n,k}$:
if $p(n) / (2^{-n/3} n^{-k}) \to 0$,
  then $\mathbb{P}_{p(n)}(\mathcal{A}_0 \text{ percolates}) \to 0$. -/
theorem percolationProb_three_tendsto_zero_of_subcrit {k : ℕ} (hk : 2 ≤ k)
    {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ percolationProb n k 3 (p n)) atTop (𝓝 0) := by
  let C_up : ℝ := (3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k)
  let ω : ℕ → ℝ := fun n ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)))
  have hrhs : Tendsto (fun n : ℕ ↦ C_up * (ω n) ^ 3) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 3 ≠ 0), mul_zero] using (hp.pow 3).const_mul C_up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun n ↦ percolationProb_nonneg n k 3 (p n)) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have h1 := percolationProb_three_le_card_mul_cube (isNeighborPercolating_three_of_ge_two hk hn)
    (p n)
  have hcard : ((goodTriples n k).card : ℝ) ≤ (2 ^ n : ℝ) * (C_up * (n : ℝ) ^ (3 * k)) := by
    dsimp only [C_up]; exact_mod_cast card_goodTriples_le (k := k) hn1
  have hne : (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) ≠ 0 := (mul_pos
    (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)).ne'
  have hp_eq : (p n : ℝ) = ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by
    dsimp only [ω]; field_simp [hne]
  refine h1.trans ((mul_le_mul_of_nonneg_right hcard (pow_nonneg (p n).2.1 3)).trans_eq ?_)
  rw [hp_eq, ← two_pow_npow_crit_cube n k hn1 (ω n)]; ring

/-- **Repaired Theorem `\label{thm: r=3}`** (`main.tex:219–231`): complete threshold,
critical-window percolation limit, and Poisson convergence for $3$-neighbor bootstrap percolation
on $Q_{n,k}$ ($k \ge 2$, $c > 0$) with the repaired Poisson mean $c^3 / (6 (k!)^3)$. -/
theorem thm_r_eq_3_repaired {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    (∀ {p : ℕ → unitInterval},
      Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))))
        atTop atTop →
      Tendsto (fun n ↦ percolationProb n k 3 (p n)) atTop (𝓝 1)) ∧
    (∀ {p : ℕ → unitInterval},
      Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))))
        atTop (𝓝 0) →
      Tendsto (fun n ↦ percolationProb n k 3 (p n)) atTop (𝓝 0)) ∧
    (∀ {p : ℕ → unitInterval},
      (∀ᶠ n in atTop,
        (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) →
      Tendsto (fun n ↦ percolationProb n k 3 (p n)) atTop
        (𝓝 (1 - Real.exp (-(c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3))))))) ∧
    (∀ {p : ℕ → unitInterval},
      (∀ᶠ n in atTop,
        (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) →
      let lam : ℝ≥0 := ⟨c ^ 3 / (6 * ((k.factorial : ℝ) ^ 3)), by positivity⟩
      (∀ j : ℕ, Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Bool) (p n)).real
          {ω | goodTripleCount n k ω = j}) atTop
        (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ)))) ∧
      TendstoInDistribution (fun n ω ↦ goodTripleCount n k ω) atTop id
        (fun n ↦ bernoulliHomMeasure (Fin n → Bool) (p n)) (poissonMeasure lam)) :=
  ⟨fun hp ↦ percolationProb_three_tendsto_one_of_supercrit hk hp,
   fun hp ↦ percolationProb_three_tendsto_zero_of_subcrit hk hp,
   fun hp ↦ lemma_percolationProb_three_crit_repaired hk hc hp,
   fun hp ↦ lemma_goodTripleCount_poisson_repaired hk hc hp⟩

/-! ### Formal refutations of the published `v4` statements -/

/-- Formal refutation of the published critical-window percolation probability lemma
(`main.tex:1084–1089`, `arXiv:2412.20982v4`) with `(2 * k).choose k` in the denominator. -/
theorem disproof_lemma_r_eq_3_crit_published :
    ¬ (∀ {k : ℕ}, 2 ≤ k → ∀ {c : ℝ}, 0 < c →
      ∀ {p : ℕ → unitInterval},
        (∀ᶠ n in atTop,
          (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) →
        Tendsto (fun n ↦ percolationProb n k 3 (p n)) atTop
          (𝓝 (1 - Real.exp (-(c ^ 3 /
            (6 * ((2 * k).choose k : ℝ) * ((2 * k).factorial : ℝ) * (k.factorial : ℝ))))))) := by
  intro h; obtain ⟨p, hp⟩ := nonvacuity_crit_seq_three (k := 2) (by omega) zero_lt_one
  have heq := tendsto_nhds_unique
    (lemma_percolationProb_three_crit_repaired (k := 2) (by omega) zero_lt_one hp)
    (h (k := 2) (by omega) (c := 1) zero_lt_one hp)
  have hneg := Real.exp_injective (by linarith :
    Real.exp (-((1 : ℝ) ^ 3 / (6 * (((2 : ℕ).factorial : ℝ) ^ 3)))) =
      Real.exp (-((1 : ℝ) ^ 3 /
        (6 * ((2 * 2).choose 2 : ℝ) * ((2 * 2).factorial : ℝ) * ((2 : ℕ).factorial : ℝ)))))
  exact critThreeMean_ne_published (k := 2) (by omega) zero_lt_one (by linarith)

/-- Formal refutation of the published Poisson convergence lemma (`main.tex:1123–1125`,
`arXiv:2412.20982v4`) with `(2 * k).choose k` in the denominator. -/
theorem disproof_lemma_r_eq_3_poisson_published :
    ¬ (∀ {k : ℕ}, 2 ≤ k → ∀ {c : ℝ} (hc : 0 < c),
      ∀ {p : ℕ → unitInterval},
        (∀ᶠ n in atTop,
          (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) →
        let lam : ℝ≥0 :=
          ⟨c ^ 3 / (6 * ((2 * k).choose k : ℝ) * ((2 * k).factorial : ℝ) * (k.factorial : ℝ)),
            by positivity⟩
        (∀ j : ℕ, Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Bool) (p n)).real
            {ω | goodTripleCount n k ω = j}) atTop
          (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ)))) ∧
        TendstoInDistribution (fun n ω ↦ goodTripleCount n k ω) atTop id
          (fun n ↦ bernoulliHomMeasure (Fin n → Bool) (p n)) (poissonMeasure lam)) := by
  intro h; obtain ⟨p, hp⟩ := nonvacuity_crit_seq_three (k := 2) (by omega) zero_lt_one
  have heq := tendsto_nhds_unique
    ((lemma_goodTripleCount_poisson_repaired (k := 2) (by omega) zero_lt_one hp).1 0)
    ((h (k := 2) (by omega) (c := 1) zero_lt_one hp).1 0)
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at heq
  have hneg := Real.exp_injective heq
  change -((1 : ℝ) ^ 3 / (6 * (((2 : ℕ).factorial : ℝ) ^ 3))) =
    -((1 : ℝ) ^ 3 /
      (6 * ((2 * 2).choose 2 : ℝ) * ((2 * 2).factorial : ℝ) * ((2 : ℕ).factorial : ℝ))) at hneg
  exact critThreeMean_ne_published (k := 2) (by omega) zero_lt_one (by linarith)

/-- Formal refutation of the published Theorem `\label{thm: r=3}` (`main.tex:219–231`,
`arXiv:2412.20982v4`) with `(2 * k).choose k` in the denominator. -/
theorem disproof_thm_r_eq_3_published :
    ¬ (∀ {k : ℕ}, 2 ≤ k → ∀ {c : ℝ} (hc : 0 < c),
      (∀ {p : ℕ → unitInterval},
        Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))))
          atTop atTop →
        Tendsto (fun n ↦ percolationProb n k 3 (p n)) atTop (𝓝 1)) ∧
      (∀ {p : ℕ → unitInterval},
        Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))))
          atTop (𝓝 0) →
        Tendsto (fun n ↦ percolationProb n k 3 (p n)) atTop (𝓝 0)) ∧
      (∀ {p : ℕ → unitInterval},
        (∀ᶠ n in atTop,
          (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) →
        Tendsto (fun n ↦ percolationProb n k 3 (p n)) atTop
          (𝓝 (1 - Real.exp (-(c ^ 3 /
            (6 * ((2 * k).choose k : ℝ) * ((2 * k).factorial : ℝ) * (k.factorial : ℝ))))))) ∧
      (∀ {p : ℕ → unitInterval},
        (∀ᶠ n in atTop,
          (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) →
        let lam : ℝ≥0 :=
          ⟨c ^ 3 / (6 * ((2 * k).choose k : ℝ) * ((2 * k).factorial : ℝ) * (k.factorial : ℝ)),
            by positivity⟩
        (∀ j : ℕ, Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Bool) (p n)).real
            {ω | goodTripleCount n k ω = j}) atTop
          (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ)))) ∧
        TendstoInDistribution (fun n ω ↦ goodTripleCount n k ω) atTop id
          (fun n ↦ bernoulliHomMeasure (Fin n → Bool) (p n)) (poissonMeasure lam))) := by
  intro h
  exact disproof_lemma_r_eq_3_crit_published fun {k} hk {c} hc {p} hp ↦ (h hk hc).2.2.1 hp

end Papers.arxiv_2412_20982
