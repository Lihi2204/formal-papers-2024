module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/


public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2407_16766.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.RelIso.Basic
import TauCeti.Order.Partition.Finpartition

/-!
# 3-Uniform Hypergraph Diagrams and Exceedance-3 Configurations

Formalizes the first part of Section 3 (lines 328--338) of
`anotedef.tex` (`arXiv:2407.16766v1`, 2024-07-23).

## Main declarations

- `Papers.arxiv_2407_16766.sum_stirlingSecond_nine_le_five`,
  `Papers.arxiv_2407_16766.stirlingSecond_nine_six`,
  `Papers.arxiv_2407_16766.probReal_exists_three_exceedance_le_two_le`,
  `Papers.arxiv_2407_16766.tendsto_probReal_exists_three_exceedance_le_two_zero`:
  Stirling counts, bound $18002 [n]_5 n^{-9} \binom{n}{3}$, and vanishing probability for
  exceedance $\le 2$.
- `Papers.arxiv_2407_16766.threeBlockPartitions`, `Papers.arxiv_2407_16766.HasThreeType`,
  `Papers.arxiv_2407_16766.HyperDiagram3`, `Papers.arxiv_2407_16766.HyperDiagram3.Equiv`,
  `Papers.arxiv_2407_16766.HyperConfig3`, `Papers.arxiv_2407_16766.hyperConfig3Setoid`,
  `Papers.arxiv_2407_16766.disjointHyperConfig3Setoid`,
  `Papers.arxiv_2407_16766.card_hyperConfig3Quotient_le`,
  `Papers.arxiv_2407_16766.card_disjointHyperConfig3Quotient_zero`,
  `Papers.arxiv_2407_16766.card_disjointHyperConfig3Quotient_eq_zero_of_lt_six`,
  `Papers.arxiv_2407_16766.card_disjointHyperConfig3Quotient_succ`: 3-uniform diagrams,
  configurations, quotient bound $2646^k 2^{\binom{3k}{3}}$, and disjoint recurrence.

## Source correspondence

Source: `anotedef.tex` (`arXiv:2407.16766v1`), Section 3:
- Lines 328--332: `sum_stirlingSecond_nine_le_five`, `probReal_exists_three_exceedance_le_two_le`,
  `tendsto_probReal_exists_three_exceedance_le_two_zero`.
- Lines 332--338: `stirlingSecond_nine_six`, `threeBlockPartitions`, `HasThreeType`,
  `HyperDiagram3`, `HyperDiagram3.Equiv`, `HyperConfig3`, `hyperConfig3Setoid`,
  `disjointHyperConfig3Setoid`, `card_hyperConfig3Quotient_le`,
  `card_disjointHyperConfig3Quotient_zero`, `card_disjointHyperConfig3Quotient_eq_zero_of_lt_six`,
  `card_disjointHyperConfig3Quotient_succ`.

## Formalization Notes

Boundary discrepancy in Section 3 (`anotedef.tex`,
`arXiv:2407.16766v1`, lines 337--338): the text assumes $n \ge 3k$ suffices for the disjoint
recurrence; at $k = 1$, exceedance $3$ needs $|X \cdot X| = 6$, so $n < 6$ gives $0$ configurations
(`card_disjointHyperConfig3Quotient_eq_zero_of_lt_six`).
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped Nat

/-! ### Stirling evaluations and vanishing probability for exceedance $\le 2$ on 3-sets -/

section ExceedanceLeTwo

/-- Sum $\sum_{i=1}^5 \genfrac{\{}{\}}{0pt}{}{9}{i} = 18002$. -/
theorem sum_stirlingSecond_nine_le_five :
    ∑ i ∈ Finset.Icc 1 5, Nat.stirlingSecond 9 i = 18002 := by decide

/-- Stirling number $\genfrac{\{}{\}}{0pt}{}{9}{6} = 2646$. -/
theorem stirlingSecond_nine_six : Nat.stirlingSecond 9 6 = 2646 := by decide

private def opTableFinpartition {n : ℕ} (op : Fin n → Fin n → Fin n) (X : Finset (Fin n)) :
    Finpartition (X ×ˢ X) where
  parts := (opImage op X).image fun z ↦ (X ×ˢ X).filter fun p ↦ op p.1 p.2 = z
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦ by
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    exact Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
      hne (by rw [← (Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2])
  sup_parts := Finset.ext fun p ↦ by
    simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_filter,
      mem_opImage_iff]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ let ⟨h1, h2⟩ := Finset.mem_product.mp hp
      ⟨op p.1 p.2, ⟨p.1, h1, p.2, h2, rfl⟩, hp, rfl⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨_, hz, hemp⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := (mem_opImage_iff op).mp hz
    have hm : (x, y) ∈ (X ×ˢ X).filter fun p ↦ op p.1 p.2 = op x y :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    rw [hemp] at hm; exact Finset.notMem_empty _ hm

private lemma card_filter_opTableFinpartition_eq_le {n : ℕ} (hn : 5 ≤ n)
    {X : Finset (Fin n)} (hX : X.card = 3) {P : Finpartition (X ×ˢ X)} (hP : #P.parts ≤ 5)
    [DecidablePred fun op : Fin n → Fin n → Fin n ↦ opTableFinpartition op X = P] :
    #{op : Fin n → Fin n → Fin n | opTableFinpartition op X = P} ≤
      n.descFactorial 5 * n ^ (n ^ 2 - 9) := by
  classical
  have hop : ∀ {op : Fin n → Fin n → Fin n}, opTableFinpartition op X = P →
      ∀ {B : Finset (Fin n × Fin n)}, B ∈ P.parts → ∀ {p q : Fin n × Fin n},
        p ∈ B → q ∈ B → op p.1 p.2 = op q.1 q.2 := fun {op} hPeq {B} hB {_ _} hp hq ↦ by
    obtain ⟨_, -, rfl⟩ :=
      Finset.mem_image.mp (hPeq.symm ▸ hB : B ∈ (opTableFinpartition op X).parts)
    exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  let rep (B : P.parts) := (P.nonempty_of_mem_parts B.2).choose
  have hrep (B : P.parts) : rep B ∈ B.1 := (P.nonempty_of_mem_parts B.2).choose_spec
  let enc (op : {op : Fin n → Fin n → Fin n // opTableFinpartition op X = P}) :
      (P.parts ↪ Fin n) × ({q : Fin n × Fin n // q ∉ X ×ˢ X} → Fin n) :=
    (⟨fun B ↦ op.1 (rep B).1 (rep B).2, fun B₁ B₂ hEq ↦ by
      dsimp only at hEq
      obtain ⟨z₁, -, hz₁⟩ :=
        Finset.mem_image.mp (op.2.symm ▸ B₁.2 : B₁.1 ∈ (opTableFinpartition op.1 X).parts)
      obtain ⟨z₂, -, hz₂⟩ :=
        Finset.mem_image.mp (op.2.symm ▸ B₂.2 : B₂.1 ∈ (opTableFinpartition op.1 X).parts)
      have h1 : op.1 (rep B₁).1 (rep B₁).2 = z₁ := by
        have hm := hrep B₁; rw [← hz₁, Finset.mem_filter] at hm; exact hm.2
      have h2 : op.1 (rep B₂).1 (rep B₂).2 = z₂ := by
        have hm := hrep B₂; rw [← hz₂, Finset.mem_filter] at hm; exact hm.2
      exact Subtype.ext (by rw [← hz₁, ← hz₂, ← h1, hEq, h2])⟩, fun q ↦ op.1 q.1.1 q.1.2)
  have henc_inj : Function.Injective enc := fun ⟨op₁, h₁⟩ ⟨op₂, h₂⟩ hEq ↦
    Subtype.ext (funext fun a ↦ funext fun b ↦ by
      by_cases hab : (a, b) ∈ X ×ˢ X
      · have hPart := P.part_mem.mpr hab
        exact (hop h₁ hPart (P.mem_part hab) (hrep ⟨_, hPart⟩)).trans
          ((DFunLike.congr_fun (congrArg Prod.fst hEq) ⟨_, hPart⟩).trans
            (hop h₂ hPart (P.mem_part hab) (hrep ⟨_, hPart⟩)).symm)
      · exact congrFun (congrArg Prod.snd hEq) ⟨(a, b), hab⟩)
  have hdesc : n.descFactorial #P.parts ≤ n.descFactorial 5 := by
    have aux : ∀ b : ℕ, #P.parts ≤ b → b ≤ n → n.descFactorial #P.parts ≤ n.descFactorial b := by
      intro b; induction b with
      | zero => intro h0 _; obtain h0' := Nat.eq_zero_of_le_zero h0; rw [h0']
      | succ b ih =>
        intro hab hbn
        rcases eq_or_lt_of_le hab with hEq | hlt
        · rw [hEq]
        · rw [Nat.descFactorial_succ]
          exact (ih (Nat.le_of_lt_succ hlt) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact aux 5 hP hn
  rw [← Fintype.card_subtype]; refine (Fintype.card_le_of_injective enc henc_inj).trans ?_
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_prod,
    Fintype.card_fin, ← sq, Fintype.card_coe, Finset.card_product, hX]
  exact Nat.mul_le_mul_right _ hdesc

/-- Upper bound $18002 [n]_5 n^{-9} \binom{n}{3}$ on the probability of admitting a 3-element
subset of exceedance at most `2`. -/
theorem probReal_exists_three_exceedance_le_two_le {n : ℕ} (hn : 5 ≤ n) :
    (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = 3 ∧ opExceedance op X ≤ 2} ≤
      18002 * (n.descFactorial 5 : ℝ) / (n : ℝ) ^ 9 * (n.choose 3 : ℝ) := by
  classical
  rw [uniformGroupoidMeasure_real_apply]
  let subs := (Finset.univ : Finset (Fin n)).powersetCard 3
  let partsLe5 (X : Finset (Fin n)) :=
    (Finset.univ : Finset (Finpartition (X ×ˢ X))).filter fun P ↦ #P.parts ≤ 5
  have hparts_card : ∀ {X : Finset (Fin n)}, X.card = 3 → (partsLe5 X).card = 18002 :=
    fun {X} hX ↦ by
      dsimp only [partsLe5]
      rw [Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Finpartition (X ×ˢ X))).filter fun P ↦ #P.parts ≤ 5)
        (t := Finset.Icc 1 5) (f := fun P ↦ #P.parts)
        (fun P hP ↦ Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr
          (P.parts_nonempty
            (Finset.card_pos.mp (by rw [Finset.card_product, hX]; decide)).ne_empty),
          (Finset.mem_filter.mp hP).2⟩), Finset.sum_congr rfl fun i hi ↦ by
        have heq :
            ((Finset.univ : Finset (Finpartition (X ×ˢ X))).filter fun P ↦ #P.parts ≤ 5).filter
              (fun P ↦ #P.parts = i) =
            Finset.univ.filter (fun P : Finpartition (X ×ˢ X) ↦ #P.parts = i) := by
          ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ (Finset.mem_Icc.mp hi).2, h⟩⟩
        rw [heq, Finpartition.card_filter_card_parts_eq, Finset.card_product, hX],
        sum_stirlingSecond_nine_le_five]
  have hsub : Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
        ∃ X : Finset (Fin n), X.card = 3 ∧ opExceedance op X ≤ 2}) ⊆
      subs.biUnion fun X ↦ (partsLe5 X).biUnion fun P ↦
        Finset.univ.filter fun op : Fin n → Fin n → Fin n ↦ opTableFinpartition op X = P := by
    intro op hop
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hop
    obtain ⟨X, hXc, hex⟩ := hop
    have hparts : #(opTableFinpartition op X).parts = (opImage op X).card :=
      Finset.card_image_of_injOn fun z₁ hz₁ _ _ hEq ↦ by
        obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := (mem_opImage_iff op).mp hz₁
        have hp : (x₁, y₁) ∈ (X ×ˢ X).filter fun p ↦ op p.1 p.2 = op x₁ y₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₁, hy₁⟩, rfl⟩
        rw [hEq, Finset.mem_filter] at hp; exact hp.2
    have hPcard : #(opTableFinpartition op X).parts ≤ 5 := by
      rw [hparts]; rw [opExceedance_def, hXc] at hex; omega
    exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXc⟩,
      Finset.mem_biUnion.mpr ⟨opTableFinpartition op X, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hPcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hcard_le : #(Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
        ∃ X : Finset (Fin n), X.card = 3 ∧ opExceedance op X ≤ 2})) ≤
      n.choose 3 * (18002 * (n.descFactorial 5 * n ^ (n ^ 2 - 9))) :=
    (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le).trans <|
        (Finset.sum_le_sum fun X hX ↦ Finset.sum_le_sum fun P hP ↦
          card_filter_opTableFinpartition_eq_le hn (Finset.mem_powersetCard.mp hX).2
            (Finset.mem_filter.mp hP).2).trans_eq <| by
          rw [Finset.sum_congr rfl fun X hX ↦ by
            rw [Finset.sum_const, smul_eq_mul, hparts_card (Finset.mem_powersetCard.mp hX).2],
            Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hpow : (n : ℝ) ^ (n ^ 2) = (n : ℝ) ^ 9 * (n : ℝ) ^ (n ^ 2 - 9) := by
    rw [← pow_add, Nat.add_sub_of_le (by nlinarith : 9 ≤ n ^ 2)]
  calc (#(Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
        ∃ X : Finset (Fin n), X.card = 3 ∧ opExceedance op X ≤ 2})) : ℝ) / ((n ^ (n ^ 2) : ℕ) : ℝ)
      ≤ ((n.choose 3 * (18002 * (n.descFactorial 5 * n ^ (n ^ 2 - 9))) : ℕ) : ℝ) /
          ((n ^ (n ^ 2) : ℕ) : ℝ) := by gcongr
    _ = 18002 * (n.descFactorial 5 : ℝ) / (n : ℝ) ^ 9 * (n.choose 3 : ℝ) := by
        push_cast; rw [hpow]; field_simp [hn0, (pow_ne_zero (n ^ 2 - 9) hn0)]

/-- As $n \to \infty$, the probability that a random groupoid on `Fin n` admits a 3-element
subset of exceedance at most `2` tends to `0`. -/
theorem tendsto_probReal_exists_three_exceedance_le_two_zero :
    Tendsto
      (fun n : ℕ ↦ (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = 3 ∧ opExceedance op X ≤ 2})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_atTop.mpr ⟨5, fun n hn ↦ (probReal_exists_three_exceedance_le_two_le hn).trans ?_⟩)
    (tendsto_const_div_atTop_nhds_zero_nat 18002)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hdesc : (n.descFactorial 5 : ℝ) ≤ (n : ℝ) ^ 5 := mod_cast Nat.descFactorial_le_pow n 5
  have hch : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := mod_cast Nat.choose_le_pow n 3
  calc 18002 * (n.descFactorial 5 : ℝ) / (n : ℝ) ^ 9 * (n.choose 3 : ℝ)
      ≤ 18002 * (n : ℝ) ^ 5 / (n : ℝ) ^ 9 * (n : ℝ) ^ 3 := by gcongr
    _ = 18002 / (n : ℝ) := by field_simp [hn0]

end ExceedanceLeTwo

/-! ### 3-uniform hypergraph diagrams, exceedance-3 types, and configurations -/

section HypergraphDiagrams

private lemma orderIso_fin_eq_refl {m : ℕ} (e : Fin m ≃o Fin m) : e = OrderIso.refl (Fin m) := by
  have hle : ∀ {f : Fin m → Fin m}, StrictMono f → ∀ i : Fin m, i ≤ f i := fun {f} hf ⟨n, hn⟩ ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    change n ≤ (f ⟨n, hn⟩).val; by_contra hlt
    have hfn : (f ⟨n, hn⟩).val < n := Nat.lt_of_not_le hlt
    exact Nat.lt_irrefl _ (lt_of_le_of_lt (ih _ hfn (hfn.trans hn))
      (hf (show (⟨(f ⟨n, hn⟩).val, hfn.trans hn⟩ : Fin m) < ⟨n, hn⟩ from hfn)))
  ext i
  exact le_antisymm
    (by
      have h := hle e.symm.strictMono (e i)
      rw [OrderIso.symm_apply_apply] at h
      exact h)
    (hle e.strictMono i)

/-- Canonical bijection between `Fin 2646` and the 6-block partitions of `Fin 3 × Fin 3`. -/
noncomputable def threeBlockPartitions :
    Fin 2646 ≃ {P : Finpartition (Finset.univ : Finset (Fin 3 × Fin 3)) // #P.parts = 6} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype, Finpartition.card_filter_card_parts_eq, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]; exact stirlingSecond_nine_six)).symm

/-- A 3-element subset `X` of `(A, op)` has exceedance-3 type `t : Fin 2646` if `X.card = 3` and
its Cayley-table equality classes match `threeBlockPartitions t`. -/
def HasThreeType {A : Type*} [LinearOrder A] (op : A → A → A) (X : Finset A)
    (t : Fin 2646) : Prop :=
  ∃ hX : X.card = 3, let iso := X.orderIsoOfFin hX; let P := (threeBlockPartitions t).1
    ∀ p q : Fin 3 × Fin 3,
      op (iso p.1).1 (iso p.2).1 = op (iso q.1).1 (iso q.2).1 ↔ P.part p = P.part q

/-- Unfolding characterization of `HasThreeType`. -/
theorem hasThreeType_iff {A : Type*} [LinearOrder A] (op : A → A → A) (X : Finset A)
    (t : Fin 2646) :
    HasThreeType op X t ↔
      ∃ hX : X.card = 3, let iso := X.orderIsoOfFin hX; let P := (threeBlockPartitions t).1
        ∀ p q : Fin 3 × Fin 3,
          op (iso p.1).1 (iso p.2).1 = op (iso q.1).1 (iso q.2).1 ↔ P.part p = P.part q :=
  Iff.rfl

/-- Any 3-element set realizing one of the 2646 types has exceedance equal to $3$. -/
theorem opExceedance_eq_three_of_hasThreeType {A : Type*} [LinearOrder A]
    {op : A → A → A} {X : Finset A} {t : Fin 2646} (h : HasThreeType op X t) :
    opExceedance op X = 3 := by
  classical
  obtain ⟨hX, hpart⟩ := h; let iso := X.orderIsoOfFin hX; let P := (threeBlockPartitions t).1
  let f : Fin 3 × Fin 3 → A := fun p ↦ op (iso p.1).1 (iso p.2).1
  have him : opImage op X = Finset.univ.image f := by
    ext z; simp only [mem_opImage_iff, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, f]
    exact ⟨fun ⟨x, hx, y, hy, hEq⟩ ↦
      let ⟨a, ha⟩ := iso.surjective ⟨x, hx⟩; let ⟨b, hb⟩ := iso.surjective ⟨y, hy⟩
      ⟨a, b, by rw [ha, hb, hEq]⟩,
      fun ⟨a, b, hEq⟩ ↦ ⟨(iso a).1, (iso a).2, (iso b).1, (iso b).2, hEq⟩⟩
  have hbij : (opImage op X).card = #P.parts := by
    rw [him]; symm
    refine Finset.card_bij (fun B hB ↦ f (P.nonempty_of_mem_parts hB).choose)
      (fun _ _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ _))
      (fun B₁ hB₁ B₂ hB₂ hEq ↦ by
        rw [← P.part_eq_of_mem hB₁ (P.nonempty_of_mem_parts hB₁).choose_spec,
          ← P.part_eq_of_mem hB₂ (P.nonempty_of_mem_parts hB₂).choose_spec, (hpart _ _).mp hEq])
      (fun z hz ↦ by
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
        refine ⟨P.part p, P.part_mem.mpr (Finset.mem_univ p), (hpart _ p).mpr
          (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ p))
            (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ p))).choose_spec)⟩)
  rw [opExceedance_def, hX, hbij, (threeBlockPartitions t).2]; decide

/-- A 3-uniform hypergraph diagram on `V` without isolated vertices and edge labels in `Fin 2646`.
-/
structure HyperDiagram3 (V : Type*) [LinearOrder V] where
  /-- Underlying 3-uniform hypergraph on `V`. -/
  hypergraph : TauCeti.UniformHypergraph 3 V
  /-- Every vertex belongs to at least one hyperedge. -/
  no_isolated : ∀ v : V, ∃ e ∈ hypergraph.edges, v ∈ e
  /-- Hyperedge labelling by the 2646 exceedance-3 types. -/
  label : hypergraph.edges → Fin 2646

namespace HyperDiagram3

/-- Extensionality for `HyperDiagram3`. -/
@[ext] theorem ext {V : Type*} [LinearOrder V] {G₁ G₂ : HyperDiagram3 V}
    (hgraph : G₁.hypergraph = G₂.hypergraph)
    (hlabel : ∀ e h₁ h₂, G₁.label ⟨e, h₁⟩ = G₂.label ⟨e, h₂⟩) : G₁ = G₂ := by
  rcases G₁ with ⟨g₁, _, _⟩; rcases G₂ with ⟨g₂, _, _⟩
  dsimp only at hgraph hlabel; subst hgraph; congr; funext ⟨e, he⟩; exact hlabel e he he

/-- Decidable equality on `HyperDiagram3 V`. -/
noncomputable instance instDecidableEq {V : Type*} [LinearOrder V] :
    DecidableEq (HyperDiagram3 V) := Classical.decEq _

/-- Finiteness instance for `HyperDiagram3 V` when `V` is finite. -/
noncomputable instance instFintype {V : Type*} [LinearOrder V] [Fintype V] :
    Fintype (HyperDiagram3 V) := by
  classical
  exact Fintype.ofEquiv
    (Σ s : {s : Finset (Finset V) // (∀ e ∈ s, e.card = 3) ∧ ∀ v : V, ∃ e ∈ s, v ∈ e},
      (s.1 → Fin 2646))
    ⟨fun p ↦ ⟨⟨p.1.1, p.1.2.1⟩, p.1.2.2, p.2⟩,
     fun G ↦ ⟨⟨G.hypergraph.edges, G.hypergraph.edge_card, G.no_isolated⟩, G.label⟩,
     fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl⟩

/-- Predicate asserting that the hyperedges of `G` are pairwise disjoint. -/
def IsDisjoint {V : Type*} [LinearOrder V] (G : HyperDiagram3 V) : Prop :=
  ∀ e₁ ∈ G.hypergraph.edges, ∀ e₂ ∈ G.hypergraph.edges, e₁ ≠ e₂ → Disjoint e₁ e₂

/-- Equivalence of 3-uniform hypergraph diagrams. -/
@[ext] structure Equiv {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : HyperDiagram3 V₁) (G₂ : HyperDiagram3 V₂) where
  /-- Order isomorphism between the vertex sets. -/
  toOrderIso : V₁ ≃o V₂
  /-- Preservation of hyperedges in both directions. -/
  map_edge_iff : ∀ e : Finset V₁,
    e.image toOrderIso ∈ G₂.hypergraph.edges ↔ e ∈ G₁.hypergraph.edges
  /-- Preservation of hyperedge labels. -/
  map_label : ∀ (e : Finset V₁) (he : e ∈ G₁.hypergraph.edges),
    G₂.label ⟨e.image toOrderIso, (map_edge_iff e).mpr he⟩ = G₁.label ⟨e, he⟩

/-- Reflexivity of `HyperDiagram3.Equiv`. -/
def Equiv.refl {V : Type*} [LinearOrder V] (G : HyperDiagram3 V) : G.Equiv G where
  toOrderIso := OrderIso.refl V
  map_edge_iff e := by simp
  map_label e he := congrArg G.label (Subtype.ext (by simp))

/-- Symmetry of `HyperDiagram3.Equiv`. -/
def Equiv.symm {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : HyperDiagram3 V₁} {G₂ : HyperDiagram3 V₂} (eqv : G₁.Equiv G₂) : G₂.Equiv G₁ where
  toOrderIso := eqv.toOrderIso.symm
  map_edge_iff e := by
    have hc : (e.image eqv.toOrderIso.symm).image eqv.toOrderIso = e := by ext x; simp
    rw [← eqv.map_edge_iff, hc]
  map_label e he := by
    have hc : (e.image eqv.toOrderIso.symm).image eqv.toOrderIso = e := by ext x; simp
    exact (eqv.map_label _ ((eqv.map_edge_iff _).mp (hc.symm ▸ he))).symm.trans
      (congrArg G₂.label (Subtype.ext hc))

/-- Transitivity of `HyperDiagram3.Equiv`. -/
def Equiv.trans {V₁ V₂ V₃ : Type*} [LinearOrder V₁] [LinearOrder V₂] [LinearOrder V₃]
    {G₁ : HyperDiagram3 V₁} {G₂ : HyperDiagram3 V₂} {G₃ : HyperDiagram3 V₃}
    (eqv : G₁.Equiv G₂) (psi : G₂.Equiv G₃) : G₁.Equiv G₃ where
  toOrderIso := eqv.toOrderIso.trans psi.toOrderIso
  map_edge_iff e := by
    have hc : e.image (eqv.toOrderIso.trans psi.toOrderIso) =
        (e.image eqv.toOrderIso).image psi.toOrderIso := by ext x; simp
    rw [hc, psi.map_edge_iff, eqv.map_edge_iff]
  map_label e he := by
    have hc : e.image (eqv.toOrderIso.trans psi.toOrderIso) =
        (e.image eqv.toOrderIso).image psi.toOrderIso := by ext x; simp
    exact (congrArg G₃.label (Subtype.ext hc)).trans
      ((psi.map_label _ ((eqv.map_edge_iff e).mpr he)).trans (eqv.map_label e he))

/-- Equivalent diagrams have the same vertex cardinality. -/
theorem Equiv.card_v_eq {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    [Fintype V₁] [Fintype V₂] {G₁ : HyperDiagram3 V₁} {G₂ : HyperDiagram3 V₂}
    (eqv : G₁.Equiv G₂) : Fintype.card V₁ = Fintype.card V₂ :=
  Fintype.card_congr eqv.toOrderIso.toEquiv

/-- Equivalent diagrams have the same number of hyperedges. -/
theorem Equiv.card_edges_eq {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : HyperDiagram3 V₁} {G₂ : HyperDiagram3 V₂} (eqv : G₁.Equiv G₂) :
    G₁.hypergraph.edges.card = G₂.hypergraph.edges.card :=
  Finset.card_bij (fun e _ ↦ e.image eqv.toOrderIso) (fun e he ↦ (eqv.map_edge_iff e).mpr he)
    (fun _ _ _ _ hEq ↦ Finset.image_injective eqv.toOrderIso.injective hEq)
    (fun e' he' ↦
      ⟨e'.image eqv.toOrderIso.symm, (eqv.symm.map_edge_iff e').mpr he', by ext x; simp⟩)

private theorem Equiv.isDisjoint_of_equiv {W₁ W₂ : Type*} [LinearOrder W₁] [LinearOrder W₂]
    {H₁ : HyperDiagram3 W₁} {H₂ : HyperDiagram3 W₂}
    (f : H₁.Equiv H₂) (h : H₂.IsDisjoint) : H₁.IsDisjoint := fun e₁ h₁ e₂ h₂ hne ↦
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Finset.disjoint_left.mp
    (h _ ((f.map_edge_iff e₁).mpr h₁) _ ((f.map_edge_iff e₂).mpr h₂)
      fun hE ↦ hne (Finset.image_injective f.toOrderIso.injective hE))
    (Finset.mem_image_of_mem _ hx₁) (Finset.mem_image_of_mem _ hx₂)

/-- Disjointness of hyperedges is invariant under diagram equivalence. -/
theorem Equiv.isDisjoint_iff {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : HyperDiagram3 V₁} {G₂ : HyperDiagram3 V₂} (eqv : G₁.Equiv G₂) :
    G₁.IsDisjoint ↔ G₂.IsDisjoint :=
  ⟨Equiv.isDisjoint_of_equiv eqv.symm, Equiv.isDisjoint_of_equiv eqv⟩

private noncomputable def toFinDiagram {V : Type*} [LinearOrder V] [Fintype V] {m : ℕ}
    (h : Fintype.card V = m) (G : HyperDiagram3 V) : HyperDiagram3 (Fin m) :=
  let e := (Fintype.orderIsoFinOfCardEq V h).symm
  { hypergraph :=
      { edges := G.hypergraph.edges.image (Finset.image e)
        edge_card := fun _ hf ↦ by
          obtain ⟨f, hfG, rfl⟩ := Finset.mem_image.mp hf
          rw [Finset.card_image_of_injective _ e.injective, G.hypergraph.edge_card f hfG] }
    no_isolated := fun v ↦ let ⟨f, hfG, hv⟩ := G.no_isolated (e.symm v)
      ⟨f.image e, Finset.mem_image_of_mem _ hfG, by simpa using Finset.mem_image_of_mem e hv⟩
    label := fun f ↦ G.label ⟨f.1.image e.symm, by
      obtain ⟨g, hgG, hge⟩ := Finset.mem_image.mp f.2
      have him : f.1.image e.symm = g := by rw [← hge]; ext x; simp [e]
      rwa [him]⟩ }

private noncomputable def equivToFinDiagram {V : Type*} [LinearOrder V] [Fintype V] {m : ℕ}
    (h : Fintype.card V = m) (G : HyperDiagram3 V) : G.Equiv (G.toFinDiagram h) :=
  let e := (Fintype.orderIsoFinOfCardEq V h).symm
  { toOrderIso := e
    map_edge_iff := fun _ ↦ ⟨fun h ↦ let ⟨_, hg, hEq⟩ := Finset.mem_image.mp h
      Finset.image_injective e.injective hEq ▸ hg, Finset.mem_image_of_mem _⟩
    map_label := fun _ _ ↦ congrArg G.label (Subtype.ext (by dsimp only; ext x; simp [e])) }

/-- Any equivalence between `HyperDiagram3` on `Fin m` forces equality. -/
theorem Equiv.eq_of_fin {m : ℕ} {G₁ G₂ : HyperDiagram3 (Fin m)} (eqv : G₁.Equiv G₂) : G₁ = G₂ := by
  have hid := orderIso_fin_eq_refl eqv.toOrderIso
  refine HyperDiagram3.ext (TauCeti.UniformHypergraph.ext (Finset.ext fun e ↦ ?_)) fun e h₁ _ ↦ ?_
  · simpa [hid] using (eqv.map_edge_iff e).symm
  · exact (eqv.map_label e h₁).symm.trans (congrArg G₂.label (Subtype.ext (by simp [hid])))

private lemma toFinDiagram_eq_iff {V₁ V₂ : Type*} [LinearOrder V₁] [Fintype V₁]
    [LinearOrder V₂] [Fintype V₂] {m : ℕ} (h₁ : Fintype.card V₁ = m)
    (h₂ : Fintype.card V₂ = m) (G₁ : HyperDiagram3 V₁) (G₂ : HyperDiagram3 V₂) :
    G₁.toFinDiagram h₁ = G₂.toFinDiagram h₂ ↔ Nonempty (G₁.Equiv G₂) :=
  ⟨fun h ↦ ⟨((G₁.equivToFinDiagram h₁).trans (h ▸ .refl _)).trans (G₂.equivToFinDiagram h₂).symm⟩,
   fun ⟨psi⟩ ↦ (((G₁.equivToFinDiagram h₁).symm.trans psi).trans
     (G₂.equivToFinDiagram h₂)).eq_of_fin⟩

end HyperDiagram3

/-- A realizable $k$-configuration of 3-element subsets of exceedance 3 on `Fin n`. -/
structure HyperConfig3 (k n : ℕ) where
  /-- Underlying 3-uniform hypergraph on `Fin n`. -/
  hypergraph : TauCeti.UniformHypergraph 3 (Fin n)
  /-- Exact number of hyperedges $k$. -/
  card_edges : hypergraph.edges.card = k
  /-- Assignment of one of the 2646 exceedance-3 types to each hyperedge. -/
  label : hypergraph.edges → Fin 2646
  /-- Existence of a groupoid operation on `Fin n` realizing all assigned types. -/
  realizable : ∃ op : Fin n → Fin n → Fin n,
    ∀ e (he : e ∈ hypergraph.edges), HasThreeType op e (label ⟨e, he⟩)

namespace HyperConfig3

/-- Extensionality for `HyperConfig3`. -/
@[ext] theorem ext {k n : ℕ} {C₁ C₂ : HyperConfig3 k n}
    (hgraph : C₁.hypergraph = C₂.hypergraph)
    (hlabel : ∀ e h₁ h₂, C₁.label ⟨e, h₁⟩ = C₂.label ⟨e, h₂⟩) : C₁ = C₂ := by
  rcases C₁ with ⟨g₁, _, _, _⟩; rcases C₂ with ⟨g₂, _, _, _⟩
  dsimp only at hgraph hlabel; subst hgraph; congr; funext ⟨e, he⟩; exact hlabel e he he

/-- Decidable equality on `HyperConfig3 k n`. -/
noncomputable instance instDecidableEq {k n : ℕ} : DecidableEq (HyperConfig3 k n) :=
  Classical.decEq _

/-- Finiteness instance on `HyperConfig3 k n`. -/
noncomputable instance instFintype {k n : ℕ} : Fintype (HyperConfig3 k n) := by
  classical
  exact Fintype.ofEquiv
    {p : Σ s : {s : Finset (Finset (Fin n)) // ∀ e ∈ s, e.card = 3}, (s.1 → Fin 2646) //
      p.1.1.card = k ∧
        ∃ op : Fin n → Fin n → Fin n, ∀ e (he : e ∈ p.1.1), HasThreeType op e (p.2 ⟨e, he⟩)}
    ⟨fun p ↦ ⟨⟨p.1.1.1, p.1.1.2⟩, p.2.1, p.1.2, p.2.2⟩,
     fun C ↦ ⟨⟨⟨C.hypergraph.edges, C.hypergraph.edge_card⟩, C.label⟩, C.card_edges, C.realizable⟩,
     fun ⟨⟨⟨_, _⟩, _⟩, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _, _, _⟩ ↦ rfl⟩

/-- Underlying vertex set $\bigcup C$ of a 3-hypergraph configuration `C`. -/
def support {k n : ℕ} (C : HyperConfig3 k n) : Finset (Fin n) := C.hypergraph.edges.biUnion id

/-- Number of vertices $\gamma(C) = |\bigcup C|$ of a configuration `C`. -/
def gamma {k n : ℕ} (C : HyperConfig3 k n) : ℕ := C.support.card

/-- A 3-hypergraph configuration is *disjoint* if any two distinct hyperedges are disjoint. -/
def IsDisjoint {k n : ℕ} (C : HyperConfig3 k n) : Prop :=
  ∀ e₁ ∈ C.hypergraph.edges, ∀ e₂ ∈ C.hypergraph.edges, e₁ ≠ e₂ → Disjoint e₁ e₂

/-- Decidability of `HyperConfig3.IsDisjoint`. -/
instance instDecidablePredIsDisjoint {k n : ℕ} : DecidablePred (IsDisjoint (k := k) (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ e₁ ∈ _, ∀ e₂ ∈ _, _))

/-- Membership characterization for `HyperConfig3.support`. -/
@[simp, grind =] theorem mem_support_iff {k n : ℕ} {C : HyperConfig3 k n} {x : Fin n} :
    x ∈ C.support ↔ ∃ e ∈ C.hypergraph.edges, x ∈ e := by simp [support]

/-- Lifting a hyperedge from `C.support` back to `Fin n` recovers the original edge. -/
theorem image_preimage_support {k n : ℕ} (C : HyperConfig3 k n) {e : Finset (Fin n)}
    (he : e ∈ C.hypergraph.edges) :
    (e.preimage (Subtype.val : ↥C.support → Fin n) Subtype.val_injective.injOn).image Subtype.val =
      e := by
  ext x; simp only [Finset.mem_image, Finset.mem_preimage, Subtype.exists]
  exact ⟨fun ⟨_, _, hy, rfl⟩ ↦ hy, fun hx ↦ ⟨x, mem_support_iff.mpr ⟨e, he, hx⟩, hx, rfl⟩⟩

/-- The 3-uniform hypergraph diagram $\mathrm{Diagr}(C)$ associated to a configuration `C`. -/
noncomputable def diagram {k n : ℕ} (C : HyperConfig3 k n) : HyperDiagram3 ↥C.support where
  hypergraph :=
    { edges := C.hypergraph.edges.image
        (fun e ↦ e.preimage (Subtype.val : ↥C.support → Fin n) Subtype.val_injective.injOn)
      edge_card := fun _ he' ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
        rw [← Finset.card_image_of_injective _ Subtype.val_injective,
          image_preimage_support C he, C.hypergraph.edge_card e he] }
  no_isolated v := let ⟨e, he, hv⟩ := mem_support_iff.mp v.2
    ⟨e.preimage Subtype.val Subtype.val_injective.injOn, Finset.mem_image_of_mem _ he,
      Finset.mem_preimage.mpr hv⟩
  label e' := C.label ⟨e'.1.image Subtype.val, by
    obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp e'.2
    rwa [← hEq, image_preimage_support C he]⟩

/-- The diagram of a $k$-configuration has $k$ hyperedges. -/
theorem diagram_card_edges {k n : ℕ} (C : HyperConfig3 k n) :
    C.diagram.hypergraph.edges.card = k := by
  change (C.hypergraph.edges.image _).card = k
  rw [Finset.card_image_of_injOn, C.card_edges]
  intro e₁ h₁ e₂ h₂ hEq; dsimp only at hEq
  rw [← image_preimage_support C h₁, ← image_preimage_support C h₂, hEq]

/-- A configuration is disjoint iff its diagram is disjoint. -/
theorem diagram_isDisjoint_iff {k n : ℕ} (C : HyperConfig3 k n) :
    C.diagram.IsDisjoint ↔ C.IsDisjoint := by
  constructor
  · intro h e₁ he₁ e₂ he₂ hne
    have hne' : e₁.preimage (Subtype.val : ↥C.support → Fin n) Subtype.val_injective.injOn ≠
        e₂.preimage Subtype.val Subtype.val_injective.injOn := fun hEq ↦
      hne ((image_preimage_support C he₁).symm.trans (hEq ▸ image_preimage_support C he₂))
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Finset.disjoint_left.mp
      (h _ (Finset.mem_image_of_mem _ he₁) _ (Finset.mem_image_of_mem _ he₂) hne')
      (Finset.mem_preimage.mpr (show (⟨x, mem_support_iff.mpr ⟨e₁, he₁, hx₁⟩⟩ : ↥C.support).1 ∈ e₁
        from hx₁))
      (Finset.mem_preimage.mpr (show (⟨x, mem_support_iff.mpr ⟨e₁, he₁, hx₁⟩⟩ : ↥C.support).1 ∈ e₂
        from hx₂))
  · intro h e₁' he₁' e₂' he₂' hne'
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₁'
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he₂'
    exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Finset.disjoint_left.mp
      (h e₁ he₁ e₂ he₂ fun hEq ↦ hne' (by rw [hEq]))
      (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂)

/-- Any $k$-configuration has at most $3k$ vertices: $\gamma(C) \le 3k$. -/
theorem gamma_le_three_mul {k n : ℕ} (C : HyperConfig3 k n) : C.gamma ≤ 3 * k :=
  Finset.card_biUnion_le.trans_eq <| by
    simp only [id_eq]; rw [Finset.sum_congr rfl fun e he ↦ C.hypergraph.edge_card e he,
      Finset.sum_const, C.card_edges, smul_eq_mul, mul_comm]

/-- A disjoint $k$-configuration has exactly $3k$ vertices: $\gamma(C) = 3k$. -/
theorem IsDisjoint.gamma_eq {k n : ℕ} {C : HyperConfig3 k n} (h : C.IsDisjoint) :
    C.gamma = 3 * k := by
  calc C.gamma = ∑ e ∈ C.hypergraph.edges, (id e).card :=
      Finset.card_biUnion fun e₁ h₁ e₂ h₂ hne ↦ h e₁ h₁ e₂ h₂ hne
    _ = 3 * k := by
      simp only [id_eq]; rw [Finset.sum_congr rfl fun e he ↦ C.hypergraph.edge_card e he,
        Finset.sum_const, C.card_edges, smul_eq_mul, mul_comm]

end HyperConfig3

/-- Equivalence relation on $k$-configurations induced by diagram equivalence. -/
def hyperConfig3Setoid (k n : ℕ) : Setoid (HyperConfig3 k n) where
  r C₁ C₂ := Nonempty (C₁.diagram.Equiv C₂.diagram)
  iseqv := ⟨fun C ↦ ⟨.refl C.diagram⟩, fun ⟨eqv⟩ ↦ ⟨eqv.symm⟩, fun ⟨eqv⟩ ⟨psi⟩ ↦ ⟨eqv.trans psi⟩⟩

/-- Equivalence relation on disjoint $k$-configurations induced by diagram equivalence. -/
def disjointHyperConfig3Setoid (k n : ℕ) : Setoid {C : HyperConfig3 k n // C.IsDisjoint} where
  r C₁ C₂ := Nonempty (C₁.1.diagram.Equiv C₂.1.diagram)
  iseqv := ⟨fun C ↦ ⟨.refl C.1.diagram⟩, fun ⟨eqv⟩ ↦ ⟨eqv.symm⟩, fun ⟨eqv⟩ ⟨psi⟩ ↦ ⟨eqv.trans psi⟩⟩

/-- Decidability of `hyperConfig3Setoid`. -/
noncomputable instance instDecidableRelHyperConfig3Setoid {k n : ℕ} :
    DecidableRel (hyperConfig3Setoid k n).r := Classical.decRel _

/-- Decidability of `disjointHyperConfig3Setoid`. -/
noncomputable instance instDecidableRelDisjointHyperConfig3Setoid {k n : ℕ} :
    DecidableRel (disjointHyperConfig3Setoid k n).r := Classical.decRel _

private noncomputable def encFinDiagram {k v : ℕ} (hv : v ≤ 3 * k)
    (G : HyperDiagram3 (Fin v)) (hk : G.hypergraph.edges.card = k) :
    ↥(((Finset.univ : Finset (Fin (3 * k))).powersetCard 3).powerset) × (Fin k → Fin 2646) :=
  (⟨G.hypergraph.edges.image (Finset.image (Fin.castLEOrderEmb hv)),
    Finset.mem_powerset.mpr fun _ he ↦ by
      obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_image_of_injective _ (Fin.castLEOrderEmb hv).injective,
          G.hypergraph.edge_card e heG]⟩⟩,
   fun i ↦ G.label ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hk])).symm i))

private lemma encFinDiagram_inj {k v₁ v₂ : ℕ} (h1 : v₁ ≤ 3 * k) (h2 : v₂ ≤ 3 * k)
    (G₁ : HyperDiagram3 (Fin v₁)) (G₂ : HyperDiagram3 (Fin v₂))
    (hk₁ : G₁.hypergraph.edges.card = k) (hk₂ : G₂.hypergraph.edges.card = k)
    (hEq : encFinDiagram h1 G₁ hk₁ = encFinDiagram h2 G₂ hk₂) :
    v₁ = v₂ ∧ Nonempty (G₁.Equiv G₂) := by
  have hcard : ∀ {v : ℕ} (hv : v ≤ 3 * k) (G : HyperDiagram3 (Fin v))
      (hk : G.hypergraph.edges.card = k), ((encFinDiagram hv G hk).1.1.biUnion id).card = v :=
    fun {v} hv G _ ↦ by
      have hbi : (G.hypergraph.edges.image (Finset.image (Fin.castLEOrderEmb hv))).biUnion id =
          Finset.univ.image (Fin.castLEOrderEmb hv) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
        exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hx⟩ ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp hx; ⟨a, ha⟩,
          fun ⟨a, ha⟩ ↦ let ⟨e, he, hae⟩ := G.no_isolated a
            ⟨_, ⟨e, he, rfl⟩, Finset.mem_image.mpr ⟨a, hae, ha⟩⟩⟩
      dsimp only [encFinDiagram]
      rw [hbi, Finset.card_image_of_injective _ (Fin.castLEOrderEmb _).injective,
        Finset.card_univ, Fintype.card_fin]
  have hv : v₁ = v₂ := (hcard h1 G₁ hk₁).symm.trans
    ((congrArg (fun p : _ × _ ↦ (p.1.1.biUnion id).card) hEq).trans (hcard h2 G₂ hk₂))
  refine ⟨hv, ?_⟩; subst hv
  rcases G₁ with ⟨⟨E₁, hc₁⟩, hni₁, l₁⟩; rcases G₂ with ⟨⟨E₂, hc₂⟩, hni₂, l₂⟩
  have hedges : E₁ = E₂ := Finset.ext fun e ↦ by
    have h1_eq := congrArg (fun p : _ × _ ↦ p.1.1) hEq
    dsimp only [encFinDiagram] at h1_eq
    have hmem : e.image (Fin.castLEOrderEmb h1) ∈ E₁.image (Finset.image (Fin.castLEOrderEmb h1)) ↔
        e.image (Fin.castLEOrderEmb h1) ∈ E₂.image (Finset.image (Fin.castLEOrderEmb h1)) := by
      rw [h1_eq]
    simp only [Finset.mem_image] at hmem
    exact ⟨fun h₁ ↦ let ⟨_, h₂, hE⟩ := hmem.mp ⟨e, h₁, rfl⟩
        Finset.image_injective (Fin.castLEOrderEmb _).injective hE ▸ h₂,
      fun h₂ ↦ let ⟨_, h₁, hE⟩ := hmem.mpr ⟨e, h₂, rfl⟩
        Finset.image_injective (Fin.castLEOrderEmb _).injective hE ▸ h₁⟩
  subst hedges
  suffices G_eq : (⟨⟨E₁, hc₁⟩, hni₁, l₁⟩ : HyperDiagram3 (Fin v₁)) = ⟨⟨E₁, hc₂⟩, hni₂, l₂⟩ from
    G_eq ▸ ⟨.refl _⟩
  refine HyperDiagram3.ext rfl fun e h₁ _ ↦ ?_
  have hlbl := congrArg Prod.snd hEq; dsimp only [encFinDiagram] at hlbl
  let eqv := Fintype.equivFinOfCardEq (show Fintype.card E₁ = k by rw [Fintype.card_coe, hk₁])
  have hval := congrFun hlbl (eqv ⟨e, h₁⟩)
  change l₁ (eqv.symm (eqv ⟨e, h₁⟩)) = l₂ (eqv.symm (eqv ⟨e, h₁⟩)) at hval
  simpa only [eqv, Equiv.symm_apply_apply] using hval

/-- Upper bound $|\mathcal{C}_{k,n}^3 / {\sim}| \le 2646^k 2^{\binom{3k}{3}}$ on 3-hypergraph
configuration equivalence classes. -/
theorem card_hyperConfig3Quotient_le (k n : ℕ) :
    Fintype.card (Quotient (hyperConfig3Setoid k n)) ≤ 2646 ^ k * 2 ^ ((3 * k).choose 3) := by
  classical
  let Target :=
    ↥(((Finset.univ : Finset (Fin (3 * k))).powersetCard 3).powerset) × (Fin k → Fin 2646)
  let encC (C : HyperConfig3 k n) : Target :=
    encFinDiagram C.gamma_le_three_mul (C.diagram.toFinDiagram (Fintype.card_coe _))
      (((C.diagram.equivToFinDiagram _).card_edges_eq.symm).trans C.diagram_card_edges)
  have hwd : ∀ C₁ C₂ : HyperConfig3 k n, hyperConfig3Setoid k n C₁ C₂ → encC C₁ = encC C₂ := by
    have helper : ∀ {v₁ v₂ : ℕ} (h1 : v₁ ≤ 3 * k) (h2 : v₂ ≤ 3 * k)
        (G₁ : HyperDiagram3 (Fin v₁)) (G₂ : HyperDiagram3 (Fin v₂))
        (hk₁ : G₁.hypergraph.edges.card = k) (hk₂ : G₂.hypergraph.edges.card = k),
        v₁ = v₂ → Nonempty (G₁.Equiv G₂) →
        encFinDiagram h1 G₁ hk₁ = encFinDiagram h2 G₂ hk₂ := by
      rintro v₁ _ h1 h2 G₁ G₂ hk₁ hk₂ rfl ⟨eqv⟩; obtain rfl := eqv.eq_of_fin; rfl
    exact fun C₁ C₂ ⟨eqv⟩ ↦ helper _ _ _ _ _ _
      (by simpa only [HyperConfig3.gamma, Fintype.card_coe] using eqv.card_v_eq)
      ⟨((C₁.diagram.equivToFinDiagram _).symm.trans eqv).trans (C₂.diagram.equivToFinDiagram _)⟩
  have hinj : Function.Injective (Quotient.lift encC hwd) := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ hq ↦ Quotient.sound <| by
      obtain ⟨_, ⟨eqv⟩⟩ := encFinDiagram_inj _ _ _ _ _ _ hq
      exact ⟨((C₁.diagram.equivToFinDiagram _).trans eqv).trans
        (C₂.diagram.equivToFinDiagram _).symm⟩) hq
  calc Fintype.card (Quotient (hyperConfig3Setoid k n)) ≤ Fintype.card Target :=
      Fintype.card_le_of_injective _ hinj
    _ = 2646 ^ k * 2 ^ ((3 * k).choose 3) := by
        rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powerset, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, mul_comm]

private def triplePartCount : ℕ → ℕ
  | 0 => 1 | k + 1 => ((3 * k + 2) * (3 * k + 1) / 2) * triplePartCount k

private lemma parts_restrict_erase_of_eq {V : Type*} [DecidableEq V] {s A : Finset V}
    {P : Finpartition s} (hA : A ∈ P.parts) :
    (P.restrict (Finset.sdiff_subset (s := s) (t := A))).parts = P.parts.erase A := by
  ext B; simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image,
    Finset.bot_eq_empty]
  refine ⟨?_, fun ⟨hBA, hB⟩ ↦ ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.mpr fun x hx ↦
    Finset.mem_sdiff.mpr ⟨P.le hB hx, Finset.disjoint_left.mp (P.disjoint hB hA hBA) hx⟩⟩⟩
  rintro ⟨hBne, D, hD, rfl⟩
  rcases eq_or_ne D A with rfl | hDA
  · exact absurd (by simp) hBne
  · change D ∩ (s \ A) ≠ A ∧ D ∩ (s \ A) ∈ P.parts
    have hDA_eq : D ∩ (s \ A) = D := Finset.inter_eq_left.mpr fun x hx ↦
      Finset.mem_sdiff.mpr ⟨P.le hD hx, Finset.disjoint_left.mp (P.disjoint hD hA hDA) hx⟩
    rw [hDA_eq]
    exact ⟨hDA, hD⟩

private lemma card_triplePartition_eq {V : Type*} [DecidableEq V] :
    ∀ (k : ℕ) (s : Finset V), s.card = 3 * k →
      Fintype.card {P : Finpartition s // ∀ B ∈ P.parts, B.card = 3} = triplePartCount k
  | 0, s, hs => by
    obtain rfl := Finset.card_eq_zero.mp (by simpa using hs)
    have : Unique (Finpartition (∅ : Finset V)) := Finset.bot_eq_empty ▸ inferInstance
    rw [Fintype.card_congr (⟨fun _ ↦ (), fun _ ↦ ⟨⊥, fun _ hB ↦ by simp at hB⟩,
      fun P ↦ Subtype.ext (Subsingleton.elim ⊥ P.1), fun _ ↦ rfl⟩ :
      {P : Finpartition (∅ : Finset V) // ∀ B ∈ P.parts, B.card = 3} ≃ Unit),
      Fintype.card_unit, triplePartCount]
  | k + 1, s, hs => by
    classical
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    let T := (s.erase v₀).powersetCard 2
    let TP (u : Finset V) := {P : Finpartition u // ∀ B ∈ P.parts, B.card = 3}
    let eSplit : TP s ≃ Σ S : ↥T, {P : TP s // (P.1.part v₀).erase v₀ = S.1} :=
      ⟨fun P ↦ ⟨⟨_, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase v₀ (P.1.le (P.1.part_mem.mpr hv₀)),
          by rw [Finset.card_erase_of_mem (P.1.mem_part hv₀), P.2 _ (P.1.part_mem.mpr hv₀)]⟩⟩,
        ⟨P, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl,
        fun ⟨⟨_, _⟩, ⟨_, hP⟩⟩ ↦ by dsimp only at hP; subst hP; rfl⟩
    have hfib : ∀ S : ↥T, Fintype.card {P : TP s // (P.1.part v₀).erase v₀ = S.1} =
        triplePartCount k := fun S ↦ by
      have hS := Finset.mem_powersetCard.mp S.2
      have hv₀_not : v₀ ∉ S.1 := fun h ↦ (Finset.mem_erase.mp (hS.1 h)).1 rfl
      have hsub : insert v₀ S.1 ⊆ s :=
        Finset.insert_subset_iff.mpr ⟨hv₀, hS.1.trans (Finset.erase_subset v₀ s)⟩
      have hcard_ins : (insert v₀ S.1).card = 3 := by
        rw [Finset.card_insert_of_notMem hv₀_not, hS.2]
      let eFib : {P : TP s // (P.1.part v₀).erase v₀ = S.1} ≃ TP (s \ insert v₀ S.1) :=
        { toFun := fun P ↦
            have hPv : P.1.1.part v₀ = insert v₀ S.1 := by
              rw [← Finset.insert_erase (P.1.1.mem_part hv₀), P.2]
            ⟨P.1.1.restrict Finset.sdiff_subset, fun B hB ↦ P.1.2 B (Finset.mem_of_mem_erase
              (parts_restrict_erase_of_eq (hPv ▸ P.1.1.part_mem.mpr hv₀) ▸ hB))⟩
          invFun := fun Q ↦
            let P₀ := Q.1.extend (Finset.insert_ne_empty v₀ S.1) Finset.sdiff_disjoint
              (Finset.sdiff_union_of_subset hsub)
            ⟨⟨P₀, fun B hB ↦ by
              rw [Finpartition.extend_parts, Finset.mem_insert] at hB
              exact hB.elim (fun hEq ↦ hEq ▸ hcard_ins) (Q.2 B)⟩, by
              rw [Finpartition.part_eq_of_mem P₀
                (by rw [Finpartition.extend_parts]; exact Finset.mem_insert_self _ _)
                (Finset.mem_insert_self v₀ S.1), Finset.erase_insert hv₀_not]⟩
          left_inv := fun ⟨⟨P, _⟩, hPv⟩ ↦ Subtype.ext <| Subtype.ext <| Finpartition.ext <| by
            have hPv_mem : insert v₀ S.1 ∈ P.parts :=
              (by rw [← Finset.insert_erase (P.mem_part hv₀), hPv] : P.part v₀ = _) ▸
                P.part_mem.mpr hv₀
            rw [Finpartition.extend_parts, parts_restrict_erase_of_eq hPv_mem,
              Finset.insert_erase hPv_mem]
          right_inv := fun Q ↦ Subtype.ext <| Finpartition.restrict_extend Q.1
            (Finset.insert_ne_empty v₀ S.1) Finset.sdiff_disjoint
            (Finset.sdiff_union_of_subset hsub) Finset.sdiff_subset }
      rw [Fintype.card_congr eFib]
      exact card_triplePartition_eq k _
        (by rw [Finset.card_sdiff_of_subset hsub, hs, hcard_ins]; omega)
    have hTcard : Fintype.card ↥T = (3 * k + 2) * (3 * k + 1) / 2 := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem hv₀, hs,
        Nat.choose_two_right, show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
        show 3 * k + 2 - 1 = 3 * k + 1 by omega]
    rw [Fintype.card_congr eSplit, Fintype.card_sigma]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hTcard, triplePartCount]

private lemma card_disjointHyperDiagram3_fin (k : ℕ) :
    Nat.card {G : HyperDiagram3 (Fin (3 * k)) // G.IsDisjoint ∧ G.hypergraph.edges.card = k} =
      2646 ^ k * triplePartCount k := by
  classical
  let TP := {P : Finpartition (Finset.univ : Finset (Fin (3 * k))) // ∀ B ∈ P.parts, B.card = 3}
  have hPcard : ∀ P : TP, #P.1.parts = k := fun P ↦ by
    have hsum := P.1.sum_card_parts
    rw [Finset.sum_congr rfl fun B hB ↦ P.2 B hB, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at hsum; omega
  let e : {G : HyperDiagram3 (Fin (3 * k)) // G.IsDisjoint ∧ G.hypergraph.edges.card = k} ≃
      Σ P : TP, (P.1.parts → Fin 2646) :=
    { toFun := fun ⟨G, hdisj, _⟩ ↦
        ⟨⟨{ parts := G.hypergraph.edges
            supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦
              hdisj _ h₁ _ h₂ hne
            sup_parts := Finset.ext fun v ↦ by
              simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]; exact G.no_isolated v
            bot_notMem := fun h ↦ by have hc := G.hypergraph.edge_card ⊥ h; simp at hc },
          G.hypergraph.edge_card⟩, G.label⟩
      invFun := fun ⟨P, lbl⟩ ↦
        ⟨⟨⟨P.1.parts, P.2⟩, fun v ↦ P.1.exists_mem (Finset.mem_univ v), lbl⟩,
          fun _ h₁ _ h₂ hne ↦ P.1.disjoint h₁ h₂ hne, hPcard P⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hTP : Nat.card TP = triplePartCount k := by
    rw [Nat.card_eq_fintype_card]
    convert card_triplePartition_eq k (Finset.univ : Finset (Fin (3 * k)))
      (by rw [Finset.card_univ, Fintype.card_fin])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_congr rfl fun P _ ↦ by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hPcard P],
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card (α := TP), hTP,
    mul_comm]

private noncomputable def buildDisjointConfig {k n : ℕ} (h6 : k = 0 ∨ 6 ≤ n) (hn : 3 * k ≤ n)
    (G : {G : HyperDiagram3 (Fin (3 * k)) // G.IsDisjoint ∧ G.hypergraph.edges.card = k}) :
    {C : HyperConfig3 k n // C.IsDisjoint} := by
  let ι : Fin (3 * k) ↪o Fin n := Fin.castLEOrderEmb hn
  let edges := G.1.hypergraph.edges.image (Finset.image ι)
  have hedge_card : ∀ e ∈ edges, e.card = 3 := fun _ he ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ ι.injective, G.1.hypergraph.edge_card f hf]
  have hdisj : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun _ he₁ _ he₂ hne ↦ by
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp he₂
    refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, ha₂, hEq⟩ := Finset.mem_image.mp hx₂
    exact Finset.disjoint_left.mp (G.2.1 f₁ hf₁ f₂ hf₂ fun h ↦ hne (congrArg _ h)) ha₁
      (ι.injective hEq.symm ▸ ha₂)
  let lbl : edges → Fin 2646 := fun e ↦
    G.1.label ⟨(Finset.mem_image.mp e.2).choose, (Finset.mem_image.mp e.2).choose_spec.1⟩
  have hreal : ∃ op : Fin n → Fin n → Fin n,
      ∀ e (he : e ∈ edges), HasThreeType op e (lbl ⟨e, he⟩) := by
    classical
    rcases h6 with rfl | hn6
    · exact ⟨fun a _ ↦ a, fun _ he ↦ by
        obtain ⟨f, hf, _⟩ := Finset.mem_image.mp he
        have hc := G.1.hypergraph.edge_card f hf
        have h0 : f.card ≤ 0 := by simpa using Finset.card_le_univ f
        omega⟩
    · let valOf (e : edges) (p : Fin 3 × Fin 3) : Fin n :=
        let P := (threeBlockPartitions (lbl e)).1
        Fin.castLE hn6 ((Fintype.equivFinOfCardEq (show Fintype.card P.parts = 6 by
          rw [Fintype.card_coe, (threeBlockPartitions (lbl e)).2]))
          ⟨P.part p, P.part_mem.mpr (Finset.mem_univ p)⟩)
      have hval_eq : ∀ {e₁ e₂ : edges} (_ : e₁ = e₂) {a b : Fin n}
          (ha₁ : a ∈ e₁.1) (hb₁ : b ∈ e₁.1) (ha₂ : a ∈ e₂.1) (hb₂ : b ∈ e₂.1),
          valOf e₁ ((e₁.1.orderIsoOfFin (hedge_card e₁.1 e₁.2)).symm ⟨a, ha₁⟩,
              (e₁.1.orderIsoOfFin (hedge_card e₁.1 e₁.2)).symm ⟨b, hb₁⟩) =
            valOf e₂ ((e₂.1.orderIsoOfFin (hedge_card e₂.1 e₂.2)).symm ⟨a, ha₂⟩,
              (e₂.1.orderIsoOfFin (hedge_card e₂.1 e₂.2)).symm ⟨b, hb₂⟩) := by
        rintro e₁ _ rfl _ _ _ _ _ _; rfl
      let op (a b : Fin n) : Fin n :=
        if h : ∃ e ∈ edges, a ∈ e ∧ b ∈ e then
          let e : edges := ⟨h.choose, h.choose_spec.1⟩
          let iso := e.1.orderIsoOfFin (hedge_card e.1 e.2)
          valOf e (iso.symm ⟨a, h.choose_spec.2.1⟩, iso.symm ⟨b, h.choose_spec.2.2⟩)
        else ⟨0, by omega⟩
      refine ⟨op, fun e he ↦ ⟨hedge_card e he, fun p q ↦ ?_⟩⟩
      let iso := e.orderIsoOfFin (hedge_card e he)
      have hop_at : ∀ r : Fin 3 × Fin 3, op (iso r.1).1 (iso r.2).1 = valOf ⟨e, he⟩ r := fun r ↦ by
        have hp : ∃ e' ∈ edges, (iso r.1).1 ∈ e' ∧ (iso r.2).1 ∈ e' :=
          ⟨e, he, (iso r.1).2, (iso r.2).2⟩
        dsimp only [op]; simp only [hp, ↓reduceDIte]
        have he_eq : (⟨hp.choose, hp.choose_spec.1⟩ : edges) = ⟨e, he⟩ := Subtype.ext <| by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj _ hp.choose_spec.1 _ he hne)
            hp.choose_spec.2.1 (iso r.1).2
        rw [hval_eq he_eq _ _ (iso r.1).2 (iso r.2).2]
        simp only [iso, Subtype.eta, OrderIso.symm_apply_apply]
      rw [hop_at p, hop_at q]
      let P := (threeBlockPartitions (lbl ⟨e, he⟩)).1
      let eqv := Fintype.equivFinOfCardEq (show Fintype.card P.parts = 6 by
        rw [Fintype.card_coe, (threeBlockPartitions (lbl ⟨e, he⟩)).2])
      exact ⟨fun hEq ↦ congrArg Subtype.val (eqv.injective (Fin.castLE_injective hn6 hEq)),
        fun hEq ↦ by dsimp only [valOf]; congr 2; exact Subtype.ext hEq⟩
  exact ⟨⟨⟨edges, hedge_card⟩,
    by rw [Finset.card_image_of_injective _ (Finset.image_injective ι.injective), G.2.2],
    lbl, hreal⟩, hdisj⟩

private lemma buildDisjointConfig_equiv {k n : ℕ} (h6 : k = 0 ∨ 6 ≤ n) (hn : 3 * k ≤ n)
    (G : {G : HyperDiagram3 (Fin (3 * k)) // G.IsDisjoint ∧ G.hypergraph.edges.card = k}) :
    Nonempty ((buildDisjointConfig h6 hn G).1.diagram.Equiv G.1) := by
  let C := (buildDisjointConfig h6 hn G).1
  let ι : Fin (3 * k) ↪o Fin n := Fin.castLEOrderEmb hn
  have hmemSup : ∀ a : Fin (3 * k), ι a ∈ C.support := fun a ↦
    let ⟨f, hf, ha⟩ := G.1.no_isolated a
    HyperConfig3.mem_support_iff.mpr ⟨f.image ι, Finset.mem_image_of_mem _ hf,
      Finset.mem_image_of_mem ι ha⟩
  have hsupImg : ∀ x : ↥C.support, x.1 ∈ Finset.univ.image ι := fun x ↦ by
    obtain ⟨_, he, hx⟩ := HyperConfig3.mem_support_iff.mp x.2
    obtain ⟨_, _, h1⟩ := Finset.mem_image.mp he
    obtain ⟨a, _, h2⟩ := Finset.mem_image.mp (h1 ▸ hx)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h2⟩
  let toSup : Fin (3 * k) ≃o ↥C.support :=
    { toFun := fun a ↦ ⟨ι a, hmemSup a⟩
      invFun := fun x ↦ (Finset.mem_image.mp (hsupImg x)).choose
      left_inv := fun a ↦ ι.injective
        (Finset.mem_image.mp (hsupImg ⟨ι a, hmemSup a⟩)).choose_spec.2
      right_inv := fun x ↦ Subtype.ext (Finset.mem_image.mp (hsupImg x)).choose_spec.2
      map_rel_iff' := fun {_ _} ↦ ι.le_iff_le }
  have himg_eq : ∀ f : Finset (Fin (3 * k)),
      @Finset.image _ _ LinearOrder.toDecidableEq toSup f =
        (f.image ι).preimage Subtype.val Subtype.val_injective.injOn := fun f ↦ by
    ext ⟨x, _⟩; simp only [Finset.mem_image, Finset.mem_preimage]
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, congrArg Subtype.val hEq⟩,
      fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, Subtype.ext hEq⟩⟩
  have himg_val : ∀ f : Finset (Fin (3 * k)),
      (@Finset.image _ _ LinearOrder.toDecidableEq toSup f).image Subtype.val = f.image ι :=
    fun f ↦ by ext x; simp [toSup]
  refine ⟨HyperDiagram3.Equiv.symm { toOrderIso := toSup, map_edge_iff := ?_, map_label := ?_ }⟩
  · intro f; refine ⟨fun hf ↦ ?_, fun hf ↦ by
      rw [himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hf)⟩
    obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hf
    have he_eq : e = f.image ι := by rw [← HyperConfig3.image_preimage_support C he, hEq, himg_val]
    obtain ⟨_, hg, hge⟩ := Finset.mem_image.mp (he_eq ▸ he)
    rwa [← Finset.image_injective ι.injective hge]
  · intro f hf
    change C.label ⟨(@Finset.image _ _ LinearOrder.toDecidableEq toSup f).image Subtype.val, _⟩ =
      G.1.label ⟨f, hf⟩
    have hmemE : f.image ι ∈ G.1.hypergraph.edges.image (Finset.image ι) :=
      Finset.mem_image_of_mem _ hf
    have hfeq := Finset.image_injective ι.injective (Finset.mem_image.mp hmemE).choose_spec.2
    have hsub : (⟨(@Finset.image _ _ LinearOrder.toDecidableEq toSup f).image Subtype.val,
        by rw [himg_val]; exact hmemE⟩ : C.hypergraph.edges) = ⟨f.image ι, hmemE⟩ :=
      Subtype.ext (himg_val f)
    exact (congrArg C.label hsub).trans (congrArg G.1.label (Subtype.ext hfeq))

private lemma card_disjointHyperConfig3Quotient_eq_triplePart {k n : ℕ} (h6 : k = 0 ∨ 6 ≤ n)
    (hn : 3 * k ≤ n) :
    Fintype.card (Quotient (disjointHyperConfig3Setoid k n)) = 2646 ^ k * triplePartCount k := by
  classical
  let toDiag (C : {C : HyperConfig3 k n // C.IsDisjoint}) :
      {G : HyperDiagram3 (Fin (3 * k)) // G.IsDisjoint ∧ G.hypergraph.edges.card = k} :=
    have hcard : Fintype.card ↥C.1.support = 3 * k := by rw [Fintype.card_coe]; exact C.2.gamma_eq
    ⟨C.1.diagram.toFinDiagram hcard,
      (C.1.diagram.equivToFinDiagram hcard).isDisjoint_iff.mp (C.1.diagram_isDisjoint_iff.mpr C.2),
      ((C.1.diagram.equivToFinDiagram hcard).card_edges_eq.symm).trans C.1.diagram_card_edges⟩
  let e : Quotient (disjointHyperConfig3Setoid k n) ≃
      {G : HyperDiagram3 (Fin (3 * k)) // G.IsDisjoint ∧ G.hypergraph.edges.card = k} :=
    { toFun := Quotient.lift toDiag (fun _ _ ⟨eqv⟩ ↦ Subtype.ext
        ((HyperDiagram3.toFinDiagram_eq_iff _ _ _ _).mpr ⟨eqv⟩))
      invFun := fun G ↦ Quotient.mk (disjointHyperConfig3Setoid k n) (buildDisjointConfig h6 hn G)
      left_inv := fun q ↦ Quotient.inductionOn q fun C ↦ Quotient.sound (by
        obtain ⟨eqv⟩ := buildDisjointConfig_equiv h6 hn (toDiag C)
        exact ⟨eqv.trans (C.1.diagram.equivToFinDiagram _).symm⟩)
      right_inv := fun G ↦ Subtype.ext (by
        obtain ⟨eqv⟩ := buildDisjointConfig_equiv h6 hn G
        exact (((buildDisjointConfig h6 hn G).1.diagram.equivToFinDiagram _).symm.trans
          eqv).eq_of_fin) }
  rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, card_disjointHyperDiagram3_fin]

/-- At $k = 0$, there is a unique disjoint 3-hypergraph configuration class for every $n$. -/
theorem card_disjointHyperConfig3Quotient_zero (n : ℕ) :
    Fintype.card (Quotient (disjointHyperConfig3Setoid 0 n)) = 1 := by
  rw [card_disjointHyperConfig3Quotient_eq_triplePart (Or.inl rfl) (Nat.zero_le n)]; rfl

/-- **Boundary erratum witness (`1 ≤ k`, `n < 6`)**: exceedance $3$ on a 3-set requires
$|X \cdot X| = 6$ distinct values in `Fin n`, giving $0$ configurations for `1 ≤ k`, `n < 6`. -/
theorem card_disjointHyperConfig3Quotient_eq_zero_of_lt_six {k n : ℕ} (hk : 1 ≤ k) (hn : n < 6) :
    Fintype.card (Quotient (disjointHyperConfig3Setoid k n)) = 0 := by
  rw [Fintype.card_eq_zero_iff]; refine ⟨fun q ↦ Quotient.inductionOn q fun C ↦ ?_⟩
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < C.1.hypergraph.edges.card by
    rw [C.1.card_edges]; omega)
  obtain ⟨op, hop⟩ := C.1.realizable
  have hex := opExceedance_eq_three_of_hasThreeType (hop e he)
  rw [opExceedance_def, C.1.hypergraph.edge_card e he] at hex
  have hle : (opImage op e).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (opImage op e)
  omega

/-- When `n < 3 * k`, there are $0$ disjoint configuration equivalence classes. -/
theorem card_disjointHyperConfig3Quotient_eq_zero_of_lt {k n : ℕ} (hn : n < 3 * k) :
    Fintype.card (Quotient (disjointHyperConfig3Setoid k n)) = 0 := by
  rw [Fintype.card_eq_zero_iff]; refine ⟨fun q ↦ Quotient.inductionOn q fun C ↦ ?_⟩
  have hcard := C.2.gamma_eq
  have hle : C.1.support.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ C.1.support
  rw [HyperConfig3.gamma] at hcard; omega

/-- Recurrence for disjoint 3-hypergraph configuration classes: for `1 ≤ k`, `6 ≤ n`, and
`3 * k ≤ n`,
$|\mathcal{D}_{k,n}^3 / {\sim}| = 2646 \frac{(3k - 1)(3k - 2)}{2} |\mathcal{D}_{k-1,n}^3 / {\sim}|$.
-/
theorem card_disjointHyperConfig3Quotient_succ {k n : ℕ} (hk : 1 ≤ k) (hn6 : 6 ≤ n)
    (hn : 3 * k ≤ n) :
    Fintype.card (Quotient (disjointHyperConfig3Setoid k n)) =
      2646 * ((3 * k - 1) * (3 * k - 2) / 2) *
        Fintype.card (Quotient (disjointHyperConfig3Setoid (k - 1) n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_one_sub_one, card_disjointHyperConfig3Quotient_eq_triplePart (Or.inr hn6) hn,
    card_disjointHyperConfig3Quotient_eq_triplePart (Or.inr hn6) (by omega), triplePartCount,
    pow_succ', show 3 * (m + 1) - 1 = 3 * m + 2 by omega,
    show 3 * (m + 1) - 2 = 3 * m + 1 by omega]
  ring

/-- Recurrence for disjoint 3-hypergraph configuration classes when `2 ≤ k` and `3 * k ≤ n`. -/
theorem card_disjointHyperConfig3Quotient_succ_of_two_le {k n : ℕ} (hk : 2 ≤ k) (hn : 3 * k ≤ n) :
    Fintype.card (Quotient (disjointHyperConfig3Setoid k n)) =
      2646 * ((3 * k - 1) * (3 * k - 2) / 2) *
        Fintype.card (Quotient (disjointHyperConfig3Setoid (k - 1) n)) :=
  card_disjointHyperConfig3Quotient_succ (by omega) (by omega) hn

end HypergraphDiagrams

end Papers.arxiv_2407_16766
