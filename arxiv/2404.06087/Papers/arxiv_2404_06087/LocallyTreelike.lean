module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2404_06087.LeviTree

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Local Treelikeness of Erdős–Rényi Hypergraphs (Lemma 4.2)

This module proves **Lemma 4.2** (`main.tex:424-450`) from the rooted cycle witness
decomposition in `LeviTree.lean`:

- `er_prob_not_treelike_le`: for `2 ≤ q ≤ n`, `4 ≤ n`, and `p * (n - 1).choose (q - 1) ≤ λ`,
  the probability that a fixed vertex `v` fails to have a treelike `l`-neighbourhood in
  `G^q_{ER}(n, p)` is at most `3 (l + 2)^3 (2 q (λ + 1) + 2)^(2l + 2) / (n - 2)`.
- `prob_not_locallyTreelike_le_div`: finite-`PMF` Markov bound for `IsLocallyTreelike`.
- `lemma_4_4_er_locally_treelike`: for fixed `q ≥ 2` and `λ > 0`, there exists `ε > 0` such that
  for `l(n) ≤ ε log n` and `p(n) * (n - 1).choose (q - 1) ≤ λ`, `G^q_{ER}(n, p(n))` is
  `(l(n), δ)`-locally treelike with probability converging to `1` as `n → ∞` for every `δ > 0`.
-/

open Filter Topology TauCeti Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2404_06087

public section

/-! ### Exact `QEdge` containment counts and product-Bernoulli probabilities -/

private lemma card_qEdges_containing_subset {n q : ℕ} (A : Finset (Fin n)) (hAq : A.card ≤ q) :
    (Finset.univ.filter (fun e : QEdge n q ↦ A ⊆ e.1)).card = (n - A.card).choose (q - A.card) := by
  classical
  let comp : Finset (Fin n) := Finset.univ \ A
  have hcomp_card : comp.card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  have hbij :
      (Finset.univ.filter (fun e : QEdge n q ↦ A ⊆ e.1)).card =
        (comp.powersetCard (q - A.card)).card := by
    refine Finset.card_bij (fun e _ ↦ e.1 \ A) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_)
      (fun s hs ↦ ?_)
    · have hAe : A ⊆ e.1 := (Finset.mem_filter.mp he).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · have hx' := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx'.2⟩
      · rw [Finset.card_sdiff_of_subset hAe, e.2]
    · have h1 : A ⊆ e₁.1 := (Finset.mem_filter.mp he₁).2
      have h2 : A ⊆ e₂.1 := (Finset.mem_filter.mp he₂).2
      apply Subtype.ext
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h]
    · rw [Finset.mem_powersetCard] at hs
      have hdisj : Disjoint s A := by
        rw [Finset.disjoint_left]
        intro x hxs hxA
        exact (Finset.mem_sdiff.mp (hs.1 hxs)).2 hxA
      have hcard : (s ∪ A).card = q := by
        rw [Finset.card_union_of_disjoint hdisj, hs.2, Nat.sub_add_cancel hAq]
      refine ⟨⟨s ∪ A, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩,
        ?_⟩
      exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, hcomp_card]

private lemma card_qEdges_containing_pair {n q : ℕ} (hq : 2 ≤ q) {u w : Fin n} (huw : u ≠ w) :
    (Finset.univ.filter (fun e : QEdge n q ↦ u ∈ e.1 ∧ w ∈ e.1)).card =
      (n - 2).choose (q - 2) := by
  classical
  have hA : ({u, w} : Finset (Fin n)).card = 2 := Finset.card_pair huw
  have heq : Finset.univ.filter (fun e : QEdge n q ↦ u ∈ e.1 ∧ w ∈ e.1) =
      Finset.univ.filter (fun e : QEdge n q ↦ ({u, w} : Finset (Fin n)) ⊆ e.1) := by
    ext e; simp [Finset.insert_subset_iff]
  rw [heq, card_qEdges_containing_subset _ (by rw [hA]; exact hq), hA]

private lemma card_qEdges_containing_triple {n q : ℕ} {u w x : Fin n}
    (huw : u ≠ w) (hux : u ≠ x) (hwx : w ≠ x) :
    (Finset.univ.filter (fun e : QEdge n q ↦ u ∈ e.1 ∧ w ∈ e.1 ∧ x ∈ e.1)).card =
      if 3 ≤ q then (n - 3).choose (q - 3) else 0 := by
  classical
  have hA : ({u, w, x} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huw, hux]), Finset.card_pair hwx]
  have heq : Finset.univ.filter (fun e : QEdge n q ↦ u ∈ e.1 ∧ w ∈ e.1 ∧ x ∈ e.1) =
      Finset.univ.filter (fun e : QEdge n q ↦ ({u, w, x} : Finset (Fin n)) ⊆ e.1) := by
    ext e; simp [Finset.insert_subset_iff]
  rw [heq]
  split_ifs with hq3
  · rw [card_qEdges_containing_subset _ (by rw [hA]; exact hq3), hA]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ hsub
    have hle := Finset.card_le_card hsub
    rw [hA, e.2] at hle
    omega

private lemma prob_all_qEdges_present {n q t : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (E : Fin t → QEdge n q) (hE : Function.Injective E) :
    ((pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)).toOuterMeasure
      {x | ∀ i : Fin t, x (E i) = true}).toReal = (p : ℝ) ^ t := by
  classical
  let S : Finset (QEdge n q) := Finset.univ.image E
  have hScard : S.card = t := by
    rw [Finset.card_image_of_injective _ hE, Finset.card_univ, Fintype.card_fin]
  have hset : {x : QEdge n q → Bool | ∀ i : Fin t, x (E i) = true} =
      {x : QEdge n q → Bool | ∀ e ∈ S, x e = true} := by
    ext x
    simp only [Set.mem_ofPred_eq, S, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h e ⟨i, hi⟩ ↦ hi ▸ h i, fun h i ↦ h (E i) ⟨i, rfl⟩⟩
  rw [hset, toOuterMeasure_toReal_eq_sum_ite]
  let eSplit : (QEdge n q → Bool) ≃ ({e : QEdge n q // e ∈ S} → Bool) ×
      ({e : QEdge n q // e ∉ S} → Bool) :=
    { toFun := fun x ↦ (fun a ↦ x a.1, fun b ↦ x b.1)
      invFun := fun f e ↦ if he : e ∈ S then f.1 ⟨e, he⟩ else f.2 ⟨e, he⟩
      left_inv := fun x ↦ by ext e; by_cases he : e ∈ S <;> simp [he]
      right_inv := fun ⟨f₁, f₂⟩ ↦ by ext ⟨e, he⟩ <;> simp [he] }
  have hpi_factor : ∀ x : QEdge n q → Bool,
      ((pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)) x).toReal =
        (∏ e ∈ S, (bernoulliPMF p hp (x e)).toReal) *
        (∏ e ∈ Sᶜ, (bernoulliPMF p hp (x e)).toReal) := by
    intro x
    rw [pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_prod_compl S]
  simp_rw [hpi_factor]
  have hsum :
      ∑ x : QEdge n q → Bool,
        (∏ e ∈ S, (bernoulliPMF p hp (x e)).toReal) *
          (∏ e ∈ Sᶜ, (bernoulliPMF p hp (x e)).toReal) *
          (if x ∈ {x | ∀ e ∈ S, x e = true} then (1 : ℝ) else 0) =
      (∏ _e ∈ S, (p : ℝ)) *
        ∑ g : {e : QEdge n q // e ∉ S} → Bool,
          ∏ b : {e : QEdge n q // e ∉ S}, (bernoulliPMF p hp (g b)).toReal := by
    rw [Fintype.sum_equiv eSplit _ (fun fg ↦
      (if ∀ a : {e : QEdge n q // e ∈ S}, fg.1 a = true then (∏ _e ∈ S, (p : ℝ)) else 0) *
        ∏ b : {e : QEdge n q // e ∉ S}, (bernoulliPMF p hp (fg.2 b)).toReal) (fun x ↦ by
      have hprod_compl : ∏ e ∈ Sᶜ, (bernoulliPMF p hp (x e)).toReal =
          ∏ b : {e : QEdge n q // e ∉ S}, (bernoulliPMF p hp (x b.1)).toReal := by
        rw [← Finset.prod_coe_sort Sᶜ]
        refine Finset.prod_bij (fun a _ ↦ ⟨a.1, Finset.mem_compl.mp a.2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {e : QEdge n q // e ∉ S} ↦ z.1) h))
          (fun b _ ↦ ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      by_cases hx : ∀ e ∈ S, x e = true
      · have hx' : ∀ a : {e : QEdge n q // e ∈ S}, (eSplit x).1 a = true := fun a ↦ hx a.1 a.2
        have hprodS : ∏ e ∈ S, (bernoulliPMF p hp (x e)).toReal = ∏ _e ∈ S, (p : ℝ) :=
          Finset.prod_congr rfl fun e he ↦ by simp [hx e he]
        have hi1 : (if x ∈ {x | ∀ e ∈ S, x e = true} then (1 : ℝ) else 0) = 1 := by
          have hmem : x ∈ {x | ∀ e ∈ S, x e = true} := hx
          simp only [hmem, ↓reduceIte]
        have hi2 : (if ∀ a : {e : QEdge n q // e ∈ S}, (eSplit x).1 a = true then
            ∏ _e ∈ S, (p : ℝ) else 0) = ∏ _e ∈ S, (p : ℝ) := by
          simp [hx']
        rw [hi1, hi2, mul_one, hprodS, hprod_compl]; rfl
      · have hx' : ¬∀ a : {e : QEdge n q // e ∈ S}, (eSplit x).1 a = true :=
          fun h ↦ hx (fun e he ↦ h ⟨e, he⟩)
        have hi1 : (if x ∈ {x | ∀ e ∈ S, x e = true} then (1 : ℝ) else 0) = 0 := by
          have hmem : x ∉ {x | ∀ e ∈ S, x e = true} := hx
          simp only [hmem, ↓reduceIte]
        have hi2 : (if ∀ a : {e : QEdge n q // e ∈ S}, (eSplit x).1 a = true then
            ∏ _e ∈ S, (p : ℝ) else 0) = 0 := by
          simp only [hx', ↓reduceIte]
        rw [hi1, hi2, mul_zero, zero_mul])]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ ↦ true)]
    · simp only [← Finset.mul_sum]
      congr 1
      simp
    · intro f _ hf
      have hnot : ¬∀ a : {e : QEdge n q // e ∈ S}, f a = true := fun h ↦ hf (funext h)
      have hz : ∀ g : {e : QEdge n q // e ∉ S} → Bool,
          (if ∀ a : {e : QEdge n q // e ∈ S}, f a = true then ∏ _e ∈ S, (p : ℝ) else 0) *
            ∏ b : {e : QEdge n q // e ∉ S}, (bernoulliPMF p hp (g b)).toReal = 0 := fun g ↦ by
        simp only [hnot, ↓reduceIte, zero_mul]
      simp only [hz, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Finset.prod_const, hScard]
  have hsum_one :
      ∑ g : {e : QEdge n q // e ∉ S} → Bool,
        ∏ b : {e : QEdge n q // e ∉ S}, (bernoulliPMF p hp (g b)).toReal = 1 := by
    rw [← Fintype.prod_sum
      (fun (_ : {e : QEdge n q // e ∉ S}) (b : Bool) ↦ (bernoulliPMF p hp b).toReal)]
    refine Finset.prod_eq_one fun b _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [bernoulliPMF_true, bernoulliPMF_false, ENNReal.coe_toReal]
    have hsub : ((1 - p : ℝ≥0) : ℝ) = 1 - (p : ℝ) := NNReal.coe_sub hp
    linarith
  rw [hsum_one, mul_one]

/-- Generic union bound over a tuple of vertices `V` and a tuple of distinct `q`-edges `E`
satisfying pairwise incidence constraints in `G^q_{ER}(n, p)`. -/
private lemma prob_exists_pair_witness_le {n q r t : ℕ} (hq : 2 ≤ q) (hqn : q ≤ n)
    (p : ℝ≥0) (hp : p ≤ 1) {lam : ℝ} (_hlam : 0 < lam)
    (hmean : ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) ≤ lam)
    (v : Fin n) (a b : Fin t → Option (Fin r))
    (hab : ∀ i : Fin t, a i ≠ b i) :
    let getV (V : Fin r → Fin n) : Option (Fin r) → Fin n
      | none => v
      | some j => V j
    ((pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)).toOuterMeasure
      {x | ∃ (V : Fin r → Fin n) (E : Fin t → QEdge n q),
        Function.Injective E ∧ (∀ i, x (E i) = true) ∧
        (∀ j, v ≠ V j) ∧ Function.Injective V ∧
        (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1)}).toReal ≤
      (n : ℝ) ^ r * (((q - 1 : ℕ) : ℝ) * lam / ((n - 1 : ℕ) : ℝ)) ^ t := by
  classical
  intro getV
  let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)
  have hpair_p : ((n - 2).choose (q - 2) : ℝ) * (p : ℝ) ≤
      ((q - 1 : ℕ) : ℝ) * lam / ((n - 1 : ℕ) : ℝ) := by
    have hcomb : (n - 1) * (n - 2).choose (q - 2) = (q - 1) * (n - 1).choose (q - 1) := by
      have h1 : n - 1 = (n - 2) + 1 := by omega
      have h2 : q - 1 = (q - 2) + 1 := by omega
      rw [h1, h2]
      simpa [mul_comm] using Nat.add_one_mul_choose_eq (n - 2) (q - 2)
    have hcombR : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (q - 2) : ℝ) =
        ((q - 1 : ℕ) : ℝ) * ((n - 1).choose (q - 1) : ℝ) := by exact_mod_cast hcomb
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hn1_pos]
    calc ((n - 2).choose (q - 2) : ℝ) * (p : ℝ) * ((n - 1 : ℕ) : ℝ)
        = (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (q - 2) : ℝ)) * (p : ℝ) := by ring
      _ = ((q - 1 : ℕ) : ℝ) * (((n - 1).choose (q - 1) : ℝ) * (p : ℝ)) := by rw [hcombR]; ring
      _ ≤ ((q - 1 : ℕ) : ℝ) * lam :=
          mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)
  let ValidV := Finset.univ.filter (fun V : Fin r → Fin n ↦ (∀ j, v ≠ V j) ∧ Function.Injective V)
  let EdgesFor (V : Fin r → Fin n) :=
    Finset.univ.filter (fun E : Fin t → QEdge n q ↦
      Function.Injective E ∧ ∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1)
  have hsub :
      (μ.toOuterMeasure {x | ∃ (V : Fin r → Fin n) (E : Fin t → QEdge n q),
        Function.Injective E ∧ (∀ i, x (E i) = true) ∧
        (∀ j, v ≠ V j) ∧ Function.Injective V ∧
        (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1)}).toReal ≤
      ∑ V ∈ ValidV, ∑ E ∈ EdgesFor V, (p : ℝ) ^ t := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    have hpt : ∀ x : QEdge n q → Bool,
        (μ x).toReal * (if x ∈ {x | ∃ (V : Fin r → Fin n) (E : Fin t → QEdge n q),
            Function.Injective E ∧ (∀ i, x (E i) = true) ∧
            (∀ j, v ≠ V j) ∧ Function.Injective V ∧
            (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1)} then (1 : ℝ) else 0) ≤
          ∑ V ∈ ValidV, ∑ E ∈ EdgesFor V,
            (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0) := by
      intro x
      by_cases hx : ∃ (V : Fin r → Fin n) (E : Fin t → QEdge n q),
          Function.Injective E ∧ (∀ i, x (E i) = true) ∧
          (∀ j, v ≠ V j) ∧ Function.Injective V ∧
          (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1)
      · obtain ⟨V₀, E₀, hE₀inj, hE₀x, hV₀ne, hV₀inj, hinc₀⟩ := hx
        have hV₀ : V₀ ∈ ValidV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV₀ne, hV₀inj⟩
        have hE₀ : E₀ ∈ EdgesFor V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE₀inj, hinc₀⟩
        simp only [Set.mem_ofPred_eq,
          show ∃ V E, Function.Injective E ∧ (∀ i, x (E i) = true) ∧
            (∀ j, v ≠ V j) ∧ Function.Injective V ∧
            (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1) from
            ⟨V₀, E₀, hE₀inj, hE₀x, hV₀ne, hV₀inj, hinc₀⟩, ↓reduceIte, mul_one]
        have hinner : (μ x).toReal ≤
            ∑ E ∈ EdgesFor V₀,
              (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0) := by
          have h1 : (μ x).toReal =
              (μ x).toReal * (if ∀ i : Fin t, x (E₀ i) = true then (1 : ℝ) else 0) := by
            simp [hE₀x]
          conv_lhs => rw [h1]
          exact Finset.single_le_sum
            (f := fun E : Fin t → QEdge n q ↦
              (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0))
            (fun E _ ↦ by split_ifs <;> positivity) hE₀
        exact hinner.trans (Finset.single_le_sum
          (f := fun V : Fin r → Fin n ↦ ∑ E ∈ EdgesFor V,
            (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0))
          (fun V _ ↦ Finset.sum_nonneg (fun E _ ↦ by split_ifs <;> positivity)) hV₀)
      · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    calc ∑ x, (μ x).toReal * (if x ∈ _ then (1 : ℝ) else 0)
        ≤ ∑ x, ∑ V ∈ ValidV, ∑ E ∈ EdgesFor V,
            (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = ∑ V ∈ ValidV, ∑ E ∈ EdgesFor V,
            ∑ x, (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_comm
      _ = ∑ V ∈ ValidV, ∑ E ∈ EdgesFor V, (p : ℝ) ^ t := by
          refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun E hE ↦ ?_
          have hEinj := (Finset.mem_filter.mp hE).2.1
          have hpr := prob_all_qEdges_present p hp E hEinj
          rw [toOuterMeasure_toReal_eq_sum_ite] at hpr
          simpa [μ] using hpr
  refine hsub.trans ?_
  have hEdgesCard : ∀ V ∈ ValidV, ((EdgesFor V).card : ℝ) ≤
      ((n - 2).choose (q - 2) : ℝ) ^ t := by
    intro V hV
    have ⟨hVne, hVinj⟩ := (Finset.mem_filter.mp hV).2
    have hsub_pi : EdgesFor V ⊆
        Fintype.piFinset (fun i : Fin t ↦
          Finset.univ.filter (fun e : QEdge n q ↦ getV V (a i) ∈ e.1 ∧ getV V (b i) ∈ e.1)) := by
      intro E hE
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hE).2.2 i⟩
    have hcard_le := Finset.card_le_card hsub_pi
    rw [Fintype.card_piFinset] at hcard_le
    have hprod : ∏ i : Fin t,
        (Finset.univ.filter (fun e : QEdge n q ↦ getV V (a i) ∈ e.1 ∧ getV V (b i) ∈ e.1)).card =
        ((n - 2).choose (q - 2)) ^ t := by
      calc ∏ i : Fin t, _ = ∏ _i : Fin t, (n - 2).choose (q - 2) := by
            refine Finset.prod_congr rfl fun i _ ↦ card_qEdges_containing_pair hq ?_
            cases ha : a i <;> cases hb : b i
            · exact absurd (ha.trans hb.symm) (hab i)
            · exact hVne _
            · exact (hVne _).symm
            · intro heq; exact hab i (by rw [ha, hb, hVinj heq])
        _ = ((n - 2).choose (q - 2)) ^ t := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod] at hcard_le
    exact_mod_cast hcard_le
  calc ∑ V ∈ ValidV, ∑ _E ∈ EdgesFor V, (p : ℝ) ^ t
      = ∑ V ∈ ValidV, ((EdgesFor V).card : ℝ) * (p : ℝ) ^ t := by
        refine Finset.sum_congr rfl fun V _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _V ∈ ValidV, ((n - 2).choose (q - 2) : ℝ) ^ t * (p : ℝ) ^ t := by
        refine Finset.sum_le_sum fun V hV ↦
          mul_le_mul_of_nonneg_right (hEdgesCard V hV) (by positivity)
    _ = (ValidV.card : ℝ) * (((n - 2).choose (q - 2) : ℝ) * (p : ℝ)) ^ t := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
    _ ≤ (n : ℝ) ^ r * (((q - 1 : ℕ) : ℝ) * lam / ((n - 1 : ℕ) : ℝ)) ^ t := by
        have hVcard : (ValidV.card : ℝ) ≤ (n : ℝ) ^ r := by
          have hle : ValidV.card ≤ Fintype.card (Fin r → Fin n) := Finset.card_le_univ _
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
          exact_mod_cast hle
        exact mul_le_mul hVcard (pow_le_pow_left₀ (by positivity) hpair_p t)
          (by positivity) (by positivity)

/-- Analogous union bound when ONE edge `i₀` is 3-pinned and all other `t - 1` edges are
2-pinned. -/
private lemma prob_exists_triple_witness_le {n q r t : ℕ} (hq : 2 ≤ q) (_hqn : q ≤ n) (hn3 : 3 ≤ n)
    (p : ℝ≥0) (hp : p ≤ 1) {lam : ℝ} (_hlam : 0 < lam)
    (hmean : ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) ≤ lam)
    (v : Fin n) (i₀ : Fin t) (a b : Fin t → Option (Fin r)) (c₀ : Option (Fin r))
    (hab : ∀ i : Fin t, a i ≠ b i) (hac : a i₀ ≠ c₀) (hbc : b i₀ ≠ c₀) :
    let getV (V : Fin r → Fin n) : Option (Fin r) → Fin n
      | none => v
      | some j => V j
    ((pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)).toOuterMeasure
      {x | ∃ (V : Fin r → Fin n) (E : Fin t → QEdge n q),
        Function.Injective E ∧ (∀ i, x (E i) = true) ∧
        (∀ j, v ≠ V j) ∧ Function.Injective V ∧
        (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1) ∧
        getV V c₀ ∈ (E i₀).1}).toReal ≤
      (n : ℝ) ^ r * ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) *
        (((q - 1 : ℕ) : ℝ) * lam / ((n - 1 : ℕ) : ℝ)) ^ t := by
  classical
  intro getV
  let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpair_p : ((n - 2).choose (q - 2) : ℝ) * (p : ℝ) ≤
      ((q - 1 : ℕ) : ℝ) * lam / ((n - 1 : ℕ) : ℝ) := by
    have hcomb : (n - 1) * (n - 2).choose (q - 2) = (q - 1) * (n - 1).choose (q - 1) := by
      have h1 : n - 1 = (n - 2) + 1 := by omega
      have h2 : q - 1 = (q - 2) + 1 := by omega
      rw [h1, h2]
      simpa [mul_comm] using Nat.add_one_mul_choose_eq (n - 2) (q - 2)
    have hcombR : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (q - 2) : ℝ) =
        ((q - 1 : ℕ) : ℝ) * ((n - 1).choose (q - 1) : ℝ) := by exact_mod_cast hcomb
    rw [le_div_iff₀ hn1_pos]
    calc ((n - 2).choose (q - 2) : ℝ) * (p : ℝ) * ((n - 1 : ℕ) : ℝ)
        = (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (q - 2) : ℝ)) * (p : ℝ) := by ring
      _ = ((q - 1 : ℕ) : ℝ) * (((n - 1).choose (q - 1) : ℝ) * (p : ℝ)) := by rw [hcombR]; ring
      _ ≤ ((q - 1 : ℕ) : ℝ) * lam :=
          mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)
  have htriple_le : ((if 3 ≤ q then (n - 3).choose (q - 3) else 0 : ℕ) : ℝ) ≤
      ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) * ((n - 2).choose (q - 2) : ℝ) := by
    split_ifs with hq3
    · have hcomb : (n - 2) * (n - 3).choose (q - 3) = (q - 2) * (n - 2).choose (q - 2) := by
        have h1 : n - 2 = (n - 3) + 1 := by omega
        have h2 : q - 2 = (q - 3) + 1 := by omega
        rw [h1, h2]
        simpa [mul_comm] using Nat.add_one_mul_choose_eq (n - 3) (q - 3)
      have hcombR : ((n - 2 : ℕ) : ℝ) * ((n - 3).choose (q - 3) : ℝ) =
          ((q - 2 : ℕ) : ℝ) * ((n - 2).choose (q - 2) : ℝ) := by exact_mod_cast hcomb
      have hqle : ((q - 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 2
      rw [div_mul_eq_mul_div, le_div_iff₀ hn2_pos]
      calc ((n - 3).choose (q - 3) : ℝ) * ((n - 2 : ℕ) : ℝ)
          = ((n - 2 : ℕ) : ℝ) * ((n - 3).choose (q - 3) : ℝ) := mul_comm _ _
        _ = ((q - 2 : ℕ) : ℝ) * ((n - 2).choose (q - 2) : ℝ) := hcombR
        _ ≤ (q : ℝ) * ((n - 2).choose (q - 2) : ℝ) :=
            mul_le_mul_of_nonneg_right hqle (Nat.cast_nonneg _)
    · rw [Nat.cast_zero]; positivity
  let ValidV := Finset.univ.filter (fun V : Fin r → Fin n ↦ (∀ j, v ≠ V j) ∧ Function.Injective V)
  let EdgesFor (V : Fin r → Fin n) :=
    Finset.univ.filter (fun E : Fin t → QEdge n q ↦
      Function.Injective E ∧
      (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1) ∧
      getV V c₀ ∈ (E i₀).1)
  have hsub :
      (μ.toOuterMeasure {x | ∃ (V : Fin r → Fin n) (E : Fin t → QEdge n q),
        Function.Injective E ∧ (∀ i, x (E i) = true) ∧
        (∀ j, v ≠ V j) ∧ Function.Injective V ∧
        (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1) ∧
        getV V c₀ ∈ (E i₀).1}).toReal ≤
      ∑ V ∈ ValidV, ∑ E ∈ EdgesFor V, (p : ℝ) ^ t := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    have hpt : ∀ x : QEdge n q → Bool,
        (μ x).toReal * (if x ∈ {x | ∃ (V : Fin r → Fin n) (E : Fin t → QEdge n q),
            Function.Injective E ∧ (∀ i, x (E i) = true) ∧
            (∀ j, v ≠ V j) ∧ Function.Injective V ∧
            (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1) ∧
            getV V c₀ ∈ (E i₀).1} then (1 : ℝ) else 0) ≤
          ∑ V ∈ ValidV, ∑ E ∈ EdgesFor V,
            (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0) := by
      intro x
      by_cases hx : ∃ (V : Fin r → Fin n) (E : Fin t → QEdge n q),
          Function.Injective E ∧ (∀ i, x (E i) = true) ∧
          (∀ j, v ≠ V j) ∧ Function.Injective V ∧
          (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1) ∧
          getV V c₀ ∈ (E i₀).1
      · obtain ⟨V₀, E₀, hE₀inj, hE₀x, hV₀ne, hV₀inj, hinc₀, hc₀⟩ := hx
        have hV₀ : V₀ ∈ ValidV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV₀ne, hV₀inj⟩
        have hE₀ : E₀ ∈ EdgesFor V₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE₀inj, hinc₀, hc₀⟩
        simp only [Set.mem_ofPred_eq,
          show ∃ V E, Function.Injective E ∧ (∀ i, x (E i) = true) ∧
            (∀ j, v ≠ V j) ∧ Function.Injective V ∧
            (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1) ∧
            getV V c₀ ∈ (E i₀).1 from
            ⟨V₀, E₀, hE₀inj, hE₀x, hV₀ne, hV₀inj, hinc₀, hc₀⟩, ↓reduceIte, mul_one]
        have hinner : (μ x).toReal ≤
            ∑ E ∈ EdgesFor V₀,
              (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0) := by
          have h1 : (μ x).toReal =
              (μ x).toReal * (if ∀ i : Fin t, x (E₀ i) = true then (1 : ℝ) else 0) := by
            simp [hE₀x]
          conv_lhs => rw [h1]
          exact Finset.single_le_sum
            (f := fun E : Fin t → QEdge n q ↦
              (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0))
            (fun E _ ↦ by split_ifs <;> positivity) hE₀
        exact hinner.trans (Finset.single_le_sum
          (f := fun V : Fin r → Fin n ↦ ∑ E ∈ EdgesFor V,
            (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0))
          (fun V _ ↦ Finset.sum_nonneg (fun E _ ↦ by split_ifs <;> positivity)) hV₀)
      · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    calc ∑ x, (μ x).toReal * (if x ∈ _ then (1 : ℝ) else 0)
        ≤ ∑ x, ∑ V ∈ ValidV, ∑ E ∈ EdgesFor V,
            (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = ∑ V ∈ ValidV, ∑ E ∈ EdgesFor V,
            ∑ x, (μ x).toReal * (if ∀ i : Fin t, x (E i) = true then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_comm
      _ = ∑ V ∈ ValidV, ∑ E ∈ EdgesFor V, (p : ℝ) ^ t := by
          refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun E hE ↦ ?_
          have hEinj := (Finset.mem_filter.mp hE).2.1
          have hpr := prob_all_qEdges_present p hp E hEinj
          rw [toOuterMeasure_toReal_eq_sum_ite] at hpr
          simpa [μ] using hpr
  refine hsub.trans ?_
  have hEdgesCard : ∀ V ∈ ValidV, ((EdgesFor V).card : ℝ) ≤
      ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) * ((n - 2).choose (q - 2) : ℝ) ^ t := by
    intro V hV
    have ⟨hVne, hVinj⟩ := (Finset.mem_filter.mp hV).2
    have hget_inj : ∀ o₁ o₂ : Option (Fin r), o₁ ≠ o₂ → getV V o₁ ≠ getV V o₂ := by
      intro o₁ o₂ hne
      cases o₁ <;> cases o₂
      · exact absurd rfl hne
      · exact hVne _
      · exact (hVne _).symm
      · intro h; exact hne (congrArg some (hVinj h))
    let Fib (i : Fin t) : Finset (QEdge n q) :=
      if i = i₀ then
        Finset.univ.filter (fun e : QEdge n q ↦
          getV V (a i₀) ∈ e.1 ∧ getV V (b i₀) ∈ e.1 ∧ getV V c₀ ∈ e.1)
      else
        Finset.univ.filter (fun e : QEdge n q ↦ getV V (a i) ∈ e.1 ∧ getV V (b i) ∈ e.1)
    have hsub_pi : EdgesFor V ⊆ Fintype.piFinset Fib := by
      intro E hE
      rw [Fintype.mem_piFinset]
      intro i
      have hprop := (Finset.mem_filter.mp hE).2
      by_cases hi : i = i₀
      · subst hi
        simp only [Fib, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hprop.2.1 i).1, (hprop.2.1 i).2, hprop.2.2⟩
      · simp only [Fib, hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hprop.2.1 i
    have hcard_le : ((EdgesFor V).card : ℝ) ≤ ∏ i : Fin t, ((Fib i).card : ℝ) := by
      have h1 := Finset.card_le_card hsub_pi
      rw [Fintype.card_piFinset] at h1
      exact_mod_cast h1
    refine hcard_le.trans ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ((Fib i).card : ℝ)) (Finset.mem_univ i₀)]
    have hi₀_card : ((Fib i₀).card : ℝ) ≤
        ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) * ((n - 2).choose (q - 2) : ℝ) := by
      simp only [Fib, ↓reduceIte]
      rw [card_qEdges_containing_triple (hget_inj _ _ (hab i₀)) (hget_inj _ _ hac)
        (hget_inj _ _ hbc)]
      exact htriple_le
    have hrest_card : ∏ i ∈ Finset.univ.erase i₀, ((Fib i).card : ℝ) =
        ((n - 2).choose (q - 2) : ℝ) ^ (t - 1) := by
      calc ∏ i ∈ Finset.univ.erase i₀, ((Fib i).card : ℝ)
          = ∏ _i ∈ Finset.univ.erase i₀, ((n - 2).choose (q - 2) : ℝ) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp only [Fib, hne, ↓reduceIte]
            exact_mod_cast card_qEdges_containing_pair hq (hget_inj _ _ (hab i))
        _ = ((n - 2).choose (q - 2) : ℝ) ^ (t - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin]
    rw [hrest_card]
    have ht1 : 1 ≤ t := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun ht0 ↦ Fin.elim0 (ht0 ▸ i₀))
    calc ((Fib i₀).card : ℝ) * ((n - 2).choose (q - 2) : ℝ) ^ (t - 1)
        ≤ (((q : ℝ) / ((n - 2 : ℕ) : ℝ)) * ((n - 2).choose (q - 2) : ℝ)) *
            ((n - 2).choose (q - 2) : ℝ) ^ (t - 1) :=
          mul_le_mul_of_nonneg_right hi₀_card (by positivity)
      _ = ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) * ((n - 2).choose (q - 2) : ℝ) ^ t := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel ht1]
  calc ∑ V ∈ ValidV, ∑ _E ∈ EdgesFor V, (p : ℝ) ^ t
      = ∑ V ∈ ValidV, ((EdgesFor V).card : ℝ) * (p : ℝ) ^ t := by
        refine Finset.sum_congr rfl fun V _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _V ∈ ValidV,
          (((q : ℝ) / ((n - 2 : ℕ) : ℝ)) * ((n - 2).choose (q - 2) : ℝ) ^ t) * (p : ℝ) ^ t := by
        refine Finset.sum_le_sum fun V hV ↦
          mul_le_mul_of_nonneg_right (hEdgesCard V hV) (by positivity)
    _ = (ValidV.card : ℝ) * ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) *
          (((n - 2).choose (q - 2) : ℝ) * (p : ℝ)) ^ t := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow]; ring
    _ ≤ (n : ℝ) ^ r * ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) *
          (((q - 1 : ℕ) : ℝ) * lam / ((n - 1 : ℕ) : ℝ)) ^ t := by
        have hVcard : (ValidV.card : ℝ) ≤ (n : ℝ) ^ r := by
          have hle : ValidV.card ≤ Fintype.card (Fin r → Fin n) := Finset.card_le_univ _
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
          exact_mod_cast hle
        have h1 : (ValidV.card : ℝ) * ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) ≤
            (n : ℝ) ^ r * ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hVcard (by positivity)
        exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hpair_p t)
          (by positivity) (by positivity)

/-- Quantitative first-moment bound on the probability that a fixed vertex `v` fails to have a
treelike `l`-neighbourhood in `G^q_{ER}(n, p)`. -/
theorem er_prob_not_treelike_le {n q : ℕ} (hq : 2 ≤ q) (hqn : q ≤ n) (hn4 : 4 ≤ n)
    (p : ℝ≥0) (hp : p ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    (hmean : ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) ≤ lam) (v : Fin n) (l : ℕ) :
    ((pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)).toOuterMeasure
      {x | ¬ IsTreelikeAt (indicatorToHypergraph x) v l}).toReal ≤
      3 * ((l + 2 : ℕ) : ℝ) ^ 3 * (2 * (q : ℝ) * (lam + 1) + 2) ^ (2 * l + 2) /
        ((n - 2 : ℕ) : ℝ) := by
  classical
  let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)
  let B : ℝ := 2 * (q : ℝ) * (lam + 1) + 2
  have hB_ge1 : 1 ≤ B := by
    have : 0 ≤ 2 * (q : ℝ) * (lam + 1) := by positivity
    linarith
  have hq_le_B : (q : ℝ) ≤ B := by
    have h1 : 0 ≤ (q : ℝ) * lam := by positivity
    have h2 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  have h2ql_le_B : 2 * (q : ℝ) * lam ≤ B := by
    have h2 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_n : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hn1_pos]
    have : n ≤ 2 * (n - 1) := by omega
    exact_mod_cast this
  have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
  -- Case A bound
  have hA : ∀ c k₁ k₂, c + k₁ ≤ l → c + k₂ ≤ l → 1 ≤ k₁ + k₂ →
      (μ.toOuterMeasure {x | HasRooted2PinWitness (indicatorToHypergraph x) v c k₁ k₂}).toReal ≤
        B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ) := by
    intro c k₁ k₂ hc1 hc2 hk12
    let r := c + k₁ + k₂
    let t := r + 1
    let a : Fin t → Option (Fin r) := fun i ↦
      if hi : i.1 < c then
        if h0 : i.1 = 0 then none else some ⟨i.1 - 1, by omega⟩
      else if hi1 : i.1 < c + k₁ then
        if h0 : i.1 = c then (if hc : c = 0 then none else some ⟨c - 1, by omega⟩)
        else some ⟨i.1 - 1, by omega⟩
      else if hi2 : i.1 < c + k₁ + k₂ then
        if h0 : i.1 = c + k₁ then (if hc : c = 0 then none else some ⟨c - 1, by omega⟩)
        else some ⟨i.1 - 1, by omega⟩
      else
        if h1 : k₁ = 0 then (if hc : c = 0 then none else some ⟨c - 1, by omega⟩)
        else some ⟨c + k₁ - 1, by omega⟩
    let b : Fin t → Option (Fin r) := fun i ↦
      if hi : i.1 < c + k₁ + k₂ then some ⟨i.1, by omega⟩
      else
        if h2 : k₂ = 0 then (if hc : c = 0 then none else some ⟨c - 1, by omega⟩)
        else some ⟨c + k₁ + k₂ - 1, by omega⟩
    have hab : ∀ i : Fin t, a i ≠ b i := by
      intro i
      by_cases hi : i.1 < c
      · simp only [a, b, hi, show i.1 < c + k₁ + k₂ by omega, ↓reduceDIte]
        split_ifs <;> simp; omega
      · by_cases hi1 : i.1 < c + k₁
        · simp only [a, b, hi, hi1, show i.1 < c + k₁ + k₂ by omega, ↓reduceDIte]
          split_ifs <;> simp <;> omega
        · by_cases hi2 : i.1 < c + k₁ + k₂
          · simp only [a, b, hi, hi1, hi2, ↓reduceDIte]
            split_ifs <;> simp <;> omega
          · simp only [a, b, hi, hi1, hi2, ↓reduceDIte]
            split_ifs <;> simp <;> omega
    let getV (V : Fin r → Fin n) : Option (Fin r) → Fin n
      | none => v
      | some j => V j
    have hsub : {x : QEdge n q → Bool | HasRooted2PinWitness (indicatorToHypergraph x) v c k₁ k₂} ⊆
        {x | ∃ (V : Fin r → Fin n) (E : Fin t → QEdge n q),
          Function.Injective E ∧ (∀ i, x (E i) = true) ∧
          (∀ j, v ≠ V j) ∧ Function.Injective V ∧
          (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1)} := by
      intro x hx
      rcases hx with ⟨_, V, E, hEinj, hEmem, hVne, hVinj, hst, hb1, hb2, hcl⟩
      refine ⟨V, E, hEinj, fun i ↦ (mem_indicatorToHypergraph_iff x (E i)).mp (hEmem i),
        hVne, hVinj, fun i ↦ ?_⟩
      by_cases hi : i.1 < c
      · have h := hst ⟨i.1, hi⟩
        simp only [a, b, hi, show i.1 < c + k₁ + k₂ by omega, ↓reduceDIte]
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte, getV] at h ⊢
          have hieq : (⟨0, by omega⟩ : Fin t) = i := Fin.ext h0.symm
          simpa only [hieq] using h
        · simp only [h0, ↓reduceDIte, getV] at h ⊢; exact h
      · by_cases hi1 : i.1 < c + k₁
        · have h := hb1 ⟨i.1 - c, by omega⟩
          simp only [a, b, hi, hi1, show i.1 < c + k₁ + k₂ by omega, ↓reduceDIte]
          have hadd : c + (i.1 - c) = i.1 := by omega
          by_cases h0 : i.1 = c
          · have h0' : i.1 - c = 0 := by omega
            have hieq : (⟨c + 0, by omega⟩ : Fin t) = i := Fin.ext (by dsimp only; omega)
            have hveq : (⟨c + 0, by omega⟩ : Fin r) = ⟨i.1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simp only [h0', ↓reduceDIte] at h
            rw [hieq, hveq] at h
            simp only [h0, ↓reduceDIte]
            by_cases hc : c = 0 <;> simp only [hc, ↓reduceDIte, getV] at h ⊢ <;>
              simpa only [h0, hc] using h
          · have h0' : i.1 - c ≠ 0 := by omega
            simp only [h0, h0', hadd, ↓reduceDIte, getV] at h ⊢; exact h
        · by_cases hi2 : i.1 < c + k₁ + k₂
          · have h := hb2 ⟨i.1 - (c + k₁), by omega⟩
            simp only [a, b, hi, hi1, hi2, ↓reduceDIte]
            have hadd : c + k₁ + (i.1 - (c + k₁)) = i.1 := by omega
            by_cases h0 : i.1 = c + k₁
            · have h0' : i.1 - (c + k₁) = 0 := by omega
              have hieq : (⟨c + k₁ + 0, by omega⟩ : Fin t) = i := Fin.ext (by dsimp only; omega)
              have hveq : (⟨c + k₁ + 0, by omega⟩ : Fin r) = ⟨i.1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              simp only [h0', ↓reduceDIte] at h
              rw [hieq, hveq] at h
              simp only [h0, ↓reduceDIte]
              by_cases hc : c = 0 <;> simp only [hc, ↓reduceDIte, getV] at h ⊢ <;>
                simpa only [h0, hc] using h
            · have h0' : i.1 - (c + k₁) ≠ 0 := by omega
              simp only [h0, h0', hadd, ↓reduceDIte, getV] at h ⊢; exact h
          · have hieq : (⟨c + k₁ + k₂, by omega⟩ : Fin t) = i :=
              Fin.ext (by dsimp only; have := i.2; omega)
            simp only [a, b, hi, hi1, hi2, ↓reduceDIte]
            rw [hieq] at hcl
            by_cases h1 : k₁ = 0 <;> by_cases h2 : k₂ = 0 <;> by_cases hc : c = 0 <;>
              simp only [h1, h2, hc, ↓reduceDIte, getV] at hcl ⊢ <;> exact hcl
    have hmono : (μ.toOuterMeasure _).toReal ≤ (μ.toOuterMeasure _).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    refine hmono.trans ((prob_exists_pair_witness_le hq hqn p hp hlam hmean v a b hab).trans ?_)
    have ht_le : t ≤ 2 * l + 2 := by omega
    have h1 : (n : ℝ) ^ r * (((q - 1 : ℕ) : ℝ) * lam / ((n - 1 : ℕ) : ℝ)) ^ t =
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ r * (((q - 1 : ℕ) : ℝ) * lam) ^ t) /
          ((n - 1 : ℕ) : ℝ) := by
      have ht_eq : t = r + 1 := rfl
      rw [ht_eq, div_pow, div_pow, pow_succ]
      field_simp
      ring
    rw [h1]
    have hn_cmp : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - 2 ≤ n - 1)
    have hnum : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ r * (((q - 1 : ℕ) : ℝ) * lam) ^ t ≤
        B ^ (2 * l + 2) := by
      calc ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ r * (((q - 1 : ℕ) : ℝ) * lam) ^ t
          ≤ 2 ^ r * ((q : ℝ) * lam) ^ t := by
            apply mul_le_mul (pow_le_pow_left₀ (by positivity) hratio_n r)
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hq1_le hlam.le) t)
              (by positivity) (by positivity)
        _ ≤ 2 ^ t * ((q : ℝ) * lam) ^ t := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (2 * (q : ℝ) * lam) ^ t := by rw [← mul_pow]; ring
        _ ≤ B ^ t := pow_le_pow_left₀ (by positivity) h2ql_le_B t
        _ ≤ B ^ (2 * l + 2) := pow_le_pow_right₀ hB_ge1 ht_le
    calc (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ r * (((q - 1 : ℕ) : ℝ) * lam) ^ t) /
          ((n - 1 : ℕ) : ℝ)
        ≤ B ^ (2 * l + 2) / ((n - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hn1_pos.le
      _ ≤ B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn2_pos hn_cmp
  -- Case B1 bound
  have hB1 : ∀ c k₁, c + k₁ ≤ l + 1 → 1 ≤ c → 2 ≤ k₁ →
      (μ.toOuterMeasure {x | HasRooted3PinB1Witness (indicatorToHypergraph x) v c k₁}).toReal ≤
        B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ) := by
    intro c k₁ hcl hc1 hk1
    let t := c - 1 + k₁
    let i₀ : Fin t := ⟨c - 1, by omega⟩
    let a : Fin t → Option (Fin t) := fun i ↦
      if hi : i.1 < c - 1 then (if h0 : i.1 = 0 then none else some ⟨i.1 - 1, by omega⟩)
      else if hi0 : i.1 = c - 1 then (if hc : c = 1 then none else some ⟨c - 2, by omega⟩)
      else some ⟨i.1 - 1, by omega⟩
    let b : Fin t → Option (Fin t) := fun i ↦ some ⟨i.1, i.2⟩
    let c₀ : Option (Fin t) := some ⟨c - 1 + k₁ - 1, by omega⟩
    have hab : ∀ i : Fin t, a i ≠ b i := by
      intro i; simp only [a, b]; split_ifs <;> simp [Fin.ext_iff] <;> omega
    have hac : a i₀ ≠ c₀ := by
      simp only [a, i₀, c₀, lt_irrefl, ↓reduceDIte]; split_ifs <;> simp; omega
    have hbc : b i₀ ≠ c₀ := by
      simp only [b, i₀, c₀]; simp; omega
    let getV (V : Fin t → Fin n) : Option (Fin t) → Fin n
      | none => v
      | some j => V j
    have hsub : {x : QEdge n q → Bool | HasRooted3PinB1Witness (indicatorToHypergraph x) v c k₁} ⊆
        {x | ∃ (V : Fin t → Fin n) (E : Fin t → QEdge n q),
          Function.Injective E ∧ (∀ i, x (E i) = true) ∧
          (∀ j, v ≠ V j) ∧ Function.Injective V ∧
          (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1) ∧
          getV V c₀ ∈ (E i₀).1} := by
      intro x hx
      rcases hx with ⟨_, _, V, E, hEinj, hEmem, hVne, hVinj, hst, hstar, hbr⟩
      refine ⟨V, E, hEinj, fun i ↦ (mem_indicatorToHypergraph_iff x (E i)).mp (hEmem i),
        hVne, hVinj, fun i ↦ ?_, hstar.2.2⟩
      by_cases hi : i.1 < c - 1
      · have h := hst ⟨i.1, hi⟩
        simp only [a, b, hi, ↓reduceDIte]
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte, getV] at h ⊢
          have hieq : (⟨0, by omega⟩ : Fin t) = i := Fin.ext h0.symm
          simpa only [hieq] using h
        · simp only [h0, ↓reduceDIte, getV] at h ⊢; exact h
      · by_cases hi0 : i.1 = c - 1
        · have hEeq : E i = E ⟨c - 1, by omega⟩ := congrArg E (Fin.ext hi0)
          simp only [a, b, hi0, lt_irrefl, ↓reduceDIte, hEeq]
          by_cases hc : c = 1 <;> simp only [hc, ↓reduceDIte, getV] at hstar ⊢ <;>
            exact ⟨hstar.1, hstar.2.1⟩
        · have h := hbr ⟨i.1 - c, by omega⟩
          simp only [a, b, hi, hi0, ↓reduceDIte, getV]
          have h1 : (⟨c - 1 + (i.1 - c), by omega⟩ : Fin t) = ⟨i.1 - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have h2 : (⟨c + (i.1 - c), by omega⟩ : Fin t) = i := Fin.ext (by dsimp only; omega)
          have h3 : (⟨c - 1 + (i.1 - c) + 1, by omega⟩ : Fin t) = i :=
            Fin.ext (by dsimp only; omega)
          simpa only [h1, h2, h3] using h
    have hmono : (μ.toOuterMeasure _).toReal ≤ (μ.toOuterMeasure _).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    refine hmono.trans ((prob_exists_triple_witness_le hq hqn (by omega) p hp hlam hmean
      v i₀ a b c₀ hab hac hbc).trans ?_)
    have ht_le : t + 1 ≤ 2 * l + 2 := by omega
    have h1 : (n : ℝ) ^ t * ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) *
          (((q - 1 : ℕ) : ℝ) * lam / ((n - 1 : ℕ) : ℝ)) ^ t =
        ((q : ℝ) * (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ t * (((q - 1 : ℕ) : ℝ) * lam) ^ t)) /
          ((n - 2 : ℕ) : ℝ) := by
      rw [div_pow]; ring
    rw [h1]
    apply div_le_div_of_nonneg_right _ hn2_pos.le
    calc (q : ℝ) * (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ t * (((q - 1 : ℕ) : ℝ) * lam) ^ t)
        ≤ B * (2 ^ t * ((q : ℝ) * lam) ^ t) := by
          apply mul_le_mul hq_le_B _ (by positivity) (by linarith)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hratio_n t)
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hq1_le hlam.le) t)
            (by positivity) (by positivity)
      _ = B * (2 * (q : ℝ) * lam) ^ t := by rw [← mul_pow]; ring
      _ ≤ B * B ^ t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2ql_le_B t)
          (by linarith)
      _ = B ^ (t + 1) := by rw [pow_succ']
      _ ≤ B ^ (2 * l + 2) := pow_le_pow_right₀ hB_ge1 ht_le
  -- Case B2 bound
  have hB2 : ∀ c k₁ k₂, c + k₁ ≤ l + 1 → c + k₂ ≤ l + 1 → 1 ≤ c → 1 ≤ k₁ → 1 ≤ k₂ →
      (μ.toOuterMeasure {x | HasRooted3PinB2Witness (indicatorToHypergraph x) v c k₁ k₂}).toReal ≤
        B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ) := by
    intro c k₁ k₂ hc1 hc2 hc hk1 hk2
    let t := c - 1 + k₁ + k₂
    let i₀ : Fin t := ⟨c - 1, by omega⟩
    let a : Fin t → Option (Fin t) := fun i ↦
      if hi : i.1 < c - 1 then (if h0 : i.1 = 0 then none else some ⟨i.1 - 1, by omega⟩)
      else if hi0 : i.1 = c - 1 then (if hc' : c = 1 then none else some ⟨c - 2, by omega⟩)
      else if hi1 : i.1 < c - 1 + k₁ then some ⟨i.1 - 1, by omega⟩
      else if hi2 : i.1 < c - 1 + k₁ + k₂ - 1 then some ⟨i.1, by omega⟩
      else some ⟨c - 1 + k₁ - 1, by omega⟩
    let b : Fin t → Option (Fin t) := fun i ↦
      if hi : i.1 < c - 1 + k₁ then some ⟨i.1, by omega⟩
      else if hi2 : i.1 < c - 1 + k₁ + k₂ - 1 then some ⟨i.1 + 1, by omega⟩
      else some ⟨c - 1 + k₁ + k₂ - 1, by omega⟩
    let c₀ : Option (Fin t) := some ⟨c - 1 + k₁, by omega⟩
    have hab : ∀ i : Fin t, a i ≠ b i := by
      intro i; simp only [a, b]; split_ifs <;> simp [Fin.ext_iff] <;> omega
    have hac : a i₀ ≠ c₀ := by
      simp only [a, i₀, c₀, lt_irrefl, ↓reduceDIte]; split_ifs <;> simp; omega
    have hbc : b i₀ ≠ c₀ := by
      simp only [b, i₀, c₀, show c - 1 < c - 1 + k₁ by omega, ↓reduceDIte]; simp; omega
    let getV (V : Fin t → Fin n) : Option (Fin t) → Fin n
      | none => v
      | some j => V j
    have hsub :
        {x : QEdge n q → Bool | HasRooted3PinB2Witness (indicatorToHypergraph x) v c k₁ k₂} ⊆
        {x | ∃ (V : Fin t → Fin n) (E : Fin t → QEdge n q),
          Function.Injective E ∧ (∀ i, x (E i) = true) ∧
          (∀ j, v ≠ V j) ∧ Function.Injective V ∧
          (∀ i, getV V (a i) ∈ (E i).1 ∧ getV V (b i) ∈ (E i).1) ∧
          getV V c₀ ∈ (E i₀).1} := by
      intro x hx
      rcases hx with ⟨_, _, _, V, E, hEinj, hEmem, hVne, hVinj, hst, hstar, hbr1, hbr2, hcl⟩
      refine ⟨V, E, hEinj, fun i ↦ (mem_indicatorToHypergraph_iff x (E i)).mp (hEmem i),
        hVne, hVinj, fun i ↦ ?_, hstar.2.2⟩
      by_cases hi : i.1 < c - 1
      · have h := hst ⟨i.1, hi⟩
        simp only [a, b, hi, show i.1 < c - 1 + k₁ by omega, ↓reduceDIte]
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte, getV] at h ⊢
          have hieq : (⟨0, by omega⟩ : Fin t) = i := Fin.ext h0.symm
          simpa only [hieq] using h
        · simp only [h0, ↓reduceDIte, getV] at h ⊢; exact h
      · by_cases hi0 : i.1 = c - 1
        · have hEeq : E i = E ⟨c - 1, by omega⟩ := congrArg E (Fin.ext hi0)
          simp only [a, b, hi0, lt_irrefl, show c - 1 < c - 1 + k₁ by omega, ↓reduceDIte, hEeq]
          by_cases hc' : c = 1 <;> simp only [hc', ↓reduceDIte, getV] at hstar ⊢ <;>
            exact ⟨hstar.1, hstar.2.1⟩
        · by_cases hi1 : i.1 < c - 1 + k₁
          · have h := hbr1 ⟨i.1 - c, by omega⟩
            simp only [a, b, hi, hi0, hi1, ↓reduceDIte, getV]
            have h1 : (⟨c - 1 + (i.1 - c), by omega⟩ : Fin t) = ⟨i.1 - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have h2 : (⟨c + (i.1 - c), by omega⟩ : Fin t) = i := Fin.ext (by dsimp only; omega)
            have h3 : (⟨c - 1 + (i.1 - c) + 1, by omega⟩ : Fin t) = i :=
              Fin.ext (by dsimp only; omega)
            simpa only [h1, h2, h3] using h
          · by_cases hi2 : i.1 < c - 1 + k₁ + k₂ - 1
            · have h := hbr2 ⟨i.1 - (c - 1 + k₁), by omega⟩
              simp only [a, b, hi, hi0, hi1, hi2, ↓reduceDIte, getV]
              simpa [show c - 1 + k₁ + (i.1 - (c - 1 + k₁)) = i.1 by omega,
                show c + k₁ - 1 + (i.1 - (c - 1 + k₁)) = i.1 by omega,
                show c - 1 + k₁ + (i.1 - (c - 1 + k₁)) + 1 = i.1 + 1 by omega] using h
            · have hEeq : E i = E ⟨c - 1 + k₁ + k₂ - 1, by omega⟩ :=
                congrArg E (Fin.ext (by dsimp only; have := i.2; omega))
              simp only [a, b, hi, hi0, hi1, hi2, ↓reduceDIte, getV, hEeq]
              exact hcl
    have hmono : (μ.toOuterMeasure _).toReal ≤ (μ.toOuterMeasure _).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    refine hmono.trans ((prob_exists_triple_witness_le hq hqn (by omega) p hp hlam hmean
      v i₀ a b c₀ hab hac hbc).trans ?_)
    have ht_le : t + 1 ≤ 2 * l + 2 := by omega
    have h1 : (n : ℝ) ^ t * ((q : ℝ) / ((n - 2 : ℕ) : ℝ)) *
          (((q - 1 : ℕ) : ℝ) * lam / ((n - 1 : ℕ) : ℝ)) ^ t =
        ((q : ℝ) * (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ t * (((q - 1 : ℕ) : ℝ) * lam) ^ t)) /
          ((n - 2 : ℕ) : ℝ) := by
      rw [div_pow]; ring
    rw [h1]
    apply div_le_div_of_nonneg_right _ hn2_pos.le
    calc (q : ℝ) * (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ t * (((q - 1 : ℕ) : ℝ) * lam) ^ t)
        ≤ B * (2 ^ t * ((q : ℝ) * lam) ^ t) := by
          apply mul_le_mul hq_le_B _ (by positivity) (by linarith)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hratio_n t)
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hq1_le hlam.le) t)
            (by positivity) (by positivity)
      _ = B * (2 * (q : ℝ) * lam) ^ t := by rw [← mul_pow]; ring
      _ ≤ B * B ^ t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2ql_le_B t)
          (by linarith)
      _ = B ^ (t + 1) := by rw [pow_succ']
      _ ≤ B ^ (2 * l + 2) := pow_le_pow_right₀ hB_ge1 ht_le
  -- Finite union bound over `(c, k₁, k₂) ∈ (range (l + 2))^3`
  let idxSet := (Finset.range (l + 2)) ×ˢ ((Finset.range (l + 2)) ×ˢ (Finset.range (l + 2)))
  have hidx_card : (idxSet.card : ℝ) = ((l + 2 : ℕ) : ℝ) ^ 3 := by
    simp only [idxSet, Finset.card_product, Finset.card_range, Nat.cast_mul]
    ring
  let EvA (ijk : ℕ × ℕ × ℕ) : Set (QEdge n q → Bool) :=
    if ijk.1 + ijk.2.1 ≤ l ∧ ijk.1 + ijk.2.2 ≤ l ∧ 1 ≤ ijk.2.1 + ijk.2.2 then
      {x | HasRooted2PinWitness (indicatorToHypergraph x) v ijk.1 ijk.2.1 ijk.2.2}
    else ∅
  let EvB1 (ijk : ℕ × ℕ × ℕ) : Set (QEdge n q → Bool) :=
    if ijk.1 + ijk.2.1 ≤ l + 1 ∧ 1 ≤ ijk.1 ∧ 2 ≤ ijk.2.1 ∧ ijk.2.2 = 0 then
      {x | HasRooted3PinB1Witness (indicatorToHypergraph x) v ijk.1 ijk.2.1}
    else ∅
  let EvB2 (ijk : ℕ × ℕ × ℕ) : Set (QEdge n q → Bool) :=
    if ijk.1 + ijk.2.1 ≤ l + 1 ∧ ijk.1 + ijk.2.2 ≤ l + 1 ∧
        1 ≤ ijk.1 ∧ 1 ≤ ijk.2.1 ∧ 1 ≤ ijk.2.2 then
      {x | HasRooted3PinB2Witness (indicatorToHypergraph x) v ijk.1 ijk.2.1 ijk.2.2}
    else ∅
  have hcover : {x : QEdge n q → Bool | ¬ IsTreelikeAt (indicatorToHypergraph x) v l} ⊆
      ⋃ ijk ∈ idxSet, (EvA ijk ∪ EvB1 ijk ∪ EvB2 ijk) := by
    intro x hx
    rw [Set.mem_iUnion₂]
    rcases exists_rooted_witness_of_not_treelike (by omega : 1 ≤ q)
        (indicatorToHypergraph x) v l hx with
      ⟨c, k₁, k₂, hc1, hc2, hw⟩ | ⟨c, k₁, hcl, hw⟩ | ⟨c, k₁, k₂, hc1, hc2, hw⟩
    · obtain ⟨hk12, hrest⟩ := hw
      refine ⟨(c, k₁, k₂), by simp [idxSet]; omega, Or.inl (Or.inl ?_)⟩
      simp only [EvA, hc1, hc2, hk12, and_self, ↓reduceIte, Set.mem_ofPred_eq]
      exact ⟨hk12, hrest⟩
    · obtain ⟨hc1, hk1, hrest⟩ := hw
      refine ⟨(c, k₁, 0), by simp [idxSet]; omega, Or.inl (Or.inr ?_)⟩
      simp only [EvB1, hcl, hc1, hk1, and_self, ↓reduceIte, Set.mem_ofPred_eq]
      exact ⟨hc1, hk1, hrest⟩
    · obtain ⟨hc_ge1, hk1, hk2, hrest⟩ := hw
      refine ⟨(c, k₁, k₂), by simp [idxSet]; omega, Or.inr ?_⟩
      simp only [EvB2, hc1, hc2, hc_ge1, hk1, hk2, and_self, ↓reduceIte, Set.mem_ofPred_eq]
      exact ⟨hc_ge1, hk1, hk2, hrest⟩
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hcover)
  have hunion :
      (μ.toOuterMeasure (⋃ ijk ∈ idxSet, (EvA ijk ∪ EvB1 ijk ∪ EvB2 ijk))).toReal ≤
        ∑ ijk ∈ idxSet,
          ((μ.toOuterMeasure (EvA ijk)).toReal + (μ.toOuterMeasure (EvB1 ijk)).toReal +
            (μ.toOuterMeasure (EvB2 ijk)).toReal) := by
    simp only [toOuterMeasure_toReal_eq_sum_ite, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ ⋃ ijk ∈ idxSet, (EvA ijk ∪ EvB1 ijk ∪ EvB2 ijk)
    · simp only [hx, ↓reduceIte, mul_one]
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨ijk₀, hijk₀, hmem⟩ := hx
      have hterm : (μ x).toReal ≤
          (μ x).toReal * (if x ∈ EvA ijk₀ then 1 else 0) +
          (μ x).toReal * (if x ∈ EvB1 ijk₀ then 1 else 0) +
          (μ x).toReal * (if x ∈ EvB2 ijk₀ then 1 else 0) := by
        rcases hmem with (h | h) | h
        · simp only [h, ↓reduceIte, mul_one]
          have : 0 ≤ (μ x).toReal * (if x ∈ EvB1 ijk₀ then 1 else 0) := by split_ifs <;> positivity
          have : 0 ≤ (μ x).toReal * (if x ∈ EvB2 ijk₀ then 1 else 0) := by split_ifs <;> positivity
          linarith
        · simp only [h, ↓reduceIte, mul_one]
          have : 0 ≤ (μ x).toReal * (if x ∈ EvA ijk₀ then 1 else 0) := by split_ifs <;> positivity
          have : 0 ≤ (μ x).toReal * (if x ∈ EvB2 ijk₀ then 1 else 0) := by split_ifs <;> positivity
          linarith
        · simp only [h, ↓reduceIte, mul_one]
          have : 0 ≤ (μ x).toReal * (if x ∈ EvA ijk₀ then 1 else 0) := by split_ifs <;> positivity
          have : 0 ≤ (μ x).toReal * (if x ∈ EvB1 ijk₀ then 1 else 0) := by split_ifs <;> positivity
          linarith
      exact hterm.trans (Finset.single_le_sum
        (f := fun ijk : ℕ × ℕ × ℕ ↦
          (μ x).toReal * (if x ∈ EvA ijk then 1 else 0) +
          (μ x).toReal * (if x ∈ EvB1 ijk then 1 else 0) +
          (μ x).toReal * (if x ∈ EvB2 ijk then 1 else 0))
        (fun ijk _ ↦ by
          have : 0 ≤ (μ x).toReal * (if x ∈ EvA ijk then 1 else 0) := by split_ifs <;> positivity
          have : 0 ≤ (μ x).toReal * (if x ∈ EvB1 ijk then 1 else 0) := by split_ifs <;> positivity
          have : 0 ≤ (μ x).toReal * (if x ∈ EvB2 ijk then 1 else 0) := by split_ifs <;> positivity
          linarith) hijk₀)
    · simp only [hx, ↓reduceIte, mul_zero]
      exact Finset.sum_nonneg fun ijk _ ↦ by
        have : 0 ≤ (μ x).toReal * (if x ∈ EvA ijk then 1 else 0) := by split_ifs <;> positivity
        have : 0 ≤ (μ x).toReal * (if x ∈ EvB1 ijk then 1 else 0) := by split_ifs <;> positivity
        have : 0 ≤ (μ x).toReal * (if x ∈ EvB2 ijk then 1 else 0) := by split_ifs <;> positivity
        linarith
  refine hmono.trans (hunion.trans ?_)
  have hterm_le : ∀ ijk ∈ idxSet,
      (μ.toOuterMeasure (EvA ijk)).toReal + (μ.toOuterMeasure (EvB1 ijk)).toReal +
        (μ.toOuterMeasure (EvB2 ijk)).toReal ≤
      3 * (B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ)) := by
    intro ⟨c, k₁, k₂⟩ _
    have h1 : (μ.toOuterMeasure (EvA (c, k₁, k₂))).toReal ≤
        B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ) := by
      simp only [EvA]
      split_ifs with h
      · exact hA c k₁ k₂ h.1 h.2.1 h.2.2
      · rw [toOuterMeasure_toReal_eq_sum_ite]
        simp only [Set.mem_empty_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        positivity
    have h2 : (μ.toOuterMeasure (EvB1 (c, k₁, k₂))).toReal ≤
        B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ) := by
      simp only [EvB1]
      split_ifs with h
      · exact hB1 c k₁ h.1 h.2.1 h.2.2.1
      · rw [toOuterMeasure_toReal_eq_sum_ite]
        simp only [Set.mem_empty_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        positivity
    have h3 : (μ.toOuterMeasure (EvB2 (c, k₁, k₂))).toReal ≤
        B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ) := by
      simp only [EvB2]
      split_ifs with h
      · exact hB2 c k₁ k₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      · rw [toOuterMeasure_toReal_eq_sum_ite]
        simp only [Set.mem_empty_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        positivity
    linarith
  calc ∑ ijk ∈ idxSet,
        ((μ.toOuterMeasure (EvA ijk)).toReal + (μ.toOuterMeasure (EvB1 ijk)).toReal +
          (μ.toOuterMeasure (EvB2 ijk)).toReal)
      ≤ ∑ _ijk ∈ idxSet, (3 * (B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hterm_le
    _ = (idxSet.card : ℝ) * (3 * (B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 3 * ((l + 2 : ℕ) : ℝ) ^ 3 * B ^ (2 * l + 2) / ((n - 2 : ℕ) : ℝ) := by
        rw [hidx_card]; ring

/-- Markov inequality on a finite `PMF` for `IsLocallyTreelike`. -/
theorem prob_not_locallyTreelike_le_div {α : Type*} [Fintype α] {n q : ℕ}
    (μ : PMF α) (toH : α → UniformHypergraph q (Fin n)) (l : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < n) :
    (μ.toOuterMeasure {a | ¬ IsLocallyTreelike (toH a) l δ}).toReal ≤
      (∑ a : α, (μ a).toReal *
        ((by classical exact
          (Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt (toH a) v l)).card : ℕ) : ℝ)) /
      (δ * (n : ℝ)) := by
  classical
  have hdn : 0 < δ * (n : ℝ) := mul_pos hδ (Nat.cast_pos.mpr hn)
  rw [le_div_iff₀ hdn, toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : ¬ IsLocallyTreelike (toH a) l δ
  · simp only [Set.mem_ofPred_eq, ha, not_false_eq_true, ↓reduceIte, mul_one]
    have hcomp :
        (Finset.univ.filter (fun v : Fin n ↦ IsTreelikeAt (toH a) v l)).card +
        (Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt (toH a) v l)).card = n := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun v ↦ IsTreelikeAt (toH a) v l)
      simpa [Finset.card_univ, Fintype.card_fin] using h
    have hnot' : ¬ ((1 - δ) * (n : ℝ) ≤
        ((Finset.univ.filter (fun v : Fin n ↦ IsTreelikeAt (toH a) v l)).card : ℝ)) := by
      simpa [isLocallyTreelike_iff] using ha
    have hcompR :
        ((Finset.univ.filter (fun v : Fin n ↦ IsTreelikeAt (toH a) v l)).card : ℝ) +
        ((Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt (toH a) v l)).card : ℝ) = (n : ℝ) := by
      exact_mod_cast hcomp
    have hgt : δ * (n : ℝ) ≤
        ((Finset.univ.filter (fun v : Fin n ↦ ¬ IsTreelikeAt (toH a) v l)).card : ℝ) := by
      linarith
    exact mul_le_mul_of_nonneg_left hgt ENNReal.toReal_nonneg
  · simp only [Set.mem_ofPred_eq, ha, ↓reduceIte, mul_zero, zero_mul]
    positivity

private lemma add_two_le_two_mul_two_pow (l : ℕ) : ((l + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ l := by
  have hnat : l + 2 ≤ 2 * 2 ^ l := by
    induction l with
    | zero => norm_num
    | succ k ih =>
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
  exact_mod_cast hnat

/-- **Lemma 4.4** (`main.tex:424-450`): for fixed uniformity `q ≥ 2` and average-degree upper bound
`λ > 0`, there exists `ε > 0` such that for any depth sequence `l(n) ≤ ε log n`, any edge
probability sequence `p(n)` with `p(n) * (n - 1).choose (q - 1) ≤ λ`, and every `δ > 0`, the
Erdős–Rényi hypergraph `G^q_{ER}(n, p(n))` is `(l(n), δ)`-locally treelike with probability
converging to `1` as `n → ∞`. -/
theorem lemma_4_4_er_locally_treelike (q : ℕ) (hq : 2 ≤ q) (lam : ℝ) (hlam : 0 < lam) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (l : ℕ → ℕ), (∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ ε * Real.log (n : ℝ)) →
      ∀ (p : ℕ → ℝ≥0) (hp : ∀ n, p n ≤ 1),
        (∀ᶠ n : ℕ in atTop, ((n - 1).choose (q - 1) : ℝ) * (p n : ℝ) ≤ lam) →
      ∀ (δ : ℝ), 0 < δ →
        Tendsto
          (fun n : ℕ ↦
            ((pi (fun _ : QEdge n q ↦ bernoulliPMF (p n) (hp n))).toOuterMeasure
              {x | IsLocallyTreelike (indicatorToHypergraph x) (l n) δ}).toReal)
          atTop (𝓝 1) := by
  let B : ℝ := 2 * (q : ℝ) * (lam + 1) + 2
  let C : ℝ := 8 * B ^ 2
  have hB2 : 2 ≤ B := by
    have : 0 ≤ 2 * (q : ℝ) * (lam + 1) := by positivity
    linarith
  have hC1 : 1 < C := by
    have : 4 ≤ B ^ 2 := by nlinarith
    linarith
  have hlogC : 0 < Real.log C := Real.log_pos hC1
  refine ⟨1 / (2 * Real.log C), by positivity, fun l hl p hp hmean δ hδ ↦ ?_⟩
  let K : ℝ := 24 * B ^ 2 / δ
  have hlow : Tendsto (fun n : ℕ ↦ 1 - K * (Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    have hfrac : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hupper : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) ^ (-((1 : ℝ) / 2)))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            tendsto_natCast_atTop_atTop).const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 4] with n hn; positivity
      · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hn2_ge : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - 2) := by omega
          have hR : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        calc Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)
            ≤ Real.sqrt (n : ℝ) / ((n : ℝ) / 2) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hn2_ge
          _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ (1 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, Real.rpow_one]; ring
          _ = 2 * (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
              rw [← Real.rpow_sub hn_pos]; congr 2; norm_num
    simpa using tendsto_const_nhds.sub (hfrac.const_mul K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hl, hmean, Filter.eventually_ge_atTop (max q 4)] with n hln hmn hn
    have hqn : q ≤ n := le_trans (le_max_left _ _) hn
    have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
    let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF (p n) (hp n))
    let good : Set (QEdge n q → Bool) := {x | IsLocallyTreelike (indicatorToHypergraph x) (l n) δ}
    have hcompl := toOuterMeasure_toReal_add_compl μ good
    have hbad_markov : (μ.toOuterMeasure goodᶜ).toReal ≤
        (∑ x : QEdge n q → Bool, (μ x).toReal *
          ((by classical exact
            (Finset.univ.filter
              (fun v : Fin n ↦ ¬ IsTreelikeAt (indicatorToHypergraph x) v (l n))).card
            : ℕ) : ℝ)) / (δ * (n : ℝ)) :=
      prob_not_locallyTreelike_le_div μ indicatorToHypergraph (l n) hδ (by omega)
    have hexp_bad :
        (∑ x : QEdge n q → Bool, (μ x).toReal *
          ((by classical exact
            (Finset.univ.filter
              (fun v : Fin n ↦ ¬ IsTreelikeAt (indicatorToHypergraph x) v (l n))).card
            : ℕ) : ℝ)) ≤
        (n : ℝ) * (3 * ((l n + 2 : ℕ) : ℝ) ^ 3 * B ^ (2 * l n + 2) / ((n - 2 : ℕ) : ℝ)) := by
      classical
      have hswap :
          ∑ x : QEdge n q → Bool, (μ x).toReal *
            ((Finset.univ.filter
              (fun v : Fin n ↦ ¬ IsTreelikeAt (indicatorToHypergraph x) v (l n))).card : ℝ) =
          ∑ v : Fin n,
            (μ.toOuterMeasure {x | ¬ IsTreelikeAt (indicatorToHypergraph x) v (l n)}).toReal := by
        simp_rw [toOuterMeasure_toReal_eq_sum_ite]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by
          by_cases h : ¬ IsTreelikeAt (indicatorToHypergraph x) v (l n) <;>
            simp [Set.mem_ofPred_eq, h]
      rw [hswap]
      calc ∑ v : Fin n,
            (μ.toOuterMeasure {x | ¬ IsTreelikeAt (indicatorToHypergraph x) v (l n)}).toReal
          ≤ ∑ _v : Fin n,
              (3 * ((l n + 2 : ℕ) : ℝ) ^ 3 * B ^ (2 * l n + 2) / ((n - 2 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun v _ ↦
              er_prob_not_treelike_le hq hqn hn4 (p n) (hp n) hlam hmn v (l n)
        _ = (n : ℝ) * (3 * ((l n + 2 : ℕ) : ℝ) ^ 3 * B ^ (2 * l n + 2) / ((n - 2 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow_le : 3 * ((l n + 2 : ℕ) : ℝ) ^ 3 * B ^ (2 * l n + 2) ≤
        24 * B ^ 2 * Real.sqrt (n : ℝ) := by
      have hl2 : ((l n + 2 : ℕ) : ℝ) ^ 3 ≤ 8 * 8 ^ (l n) := by
        have h1 := add_two_le_two_mul_two_pow (l n)
        calc ((l n + 2 : ℕ) : ℝ) ^ 3 ≤ (2 * (2 : ℝ) ^ (l n)) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
          _ = 8 * ((2 : ℝ) ^ 3) ^ (l n) := by
              rw [mul_pow, ← pow_mul, mul_comm (l n) 3, pow_mul]; norm_num
          _ = 8 * 8 ^ (l n) := by norm_num
      have hC_pow : 8 ^ (l n) * B ^ (2 * l n) = C ^ (l n) := by
        simp only [C]
        rw [mul_pow, ← pow_mul, mul_comm 2 (l n)]
      have hC_sqrt : C ^ (l n) ≤ Real.sqrt (n : ℝ) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hC_pos : 0 < C := by linarith
        have h1 : C ^ (l n) = Real.exp ((l n : ℝ) * Real.log C) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hC_pos, mul_comm]
        have h2 : Real.sqrt (n : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, mul_comm]
        rw [h1, h2]
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hln hlogC.le
        have hsimp : 1 / (2 * Real.log C) * Real.log (n : ℝ) * Real.log C =
            (1 / 2 : ℝ) * Real.log (n : ℝ) := by field_simp [hlogC.ne']
        linarith
      calc 3 * ((l n + 2 : ℕ) : ℝ) ^ 3 * B ^ (2 * l n + 2)
          ≤ 3 * (8 * 8 ^ (l n)) * (B ^ (2 * l n) * B ^ 2) := by
            rw [pow_add]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 (by norm_num))
              (by positivity)
        _ = 24 * B ^ 2 * (8 ^ (l n) * B ^ (2 * l n)) := by ring
        _ = 24 * B ^ 2 * C ^ (l n) := by rw [hC_pow]
        _ ≤ 24 * B ^ 2 * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hC_sqrt (by positivity)
    have hbad_final : (μ.toOuterMeasure goodᶜ).toReal ≤
        K * (Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      refine hbad_markov.trans ?_
      calc (∑ x, (μ x).toReal * _) / (δ * (n : ℝ))
          ≤ ((n : ℝ) * (3 * ((l n + 2 : ℕ) : ℝ) ^ 3 * B ^ (2 * l n + 2) / ((n - 2 : ℕ) : ℝ))) /
              (δ * (n : ℝ)) :=
            div_le_div_of_nonneg_right hexp_bad (by positivity)
        _ = (3 * ((l n + 2 : ℕ) : ℝ) ^ 3 * B ^ (2 * l n + 2)) / (δ * ((n - 2 : ℕ) : ℝ)) := by
            field_simp [hn_pos.ne']
        _ ≤ (24 * B ^ 2 * Real.sqrt (n : ℝ)) / (δ * ((n - 2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hpow_le (by positivity)
        _ = K * (Real.sqrt (n : ℝ) / ((n - 2 : ℕ) : ℝ)) := by simp only [K]; ring
    linarith
  · filter_upwards with n
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact toOuterMeasure_le_one _ _)

end

end Papers.arxiv_2404_06087
