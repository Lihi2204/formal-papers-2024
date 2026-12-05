module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02021.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Probabilistic Constructions for Hypergraph Stepping Up

Formalizes Section 3.1 of Conlon–Fox–Gunby–He–Mubayi–Suk–Verstraëte (*On Off-Diagonal
Hypergraph Ramsey Numbers*, `arXiv:2404.02021`): finite Bernoulli product weights
(`bernoulliWeight`), `chernoff_lower_tail`, `krivelevich_disjoint_pairs_bound`,
`exists_pseudorandom_linear_triple_system` (`lem:steiner`), and
`exists_sparse_high_clique_graph` (`lem:cyclecomplete`).
-/

namespace Papers.arxiv_2404_02021

open Finset TauCeti.UniformHypergraph

public section

/-! ### 1. Finite Bernoulli Product Probability Toolbox -/

/-- Product Bernoulli probability weight on `E → Bool` with parameter `p`. -/
def bernoulliWeight {E : Type*} [Fintype E] (p : ℝ) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e then p else 1 - p

/-- Definitional unfolding of `bernoulliWeight`. -/
lemma bernoulliWeight_def {E : Type*} [Fintype E] (p : ℝ) (ω : E → Bool) :
    bernoulliWeight p ω = ∏ e : E, if ω e then p else 1 - p := by rfl

/-- Nonnegativity of `bernoulliWeight` when `p ∈ [0, 1]`. -/
theorem bernoulliWeight_nonneg {E : Type*} [Fintype E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : E → Bool) : 0 ≤ bernoulliWeight p ω :=
  Finset.prod_nonneg fun e _ ↦ by
    cases ω e <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- Total Bernoulli product weight across `E → Bool` equals `1`. -/
theorem sum_bernoulliWeight_eq_one {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) :
    ∑ ω : E → Bool, bernoulliWeight p ω = 1 :=
  (Fintype.prod_sum (fun (_ : E) (b : Bool) ↦ if b then p else 1 - p)).symm.trans <| by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
      Finset.prod_const_one]

private lemma sum_bernoulliWeight_fixed_aux {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (S : Finset E) (val : Bool) :
    ∑ ω : E → Bool with (∀ e ∈ S, ω e = val), bernoulliWeight p ω =
      (if val then p else 1 - p) ^ #S := by
  let g : E → Bool → ℝ := fun e b ↦ if e ∈ S ∧ b ≠ val then 0 else if b then p else 1 - p
  have hsum : ∑ ω : E → Bool with (∀ e ∈ S, ω e = val), bernoulliWeight p ω =
      ∑ ω : E → Bool, ∏ e : E, g e (ω e) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs with hω
    · rw [bernoulliWeight_def]; refine Finset.prod_congr rfl fun e _ ↦ ?_
      simp [g, show ¬(e ∈ S ∧ ω e ≠ val) from fun ⟨he, hne⟩ ↦ hne (hω e he)]
    · push Not at hω; rcases hω with ⟨e₀, he₀, hne₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [g, he₀, hne₀])).symm
  rw [hsum, ← Fintype.prod_sum]
  have hterm : ∀ e : E, ∑ b : Bool, g e b = if e ∈ S then (if val then p else 1 - p) else 1 :=
    fun e ↦ by rw [Fintype.sum_bool]; by_cases he : e ∈ S <;> cases val <;> simp [g, he]
  simp_rw [hterm]
  rw [← Finset.prod_filter (p := (· ∈ S)) (f := fun _ ↦ if val then p else 1 - p),
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]

/-- Weight of the cylinder event where all coordinates in `S` take value `true`. -/
theorem sum_bernoulliWeight_fixed_true {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (S : Finset E) :
    ∑ ω : E → Bool with (∀ e ∈ S, ω e = true), bernoulliWeight p ω = p ^ #S := by
  simpa using sum_bernoulliWeight_fixed_aux p S true

/-- Weight of the cylinder event where all coordinates in `S` take value `false`. -/
theorem sum_bernoulliWeight_fixed_false {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (S : Finset E) :
    ∑ ω : E → Bool with (∀ e ∈ S, ω e = false), bernoulliWeight p ω = (1 - p) ^ #S := by
  simpa using sum_bernoulliWeight_fixed_aux p S false

/-- Combined cylinder-event formula for `true` and `false` fixings on `S : Finset E`. -/
theorem sum_bernoulliWeight_fixed {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (S : Finset E) :
    (∑ ω : E → Bool with (∀ e ∈ S, ω e = true), bernoulliWeight p ω = p ^ #S) ∧
    (∑ ω : E → Bool with (∀ e ∈ S, ω e = false), bernoulliWeight p ω = (1 - p) ^ #S) :=
  ⟨sum_bernoulliWeight_fixed_true p S, sum_bernoulliWeight_fixed_false p S⟩

private lemma exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2)
  have hf_hd : ∀ t : ℝ, HasDerivAt f (-Real.exp (-t) - (-1 + t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hs : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2 using 1
      · ext s; simp [sq]
      · ring
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add hs using 1; ring
    exact h1.sub h2
  have hfx := antitone_of_deriv_nonpos (fun t ↦ (hf_hd t).differentiableAt)
    (fun t ↦ by rw [(hf_hd t).deriv]; linarith [Real.one_sub_le_exp_neg t]) hx
  have hf0 : f 0 = 0 := by simp [f]
  dsimp [f] at hfx hf0; linarith

/-- Elementary multiplicative Chernoff lower-tail bound for a subset sum on `E → Bool`. -/
theorem chernoff_lower_tail {E : Type*} [Fintype E] [DecidableEq E]
    (A : Finset E) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ ω ∈ @Finset.filter (E → Bool)
        (fun ω ↦ (#(A.filter fun e ↦ ω e = true) : ℝ) ≤ (1 - δ) * (p * #A))
        (Classical.decPred _) Finset.univ, bernoulliWeight p ω ≤
      Real.exp (-δ ^ 2 * (p * #A) / 2) := by
  classical
  let X : (E → Bool) → ℕ := fun ω ↦ #(A.filter fun e ↦ ω e = true)
  let μ : ℝ := p * #A; have hw := bernoulliWeight_nonneg hp0 hp1 (E := E)
  have hsum_le : ∑ ω : E → Bool with (X ω : ℝ) ≤ (1 - δ) * μ, bernoulliWeight p ω ≤
      Real.exp (δ * (1 - δ) * μ) *
        ∑ ω : E → Bool, bernoulliWeight p ω * Real.exp (-δ * (X ω : ℝ)) := by
    have hterm : ∀ ω ∈ (Finset.univ : Finset (E → Bool)).filter (fun ω ↦ (X ω : ℝ) ≤ (1 - δ) * μ),
        bernoulliWeight p ω ≤
          Real.exp (δ * (1 - δ) * μ) * (bernoulliWeight p ω * Real.exp (-δ * (X ω : ℝ))) := by
      intro ω hω
      have hmul := mul_le_mul_of_nonneg_left
        (Real.one_le_exp (mul_nonneg hδ0.le (sub_nonneg.mpr (Finset.mem_filter.mp hω).2))) (hw ω)
      calc bernoulliWeight p ω
          ≤ bernoulliWeight p ω * Real.exp (δ * ((1 - δ) * μ - (X ω : ℝ))) := by linarith
        _ = _ := by
            rw [show δ * ((1 - δ) * μ - (X ω : ℝ)) = δ * (1 - δ) * μ + -δ * (X ω : ℝ) by ring,
              Real.exp_add]; ring
    exact (Finset.sum_le_sum hterm).trans <| (Finset.mul_sum _ _ _).symm.le.trans <|
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun ω _ _ ↦ mul_nonneg (hw ω) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hmgf : ∑ ω : E → Bool, bernoulliWeight p ω * Real.exp (-δ * (X ω : ℝ)) ≤
      Real.exp (μ * (Real.exp (-δ) - 1)) := by
    let g : E → Bool → ℝ := fun e b ↦ if b then (if e ∈ A then p * Real.exp (-δ) else p) else 1 - p
    have hexp_eq : ∀ ω : E → Bool,
        bernoulliWeight p ω * Real.exp (-δ * (X ω : ℝ)) = ∏ e : E, g e (ω e) := fun ω ↦ by
      have h1 : X ω = ∑ e : E, if e ∈ A ∧ ω e = true then 1 else 0 := by
        simp only [X, ← Finset.card_filter]; congr 1; ext e; simp
      have hXsum : (X ω : ℝ) = ∑ e : E, if e ∈ A ∧ ω e = true then (1 : ℝ) else 0 := by
        rw [h1, Nat.cast_sum]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      have hexp_prod : Real.exp (-δ * (X ω : ℝ)) =
          ∏ e : E, if e ∈ A ∧ ω e = true then Real.exp (-δ) else 1 := by
        rw [hXsum, Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_congr rfl fun e _ ↦ by split_ifs <;> simp
      rw [bernoulliWeight_def, hexp_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun e _ ↦ by cases ω e <;> by_cases he : e ∈ A <;> simp [g, he]
    simp_rw [hexp_eq]; rw [← Fintype.prod_sum]
    have hfactor : ∀ e : E, ∑ b : Bool, g e b ≤
        Real.exp (if e ∈ A then p * (Real.exp (-δ) - 1) else 0) := fun e ↦ by
      rw [Fintype.sum_bool]; by_cases he : e ∈ A
      · simp only [g, he, ↓reduceIte, Bool.false_eq_true]
        rw [show p * Real.exp (-δ) + (1 - p) = p * (Real.exp (-δ) - 1) + 1 by ring]
        exact Real.add_one_le_exp _
      · simp [g, he]
    have hnonneg : ∀ e : E, 0 ≤ ∑ b : Bool, g e b := fun e ↦ by
      rw [Fintype.sum_bool]; by_cases he : e ∈ A <;> simp only [g, he, ↓reduceIte,
        Bool.false_eq_true]
      · linarith [mul_nonneg hp0 (Real.exp_pos (-δ)).le]
      · linarith
    calc ∏ e : E, ∑ b : Bool, g e b
        ≤ ∏ e : E, Real.exp (if e ∈ A then p * (Real.exp (-δ) - 1) else 0) :=
          Finset.prod_le_prod₀ (fun e _ ↦ hnonneg e) (fun e _ ↦ hfactor e)
      _ = Real.exp (∑ e : E, if e ∈ A then p * (Real.exp (-δ) - 1) else 0) := by rw [Real.exp_sum]
      _ = Real.exp (μ * (Real.exp (-δ) - 1)) := by
          congr 1; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]; dsimp [μ]; ring
  have hexp_comb := mul_le_mul_of_nonneg_left
    (by linarith [exp_neg_le_one_sub_add_sq_div_two hδ0.le] : Real.exp (-δ) - 1 ≤ -δ + δ ^ 2 / 2)
    (mul_nonneg hp0 (Nat.cast_nonneg #A))
  exact (hsum_le.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)).trans <|
    (Real.exp_add _ _).symm.le.trans (Real.exp_le_exp.mpr (by linarith))

/-- Maximum cardinality of a pairwise-disjoint active subfamily of `𝒞`. -/
def maxDisjointCopies {E : Type*} [DecidableEq E]
    (𝒞 : Finset (Finset E)) (ω : E → Bool) : ℕ :=
  (𝒞.powerset.filter fun 𝒟 ↦
    (∀ b₁ ∈ 𝒟, ∀ b₂ ∈ 𝒟, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧
    ∀ b ∈ 𝒟, ∀ e ∈ b, ω e = true).sup Finset.card

/-- Definitional unfolding of `maxDisjointCopies`. -/
lemma maxDisjointCopies_def {E : Type*} [DecidableEq E]
    (𝒞 : Finset (Finset E)) (ω : E → Bool) :
    maxDisjointCopies 𝒞 ω =
      (𝒞.powerset.filter fun 𝒟 ↦
        (∀ b₁ ∈ 𝒟, ∀ b₂ ∈ 𝒟, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧
        ∀ b ∈ 𝒟, ∀ e ∈ b, ω e = true).sup Finset.card := by rfl

private lemma maxDisjointCopies_eq_sup {E : Type*} [DecidableEq E]
    (𝒞 : Finset (Finset E)) (ω : E → Bool) (P : Finset (Finset E) → Prop) [DecidablePred P]
    (hP : ∀ 𝒟, P 𝒟 ↔
      (∀ b₁ ∈ 𝒟, ∀ b₂ ∈ 𝒟, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧ ∀ b ∈ 𝒟, ∀ e ∈ b, ω e = true) :
    maxDisjointCopies 𝒞 ω = (𝒞.powerset.filter P).sup Finset.card := by
  rw [maxDisjointCopies_def]; congr 1; ext 𝒟; simp only [Finset.mem_filter, hP]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α]
    (s : Finset β) (f : β → Finset α) {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∑ a ∈ s.biUnion f, w a ≤ ∑ b ∈ s, ∑ a ∈ f b, w a := by
  have hterm : ∀ a ∈ s.biUnion f, w a ≤ ∑ b ∈ s, if a ∈ f b then w a else 0 := fun a ha ↦ by
    rcases Finset.mem_biUnion.mp ha with ⟨b₀, hb₀, hab₀⟩
    exact (by simp [hab₀] : w a = if a ∈ f b₀ then w a else 0).le.trans <|
      Finset.single_le_sum (f := fun b ↦ if a ∈ f b then w a else 0)
        (fun b _ ↦ by split_ifs <;> [exact hw a; rfl]) hb₀
  exact (Finset.sum_le_sum hterm).trans <| Finset.sum_comm.le.trans <|
    (Finset.sum_congr rfl fun b hb ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨b, hb, h⟩, h⟩⟩).le

private lemma krivelevich_cover {E : Type*} [Fintype E] [DecidableEq E]
    (𝒞 : Finset (Finset E)) (m : ℕ) :
    let good𝒟 := (𝒞.powersetCard m).filter fun 𝒟 ↦
      ∀ b₁ ∈ 𝒟, ∀ b₂ ∈ 𝒟, b₁ ≠ b₂ → Disjoint b₁ b₂
    (Finset.univ : Finset (E → Bool)).filter (fun ω ↦ m ≤ maxDisjointCopies 𝒞 ω) ⊆
      good𝒟.biUnion fun 𝒟 ↦
        (Finset.univ : Finset (E → Bool)).filter fun ω ↦ ∀ e ∈ 𝒟.biUnion id, ω e = true := by
  classical
  intro good𝒟 ω hω
  let P : Finset (Finset E) → Prop := fun 𝒟 ↦
    (∀ b₁ ∈ 𝒟, ∀ b₂ ∈ 𝒟, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧ ∀ b ∈ 𝒟, ∀ e ∈ b, ω e = true
  have hmZ : m ≤ (𝒞.powerset.filter P).sup Finset.card := by
    rw [← maxDisjointCopies_eq_sup 𝒞 ω P fun _ ↦ Iff.rfl]; exact (Finset.mem_filter.mp hω).2
  obtain ⟨𝒟₀, h𝒟₀mem, h𝒟₀eq⟩ := Finset.exists_mem_eq_sup (𝒞.powerset.filter P)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [P]⟩⟩
    Finset.card
  obtain ⟨𝒟, h𝒟sub, h𝒟card⟩ := Finset.exists_subset_card_eq (hmZ.trans_eq h𝒟₀eq)
  rcases Finset.mem_filter.mp h𝒟₀mem with ⟨h𝒟₀pow, h𝒟₀disj, h𝒟₀act⟩
  exact Finset.mem_biUnion.mpr ⟨𝒟, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨h𝒟sub.trans (Finset.mem_powerset.mp h𝒟₀pow), h𝒟card⟩,
    fun b₁ hb₁ b₂ hb₂ hne ↦ h𝒟₀disj b₁ (h𝒟sub hb₁) b₂ (h𝒟sub hb₂) hne⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦
      let ⟨b, hb, heb⟩ := Finset.mem_biUnion.mp he; h𝒟₀act b (h𝒟sub hb) e heb⟩⟩

/-- Elementary Krivelevich upper tail for the maximum number of pairwise-disjoint active pairs. -/
theorem krivelevich_disjoint_pairs_bound {E : Type*} [Fintype E] [DecidableEq E]
    (𝒞 : Finset (Finset E)) (h𝒞 : ∀ b ∈ 𝒞, #b = 2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ ω : E → Bool with m ≤ maxDisjointCopies 𝒞 ω, bernoulliWeight p ω ≤
      (Real.exp 1 * ((#𝒞 : ℝ) * p ^ 2) / (m : ℝ)) ^ m := by
  let good𝒟 := (𝒞.powersetCard m).filter fun 𝒟 ↦
    ∀ b₁ ∈ 𝒟, ∀ b₂ ∈ 𝒟, b₁ ≠ b₂ → Disjoint b₁ b₂
  have hterm_eq : ∀ 𝒟 ∈ good𝒟,
      ∑ ω : E → Bool with (∀ e ∈ 𝒟.biUnion id, ω e = true), bernoulliWeight p ω =
        (p ^ 2) ^ m := fun 𝒟 h𝒟 ↦ by
    rcases Finset.mem_filter.mp h𝒟 with ⟨h𝒟pow, h𝒟disj⟩
    rcases Finset.mem_powersetCard.mp h𝒟pow with ⟨h𝒟𝒞, h𝒟card⟩
    have hcard_union : #(𝒟.biUnion fun b ↦ b) = 2 * m := by
      rw [Finset.card_biUnion fun b₁ hb₁ b₂ hb₂ hne ↦ h𝒟disj b₁ hb₁ b₂ hb₂ hne,
        Finset.sum_congr rfl fun b hb ↦ h𝒞 b (h𝒟𝒞 hb), Finset.sum_const, h𝒟card, smul_eq_mul,
        mul_comm]
    rw [sum_bernoulliWeight_fixed_true, show #(𝒟.biUnion id) = 2 * m from hcard_union, pow_mul]
  have hsum_le : ∑ ω : E → Bool with m ≤ maxDisjointCopies 𝒞 ω, bernoulliWeight p ω ≤
      ((#𝒞).choose m : ℝ) * (p ^ 2) ^ m := by
    have hcard_good : (#good𝒟 : ℝ) ≤ ((#𝒞).choose m : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
        (Finset.card_powersetCard m 𝒞)
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (krivelevich_cover 𝒞 m)
      fun ω _ _ ↦ bernoulliWeight_nonneg hp0 hp1 ω).trans
      (sum_biUnion_le_of_nonneg good𝒟 _ (bernoulliWeight_nonneg hp0 hp1))).trans <|
      (by rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul] :
        ∑ 𝒟 ∈ good𝒟, ∑ ω : E → Bool with (∀ e ∈ 𝒟.biUnion id, ω e = true), bernoulliWeight p ω =
          (#good𝒟 : ℝ) * (p ^ 2) ^ m).le.trans
      (mul_le_mul_of_nonneg_right hcard_good (pow_nonneg (sq_nonneg p) m))
  have hchoose_le : ((#𝒞).choose m : ℝ) ≤ (#𝒞 : ℝ) ^ m / (m.factorial : ℝ) := by
    have hnat : (#𝒞).choose m * m.factorial ≤ (#𝒞) ^ m := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow #𝒞 m
    rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos m)]; exact_mod_cast hnat
  have hfact_exp : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m :=
    (Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  calc _ ≤ ((#𝒞 : ℝ) ^ m / (m.factorial : ℝ)) * (p ^ 2) ^ m :=
        hsum_le.trans (mul_le_mul_of_nonneg_right hchoose_le (pow_nonneg (sq_nonneg p) m))
    _ = ((#𝒞 : ℝ) * p ^ 2 / (m : ℝ)) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
        rw [div_pow, mul_pow]; field_simp [hm_pos.ne']
    _ ≤ ((#𝒞 : ℝ) * p ^ 2 / (m : ℝ)) ^ m * (Real.exp 1) ^ m :=
        mul_le_mul_of_nonneg_left hfact_exp (pow_nonneg (div_nonneg (by positivity) hm_pos.le) m)
    _ = (Real.exp 1 * ((#𝒞 : ℝ) * p ^ 2) / (m : ℝ)) ^ m := by rw [← mul_pow]; congr 1; ring

private lemma exists_not_bad_of_sum_lt_one {E : Type*} [Fintype E] [DecidableEq E]
    {p : ℝ} {P : (E → Bool) → Prop} [DecidablePred P]
    (hP : ∑ ω : E → Bool with P ω, bernoulliWeight p ω < 1) : ∃ ω : E → Bool, ¬ P ω := by
  by_contra hall; push Not at hall
  have : ∑ ω : E → Bool with P ω, bernoulliWeight p ω = 1 :=
    (Finset.filter_true_of_mem fun ω _ ↦ hall ω) ▸ sum_bernoulliWeight_eq_one p
  linarith

private lemma sum_filter_iff {α : Type*} [Fintype α] {w : α → ℝ} {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ a, P a ↔ Q a) :
    ∑ a : α with P a, w a = ∑ a : α with Q a, w a :=
  Finset.sum_congr (Finset.ext fun a ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hPQ]) fun _ _ ↦ rfl

private lemma sum_filter_or_le {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    ∑ a : α with P a ∨ Q a, w a ≤ (∑ a : α with P a, w a) + ∑ a : α with Q a, w a := by
  classical
  have := Finset.sum_union_inter (s₁ := Finset.univ.filter P) (s₂ := Finset.univ.filter Q) (f := w)
  have : 0 ≤ ∑ a ∈ (Finset.univ.filter P) ∩ (Finset.univ.filter Q), w a :=
    Finset.sum_nonneg fun a _ ↦ hw a
  rw [show (Finset.univ.filter fun a ↦ P a ∨ Q a) = (Finset.univ.filter P) ∪ (Finset.univ.filter Q)
    by ext a; simp]; linarith

private lemma sum_filter_exists_le_card_mul {α β : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (s : Finset β) (P : β → α → Prop) [∀ b, DecidablePred (P b)]
    [DecidablePred fun a ↦ ∃ b ∈ s, P b a] {B : ℝ}
    (hB : ∀ b ∈ s, ∑ a : α with P b a, w a ≤ B) :
    ∑ a : α with (∃ b ∈ s, P b a), w a ≤ (#s : ℝ) * B := by
  classical
  rw [show (Finset.univ.filter fun a ↦ ∃ b ∈ s, P b a) =
    s.biUnion fun b ↦ Finset.univ.filter (P b) by ext a; simp]
  exact (sum_biUnion_le_of_nonneg s _ hw).trans <|
    (Finset.sum_le_sum hB).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

private lemma sum_bernoulliWeight_fixed_true_le {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (T : Finset E) (P : (E → Bool) → Prop) [DecidablePred P]
    (hP : ∀ ω, P ω ↔ ∀ e ∈ T, ω e = true) :
    ∑ ω : E → Bool with P ω, bernoulliWeight p ω ≤ p ^ #T := by
  rw [sum_filter_iff hP, sum_bernoulliWeight_fixed_true]

private lemma real_two_mul_choose_two {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero] at h
    have hf : Nat.factorial 2 = 2 := rfl; rw [hf] at h; nlinarith [show n - 0 = n by omega]
  have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
  push_cast [hn] at hcast; exact hcast

private lemma real_choose_two_ge {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
  have := real_two_mul_choose_two (by omega : 1 ≤ n)
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma real_choose_three_ge {n : ℕ} (hn : 6 ≤ n) : (n : ℝ) ^ 3 / 12 ≤ (n.choose 3 : ℝ) := by
  have hnat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_zero] at h
    have hf : Nat.factorial 3 = 6 := rfl; rw [hf] at h; nlinarith [show n - 0 = n by omega]
  have hcast : ((6 * n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  push_cast [hn1, hn2] at hcast
  have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma two_mul_exp_neg_four_lt : 2 * Real.exp (-4 : ℝ) < 1 / 4 := by
  have h4 : (8 : ℝ) < Real.exp 4 :=
    ((by norm_num : (8 : ℝ) < (2.71 : ℝ) ^ 4).trans (pow_lt_pow_left₀
      (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num))).trans_eq
      (by rw [← Real.exp_nat_mul]; norm_num)
  rw [Real.exp_neg, show 2 * (Real.exp 4)⁻¹ = 2 / Real.exp 4 by ring,
    div_lt_iff₀ (Real.exp_pos 4)]; linarith

private lemma choose_le_exp_mul_log {k : ℕ} (hkpos : (0 : ℝ) < (k : ℝ)) (s : ℕ) :
    (k.choose s : ℝ) ≤ Real.exp ((s : ℝ) * Real.log (k : ℝ)) :=
  (by exact_mod_cast Nat.choose_le_pow k s : (k.choose s : ℝ) ≤ (k : ℝ) ^ s).trans_eq <| by
    rw [Real.exp_nat_mul, Real.exp_log hkpos]

private lemma card_powersetCard_le_exp_mul_log {k : ℕ} (hkpos : (0 : ℝ) < (k : ℝ)) (s : ℕ) :
    (#((Finset.univ : Finset (Fin k)).powersetCard s) : ℝ) ≤
      Real.exp ((s : ℝ) * Real.log (k : ℝ)) := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact choose_le_exp_mul_log hkpos s

private lemma exp_mul_two_exp_neg_add_four_lt (x : ℝ) :
    Real.exp x * (2 * Real.exp (-(x + 4))) < 1 / 4 :=
  (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring :
    Real.exp x * (2 * Real.exp (-(x + 4))) = 2 * Real.exp (-4 : ℝ)) ▸ two_mul_exp_neg_four_lt

/-! ### 2. Pseudorandom Linear Triple System (`lem:steiner`) -/

/-- The three pseudorandomness properties of a linear $3$-uniform hypergraph on `Fin k`
required for the hypergraph stepping-up construction. -/
def IsPseudorandomLinearTripleSystem (k : ℕ) (F : TauCeti.UniformHypergraph 3 (Fin k)) : Prop :=
  F.IsLinear ∧
  (∀ S : Finset (Fin k), (k : ℝ) ^ ((3 : ℝ) / 5) ≤ (#S : ℝ) → ∃ e ∈ F.edges, e ⊆ S) ∧
  (∀ S T : Finset (Fin k), Disjoint S T → (k : ℝ) / 4 < (#(S ∪ T) : ℝ) →
    (Real.log (k : ℝ)) ^ 2 < (#S : ℝ) →
    (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < (#T : ℝ) →
    ∃ e ∈ F.edges, #(e ∩ S) = 1 ∧ #(e ∩ T) = 2) ∧
  (∀ (t : ℕ) (A : Fin t → Finset (Fin k)) (S : Finset (Fin k)),
    (∀ i, Disjoint (A i) S) → (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
    (k : ℝ) / 4 < (#S : ℝ) →
    (∀ i, (#(A i) : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ)) →
    (k : ℝ) / (16 * Real.log (k : ℝ)) ≤
      (#((Finset.univ : Finset (Fin t)).biUnion A) : ℝ) →
    ((#S : ℝ) / (500 * (k : ℝ))) *
        (∑ i : Fin t, ∑ j : Fin t, (#(A i) : ℝ) * (#(A j) : ℝ)) ≤
      (#(F.edges.filter fun e ↦ #(e ∩ S) = 1 ∧
        ∃ i j : Fin t, i ≠ j ∧ #(e ∩ A i) = 1 ∧ #(e ∩ A j) = 1) : ℝ))

/-- Definitional characterization of `IsPseudorandomLinearTripleSystem`. -/
lemma isPseudorandomLinearTripleSystem_iff (k : ℕ)
    (F : TauCeti.UniformHypergraph 3 (Fin k)) :
    IsPseudorandomLinearTripleSystem k F ↔
      F.IsLinear ∧
      (∀ S : Finset (Fin k), (k : ℝ) ^ ((3 : ℝ) / 5) ≤ (#S : ℝ) → ∃ e ∈ F.edges, e ⊆ S) ∧
      (∀ S T : Finset (Fin k), Disjoint S T → (k : ℝ) / 4 < (#(S ∪ T) : ℝ) →
        (Real.log (k : ℝ)) ^ 2 < (#S : ℝ) →
        (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < (#T : ℝ) →
        ∃ e ∈ F.edges, #(e ∩ S) = 1 ∧ #(e ∩ T) = 2) ∧
      (∀ (t : ℕ) (A : Fin t → Finset (Fin k)) (S : Finset (Fin k)),
        (∀ i, Disjoint (A i) S) → (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
        (k : ℝ) / 4 < (#S : ℝ) →
        (∀ i, (#(A i) : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ)) →
        (k : ℝ) / (16 * Real.log (k : ℝ)) ≤
          (#((Finset.univ : Finset (Fin t)).biUnion A) : ℝ) →
        ((#S : ℝ) / (500 * (k : ℝ))) *
            (∑ i : Fin t, ∑ j : Fin t, (#(A i) : ℝ) * (#(A j) : ℝ)) ≤
          (#(F.edges.filter fun e ↦ #(e ∩ S) = 1 ∧
            ∃ i j : Fin t, i ≠ j ∧ #(e ∩ A i) = 1 ∧ #(e ∩ A j) = 1) : ℝ)) := by
  rfl

private abbrev Triple (k : ℕ) := {e : Finset (Fin k) // #e = 3}

private def allBadPairs (k : ℕ) : Finset (Finset (Triple k)) :=
  ((Finset.univ : Finset (Triple k)).powersetCard 2).filter fun b ↦
    ∃ e₁ ∈ b, ∃ e₂ ∈ b, e₁ ≠ e₂ ∧ #(e₁.1 ∩ e₂.1) = 2

private def touchingBadPairs (k : ℕ) (𝒜 : Finset (Triple k)) :
    Finset (Finset (Triple k)) :=
  (allBadPairs k).filter fun b ↦ ∃ e ∈ b, e ∈ 𝒜

private lemma card_touchingBadPairs_le (k : ℕ) (𝒜 : Finset (Triple k)) :
    #(touchingBadPairs k 𝒜) ≤ 3 * k * #𝒜 := by
  let f : Triple k × Finset (Fin k) × Fin k → Finset (Triple k) := fun ⟨e₁, p, v⟩ ↦
    if h : #(p ∪ {v}) = 3 then {e₁, ⟨p ∪ {v}, h⟩} else ∅
  let dom : Finset (Triple k × Finset (Fin k) × Fin k) := 𝒜.biUnion fun e₁ ↦
    (e₁.1.powersetCard 2).biUnion fun p ↦ (Finset.univ : Finset (Fin k)).image fun v ↦ (e₁, p, v)
  have hsub : touchingBadPairs k 𝒜 ⊆ dom.image f := fun b hb ↦ by
    rcases Finset.mem_filter.mp hb with ⟨hb_all, e₁, he₁b, he₁𝒜⟩
    rcases Finset.mem_filter.mp hb_all with ⟨hb_pow, u, hub, w, hwb, huw, hinter⟩
    have hb_eq_uw : b = {u, w} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
      (by rw [(Finset.mem_powersetCard.mp hb_pow).2, Finset.card_pair huw])).symm
    have ⟨e₂, hb_eq, hinter12⟩ : ∃ e₂ : Triple k, b = {e₁, e₂} ∧ #(e₁.1 ∩ e₂.1) = 2 := by
      rw [hb_eq_uw] at he₁b; simp only [Finset.mem_insert, Finset.mem_singleton] at he₁b
      rcases he₁b with rfl | rfl
      · exact ⟨w, hb_eq_uw, hinter⟩
      · exact ⟨u, by rw [hb_eq_uw, Finset.pair_comm], by rwa [Finset.inter_comm]⟩
    let p := e₁.1 ∩ e₂.1
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show #(e₂.1 \ p) = 1 by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, e₂.2, hinter12])
    have he₂_eq : p ∪ {v} = e₂.1 := by
      rw [← hv, Finset.union_sdiff_of_subset Finset.inter_subset_right]
    refine Finset.mem_image.mpr ⟨(e₁, p, v), Finset.mem_biUnion.mpr ⟨e₁, he₁𝒜,
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hinter12⟩,
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩⟩, ?_⟩
    have hcard3 : #(p ∪ {v}) = 3 := by rw [he₂_eq, e₂.2]
    have hsub_eq : (⟨p ∪ {v}, hcard3⟩ : Triple k) = e₂ := Subtype.ext he₂_eq
    simp only [f, hcard3, ↓reduceDIte, hsub_eq, hb_eq]
  have hdom_card : #dom ≤ 3 * k * #𝒜 := by
    calc #dom ≤ ∑ e₁ ∈ 𝒜, #((e₁.1.powersetCard 2).biUnion fun p ↦
          (Finset.univ : Finset (Fin k)).image fun v ↦ (e₁, p, v)) := Finset.card_biUnion_le
      _ ≤ ∑ e₁ ∈ 𝒜, ∑ _p ∈ e₁.1.powersetCard 2, k := Finset.sum_le_sum fun _ _ ↦
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
            Finset.card_image_le.trans (by simp))
      _ = ∑ e₁ ∈ 𝒜, 3 * k := Finset.sum_congr rfl fun e₁ _ ↦ by
          rw [Finset.sum_const, Finset.card_powersetCard, e₁.2, smul_eq_mul]; norm_num
      _ = 3 * k * #𝒜 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hdom_card)

private lemma exists_linear_pruning (k : ℕ) (ω : Triple k → Bool) :
    ∃ F : TauCeti.UniformHypergraph 3 (Fin k), F.IsLinear ∧
      ∀ 𝒜 : Finset (Triple k), #(𝒜.filter fun e ↦ ω e = true) ≤
        #(𝒜.filter fun e ↦ e.1 ∈ F.edges) + 2 * maxDisjointCopies (touchingBadPairs k 𝒜) ω := by
  classical
  let fam : Finset (Finset (Finset (Triple k))) := (allBadPairs k).powerset.filter fun 𝒟 ↦
    (∀ b₁ ∈ 𝒟, ∀ b₂ ∈ 𝒟, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧ ∀ b ∈ 𝒟, ∀ e ∈ b, ω e = true
  obtain ⟨𝒟₀, h𝒟₀mem, h𝒟₀max⟩ := Finset.exists_mem_eq_sup fam ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩ Finset.card
  rcases Finset.mem_filter.mp h𝒟₀mem with ⟨h𝒟₀pow, h𝒟₀disj, h𝒟₀act⟩
  have h𝒟₀sub : 𝒟₀ ⊆ allBadPairs k := Finset.mem_powerset.mp h𝒟₀pow
  let F : TauCeti.UniformHypergraph 3 (Fin k) :=
    { edges := ((Finset.univ : Finset (Triple k)).filter fun e ↦
        ω e = true ∧ ∀ b ∈ 𝒟₀, e ∉ b).image Subtype.val
      edge_card := fun _ he ↦ by rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩; exact t.2 }
  have hlin : F.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one]
    intro e₁ he₁ e₂ he₂ hne; by_contra hgt; push Not at hgt
    rcases Finset.mem_image.mp he₁ with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨t₂, ht₂, rfl⟩
    rcases Finset.mem_filter.mp ht₁ with ⟨_, hω₁, hnot₁⟩
    rcases Finset.mem_filter.mp ht₂ with ⟨_, hω₂, hnot₂⟩
    have htne : t₁ ≠ t₂ := fun h ↦ hne (congrArg Subtype.val h)
    have hinter_le : #(t₁.1 ∩ t₂.1) ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq t₁.2
    have hinter_ne3 : #(t₁.1 ∩ t₂.1) ≠ 3 := fun h3 ↦ hne <|
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [t₁.2, h3])).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [t₂.2, h3]))
    let b₀ : Finset (Triple k) := {t₁, t₂}
    have hb₀_all : b₀ ∈ allBadPairs k := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair htne⟩, t₁, by simp [b₀], t₂, by simp [b₀], htne,
      by omega⟩
    have hb₀_disj : ∀ b ∈ 𝒟₀, Disjoint b₀ b :=
      fun b hb ↦ Finset.disjoint_left.mpr fun x hxb₀ hxb ↦ by
      simp only [b₀, Finset.mem_insert, Finset.mem_singleton] at hxb₀
      rcases hxb₀ with rfl | rfl <;> [exact hnot₁ b hb hxb; exact hnot₂ b hb hxb]
    have hins_mem : insert b₀ 𝒟₀ ∈ fam := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hb₀_all, h𝒟₀sub⟩),
        fun b₁ hb₁ b₂ hb₂ hbne ↦ by
          simp only [Finset.mem_insert] at hb₁ hb₂
          rcases hb₁ with rfl | hb₁ <;> rcases hb₂ with rfl | hb₂ <;> first
            | exact absurd rfl hbne | exact hb₀_disj b₂ hb₂ | exact (hb₀_disj b₁ hb₁).symm
            | exact h𝒟₀disj b₁ hb₁ b₂ hb₂ hbne,
        fun b hb e heb ↦ by
          simp only [Finset.mem_insert] at hb; rcases hb with rfl | hb
          · simp only [b₀, Finset.mem_insert, Finset.mem_singleton] at heb
            rcases heb with rfl | rfl <;> assumption
          · exact h𝒟₀act b hb e heb⟩
    have hle : #(insert b₀ 𝒟₀) ≤ #𝒟₀ := h𝒟₀max ▸ Finset.le_sup (f := Finset.card) hins_mem
    rw [Finset.card_insert_of_notMem fun hb₀in ↦ hnot₁ b₀ hb₀in (by simp [b₀])] at hle; omega
  refine ⟨F, hlin, fun 𝒜 ↦ ?_⟩
  let 𝒟𝒜 := 𝒟₀.filter fun b ↦ ∃ e ∈ b, e ∈ 𝒜
  have hdiff_sub : (𝒜.filter fun e ↦ ω e = true) \ (𝒜.filter fun e ↦ e.1 ∈ F.edges) ⊆
      𝒟𝒜.biUnion id := fun e he ↦ by
    rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
    rcases Finset.mem_filter.mp he1 with ⟨he𝒜, hωe⟩
    have hex : ∃ b ∈ 𝒟₀, e ∈ b := by
      by_contra hall; push Not at hall
      exact he2 (Finset.mem_filter.mpr ⟨he𝒜, Finset.mem_image.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωe, hall⟩, rfl⟩⟩)
    rcases hex with ⟨b, hb, heb⟩
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, e, heb, he𝒜⟩, heb⟩
  have h𝒟𝒜_card_le : #𝒟𝒜 ≤ maxDisjointCopies (touchingBadPairs k 𝒜) ω := by
    let P : Finset (Finset (Triple k)) → Prop := fun 𝒟 ↦
      (∀ b₁ ∈ 𝒟, ∀ b₂ ∈ 𝒟, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧ ∀ b ∈ 𝒟, ∀ e ∈ b, ω e = true
    rw [maxDisjointCopies_eq_sup (touchingBadPairs k 𝒜) ω P fun _ ↦ Iff.rfl]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      fun b hb ↦ let ⟨hb0, ht⟩ := Finset.mem_filter.mp hb; Finset.mem_filter.mpr ⟨h𝒟₀sub hb0, ht⟩,
      fun b₁ hb₁ b₂ hb₂ ↦ h𝒟₀disj b₁ (Finset.mem_filter.mp hb₁).1 b₂ (Finset.mem_filter.mp hb₂).1,
      fun b hb ↦ h𝒟₀act b (Finset.mem_filter.mp hb).1⟩)
  have hbiUnion_le : #(𝒟𝒜.biUnion id) ≤ 2 * #𝒟𝒜 := by
    refine Finset.card_biUnion_le.trans ?_; dsimp only [id_eq]
    rw [Finset.sum_congr rfl fun b hb ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp
      (h𝒟₀sub (Finset.mem_filter.mp hb).1)).1).2, Finset.sum_const, smul_eq_mul, mul_comm]
  have := Finset.card_le_card_sdiff_add_card
    (s := 𝒜.filter fun e ↦ ω e = true) (t := 𝒜.filter fun e ↦ e.1 ∈ F.edges)
  have := (Finset.card_le_card hdiff_sub).trans
    (hbiUnion_le.trans (Nat.mul_le_mul_left 2 h𝒟𝒜_card_le))
  omega

private noncomputable abbrev steinerP (k : ℕ) : ℝ := 1 / (80 * (k : ℝ))

private abbrev badFamily (k : ℕ) (𝒜 : Finset (Triple k)) (ω : Triple k → Bool) : Prop :=
  (#(𝒜.filter fun e ↦ ω e = true) : ℝ) -
    2 * (maxDisjointCopies (touchingBadPairs k 𝒜) ω : ℝ) ≤ (2 / 5 : ℝ) * (steinerP k * #𝒜)

private lemma steinerP_bounds {k : ℕ} (hk : 1 ≤ k) : 0 ≤ steinerP k ∧ steinerP k ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

private lemma bad_family_weight_le {k : ℕ} (hk : 1 ≤ k) {𝒜 : Finset (Triple k)} (h𝒜 : 𝒜.Nonempty)
    (P : (Triple k → Bool) → Prop) [DecidablePred P] (hP : ∀ ω, P ω ↔ badFamily k 𝒜 ω) :
    ∑ ω : Triple k → Bool with P ω, bernoulliWeight (steinerP k) ω ≤
      2 * Real.exp (-(steinerP k * #𝒜) / 50) := by
  classical
  let p : ℝ := steinerP k; obtain ⟨hp0, hp1⟩ := steinerP_bounds hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h𝒜pos : (0 : ℝ) < (#𝒜 : ℝ) := by exact_mod_cast h𝒜.card_pos
  set μ : ℝ := p * #𝒜; have hμpos : 0 < μ := mul_pos (by positivity) h𝒜pos
  let m : ℕ := Nat.ceil ((1 / 5 : ℝ) * μ)
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hm_ge : (1 / 5 : ℝ) * μ ≤ (m : ℝ) := Nat.le_ceil _
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter fun ω ↦
      (#(𝒜.filter fun e ↦ ω e = true) : ℝ) ≤ (1 - (1 / 5 : ℝ)) * μ ∨
      m ≤ maxDisjointCopies (touchingBadPairs k 𝒜) ω := fun ω hω ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hbad := (hP ω).mp (Finset.mem_filter.mp hω).2
    by_contra hnot; push Not at hnot; have := Nat.lt_ceil.mp hnot.2; linarith
  have h1 : ∑ ω : Triple k → Bool with (#(𝒜.filter fun e ↦ ω e = true) : ℝ) ≤ (1 - (1 / 5 : ℝ)) * μ,
      bernoulliWeight p ω ≤ Real.exp (-μ / 50) := by
    have hc := chernoff_lower_tail 𝒜 hp0 hp1 (δ := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
    have hsum_eq : ∑ ω : Triple k → Bool with
          (#(𝒜.filter fun e ↦ ω e = true) : ℝ) ≤ (1 - (1 / 5 : ℝ)) * μ, bernoulliWeight p ω =
        ∑ ω ∈ @Finset.filter (Triple k → Bool)
          (fun ω ↦ (#(𝒜.filter fun e ↦ ω e = true) : ℝ) ≤ (1 - (1 / 5 : ℝ)) * (p * #𝒜))
          (Classical.decPred _) Finset.univ, bernoulliWeight p ω :=
      Finset.sum_congr (by ext ω; simp [μ]) fun _ _ ↦ rfl
    rw [hsum_eq]; exact hc.trans_eq (congrArg Real.exp (by ring))
  have h2 : ∑ ω : Triple k → Bool with m ≤ maxDisjointCopies (touchingBadPairs k 𝒜) ω,
      bernoulliWeight p ω ≤ Real.exp (-μ / 50) := by
    have hkri := krivelevich_disjoint_pairs_bound (touchingBadPairs k 𝒜)
      (fun _ hb ↦ (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2) hp0 hp1 hm1
    have hnum : (#(touchingBadPairs k 𝒜) : ℝ) * p ^ 2 ≤ (3 / 80 : ℝ) * μ := by
      have hcard_c : (#(touchingBadPairs k 𝒜) : ℝ) ≤ 3 * (k : ℝ) * (#𝒜 : ℝ) := by
        exact_mod_cast card_touchingBadPairs_le k 𝒜
      have hkp : (k : ℝ) * p = 1 / 80 := by dsimp [p]; field_simp [hkpos.ne']
      calc _ ≤ (3 * (k : ℝ) * (#𝒜 : ℝ)) * p ^ 2 := mul_le_mul_of_nonneg_right hcard_c (sq_nonneg p)
        _ = 3 * ((k : ℝ) * p) * μ := by dsimp [μ]; ring
        _ = (3 / 80 : ℝ) * μ := by rw [hkp]; ring
    have h3e : 3 * Real.exp 1 / 16 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
      have hmul : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he3 : (Real.exp 1) ^ 3 < 2.72 ^ 3 :=
        pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num))
          (Real.exp_pos 1).le (by norm_num)
      have hsq : (3 * Real.exp 1 / 16 * Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 1 := by
        calc _ = 9 / 256 * (Real.exp 1) ^ 2 * (Real.exp (1 / 2 : ℝ)) ^ 2 := by ring
          _ = 9 / 256 * (Real.exp 1) ^ 3 := by rw [hmul]; ring
          _ ≤ 1 := by linarith
      nlinarith
    have hdiv : Real.exp 1 * ((#(touchingBadPairs k 𝒜) : ℝ) * p ^ 2) / (m : ℝ) ≤
        3 * Real.exp 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ Real.exp 1 * ((3 / 80 : ℝ) * μ) := mul_le_mul_of_nonneg_left hnum (Real.exp_pos 1).le
        _ = 3 * Real.exp 1 / 16 * ((1 / 5 : ℝ) * μ) := by ring
        _ ≤ 3 * Real.exp 1 / 16 * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge (by positivity)
    exact hkri.trans <| (pow_le_pow_left₀ (by positivity) (hdiv.trans h3e) m).trans <|
      (Real.exp_nat_mul _ m).symm.le.trans (Real.exp_le_exp.mpr (by linarith))
  have hw := bernoulliWeight_nonneg hp0 hp1 (E := Triple k)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw ω).trans
    ((sum_filter_or_le hw _ _).trans (by linarith))

private def subsetTriples {k : ℕ} (S : Finset (Fin k)) : Finset (Triple k) :=
  (S.powersetCard 3).attach.image fun e ↦ ⟨e.1, (Finset.mem_powersetCard.mp e.2).2⟩

private lemma card_subsetTriples {k : ℕ} (S : Finset (Fin k)) :
    #(subsetTriples S) = (#S).choose 3 := by
  rw [subsetTriples, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_powersetCard]
  · intro _ _ h; exact Subtype.ext (congrArg (Subtype.val : Triple k → Finset (Fin k)) h)

private def sttTriples {k : ℕ} (S T : Finset (Fin k)) (hST : Disjoint S T) : Finset (Triple k) :=
  (S ×ˢ T.powersetCard 2).attach.image fun x ↦ ⟨insert x.1.1 x.1.2, by
    have hx := Finset.mem_product.mp x.2; have hp := Finset.mem_powersetCard.mp hx.2
    rw [Finset.card_insert_of_notMem fun hm ↦ Finset.disjoint_left.mp hST hx.1 (hp.1 hm), hp.2]⟩

private lemma stt_insert_inter {k : ℕ} {S T : Finset (Fin k)} (hST : Disjoint S T)
    {u : Fin k} {p : Finset (Fin k)} (hu : u ∈ S) (hp : p ⊆ T) :
    (insert u p) ∩ S = {u} ∧ (insert u p) ∩ T = p := by
  refine ⟨?_, ?_⟩ <;> ext v
  · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, hvS⟩ ↦ h1.elim id fun h2 ↦ absurd (hp h2) (Finset.disjoint_left.mp hST hvS),
      fun hv ↦ ⟨Or.inl hv, hv ▸ hu⟩⟩
  · simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨h1, hvT⟩ ↦ h1.elim (fun h ↦ absurd hvT (Finset.disjoint_left.mp hST (h ▸ hu))) id,
      fun hv ↦ ⟨Or.inr hv, hp hv⟩⟩

private lemma card_sttTriples {k : ℕ} {S T : Finset (Fin k)} (hST : Disjoint S T) :
    #(sttTriples S T hST) = #S * (#T).choose 2 := by
  rw [sttTriples, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_product, Finset.card_powersetCard]
  · intro a b hab
    have hval : insert a.1.1 a.1.2 = insert b.1.1 b.1.2 :=
      congrArg (Subtype.val : Triple k → Finset (Fin k)) hab
    have ha := Finset.mem_product.mp a.2; have hb := Finset.mem_product.mp b.2
    obtain ⟨haS, haT⟩ := stt_insert_inter hST ha.1 (Finset.mem_powersetCard.mp ha.2).1
    obtain ⟨hbS, hbT⟩ := stt_insert_inter hST hb.1 (Finset.mem_powersetCard.mp hb.2).1
    exact Subtype.ext (Prod.ext (Finset.singleton_injective (by rw [← haS, hval, hbS]))
      (by rw [← haT, hval, hbT]))

private lemma mem_sttTriples_inter {k : ℕ} {S T : Finset (Fin k)} (hST : Disjoint S T)
    {e : Triple k} (he : e ∈ sttTriples S T hST) : #(e.1 ∩ S) = 1 ∧ #(e.1 ∩ T) = 2 := by
  rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
  have hx := Finset.mem_product.mp x.2; have hp := Finset.mem_powersetCard.mp hx.2
  obtain ⟨hS, hT⟩ := stt_insert_inter hST hx.1 hp.1
  rw [hS, hT, Finset.card_singleton, hp.2]; exact ⟨rfl, rfl⟩

private lemma steiner_bad1_lt {k : ℕ} (hk100 : 100 ≤ k)
    (hlog_ge : (1000000 : ℝ) ≤ Real.log (k : ℝ))
    (hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 6) / 5000000)
    (P : (Triple k → Bool) → Prop) [DecidablePred P]
    (hP : ∀ ω, P ω ↔ ∃ S ∈ (Finset.univ : Finset (Fin k)).powersetCard
      (Nat.ceil ((k : ℝ) ^ ((3 : ℝ) / 5))), badFamily k (subsetTriples S) ω) :
    ∑ ω : Triple k → Bool with P ω, bernoulliWeight (steinerP k) ω < 1 / 4 := by
  classical
  let s₀ : ℕ := Nat.ceil ((k : ℝ) ^ ((3 : ℝ) / 5))
  obtain ⟨hp0, hp1⟩ := steinerP_bounds (by omega : 1 ≤ k)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_le_15 : Real.log (k : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) / 5000000 := hlog_le.trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)) (by norm_num))
  have hs₀_ge_real : (k : ℝ) ^ ((3 : ℝ) / 5) ≤ (s₀ : ℝ) := Nat.le_ceil _
  have hs₀_ge6 : (6 : ℝ) ≤ (s₀ : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 : ℝ) / 5 ≤ 3 / 5); linarith
  have hs₀_nat6 : 6 ≤ s₀ := by exact_mod_cast hs₀_ge6
  have hexp_le : (s₀ : ℝ) * Real.log (k : ℝ) + 4 ≤ (steinerP k * (s₀.choose 3 : ℝ)) / 50 := by
    have hchoose_ge := real_choose_three_ge hs₀_nat6
    have hs₀_sq : (k : ℝ) ^ ((6 : ℝ) / 5) ≤ (s₀ : ℝ) ^ 2 :=
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num :
        (k : ℝ) ^ ((6 : ℝ) / 5) = ((k : ℝ) ^ ((3 : ℝ) / 5)) ^ 2) ▸
      pow_le_pow_left₀ (Real.rpow_nonneg hkpos.le _) hs₀_ge_real 2
    have hdiv_ge : (k : ℝ) ^ ((1 : ℝ) / 5) ≤ (s₀ : ℝ) ^ 2 / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]
      have hmul : (k : ℝ) ^ ((1 : ℝ) / 5) * (k : ℝ) = (k : ℝ) ^ ((6 : ℝ) / 5) := by
        conv_lhs => rhs; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hkpos]; norm_num
      exact hmul.le.trans hs₀_sq
    have h4 : (s₀ : ℝ) * Real.log (k : ℝ) + 4 ≤ (s₀ : ℝ) ^ 3 / (48000 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith :
        48000 * Real.log (k : ℝ) + 48000 ≤ (s₀ : ℝ) ^ 2 / (k : ℝ)) (by linarith : (0 : ℝ) ≤ s₀))
        hkpos.le
      have : (s₀ : ℝ) * ((s₀ : ℝ) ^ 2 / (k : ℝ)) * (k : ℝ) = (s₀ : ℝ) ^ 3 := by
        field_simp [hkpos.ne']
      have : ((s₀ : ℝ) * Real.log (k : ℝ) + 4) * (48000 * (k : ℝ)) ≤
          (s₀ : ℝ) * (48000 * Real.log (k : ℝ) + 48000) * (k : ℝ) := by
        have : 192000 ≤ 48000 * (s₀ : ℝ) := by linarith
        nlinarith
      nlinarith
    exact h4.trans (by
      rw [show (s₀ : ℝ) ^ 3 / (48000 * (k : ℝ)) =
        (steinerP k * ((s₀ : ℝ) ^ 3 / 12)) / 50 by ring]; gcongr)
  rw [sum_filter_iff hP]
  refine (sum_filter_exists_le_card_mul (B := 2 * Real.exp (-((s₀ : ℝ) * Real.log (k : ℝ) + 4)))
    (bernoulliWeight_nonneg hp0 hp1) _ (fun S ω ↦ badFamily k (subsetTriples S) ω)
    fun S hS ↦ ?_).trans_lt ?_
  · have hcardA : #(subsetTriples S) = s₀.choose 3 := by
      rw [card_subsetTriples, (Finset.mem_powersetCard.mp hS).2]
    have hAne : (subsetTriples S).Nonempty :=
      Finset.card_pos.mp (by rw [hcardA]; exact Nat.choose_pos (by omega))
    exact (bad_family_weight_le (by omega) hAne _ fun _ ↦ Iff.rfl).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [hcardA]; linarith)) (by norm_num))
  · exact (mul_le_mul_of_nonneg_right (card_powersetCard_le_exp_mul_log hkpos s₀)
      (by positivity)).trans_lt (exp_mul_two_exp_neg_add_four_lt _)

private lemma steiner_stt_exponent_le {k : ℕ} (hkpos : (0 : ℝ) < (k : ℝ))
    (hlog_ge : (1000000 : ℝ) ≤ Real.log (k : ℝ))
    (hlog3_le_half : (Real.log (k : ℝ)) ^ 3 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) / 5000000)
    {s t : ℝ} (hunion : (k : ℝ) / 4 < s + t) (hS_gt : (Real.log (k : ℝ)) ^ 2 < s)
    (hT_gt : (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < t) :
    (s + t) * Real.log (k : ℝ) + 3 * Real.log (k : ℝ) + 4 ≤
      s * t ^ 2 / (16000 * (k : ℝ)) := by
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hs_pos : 0 < s := lt_trans (sq_pos_of_pos hlog_pos) hS_gt
  have ht_pos : 0 < t := lt_trans (by positivity) hT_gt
  have hkl : 0 ≤ (k : ℝ) * Real.log (k : ℝ) := by positivity
  have hhalf_ge : (1000000 : ℝ) ^ 3 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000) hlog_ge 3; linarith
  have h1_part : 2 * s * Real.log (k : ℝ) ≤ s * t ^ 2 / (32000 * (k : ℝ)) := by
    have hrh : ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
    have ht2 : (k : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ t ^ 2 :=
      (by rw [mul_pow, hrh] : (k : ℝ) * (Real.log (k : ℝ)) ^ 2 =
        ((k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ)) ^ 2).symm ▸
        pow_le_pow_left₀ (by positivity) hT_gt.le 2
    rw [le_div_iff₀ (by positivity)]
    have h64 : 64000 * (k : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (h64.trans ht2) hs_pos.le]
  have h2_part : 2 * t * Real.log (k : ℝ) ≤ s * t ^ 2 / (32000 * (k : ℝ)) := by
    have hst_ge : 64000 * (k : ℝ) * Real.log (k : ℝ) ≤ s * t := by
      by_cases hs_big : (k : ℝ) / 8 ≤ s
      · exact (by nlinarith : 64000 * (k : ℝ) * Real.log (k : ℝ) ≤
          ((k : ℝ) / 8) * ((k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ))).trans
          (mul_le_mul hs_big hT_gt.le (by positivity) hs_pos.le)
      · exact (by nlinarith : 64000 * (k : ℝ) * Real.log (k : ℝ) ≤
          (Real.log (k : ℝ)) ^ 2 * ((k : ℝ) / 8)).trans
          (mul_le_mul hS_gt.le (by linarith : (k : ℝ) / 8 ≤ t) (by positivity) hs_pos.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hst_ge ht_pos.le]
  have h3_part : 3 * Real.log (k : ℝ) + 4 ≤ s * Real.log (k : ℝ) := by nlinarith
  have := mul_nonneg hs_pos.le hlog_pos.le; have := mul_nonneg ht_pos.le hlog_pos.le
  linarith [show s * t ^ 2 / (32000 * (k : ℝ)) + s * t ^ 2 / (32000 * (k : ℝ)) =
    s * t ^ 2 / (16000 * (k : ℝ)) by ring]

private lemma steiner_badQ_bound {k : ℕ} (hk100 : 100 ≤ k)
    (hlog_ge : (1000000 : ℝ) ≤ Real.log (k : ℝ))
    (hlog3_le_half : (Real.log (k : ℝ)) ^ 3 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) / 5000000)
    (S T : Finset (Fin k)) (hST : Disjoint S T) (hunion : (k : ℝ) / 4 < (#(S ∪ T) : ℝ))
    (hS_gt : (Real.log (k : ℝ)) ^ 2 < (#S : ℝ))
    (hT_gt : (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < (#T : ℝ))
    (P : (Triple k → Bool) → Prop) [DecidablePred P]
    (hP : ∀ ω, P ω ↔ badFamily k (sttTriples S T hST) ω) :
    ∑ ω : Triple k → Bool with P ω, bernoulliWeight (steinerP k) ω ≤
      2 * Real.exp (-(((#S : ℝ) + (#T : ℝ)) * Real.log (k : ℝ) + 3 * Real.log (k : ℝ) + 4)) := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hcard_eq := card_sttTriples hST
  have hs_pos : (0 : ℝ) < (#S : ℝ) := lt_trans (sq_pos_of_pos hlog_pos) hS_gt
  have ht_ge2 : 2 ≤ #T := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
    exact_mod_cast (lt_trans (by nlinarith :
      (2 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ)) hT_gt).le
  have hAne : (sttTriples S T hST).Nonempty := Finset.card_pos.mp (by
    rw [hcard_eq]; exact Nat.mul_pos (by exact_mod_cast hs_pos) (Nat.choose_pos ht_ge2))
  refine (bad_family_weight_le (by omega) hAne P hP).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  rw [hcard_eq, Nat.cast_mul]
  have h50 : (#S : ℝ) * (#T : ℝ) ^ 2 / (16000 * (k : ℝ)) ≤
      steinerP k * ((#S : ℝ) * ((#T).choose 2 : ℝ)) / 50 := by
    rw [show (#S : ℝ) * (#T : ℝ) ^ 2 / (16000 * (k : ℝ)) =
      steinerP k * ((#S : ℝ) * ((#T : ℝ) ^ 2 / 4)) / 50 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (real_choose_two_ge ht_ge2) hs_pos.le) (by positivity))
      (by norm_num)
  have hst_sum : (k : ℝ) / 4 < (#S : ℝ) + (#T : ℝ) := by
    rwa [Finset.card_union_of_disjoint hST, Nat.cast_add] at hunion
  have := steiner_stt_exponent_le hkpos hlog_ge hlog3_le_half hst_sum hS_gt hT_gt
  linarith

private lemma steiner_bad2_lt {k : ℕ} (hk100 : 100 ≤ k)
    (hlog_ge : (1000000 : ℝ) ≤ Real.log (k : ℝ))
    (hlog3_le_half : (Real.log (k : ℝ)) ^ 3 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) / 5000000)
    (P : (Triple k → Bool) → Prop) [DecidablePred P]
    (hP : ∀ ω, P ω ↔ ∃ S T : Finset (Fin k), ∃ hST : Disjoint S T,
      (k : ℝ) / 4 < (#(S ∪ T) : ℝ) ∧ (Real.log (k : ℝ)) ^ 2 < (#S : ℝ) ∧
      (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < (#T : ℝ) ∧
      badFamily k (sttTriples S T hST) ω) :
    ∑ ω : Triple k → Bool with P ω, bernoulliWeight (steinerP k) ω < 1 / 4 := by
  classical
  obtain ⟨hp0, hp1⟩ := steinerP_bounds (by omega : 1 ≤ k)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let goodST : Finset (Finset (Fin k) × Finset (Fin k)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun q ↦ Disjoint q.1 q.2 ∧
      (k : ℝ) / 4 < (#(q.1 ∪ q.2) : ℝ) ∧ (Real.log (k : ℝ)) ^ 2 < (#q.1 : ℝ) ∧
      (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < (#q.2 : ℝ)
  let badQ : Finset (Fin k) × Finset (Fin k) → (Triple k → Bool) → Prop := fun q ω ↦
    ∃ hST : Disjoint q.1 q.2, badFamily k (sttTriples q.1 q.2 hST) ω
  let sizes := Finset.Icc 0 k ×ˢ Finset.Icc 0 k
  let bucket : ℕ × ℕ → Finset (Finset (Fin k) × Finset (Fin k)) := fun st ↦
    ((Finset.univ : Finset (Fin k)).powersetCard st.1 ×ˢ
      (Finset.univ : Finset (Fin k)).powersetCard st.2).filter (· ∈ goodST)
  have hsplit : (Finset.univ : Finset (Triple k → Bool)).filter P ⊆
      (sizes.biUnion bucket).biUnion fun q ↦ Finset.univ.filter (badQ q) := fun ω hω ↦ by
    rcases (hP ω).mp (Finset.mem_filter.mp hω).2 with ⟨S, T, hST, hunion, hS_gt, hT_gt, hbad⟩
    have hq : (S, T) ∈ goodST := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hST, hunion, hS_gt, hT_gt⟩
    exact Finset.mem_biUnion.mpr ⟨(S, T), Finset.mem_biUnion.mpr ⟨(#S, #T),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        by simpa using Finset.card_le_univ S⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, by simpa using Finset.card_le_univ T⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩, hq⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hST, hbad⟩⟩
  have hbucket_le : ∀ st ∈ sizes, ∑ q ∈ bucket st, ∑ ω : Triple k → Bool with badQ q ω,
      bernoulliWeight (steinerP k) ω ≤ 2 * Real.exp (-(3 * Real.log (k : ℝ) + 4)) := fun st _ ↦ by
    have hb_term : ∀ q ∈ bucket st, ∑ ω : Triple k → Bool with badQ q ω,
        bernoulliWeight (steinerP k) ω ≤
          2 * Real.exp (-(((st.1 : ℝ) + (st.2 : ℝ)) * Real.log (k : ℝ) +
          3 * Real.log (k : ℝ) + 4)) := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq_prod, hq_good⟩
      rcases Finset.mem_product.mp hq_prod with ⟨hq1, hq2⟩
      rcases (Finset.mem_filter.mp hq_good).2 with ⟨hST, hunion, hS_gt, hT_gt⟩
      have hq' := steiner_badQ_bound hk100 hlog_ge hlog3_le_half q.1 q.2 hST hunion hS_gt hT_gt
        (badQ q) fun ω ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hST, h⟩⟩
      simpa [(Finset.mem_powersetCard.mp hq1).2, (Finset.mem_powersetCard.mp hq2).2] using hq'
    have hb_card : (#(bucket st) : ℝ) ≤
        Real.exp (((st.1 : ℝ) + (st.2 : ℝ)) * Real.log (k : ℝ)) := by
      have hle : #(bucket st) ≤ k.choose st.1 * k.choose st.2 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin])
      exact (by exact_mod_cast hle : (#(bucket st) : ℝ) ≤
        (k.choose st.1 : ℝ) * (k.choose st.2 : ℝ)).trans <|
        (mul_le_mul (choose_le_exp_mul_log hkpos st.1) (choose_le_exp_mul_log hkpos st.2)
          (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
    exact ((Finset.sum_le_sum hb_term).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans <|
      (mul_le_mul_of_nonneg_right hb_card (by positivity)).trans_eq
        (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
  have hsizes_card : (#sizes : ℝ) ≤ Real.exp (3 * Real.log (k : ℝ)) := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    have hsq : (#sizes : ℝ) = ((k + 1) * (k + 1) : ℝ) := by
      exact_mod_cast (by simp [sizes, Finset.card_product, Nat.card_Icc] : #sizes =
        (k + 1) * (k + 1))
    exact (by nlinarith : (#sizes : ℝ) ≤ (k : ℝ) ^ 3).trans_eq
      (by rw [← Real.exp_log hkpos, ← Real.exp_nat_mul]; norm_num)
  have hw := bernoulliWeight_nonneg hp0 hp1 (E := Triple k)
  exact ((Finset.sum_le_sum_of_subset_of_nonneg hsplit fun ω _ _ ↦ hw ω).trans <|
    (sum_biUnion_le_of_nonneg _ _ hw).trans <|
    (sum_biUnion_le_of_nonneg sizes bucket fun _ ↦ Finset.sum_nonneg fun ω _ ↦ hw ω).trans <|
    ((Finset.sum_le_sum hbucket_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans <|
    mul_le_mul_of_nonneg_right hsizes_card (by positivity)).trans_lt
    (exp_mul_two_exp_neg_add_four_lt _)

private lemma steiner_prop3_of_stt {k : ℕ} (hkpos : (0 : ℝ) < (k : ℝ))
    (hlog_ge : (1000000 : ℝ) ≤ Real.log (k : ℝ))
    (hlog3_le_half : (Real.log (k : ℝ)) ^ 3 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) / 5000000)
    {F : TauCeti.UniformHypergraph 3 (Fin k)} (hFlin : F.IsLinear)
    (hstt_good : ∀ (S T : Finset (Fin k)) (hST : Disjoint S T),
      (k : ℝ) / 4 < (#(S ∪ T) : ℝ) → (Real.log (k : ℝ)) ^ 2 < (#S : ℝ) →
      (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < (#T : ℝ) →
      (2 / 5 : ℝ) * (steinerP k * #(sttTriples S T hST)) <
        (#((sttTriples S T hST).filter fun e ↦ e.1 ∈ F.edges) : ℝ)) :
    ∀ (t : ℕ) (A : Fin t → Finset (Fin k)) (S : Finset (Fin k)),
      (∀ i, Disjoint (A i) S) → (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (k : ℝ) / 4 < (#S : ℝ) →
      (∀ i, (#(A i) : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ)) →
      (k : ℝ) / (16 * Real.log (k : ℝ)) ≤ (#((Finset.univ : Finset (Fin t)).biUnion A) : ℝ) →
      ((#S : ℝ) / (500 * (k : ℝ))) * (∑ i : Fin t, ∑ j : Fin t, (#(A i) : ℝ) * (#(A j) : ℝ)) ≤
        (#(F.edges.filter fun e ↦ #(e ∩ S) = 1 ∧
          ∃ i j : Fin t, i ≠ j ∧ #(e ∩ A i) = 1 ∧ #(e ∩ A j) = 1) : ℝ) := by
  classical
  intro t A S hAS hAdisj hS_gt hA_le hT_ge
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    by_contra hlt; push Not at hlt; have := Real.log_nonpos (Nat.cast_nonneg k) hlt.le; linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  let T : Finset (Fin k) := (Finset.univ : Finset (Fin t)).biUnion A
  have hST : Disjoint S T := by rw [Finset.disjoint_biUnion_right]; exact fun i _ ↦ (hAS i).symm
  have hT_card : #T = ∑ i : Fin t, #(A i) := Finset.card_biUnion fun i _ j _ hij ↦ hAdisj i j hij
  have hunion : (k : ℝ) / 4 < (#(S ∪ T) : ℝ) :=
    lt_of_lt_of_le hS_gt (by exact_mod_cast Finset.card_le_card Finset.subset_union_left)
  have hS_log2 : (Real.log (k : ℝ)) ^ 2 < (#S : ℝ) := by
    have := (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans_eq
      (Real.rpow_one _); nlinarith
  have hT_gt : (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < (#T : ℝ) := by
    refine lt_of_lt_of_le ?_ hT_ge; rw [lt_div_iff₀ (by positivity)]
    have hsq : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) := by
      rw [← Real.rpow_add hkpos]; norm_num
    have hhalf_ge : (1000000 : ℝ) ^ 3 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000) hlog_ge 3; linarith
    have h1 : 16 * (Real.log (k : ℝ)) ^ 2 < (k : ℝ) ^ ((1 : ℝ) / 2) := by
      have : 0 ≤ 16 * (Real.log (k : ℝ)) ^ 2 := by positivity
      nlinarith
    linarith [mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hkpos ((1 : ℝ) / 2))]
  have hsurv := hstt_good S T hST hunion hS_log2 hT_gt
  let Ecross := F.edges.filter fun e ↦ #(e ∩ S) = 1 ∧
    ∃ i j : Fin t, i ≠ j ∧ #(e ∩ A i) = 1 ∧ #(e ∩ A j) = 1
  let Esame : Fin t → Finset (Finset (Fin k)) := fun i ↦ F.edges.filter fun e ↦ 2 ≤ #(e ∩ A i)
  have hcov : ((sttTriples S T hST).filter fun e ↦ e.1 ∈ F.edges).image Subtype.val ⊆
      Ecross ∪ (Finset.univ : Finset (Fin t)).biUnion Esame := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rcases Finset.mem_filter.mp he' with ⟨heSTT, heF⟩
    obtain ⟨hinterS, hinterT⟩ := mem_sttTriples_inter hST heSTT
    obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hinterT
    have hu_in := Finset.mem_inter.mp (hpair ▸ Finset.mem_insert_self u {v})
    have hv_in :=
      Finset.mem_inter.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    rcases Finset.mem_biUnion.mp hu_in.2 with ⟨i, _, hui⟩
    rcases Finset.mem_biUnion.mp hv_in.2 with ⟨j, _, hvj⟩
    by_cases hij : i = j
    · subst hij
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨heF, (Finset.card_pair huv).symm.trans_le
          (Finset.card_le_card fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;>
              [exact Finset.mem_inter.mpr ⟨hu_in.1, hui⟩;
               exact Finset.mem_inter.mpr ⟨hv_in.1, hvj⟩])⟩⟩)
    · have hinter_one : ∀ {a b : Fin k} {ia ib : Fin t}, ia ≠ ib →
          e'.1 ∩ T = {a, b} → a ∈ e'.1 → a ∈ A ia → b ∈ A ib → e'.1 ∩ A ia = {a} := by
        intro a b ia ib hne hp hae haA hbB; ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        refine ⟨fun ⟨hxe, hxA⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨hae, haA⟩⟩
        have hxT : x ∈ e'.1 ∩ T :=
          Finset.mem_inter.mpr ⟨hxe, Finset.mem_biUnion.mpr ⟨ia, Finset.mem_univ _, hxA⟩⟩
        rw [hp] at hxT; simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
        exact hxT.elim id fun hxb ↦ absurd (hxb ▸ hxA)
          (Finset.disjoint_left.mp (hAdisj ib ia (Ne.symm hne)) hbB)
      have h1 := hinter_one hij hpair hu_in.1 hui hvj
      have h2 := hinter_one (Ne.symm hij) (by rwa [Finset.pair_comm] at hpair) hv_in.1 hvj hui
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heF, hinterS, i, j, hij,
        by rw [h1, Finset.card_singleton], by rw [h2, Finset.card_singleton]⟩)
  have hsame_le : ∀ i : Fin t, #(Esame i) ≤ #(A i) * #(A i) := fun i ↦ by
    have hpick : ∀ e ∈ Esame i, ∃ p ∈ (A i).powersetCard 2, p ⊆ e := fun e he ↦ by
      obtain ⟨p, hpsub, hpcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp he).2
      exact ⟨p, Finset.mem_powersetCard.mpr ⟨hpsub.trans Finset.inter_subset_right, hpcard⟩,
        hpsub.trans Finset.inter_subset_left⟩
    let g : Finset (Fin k) → Finset (Fin k) :=
      fun e ↦ if h : e ∈ Esame i then (hpick e h).choose else ∅
    have hmaps : Set.MapsTo g (Esame i) ((A i).powersetCard 2) := fun e he ↦ by
      rw [Finset.mem_coe] at he; simp only [g, he, ↓reduceDIte]; exact (hpick e he).choose_spec.1
    have hinj : Set.InjOn g (Esame i) := fun e₁ he₁ e₂ he₂ hgeq ↦ by
      rw [Finset.mem_coe] at he₁ he₂; simp only [g, he₁, he₂, ↓reduceDIte] at hgeq
      have hp₁ := (hpick e₁ he₁).choose_spec; have hp₂ := (hpick e₂ he₂).choose_spec
      have h2 : 2 ≤ #(e₁ ∩ e₂) := (Finset.mem_powersetCard.mp hp₁.1).2 ▸
        Finset.card_le_card (Finset.subset_inter hp₁.2 (hgeq ▸ hp₂.2))
      by_contra hne
      have := hFlin.card_inter_le_one (Finset.mem_filter.mp he₁).1
        (Finset.mem_filter.mp he₂).1 hne
      omega
    exact ((Finset.card_le_card_of_injOn g hmaps hinj).trans_eq
      (Finset.card_powersetCard _ _)).trans (by simpa [sq] using Nat.choose_le_pow #(A i) 2)
  have hstt_le : (#((sttTriples S T hST).filter fun e ↦ e.1 ∈ F.edges) : ℝ) ≤
      (#Ecross : ℝ) + (k : ℝ) ^ ((3 : ℝ) / 2) * Real.log (k : ℝ) := by
    have hnat : #((sttTriples S T hST).filter fun e ↦ e.1 ∈ F.edges) ≤
        #Ecross + ∑ i : Fin t, #(A i) * #(A i) := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact (Finset.card_le_card hcov).trans <| (Finset.card_union_le _ _).trans <|
        Nat.add_le_add_left (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun i _ ↦ hsame_le i)) _
    have hT_le_k : (#T : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin k)
    have hsum_real : (∑ i : Fin t, (#(A i) : ℝ) * (#(A i) : ℝ)) ≤
        (k : ℝ) ^ ((3 : ℝ) / 2) * Real.log (k : ℝ) := by
      have h32 : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) = (k : ℝ) ^ ((3 : ℝ) / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hkpos]; norm_num
      exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hA_le i)
        (Nat.cast_nonneg _)).trans <|
        (by rw [← Finset.mul_sum, hT_card, Nat.cast_sum] :
          ∑ i : Fin t, ((k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ)) * (#(A i) : ℝ) =
            ((k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ)) * (#T : ℝ)).le.trans <|
        (mul_le_mul_of_nonneg_left hT_le_k (by positivity)).trans_eq
          (by rw [mul_assoc, mul_comm (Real.log (k : ℝ)) (k : ℝ), ← mul_assoc, h32])
    have : (#((sttTriples S T hST).filter fun e ↦ e.1 ∈ F.edges) : ℝ) ≤
        (#Ecross : ℝ) + ∑ i : Fin t, (#(A i) : ℝ) * (#(A i) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsum_sq : ∑ i : Fin t, ∑ j : Fin t, (#(A i) : ℝ) * (#(A j) : ℝ) = (#T : ℝ) ^ 2 := by
    rw [hT_card, Nat.cast_sum, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum_sq]; rw [card_sttTriples, Nat.cast_mul] at hsurv
  have hT_ge10 : (10 : ℝ) ≤ (#T : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hk1 (by norm_num); nlinarith
  have hT_choose : (#T : ℝ) * ((#T : ℝ) - 1) / 2 = ((#T).choose 2 : ℝ) := by
    linarith [real_two_mul_choose_two (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (#T : ℝ)) : 1 ≤
      #T)]
  have hmain : (2 / 5 : ℝ) * (steinerP k * ((#S : ℝ) * ((#T).choose 2 : ℝ))) =
      (#S : ℝ) / (400 * (k : ℝ)) * ((#T : ℝ) * ((#T : ℝ) - 1)) := by rw [← hT_choose]; ring
  have hS_fac : (1 / 4 : ℝ) < (#S : ℝ) / (k : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hkpos]; linarith
  have hT2_lb : (k : ℝ) ^ 2 / (256 * (Real.log (k : ℝ)) ^ 2) ≤ (#T : ℝ) ^ 2 :=
    (by ring : (k : ℝ) ^ 2 / (256 * (Real.log (k : ℝ)) ^ 2) =
      ((k : ℝ) / (16 * Real.log (k : ℝ))) ^ 2) ▸ pow_le_pow_left₀ (by positivity) hT_ge 2
  have hmid : (k : ℝ) ^ 2 / (4096000 * (Real.log (k : ℝ)) ^ 2) ≤
      (#S : ℝ) / (400 * (k : ℝ)) * ((#T : ℝ) * ((#T : ℝ) - 1)) -
        (#S : ℝ) / (500 * (k : ℝ)) * (#T : ℝ) ^ 2 := by
    calc _ = (1 / 4 : ℝ) * ((k : ℝ) ^ 2 / (256 * (Real.log (k : ℝ)) ^ 2) / 4000) := by ring
      _ ≤ (1 / 4 : ℝ) * ((#T : ℝ) ^ 2 / 4000) := by gcongr
      _ ≤ ((#S : ℝ) / (k : ℝ)) * ((#T : ℝ) * ((#T : ℝ) - 1) / 400 - (#T : ℝ) ^ 2 / 500) :=
          mul_le_mul hS_fac.le (by nlinarith) (by positivity) (by positivity)
      _ = _ := by ring
  have htop : (k : ℝ) ^ ((3 : ℝ) / 2) * Real.log (k : ℝ) ≤
      (k : ℝ) ^ 2 / (4096000 * (Real.log (k : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h32_half : (k : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) ^ 2 := by
      rw [← Real.rpow_add hkpos]; norm_num
    have h4096 : 4096000 * (Real.log (k : ℝ)) ^ 3 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
      have : 4096000 * (Real.log (k : ℝ)) ^ 3 ≤ 5000000 * (Real.log (k : ℝ)) ^ 3 := by
        gcongr; norm_num
      linarith
    rw [show (k : ℝ) ^ ((3 : ℝ) / 2) * Real.log (k : ℝ) * (4096000 * (Real.log (k : ℝ)) ^ 2) =
      (k : ℝ) ^ ((3 : ℝ) / 2) * (4096000 * (Real.log (k : ℝ)) ^ 3) by ring]
    exact (mul_le_mul_of_nonneg_left h4096 (Real.rpow_nonneg hkpos.le _)).trans_eq h32_half
  linarith

/-- For all sufficiently large `k`, there exists a linear $3$-uniform hypergraph on `Fin k`
satisfying all three pseudorandomness properties of `IsPseudorandomLinearTripleSystem`. -/
theorem exists_pseudorandom_linear_triple_system :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ F : TauCeti.UniformHypergraph 3 (Fin k),
      IsPseudorandomLinearTripleSystem k F := by
  classical
  have h1 : ∀ᶠ k : ℕ in Filter.atTop, 100 ≤ k := Filter.eventually_ge_atTop 100
  have h2 : ∀ᶠ k : ℕ in Filter.atTop, (1000000 : ℝ) ≤ Real.log (k : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (1000000 : ℝ))
  have h3 : ∀ᶠ k : ℕ in Filter.atTop, Real.log (k : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 6) / 5000000 := by
    have h3r := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).bound
      (by positivity : 0 < (1 / 5000000 : ℝ))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h3r, h1] with k hk h100
    rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at hk; linarith
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨hk100, hlog_ge, hlog_le⟩ := hk₀ k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlog3_le_half : (Real.log (k : ℝ)) ^ 3 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) / 5000000 := by
    have hpow : ((k : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 = (k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
    exact (pow_le_pow_left₀ hlog_pos.le hlog_le 3).trans <|
      (by rw [div_pow, hpow] : ((k : ℝ) ^ ((1 : ℝ) / 6) / 5000000) ^ 3 =
        (k : ℝ) ^ ((1 : ℝ) / 2) / 5000000 ^ 3).le.trans
      (by have : 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hkpos.le _; gcongr; norm_num)
  obtain ⟨hp0, hp1⟩ := steinerP_bounds (by omega : 1 ≤ k)
  let s₀ : ℕ := Nat.ceil ((k : ℝ) ^ ((3 : ℝ) / 5))
  let bad1 : (Triple k → Bool) → Prop := fun ω ↦
    ∃ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s₀, badFamily k (subsetTriples S) ω
  let bad2 : (Triple k → Bool) → Prop := fun ω ↦
    ∃ S T : Finset (Fin k), ∃ hST : Disjoint S T,
      (k : ℝ) / 4 < (#(S ∪ T) : ℝ) ∧ (Real.log (k : ℝ)) ^ 2 < (#S : ℝ) ∧
      (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < (#T : ℝ) ∧ badFamily k (sttTriples S T hST) ω
  have hb1 := steiner_bad1_lt hk100 hlog_ge hlog_le bad1 fun _ ↦ Iff.rfl
  have hb2 := steiner_bad2_lt hk100 hlog_ge hlog3_le_half bad2 fun _ ↦ Iff.rfl
  have hlt : ∑ ω : Triple k → Bool with bad1 ω ∨ bad2 ω, bernoulliWeight (steinerP k) ω < 1 := by
    have := sum_filter_or_le (bernoulliWeight_nonneg hp0 hp1) bad1 bad2; linarith
  obtain ⟨ω, hω⟩ := exists_not_bad_of_sum_lt_one hlt
  have hω' := not_or.mp hω; obtain ⟨F, hFlin, hFsurv⟩ := exists_linear_pruning k ω
  have hstt_good : ∀ (S T : Finset (Fin k)) (hST : Disjoint S T), (k : ℝ) / 4 < (#(S ∪ T) : ℝ) →
      (Real.log (k : ℝ)) ^ 2 < (#S : ℝ) → (k : ℝ) ^ ((1 : ℝ) / 2) * Real.log (k : ℝ) < (#T : ℝ) →
      (2 / 5 : ℝ) * (steinerP k * #(sttTriples S T hST)) <
        (#((sttTriples S T hST).filter fun e ↦ e.1 ∈ F.edges) : ℝ) := fun S T hST hu hS hT ↦ by
    have hg := lt_of_not_ge fun hle ↦ hω'.2 ⟨S, T, hST, hu, hS, hT, hle⟩
    have hs : (#((sttTriples S T hST).filter fun e ↦ ω e = true) : ℝ) ≤
        (#((sttTriples S T hST).filter fun e ↦ e.1 ∈ F.edges) : ℝ) +
        2 * (maxDisjointCopies (touchingBadPairs k (sttTriples S T hST)) ω : ℝ) := by
      exact_mod_cast hFsurv (sttTriples S T hST)
    linarith
  refine ⟨F, hFlin, ?_, ?_, steiner_prop3_of_stt hkpos hlog_ge hlog3_le_half hFlin hstt_good⟩
  · intro S hS; obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr hS)
    have hg := lt_of_not_ge fun hle ↦
      hω'.1 ⟨S', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'card⟩, hle⟩
    have hs : (#((subsetTriples S').filter fun e ↦ ω e = true) : ℝ) ≤
        (#((subsetTriples S').filter fun e ↦ e.1 ∈ F.edges) : ℝ) +
        2 * (maxDisjointCopies (touchingBadPairs k (subsetTriples S')) ω : ℝ) := by
      exact_mod_cast hFsurv (subsetTriples S')
    have hs₀_ge3 : 3 ≤ s₀ := by
      have := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 : ℝ) / 6 ≤ 3 / 5)
      exact_mod_cast (by linarith : (3 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5)).trans (Nat.le_ceil _)
    have hpos : (0 : ℝ) < (2 / 5 : ℝ) * (steinerP k * #(subsetTriples S')) := by
      rw [card_subsetTriples, hS'card]; have := Nat.choose_pos hs₀_ge3; positivity
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by exact_mod_cast (by linarith :
      (0 : ℝ) < (#((subsetTriples S').filter fun e ↦ e.1 ∈ F.edges) : ℝ)) :
      0 < #((subsetTriples S').filter fun e ↦ e.1 ∈ F.edges))
    rcases Finset.mem_filter.mp he with ⟨heS', heF⟩
    rcases Finset.mem_image.mp heS' with ⟨e', _, he'eq⟩
    refine ⟨e.1, heF, ?_⟩
    rw [← congrArg (Subtype.val : Triple k → Finset (Fin k)) he'eq]
    exact (Finset.mem_powersetCard.mp e'.2).1.trans hS'sub
  · intro S T hST hunion hS_gt hT_gt
    have hs_pos : 0 < #S := by exact_mod_cast lt_trans (sq_pos_of_pos hlog_pos) hS_gt
    have ht_ge2 : 2 ≤ #T := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hk1 (by norm_num)
      exact_mod_cast (by nlinarith : (2 : ℝ) < (#T : ℝ)).le
    have hpos : (0 : ℝ) < (2 / 5 : ℝ) * (steinerP k * #(sttTriples S T hST)) := by
      rw [card_sttTriples]; have := Nat.mul_pos hs_pos (Nat.choose_pos ht_ge2); positivity
    obtain ⟨e, he⟩ := Finset.card_pos.mp
      (by exact_mod_cast (hpos.trans (hstt_good S T hST hunion hS_gt hT_gt)))
    rcases Finset.mem_filter.mp he with ⟨heSTT, heF⟩
    exact ⟨e.1, heF, mem_sttTriples_inter hST heSTT⟩

/-! ### 3. Sparse Graph Without Large Independent Sets (`lem:cyclecomplete`) -/

private abbrev Pair (m : ℕ) := {e : Finset (Fin m) // #e = 2}

private def pairsOf {m : ℕ} (S : Finset (Fin m)) : Finset (Pair m) :=
  (S.powersetCard 2).attach.image fun e ↦ ⟨e.1, (Finset.mem_powersetCard.mp e.2).2⟩

private lemma card_pairsOf {m : ℕ} (S : Finset (Fin m)) : #(pairsOf S) = (#S).choose 2 := by
  rw [pairsOf, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_powersetCard]
  · intro _ _ h; exact Subtype.ext (congrArg (Subtype.val : Pair m → Finset (Fin m)) h)

private def graphOf {m : ℕ} (ω : Pair m → Bool) : SimpleGraph (Fin m) where
  Adj u v := ∃ h : ({u, v} : Finset (Fin m)).card = 2, ω ⟨{u, v}, h⟩ = true
  symm := ⟨fun u v ⟨h, hω⟩ ↦
    let h' : ({v, u} : Finset (Fin m)).card = 2 := by rw [Finset.pair_comm]; exact h
    ⟨h', (Subtype.ext (Finset.pair_comm v u) : (⟨{v, u}, h'⟩ : Pair m) = ⟨{u, v}, h⟩) ▸ hω⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ by simp at h⟩

private instance decidableRel_graphOf {m : ℕ} (ω : Pair m → Bool) :
    DecidableRel (graphOf ω).Adj := fun u v ↦
  if h : ({u, v} : Finset (Fin m)).card = 2 then
    if hω : ω ⟨{u, v}, h⟩ = true then isTrue ⟨h, hω⟩ else isFalse fun ⟨_, h'⟩ ↦ hω h'
  else isFalse fun ⟨h', _⟩ ↦ h h'

private lemma all_false_of_isIndepSet {m : ℕ} (ω : Pair m → Bool) {S : Finset (Fin m)}
    (hS : (graphOf ω).IsIndepSet (S : Set (Fin m))) : ∀ e ∈ pairsOf S, ω e = false := fun e he ↦ by
  rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
  have hp := Finset.mem_powersetCard.mp e'.2
  obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hp.2
  have hu : u ∈ S := hp.1 (heq ▸ Finset.mem_insert_self u {v})
  have hv : v ∈ S := hp.1 (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have h2 : ({u, v} : Finset (Fin m)).card = 2 := Finset.card_pair huv
  rw [(Subtype.ext heq : (⟨e'.1, hp.2⟩ : Pair m) = ⟨{u, v}, h2⟩)]
  exact Bool.eq_false_iff.mpr fun htrue ↦ hS hu hv huv ⟨h2, htrue⟩

private lemma card_induce_edgeFinset_le {m : ℕ} (ω : Pair m → Bool) (R : Finset (Fin m))
    [Fintype ↑((graphOf ω).induce (R : Set (Fin m))).edgeSet] :
    #((graphOf ω).induce (R : Set (Fin m))).edgeFinset ≤
      #((pairsOf R).filter fun e ↦ ω e = true) := by
  classical
  let H := (graphOf ω).induce (R : Set (Fin m))
  let φ : Sym2 (R : Set (Fin m)) → Finset (Fin m) :=
    Sym2.lift ⟨fun u v ↦ ({u.1, v.1} : Finset (Fin m)), fun u v ↦ Finset.pair_comm u.1 v.1⟩
  have hmaps : Set.MapsTo φ H.edgeFinset
      (((pairsOf R).filter fun e ↦ ω e = true).image Subtype.val) := fun e he ↦ by
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
    rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩; rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
    have hsub : ({u, v} : Finset (Fin m)) ⊆ R := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.mem_coe]
    exact Finset.mem_image.mpr ⟨⟨{u, v}, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨{u, v}, Finset.mem_powersetCard.mpr ⟨hsub, he.1⟩⟩, Finset.mem_attach _ _, rfl⟩, he.2⟩, rfl⟩
  have hinj : Set.InjOn φ H.edgeFinset := fun e₁ he₁ e₂ he₂ hfeq ↦ by
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he₁ he₂
    rcases e₁ with ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩; rcases e₂ with ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩
    have hne₁ : u₁ ≠ v₁ :=
      (by simpa [H, SimpleGraph.induce_adj] using he₁ : (graphOf ω).Adj u₁ v₁).ne
    change ({u₁, v₁} : Finset (Fin m)) = {u₂, v₂} at hfeq
    have hu₁mem : u₁ ∈ ({u₂, v₂} : Finset (Fin m)) := hfeq ▸ Finset.mem_insert_self u₁ {v₁}
    have hv₁mem : v₁ ∈ ({u₂, v₂} : Finset (Fin m)) :=
      hfeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁mem hv₁mem
    rcases hu₁mem with rfl | rfl <;> rcases hv₁mem with rfl | rfl <;>
      first | exact absurd rfl hne₁ | rfl | exact Sym2.eq_swap
  have hle := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle; convert hle using 2

private lemma two_mul_le_two_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases lt_trichotomy m 3 with hm | rfl | hm
    · obtain rfl : m = 2 := by omega
      norm_num
    · norm_num
    · have := ih (by omega); have := Nat.le_self_pow (by omega : m ≠ 0) 2
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have he1 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he1 (by exact_mod_cast hn))

private noncomputable def sparseAlpha (k : ℕ) : ℝ :=
  Real.sqrt (k : ℝ) / (64 * (Real.log (k : ℝ)) ^ 5)
private noncomputable def sparseC (k : ℕ) : ℝ :=
  min 1 ((4 * (sparseAlpha k + 1)) ^ (-sparseAlpha k))
private noncomputable def sparseM (k n : ℕ) : ℕ :=
  Nat.floor (sparseC k * ((n : ℝ) / Real.log (n : ℝ)) ^ sparseAlpha k)
private noncomputable def sparseP (k m : ℕ) : ℝ := (m : ℝ) ^ (-(1 / sparseAlpha k))
private noncomputable def sparseR0 (k : ℕ) : ℕ :=
  max 2 (Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 2) / (16 * (Real.log (k : ℝ)) ^ 2)))

private lemma sparseP_bounds {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    0 < sparseAlpha k ∧ 0 ≤ sparseP k m ∧ sparseP k m ≤ 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith [one_lt_log_of_three_le hk]
  have hα : 0 < sparseAlpha k := by dsimp [sparseAlpha]; positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact ⟨hα, Real.rpow_nonneg (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos hm1 (neg_nonpos.mpr (div_nonneg zero_le_one hα.le))⟩

private lemma sparse_graph_bad1_lt {k m : ℕ} (hk : 3 ≤ k) (hmk : 2 ^ k < m)
    (P : (Pair m → Bool) → Prop) [DecidablePred P]
    (hP : ∀ ω, P ω ↔ ∃ r ∈ Finset.Icc (sparseR0 k) k,
      ∃ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
      ∃ T ∈ (pairsOf R).powersetCard (Nat.ceil ((r : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3)),
        ∀ e ∈ T, ω e = true) :
    ∑ ω : Pair m → Bool with P ω, bernoulliWeight (sparseP k m) ω < 1 / 3 := by
  classical
  let α := sparseAlpha k; let p := sparseP k m; let r₀ := sparseR0 k
  have hm_ge1 : 1 ≤ m := by have := Nat.one_le_pow k 2 (by omega); omega
  obtain ⟨hα_pos, hp0, hp1⟩ := sparseP_bounds hk hm_ge1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith [one_lt_log_of_three_le hk]
  have hw := bernoulliWeight_nonneg hp0 hp1 (E := Pair m)
  let sOf : ℕ → ℕ := fun r ↦ Nat.ceil ((r : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3)
  let P_T : Finset (Pair m) → (Pair m → Bool) → Prop := fun T ω ↦ ∀ e ∈ T, ω e = true
  let P_R : ℕ → Finset (Fin m) → (Pair m → Bool) → Prop :=
    fun r R ω ↦ ∃ T ∈ (pairsOf R).powersetCard (sOf r), P_T T ω
  let P_r : ℕ → (Pair m → Bool) → Prop :=
    fun r ω ↦ ∃ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r, P_R r R ω
  have hbound_r : ∀ r ∈ Finset.Icc r₀ k,
      ∑ ω : Pair m → Bool with P_r r ω, bernoulliWeight p ω ≤ (m : ℝ) ^ (-4 : ℝ) := fun r hr ↦ by
    rcases Finset.mem_Icc.mp hr with ⟨hr_ge, hr_le⟩
    have hr2 : 2 ≤ r := le_trans (le_max_left _ _) hr_ge; set s : ℕ := sOf r
    have hbound_R : ∀ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        ∑ ω : Pair m → Bool with P_R r R ω, bernoulliWeight p ω ≤ (m : ℝ) ^ (-3 * (r : ℝ)) := by
      intro R hR; have hRcard : #R = r := (Finset.mem_powersetCard.mp hR).2
      have hpow_card : (#((pairsOf R).powersetCard s) : ℝ) ≤ (m : ℝ) ^ (r : ℝ) := by
        have hch : r.choose 2 ≤ r ^ 2 := by
          have := Nat.choose_le_pow r 2; nlinarith [show Nat.factorial 2 = 2 by rfl]
        have hnat_le : #((pairsOf R).powersetCard s) ≤ 2 ^ (r ^ 2) :=
          (Finset.card_le_card fun _ hx ↦ Finset.mem_powerset.mpr
            (Finset.mem_powersetCard.mp hx).1).trans <| (Finset.card_powerset _).le.trans <| by
            rw [card_pairsOf, hRcard]; exact Nat.pow_le_pow_right (by omega) hch
        have h2kr : ((2 ^ (r ^ 2) : ℕ) : ℝ) ≤ (m : ℝ) ^ r :=
          (by exact_mod_cast Nat.pow_le_pow_right (by omega) (by nlinarith : r ^ 2 ≤ k * r) :
            ((2 ^ (r ^ 2) : ℕ) : ℝ) ≤ ((2 ^ (k * r) : ℕ) : ℝ)).trans <|
          (by push_cast; rw [pow_mul] : ((2 ^ (k * r) : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ r).le.trans
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmk.le) r)
        exact (by exact_mod_cast hnat_le : (#((pairsOf R).powersetCard s) : ℝ) ≤
          ((2 ^ (r ^ 2) : ℕ) : ℝ)).trans (h2kr.trans_eq (Real.rpow_natCast (m : ℝ) r).symm)
      have hps_le : p ^ s ≤ (m : ℝ) ^ (-4 * (r : ℝ)) := by
        have hpow_eq : p ^ s = (m : ℝ) ^ (-(s : ℝ) / α) := by
          dsimp [p, sparseP]; rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]; congr 1; ring
        rw [hpow_eq]; refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
        have hceil_r : (r : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3 ≤ (s : ℝ) := Nat.le_ceil _
        have hr_lb : (k : ℝ) ^ ((1 : ℝ) / 2) / (16 * (Real.log (k : ℝ)) ^ 2) ≤ (r : ℝ) :=
          Nat.ceil_le.mp (le_trans (le_max_right _ _) hr_ge)
        have hratio : 4 * (r : ℝ) ≤ (s : ℝ) / α := by
          rw [le_div_iff₀ hα_pos]; have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
          have h1 : 4 * (r : ℝ) * α =
              (r : ℝ) * (Real.sqrt (k : ℝ) / (16 * (Real.log (k : ℝ)) ^ 2)) /
                (Real.log (k : ℝ)) ^ 3 := by dsimp [α, sparseAlpha]; ring
          have h2 : (r : ℝ) * (Real.sqrt (k : ℝ) / (16 * (Real.log (k : ℝ)) ^ 2)) ≤
            (r : ℝ) ^ 2 := by
            rw [Real.sqrt_eq_rpow]; nlinarith
          have h3 : (r : ℝ) * (Real.sqrt (k : ℝ) / (16 * (Real.log (k : ℝ)) ^ 2)) /
              (Real.log (k : ℝ)) ^ 3 ≤ (r : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3 := by gcongr
          linarith
        rw [neg_div]; linarith
      exact (sum_filter_exists_le_card_mul hw ((pairsOf R).powersetCard s) P_T fun T hT ↦
        (sum_bernoulliWeight_fixed_true_le p T (P_T T) fun _ ↦ Iff.rfl).trans_eq
          (by rw [(Finset.mem_powersetCard.mp hT).2])).trans <|
        (mul_le_mul hpow_card hps_le (pow_nonneg hp0 _) (by positivity)).trans_eq
          (by rw [← Real.rpow_add hmpos]; congr 1; ring)
    have hpowR_card : (#((Finset.univ : Finset (Fin m)).powersetCard r) : ℝ) ≤
      (m : ℝ) ^ (r : ℝ) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact (by exact_mod_cast Nat.choose_le_pow m r : (m.choose r : ℝ) ≤ (m : ℝ) ^ r).trans_eq
        (Real.rpow_natCast (m : ℝ) r).symm
    have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    exact (sum_filter_exists_le_card_mul hw _ (P_R r) hbound_R).trans <|
      (mul_le_mul_of_nonneg_right hpowR_card (by positivity)).trans <|
      (by rw [← Real.rpow_add hmpos]; congr 1; ring :
        (m : ℝ) ^ (r : ℝ) * (m : ℝ) ^ (-3 * (r : ℝ)) = (m : ℝ) ^ (-2 * (r : ℝ))).le.trans
      (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
  have hIcc_card : (#(Finset.Icc r₀ k) : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast ((Nat.card_Icc r₀ k).le.trans (Nat.sub_le _ _) :
      #(Finset.Icc r₀ k) ≤ k + 1).trans (by omega : k + 1 ≤ 2 * k)
  have hm4_lt : 2 * (k : ℝ) * (m : ℝ) ^ (-4 : ℝ) < 1 / 3 := by
    have h2km : 2 * (k : ℝ) < (m : ℝ) := by exact_mod_cast (two_mul_le_two_pow hk).trans_lt hmk
    have hm_pow4 : (m : ℝ) ^ (-4 : ℝ) = ((m : ℝ) ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hmpos.le, Real.rpow_natCast]
    have hm_ge8 : (8 : ℝ) ≤ (m : ℝ) := by
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; exact_mod_cast (by omega : 8 ≤ m)
    have hm3 : (512 : ℝ) ≤ (m : ℝ) ^ 3 :=
      (by norm_num : (512 : ℝ) = 8 ^ 3) ▸ pow_le_pow_left₀ (by norm_num) hm_ge8 3
    rw [hm_pow4, show 2 * (k : ℝ) * ((m : ℝ) ^ 4)⁻¹ = 2 * (k : ℝ) / (m : ℝ) ^ 4 by ring,
      div_lt_iff₀ (by positivity)]; nlinarith
  rw [sum_filter_iff (Q := fun ω ↦ ∃ r ∈ Finset.Icc r₀ k, P_r r ω) fun ω ↦ by
    simp only [hP, P_r, P_R, P_T, sOf, r₀]]
  exact (sum_filter_exists_le_card_mul hw (Finset.Icc r₀ k) P_r hbound_r).trans_lt
    ((mul_le_mul_of_nonneg_right hIcc_card (by positivity)).trans_lt hm4_lt)

private lemma sparse_graph_bad2_lt {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ^ k < n)
    (hnm : n ≤ sparseM k n) (P : (Pair (sparseM k n) → Bool) → Prop) [DecidablePred P]
    (hP : ∀ ω, P ω ↔ ∃ I ∈ (Finset.univ : Finset (Fin (sparseM k n))).powersetCard n,
      ∀ e ∈ pairsOf I, ω e = false) :
    ∑ ω : Pair (sparseM k n) → Bool with P ω, bernoulliWeight (sparseP k (sparseM k n)) ω <
      1 / 3 := by
  classical
  let α := sparseAlpha k; let c := sparseC k; let m := sparseM k n; let p := sparseP k m
  have hn_ge9 : 9 ≤ n := by have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; omega
  obtain ⟨hα_pos, hp0, hp1⟩ := sparseP_bounds hk (by omega : 1 ≤ m)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hc_pos : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hm_floor : (m : ℝ) ≤ c * ((n : ℝ) / Real.log (n : ℝ)) ^ α := Nat.floor_le (by positivity)
  have hlogm_le : Real.log (m : ℝ) ≤ α * Real.log (n : ℝ) := by
    have h3 : (m : ℝ) ≤ (n : ℝ) ^ α := by
      have h1 : (m : ℝ) ≤ 1 * ((n : ℝ) / Real.log (n : ℝ)) ^ α :=
        hm_floor.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      rw [one_mul] at h1
      exact h1.trans (Real.rpow_le_rpow (by positivity) (div_le_self hn_pos.le hlogn_gt1.le)
        hα_pos.le)
    exact (Real.log_le_log hmpos h3).trans_eq (Real.log_rpow hn_pos α)
  have hp_lb : 4 * (α + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ p := by
    have hm_inv : (m : ℝ) ^ (1 / α) ≤ (4 * (α + 1))⁻¹ * ((n : ℝ) / Real.log (n : ℝ)) := by
      calc (m : ℝ) ^ (1 / α) ≤ (c * ((n : ℝ) / Real.log (n : ℝ)) ^ α) ^ (1 / α) :=
            Real.rpow_le_rpow hmpos.le hm_floor (by positivity)
        _ = c ^ (1 / α) * ((n : ℝ) / Real.log (n : ℝ)) := by
            rw [Real.mul_rpow hc_pos.le (by positivity), ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hα_pos.ne', Real.rpow_one]
        _ ≤ ((4 * (α + 1)) ^ (-α)) ^ (1 / α) * ((n : ℝ) / Real.log (n : ℝ)) := by
            gcongr; exact min_le_right _ _
        _ = (4 * (α + 1))⁻¹ * ((n : ℝ) / Real.log (n : ℝ)) := by
            rw [← Real.rpow_mul (by positivity), neg_mul, mul_one_div_cancel hα_pos.ne',
              Real.rpow_neg_one]
    rw [show p = ((m : ℝ) ^ (1 / α))⁻¹ by dsimp [p, sparseP]; rw [Real.rpow_neg hmpos.le]]
    exact (by field_simp : 4 * (α + 1) * (Real.log (n : ℝ) / (n : ℝ)) =
      ((4 * (α + 1))⁻¹ * ((n : ℝ) / Real.log (n : ℝ)))⁻¹) ▸
      inv_anti₀ (Real.rpow_pos_of_pos hmpos _) hm_inv
  have hp_choose : (α + 1) * ((n : ℝ) * Real.log (n : ℝ)) ≤ p * (n.choose 2 : ℝ) :=
    (by field_simp [hn_pos.ne'] : (α + 1) * ((n : ℝ) * Real.log (n : ℝ)) =
      (4 * (α + 1) * (Real.log (n : ℝ) / (n : ℝ))) * ((n : ℝ) ^ 2 / 4)) ▸
      mul_le_mul hp_lb (real_choose_two_ge (by omega : 2 ≤ n)) (by positivity) hp0
  have hpow_card : (#((Finset.univ : Finset (Fin m)).powersetCard n) : ℝ) ≤
      Real.exp (α * ((n : ℝ) * Real.log (n : ℝ))) :=
    (card_powersetCard_le_exp_mul_log hmpos n).trans
      (Real.exp_le_exp.mpr (by nlinarith [hlogm_le, hn_pos]))
  have hexp_lt : Real.exp (-((n : ℝ) * Real.log (n : ℝ))) < 1 / 3 := by
    have : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge9
    exact (Real.exp_le_exp.mpr (show -((n : ℝ) * Real.log (n : ℝ)) ≤ -4 by nlinarith)).trans_lt
      (by linarith [two_mul_exp_neg_four_lt])
  rw [sum_filter_iff hP]
  refine (sum_filter_exists_le_card_mul (B := Real.exp (-((α + 1) * ((n : ℝ) * Real.log (n : ℝ)))))
    (bernoulliWeight_nonneg hp0 hp1) ((Finset.univ : Finset (Fin m)).powersetCard n)
    (fun I ω ↦ ∀ e ∈ pairsOf I, ω e = false) fun I hI ↦ by
      rw [sum_bernoulliWeight_fixed_false, card_pairsOf, (Finset.mem_powersetCard.mp hI).2]
      exact (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) _).trans <|
        (Real.exp_nat_mul _ _).symm.le.trans (Real.exp_le_exp.mpr (by linarith))).trans_lt ?_
  exact ((mul_le_mul_of_nonneg_right hpow_card (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)).trans_lt hexp_lt

private lemma exists_sparse_graph_at {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ^ k < n) :
    ∃ (G : SimpleGraph (Fin (sparseM k n))) (_ : DecidableRel G.Adj),
      (∀ I : Finset (Fin (sparseM k n)), G.IsIndepSet (I : Set (Fin (sparseM k n))) → #I < n) ∧
      (∀ R : Finset (Fin (sparseM k n)),
        (k : ℝ) ^ ((1 : ℝ) / 2) / (16 * (Real.log (k : ℝ)) ^ 2) ≤ (#R : ℝ) → #R ≤ k →
        (#(G.induce (R : Set (Fin (sparseM k n)))).edgeFinset : ℝ) <
          (#R : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3) := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith [one_lt_log_of_three_le hk]
  by_cases hmn : sparseM k n < n
  · refine ⟨⊥, inferInstance, fun I _ ↦ (Finset.card_le_univ I).trans_lt (by simpa using hmn),
      fun R hR_lb _ ↦ ?_⟩
    have hR_pos : (0 : ℝ) < (#R : ℝ) := lt_of_lt_of_le (by positivity) hR_lb
    have hempty :
        ((⊥ : SimpleGraph (Fin (sparseM k n))).induce (R : Set (Fin (sparseM k n)))).edgeFinset =
          ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rcases e with ⟨_, _⟩
      rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  · have hnm : n ≤ sparseM k n := not_lt.mp hmn
    have hmk : 2 ^ k < sparseM k n := lt_of_lt_of_le hn hnm
    have hm1 : 1 ≤ sparseM k n := by have := Nat.one_le_pow k 2 (by omega); omega
    obtain ⟨_, hp0, hp1⟩ := sparseP_bounds hk hm1
    let bad1 : (Pair (sparseM k n) → Bool) → Prop := fun ω ↦
      ∃ r ∈ Finset.Icc (sparseR0 k) k,
        ∃ R ∈ (Finset.univ : Finset (Fin (sparseM k n))).powersetCard r,
        ∃ T ∈ (pairsOf R).powersetCard (Nat.ceil ((r : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3)),
          ∀ e ∈ T, ω e = true
    let bad2 : (Pair (sparseM k n) → Bool) → Prop := fun ω ↦
      ∃ I ∈ (Finset.univ : Finset (Fin (sparseM k n))).powersetCard n,
        ∀ e ∈ pairsOf I, ω e = false
    have hb1 := sparse_graph_bad1_lt hk hmk bad1 fun _ ↦ Iff.rfl
    have hb2 := sparse_graph_bad2_lt hk hn hnm bad2 fun _ ↦ Iff.rfl
    have hlt : ∑ ω : Pair (sparseM k n) → Bool with bad1 ω ∨ bad2 ω,
        bernoulliWeight (sparseP k (sparseM k n)) ω < 1 := by
      have := sum_filter_or_le (bernoulliWeight_nonneg hp0 hp1) bad1 bad2; linarith
    obtain ⟨ω, hω⟩ := exists_not_bad_of_sum_lt_one hlt
    refine ⟨graphOf ω, inferInstance, fun I hI ↦ ?_, fun R hR_lb hR_le ↦ ?_⟩
    · by_contra hnot; push Not at hnot
      obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hnot
      exact hω (Or.inr ⟨I', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI'card⟩,
        all_false_of_isIndepSet ω fun u hu v hv huv ↦ hI (hI'sub hu) (hI'sub hv) huv⟩)
    · have hR_pos : (0 : ℝ) < (#R : ℝ) := lt_of_lt_of_le (by positivity) hR_lb
      by_cases hr0 : #R < sparseR0 k
      · have hR_lt2 : #R < 2 := by
          have := Nat.ceil_le.mpr hR_lb
          have : max 2 (Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 2) /
              (16 * (Real.log (k : ℝ)) ^ 2))) = sparseR0 k := rfl
          omega
        have hempty : ((graphOf ω).induce (R : Set (Fin (sparseM k n)))).edgeFinset = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
            rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
            have hsub : ({u, v} : Finset (Fin (sparseM k n))) ⊆ R := fun x hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have := (Finset.card_pair he.ne).symm.trans_le (Finset.card_le_card hsub); omega
        rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
      · by_contra hnot; push Not at hnot
        have hsR_pairs : Nat.ceil ((#R : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3) ≤
            #((pairsOf R).filter fun e ↦ ω e = true) :=
          (Nat.ceil_le.mpr hnot).trans (card_induce_edgeFinset_le ω R)
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsR_pairs
        exact hω (Or.inl ⟨#R, Finset.mem_Icc.mpr ⟨not_lt.mp hr0, hR_le⟩, R,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, T,
          Finset.mem_powersetCard.mpr ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩,
          fun e he ↦ (Finset.mem_filter.mp (hTsub he)).2⟩)

/-- For every `k ≥ 3`, there exists `c > 0` such that for every `n > 2 ^ k`, there is a simple
graph `G` on `m = ⌊c (n / log n)^{√k / (64 log^5 k)}⌋` vertices with independence number `< n` and
fewer than `r^2 / log^3 k` edges induced on every vertex subset of size
`√k / (16 log^2 k) ≤ r ≤ k`. -/
theorem exists_sparse_high_clique_graph (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 2 ^ k < n →
        let m : ℕ :=
          Nat.floor (c * ((n : ℝ) / Real.log (n : ℝ)) ^
            (Real.sqrt (k : ℝ) / (64 * (Real.log (k : ℝ)) ^ 5)))
        ∃ (G : SimpleGraph (Fin m)) (_ : DecidableRel G.Adj),
          (∀ I : Finset (Fin m), G.IsIndepSet (I : Set (Fin m)) → #I < n) ∧
          (∀ R : Finset (Fin m),
            (k : ℝ) ^ ((1 : ℝ) / 2) / (16 * (Real.log (k : ℝ)) ^ 2) ≤ (#R : ℝ) →
            #R ≤ k →
            (#(G.induce (R : Set (Fin m))).edgeFinset : ℝ) <
              (#R : ℝ) ^ 2 / (Real.log (k : ℝ)) ^ 3) := by
  obtain ⟨hα_pos, _, _⟩ := sparseP_bounds hk le_rfl
  exact ⟨sparseC k, lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _),
    fun _ hn ↦ exists_sparse_graph_at hk hn⟩

end

end Papers.arxiv_2404_02021
