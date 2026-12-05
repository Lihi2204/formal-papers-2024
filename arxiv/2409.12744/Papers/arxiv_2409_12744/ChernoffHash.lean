module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.IOAmplification
public import Papers.arxiv_2409_12744.Preliminaries
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.AffineHash
public import CslibFrontier.Probability.BitString.AffineHash.Word
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PairwiseIndependentHash
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance.ClosedForm

/-!
# Total Variation Distance, Empirical Chernoff Tails, and Pairwise-Independent Hashing

Shared finite probability and hashing helpers for `DistInverter.lean`, `Extrapolation.lean`,
`UniformHMS.lean`, and `AvgHardness.lean`:

* `tvDistList`, `tvDistList_map_le`, `dist_map_bool_le_tvDistList`: fixed-width statistical
  distance on `PMF (List Bool)`.
* `chernoff_pi_additive`, `listRows_additive_tail`, `listRows_lower_tail_of_ge`,
  `listRows_upper_tail_of_lt`, `listRows_all_false_le`: additive and multiplicative Chernoff bounds
  for independent `m`-bit trial rows `BitString.listRows T m w`.
* `wordAffineHash_collision_prob_le`: collision bound for pairwise-independent affine hashing.
* `uniformList_boundedBinaryValue_eq`: exact uniform distribution of `boundedBinaryValue`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.BitString Cslib.BitString.LinearHash
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Statistical distance on fixed-length bit strings -/

private theorem tsum_finset_sum_ennreal {ι α : Type*}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj, ih]
    rw [← tsum_add]

/-- Total variation distance on `PMF (List Bool)` specialized to fixed word length `m`. -/
@[expose] noncomputable def tvDistList (m : ℕ) (p q : PMF (List Bool)) : ℝ :=
  dist (p.map (BitString.ofList m)) (q.map (BitString.ofList m))

theorem tvDistList_eq (m : ℕ) (p q : PMF (List Bool)) :
    tvDistList m p q = dist (p.map (BitString.ofList m)) (q.map (BitString.ofList m)) := rfl

theorem tvDistList_nonneg (m : ℕ) (p q : PMF (List Bool)) : 0 ≤ tvDistList m p q :=
  dist_nonneg

theorem tvDistList_le_one (m : ℕ) (p q : PMF (List Bool)) : tvDistList m p q ≤ 1 :=
  PMF.dist_le_one _ _

theorem tvDistList_symm (m : ℕ) (p q : PMF (List Bool)) :
    tvDistList m p q = tvDistList m q p :=
  dist_comm _ _

theorem tvDistList_triangle (m : ℕ) (p q r : PMF (List Bool)) :
    tvDistList m p r ≤ tvDistList m p q + tvDistList m q r :=
  dist_triangle _ _ _

theorem tvDistList_map_le {m₁ m₂ : ℕ} (p q : PMF (List Bool))
    (hp : ∀ x ∈ p.support, x.length = m₁) (hq : ∀ x ∈ q.support, x.length = m₁)
    (f : List Bool → List Bool) :
    tvDistList m₂ (p.map f) (q.map f) ≤ tvDistList m₁ p q := by
  unfold tvDistList
  let g : BitString m₁ → BitString m₂ := fun u => BitString.ofList m₂ (f (List.ofFn u))
  have hp_eq : (p.map f).map (BitString.ofList m₂) = (p.map (BitString.ofList m₁)).map g := by
    rw [PMF.map_comp, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support p _ _ fun x hx => ?_
    simp [g, BitString.ofFn_ofList (hp x hx)]
  have hq_eq : (q.map f).map (BitString.ofList m₂) = (q.map (BitString.ofList m₁)).map g := by
    rw [PMF.map_comp, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support q _ _ fun x hx => ?_
    simp [g, BitString.ofFn_ofList (hq x hx)]
  rw [hp_eq, hq_eq]
  exact PMF.dist_map_le _ _ g

theorem dist_map_bool_le_tvDistList {m : ℕ} (p q : PMF (List Bool))
    (hp : ∀ x ∈ p.support, x.length = m) (hq : ∀ x ∈ q.support, x.length = m)
    (f : List Bool → Bool) :
    dist (p.map f) (q.map f) ≤ tvDistList m p q := by
  unfold tvDistList
  let g : BitString m → Bool := fun u => f (List.ofFn u)
  have hp_eq : p.map f = (p.map (BitString.ofList m)).map g := by
    rw [PMF.map_comp]
    refine Probability.PMF.map_congr_on_support p _ _ fun x hx => ?_
    simp [g, BitString.ofFn_ofList (hp x hx)]
  have hq_eq : q.map f = (q.map (BitString.ofList m)).map g := by
    rw [PMF.map_comp]
    refine Probability.PMF.map_congr_on_support q _ _ fun x hx => ?_
    simp [g, BitString.ofFn_ofList (hq x hx)]
  rw [hp_eq, hq_eq]
  exact PMF.dist_map_le _ _ g

/-! ### Section 2: Chernoff empirical tails -/

private lemma exp_sub_one_le_of_le_half {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ t + 2 * t ^ 2 := by
  have hden : 0 < 1 - t := by linarith
  have hexp_neg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hexp_le : Real.exp t ≤ (1 - t)⁻¹ := by
    calc Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 - t)⁻¹ := inv_anti₀ hden hexp_neg
  have hprod : (1 - t) * (1 + t + 2 * t ^ 2) = 1 + t ^ 2 * (1 - 2 * t) := by ring
  have hnonneg : 0 ≤ t ^ 2 * (1 - 2 * t) := mul_nonneg (sq_nonneg t) (by linarith)
  have hinv_le : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hden]
    linarith
  linarith

/-- Two-sided additive Chernoff bound for `[0, 1]`-valued independent trial indicators over a
finite product `Cslib.Probability.PMF.pi`. -/
theorem chernoff_pi_additive {T : ℕ} {α : Type*} [Fintype α]
    (q : PMF α) (score : α → ℝ) (hscore : ∀ a ∈ q.support, score a ∈ Set.Icc 0 1)
    {p ε : ℝ} (hp : ∑ a, (q a).toReal * score a = p) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin T => q)).toOuterMeasure
      {ω | ε * (T : ℝ) ≤ |∑ i : Fin T, score (ω i) - p * (T : ℝ)|}).toReal ≤
        2 * Real.exp (-((T : ℝ) * ε ^ 2 / 8)) := by
  have hp0 : 0 ≤ p := by
    rw [← hp]
    refine Finset.sum_nonneg fun a _ => ?_
    by_cases ha : a ∈ q.support
    · exact mul_nonneg ENNReal.toReal_nonneg (hscore a ha).1
    · rw [(q.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul]
  have hp1 : p ≤ 1 := by
    rw [← hp]
    calc ∑ a, (q a).toReal * score a
        ≤ ∑ a, (q a).toReal * 1 := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : a ∈ q.support
          · exact mul_le_mul_of_nonneg_left (hscore a ha).2 ENNReal.toReal_nonneg
          · rw [(q.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]
      _ = 1 := by simp [sum_toReal]
  have hmean : ∑ _i : Fin T, ∑ a, (q a).toReal * score a = p * (T : ℝ) := by
    rw [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hup := Cslib.Probability.PMF.pi_sum_ge_le_exp (fun _ : Fin T => q) (fun _ a => score a)
    (fun _ a ha => hscore a ha) (t := ε / 4) (by positivity) (p * (T : ℝ) + ε * (T : ℝ))
  have hlo := Cslib.Probability.PMF.pi_sum_le_le_exp (fun _ : Fin T => q) (fun _ a => score a)
    (fun _ a ha => hscore a ha) (t := -(ε / 4)) (by linarith) (p * (T : ℝ) - ε * (T : ℝ))
  have hexp_up : Real.exp (ε / 4) - 1 ≤ ε / 4 + 2 * (ε / 4) ^ 2 :=
    exp_sub_one_le_of_le_half (by positivity) (by linarith)
  have hexp_lo : Real.exp (-(ε / 4)) - 1 ≤ -(ε / 4) + (ε / 4) ^ 2 / 2 := by
    linarith [Real.exp_neg_le_one_sub_add_sq_div_two (show (0 : ℝ) ≤ ε / 4 by positivity)]
  have hbound_up : -(ε / 4) * (p * (T : ℝ) + ε * (T : ℝ)) +
      (p * (T : ℝ)) * (Real.exp (ε / 4) - 1) ≤ -((T : ℝ) * ε ^ 2 / 8) := by
    have h1 : (p * (T : ℝ)) * (Real.exp (ε / 4) - 1) ≤
        (p * (T : ℝ)) * (ε / 4 + 2 * (ε / 4) ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_up (by positivity)
    have h2 : (p * (T : ℝ)) * (2 * (ε / 4) ^ 2) ≤ (T : ℝ) * (2 * (ε / 4) ^ 2) := by
      have : 0 ≤ (T : ℝ) * (2 * (ε / 4) ^ 2) := by positivity
      nlinarith
    nlinarith
  have hbound_lo : -(-(ε / 4)) * (p * (T : ℝ) - ε * (T : ℝ)) +
      (p * (T : ℝ)) * (Real.exp (-(ε / 4)) - 1) ≤ -((T : ℝ) * ε ^ 2 / 8) := by
    have h1 : (p * (T : ℝ)) * (Real.exp (-(ε / 4)) - 1) ≤
        (p * (T : ℝ)) * (-(ε / 4) + (ε / 4) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hexp_lo (by positivity)
    have h2 : (p * (T : ℝ)) * ((ε / 4) ^ 2 / 2) ≤ (T : ℝ) * ((ε / 4) ^ 2 / 2) := by
      have : 0 ≤ (T : ℝ) * ((ε / 4) ^ 2 / 2) := by positivity
      nlinarith
    nlinarith
  rw [hmean] at hup hlo
  have hup' := hup.trans (Real.exp_le_exp.mpr hbound_up)
  have hlo' := hlo.trans (Real.exp_le_exp.mpr hbound_lo)
  have hunion := Cslib.Probability.PMF.toOuterMeasure_abs_sub_ge_toReal_le
    (Cslib.Probability.PMF.pi (fun _ : Fin T => q))
    (fun ω => ∑ i : Fin T, score (ω i)) (p * (T : ℝ)) (ε * (T : ℝ))
  linarith

/-- Bridge between a `Fin T → BitString m` predicate and `Cslib.Probability.PMF.pi` over
uniform `m`-bit strings. -/
lemma uniformList_blocks_pi (T m : ℕ) :
    (BitString.uniformList (T * m)).map
      (fun w => (fun i : Fin T => BitString.block (BitString.ofList (T * m) w) i)) =
      Cslib.Probability.PMF.pi (fun _ : Fin T => PMF.uniformOfFintype (BitString m)) := by
  have h1 : BitString.uniformList (T * m) =
      (PMF.uniformOfFintype (BitString (T * m))).map List.ofFn := rfl
  rw [h1, PMF.map_comp]
  have heq : (PMF.uniformOfFintype (BitString (T * m))).map
      ((fun w i => BitString.block (BitString.ofList (T * m) w) i) ∘ List.ofFn) =
      (PMF.uniformOfFintype (BitString (T * m))).map (BitString.blocksEquiv) := by
    refine Probability.PMF.map_congr_on_support _ _ _ fun u _ => ?_
    ext i j
    simp [BitString.ofList_ofFn]
  rw [heq]
  ext ω
  simp only [PMF.map_apply, Cslib.Probability.PMF.pi_apply, PMF.uniformOfFintype_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, ENNReal.inv_pow]
  rw [tsum_eq_single (BitString.blocksEquiv.symm ω)]
  · simp [← pow_mul, Nat.mul_comm]
  · intro u hu
    have hne : ω ≠ BitString.blocksEquiv u := fun h => hu (by rw [h]; simp)
    rw [ite_eq_right_iff]
    intro h
    exact absurd h hne

private lemma toOuterMeasure_map_eq {α β : Type*} (μ : PMF α) (f : α → β) (s : Set β) :
    (μ.map f).toOuterMeasure s = μ.toOuterMeasure (f ⁻¹' s) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  simp only [Set.indicator_apply, PMF.map_apply]
  calc ∑' b : β, (if b ∈ s then ∑' a : α, if b = f a then μ a else 0 else 0)
      = ∑' b : β, ∑' a : α, (if b = f a ∧ f a ∈ s then μ a else 0) := by
        refine tsum_congr fun b => ?_
        by_cases hb : b ∈ s
        · simp only [hb, ↓reduceIte]
          refine tsum_congr fun a => ?_
          by_cases hbf : b = f a
          · subst b; simp [hb]
          · simp [hbf]
        · simp only [hb, ↓reduceIte]
          symm; refine tsum_eq_zero_iff.mpr fun a => ?_
          by_cases hbf : b = f a
          · subst b; simp [hb]
          · simp [hbf]
    _ = ∑' a : α, ∑' b : β, (if b = f a ∧ f a ∈ s then μ a else 0) := tsum_comm
    _ = ∑' a : α, if f a ∈ s then μ a else 0 := by
        refine tsum_congr fun a => ?_
        rw [tsum_eq_single (f a)]
        · simp
        · intro b hb; simp [hb]

private lemma mean_pred_eq (m : ℕ) (pred : List Bool → Bool) :
    ∑ u : BitString m,
      ((PMF.uniformOfFintype (BitString m) u).toReal *
        if pred (List.ofFn u) = true then (1 : ℝ) else 0) =
    (((BitString.uniformList m).map pred) true).toReal := by
  dsimp only [BitString.uniformList]
  rw [PMF.map_comp, PMF.map_apply, ENNReal.tsum_toReal_eq (fun _ => by
    split_ifs <;> simp), tsum_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Function.comp_def, PMF.uniformOfFintype_apply]
  rcases Bool.eq_false_or_eq_true (pred (List.ofFn u)) with h | h <;> simp [h]

private lemma countP_listRows_eq_sum_score (T m : ℕ) (pred : List Bool → Bool) (w : List Bool) :
    (((BitString.listRows T m w).countP (fun r => pred r) : ℕ) : ℝ) =
      ∑ i : Fin T, (fun u : BitString m => if pred (List.ofFn u) = true then (1 : ℝ) else 0)
        (BitString.block (BitString.ofList (T * m) w) i) := by
  rw [BitString.listRows_eq_ofFn T m w, List.countP_ofFn, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true
      (pred (List.ofFn (BitString.block (BitString.ofList (T * m) w) i))) with h | h <;>
    simp [h]

/-- Additive Chernoff bound for empirical counts over `T` independent `m`-bit rows
`listRows T m w`. -/
theorem listRows_additive_tail (T m : ℕ) (pred : List Bool → Bool) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let p : ℝ := (((BitString.uniformList m).map pred) true).toReal
    (((BitString.uniformList (T * m)).map fun w =>
      decide (ε * (T : ℝ) ≤
        |(((BitString.listRows T m w).countP (fun r => pred r) : ℕ) : ℝ) - p * (T : ℝ)|))
      true).toReal ≤
        2 * Real.exp (-((T : ℝ) * ε ^ 2 / 8)) := by
  intro p
  classical
  let q : PMF (BitString m) := PMF.uniformOfFintype (BitString m)
  let score : BitString m → ℝ := fun u => if pred (List.ofFn u) = true then 1 else 0
  have hscore : ∀ u ∈ q.support, score u ∈ Set.Icc 0 1 := fun u _ => by
    dsimp [score]; split_ifs <;> simp
  have hp_eq : ∑ u : BitString m, (q u).toReal * score u = p :=
    (mean_pred_eq m pred).symm.symm
  have hch := chernoff_pi_additive (T := T) q score hscore hp_eq hε0 hε1
  have hmap_eq :
      ((BitString.uniformList (T * m)).map fun w =>
        decide (ε * (T : ℝ) ≤
          |(((BitString.listRows T m w).countP (fun r => pred r) : ℕ) : ℝ) - p * (T : ℝ)|))
        true =
      (Cslib.Probability.PMF.pi (fun _ : Fin T => q)).toOuterMeasure
        {ω | ε * (T : ℝ) ≤ |∑ i : Fin T, score (ω i) - p * (T : ℝ)|} := by
    rw [← uniformList_blocks_pi T m, toOuterMeasure_map_eq, PMF.toOuterMeasure_apply,
      PMF.map_apply]
    refine tsum_congr fun w => ?_
    have hcnt := countP_listRows_eq_sum_score T m pred w
    rw [Set.indicator_apply]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    dsimp only [score]
    rw [← hcnt]
    by_cases hev : ε * (T : ℝ) ≤
        |(((BitString.listRows T m w).countP (fun r => pred r) : ℕ) : ℝ) - p * (T : ℝ)|
    · simp [hev]
    · simp [hev]
  rw [← hmap_eq] at hch
  exact hch

/-- One-sided lower tail for `listRows`: if true probability `p ≥ 3 / (8 * C)`, then having
at most `T / (4 * C)` hits occurs with probability at most `exp (-(T : ℝ) / (48 * C))`. -/
theorem listRows_lower_tail_of_ge (T m C : ℕ) (_hC : 1 ≤ C) (pred : List Bool → Bool)
    (hp : 3 / (8 * (C : ℝ)) ≤ (((BitString.uniformList m).map pred) true).toReal) :
    (((BitString.uniformList (T * m)).map fun w =>
      decide ((BitString.listRows T m w).countP (fun r => pred r) ≤ T / (4 * C))) true).toReal ≤
        Real.exp (-((T : ℝ) / (48 * (C : ℝ)))) := by
  classical
  let q : PMF (BitString m) := PMF.uniformOfFintype (BitString m)
  let score : BitString m → ℝ := fun u => if pred (List.ofFn u) = true then 1 else 0
  have hscore : ∀ u ∈ q.support, score u ∈ Set.Icc 0 1 := fun u _ => by
    dsimp [score]; split_ifs <;> simp
  have hmean_ge : (3 / (8 * (C : ℝ))) * (T : ℝ) ≤
      ∑ _i : Fin T, ∑ u : BitString m, (q u).toReal * score u := by
    have hp_eq : ∑ u : BitString m, (q u).toReal * score u =
        (((BitString.uniformList m).map pred) true).toReal := mean_pred_eq m pred
    rw [hp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin T => q)
    (fun _ u => score u) (fun _ u hu => hscore u hu)
    (μ := (3 / (8 * (C : ℝ))) * (T : ℝ)) (δ := 1 / 3) hmean_ge (by positivity)
  have hsub :
      ((BitString.uniformList (T * m)).map fun w =>
        decide ((BitString.listRows T m w).countP (fun r => pred r) ≤ T / (4 * C))) true ≤
      (Cslib.Probability.PMF.pi (fun _ : Fin T => q)).toOuterMeasure
        {ω | ∑ i : Fin T, score (ω i) ≤ (1 - 1 / 3) * ((3 / (8 * (C : ℝ))) * (T : ℝ))} := by
    rw [← uniformList_blocks_pi T m, toOuterMeasure_map_eq, PMF.toOuterMeasure_apply,
      PMF.map_apply]
    refine tsum_le_tsum fun w => ?_
    have hcnt := countP_listRows_eq_sum_score T m pred w
    by_cases hev : (BitString.listRows T m w).countP (fun r => pred r) ≤ T / (4 * C)
    · have hle_r : ∑ i : Fin T, score (BitString.block (BitString.ofList (T * m) w) i) ≤
          (1 - 1 / 3) * ((3 / (8 * (C : ℝ))) * (T : ℝ)) := by
        rw [← hcnt]
        have h1 : (((BitString.listRows T m w).countP (fun r => pred r) : ℕ) : ℝ) ≤
            ((T / (4 * C) : ℕ) : ℝ) := by exact_mod_cast hev
        have h2 : ((T / (4 * C) : ℕ) : ℝ) * ((4 * C : ℕ) : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self T (4 * C)
        have h4C : (0 : ℝ) < (4 * C : ℕ) := by positivity
        have h3 : ((T / (4 * C) : ℕ) : ℝ) ≤ (T : ℝ) / ((4 * C : ℕ) : ℝ) :=
          (le_div_iff₀ h4C).mpr h2
        push_cast at h3
        have h4 : (T : ℝ) / (4 * (C : ℝ)) = (1 - 1 / 3) * ((3 / (8 * (C : ℝ))) * (T : ℝ)) := by
          field_simp; ring
        linarith
      rw [Set.indicator_of_mem (show _ ∈ _ from hle_r)]
      simp [hev]
    · simp [hev]
  have hexp_eq : -((1 / 3 : ℝ) ^ 2 * ((3 / (8 * (C : ℝ))) * (T : ℝ)) / 2) =
      -((T : ℝ) / (48 * (C : ℝ))) := by
    have hCpos : (C : ℝ) ≠ 0 := by positivity
    field_simp [hCpos]
    ring
  rw [hexp_eq] at hch
  have htop : (Cslib.Probability.PMF.pi (fun _ : Fin T => q)).toOuterMeasure
      {ω | ∑ i : Fin T, score (ω i) ≤ (1 - 1 / 3) * ((3 / (8 * (C : ℝ))) * (T : ℝ))} ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    rw [PMF.toOuterMeasure_apply, ← (Cslib.Probability.PMF.pi (fun _ : Fin T => q)).tsum_coe]
    exact tsum_le_tsum fun b => Set.indicator_le_self _ _ b
  exact (ENNReal.toReal_mono htop hsub).trans hch

/-- One-sided upper tail for `listRows`: if true probability `p ≤ 1 / (8 * C)`, then having at
least `T / (4 * C) + 1` hits occurs with probability at most `exp (-(T : ℝ) / (24 * C))`. -/
theorem listRows_upper_tail_of_lt (T m C : ℕ) (hC : 1 ≤ C) (pred : List Bool → Bool)
    (hp : (((BitString.uniformList m).map pred) true).toReal ≤ 1 / (8 * (C : ℝ))) :
    (((BitString.uniformList (T * m)).map fun w =>
      decide (T / (4 * C) < (BitString.listRows T m w).countP (fun r => pred r))) true).toReal ≤
        Real.exp (-((T : ℝ) / (24 * (C : ℝ)))) := by
  classical
  let q : PMF (BitString m) := PMF.uniformOfFintype (BitString m)
  let score : BitString m → ℝ := fun u => if pred (List.ofFn u) = true then 1 else 0
  have hscore : ∀ u ∈ q.support, score u ∈ Set.Icc 0 1 := fun u _ => by
    dsimp [score]; split_ifs <;> simp
  have hmean_le : ∑ _i : Fin T, ∑ u : BitString m, (q u).toReal * score u ≤
      (1 / (8 * (C : ℝ))) * (T : ℝ) := by
    have hp_eq : ∑ u : BitString m, (q u).toReal * score u =
        (((BitString.uniformList m).map pred) true).toReal := mean_pred_eq m pred
    rw [hp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one (fun _ : Fin T => q)
    (fun _ u => score u) (fun _ u hu => hscore u hu)
    (μ := (1 / (8 * (C : ℝ))) * (T : ℝ)) (δ := 1) hmean_le zero_le_one le_rfl
  have hsub :
      ((BitString.uniformList (T * m)).map fun w =>
        decide (T / (4 * C) < (BitString.listRows T m w).countP (fun r => pred r))) true ≤
      (Cslib.Probability.PMF.pi (fun _ : Fin T => q)).toOuterMeasure
        {ω | (1 + 1) * ((1 / (8 * (C : ℝ))) * (T : ℝ)) ≤ ∑ i : Fin T, score (ω i)} := by
    rw [← uniformList_blocks_pi T m, toOuterMeasure_map_eq, PMF.toOuterMeasure_apply,
      PMF.map_apply]
    refine tsum_le_tsum fun w => ?_
    have hcnt := countP_listRows_eq_sum_score T m pred w
    by_cases hev : T / (4 * C) < (BitString.listRows T m w).countP (fun r => pred r)
    · have hge_r : (1 + 1) * ((1 / (8 * (C : ℝ))) * (T : ℝ)) ≤
          ∑ i : Fin T, score (BitString.block (BitString.ofList (T * m) w) i) := by
        rw [← hcnt]
        have hnat : T < (BitString.listRows T m w).countP (fun r => pred r) * (4 * C) := by
          have := Nat.lt_div_mul_add (by omega : 0 < 4 * C) (a := T)
          nlinarith
        have hreal : (T : ℝ) ≤
            (((BitString.listRows T m w).countP (fun r => pred r) : ℕ) : ℝ) * (4 * (C : ℝ)) := by
          exact_mod_cast hnat.le
        have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
        have h1 : (T : ℝ) / (4 * (C : ℝ)) ≤
            (((BitString.listRows T m w).countP (fun r => pred r) : ℕ) : ℝ) :=
          (div_le_iff₀ (by positivity)).mpr hreal
        have h2 : (1 + 1) * ((1 / (8 * (C : ℝ))) * (T : ℝ)) = (T : ℝ) / (4 * (C : ℝ)) := by
          field_simp [hCpos.ne']; ring
        linarith
      rw [Set.indicator_of_mem (show _ ∈ _ from hge_r)]
      simp [hev]
    · simp [hev]
  have hexp_eq : -(1 ^ 2 * ((1 / (8 * (C : ℝ))) * (T : ℝ)) / 3) =
      -((T : ℝ) / (24 * (C : ℝ))) := by
    have hCpos : (C : ℝ) ≠ 0 := by positivity
    field_simp [hCpos]
    ring
  rw [hexp_eq] at hch
  have htop : (Cslib.Probability.PMF.pi (fun _ : Fin T => q)).toOuterMeasure
      {ω | (1 + 1) * ((1 / (8 * (C : ℝ))) * (T : ℝ)) ≤ ∑ i : Fin T, score (ω i)} ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    rw [PMF.toOuterMeasure_apply, ← (Cslib.Probability.PMF.pi (fun _ : Fin T => q)).tsum_coe]
    exact tsum_le_tsum fun b => Set.indicator_le_self _ _ b
  exact (ENNReal.toReal_mono htop hsub).trans hch

/-- Independence-of-trials failure bound: `T` independent `listRows` trials ALL fail `pred` with
probability `(1 - p) ^ T`. -/
theorem listRows_all_false_le (T m : ℕ) (pred : List Bool → Bool) :
    (((BitString.uniformList (T * m)).map fun w =>
      decide (∀ r ∈ BitString.listRows T m w, pred r = false)) true).toReal ≤
        (1 - (((BitString.uniformList m).map pred) true).toReal) ^ T := by
  let μ : PMF Bool := (BitString.uniformList m).map pred
  let p_fail : ℝ := (μ false).toReal
  have hp_eq : 1 - (((BitString.uniformList m).map pred) true).toReal = p_fail := by
    have hsum : (μ true).toReal + (μ false).toReal = 1 := by
      have h1 := μ.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h2
    dsimp only [μ] at hsum
    linarith
  rw [hp_eq]
  have hlaw :
      (BitString.uniformList (T * m)).map
        (fun w => decide (∀ r ∈ BitString.listRows T m w, pred r = false)) =
      (Cslib.Probability.PMF.iid μ T).map (fun v => decide (∀ i : Fin T, v i = false)) := by
    have hL : (fun w => decide (∀ r ∈ BitString.listRows T m w, pred r = false)) =
        (fun bs => decide (∀ b ∈ bs, b = false)) ∘
          (fun w => (BitString.listRows T m w).map pred) := by
      funext w
      dsimp only [Function.comp_apply]
      apply decide_eq_decide.mpr
      simp
    rw [hL, ← PMF.map_comp, BitString.uniformList_map_listRows, PMF.map_comp]
    congr 1
    funext v
    dsimp only [Function.comp_apply]
    apply decide_eq_decide.mpr
    simp [List.mem_ofFn]
  have heval :
      (((Cslib.Probability.PMF.iid μ T).map (fun v => decide (∀ i : Fin T, v i = false)))
        true).toReal = p_fail ^ T := by
    rw [PMF.map_apply, tsum_eq_single (fun _ : Fin T => false)]
    · rw [Cslib.Probability.PMF.iid_apply]
      simp [ENNReal.toReal_pow, p_fail]
    · intro v hv
      have hnot : ¬ ∀ i : Fin T, v i = false := fun h => hv (funext h)
      simp [hnot]
  rw [hlaw, heval]

/-! ### Section 3: Pairwise-independent affine hash uniqueness & boundedBinaryValue -/

/-- Exact uniqueness bound for `affineHash`. -/
theorem wordAffineHash_collision_prob_le (k m : ℕ) (S : Finset (BitString m)) (r : BitString m) :
    (((BitString.uniformList (k * m + k)).map fun seed =>
      decide (∃ r' ∈ S, r' ≠ r ∧
        wordAffineHash k seed (List.ofFn r') = wordAffineHash k seed (List.ofFn r)))
      true).toReal ≤ ((S.erase r).card : ℝ) / (2 : ℝ) ^ k := by
  have hh := isPairwiseIndependentHash_affineHash k m
  have hsingle : ∀ r' ∈ S.erase r,
      (((BitString.uniformList (k * m + k)).map fun seed =>
        decide (wordAffineHash k seed (List.ofFn r') = wordAffineHash k seed (List.ofFn r)))
        true).toReal ≤ 1 / (2 : ℝ) ^ k := by
    intro r' hr'
    have hne : r' ≠ r := Finset.ne_of_mem_erase hr'
    let badSeeds : Finset ((Fin k → BitString m) × BitString k) :=
      Finset.univ.filter fun s => LinearHash.affineHash s r' = LinearHash.affineHash s r
    have hcard_eq : (badSeeds.card : ℝ) ≤ (Fintype.card ((Fin k → BitString m) × BitString k) : ℝ) /
        (2 : ℝ) ^ k := by
      have hdisj : badSeeds = Finset.biUnion Finset.univ
          (fun y : BitString k => Finset.univ.filter fun s =>
            LinearHash.affineHash s r' = y ∧ LinearHash.affineHash s r = y) := by
        ext s
        simp only [badSeeds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h => ⟨LinearHash.affineHash s r, h, rfl⟩,
          fun ⟨y, h1, h2⟩ => h1.trans h2.symm⟩
      rw [hdisj, Finset.card_biUnion (fun y₁ _ y₂ _ hy =>
          Finset.disjoint_filter.mpr fun s _ h1 h2 =>
        hy (h1.2.symm.trans h2.2))]
      have hterm : ∀ y : BitString k,
          ((Finset.univ.filter fun s : (Fin k → BitString m) × BitString k =>
            LinearHash.affineHash s r' = y ∧ LinearHash.affineHash s r = y).card : ℝ) =
          (Fintype.card ((Fin k → BitString m) × BitString k) : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by
        intro y
        have hd := hh.dens_filter_apply_eq_and_apply_eq hne y y
        rw [Finset.dens, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hd
        have htot : (0 : ℚ≥0) < (Fintype.card ((Fin k → BitString m) × BitString k) : ℚ≥0) := by
          exact_mod_cast
            (Fintype.card_pos : 0 < Fintype.card ((Fin k → BitString m) × BitString k))
        rw [div_eq_iff htot.ne'] at hd
        have hnat : (Finset.univ.filter fun s : (Fin k → BitString m) × BitString k =>
            LinearHash.affineHash s r' = y ∧ LinearHash.affineHash s r = y).card * (2 ^ k) ^ 2 =
            Fintype.card ((Fin k → BitString m) × BitString k) := by
          have hq : ((Finset.univ.filter fun s : (Fin k → BitString m) × BitString k =>
              LinearHash.affineHash s r' = y ∧ LinearHash.affineHash s r = y).card : ℚ≥0) *
              (((2 ^ k : ℕ) : ℚ≥0) ^ 2) =
              Fintype.card ((Fin k → BitString m) × BitString k) := by
            rw [hd, mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]
          exact_mod_cast hq
        have hreal : ((Finset.univ.filter fun s : (Fin k → BitString m) × BitString k =>
            LinearHash.affineHash s r' = y ∧ LinearHash.affineHash s r = y).card : ℝ) *
            ((2 : ℝ) ^ k) ^ 2 =
            (Fintype.card ((Fin k → BitString m) × BitString k) : ℝ) := by
          exact_mod_cast hnat
        exact eq_div_of_mul_eq (by positivity) hreal
      push_cast
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hpow2 : (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k := by push_cast; rfl
      rw [hpow2]
      field_simp [h2k]
      exact le_rfl
    have hprob_eq :
        (((BitString.uniformList (k * m + k)).map fun seed =>
          decide (wordAffineHash k seed (List.ofFn r') = wordAffineHash k seed (List.ofFn r)))
          true).toReal =
        (badSeeds.card : ℝ) / (Fintype.card ((Fin k → BitString m) × BitString k) : ℝ) := by
      have hmap_equiv :
          (BitString.uniformList (k * m + k)).map
            (fun seed => decide (wordAffineHash k seed (List.ofFn r') =
              wordAffineHash k seed (List.ofFn r))) =
          (PMF.uniformOfFintype ((Fin k → BitString m) × BitString k)).map
            (fun s => decide (LinearHash.affineHash s r' = LinearHash.affineHash s r)) := by
        rw [BitString.uniformList, PMF.map_comp]
        have h1 : (PMF.uniformOfFintype (BitString (k * m + k))).map
            ((fun seed => decide (wordAffineHash k seed (List.ofFn r') =
              wordAffineHash k seed (List.ofFn r))) ∘ List.ofFn) =
            (PMF.uniformOfFintype (BitString (k * m + k))).map
            (fun seed => decide (LinearHash.affineHash (affineSeedEquiv k m seed) r' =
              LinearHash.affineHash (affineSeedEquiv k m seed) r)) := by
          refine Probability.PMF.map_congr_on_support _ _ _ fun seed _ => ?_
          simp only [Function.comp_apply, wordAffineHash_eq_ofFn, List.ofFn_inj,
            affineSeedEquiv_apply]
        have h2 : (PMF.uniformOfFintype (BitString (k * m + k))).map
            (fun seed => decide (LinearHash.affineHash (affineSeedEquiv k m seed) r' =
              LinearHash.affineHash (affineSeedEquiv k m seed) r)) =
            ((PMF.uniformOfFintype (BitString (k * m + k))).map (affineSeedEquiv k m)).map
            (fun s => decide (LinearHash.affineHash s r' = LinearHash.affineHash s r)) := by
          rw [PMF.map_comp]
          rfl
        rw [h1, h2]
        congr 1
        refine PMF.ext fun s => ?_
        rw [PMF.map_apply, tsum_eq_single ((affineSeedEquiv k m).symm s)]
        · simp [PMF.uniformOfFintype_apply, Fintype.card_congr (affineSeedEquiv k m)]
        · intro b hb
          split_ifs with h
          · exact absurd (by subst h; exact ((affineSeedEquiv k m).symm_apply_apply b).symm) hb
          · rfl
      rw [hmap_equiv, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> simp)]
      trans (∑ _s ∈ badSeeds,
          ((PMF.uniformOfFintype ((Fin k → BitString m) × BitString k)) _s).toReal)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : LinearHash.affineHash s r' = LinearHash.affineHash s r <;>
          simp [hs]
      · simp [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hprob_eq]
    have htot : (0 : ℝ) < (Fintype.card ((Fin k → BitString m) × BitString k) : ℝ) := by
      positivity
    rw [div_le_div_iff₀ htot (by positivity)]
    have := mul_le_mul_of_nonneg_right hcard_eq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ h2k] at this
    simpa [one_mul] using this
  have hunion :
      ((BitString.uniformList (k * m + k)).map fun seed =>
        decide (∃ r' ∈ S, r' ≠ r ∧
          wordAffineHash k seed (List.ofFn r') = wordAffineHash k seed (List.ofFn r))) true ≤
      ∑ r' ∈ S.erase r, ((BitString.uniformList (k * m + k)).map fun seed =>
        decide (wordAffineHash k seed (List.ofFn r') =
          wordAffineHash k seed (List.ofFn r))) true := by
    rw [PMF.map_apply]
    simp_rw [PMF.map_apply]
    rw [tsum_finset_sum_ennreal]
    refine tsum_le_tsum fun seed => ?_
    by_cases hex : ∃ r' ∈ S, r' ≠ r ∧
        wordAffineHash k seed (List.ofFn r') = wordAffineHash k seed (List.ofFn r)
    · rcases hex with ⟨r'₀, hr'₀S, hr'₀ne, hr'₀eq⟩
      have hr'₀ : r'₀ ∈ S.erase r := Finset.mem_erase.mpr ⟨hr'₀ne, hr'₀S⟩
      have hL : (true = decide (∃ r' ∈ S, r' ≠ r ∧
          wordAffineHash k seed (List.ofFn r') = wordAffineHash k seed (List.ofFn r))) :=
        (decide_eq_true ⟨r'₀, hr'₀S, hr'₀ne, hr'₀eq⟩).symm
      have hR : (true = decide (wordAffineHash k seed (List.ofFn r'₀) =
          wordAffineHash k seed (List.ofFn r))) :=
        (decide_eq_true hr'₀eq).symm
      simp only [hL.symm, ↓reduceIte]
      have hterm :
          (BitString.uniformList (k * m + k)) seed ≤
            ∑ r' ∈ S.erase r,
              if true = decide (wordAffineHash k seed (List.ofFn r') =
                  wordAffineHash k seed (List.ofFn r)) then
                (BitString.uniformList (k * m + k)) seed
              else 0 := by
        calc (BitString.uniformList (k * m + k)) seed
            = if true = decide (wordAffineHash k seed (List.ofFn r'₀) =
                  wordAffineHash k seed (List.ofFn r)) then
                (BitString.uniformList (k * m + k)) seed
              else 0 := by simp only [hR.symm, ↓reduceIte]
          _ ≤ _ :=
            Finset.single_le_sum
              (f := fun r' =>
                if true = decide (wordAffineHash k seed (List.ofFn r') =
                    wordAffineHash k seed (List.ofFn r)) then
                  (BitString.uniformList (k * m + k)) seed
                else 0)
              (fun _ _ => zero_le) hr'₀
      convert hterm
    · have hL : ¬ (true = decide (∃ r' ∈ S, r' ≠ r ∧
          wordAffineHash k seed (List.ofFn r') = wordAffineHash k seed (List.ofFn r))) :=
        fun h => hex (of_decide_eq_true h.symm)
      simp only [hL, ↓reduceIte, zero_le]
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _) hunion
  rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hreal
  calc _ ≤ ∑ r' ∈ S.erase r,
        (((BitString.uniformList (k * m + k)).map fun seed =>
          decide (wordAffineHash k seed (List.ofFn r') =
            wordAffineHash k seed (List.ofFn r))) true).toReal := hreal
    _ ≤ ∑ _r' ∈ S.erase r, 1 / (2 : ℝ) ^ k := Finset.sum_le_sum hsingle
    _ = ((S.erase r).card : ℝ) / (2 : ℝ) ^ k := by simp [div_eq_mul_inv]

lemma boundedBinaryValue_succ_eq_iff (bound w : ℕ) (b : BitString w) {v : ℕ}
    (hv : v ≤ bound) :
    BitString.boundedBinaryValue (bound + 1) (List.ofFn b) = v ↔
      BitString.binaryValue (List.ofFn b) = v := by
  rw [BitString.boundedBinaryValue_eq]
  omega

/-- Over uniform `w`-bit strings with `bound < 2 ^ w`, any value `v ≤ bound` occurs with exact
probability `(2 : ℝ≥0∞)⁻¹ ^ w` under `boundedBinaryValue (bound + 1)`. -/
theorem uniformList_boundedBinaryValue_eq {bound w v : ℕ} (hw : bound < 2 ^ w) (hv : v ≤ bound) :
    ((BitString.uniformList w).map fun bits =>
      decide (BitString.boundedBinaryValue (bound + 1) bits = v)) true =
      ((2 : ℝ≥0∞) ^ w)⁻¹ := by
  have hv_lt : v < 2 ^ w := lt_of_le_of_lt hv hw
  obtain ⟨u₀, hu₀⟩ := BitString.exists_binaryValue_eq hv_lt
  rw [BitString.uniformList, PMF.map_comp, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single u₀]
  · simp [boundedBinaryValue_succ_eq_iff bound w u₀ hv, hu₀, PMF.uniformOfFintype_apply]
  · intro u _ hne
    have hneq : BitString.boundedBinaryValue (bound + 1) (List.ofFn u) ≠ v := by
      rw [Ne, boundedBinaryValue_succ_eq_iff bound w u hv]
      intro h
      exact hne (List.ofFn_inj.mp (BitString.binaryValue_injective_of_length_eq (by simp)
        (h.trans hu₀.symm)))
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ u₀) h

end Papers.arxiv_2409_12744
