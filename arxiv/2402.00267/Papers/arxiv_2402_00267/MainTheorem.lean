module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Gautam Kamath, Argyris Mouzakis,
   Vikrant Singhal, "Not All Learnable Distribution Classes are Privately Learnable",
   arXiv:2402.00267, https://arxiv.org/abs/2402.00267. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00267.NonPrivateUpperBound
public import Papers.arxiv_2402_00267.PrivateLowerBound
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Separation Theorems (Theorem 3.7 and Theorem 1.2)

This module formalizes the main separation results of Bun, Kamath, Mouzakis, and Singhal,
*Not All Learnable Distribution Classes are Privately Learnable* (`arXiv:2402.00267`), namely
Theorem 3.7 and Theorem 1.2,
together with a formal disproof of the literal factor-of-2 mixing weight in Theorem 3.7 Part 1
(`main.tex:574-576`) and its sharp repair on `H_{(1/4) C₁}`.

## Main definitions

* `Papers.arxiv_2402_00267.iidProduct`: `n`-fold i.i.d. product distribution `D^{⊗ n}` on an
  arbitrary (possibly infinite) sample space `α`.

## Main results

* `Papers.arxiv_2402_00267.tvDistPMF_bernoulliProduct_ge_hellinger`: Hellinger-affinity lower
  bound `1 - exp(-‖p - q‖₂² / 4) ≤ d_TV(P_p, P_q)` via `Cslib.Probability.PMF.sum_min_toReal`.
* `Papers.arxiv_2402_00267.tvDistPMF_trapdoorDistAmbient_gt_of_ne_dim`: strict TV separation
  `d_TV(D_{w, d₁, p₁}, D_{w, d₂, p₂}) > w` whenever `d₁ ≠ d₂`.
* `Papers.arxiv_2402_00267.literal_main_theorem_part1_false`,
  `literal_main_theorem_3_7_part1_false`: unconditional disproof (under standard Lean axioms) of
  literal Theorem 3.7 Part 1 (`main.tex:574-576`), showing that for every `w ∈ (0, 1)` and finite
  `n`, no proper learner on `H_w` achieves TV error `≤ w` with probability `≥ 0.9`.
* `Papers.arxiv_2402_00267.main_theorem_formal_part2_literal`: literal Theorem 3.7 Part 2 on
  `H_{(1/2) C₁}` with target error `(1/2) C₁` (`main.tex:577`), holding even for improper learners.
* `Papers.arxiv_2402_00267.main_theorem_formal`: sharp repair of Theorem 3.7 on `H_{(1/4) C₁}`
  with target error `(1/2) C₁`, establishing both `O(1)`-sample non-private proper learnability and
  impossibility of finite-sample `(ε, δ)`-DP learning (`ε ∈ [0, 1]`, `n * δ ≤ 1/8`).
* `Papers.arxiv_2402_00267.main_thm_informal`: literal Theorem 1.2.
-/

public section

namespace Papers.arxiv_2402_00267

open scoped ENNReal BigOperators
open Cslib.Privacy Cslib.Probability

/-! ### `n`-Fold I.I.D. Product Distributions on Arbitrary Sample Spaces -/

/-- The `n`-fold i.i.d. product distribution `D^{⊗ n}` over `Fin n → α` for any type `α`. -/
noncomputable def iidProduct {α : Type*} : (n : ℕ) → PMF α → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, D => D.bind fun a => (iidProduct n D).map (Fin.cons a)

/-- Pointwise mass of `iidProduct n D` is the product of coordinate masses. -/
theorem iidProduct_apply {α : Type*} (n : ℕ) (D : PMF α) (X : Fin n → α) :
    iidProduct n D X = ∏ i : Fin n, D (X i) := by
  induction n with
  | zero =>
    have hX : X = Fin.elim0 := funext fun i => i.elim0
    simp [iidProduct, hX]
  | succ n ih =>
    classical
    rw [iidProduct, PMF.bind_apply, Fin.prod_univ_succ]
    have hterm (a : α) :
        D a * ((iidProduct n D).map (Fin.cons a)) X =
          if a = X 0 then D (X 0) * ∏ i : Fin n, D (X i.succ) else 0 := by
      by_cases ha : a = X 0
      · subst ha
        rw [ite_eq_left rfl]
        congr 1
        rw [PMF.map_apply, tsum_eq_single (fun i : Fin n => X i.succ)]
        · rw [ite_eq_left (by funext i; cases i using Fin.cases <;> rfl), ih]
        · intro r hr
          refine ite_eq_right fun heq => hr ?_
          funext i; have hi := congr_fun heq i.succ; simpa using hi.symm
      · rw [ite_eq_right ha]
        have h0 : ((iidProduct n D).map (Fin.cons a)) X = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro r; refine ite_eq_right fun heq => ha ?_
          have h0 := congr_fun heq 0; simpa using h0.symm
        rw [h0, mul_zero]
    simp_rw [hterm]
    rw [tsum_eq_single (X 0), ite_eq_left rfl]
    intro a ha; exact ite_eq_right ha

/-- Pushing `PMF.pi (fun _ : Fin n => D)` on a finite type `α` through coordinatewise `f : α → β`
yields `iidProduct n (D.map f)`. -/
theorem pi_map_eq_iidProduct_map {α β : Type*} [Finite α] (n : ℕ) (D : PMF α) (f : α → β) :
    (Cslib.Probability.PMF.pi fun _ : Fin n => D).map (fun X i => f (X i)) =
      iidProduct n (D.map f) := by
  classical
  let _ := Fintype.ofFinite α
  ext Y
  rw [PMF.map_apply, tsum_fintype, iidProduct_apply]
  simp_rw [Cslib.Probability.PMF.pi_apply, PMF.map_apply, tsum_fintype]
  have hterm (X : Fin n → α) :
      (if Y = fun i => f (X i) then ∏ i : Fin n, D (X i) else 0) =
        ∏ i : Fin n, if Y i = f (X i) then D (X i) else 0 := by
    by_cases hY : Y = fun i => f (X i)
    · rw [ite_eq_left hY]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ite_eq_left (congr_fun hY i)]
    · rw [ite_eq_right hY]
      have hex : ∃ i : Fin n, Y i ≠ f (X i) := by
        by_contra hall
        push Not at hall
        exact hY (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)).symm
  trans (∑ X : Fin n → α, ∏ i : Fin n, if Y i = f (X i) then D (X i) else 0)
  · exact Finset.sum_congr rfl fun X _ => by convert hterm X
  exact (Fintype.prod_sum fun i x => if Y i = f x then D x else 0).symm

/-! ### Hellinger Affinity Lower Bound for Binary Product Distributions -/

/-- One-coordinate Hellinger affinity upper bound: for `u, v ∈ [0, 1]`,
`√(u v) + √((1 - u)(1 - v)) ≤ exp(-(u - v)² / 4)`. -/
private theorem hellinger_affinity_coord_le {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (u * v) + Real.sqrt ((1 - u) * (1 - v)) ≤ Real.exp (-((u - v) ^ 2 / 4)) := by
  have hu0 := hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hv0 := hv.1
  have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have hsu : Real.sqrt u ≤ 1 := by rw [Real.sqrt_le_one]; exact hu.2
  have hsv : Real.sqrt v ≤ 1 := by rw [Real.sqrt_le_one]; exact hv.2
  have hsu1 : Real.sqrt (1 - u) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hsv1 : Real.sqrt (1 - v) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hdiff1 : (u - v) ^ 2 ≤ 4 * (Real.sqrt u - Real.sqrt v) ^ 2 := by
    have hfac : u - v = (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
      nlinarith [Real.sq_sqrt hu0, Real.sq_sqrt hv0]
    have hsum_le : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ 4 := by
      nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
    rw [hfac, mul_pow]
    nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v)]
  have hdiff2 : (u - v) ^ 2 ≤ 4 * (Real.sqrt (1 - u) - Real.sqrt (1 - v)) ^ 2 := by
    have hfac : (1 - u) - (1 - v) =
        (Real.sqrt (1 - u) - Real.sqrt (1 - v)) * (Real.sqrt (1 - u) + Real.sqrt (1 - v)) := by
      nlinarith [Real.sq_sqrt hu1, Real.sq_sqrt hv1]
    have hsum_le : (Real.sqrt (1 - u) + Real.sqrt (1 - v)) ^ 2 ≤ 4 := by
      nlinarith [Real.sqrt_nonneg (1 - u), Real.sqrt_nonneg (1 - v)]
    have hsq : (u - v) ^ 2 = ((1 - u) - (1 - v)) ^ 2 := by ring
    rw [hsq, hfac, mul_pow]
    nlinarith [sq_nonneg (Real.sqrt (1 - u) - Real.sqrt (1 - v))]
  have hhel_id :
      (Real.sqrt u - Real.sqrt v) ^ 2 + (Real.sqrt (1 - u) - Real.sqrt (1 - v)) ^ 2 =
        2 - 2 * (Real.sqrt (u * v) + Real.sqrt ((1 - u) * (1 - v))) := by
    rw [Real.sqrt_mul hu0, Real.sqrt_mul hu1]
    nlinarith [Real.sq_sqrt hu0, Real.sq_sqrt hv0, Real.sq_sqrt hu1, Real.sq_sqrt hv1]
  have hlin : Real.sqrt (u * v) + Real.sqrt ((1 - u) * (1 - v)) ≤ 1 - (u - v) ^ 2 / 4 := by
    linarith
  exact hlin.trans (by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((u - v) ^ 2 / 4)))

private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsg := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

/-- Hellinger-affinity lower bound for total variation distance between binary product
distributions: `1 - exp(-‖p - q‖₂² / 4) ≤ d_TV(P_p, P_q)`. -/
theorem tvDistPMF_bernoulliProduct_ge_hellinger {d : ℕ} {p q : Fin d → ℝ}
    (hp : InUnitCube d p) (hq : InUnitCube d q) :
    1 - Real.exp (-l2DistSq p q / 4) ≤
      tvDistPMF (bernoulliProduct p hp) (bernoulliProduct q hq) := by
  have hoverlap :
      1 - tvDistPMF (bernoulliProduct p hp) (bernoulliProduct q hq) =
        ∑ x : Fin d → Bool,
          min ((bernoulliProduct p hp x).toReal) ((bernoulliProduct q hq x).toReal) := by
    rw [tvDistPMF_eq_dist, Cslib.Probability.PMF.sum_min_toReal]
  have hmin_le :
      ∑ x : Fin d → Bool,
          min ((bernoulliProduct p hp x).toReal) ((bernoulliProduct q hq x).toReal) ≤
        ∑ x : Fin d → Bool,
          Real.sqrt ((bernoulliProduct p hp x).toReal * (bernoulliProduct q hq x).toReal) := by
    refine Finset.sum_le_sum fun x _ => ?_
    refine Real.le_sqrt_of_sq_le ?_
    have ha : 0 ≤ (bernoulliProduct p hp x).toReal := ENNReal.toReal_nonneg
    have hb : 0 ≤ (bernoulliProduct q hq x).toReal := ENNReal.toReal_nonneg
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha
  have hprod_eq :
      ∑ x : Fin d → Bool,
          Real.sqrt ((bernoulliProduct p hp x).toReal * (bernoulliProduct q hq x).toReal) =
        ∏ j : Fin d, (Real.sqrt (p j * q j) + Real.sqrt ((1 - p j) * (1 - q j))) := by
    have hpt (x : Fin d → Bool) :
        Real.sqrt ((bernoulliProduct p hp x).toReal * (bernoulliProduct q hq x).toReal) =
          ∏ j : Fin d,
            Real.sqrt ((if x j then p j else 1 - p j) * (if x j then q j else 1 - q j)) := by
      rw [bernoulliProduct_toReal, bernoulliProduct_toReal, ← Finset.prod_mul_distrib]
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ (if x j then p j else 1 - p j) * (if x j then q j else 1 - q j) := fun j _ => by
        cases x j
        · exact mul_nonneg (sub_nonneg.mpr (hp j).2) (sub_nonneg.mpr (hq j).2)
        · exact mul_nonneg (hp j).1 (hq j).1
      exact Real.sqrt_prod Finset.univ hnonneg
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (j : Fin d) (b : Bool) =>
      Real.sqrt ((if b then p j else 1 - p j) * (if b then q j else 1 - q j)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
  have hprod_le :
      ∏ j : Fin d, (Real.sqrt (p j * q j) + Real.sqrt ((1 - p j) * (1 - q j))) ≤
        Real.exp (-l2DistSq p q / 4) := by
    calc
      ∏ j : Fin d, (Real.sqrt (p j * q j) + Real.sqrt ((1 - p j) * (1 - q j)))
          ≤ ∏ j : Fin d, Real.exp (-((p j - q j) ^ 2 / 4)) :=
            prod_le_prod_real Finset.univ (fun j _ => by positivity) fun j _ =>
              hellinger_affinity_coord_le (hp j) (hq j)
      _ = Real.exp (∑ j : Fin d, -((p j - q j) ^ 2 / 4)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-l2DistSq p q / 4) := by
            congr 1
            rw [l2DistSq_eq_sum, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
  linarith

/-! ### Strict TV Separation Across Distinct Dimensions -/

/-- Whenever `d₁ < d₂`, any two trapdoor distributions in `H_{w, d₁}` and `H_{w, d₂}` (with
`w ∈ (0, 1)`) have total variation distance at least `w + (1 - w) / d₂ > w`. -/
private theorem tvDistPMF_trapdoorDistAmbient_ge_of_lt_dim {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hlt : d₁ < d₂)
    {p₁ : Fin d₁ → ℝ} (hp₁ : InUnitCube d₁ p₁) {p₂ : Fin d₂ → ℝ} (hp₂ : InUnitCube d₂ p₂) :
    w + (1 - w) / (d₂ : ℝ) ≤
      tvDistPMF (trapdoorDistAmbient w ⟨hw0.le, hw1.le⟩ d₁ hd₁ p₁ hp₁)
        (trapdoorDistAmbient w ⟨hw0.le, hw1.le⟩ d₂ hd₂ p₂ hp₂) := by
  have hw : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw0.le, hw1.le⟩
  let D₁ := trapdoorDistAmbient w hw d₁ hd₁ p₁ hp₁
  let D₂ := trapdoorDistAmbient w hw d₂ hd₂ p₂ hp₂
  let jLast : Fin d₂ := ⟨d₂ - 1, by omega⟩
  let S : Set AmbientSample :=
    (Set.range fun v : Fin d₂ → Bool => AmbientSample.bits d₂ hd₂ v) ∪
      {embedSample d₂ hd₂ (Sum.inr (jLast, true)), embedSample d₂ hd₂ (Sum.inr (jLast, false))}
  have hD₁_zero : D₁.toOuterMeasure S = 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      refine trapdoorDistAmbient_apply_not_mem_range w hw d₁ hd₁ p₁ hp₁ ?_
      rintro ⟨x, rfl⟩
      rcases hy with ⟨v, hv⟩ | hmem
      · cases x with
        | inl u =>
          rw [embedSample_inl] at hv
          have hd_eq : d₂ = d₁ := congrArg (fun a => match a with
            | AmbientSample.bits d _ _ => d | AmbientSample.signed _ _ => 0) hv
          omega
        | inr jb =>
          rcases jb with ⟨j, b⟩
          cases b <;> simp [embedSample_inr_true, embedSample_inr_false] at hv
      · rcases hmem with hpos | hneg
        · cases x with
          | inl u => simp [embedSample_inl, embedSample_inr_true] at hpos
          | inr jb =>
            rcases jb with ⟨j, b⟩
            cases b
            · simp only [embedSample_inr_false, embedSample_inr_true,
                AmbientSample.signed.injEq] at hpos
              omega
            · simp only [embedSample_inr_true, AmbientSample.signed.injEq] at hpos
              have : j.1 < d₁ := j.2
              dsimp only [jLast] at hpos
              omega
        · cases x with
          | inl u => simp [embedSample_inl, embedSample_inr_false] at hneg
          | inr jb =>
            rcases jb with ⟨j, b⟩
            cases b
            · rw [embedSample_inr_false, embedSample_inr_false] at hneg
              injection hneg with h1
              have hj := j.2
              dsimp only [jLast] at h1
              omega
            · rw [embedSample_inr_true, embedSample_inr_false] at hneg
              injection hneg with h1
              omega
    · rw [Set.indicator_of_notMem hy]
  have hD₂_val : (D₂.toOuterMeasure S).toReal = w + (1 - w) / (d₂ : ℝ) := by
    classical
    let preS : Set (Sample d₂) :=
      {x | x.isLeft = true ∨ x = Sum.inr (jLast, true) ∨ x = Sum.inr (jLast, false)}
    have hpre : embedSample d₂ hd₂ ⁻¹' S = preS := by
      ext x
      simp only [Set.mem_preimage, S, preS, Set.mem_union, Set.mem_range, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      cases x with
      | inl v =>
        simp only [embedSample_inl, Sum.isLeft_inl, true_or, iff_true]
        exact Or.inl ⟨v, rfl⟩
      | inr jb =>
        rcases jb with ⟨j, b⟩
        simp only [Sum.isLeft_inr, Bool.false_eq_true, false_or]
        constructor
        · rintro (⟨v, hv⟩ | h1 | h2)
          · cases b <;> simp [embedSample_inr_true, embedSample_inr_false] at hv
          · exact Or.inl (embedSample_injective d₂ hd₂ h1)
          · exact Or.inr (embedSample_injective d₂ hd₂ h2)
        · rintro (h1 | h2)
          · exact Or.inr (Or.inl (congrArg (embedSample d₂ hd₂) h1))
          · exact Or.inr (Or.inr (congrArg (embedSample d₂ hd₂) h2))
    dsimp only [D₂]
    rw [trapdoorDistAmbient_eq_map, PMF.toOuterMeasure_map_apply, hpre,
      Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    have hL :
        ∑ v : Fin d₂ → Bool,
            (trapdoorDist w hw (by omega) p₂ hp₂ (Sum.inl v)).toReal *
              (if Sum.inl v ∈ preS then (1 : ℝ) else 0) = w := by
      have hin : ∀ v : Fin d₂ → Bool, Sum.inl v ∈ preS := fun _ => Or.inl rfl
      have hterm : ∀ v : Fin d₂ → Bool,
          (trapdoorDist w hw (by omega) p₂ hp₂ (Sum.inl v)).toReal *
            (if Sum.inl v ∈ preS then (1 : ℝ) else 0) =
          w * (bernoulliProduct p₂ hp₂ v).toReal := fun v => by
        rw [ite_eq_left (hin v), mul_one, trapdoorDist_toReal_inl]
      simp_rw [hterm]
      rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one]
    have hR :
        ∑ j : Fin d₂, ∑ b : Bool,
            (trapdoorDist w hw (by omega) p₂ hp₂ (Sum.inr (j, b))).toReal *
              (if Sum.inr (j, b) ∈ preS then (1 : ℝ) else 0) =
          (1 - w) / (d₂ : ℝ) := by
      rw [Finset.sum_eq_single jLast]
      · rw [Fintype.sum_bool]
        have ht : Sum.inr (jLast, true) ∈ preS := Or.inr (Or.inl rfl)
        have hf : Sum.inr (jLast, false) ∈ preS := Or.inr (Or.inr rfl)
        rw [ite_eq_left ht, ite_eq_left hf, mul_one, mul_one, trapdoorDist_toReal_inr_true,
          trapdoorDist_toReal_inr_false]
        ring
      · intro j _ hj
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot : Sum.inr (j, b) ∉ preS := by
          simp only [preS, Set.mem_ofPred_eq, Sum.isLeft_inr, Bool.false_eq_true, Sum.inr.injEq,
            Prod.mk.injEq, false_or, not_or, not_and]
          exact ⟨fun h => absurd h hj, fun h => absurd h hj⟩
        rw [ite_eq_right hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ jLast) h
    rw [hL, hR]
  have hge := abs_toOuterMeasure_sub_le_tvDistPMF D₁ D₂ S
  rw [hD₁_zero, ENNReal.toReal_zero, hD₂_val, zero_sub, abs_neg,
    abs_of_nonneg (by positivity)] at hge
  exact hge

/-- Strict TV separation for trapdoor distributions in distinct dimensions `d₁ ≠ d₂`. -/
theorem tvDistPMF_trapdoorDistAmbient_gt_of_ne_dim {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hne : d₁ ≠ d₂)
    {p₁ : Fin d₁ → ℝ} (hp₁ : InUnitCube d₁ p₁) {p₂ : Fin d₂ → ℝ} (hp₂ : InUnitCube d₂ p₂) :
    w < tvDistPMF (trapdoorDistAmbient w ⟨hw0.le, hw1.le⟩ d₁ hd₁ p₁ hp₁)
      (trapdoorDistAmbient w ⟨hw0.le, hw1.le⟩ d₂ hd₂ p₂ hp₂) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := tvDistPMF_trapdoorDistAmbient_ge_of_lt_dim hw0 hw1 hd₁ hd₂ hlt hp₁ hp₂
    have hpos : 0 < (1 - w) / (d₂ : ℝ) := div_pos (sub_pos.mpr hw1) (Nat.cast_pos.mpr (by omega))
    linarith
  · rw [tvDistPMF_comm]
    have h := tvDistPMF_trapdoorDistAmbient_ge_of_lt_dim hw0 hw1 hd₂ hd₁ hgt hp₂ hp₁
    have hpos : 0 < (1 - w) / (d₁ : ℝ) := div_pos (sub_pos.mpr hw1) (Nat.cast_pos.mpr (by omega))
    linarith

/-! ### Disproof of Literal Theorem 3.7 Part 1 (`main.tex:574-576`) -/

/-- Binary parameter value `2/3` (`true`) or `1/3` (`false`). -/
private noncomputable def twoPointVal (b : Bool) : ℝ :=
  if b then 2 / 3 else 1 / 3

private noncomputable def twoPointParam {d : ℕ} (θ : Fin d → Bool) : Fin d → ℝ :=
  fun j => twoPointVal (θ j)

private theorem twoPointParam_inUnitCube {d : ℕ} (θ : Fin d → Bool) :
    InUnitCube d (twoPointParam θ) := fun j => by
  unfold twoPointParam twoPointVal; cases θ j <;> norm_num

/-- Single-sample, single-coordinate likelihood factor under `twoPointParam`. -/
private noncomputable def coordLikFactor {d : ℕ} (s : Sample d) (j : Fin d) (b : Bool) : ℝ :=
  match s with
  | Sum.inl v => if v j then twoPointVal b else 1 - twoPointVal b
  | Sum.inr (j₀, b₀) => if j = j₀ then (if b₀ then twoPointVal b else 1 - twoPointVal b) else 1

private theorem coordLikFactor_pos {d : ℕ} (s : Sample d) (j : Fin d) (b : Bool) :
    0 < coordLikFactor s j b := by
  unfold coordLikFactor twoPointVal
  cases s with
  | inl v => dsimp only; cases v j <;> cases b <;> norm_num
  | inr jb =>
    rcases jb with ⟨j₀, b₀⟩
    dsimp only
    by_cases hj : j = j₀
    · rw [ite_eq_left hj]; cases b₀ <;> cases b <;> norm_num
    · rw [ite_eq_right hj]; norm_num

private theorem coordLikFactor_le_two_mul {d : ℕ} (s : Sample d) (j : Fin d) (b : Bool) :
    coordLikFactor s j b ≤ 2 * coordLikFactor s j (!b) := by
  unfold coordLikFactor twoPointVal
  cases s with
  | inl v => dsimp only; cases v j <;> cases b <;> norm_num
  | inr jb =>
    rcases jb with ⟨j₀, b₀⟩
    dsimp only
    by_cases hj : j = j₀
    · rw [ite_eq_left hj, ite_eq_left hj]; cases b₀ <;> cases b <;> norm_num
    · rw [ite_eq_right hj, ite_eq_right hj]; norm_num

/-- Exact likelihood factorization `(D_{w, d, param θ}^{⊗ n})(X) = C(X) * ∏_j L_j(X, θ_j)`. -/
private theorem pi_trapdoorDist_twoPoint_factor {d n : ℕ} (hd : 0 < d)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (X : Fin n → Sample d) (θ : Fin d → Bool) :
    (Cslib.Probability.PMF.pi (fun _ : Fin n =>
      trapdoorDist w hw hd (twoPointParam θ) (twoPointParam_inUnitCube θ)) X).toReal =
      (∏ i : Fin n, match X i with | Sum.inl _ => w | Sum.inr _ => (1 - w) / (d : ℝ)) *
        ∏ j : Fin d, ∏ i : Fin n, coordLikFactor (X i) j (θ j) := by
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_comm,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hXi : X i with
  | inl v =>
    rw [trapdoorDist_toReal_inl, bernoulliProduct_toReal]
    rfl
  | inr jb =>
    rcases jb with ⟨j₀, b₀⟩
    have hprod : ∏ j : Fin d, coordLikFactor (Sum.inr (j₀, b₀)) j (θ j) =
        if b₀ then twoPointVal (θ j₀) else 1 - twoPointVal (θ j₀) := by
      rw [Finset.prod_eq_single j₀]
      · simp [coordLikFactor]
      · intro j _ hj; simp [coordLikFactor, hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hprod]
    cases b₀
    · simpa [twoPointParam] using
        trapdoorDist_toReal_inr_false w hw hd (twoPointParam θ) (twoPointParam_inUnitCube θ) j₀
    · simpa [twoPointParam] using
        trapdoorDist_toReal_inr_true w hw hd (twoPointParam θ) (twoPointParam_inUnitCube θ) j₀

/-- **Disproof of literal Theorem 3.7 Part 1 (`main.tex:574-576`)**:
for EVERY `w ∈ (0, 1)`, EVERY finite sample size `n : ℕ`, and EVERY proper (possibly randomized)
algorithm `A : (Fin n → AmbientSample) → PMF (PMF AmbientSample)` outputting in `H_w`, there
exists `D ∈ H_w` on which `Pr[d_TV(A(X), D) ≤ w] < 0.9` (in fact `≤ 1/2`). -/
theorem literal_main_theorem_part1_false {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (n : ℕ)
    (A : (Fin n → AmbientSample) → PMF (PMF AmbientSample))
    (hproper : ∀ X, ∀ μ ∈ (A X).support, μ ∈ trapdoorClassUnion w ⟨hw0.le, hw1.le⟩) :
    ∃ D ∈ trapdoorClassUnion w ⟨hw0.le, hw1.le⟩,
      ((iidProduct n D).bind A).toOuterMeasure {μ | tvDistPMF μ D ≤ w} <
        ENNReal.ofReal (9 / 10) := by
  classical
  have hw : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw0.le, hw1.le⟩
  let q0 : ℝ := 1 / (1 + (2 : ℝ) ^ n)
  have hq0_pos : 0 < q0 := by positivity
  have hq0_le1 : q0 ≤ 1 := by
    dsimp only [q0]; rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  let d : ℕ := max 2 (Nat.ceil (6912 / ((1 - w) * q0 ^ 2)) + 1)
  have hd : 2 ≤ d := le_max_left _ _
  have hd_pos : 0 < d := by omega
  have hd_large : 6912 / ((1 - w) * q0 ^ 2) < (d : ℝ) := by
    have hnat : Nat.ceil (6912 / ((1 - w) * q0 ^ 2)) + 1 ≤ d :=
      le_max_right 2 (Nat.ceil (6912 / ((1 - w) * q0 ^ 2)) + 1)
    have h1 : (Nat.ceil (6912 / ((1 - w) * q0 ^ 2)) : ℝ) + 1 ≤ (d : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_le (α := ℝ).mpr hnat
    have h2 : 6912 / ((1 - w) * q0 ^ 2) ≤ Nat.ceil (6912 / ((1 - w) * q0 ^ 2)) := Nat.le_ceil _
    linarith
  have hd_tail_exp : Real.exp (-(d : ℝ) * q0 ^ 2 / 2) ≤ 1 / 2 := by
    have h1w : 1 - w ≤ 1 := by linarith
    have hge2 : (2 : ℝ) / q0 ^ 2 ≤ (d : ℝ) := by
      have h6912 : (2 : ℝ) / q0 ^ 2 ≤ 6912 / ((1 - w) * q0 ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hq0_pos)
          (mul_pos (sub_pos.mpr hw1) (sq_pos_of_pos hq0_pos))]
        nlinarith [sq_pos_of_pos hq0_pos]
      linarith
    have hx1 : 1 ≤ (d : ℝ) * q0 ^ 2 / 2 := by
      have := (div_le_iff₀ (sq_pos_of_pos hq0_pos)).mp hge2
      linarith
    have hexp_ge : 2 ≤ Real.exp ((d : ℝ) * q0 ^ 2 / 2) := by
      linarith [Real.add_one_le_exp ((d : ℝ) * q0 ^ 2 / 2)]
    rw [show -(d : ℝ) * q0 ^ 2 / 2 = -((d : ℝ) * q0 ^ 2 / 2) by ring, Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hexp_ge
    simpa [one_div] using hinv
  have hd_tv_gap : w * Real.exp (-(q0 * (d : ℝ) / 288)) < (1 - w) * (q0 / 12) := by
    have hden_pos : 0 < (1 - w) * q0 ^ 2 := mul_pos (sub_pos.mpr hw1) (sq_pos_of_pos hq0_pos)
    have hx_gt : 24 / ((1 - w) * q0) < q0 * (d : ℝ) / 288 := by
      have hmul : 6912 < (d : ℝ) * ((1 - w) * q0 ^ 2) := (div_lt_iff₀ hden_pos).mp hd_large
      rw [div_lt_iff₀ (mul_pos (sub_pos.mpr hw1) hq0_pos)]
      nlinarith
    have hexp_gt : 24 / ((1 - w) * q0) < Real.exp (q0 * (d : ℝ) / 288) := by
      have h1 := Real.add_one_le_exp (q0 * (d : ℝ) / 288)
      linarith
    have hrecip : Real.exp (-(q0 * (d : ℝ) / 288)) < (1 - w) * q0 / 24 := by
      rw [Real.exp_neg]
      have hpos_L : 0 < 24 / ((1 - w) * q0) :=
        div_pos (by norm_num) (mul_pos (sub_pos.mpr hw1) hq0_pos)
      have hinv := inv_strictAnti₀ hpos_L hexp_gt
      simpa [inv_div] using hinv
    have hw_mul : w * Real.exp (-(q0 * (d : ℝ) / 288)) < 1 * ((1 - w) * q0 / 24) :=
      mul_lt_mul' hw1.le hrecip (Real.exp_pos _).le zero_lt_one
    linarith [mul_pos (sub_pos.mpr hw1) hq0_pos]
  let Dθ (θ : Fin d → Bool) : PMF AmbientSample :=
    trapdoorDistAmbient w hw d hd (twoPointParam θ) (twoPointParam_inUnitCube θ)
  let μX (θ : Fin d → Bool) : PMF (Fin n → Sample d) :=
    Cslib.Probability.PMF.pi fun _ : Fin n =>
      trapdoorDist w hw hd_pos (twoPointParam θ) (twoPointParam_inUnitCube θ)
  let Lcoord (X : Fin n → Sample d) (j : Fin d) (b : Bool) : ℝ :=
    ∏ i : Fin n, coordLikFactor (X i) j b
  have hL_pos (X : Fin n → Sample d) (j : Fin d) (b : Bool) : 0 < Lcoord X j b :=
    Finset.prod_pos fun i _ => coordLikFactor_pos (X i) j b
  have hL_ratio (X : Fin n → Sample d) (j : Fin d) (b : Bool) :
      Lcoord X j b ≤ (2 : ℝ) ^ n * Lcoord X j (!b) := by
    dsimp only [Lcoord]
    calc
      ∏ i : Fin n, coordLikFactor (X i) j b
          ≤ ∏ i : Fin n, (2 * coordLikFactor (X i) j (!b)) :=
            prod_le_prod_real Finset.univ (fun i _ => (coordLikFactor_pos _ _ _).le)
              fun i _ => coordLikFactor_le_two_mul (X i) j b
      _ = (2 : ℝ) ^ n * ∏ i : Fin n, coordLikFactor (X i) j (!b) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let postCoord (X : Fin n → Sample d) (j : Fin d) : PMF Bool :=
    PMF.ofFintype
      (fun b => ENNReal.ofReal (Lcoord X j b / (Lcoord X j true + Lcoord X j false))) (by
        have hsum_pos : 0 < Lcoord X j true + Lcoord X j false :=
          add_pos (hL_pos X j true) (hL_pos X j false)
        rw [Fintype.sum_bool, ← ENNReal.ofReal_add (div_nonneg (hL_pos X j true).le hsum_pos.le)
          (div_nonneg (hL_pos X j false).le hsum_pos.le), ← add_div, div_self hsum_pos.ne',
          ENNReal.ofReal_one])
  have hpostCoord_ge (X : Fin n → Sample d) (j : Fin d) (b : Bool) :
      q0 ≤ (postCoord X j b).toReal := by
    have hsum_pos : 0 < Lcoord X j true + Lcoord X j false :=
      add_pos (hL_pos X j true) (hL_pos X j false)
    dsimp only [postCoord]
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hL_pos X j b).le hsum_pos.le)]
    dsimp only [q0]
    rw [div_le_div_iff₀ (by positivity) hsum_pos]
    have hrat := hL_ratio X j (!b)
    cases b <;> simp only [Bool.not_false, Bool.not_true] at hrat <;> linarith
  let postDist (X : Fin n → Sample d) : PMF (Fin d → Bool) :=
    Cslib.Probability.PMF.pi (postCoord X)
  let Z (X : Fin n → Sample d) : ℝ :=
    (∏ i : Fin n, match X i with | Sum.inl _ => w | Sum.inr _ => (1 - w) / (d : ℝ)) *
      ∏ j : Fin d, (Lcoord X j true + Lcoord X j false)
  have hZ_nonneg (X : Fin n → Sample d) : 0 ≤ Z X := by
    dsimp only [Z]
    refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (Finset.prod_nonneg fun j _ => ?_)
    · cases X i <;> [exact hw0.le; exact div_nonneg (sub_nonneg.mpr hw1.le) (Nat.cast_nonneg d)]
    · exact add_nonneg (hL_pos X j true).le (hL_pos X j false).le
  have hBayes (X : Fin n → Sample d) (θ : Fin d → Bool) :
      μX θ X = ENNReal.ofReal (Z X) * postDist X θ := by
    have hreal : (μX θ X).toReal = Z X * (postDist X θ).toReal := by
      dsimp only [μX, Z, postDist]
      rw [pi_trapdoorDist_twoPoint_factor hd_pos hw X θ, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod, mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsum_pos : 0 < Lcoord X j true + Lcoord X j false :=
        add_pos (hL_pos X j true) (hL_pos X j false)
      dsimp only [postCoord]
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hL_pos X j (θ j)).le hsum_pos.le)]
      have hcancel : (Lcoord X j true + Lcoord X j false) *
          (Lcoord X j (θ j) / (Lcoord X j true + Lcoord X j false)) = Lcoord X j (θ j) := by
        field_simp
      exact hcancel.symm
    have h1 := ENNReal.ofReal_toReal (PMF.apply_ne_top (μX θ) X)
    rw [← h1, hreal, ENNReal.ofReal_mul (hZ_nonneg X),
      ENNReal.ofReal_toReal (PMF.apply_ne_top (postDist X) θ)]
  have hpost_bound (X : Fin n → Sample d) (μ : PMF AmbientSample)
      (hμ : μ ∈ trapdoorClassUnion w hw) :
      (postDist X).toOuterMeasure {θ | tvDistPMF μ (Dθ θ) ≤ w} ≤ ENNReal.ofReal (1 / 2) := by
    rcases mem_trapdoorClassUnion_iff.mp hμ with ⟨d', hd', pHat, hpHat, rfl⟩
    by_cases hdim : d' = d
    · subst hdim
      let badBit (j : Fin d) : Bool := decide (pHat j ≤ 1 / 2)
      have hbad_gap (j : Fin d) : (1 / 6 : ℝ) ≤ |pHat j - twoPointVal (badBit j)| := by
        dsimp only [badBit, twoPointVal]
        by_cases h : pHat j ≤ 1 / 2
        · rw [decide_eq_true h, ite_eq_left rfl, abs_of_nonpos (by linarith)]; linarith
        · rw [decide_eq_false h, ite_eq_right (by decide), abs_of_nonneg (by linarith)]; linarith
      have hsub : {θ : Fin d → Bool | tvDistPMF (trapdoorDistAmbient w hw d hd' pHat hpHat)
            (Dθ θ) ≤ w} ⊆
          {θ : Fin d → Bool |
            (∑ j : Fin d, if θ j = badBit j then (1 : ℝ) else 0) ≤
              (∑ j : Fin d, ∑ b : Bool, (postCoord X j b).toReal *
                (if b = badBit j then (1 : ℝ) else 0)) -
              (Fintype.card (Fin d) : ℝ) * (q0 / 2)} := by
        intro θ hθ
        simp only [Set.mem_ofPred_eq] at hθ ⊢
        by_contra hgt
        push Not at hgt
        have hmean_ge : (d : ℝ) * q0 ≤
            ∑ j : Fin d, ∑ b : Bool, (postCoord X j b).toReal *
              (if b = badBit j then (1 : ℝ) else 0) := by
          calc
            (d : ℝ) * q0 = ∑ _j : Fin d, q0 := by simp
            _ ≤ ∑ j : Fin d, ∑ b : Bool, (postCoord X j b).toReal *
                  (if b = badBit j then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hterm : ∑ b : Bool, (postCoord X j b).toReal *
                    (if b = badBit j then (1 : ℝ) else 0) = (postCoord X j (badBit j)).toReal := by
                rw [Finset.sum_eq_single (badBit j)]
                · simp
                · intro b _ hb; simp [hb]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hterm]
              exact hpostCoord_ge X j (badBit j)
        rw [Fintype.card_fin] at hgt
        have hcount : (d : ℝ) * (q0 / 2) < ∑ j : Fin d, if θ j = badBit j then (1 : ℝ) else 0 := by
          linarith
        have hl1_ge : (d : ℝ) * (q0 / 12) ≤ l1Dist pHat (twoPointParam θ) := by
          rw [l1Dist_eq_sum]
          calc
            (d : ℝ) * (q0 / 12)
                ≤ (1 / 6 : ℝ) * ∑ j : Fin d, if θ j = badBit j then (1 : ℝ) else 0 := by linarith
            _ = ∑ j : Fin d, (1 / 6 : ℝ) * (if θ j = badBit j then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
            _ ≤ ∑ j : Fin d, |pHat j - twoPointParam θ j| := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hj : θ j = badBit j
              · rw [ite_eq_left hj, mul_one, twoPointParam, hj]; exact hbad_gap j
              · rw [ite_eq_right hj, mul_zero]; exact abs_nonneg _
        have hl2_ge : (d : ℝ) * (q0 / 72) ≤ l2DistSq pHat (twoPointParam θ) := by
          rw [l2DistSq_eq_sum]
          calc
            (d : ℝ) * (q0 / 72)
                ≤ (1 / 36 : ℝ) * ∑ j : Fin d, if θ j = badBit j then (1 : ℝ) else 0 := by linarith
            _ = ∑ j : Fin d, (1 / 36 : ℝ) * (if θ j = badBit j then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
            _ ≤ ∑ j : Fin d, (pHat j - twoPointParam θ j) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hj : θ j = badBit j
              · rw [ite_eq_left hj, mul_one, ← sq_abs, twoPointParam, hj]
                have hg := hbad_gap j; nlinarith
              · rw [ite_eq_right hj, mul_zero]; exact sq_nonneg _
        have htv_eq : tvDistPMF (trapdoorDistAmbient w hw d hd' pHat hpHat) (Dθ θ) =
            w * tvDistPMF (bernoulliProduct pHat hpHat)
              (bernoulliProduct (twoPointParam θ) (twoPointParam_inUnitCube θ)) +
            (1 - w) / (d : ℝ) * l1Dist pHat (twoPointParam θ) := by
          dsimp only [Dθ]
          rw [trapdoorDistAmbient_eq_map, trapdoorDistAmbient_eq_map,
            tvDistPMF_map_injective _ _ (embedSample_injective d hd), tvDistPMF_trapdoorDist]
        have hhel := tvDistPMF_bernoulliProduct_ge_hellinger hpHat (twoPointParam_inUnitCube θ)
        have hexp_mono : Real.exp (-l2DistSq pHat (twoPointParam θ) / 4) ≤
            Real.exp (-(q0 * (d : ℝ) / 288)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hterm2 : (1 - w) * (q0 / 12) ≤ (1 - w) / (d : ℝ) * l1Dist pHat (twoPointParam θ) := by
          have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          have h1 : (1 - w) / (d : ℝ) * ((d : ℝ) * (q0 / 12)) = (1 - w) * (q0 / 12) := by
            field_simp
          rw [← h1]
          exact mul_le_mul_of_nonneg_left hl1_ge (div_nonneg (sub_nonneg.mpr hw1.le) hdR.le)
        have hterm1 : w * (1 - Real.exp (-(q0 * (d : ℝ) / 288))) ≤
            w * tvDistPMF (bernoulliProduct pHat hpHat)
              (bernoulliProduct (twoPointParam θ) (twoPointParam_inUnitCube θ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hw0.le
        linarith
      have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul (postCoord X)
        (fun j b => if b = badBit j then (1 : ℝ) else 0)
        (fun j b _ => by split_ifs <;> norm_num) (γ := q0 / 2) (by positivity)
      have hreal : ((postDist X).toOuterMeasure
            {θ | tvDistPMF (trapdoorDistAmbient w hw d hd' pHat hpHat) (Dθ θ) ≤ w}).toReal ≤
          1 / 2 := by
        refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono hsub)).trans (hhoeff.trans ?_)
        rw [Fintype.card_fin]
        have heq : -2 * (d : ℝ) * (q0 / 2) ^ 2 = -(d : ℝ) * q0 ^ 2 / 2 := by ring
        rw [heq]
        exact hd_tail_exp
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal
    · have hempty : {θ : Fin d → Bool |
          tvDistPMF (trapdoorDistAmbient w hw d' hd' pHat hpHat) (Dθ θ) ≤ w} = ∅ := by
        ext θ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact tvDistPMF_trapdoorDistAmbient_gt_of_ne_dim hw0 hw1 hd' hd hdim hpHat
          (twoPointParam_inUnitCube θ)
      rw [hempty, MeasureTheory.measure_empty]
      exact zero_le
  have havg_X (X : Fin n → Sample d) :
      ∑ θ : Fin d → Bool, postDist X θ *
          (A (fun i => embedSample d hd (X i))).toOuterMeasure {μ | tvDistPMF μ (Dθ θ) ≤ w} ≤
        ENNReal.ofReal (1 / 2) := by
    let ρ := A (fun i => embedSample d hd (X i))
    have hsum_tsum (s : Finset (Fin d → Bool)) (F : (Fin d → Bool) → PMF AmbientSample → ℝ≥0∞) :
        ∑ θ ∈ s, ∑' μ : PMF AmbientSample, F θ μ = ∑' μ : PMF AmbientSample, ∑ θ ∈ s, F θ μ := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha, tsum_add, ih]
    have hrew :
        ∑ θ : Fin d → Bool, postDist X θ * ρ.toOuterMeasure {μ | tvDistPMF μ (Dθ θ) ≤ w} =
          ∑' μ : PMF AmbientSample, ρ μ *
            (postDist X).toOuterMeasure {θ | tvDistPMF μ (Dθ θ) ≤ w} := by
      simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      rw [hsum_tsum]
      refine tsum_congr fun μ => ?_
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun θ _ => ?_
      by_cases h : tvDistPMF μ (Dθ θ) ≤ w
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_comm]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero, mul_zero]
    rw [hrew]
    calc
      ∑' μ : PMF AmbientSample, ρ μ * (postDist X).toOuterMeasure {θ | tvDistPMF μ (Dθ θ) ≤ w}
          ≤ ∑' μ : PMF AmbientSample, ρ μ * ENNReal.ofReal (1 / 2) := by
            refine tsum_le_tsum fun μ => ?_
            by_cases hμ : μ ∈ ρ.support
            · exact mul_le_mul_right (hpost_bound X μ (hproper _ μ hμ)) (ρ μ)
            · rw [(PMF.apply_eq_zero_iff ρ μ).mpr hμ, zero_mul, zero_mul]
      _ = (∑' μ : PMF AmbientSample, ρ μ) * ENNReal.ofReal (1 / 2) := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (1 / 2) := by rw [ρ.tsum_coe, one_mul]
  have hsumZ : ∑ X : Fin n → Sample d, ENNReal.ofReal (Z X) = (2 ^ d : ℝ≥0∞) := by
    have hXsum (X : Fin n → Sample d) : ENNReal.ofReal (Z X) = ∑ θ : Fin d → Bool, μX θ X := by
      simp_rw [hBayes X, ← Finset.mul_sum]
      rw [show ∑ θ : Fin d → Bool, postDist X θ = 1 from by
        simpa [tsum_fintype] using (postDist X).tsum_coe, mul_one]
    simp_rw [hXsum]
    rw [Finset.sum_comm]
    have hθsum (θ : Fin d → Bool) : ∑ X : Fin n → Sample d, μX θ X = 1 := by
      simpa [tsum_fintype] using (μX θ).tsum_coe
    simp [hθsum]
  have htot :
      ∑ θ : Fin d → Bool,
          ((iidProduct n (Dθ θ)).bind A).toOuterMeasure {μ | tvDistPMF μ (Dθ θ) ≤ w} ≤
        (2 ^ d : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
    have hlaw (θ : Fin d → Bool) :
        (iidProduct n (Dθ θ)).bind A =
          (μX θ).bind fun X => A (fun i => embedSample d hd (X i)) := by
      dsimp only [Dθ, μX]
      rw [trapdoorDistAmbient_eq_map, ← pi_map_eq_iidProduct_map, PMF.bind_map]
      rfl
    simp_rw [hlaw, PMF.toOuterMeasure_bind_apply, tsum_fintype, hBayes]
    rw [Finset.sum_comm]
    calc
      ∑ X : Fin n → Sample d, ∑ θ : Fin d → Bool,
          ENNReal.ofReal (Z X) * postDist X θ *
            (A (fun i => embedSample d hd (X i))).toOuterMeasure {μ | tvDistPMF μ (Dθ θ) ≤ w}
          = ∑ X : Fin n → Sample d, ENNReal.ofReal (Z X) *
              ∑ θ : Fin d → Bool, postDist X θ *
                (A (fun i => embedSample d hd (X i))).toOuterMeasure
                  {μ | tvDistPMF μ (Dθ θ) ≤ w} := by
            refine Finset.sum_congr rfl fun X _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun θ _ => by ring
      _ ≤ ∑ X : Fin n → Sample d, ENNReal.ofReal (Z X) * ENNReal.ofReal (1 / 2) :=
            Finset.sum_le_sum fun X _ => mul_le_mul_right (havg_X X) _
      _ = (2 ^ d : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by rw [← Finset.sum_mul, hsumZ]
  by_contra hall
  push Not at hall
  have hge : (2 ^ d : ℝ≥0∞) * ENNReal.ofReal (9 / 10) ≤
      ∑ θ : Fin d → Bool,
        ((iidProduct n (Dθ θ)).bind A).toOuterMeasure {μ | tvDistPMF μ (Dθ θ) ≤ w} := by
    calc
      (2 ^ d : ℝ≥0∞) * ENNReal.ofReal (9 / 10)
          = ∑ _θ : Fin d → Bool, ENNReal.ofReal (9 / 10) := by simp
      _ ≤ ∑ θ : Fin d → Bool,
            ((iidProduct n (Dθ θ)).bind A).toOuterMeasure {μ | tvDistPMF μ (Dθ θ) ≤ w} :=
            Finset.sum_le_sum fun θ _ =>
              hall (Dθ θ) (mem_trapdoorClassUnion_iff.mpr ⟨d, hd, twoPointParam θ,
                twoPointParam_inUnitCube θ, rfl⟩)
  have hcontra := hge.trans htot
  have hlt :
      (2 ^ d : ℝ≥0∞) * ENNReal.ofReal (1 / 2) < (2 ^ d : ℝ≥0∞) * ENNReal.ofReal (9 / 10) := by
    have h2ne0 : (2 ^ d : ℝ≥0∞) ≠ 0 := by positivity
    have h2top : (2 ^ d : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hhalf : ENNReal.ofReal (1 / 2) < ENNReal.ofReal (9 / 10) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact ENNReal.mul_lt_mul_right h2ne0 h2top hhalf
  exact not_lt_of_ge hcontra hlt

/-- Deterministic specialization of `literal_main_theorem_part1_false`: for every `w ∈ (0, 1)`,
finite `n : ℕ`, and deterministic proper learner `A : (Fin n → AmbientSample) → PMF AmbientSample`
into `H_w`, there exists `D ∈ H_w` with `Pr[d_TV(A(X), D) ≤ w] < 0.9`. -/
theorem literal_main_theorem_part1_det_false {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (n : ℕ)
    (A : (Fin n → AmbientSample) → PMF AmbientSample)
    (hproper : ∀ X, A X ∈ trapdoorClassUnion w ⟨hw0.le, hw1.le⟩) :
    ∃ D ∈ trapdoorClassUnion w ⟨hw0.le, hw1.le⟩,
      ((iidProduct n D).map A).toOuterMeasure {μ | tvDistPMF μ D ≤ w} <
        ENNReal.ofReal (9 / 10) := by
  obtain ⟨D, hD, hlt⟩ := literal_main_theorem_part1_false hw0 hw1 n (fun X => PMF.pure (A X))
    fun X μ hμ => by
      rw [PMF.mem_support_pure_iff] at hμ
      exact hμ ▸ hproper X
  exact ⟨D, hD, hlt⟩

/-- Exact refutation of literal Theorem 3.7 Part 1 (`main.tex:574-576`) on `H_{(1/2) C₁}` with
target TV error `(1/2) C₁`. -/
theorem literal_main_theorem_3_7_part1_false (n : ℕ)
    (A : (Fin n → AmbientSample) → PMF (PMF AmbientSample))
    (hproper : ∀ X, ∀ μ ∈ (A X).support,
      μ ∈ trapdoorClassUnion (privateLBConst / 2)
        ⟨by linarith [privateLBConst_pos], by linarith [privateLBConst_le_half]⟩) :
    ∃ D ∈ trapdoorClassUnion (privateLBConst / 2)
        ⟨by linarith [privateLBConst_pos], by linarith [privateLBConst_le_half]⟩,
      ((iidProduct n D).bind A).toOuterMeasure {μ | tvDistPMF μ D ≤ privateLBConst / 2} <
        ENNReal.ofReal (9 / 10) :=
  literal_main_theorem_part1_false (by linarith [privateLBConst_pos])
    (by linarith [privateLBConst_le_half]) n A hproper

/-- Non-vacuity witness for the hypotheses of `literal_main_theorem_3_7_part1_false`. -/
theorem literal_main_theorem_part1_hyp_witness :
    let hw : privateLBConst / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [privateLBConst_pos], by linarith [privateLBConst_le_half]⟩
    ∃ A : (Fin 1 → AmbientSample) → PMF (PMF AmbientSample),
      ∀ X, ∀ μ ∈ (A X).support, μ ∈ trapdoorClassUnion (privateLBConst / 2) hw := by
  intro hw
  refine ⟨fun X => PMF.pure (nonPrivUniversalAlgo (privateLBConst / 2) hw X), fun X μ hμ => ?_⟩
  rw [PMF.mem_support_pure_iff] at hμ
  exact hμ ▸ nonPrivUniversalAlgo_mem (privateLBConst / 2) hw X

/-! ### Theorem 3.7 Part 2 (General and Literal `main.tex:577`) -/

/-- General private impossibility over `H_w` (`w ∈ [0, 1/2]`) for target error
`0 < α ≤ C₁ / 2`: for every finite `n : ℕ`, `ε ∈ [0, 1]`, and `δ ≠ ⊤` with `n * δ ≤ 1/8`, no
`(ε, δ)`-DP mechanism (proper or improper) can learn `H_w` to TV error `≤ α` with probability
`≥ 0.9`. -/
theorem main_theorem_formal_part2_general {w α : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hw_half : w ≤ 1 / 2) (hα0 : 0 < α) (hα_ub : α ≤ privateLBConst / 2)
    (n : ℕ) {ε : ℝ} {δ : ℝ≥0∞} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ_top : δ ≠ ⊤)
    (hδ : (n : ℝ) * δ.toReal ≤ 1 / 8) :
    ¬ ∃ M : (Fin n → AmbientSample) → PMF (PMF AmbientSample),
      IsHammingDP M ε δ ∧
      ∀ D ∈ trapdoorClassUnion w hw,
        ENNReal.ofReal (9 / 10) ≤
          ((iidProduct n D).bind M).toOuterMeasure {μ | tvDistPMF μ D ≤ α} := by
  rintro ⟨M, hDP, hAcc⟩
  let B : ℝ := 392 * (n : ℝ) * Real.log (1 / (2 * α)) * Real.sqrt (2 * α) * ε
  let d : ℕ := max 2 (Nat.ceil (B ^ 2) + 1)
  have hd : 2 ≤ d := le_max_left _ _
  obtain ⟨hM'DP, hM'Proper, hM'Acc⟩ := improper_to_proper_dp hd hw
    (ε := ε) (α := α) (δ := δ) (q := ENNReal.ofReal (9 / 10)) M hDP
  have hProb : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      ENNReal.ofReal (9 / 10) ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
          trapdoorDist w hw (by omega) p hp.inUnitCube)).bind
          (fun X => (M (fun i => embedSample d hd (X i))).map
            (projectToTrapdoorClass w hw d hd))).toOuterMeasure
          {μ | tvDistPMF μ (trapdoorDist w hw (by omega) p hp.inUnitCube) ≤ 2 * α} := by
    intro p hp
    refine hM'Acc p hp.inUnitCube ?_
    have hD : trapdoorDistAmbient w hw d hd p hp.inUnitCube ∈ trapdoorClassUnion w hw :=
      mem_trapdoorClassUnion_iff.mpr ⟨d, hd, p, hp.inUnitCube, rfl⟩
    have haccD := hAcc _ hD
    have hlaw :
        (iidProduct n (trapdoorDistAmbient w hw d hd p hp.inUnitCube)).bind M =
          (Cslib.Probability.PMF.pi fun _ : Fin n =>
            trapdoorDist w hw (by omega) p hp.inUnitCube).bind
            (fun X => M (fun i => embedSample d hd (X i))) := by
      rw [trapdoorDistAmbient_eq_map, ← pi_map_eq_iidProduct_map, PMF.bind_map]
      rfl
    rwa [hlaw] at haccD
  have hLB := private_lb_const_general hd hw hw_half (α := 2 * α) (by linarith) (by linarith)
    hε hδ_top hδ _ hM'DP hM'Proper hProb
  have hB_ge : Real.sqrt (d : ℝ) ≤ B := by
    dsimp only [B]; linarith
  have hB_nonneg : 0 ≤ B := le_trans (Real.sqrt_nonneg _) hB_ge
  have hsq : (d : ℝ) ≤ B ^ 2 := by
    have := mul_le_mul hB_ge hB_ge (Real.sqrt_nonneg _) hB_nonneg
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg d), ← sq] at this
  have hd_gt : B ^ 2 < (d : ℝ) := by
    have hnat : Nat.ceil (B ^ 2) + 1 ≤ d := le_max_right 2 (Nat.ceil (B ^ 2) + 1)
    have h1 : (Nat.ceil (B ^ 2) : ℝ) + 1 ≤ (d : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_le (α := ℝ).mpr hnat
    have h2 : B ^ 2 ≤ Nat.ceil (B ^ 2) := Nat.le_ceil _
    linarith
  linarith

/-- Literal Theorem 3.7 Part 2 (`main.tex:577`) on `H_{(1/2) C₁}` with target error `(1/2) C₁`:
for every finite `n : ℕ`, `ε ∈ [0, 1]`, and `δ ≠ ⊤` with `n * δ ≤ 1/8`, no `(ε, δ)`-DP mechanism
(even improper) can learn `H_{(1/2) C₁}` to TV error `≤ (1/2) C₁` with probability `≥ 0.9`. -/
theorem main_theorem_formal_part2_literal (n : ℕ) {ε : ℝ} {δ : ℝ≥0∞}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ_top : δ ≠ ⊤) (hδ : (n : ℝ) * δ.toReal ≤ 1 / 8) :
    let hw : privateLBConst / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [privateLBConst_pos], by linarith [privateLBConst_le_half]⟩
    ¬ ∃ M : (Fin n → AmbientSample) → PMF (PMF AmbientSample),
      IsHammingDP M ε δ ∧
      ∀ D ∈ trapdoorClassUnion (privateLBConst / 2) hw,
        ENNReal.ofReal (9 / 10) ≤
          ((iidProduct n D).bind M).toOuterMeasure
            {μ | tvDistPMF μ D ≤ privateLBConst / 2} :=
  main_theorem_formal_part2_general
    ⟨by linarith [privateLBConst_pos], by linarith [privateLBConst_le_half]⟩
    (by linarith [privateLBConst_le_half])
    (by linarith [privateLBConst_pos]) le_rfl n hε hδ_top hδ

/-! ### Theorem 3.7 (Sharp Repair on `H_{(1/4) C₁}`) and Theorem 1.2 -/

/-- **Theorem 3.7 (`\label{thm:main_theorem_formal}`, sharp repair on `H_{(1/4) C₁}`)**:
for `H := H_{(1/4) C₁}` and accuracy `α := (1/2) C₁` (matching Lemma 3.6's mixing weight
`w = α / 2`):
1. There exists a constant sample size `n = nonPrivSampleCount (C₁ / 2) (1 / 10)` and a proper
   deterministic learner `A : (Fin n → AmbientSample) → H_{(1/4) C₁}` achieving TV error
   `≤ (1/2) C₁` with probability `≥ 0.9` for every `D ∈ H_{(1/4) C₁}`.
2. For every finite `n : ℕ`, `ε ∈ [0, 1]`, and `δ ≠ ⊤` with `n * δ ≤ 1/8`, no `(ε, δ)`-DP
   mechanism (proper or improper) can learn `H_{(1/4) C₁}` to TV error `≤ (1/2) C₁` with
   probability `≥ 0.9`. -/
theorem main_theorem_formal :
    let hw : privateLBConst / 4 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [privateLBConst_pos], by linarith [privateLBConst_le_half]⟩
    let α : ℝ := privateLBConst / 2
    let n₀ : ℕ := nonPrivSampleCount α (1 / 10)
    ((n₀ : ℝ) ≤ 64 * (1 + Real.log 20) / α ^ 3 ∧
      (∀ (X : Fin n₀ → AmbientSample), nonPrivUniversalAlgo (privateLBConst / 4) hw X ∈
        trapdoorClassUnion (privateLBConst / 4) hw) ∧
      ∀ D ∈ trapdoorClassUnion (privateLBConst / 4) hw,
        ENNReal.ofReal (9 / 10) ≤
          ((iidProduct n₀ D).map (nonPrivUniversalAlgo (privateLBConst / 4) hw)).toOuterMeasure
            {μ | tvDistPMF μ D ≤ α}) ∧
    (∀ (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞), ε ∈ Set.Icc (0 : ℝ) 1 → δ ≠ ⊤ →
      (n : ℝ) * δ.toReal ≤ 1 / 8 →
      ¬ ∃ M : (Fin n → AmbientSample) → PMF (PMF AmbientSample),
        IsHammingDP M ε δ ∧
        ∀ D ∈ trapdoorClassUnion (privateLBConst / 4) hw,
          ENNReal.ofReal (9 / 10) ≤
            ((iidProduct n D).bind M).toOuterMeasure {μ | tvDistPMF μ D ≤ α}) := by
  intro hw α n₀
  have hα0 : 0 < α := by dsimp only [α]; linarith [privateLBConst_pos]
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith [privateLBConst_le_half]
  refine ⟨⟨?_, nonPrivUniversalAlgo_mem (privateLBConst / 4) hw, ?_⟩, ?_⟩
  · have h := (non_priv_universal_ub hα0 hα1 (β := 1 / 10) (by norm_num) (by norm_num)).1
    have h20 : (2 : ℝ) / (1 / 10) = 20 := by norm_num
    rwa [h20] at h
  · intro D hD
    rcases mem_trapdoorClassUnion_iff.mp hD with ⟨d, hd, p, hp, rfl⟩
    have hub := (non_priv_universal_ub hα0 hα1 (β := 1 / 10) (by norm_num) (by norm_num)).2
      d hd p hp
    have hw_eq : α / 2 = privateLBConst / 4 := by dsimp only [α]; ring
    have hlaw :
        (iidProduct n₀ (trapdoorDistAmbient (privateLBConst / 4) hw d hd p hp)).map
            (nonPrivUniversalAlgo (privateLBConst / 4) hw) =
          (Cslib.Probability.PMF.pi fun _ : Fin n₀ =>
            trapdoorDist (privateLBConst / 4) hw (by omega) p hp).map
            (fun X => nonPrivUniversalAlgo (privateLBConst / 4) hw
              (fun i => embedSample d hd (X i))) := by
      rw [trapdoorDistAmbient_eq_map, ← pi_map_eq_iidProduct_map, PMF.map_comp]
      rfl
    rw [hlaw, PMF.toOuterMeasure_map_apply]
    have hreal : (9 / 10 : ℝ) ≤
        ((Cslib.Probability.PMF.pi fun _ : Fin n₀ =>
          trapdoorDist (privateLBConst / 4) hw (by omega) p hp).toOuterMeasure
          {X | tvDistPMF (nonPrivUniversalAlgo (privateLBConst / 4) hw
              (fun i => embedSample d hd (X i)))
            (trapdoorDistAmbient (privateLBConst / 4) hw d hd p hp) ≤ α}).toReal := by
      have h910 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
      rw [h910] at hub
      simp only [hw_eq] at hub
      exact hub
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  · intro n ε δ hε hδ_top hδ
    exact main_theorem_formal_part2_general hw (by linarith [privateLBConst_le_half])
      hα0 le_rfl n hε hδ_top hδ

/-- **Theorem 1.2**:
there exists a distribution class `H ⊆ PMF AmbientSample` and an absolute constant `c > 0` such
that:
1. `H` is properly non-privately learnable to TV error `≤ c` with probability `≥ 0.9` using a
   constant number `n` of i.i.d. samples; and
2. for every finite `n : ℕ`, no `(ε, δ)`-DP mechanism (`ε ∈ [0, 1]`, `n * δ ≤ 1/8`), even
   improper, can learn `H` to TV error `≤ c` with probability `≥ 0.9`. -/
theorem main_thm_informal :
    ∃ (H : Set (PMF AmbientSample)) (c : ℝ), 0 < c ∧
      (∃ (n : ℕ) (A : (Fin n → AmbientSample) → PMF AmbientSample),
        (∀ X, A X ∈ H) ∧
        ∀ D ∈ H, ENNReal.ofReal (9 / 10) ≤
          ((iidProduct n D).map A).toOuterMeasure {μ | tvDistPMF μ D ≤ c}) ∧
      (∀ (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞), ε ∈ Set.Icc (0 : ℝ) 1 → δ ≠ ⊤ →
        (n : ℝ) * δ.toReal ≤ 1 / 8 →
        ¬ ∃ M : (Fin n → AmbientSample) → PMF (PMF AmbientSample),
          IsHammingDP M ε δ ∧
          ∀ D ∈ H, ENNReal.ofReal (9 / 10) ≤
            ((iidProduct n D).bind M).toOuterMeasure {μ | tvDistPMF μ D ≤ c}) := by
  have hw : privateLBConst / 4 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [privateLBConst_pos], by linarith [privateLBConst_le_half]⟩
  obtain ⟨⟨_, hmem, hnonpriv⟩, hpriv⟩ := main_theorem_formal
  exact ⟨trapdoorClassUnion (privateLBConst / 4) hw, privateLBConst / 2,
    by linarith [privateLBConst_pos],
    ⟨nonPrivSampleCount (privateLBConst / 2) (1 / 10),
      nonPrivUniversalAlgo (privateLBConst / 4) hw, hmem, hnonpriv⟩,
    hpriv⟩

/-! ### Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Non-degenerate intended-domain witness: for `d = 2` and non-constant `p = ![1/3, 2/3]`,
`D_{C₁/4, 2, p}` belongs to `H_{C₁/4}`, lies in the middle cube `[1/3, 2/3]^2`, and the constant
`(1/2, 0)`-DP mechanism satisfies all privacy and parameter-regime hypotheses simultaneously. -/
theorem witness_intended_domain_non_vacuous :
    let hw : privateLBConst / 4 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [privateLBConst_pos], by linarith [privateLBConst_le_half]⟩
    let p : Fin 2 → ℝ := fun j => if j.1 = 0 then 1 / 3 else 2 / 3
    InMiddleCube 2 p ∧ p ⟨0, by omega⟩ ≠ p ⟨1, by omega⟩ ∧
      trapdoorDistAmbient (privateLBConst / 4) hw 2 le_rfl p (fun j => by
        dsimp only [p]; split_ifs <;> norm_num) ∈ trapdoorClassUnion (privateLBConst / 4) hw ∧
      IsHammingDP (fun _ : Fin 2 → AmbientSample =>
        PMF.pure (trapdoorDistAmbient (privateLBConst / 4) hw 2 le_rfl p fun j => by
          dsimp only [p]; split_ifs <;> norm_num)) (1 / 2) 0 := by
  intro hw p
  refine ⟨fun j => by dsimp only [p]; split_ifs <;> norm_num, by dsimp only [p]; norm_num,
    mem_trapdoorClassUnion_iff.mpr ⟨2, le_rfl, p, _, rfl⟩, ?_⟩
  intro X Y _ S
  simp only [add_zero]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (1 / 2)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by norm_num))
  calc
    (PMF.pure (trapdoorDistAmbient (privateLBConst / 4) hw 2 le_rfl p _)).toOuterMeasure S
        = 1 * (PMF.pure
            (trapdoorDistAmbient (privateLBConst / 4) hw 2 le_rfl p _)).toOuterMeasure S :=
          (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.exp (1 / 2)) *
          (PMF.pure (trapdoorDistAmbient (privateLBConst / 4) hw 2 le_rfl p _)).toOuterMeasure S :=
          mul_le_mul_left h1 _

end Papers.arxiv_2402_00267
