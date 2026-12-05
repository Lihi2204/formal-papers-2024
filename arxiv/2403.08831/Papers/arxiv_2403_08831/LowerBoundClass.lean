module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Mikael Møller Høgsgaard,
Kasper Green Larsen, Nikita Zhivotovskiy, "Majority-of-Three: The Simplest Optimal Learner?",
arXiv:2403.08831 (v1), https://arxiv.org/abs/2403.08831v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_08831.MajorityDefs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Interval-Union Function Class, Adversarial ERM, and Deterministic Majority Error Bound

Continuous domain, interval-union hypothesis class, exact Vapnik–Chervonenkis dimension, uniform
interval partitions, Borel-measurable adversarial Empirical Risk Minimizer, and deterministic
generalization error lower bound for Simon's prefix Majority-of-Three learner under standard Lean
axioms:

1. **Unit-interval instance space and uniform distribution**: the closed unit interval
   `UnitInterval01 := Set.Icc (0 : ℝ) 1`, its uniform probability measure `uniform01` induced from
   `TauCeti.Probability.uniformMeasure 0 1`, left-open right-closed subintervals `subintervalIoc`,
   and the identically-false target hypothesis `zeroTarget`.
2. **Unions of at most $2d$ left-open right-closed intervals**: the hypothesis class
   `unionOfIocClass d` on `[0, 1]` and its exact Vapnik–Chervonenkis dimension
   `HasVCDimFun (unionOfIocClass d) (4 * d)` (`vcDimFun (unionOfIocClass d) = 4 * d`).
3. **Smallest-$d$ truncations, partition intervals, and sample-empty index sets**: order-rank
   truncation `smallestUpTo d` and lexicographic pair truncation `smallestPairsUpTo d`, partition
   counts `m1Count`, `m2Count`, `m3Count`, equal-length partitions `coarseInterval` and
   `fineSubinterval`, sample-empty index sets `L1CoarseSet`, `L1Set`, `L2Set`, and prefix-sample
   alignment on `appendSample S₁ S₂`.
4. **Borel-measurable adversarial ERM and Simon's Majority-of-Three lower bound**: explicit
   constructive ERM learner `badIntervalERM C d` satisfying
   `IsERM (unionOfIocClass d) (badIntervalERM C d)` for all realizable targets
   $f^\star \in \mathcal{F}$, and the deterministic lower bound
   `pacError_simonMajOfThree_badIntervalERM_ge` showing that Simon's Majority-of-Three errs with
   probability at least $|L_1(S_1, S_2)| / (m_1 m_2)$ against `zeroTarget`.

## Main declarations

- `Papers.arxiv_2403_08831.UnitInterval01`, `Papers.arxiv_2403_08831.uniform01`,
  `Papers.arxiv_2403_08831.instIsProbabilityMeasureUniform01`,
  `Papers.arxiv_2403_08831.subintervalIoc`, `Papers.arxiv_2403_08831.zeroTarget`.
- `Papers.arxiv_2403_08831.unionOfIocClass`,
  `Papers.arxiv_2403_08831.hasVCDimFun_unionOfIocClass`,
  `Papers.arxiv_2403_08831.vcDimFun_unionOfIocClass`.
- `Papers.arxiv_2403_08831.smallestUpTo`, `Papers.arxiv_2403_08831.smallestPairsUpTo`,
  `Papers.arxiv_2403_08831.m1Count`, `Papers.arxiv_2403_08831.m2Count`,
  `Papers.arxiv_2403_08831.m3Count`, `Papers.arxiv_2403_08831.coarseInterval`,
  `Papers.arxiv_2403_08831.fineSubinterval`, `Papers.arxiv_2403_08831.L1CoarseSet`,
  `Papers.arxiv_2403_08831.L1Set`, `Papers.arxiv_2403_08831.L2Set`,
  `Papers.arxiv_2403_08831.badIntervalSet`.
- `Papers.arxiv_2403_08831.badIntervalERM`, `Papers.arxiv_2403_08831.isERM_badIntervalERM`,
  `Papers.arxiv_2403_08831.pacError_simonMajOfThree_badIntervalERM_ge`.

## Source correspondence

- `\label{thm:lowerbound}` (`intro.tex:104-110`, `lowerbound.tex:22-92`, `figurev3.tikz`):
  `UnitInterval01`, `uniform01`, `unionOfIocClass`, `hasVCDimFun_unionOfIocClass`, `smallestUpTo`,
  `smallestPairsUpTo`, `m1Count`, `m2Count`, `m3Count`, `coarseInterval`, `fineSubinterval`,
  `L1Set`, `L2Set`, `badIntervalERM`, `isERM_badIntervalERM`,
  `pacError_simonMajOfThree_badIntervalERM_ge`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_08831

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Unit Interval Carrier, Uniform Measure, and Left-Open Right-Closed Subintervals -/

/-- Closed unit interval $[0, 1] \subseteq \mathbb{R}$ serving as the instance space. -/
abbrev UnitInterval01 : Type := Set.Icc (0 : ℝ) 1

/-- Uniform probability distribution on $[0, 1]$, induced as the pullback of
`TauCeti.Probability.uniformMeasure 0 1` along `Subtype.val : [0, 1] → ℝ`. -/
def uniform01 : Measure UnitInterval01 :=
  (TauCeti.Probability.uniformMeasure 0 1).comap Subtype.val

theorem uniform01_def :
    uniform01 = (TauCeti.Probability.uniformMeasure 0 1).comap Subtype.val := by rfl

private lemma measurableEmbedding_unitInterval01_coe :
    MeasurableEmbedding (Subtype.val : UnitInterval01 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

theorem uniform01_apply (A : Set UnitInterval01) :
    uniform01 A = TauCeti.Probability.uniformMeasure 0 1 (Subtype.val '' A) := by
  rw [uniform01_def]
  exact measurableEmbedding_unitInterval01_coe.comap_apply _ A

/-- The uniform distribution `uniform01` on $[0, 1]$ is a probability measure. -/
instance instIsProbabilityMeasureUniform01 : IsProbabilityMeasure uniform01 := by
  refine ⟨?_⟩
  rw [uniform01_apply, Subtype.coe_image_univ, TauCeti.Probability.uniformMeasure_apply,
    Set.inter_eq_right.mpr Set.Ioc_subset_Icc_self, Real.volume_Ioc]
  norm_num

/-- Left-open right-closed subinterval $\{x \in [0, 1] \mid a < x \le b\}$ of `UnitInterval01`. -/
def subintervalIoc (a b : ℝ) : Set UnitInterval01 :=
  {x : UnitInterval01 | (x : ℝ) ∈ Set.Ioc a b}

theorem subintervalIoc_def (a b : ℝ) :
    subintervalIoc a b = {x : UnitInterval01 | (x : ℝ) ∈ Set.Ioc a b} := by rfl

@[simp, grind =] theorem mem_subintervalIoc_iff {a b : ℝ} {x : UnitInterval01} :
    x ∈ subintervalIoc a b ↔ a < (x : ℝ) ∧ (x : ℝ) ≤ b := Iff.rfl

instance instDecidableMemSubintervalIoc (a b : ℝ) (x : UnitInterval01) :
    Decidable (x ∈ subintervalIoc a b) :=
  inferInstanceAs (Decidable ((x : ℝ) ∈ Set.Ioc a b))

theorem measurableSet_subintervalIoc (a b : ℝ) : MeasurableSet (subintervalIoc a b) :=
  measurable_subtype_coe measurableSet_Ioc

theorem subintervalIoc_eq_empty_of_le {a b : ℝ} (h : b ≤ a) : subintervalIoc a b = ∅ := by
  ext x; simp only [mem_subintervalIoc_iff, mem_empty_iff_false, iff_false, not_and_or, not_lt]
  exact if hlt : a < (x : ℝ) then Or.inr (not_le.mpr (lt_of_le_of_lt h hlt))
    else Or.inl (not_lt.mp hlt)

theorem disjoint_subintervalIoc_of_le {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂) :
    Disjoint (subintervalIoc a₁ b₁) (subintervalIoc a₂ b₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; linarith [hx₁.2, hx₂.1]

theorem uniform01_subintervalIoc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniform01 (subintervalIoc a b) = ENNReal.ofReal (b - a) := by
  rw [uniform01_apply, TauCeti.Probability.uniformMeasure_apply]
  have himg : (Subtype.val '' subintervalIoc a b) ∩ Set.Ioc 0 1 = Set.Ioc a b := by
    ext y; simp only [mem_inter_iff, mem_image, mem_subintervalIoc_iff, Subtype.exists, mem_Icc,
      exists_and_left, exists_prop, exists_eq_right_right, mem_Ioc]
    exact ⟨fun h ↦ h.1.1, fun hy ↦ ⟨⟨hy, le_trans ha hy.1.le, le_trans hy.2 hb⟩,
      lt_of_le_of_lt ha hy.1, le_trans hy.2 hb⟩⟩
  rw [himg, Real.volume_Ioc]; simp

theorem uniform01_real_subintervalIoc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniform01.real (subintervalIoc a b) = b - a := by
  rw [Measure.real, uniform01_subintervalIoc ha hb, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem uniform01_real_preimage_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniform01.real {x : UnitInterval01 | (x : ℝ) ∈ Set.Ioc a b} = b - a :=
  uniform01_real_subintervalIoc ha hab hb

/-- The identically-$0$ (`false`) target function $f^\star(x) = 0$ on $[0, 1]$. -/
def zeroTarget : UnitInterval01 → Bool := fun _ ↦ false

theorem zeroTarget_def : zeroTarget = fun _ : UnitInterval01 ↦ false := by rfl

@[simp, grind =] theorem zeroTarget_apply (x : UnitInterval01) : zeroTarget x = false := by rfl

/-! ### 2. Union-of-$2d$-Intervals Function Class and Exact VC Dimension $4d$ -/

/-- The binary function class $\mathcal{F} \subseteq \{0, 1\}^{[0, 1]}$ consisting of indicators
of unions of at most $2d$ left-open right-closed subintervals $(a_k, b_k] \subseteq [0, 1]$. -/
def unionOfIocClass (d : ℕ) : Set (UnitInterval01 → Bool) :=
  {f | ∃ a b : Fin (2 * d) → ℝ,
    (∀ k : Fin (2 * d), 0 ≤ a k ∧ b k ≤ 1) ∧
    f = fun x : UnitInterval01 ↦ decide (∃ k : Fin (2 * d), (x : ℝ) ∈ Set.Ioc (a k) (b k))}

theorem unionOfIocClass_def (d : ℕ) :
    unionOfIocClass d =
      {f | ∃ a b : Fin (2 * d) → ℝ,
        (∀ k : Fin (2 * d), 0 ≤ a k ∧ b k ≤ 1) ∧
        f = fun x : UnitInterval01 ↦
          decide (∃ k : Fin (2 * d), (x : ℝ) ∈ Set.Ioc (a k) (b k))} := by rfl

@[simp, grind =] theorem mem_unionOfIocClass_iff {d : ℕ} {f : UnitInterval01 → Bool} :
    f ∈ unionOfIocClass d ↔
      ∃ a b : Fin (2 * d) → ℝ,
        (∀ k : Fin (2 * d), 0 ≤ a k ∧ b k ≤ 1) ∧
        f = fun x : UnitInterval01 ↦
          decide (∃ k : Fin (2 * d), (x : ℝ) ∈ Set.Ioc (a k) (b k)) := Iff.rfl

theorem zeroTarget_mem_unionOfIocClass (d : ℕ) : zeroTarget ∈ unionOfIocClass d :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ ⟨le_refl 0, zero_le_one⟩, by ext x; simp [zeroTarget_apply]⟩

theorem apply_eq_false_of_coe_eq_zero {d : ℕ} {f : UnitInterval01 → Bool}
    (hf : f ∈ unionOfIocClass d) {x : UnitInterval01} (hx : (x : ℝ) = 0) : f x = false := by
  obtain ⟨a, b, hab, rfl⟩ := hf
  simp only [decide_eq_false_iff_not, not_exists, Set.mem_Ioc, hx, not_and_or, not_lt]
  exact fun k ↦ Or.inl (hab k).1

private lemma measurable_bool_of_true {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Bool}
    (h : MeasurableSet {ω | f ω = true}) : Measurable f := by
  have heq : f = fun ω ↦ if ω ∈ {ω' | f ω' = true} then true else false := by
    ext ω
    by_cases hfω : f ω = true
    · simp [hfω]
    · simp [Bool.eq_false_iff.mpr hfω]
  rw [heq]; exact Measurable.ite h measurable_const measurable_const

theorem measurable_of_mem_unionOfIocClass {d : ℕ} {f : UnitInterval01 → Bool}
    (hf : f ∈ unionOfIocClass d) : Measurable f := by
  obtain ⟨a, b, _, rfl⟩ := hf
  refine measurable_bool_of_true ?_
  have hset : {x : UnitInterval01 |
      decide (∃ k : Fin (2 * d), (x : ℝ) ∈ Set.Ioc (a k) (b k)) = true} =
      ⋃ k : Fin (2 * d), subintervalIoc (a k) (b k) := by
    ext x; simp [mem_subintervalIoc_iff]
  rw [hset]; exact MeasurableSet.iUnion fun k ↦ measurableSet_subintervalIoc (a k) (b k)

/-- Any finite union of at most $2d$ subintervals $(a_i, b_i] \subseteq [0, 1]$ with $0 \le a_i$
and $b_i \le 1$ defines a hypothesis in `unionOfIocClass d`. -/
theorem mem_unionOfIocClass_of_finset {d : ℕ} {ι : Type*} (s : Finset ι) (hs : s.card ≤ 2 * d)
    (a b : ι → ℝ) (hab : ∀ i ∈ s, 0 ≤ a i ∧ b i ≤ 1) :
    (fun x : UnitInterval01 ↦ decide (∃ i ∈ s, x ∈ subintervalIoc (a i) (b i))) ∈
      unionOfIocClass d := by
  classical
  let e : Fin s.card ≃ {i // i ∈ s} := s.equivFin.symm
  let a' : Fin (2 * d) → ℝ := fun k ↦ if hk : k.val < s.card then a (e ⟨k.val, hk⟩).1 else 0
  let b' : Fin (2 * d) → ℝ := fun k ↦ if hk : k.val < s.card then b (e ⟨k.val, hk⟩).1 else 0
  refine ⟨a', b', fun k ↦ ?_, ?_⟩
  · dsimp only [a', b']; split_ifs with hk
    · exact hab _ (e ⟨k.val, hk⟩).2
    · exact ⟨le_refl 0, zero_le_one⟩
  · ext x; simp only [decide_eq_decide]
    constructor
    · rintro ⟨i, hi, hxi⟩
      let j : Fin s.card := e.symm ⟨i, hi⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hs⟩, ?_⟩
      have hj : (⟨j.val, j.isLt⟩ : Fin s.card) = j := Fin.ext rfl
      have hej : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      dsimp only [a', b']; split_ifs with hk
      · rw [hj, hej]; exact hxi
      · exact absurd j.isLt hk
    · rintro ⟨k, hxk⟩
      dsimp only [a', b'] at hxk; split_ifs at hxk with hk
      · exact ⟨(e ⟨k.val, hk⟩).1, (e ⟨k.val, hk⟩).2, hxk⟩
      · simp at hxk

private lemma shattersFun_grid_unionOfIocClass (d : ℕ) :
    ∃ S : Finset UnitInterval01, S.card = 4 * d ∧
      ShattersFun (unionOfIocClass d) (S : Set UnitInterval01) := by
  let N : ℝ := (4 * d + 1 : ℝ)
  have hN : 0 < N := by positivity
  let pt : Fin (4 * d) → UnitInterval01 := fun r ↦
    ⟨((r.val : ℝ) + 1) / N, ⟨div_nonneg (by positivity) hN.le, (div_le_one hN).mpr
      (by dsimp [N]; exact_mod_cast (by omega : r.val + 1 ≤ 4 * d + 1))⟩⟩
  have hpt_inj : Function.Injective pt := fun r₁ r₂ h ↦ by
    have hmul := congrArg (· * N) (congrArg Subtype.val h)
    simp only [pt, div_mul_cancel₀ _ hN.ne'] at hmul
    exact Fin.ext (Nat.cast_injective (by linarith : (r₁.val : ℝ) = (r₂.val : ℝ)))
  let S : Finset UnitInterval01 := Finset.univ.map ⟨pt, hpt_inj⟩
  refine ⟨S, by simp [S], shattersFun_iff.mpr fun g ↦ ?_⟩
  let a : Fin (2 * d) → ℝ := fun j ↦
    match g (pt ⟨2 * j.val, by omega⟩), g (pt ⟨2 * j.val + 1, by omega⟩) with
    | false, false => 0
    | false, true => ((2 * (j.val : ℝ)) + 1) / N
    | true, false => (2 * (j.val : ℝ)) / N
    | true, true => (2 * (j.val : ℝ)) / N
  let b : Fin (2 * d) → ℝ := fun j ↦
    match g (pt ⟨2 * j.val, by omega⟩), g (pt ⟨2 * j.val + 1, by omega⟩) with
    | false, false => 0
    | false, true => ((2 * (j.val : ℝ)) + 2) / N
    | true, false => ((2 * (j.val : ℝ)) + 1) / N
    | true, true => ((2 * (j.val : ℝ)) + 2) / N
  have hab : ∀ j : Fin (2 * d), 0 ≤ a j ∧ b j ≤ 1 := fun j ↦ by
    have hjle : (2 * (j.val : ℝ)) + 2 ≤ N := by
      dsimp [N]; exact_mod_cast (by omega : 2 * j.val + 2 ≤ 4 * d + 1)
    dsimp only [a, b]
    cases g (pt ⟨2 * j.val, by omega⟩) <;> cases g (pt ⟨2 * j.val + 1, by omega⟩) <;>
      refine ⟨by positivity, ?_⟩
    · exact zero_le_one
    · exact (div_le_one hN).mpr hjle
    · exact (div_le_one hN).mpr (by linarith)
    · exact (div_le_one hN).mpr hjle
  have hf_mem := mem_unionOfIocClass_of_finset (d := d) (Finset.univ : Finset (Fin (2 * d)))
    (by simp) a b (fun j _ ↦ hab j)
  refine ⟨_, hf_mem, ?_⟩
  intro x hx
  simp only [S, Finset.mem_coe, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and] at hx
  obtain ⟨r, rfl⟩ := hx
  have hiff : (∃ j ∈ (Finset.univ : Finset (Fin (2 * d))),
      pt r ∈ subintervalIoc (a j) (b j)) ↔ g (pt r) = true := by
    simp only [Finset.mem_univ, true_and, subintervalIoc_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hmem⟩
      have hbounds : (2 * (j.val : ℝ)) / N < (pt r : ℝ) ∧
          (pt r : ℝ) ≤ ((2 * (j.val : ℝ)) + 2) / N := by
        dsimp only [a, b] at hmem
        cases hgu : g (pt ⟨2 * j.val, by omega⟩) <;>
          cases hgv : g (pt ⟨2 * j.val + 1, by omega⟩) <;>
          simp only [hgu, hgv, Set.mem_Ioc] at hmem
        · linarith
        · exact ⟨lt_trans (div_lt_div_of_pos_right (by linarith) hN) hmem.1, hmem.2⟩
        · exact ⟨hmem.1, le_trans hmem.2 (div_le_div_of_nonneg_right (by linarith) hN.le)⟩
        · exact hmem
      have hr_gt : 2 * j.val < r.val + 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hN).mp hbounds.1
      have hr_le : r.val + 1 ≤ 2 * j.val + 2 := by
        exact_mod_cast (div_le_div_iff_of_pos_right hN).mp hbounds.2
      rcases (by omega : r.val = 2 * j.val ∨ r.val = 2 * j.val + 1) with hr0 | hr1
      · have hr_eq : r = ⟨2 * j.val, by omega⟩ := Fin.ext hr0; rw [hr_eq] at hmem ⊢
        dsimp only [a, b] at hmem
        cases hgu : g (pt ⟨2 * j.val, by omega⟩) <;>
          cases hgv : g (pt ⟨2 * j.val + 1, by omega⟩) <;>
          simp only [hgu, hgv, Set.mem_Ioc, pt] at hmem
        · linarith
        · have hlt := (div_lt_div_iff_of_pos_right hN).mp hmem.1; push_cast at hlt; linarith
        · rfl
        · rfl
      · have hr_eq : r = ⟨2 * j.val + 1, by omega⟩ := Fin.ext hr1; rw [hr_eq] at hmem ⊢
        dsimp only [a, b] at hmem
        cases hgu : g (pt ⟨2 * j.val, by omega⟩) <;>
          cases hgv : g (pt ⟨2 * j.val + 1, by omega⟩) <;>
          simp only [hgu, hgv, Set.mem_Ioc, pt] at hmem
        · linarith
        · rfl
        · have hle := (div_le_div_iff_of_pos_right hN).mp hmem.2; push_cast at hle; linarith
        · rfl
    · intro hgr
      let j : Fin (2 * d) := ⟨r.val / 2, by omega⟩
      have hj_val : j.val = r.val / 2 := rfl
      refine ⟨j, ?_⟩
      rcases (by omega : r.val = 2 * j.val ∨ r.val = 2 * j.val + 1) with hr0 | hr1
      · have hr_eq : r = ⟨2 * j.val, by omega⟩ := Fin.ext hr0; rw [hr_eq] at hgr ⊢
        dsimp only [a, b]; rw [hgr]
        cases g (pt ⟨2 * j.val + 1, by omega⟩) <;> simp only [Set.mem_Ioc, pt] <;>
          refine ⟨div_lt_div_of_pos_right ?_ hN,
            div_le_div_of_nonneg_right ?_ hN.le⟩ <;> push_cast <;> linarith
      · have hr_eq : r = ⟨2 * j.val + 1, by omega⟩ := Fin.ext hr1; rw [hr_eq] at hgr ⊢
        dsimp only [a, b]; rw [hgr]
        cases g (pt ⟨2 * j.val, by omega⟩) <;> simp only [Set.mem_Ioc, pt] <;>
          refine ⟨div_lt_div_of_pos_right ?_ hN,
            div_le_div_of_nonneg_right ?_ hN.le⟩ <;> push_cast <;> linarith
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  exact hiff

/-- Upper bound $\mathrm{VC}(\mathcal{F}) \le 4d$ on the VC dimension of `unionOfIocClass d`. -/
theorem hasVCDimFunLe_unionOfIocClass (d : ℕ) : HasVCDimFunLe (unionOfIocClass d) (4 * d) := by
  classical
  rw [hasVCDimFunLe_iff]
  intro S hcard hshat
  rw [shattersFun_iff] at hshat
  let e : Fin (4 * d + 1) ≃o S := S.orderIsoOfFin hcard
  let g : UnitInterval01 → Bool := fun x ↦
    if hx : x ∈ S then decide (Even (e.symm ⟨x, hx⟩ : ℕ)) else false
  obtain ⟨f, ⟨a, b, _, rfl⟩, hfg⟩ := hshat g
  have heven : ∀ q : Fin (2 * d + 1),
      ∃ k : Fin (2 * d), ((e ⟨2 * q.val, by omega⟩ : S).1 : ℝ) ∈ Set.Ioc (a k) (b k) := fun q ↦ by
    let r : Fin (4 * d + 1) := ⟨2 * q.val, by omega⟩
    have hr_val : (r : ℕ) = 2 * q.val := rfl
    have htrue : decide (∃ k : Fin (2 * d), ((e r : S).1 : ℝ) ∈ Set.Ioc (a k) (b k)) = true := by
      have h1 := hfg (e r).1 (e r).2
      dsimp only at h1; rw [h1]
      dsimp only [g]; split_ifs with hx
      · rw [e.symm_apply_apply r, hr_val, decide_eq_true_eq]; exact ⟨q.val, by omega⟩
      · exact absurd (e r).2 hx
    exact of_decide_eq_true htrue
  choose κ hκ using heven
  obtain ⟨q₁, q₂, hne, hκeq⟩ := Fintype.exists_ne_map_eq_of_card_lt κ (by simp)
  have hord : ∀ {p₁ p₂ : Fin (2 * d + 1)}, p₁ < p₂ → κ p₁ = κ p₂ → False := by
    intro p₁ p₂ hp hkeq
    let r₁ : Fin (4 * d + 1) := ⟨2 * p₁.val, by omega⟩
    let r_mid : Fin (4 * d + 1) := ⟨2 * p₁.val + 1, by omega⟩
    let r₂ : Fin (4 * d + 1) := ⟨2 * p₂.val, by omega⟩
    have hx1 : ((e r₁ : S).1 : ℝ) < ((e r_mid : S).1 : ℝ) := e.strictMono (by simp [r₁, r_mid])
    have hx2 : ((e r_mid : S).1 : ℝ) < ((e r₂ : S).1 : ℝ) :=
      e.strictMono (show 2 * p₁.val + 1 < 2 * p₂.val by have : p₁.val < p₂.val := hp; omega)
    have hm1 := hκ p₁; have hm2 := hκ p₂; rw [← hkeq] at hm2
    have htrue : decide (∃ k : Fin (2 * d),
        ((e r_mid : S).1 : ℝ) ∈ Set.Ioc (a k) (b k)) = true :=
      decide_eq_true ⟨κ p₁, lt_trans hm1.1 hx1, le_trans hx2.le hm2.2⟩
    have hfalse : g (e r_mid).1 = false := by
      dsimp only [g]; split_ifs with hx
      · rw [e.symm_apply_apply, decide_eq_false_iff_not]
        rintro ⟨m, hm⟩; change 2 * p₁.val + 1 = m + m at hm; omega
      · rfl
    have heq := hfg (e r_mid).1 (e r_mid).2
    dsimp only at heq
    rw [htrue, hfalse] at heq; exact Bool.noConfusion heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hord hlt hκeq
  · exact hord hgt hκeq.symm

/-- The class `unionOfIocClass d` of unions of at most $2d$ left-open right-closed subintervals of
$[0, 1]$ has exact Vapnik–Chervonenkis dimension $4d$. -/
theorem hasVCDimFun_unionOfIocClass (d : ℕ) : HasVCDimFun (unionOfIocClass d) (4 * d) :=
  hasVCDimFun_iff.mpr ⟨shattersFun_grid_unionOfIocClass d, hasVCDimFunLe_unionOfIocClass d⟩

@[simp, grind =] theorem vcDimFun_unionOfIocClass (d : ℕ) :
    vcDimFun (unionOfIocClass d) = 4 * d :=
  (hasVCDimFun_unionOfIocClass d).vcDimFun_eq

/-! ### 3. Smallest-$d$ Truncations, Partition Intervals, and Sample-Empty Index Sets -/

/-- Smallest-$d$ truncation $A_{\lfloor d \rfloor} := \{a \in A \mid |\{b \in A : b < a\}| < d\}$
consisting of the $\min(d, |A|)$ smallest elements of a finite set $A$ in a linear order. -/
def smallestUpTo (d : ℕ) {α : Type*} [LinearOrder α] (s : Finset α) : Finset α :=
  s.filter fun a ↦ (s.filter (· < a)).card < d

theorem smallestUpTo_def (d : ℕ) {α : Type*} [LinearOrder α] (s : Finset α) :
    smallestUpTo d s = s.filter fun a ↦ (s.filter (· < a)).card < d := by rfl

@[simp, grind =] theorem mem_smallestUpTo_iff {d : ℕ} {α : Type*} [LinearOrder α] {s : Finset α}
    {a : α} : a ∈ smallestUpTo d s ↔ a ∈ s ∧ (s.filter (· < a)).card < d := Finset.mem_filter

theorem smallestUpTo_subset (d : ℕ) {α : Type*} [LinearOrder α] (s : Finset α) :
    smallestUpTo d s ⊆ s := Finset.filter_subset _ s

theorem map_smallestUpTo_orderIso (d : ℕ) {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (s : Finset α) :
    (smallestUpTo d s).map e.toEmbedding = smallestUpTo d (s.map e.toEmbedding) := by
  have hfilt : ∀ a : α, (s.map e.toEmbedding).filter (· < e.toEmbedding a) =
      (s.filter (· < a)).map e.toEmbedding := fun a ↦ by
    ext y; simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨x, hxs, hxy_eq⟩, hxy⟩
      rw [← hxy_eq] at hxy
      exact ⟨x, ⟨hxs, e.lt_iff_lt.mp hxy⟩, hxy_eq⟩
    · rintro ⟨x, ⟨hxs, hxa⟩, hxy_eq⟩
      rw [← hxy_eq]
      exact ⟨⟨x, hxs, rfl⟩, e.lt_iff_lt.mpr hxa⟩
  ext b; simp only [Finset.mem_map, mem_smallestUpTo_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ⟨has, hlt⟩, rfl⟩
    rw [hfilt a, Finset.card_map]; exact ⟨⟨a, has, rfl⟩, hlt⟩
  · rintro ⟨⟨a, has, rfl⟩, hlt⟩
    rw [hfilt a, Finset.card_map] at hlt; exact ⟨a, ⟨has, hlt⟩, rfl⟩

private lemma card_filter_lt_orderIsoOfFin {α : Type*} [LinearOrder α] (s : Finset α)
    (k : Fin s.card) : (s.filter (· < (s.orderIsoOfFin rfl k).1)).card = k.val := by
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let emb : Fin k.val ↪ α := ⟨fun j ↦ (e ⟨j.val, lt_trans j.isLt k.isLt⟩).1, fun j₁ j₂ h ↦ by
    simpa [Fin.ext_iff] using e.injective (Subtype.ext h)⟩
  have hemb : ∀ j : Fin k.val, emb j = (e ⟨j.val, lt_trans j.isLt k.isLt⟩).1 := fun _ ↦ rfl
  have himg : s.filter (· < (e k).1) = Finset.univ.map emb := by
    ext x; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hxs, hlt⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · let m : Fin s.card := e.symm ⟨x, hxs⟩
      have hm_eq : (e m).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxs⟩)
      have hm_lt : m < k := e.lt_iff_lt.mp (by rw [Subtype.mk_lt_mk, hm_eq]; exact hlt)
      exact ⟨⟨m.val, hm_lt⟩, hm_eq⟩
    · rw [← hj, hemb j]; exact ⟨(e ⟨j.val, lt_trans j.isLt k.isLt⟩).2,
        e.strictMono (show (⟨j.val, lt_trans j.isLt k.isLt⟩ : Fin s.card) < k from j.isLt)⟩
  rw [himg, Finset.card_map, Finset.card_fin]

@[simp, grind =] theorem card_smallestUpTo (d : ℕ) {α : Type*} [LinearOrder α] (s : Finset α) :
    (smallestUpTo d s).card = min d s.card := by
  by_cases hle : s.card ≤ d
  · have heq : smallestUpTo d s = s := by
      ext a; simp only [mem_smallestUpTo_iff, and_iff_left_iff_imp]; intro has
      refine lt_of_lt_of_le (Finset.card_lt_card ?_) hle
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ s)]
      exact ⟨a, has, by simp⟩
    rw [heq, Nat.min_eq_right hle]
  · push Not at hle
    let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
    let emb : Fin d ↪ α := ⟨fun j ↦ (e ⟨j.val, lt_trans j.isLt hle⟩).1, fun j₁ j₂ h ↦ by
      simpa [Fin.ext_iff] using e.injective (Subtype.ext h)⟩
    have hemb : ∀ j : Fin d, emb j = (e ⟨j.val, lt_trans j.isLt hle⟩).1 := fun _ ↦ rfl
    have himg : smallestUpTo d s = Finset.univ.map emb := by
      ext x; simp only [mem_smallestUpTo_iff, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hxs, hlt⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · let m : Fin s.card := e.symm ⟨x, hxs⟩
        have hm_eq : (e m).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxs⟩)
        rw [← hm_eq, card_filter_lt_orderIsoOfFin s m] at hlt
        exact ⟨⟨m.val, hlt⟩, hm_eq⟩
      · rw [← hj, hemb j]; refine ⟨(e ⟨j.val, lt_trans j.isLt hle⟩).2, ?_⟩
        rw [card_filter_lt_orderIsoOfFin s ⟨j.val, lt_trans j.isLt hle⟩]; exact j.isLt
    rw [himg, Finset.card_map, Finset.card_fin, Nat.min_eq_left hle.le]

theorem card_smallestUpTo_le (d : ℕ) {α : Type*} [LinearOrder α] (s : Finset α) :
    (smallestUpTo d s).card ≤ d := by rw [card_smallestUpTo]; exact Nat.min_le_left d s.card

theorem card_smallestUpTo_eq_iff {d : ℕ} {α : Type*} [LinearOrder α] {s : Finset α} :
    (smallestUpTo d s).card = d ↔ d ≤ s.card := by rw [card_smallestUpTo]; omega

/-- Smallest-$d$ truncation on pairs with respect to the lexicographic order. -/
def smallestPairsUpTo (d : ℕ) {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset (α × β)) : Finset (α × β) :=
  (smallestUpTo d (s.map toLex.toEmbedding)).map ofLex.toEmbedding

theorem smallestPairsUpTo_def (d : ℕ) {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset (α × β)) : smallestPairsUpTo d s =
      (smallestUpTo d (s.map toLex.toEmbedding)).map ofLex.toEmbedding := by rfl

theorem smallestPairsUpTo_subset (d : ℕ) {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset (α × β)) : smallestPairsUpTo d s ⊆ s := by
  intro p hp
  simp only [smallestPairsUpTo_def, Finset.mem_map, mem_smallestUpTo_iff,
    Equiv.coe_toEmbedding] at hp
  obtain ⟨_, ⟨⟨_, hp's, rfl⟩, _⟩, rfl⟩ := hp; exact hp's

@[simp, grind =] theorem card_smallestPairsUpTo (d : ℕ) {α β : Type*} [LinearOrder α]
    [LinearOrder β] (s : Finset (α × β)) :
    (smallestPairsUpTo d s).card = min d s.card := by
  rw [smallestPairsUpTo_def, Finset.card_map, card_smallestUpTo, Finset.card_map]

theorem card_smallestPairsUpTo_le (d : ℕ) {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset (α × β)) : (smallestPairsUpTo d s).card ≤ d := by
  rw [card_smallestPairsUpTo]; exact Nat.min_le_left d s.card

theorem card_smallestPairsUpTo_eq_iff {d : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset (α × β)} : (smallestPairsUpTo d s).card = d ↔ d ≤ s.card := by
  rw [card_smallestPairsUpTo]; omega

/-- Coarse partition interval count $m_1(C, d, m) := \lceil C m / \ln(C m / d) \rceil$. -/
def m1Count (C : ℝ) (d m : ℕ) : ℕ := ⌈C * (m : ℝ) / Real.log (C * (m : ℝ) / (d : ℝ))⌉₊

theorem m1Count_def (C : ℝ) (d m : ℕ) :
    m1Count C d m = ⌈C * (m : ℝ) / Real.log (C * (m : ℝ) / (d : ℝ))⌉₊ := by rfl

/-- Fine subinterval count $m_2(C, d, m) := \lceil 4 C m / (m_1 \ln(\ln(C m / d))) \rceil$. -/
def m2Count (C : ℝ) (d m : ℕ) : ℕ :=
  ⌈4 * C * (m : ℝ) / ((m1Count C d m : ℝ) * Real.log (Real.log (C * (m : ℝ) / (d : ℝ))))⌉₊

theorem m2Count_def (C : ℝ) (d m : ℕ) : m2Count C d m =
    ⌈4 * C * (m : ℝ) / ((m1Count C d m : ℝ) * Real.log (Real.log (C * (m : ℝ) / (d : ℝ))))⌉₊ := by
  rfl

/-- Full-sample partition interval count
$m_3(C, d, m) := \lceil 2 C m / \ln(2 C m / d) \rceil$. -/
def m3Count (C : ℝ) (d m : ℕ) : ℕ := ⌈2 * C * (m : ℝ) / Real.log (2 * C * (m : ℝ) / (d : ℝ))⌉₊

theorem m3Count_def (C : ℝ) (d m : ℕ) :
    m3Count C d m = ⌈2 * C * (m : ℝ) / Real.log (2 * C * (m : ℝ) / (d : ℝ))⌉₊ := by rfl

theorem m3Count_eq_m1Count_two_mul (C : ℝ) (d m : ℕ) : m3Count C d m = m1Count C d (2 * m) := by
  rw [m3Count_def, m1Count_def]; congr 1; push_cast; ring_nf

@[simp, grind =] theorem m3Count_eq_m1Count_add_self (C : ℝ) (d m : ℕ) :
    m3Count C d m = m1Count C d (m + m) := by rw [← Nat.two_mul, m3Count_eq_m1Count_two_mul]

/-- The $i$-th equal-length left-open right-closed interval
$(i / K, (i + 1) / K] \subseteq (0, 1]$ in the $K$-part uniform partition of $(0, 1]$. -/
def coarseInterval (K : ℕ) (i : Fin K) : Set UnitInterval01 :=
  subintervalIoc ((i.val : ℝ) / (K : ℝ)) (((i.val : ℝ) + 1) / (K : ℝ))

theorem coarseInterval_def (K : ℕ) (i : Fin K) : coarseInterval K i =
    subintervalIoc ((i.val : ℝ) / (K : ℝ)) (((i.val : ℝ) + 1) / (K : ℝ)) := by rfl

@[simp, grind =] theorem mem_coarseInterval_iff {K : ℕ} {i : Fin K} {x : UnitInterval01} :
    x ∈ coarseInterval K i ↔
      (i.val : ℝ) / (K : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((i.val : ℝ) + 1) / (K : ℝ) := Iff.rfl

instance instDecidableMemCoarseInterval (K : ℕ) (i : Fin K) (x : UnitInterval01) :
    Decidable (x ∈ coarseInterval K i) :=
  Classical.propDecidable _

private lemma coarseInterval_congr {K₁ K₂ : ℕ} (hK : K₁ = K₂) {i₁ : Fin K₁} {i₂ : Fin K₂}
    (hi : i₁.val = i₂.val) : coarseInterval K₁ i₁ = coarseInterval K₂ i₂ := by
  subst hK; congr 1; exact Fin.ext hi

theorem measurableSet_coarseInterval (K : ℕ) (i : Fin K) : MeasurableSet (coarseInterval K i) :=
  measurableSet_subintervalIoc _ _

theorem coarseInterval_endpoints_mem (K : ℕ) (i : Fin K) :
    0 ≤ (i.val : ℝ) / (K : ℝ) ∧ (i.val : ℝ) / (K : ℝ) ≤ ((i.val : ℝ) + 1) / (K : ℝ) ∧
      ((i.val : ℝ) + 1) / (K : ℝ) ≤ 1 := by
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  exact ⟨div_nonneg (Nat.cast_nonneg _) hK.le, div_le_div_of_nonneg_right (by linarith) hK.le,
    (div_le_one hK).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩

@[simp, grind =] theorem uniform01_real_coarseInterval (K : ℕ) (i : Fin K) :
    uniform01.real (coarseInterval K i) = 1 / (K : ℝ) := by
  obtain ⟨h0, h1, h2⟩ := coarseInterval_endpoints_mem K i
  rw [coarseInterval_def, uniform01_real_subintervalIoc h0 h1 h2]; ring

theorem pairwiseDisjoint_coarseInterval (K : ℕ) :
    (Set.univ : Set (Fin K)).PairwiseDisjoint (coarseInterval K) := by
  intro i _ j _ hij
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_subintervalIoc_of_le
      (div_le_div_of_nonneg_right (by exact_mod_cast (hlt : i.val + 1 ≤ j.val)) hK.le)
  · exact (disjoint_subintervalIoc_of_le
      (div_le_div_of_nonneg_right (by exact_mod_cast (hgt : j.val + 1 ≤ i.val)) hK.le)).symm

theorem iUnion_coarseInterval_eq_Ioc {K : ℕ} (hK : 1 ≤ K) :
    (⋃ i : Fin K, coarseInterval K i) = {x : UnitInterval01 | 0 < (x : ℝ)} := by
  have hKpos : 0 < (K : ℝ) := by positivity
  ext x; simp only [mem_iUnion, mem_coarseInterval_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hlt, _⟩ ↦ lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hKpos.le) hlt,
    fun hx0 ↦ ?_⟩
  let c : ℕ := ⌈(x : ℝ) * (K : ℝ)⌉₊
  have hc_pos : 1 ≤ c := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hx0 hKpos))
  have hc_le : c ≤ K := Nat.ceil_le.mpr (by nlinarith [x.2.2])
  refine ⟨⟨c - 1, by omega⟩, (div_lt_iff₀ hKpos).mpr ?_, (le_div_iff₀ hKpos).mpr ?_⟩
  · exact Nat.lt_ceil.mp (by dsimp [c]; omega)
  · have hcast : (((c - 1 : ℕ) : ℝ) + 1) = (c : ℝ) := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]; ring
    rw [hcast]; exact Nat.le_ceil _

/-- The $(i, j)$-th fine subinterval
$((i m_2 + j) / (m_1 m_2), (i m_2 + j + 1) / (m_1 m_2)] \subseteq I_i(m)$. -/
def fineSubinterval (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) : Set UnitInterval01 :=
  subintervalIoc (((p.1.val * m₂ + p.2.val : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ))
    (((p.1.val * m₂ + p.2.val + 1 : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ))

theorem fineSubinterval_def (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) : fineSubinterval m₁ m₂ p =
    subintervalIoc (((p.1.val * m₂ + p.2.val : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ))
      (((p.1.val * m₂ + p.2.val + 1 : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ)) := by rfl

@[simp, grind =] theorem mem_fineSubinterval_iff {m₁ m₂ : ℕ} {p : Fin m₁ × Fin m₂}
    {x : UnitInterval01} : x ∈ fineSubinterval m₁ m₂ p ↔
      ((p.1.val * m₂ + p.2.val : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) < (x : ℝ) ∧
        (x : ℝ) ≤ ((p.1.val * m₂ + p.2.val + 1 : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) := Iff.rfl

instance instDecidableMemFineSubinterval (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) (x : UnitInterval01) :
    Decidable (x ∈ fineSubinterval m₁ m₂ p) :=
  Classical.propDecidable _

theorem measurableSet_fineSubinterval (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    MeasurableSet (fineSubinterval m₁ m₂ p) := measurableSet_subintervalIoc _ _

private lemma fineSubinterval_index_le (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    p.1.val * m₂ + p.2.val + 1 ≤ (p.1.val + 1) * m₂ :=
  calc p.1.val * m₂ + p.2.val + 1
      ≤ p.1.val * m₂ + m₂ := Nat.add_le_add_left p.2.isLt _
    _ = (p.1.val + 1) * m₂ := (Nat.succ_mul p.1.val m₂).symm

theorem fineSubinterval_endpoints_mem (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    0 ≤ ((p.1.val * m₂ + p.2.val : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) ∧
      ((p.1.val * m₂ + p.2.val : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) ≤
        ((p.1.val * m₂ + p.2.val + 1 : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) ∧
      ((p.1.val * m₂ + p.2.val + 1 : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) ≤ 1 := by
  have hm₁ : 0 < m₁ := Nat.pos_of_ne_zero (Fin.pos p.1).ne'
  have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero (Fin.pos p.2).ne'
  have hprod : 0 < ((m₁ * m₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm₁ hm₂)
  have hbound : p.1.val * m₂ + p.2.val + 1 ≤ m₁ * m₂ :=
    le_trans (fineSubinterval_index_le m₁ m₂ p) (Nat.mul_le_mul_right m₂ p.1.isLt)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hprod.le,
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hprod.le,
    (div_le_one hprod).mpr (by exact_mod_cast hbound)⟩

@[simp, grind =] theorem uniform01_real_fineSubinterval (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    uniform01.real (fineSubinterval m₁ m₂ p) = 1 / ((m₁ : ℝ) * (m₂ : ℝ)) := by
  obtain ⟨h0, h1, h2⟩ := fineSubinterval_endpoints_mem m₁ m₂ p
  rw [fineSubinterval_def, uniform01_real_subintervalIoc h0 h1 h2]; push_cast; ring

theorem pairwiseDisjoint_fineSubinterval (m₁ m₂ : ℕ) :
    (Set.univ : Set (Fin m₁ × Fin m₂)).PairwiseDisjoint (fineSubinterval m₁ m₂) := by
  intro p _ q _ hpq
  have hm₁ : 0 < m₁ := Nat.pos_of_ne_zero (Fin.pos p.1).ne'
  have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero (Fin.pos p.2).ne'
  have hprod : 0 < ((m₁ * m₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm₁ hm₂)
  have hidx_ne : p.1.val * m₂ + p.2.val ≠ q.1.val * m₂ + q.2.val := fun heq ↦ by
    have hdiv : (p.1.val * m₂ + p.2.val) / m₂ = (q.1.val * m₂ + q.2.val) / m₂ :=
      congrArg (· / m₂) heq
    rw [Nat.mul_comm p.1.val m₂, Nat.mul_comm q.1.val m₂, Nat.mul_add_div hm₂,
      Nat.div_eq_of_lt p.2.isLt, add_zero, Nat.mul_add_div hm₂, Nat.div_eq_of_lt q.2.isLt,
      add_zero] at hdiv
    rw [hdiv] at heq
    exact hpq (Prod.ext (Fin.ext hdiv) (Fin.ext (Nat.add_left_cancel heq)))
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · exact disjoint_subintervalIoc_of_le (div_le_div_of_nonneg_right
      (by exact_mod_cast (hlt : p.1.val * m₂ + p.2.val + 1 ≤ q.1.val * m₂ + q.2.val)) hprod.le)
  · exact (disjoint_subintervalIoc_of_le (div_le_div_of_nonneg_right
      (by exact_mod_cast (hgt : q.1.val * m₂ + q.2.val + 1 ≤ p.1.val * m₂ + p.2.val))
      hprod.le)).symm

theorem fineSubinterval_subset_coarseInterval (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    fineSubinterval m₁ m₂ p ⊆ coarseInterval m₁ p.1 := by
  intro x hx
  have hm₁ : 0 < (m₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos p.1).ne')
  have hm₂ : 0 < (m₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos p.2).ne')
  rw [mem_fineSubinterval_iff] at hx; rw [mem_coarseInterval_iff]
  have hleft : (p.1.val : ℝ) / (m₁ : ℝ) ≤
      ((p.1.val * m₂ + p.2.val : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) := by
    have heq : (p.1.val : ℝ) / (m₁ : ℝ) = ((p.1.val * m₂ : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) := by
      push_cast; field_simp [hm₁.ne', hm₂.ne']
    rw [heq]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _)
      (by positivity)
  have hright : ((p.1.val * m₂ + p.2.val + 1 : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) ≤
      ((p.1.val : ℝ) + 1) / (m₁ : ℝ) := by
    have heq : ((p.1.val : ℝ) + 1) / (m₁ : ℝ) =
        (((p.1.val + 1) * m₂ : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) := by
      push_cast; field_simp [hm₁.ne', hm₂.ne']
    rw [heq]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast fineSubinterval_index_le m₁ m₂ p
  exact ⟨lt_of_le_of_lt hleft hx.1, le_trans hx.2 hright⟩

theorem iUnion_fineSubinterval_eq_coarseInterval {m₁ m₂ : ℕ} (hm₂ : 1 ≤ m₂) (i : Fin m₁) :
    (⋃ j : Fin m₂, fineSubinterval m₁ m₂ (i, j)) = coarseInterval m₁ i := by
  have hm₁pos : 0 < (m₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hm₂pos : 0 < (m₂ : ℝ) := by positivity
  have hprod : 0 < ((m₁ * m₂ : ℕ) : ℝ) := by push_cast; exact mul_pos hm₁pos hm₂pos
  ext x; simp only [mem_iUnion]
  refine ⟨fun ⟨j, hj⟩ ↦ fineSubinterval_subset_coarseInterval m₁ m₂ (i, j) hj, fun hx ↦ ?_⟩
  rw [mem_coarseInterval_iff] at hx
  let y : ℝ := (x : ℝ) * ((m₁ * m₂ : ℕ) : ℝ) - ((i.val * m₂ : ℕ) : ℝ)
  have hy_pos : 0 < y := by
    dsimp [y]; have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ hm₁pos).mp hx.1) hm₂pos
    push_cast; linarith
  have hy_le : y ≤ (m₂ : ℝ) := by
    dsimp [y]; have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hm₁pos).mp hx.2) hm₂pos.le
    push_cast; linarith
  let c : ℕ := ⌈y⌉₊
  have hc_pos : 1 ≤ c := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hy_pos)
  have hc_le : c ≤ m₂ := Nat.ceil_le.mpr hy_le
  refine ⟨⟨c - 1, by omega⟩, mem_fineSubinterval_iff.mpr
    ⟨(div_lt_iff₀ hprod).mpr ?_, (le_div_iff₀ hprod).mpr ?_⟩⟩
  · have hlt : ((c - 1 : ℕ) : ℝ) < y := Nat.lt_ceil.mp (show c - 1 < ⌈y⌉₊ by omega)
    dsimp [y] at hlt; push_cast at hlt ⊢; linarith
  · have hle : y ≤ (c : ℝ) := Nat.le_ceil y
    have hcast : (((c - 1 : ℕ) : ℝ) + 1) = (c : ℝ) := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]; ring
    dsimp [y] at hle; push_cast at hle ⊢; linarith

/-- Coarse intervals $I_i(m)$ containing no points from $\{S_r : r < \lfloor m / 2 \rfloor\}$. -/
def emptyCoarseFirstHalf (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    Finset (Fin (m1Count C d m)) :=
  Finset.univ.filter fun i ↦ ∀ r : Fin m, r.val < m / 2 → S r ∉ coarseInterval (m1Count C d m) i

theorem emptyCoarseFirstHalf_def (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    emptyCoarseFirstHalf C d S = Finset.univ.filter fun i ↦
      ∀ r : Fin m, r.val < m / 2 → S r ∉ coarseInterval (m1Count C d m) i := by rfl

@[simp, grind =] theorem mem_emptyCoarseFirstHalf_iff {C : ℝ} {d m : ℕ}
    {S : Fin m → UnitInterval01} {i : Fin (m1Count C d m)} :
    i ∈ emptyCoarseFirstHalf C d S ↔
      ∀ r : Fin m, r.val < m / 2 → S r ∉ coarseInterval (m1Count C d m) i := by
  rw [emptyCoarseFirstHalf_def, Finset.mem_filter]; simp

/-- Smallest-$d$ empty coarse intervals
$\{i' : \tilde{I}_{i'}(S) = \emptyset\}_{\lfloor d \rfloor}$ from the first half of $S$. -/
def L1CoarseSet (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    Finset (Fin (m1Count C d m)) :=
  smallestUpTo d (emptyCoarseFirstHalf C d S)

theorem L1CoarseSet_def (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    L1CoarseSet C d S = smallestUpTo d (emptyCoarseFirstHalf C d S) := by rfl

/-- Fine subintervals $I_{(i, j)}(m)$ with $i \in \mathrm{L1CoarseSet}(C, d, S)$ containing no
points from $\{S_r : \lfloor m / 2 \rfloor \le r\}$. -/
def emptyFineSecondHalf (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    Finset (Fin (m1Count C d m) × Fin (m2Count C d m)) :=
  Finset.univ.filter fun p ↦ p.1 ∈ L1CoarseSet C d S ∧
    ∀ r : Fin m, m / 2 ≤ r.val → S r ∉ fineSubinterval (m1Count C d m) (m2Count C d m) p

theorem emptyFineSecondHalf_def (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    emptyFineSecondHalf C d S = Finset.univ.filter fun p ↦ p.1 ∈ L1CoarseSet C d S ∧
      ∀ r : Fin m, m / 2 ≤ r.val → S r ∉ fineSubinterval (m1Count C d m) (m2Count C d m) p := by
  rfl

@[simp, grind =] theorem mem_emptyFineSecondHalf_iff {C : ℝ} {d m : ℕ}
    {S : Fin m → UnitInterval01} {p : Fin (m1Count C d m) × Fin (m2Count C d m)} :
    p ∈ emptyFineSecondHalf C d S ↔ p.1 ∈ L1CoarseSet C d S ∧
      ∀ r : Fin m, m / 2 ≤ r.val → S r ∉ fineSubinterval (m1Count C d m) (m2Count C d m) p := by
  rw [emptyFineSecondHalf_def, Finset.mem_filter]; simp

/-- Selected fine subinterval index set $L_1(S)$. -/
def L1Set (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    Finset (Fin (m1Count C d m) × Fin (m2Count C d m)) :=
  smallestPairsUpTo d (emptyFineSecondHalf C d S)

theorem L1Set_def (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    L1Set C d S = smallestPairsUpTo d (emptyFineSecondHalf C d S) := by rfl

theorem card_L1Set_le (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    (L1Set C d S).card ≤ d := card_smallestPairsUpTo_le d _

theorem card_L1Set_eq_iff {C : ℝ} {d m : ℕ} {S : Fin m → UnitInterval01} :
    (L1Set C d S).card = d ↔ d ≤ (emptyFineSecondHalf C d S).card := card_smallestPairsUpTo_eq_iff

/-- Partition intervals $J_k(m)$ containing no points from the full sample $S$. -/
def emptyJFullSample (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    Finset (Fin (m3Count C d m)) :=
  Finset.univ.filter fun k ↦ ∀ r : Fin m, S r ∉ coarseInterval (m3Count C d m) k

theorem emptyJFullSample_def (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    emptyJFullSample C d S =
      Finset.univ.filter fun k ↦ ∀ r : Fin m, S r ∉ coarseInterval (m3Count C d m) k := by rfl

@[simp, grind =] theorem mem_emptyJFullSample_iff {C : ℝ} {d m : ℕ}
    {S : Fin m → UnitInterval01} {k : Fin (m3Count C d m)} :
    k ∈ emptyJFullSample C d S ↔ ∀ r : Fin m, S r ∉ coarseInterval (m3Count C d m) k := by
  rw [emptyJFullSample_def, Finset.mem_filter]; simp

/-- Selected full-sample empty interval index set $L_2(S)$. -/
def L2Set (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) : Finset (Fin (m3Count C d m)) :=
  smallestUpTo d (emptyJFullSample C d S)

theorem L2Set_def (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    L2Set C d S = smallestUpTo d (emptyJFullSample C d S) := by rfl

theorem card_L2Set_le (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    (L2Set C d S).card ≤ d := card_smallestUpTo_le d _

theorem card_L2Set_eq_iff {C : ℝ} {d m : ℕ} {S : Fin m → UnitInterval01} :
    (L2Set C d S).card = d ↔ d ≤ (emptyJFullSample C d S).card := card_smallestUpTo_eq_iff

/-- Selected interval union $I_S := (\bigcup_{(i, j) \in L_1(S)} I_{(i, j)}(m)) \cup
(\bigcup_{k \in L_2(S)} J_k(m))$ used on all-zero labelled samples. -/
def badIntervalSet (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) : Set UnitInterval01 :=
  (⋃ p ∈ L1Set C d S, fineSubinterval (m1Count C d m) (m2Count C d m) p) ∪
    (⋃ k ∈ L2Set C d S, coarseInterval (m3Count C d m) k)

theorem badIntervalSet_def (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01) :
    badIntervalSet C d S =
      (⋃ p ∈ L1Set C d S, fineSubinterval (m1Count C d m) (m2Count C d m) p) ∪
        (⋃ k ∈ L2Set C d S, coarseInterval (m3Count C d m) k) := by rfl

instance instDecidableMemBadIntervalSet (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01)
    (x : UnitInterval01) : Decidable (x ∈ badIntervalSet C d S) :=
  Classical.propDecidable _

theorem sample_notMem_badIntervalSet (C : ℝ) (d : ℕ) {m : ℕ} (S : Fin m → UnitInterval01)
    (r : Fin m) : S r ∉ badIntervalSet C d S := by
  rw [badIntervalSet_def, mem_union, not_or]; refine ⟨?_, ?_⟩
  · simp only [mem_iUnion, not_exists]; intro p hp hmem
    have hp_empty := (mem_emptyFineSecondHalf_iff.mp (smallestPairsUpTo_subset d _ hp))
    by_cases hr : r.val < m / 2
    · exact (mem_emptyCoarseFirstHalf_iff.mp (smallestUpTo_subset d _ hp_empty.1)) r hr
        (fineSubinterval_subset_coarseInterval _ _ p hmem)
    · exact hp_empty.2 r (Nat.le_of_not_lt hr) hmem
  · simp only [mem_iUnion, not_exists]; intro k hk hmem
    exact (mem_emptyJFullSample_iff.mp (smallestUpTo_subset d _ hk)) r hmem

theorem decide_badIntervalSet_mem_unionOfIocClass (C : ℝ) (d : ℕ) {m : ℕ}
    (S : Fin m → UnitInterval01) :
    (fun x : UnitInterval01 ↦ decide (x ∈ badIntervalSet C d S)) ∈ unionOfIocClass d := by
  classical
  let m₁ := m1Count C d m; let m₂ := m2Count C d m; let m₃ := m3Count C d m
  let s : Finset ((Fin m₁ × Fin m₂) ⊕ Fin m₃) :=
    (L1Set C d S).map Function.Embedding.inl ∪ (L2Set C d S).map Function.Embedding.inr
  have hs : s.card ≤ 2 * d :=
    calc s.card ≤ ((L1Set C d S).map Function.Embedding.inl).card +
          ((L2Set C d S).map Function.Embedding.inr).card := Finset.card_union_le _ _
      _ = (L1Set C d S).card + (L2Set C d S).card := by simp
      _ ≤ d + d := Nat.add_le_add (card_L1Set_le C d S) (card_L2Set_le C d S)
      _ = 2 * d := (Nat.two_mul d).symm
  let a : ((Fin m₁ × Fin m₂) ⊕ Fin m₃) → ℝ := fun
    | Sum.inl p => ((p.1.val * m₂ + p.2.val : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ)
    | Sum.inr k => (k.val : ℝ) / (m₃ : ℝ)
  let b : ((Fin m₁ × Fin m₂) ⊕ Fin m₃) → ℝ := fun
    | Sum.inl p => ((p.1.val * m₂ + p.2.val + 1 : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ)
    | Sum.inr k => ((k.val : ℝ) + 1) / (m₃ : ℝ)
  have hab : ∀ idx ∈ s, 0 ≤ a idx ∧ b idx ≤ 1 := fun idx _ ↦ by
    cases idx with
    | inl p => exact ⟨(fineSubinterval_endpoints_mem m₁ m₂ p).1,
        (fineSubinterval_endpoints_mem m₁ m₂ p).2.2⟩
    | inr k => exact ⟨(coarseInterval_endpoints_mem m₃ k).1,
        (coarseInterval_endpoints_mem m₃ k).2.2⟩
  convert mem_unionOfIocClass_of_finset s hs a b hab using 1
  ext x; simp only [s, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply, badIntervalSet_def, mem_union, mem_iUnion, decide_eq_decide]
  constructor
  · rintro (⟨p, hp, hxp⟩ | ⟨k, hk, hxk⟩)
    · exact ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, hxp⟩
    · exact ⟨Sum.inr k, Or.inr ⟨k, hk, rfl⟩, hxk⟩
  · rintro ⟨idx, hidx, hx⟩
    cases idx with
    | inl p =>
      rcases hidx with ⟨p', hp', heq⟩ | ⟨_, _, heq⟩
      · cases heq; exact Or.inl ⟨p, hp', hx⟩
      · cases heq
    | inr k =>
      rcases hidx with ⟨_, _, heq⟩ | ⟨k', hk', heq⟩
      · cases heq
      · cases heq; exact Or.inr ⟨k, hk', hx⟩

/-- Alignment of `L1CoarseSet` on `appendSample S₁ S₂` with `L2Set C d S₁`. -/
theorem L1CoarseSet_appendSample_eq_map_L2Set (C : ℝ) (d : ℕ) {m : ℕ}
    (S₁ S₂ : Fin m → UnitInterval01) :
    L1CoarseSet C d (appendSample S₁ S₂) =
      (L2Set C d S₁).map (Fin.castOrderIso (m3Count_eq_m1Count_add_self C d m)).toEmbedding := by
  let e := Fin.castOrderIso (m3Count_eq_m1Count_add_self C d m)
  rw [L1CoarseSet_def, L2Set_def, map_smallestUpTo_orderIso]
  congr 1; ext i
  simp only [mem_emptyCoarseFirstHalf_iff, Finset.mem_map, mem_emptyJFullSample_iff]
  have hhalf : (m + m) / 2 = m := by omega
  constructor
  · intro hi; refine ⟨e.symm i, fun r ↦ ?_, e.apply_symm_apply i⟩
    rw [coarseInterval_congr (m3Count_eq_m1Count_add_self C d m) (i₂ := i) rfl]
    have happ := hi (Fin.castAdd m r) (by simp [hhalf])
    rwa [appendSample_castAdd] at happ
  · rintro ⟨k, hk, rfl⟩ r hr
    rw [hhalf] at hr; rw [appendSample_apply_lt S₁ S₂ r hr]
    rw [coarseInterval_congr (m3Count_eq_m1Count_add_self C d m).symm (i₂ := k) rfl]
    exact hk ⟨r.val, hr⟩

@[simp, grind =] theorem card_L1CoarseSet_appendSample (C : ℝ) (d : ℕ) {m : ℕ}
    (S₁ S₂ : Fin m → UnitInterval01) :
    (L1CoarseSet C d (appendSample S₁ S₂)).card = (L2Set C d S₁).card := by
  rw [L1CoarseSet_appendSample_eq_map_L2Set, Finset.card_map]

theorem mem_emptyFineSecondHalf_appendSample_iff (C : ℝ) (d : ℕ) {m : ℕ}
    (S₁ S₂ : Fin m → UnitInterval01)
    {p : Fin (m1Count C d (m + m)) × Fin (m2Count C d (m + m))} :
    p ∈ emptyFineSecondHalf C d (appendSample S₁ S₂) ↔
      p.1 ∈ L1CoarseSet C d (appendSample S₁ S₂) ∧
        ∀ r : Fin m,
          S₂ r ∉ fineSubinterval (m1Count C d (m + m)) (m2Count C d (m + m)) p := by
  rw [mem_emptyFineSecondHalf_iff]
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  refine and_congr_right fun _ ↦ ⟨fun h r ↦ ?_, fun h r hr ↦ ?_⟩
  · have happ := h (Fin.natAdd m r) (by simp)
    rwa [appendSample_natAdd] at happ
  · rw [appendSample_apply_ge S₁ S₂ r hr]; exact h ⟨r.val - m, by omega⟩

private lemma measurableSet_of_finset_mem {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    (F : Ω → Finset α) (hF : ∀ a : α, MeasurableSet {ω | a ∈ F ω})
    (P : Finset α → Prop) : MeasurableSet {ω | P (F ω)} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have heq : {ω | P (F ω)} =
      ⋃ t : {t : Finset α // P t}, ⋂ a : α,
        if a ∈ t.1 then {ω | a ∈ F ω} else {ω | a ∉ F ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_iInter]
    refine ⟨fun hP ↦ ⟨⟨F ω, hP⟩, fun a ↦ by split_ifs with ha <;> exact ha⟩, ?_⟩
    rintro ⟨⟨t, hPt⟩, hmem⟩
    have hFt : F ω = t := by
      ext a; specialize hmem a
      by_cases ha : a ∈ t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h] at hmem; exact ⟨fun _ ↦ ha, fun _ ↦ hmem⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha] at hmem; exact ⟨fun h ↦ absurd h hmem,
          fun h ↦ absurd h ha⟩
    rwa [hFt]
  rw [heq]
  refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iInter fun a ↦ ?_
  split_ifs
  · exact hF a
  · exact (hF a).compl

theorem measurableSet_mem_L1CoarseSet (C : ℝ) (d m : ℕ) (i : Fin (m1Count C d m)) :
    MeasurableSet {S : Fin m → UnitInterval01 | i ∈ L1CoarseSet C d S} := by
  refine measurableSet_of_finset_mem (emptyCoarseFirstHalf C d) (fun i' ↦ ?_)
    (fun s ↦ i ∈ smallestUpTo d s)
  have heq : {S : Fin m → UnitInterval01 | i' ∈ emptyCoarseFirstHalf C d S} =
      ⋂ r ∈ (Finset.univ : Finset (Fin m)).filter (fun r ↦ r.val < m / 2),
        (fun S : Fin m → UnitInterval01 ↦ S r) ⁻¹' (coarseInterval (m1Count C d m) i')ᶜ := by
    ext S; simp [mem_emptyCoarseFirstHalf_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun r _ ↦
    (measurable_pi_apply r) (measurableSet_coarseInterval _ i').compl

theorem measurableSet_mem_L1Set (C : ℝ) (d m : ℕ)
    (p : Fin (m1Count C d m) × Fin (m2Count C d m)) :
    MeasurableSet {S : Fin m → UnitInterval01 | p ∈ L1Set C d S} := by
  refine measurableSet_of_finset_mem (emptyFineSecondHalf C d) (fun q ↦ ?_)
    (fun s ↦ p ∈ smallestPairsUpTo d s)
  have heq : {S : Fin m → UnitInterval01 | q ∈ emptyFineSecondHalf C d S} =
      {S | q.1 ∈ L1CoarseSet C d S} ∩
        ⋂ r ∈ (Finset.univ : Finset (Fin m)).filter (fun r ↦ m / 2 ≤ r.val),
          (fun S : Fin m → UnitInterval01 ↦ S r) ⁻¹'
            (fineSubinterval (m1Count C d m) (m2Count C d m) q)ᶜ := by
    ext S; simp [mem_emptyFineSecondHalf_iff]
  rw [heq]
  exact (measurableSet_mem_L1CoarseSet C d m q.1).inter
    (Finset.measurableSet_biInter _ fun r _ ↦
      (measurable_pi_apply r) (measurableSet_fineSubinterval _ _ q).compl)

theorem measurableSet_mem_L2Set (C : ℝ) (d m : ℕ) (k : Fin (m3Count C d m)) :
    MeasurableSet {S : Fin m → UnitInterval01 | k ∈ L2Set C d S} := by
  refine measurableSet_of_finset_mem (emptyJFullSample C d) (fun k' ↦ ?_)
    (fun s ↦ k ∈ smallestUpTo d s)
  have heq : {S : Fin m → UnitInterval01 | k' ∈ emptyJFullSample C d S} =
      ⋂ r : Fin m,
        (fun S : Fin m → UnitInterval01 ↦ S r) ⁻¹' (coarseInterval (m3Count C d m) k')ᶜ := by
    ext S; simp [mem_emptyJFullSample_iff]
  rw [heq]; exact MeasurableSet.iInter fun r ↦
    (measurable_pi_apply r) (measurableSet_coarseInterval _ k').compl

theorem measurable_card_L1Set (C : ℝ) (d m : ℕ) :
    Measurable (fun S : Fin m → UnitInterval01 ↦ (L1Set C d S).card) :=
  measurable_to_countable fun S ↦
    measurableSet_of_finset_mem (L1Set C d) (measurableSet_mem_L1Set C d m)
      (fun s ↦ s.card = (L1Set C d S).card)

theorem measurable_card_L2Set (C : ℝ) (d m : ℕ) :
    Measurable (fun S : Fin m → UnitInterval01 ↦ (L2Set C d S).card) :=
  measurable_to_countable fun S ↦
    measurableSet_of_finset_mem (L2Set C d) (measurableSet_mem_L2Set C d m)
      (fun s ↦ s.card = (L2Set C d S).card)

/-! ### 4. Borel-Measurable Adversarial ERM and Deterministic Majority-of-Three Lower Bound -/

private def samplePosPts (Z : List (UnitInterval01 × Bool)) : Finset UnitInterval01 :=
  ((Z.filter Prod.snd).map Prod.fst).toFinset

private def sampleNegPts (Z : List (UnitInterval01 × Bool)) : Finset UnitInterval01 :=
  ((Z.filter fun q ↦ !q.2).map Prod.fst).toFinset

private def leftNegMax (Z : List (UnitInterval01 × Bool)) (u : UnitInterval01) : ℝ :=
  (insert (0 : ℝ) (((sampleNegPts Z).filter (· < u)).image Subtype.val)).sup'
    (Finset.insert_nonempty _ _) id

/-- Constructive sample-consistent union of left-anchored subintervals $(a_u, u]$ covering all
positively labelled points $u$ in a sample $Z$ while avoiding negatively labelled points. -/
def posAnchorHypothesis (Z : List (UnitInterval01 × Bool)) (x : UnitInterval01) : Bool :=
  decide (∃ u ∈ samplePosPts Z, x ∈ subintervalIoc (leftNegMax Z u) (u : ℝ))

private lemma mem_samplePosPts_labelledSample {f_star : UnitInterval01 → Bool} {m : ℕ}
    {S : Fin m → UnitInterval01} {u : UnitInterval01} :
    u ∈ samplePosPts (labelledSample f_star S) ↔ ∃ r : Fin m, S r = u ∧ f_star u = true := by
  simp only [samplePosPts, List.mem_toFinset, List.mem_map, List.mem_filter,
    mem_labelledSample_iff, Prod.exists]
  constructor
  · rintro ⟨_, b, ⟨⟨r, hr⟩, hb⟩, rfl⟩
    cases hr; exact ⟨r, rfl, hb⟩
  · rintro ⟨r, rfl, hfu⟩
    exact ⟨S r, true, ⟨⟨r, by simp [hfu]⟩, rfl⟩, rfl⟩

private lemma mem_sampleNegPts_labelledSample {f_star : UnitInterval01 → Bool} {m : ℕ}
    {S : Fin m → UnitInterval01} {y : UnitInterval01} :
    y ∈ sampleNegPts (labelledSample f_star S) ↔ ∃ r : Fin m, S r = y ∧ f_star y = false := by
  simp only [sampleNegPts, List.mem_toFinset, List.mem_map, List.mem_filter, Bool.not_eq_true',
    mem_labelledSample_iff, Prod.exists]
  constructor
  · rintro ⟨_, b, ⟨⟨r, hr⟩, hb⟩, rfl⟩
    cases hr; exact ⟨r, rfl, hb⟩
  · rintro ⟨r, rfl, hfy⟩
    exact ⟨S r, false, ⟨⟨r, by simp [hfy]⟩, rfl⟩, rfl⟩

private lemma leftNegMax_le_of_subset (Z : List (UnitInterval01 × Bool)) {u₁ u₂ : UnitInterval01}
    (hsub : (sampleNegPts Z).filter (· < u₁) ⊆ (sampleNegPts Z).filter (· < u₂)) :
    leftNegMax Z u₁ ≤ leftNegMax Z u₂ := by
  unfold leftNegMax
  exact Finset.sup'_mono id
    (Finset.insert_subset_insert 0 (Finset.image_subset_image hsub))
    (Finset.insert_nonempty _ _)

private lemma posAnchorHypothesis_consistent_and_mem {d : ℕ} {f_star : UnitInterval01 → Bool}
    (hf : f_star ∈ unionOfIocClass d) {m : ℕ} (S : Fin m → UnitInterval01) :
    posAnchorHypothesis (labelledSample f_star S) ∈
      consistentSubclass (unionOfIocClass d) f_star S := by
  let Z := labelledSample f_star S
  have ⟨α, β, _, hf_eq⟩ := hf
  let posIn (k : Fin (2 * d)) : Finset UnitInterval01 :=
    (samplePosPts Z).filter fun u ↦ (u : ℝ) ∈ Set.Ioc (α k) (β k)
  have hsame_anc : ∀ (k : Fin (2 * d)) {u₁ u₂ : UnitInterval01},
      u₁ ∈ posIn k → u₂ ∈ posIn k → leftNegMax Z u₁ = leftNegMax Z u₂ := by
    intro k u₁ u₂ hu₁ hu₂
    have hle_anc : ∀ {v₁ v₂ : UnitInterval01},
        v₁ ∈ posIn k → v₂ ∈ posIn k → v₁ ≤ v₂ → leftNegMax Z v₂ ≤ leftNegMax Z v₁ := by
      intro v₁ v₂ hv₁ hv₂ _
      refine leftNegMax_le_of_subset Z fun y hy ↦ ?_
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      by_contra hnot
      have hv1_le_y : (v₁ : ℝ) ≤ (y : ℝ) := not_lt.mp hnot
      have hv1_in := (Finset.mem_filter.mp hv₁).2
      have hv2_in := (Finset.mem_filter.mp hv₂).2
      have hy_in : (y : ℝ) ∈ Set.Ioc (α k) (β k) :=
        ⟨lt_of_lt_of_le hv1_in.1 hv1_le_y,
          le_trans (show (y : ℝ) < (v₂ : ℝ) from hy.2).le hv2_in.2⟩
      obtain ⟨_, _, hfalse⟩ := mem_sampleNegPts_labelledSample.mp hy.1
      have hfy := congrFun hf_eq y
      rw [hfalse, decide_eq_true ⟨k, hy_in⟩] at hfy
      exact Bool.noConfusion hfy
    rcases le_total u₁ u₂ with h12 | h21
    · refine le_antisymm ?_ (hle_anc hu₁ hu₂ h12)
      refine leftNegMax_le_of_subset Z fun y hy ↦ ?_
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, lt_of_lt_of_le hy.2 h12⟩
    · refine le_antisymm (hle_anc hu₂ hu₁ h21) ?_
      refine leftNegMax_le_of_subset Z fun y hy ↦ ?_
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, lt_of_lt_of_le hy.2 h21⟩
  let a' (k : Fin (2 * d)) : ℝ :=
    if hk : (posIn k).Nonempty then leftNegMax Z ((posIn k).max' hk) else 0
  let b' (k : Fin (2 * d)) : ℝ :=
    if hk : (posIn k).Nonempty then (((posIn k).max' hk : UnitInterval01) : ℝ) else 0
  have hab' : ∀ k : Fin (2 * d), 0 ≤ a' k ∧ b' k ≤ 1 := fun k ↦ by
    dsimp only [a', b']; split_ifs with hk
    · exact ⟨by unfold leftNegMax; exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _),
        ((posIn k).max' hk).2.2⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  have hmem_class : posAnchorHypothesis Z ∈ unionOfIocClass d := by
    refine ⟨a', b', hab', ?_⟩
    ext x; simp only [posAnchorHypothesis, decide_eq_decide, mem_subintervalIoc_iff]
    constructor
    · rintro ⟨u, hu_pos, hu_lt, hx_le⟩
      obtain ⟨_, _, htrue⟩ := mem_samplePosPts_labelledSample.mp hu_pos
      have hfu := congrFun hf_eq u; rw [htrue] at hfu
      obtain ⟨k, hku⟩ := of_decide_eq_true hfu.symm
      have hu_in : u ∈ posIn k := Finset.mem_filter.mpr ⟨hu_pos, hku⟩
      have hk_ne : (posIn k).Nonempty := ⟨u, hu_in⟩
      refine ⟨k, ?_⟩
      dsimp only [a', b']; split_ifs
      rw [← hsame_anc k hu_in (Finset.max'_mem (posIn k) hk_ne)]
      exact ⟨hu_lt, le_trans hx_le (Finset.le_max' (posIn k) u hu_in)⟩
    · rintro ⟨k, hxk⟩
      dsimp only [a', b'] at hxk; split_ifs at hxk with hk
      · have hmax_in := Finset.max'_mem (posIn k) hk
        exact ⟨(posIn k).max' hk, (Finset.mem_filter.mp hmax_in).1, hxk.1, hxk.2⟩
      · simp at hxk
  rw [mem_consistentSubclass_iff]
  refine ⟨hmem_class, fun r ↦ ?_⟩
  cases hfr : f_star (S r)
  · simp only [posAnchorHypothesis, decide_eq_false_iff_not, not_exists, mem_subintervalIoc_iff]
    rintro u ⟨hu_pos, ha_lt, hr_le⟩
    have hr_ne_u : S r ≠ u := fun heq ↦ by
      obtain ⟨_, _, htrue⟩ := mem_samplePosPts_labelledSample.mp hu_pos
      rw [← heq, hfr] at htrue; exact Bool.noConfusion htrue
    have hr_lt_u : S r < u := lt_of_le_of_ne hr_le hr_ne_u
    have hr_neg : S r ∈ sampleNegPts Z := mem_sampleNegPts_labelledSample.mpr ⟨r, rfl, hfr⟩
    have hr_le_anc : (S r : ℝ) ≤ leftNegMax Z u := by
      unfold leftNegMax
      exact Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨S r, Finset.mem_filter.mpr ⟨hr_neg, hr_lt_u⟩, rfl⟩))
    linarith
  · simp only [posAnchorHypothesis, decide_eq_true_eq, mem_subintervalIoc_iff]
    have hr_pos : S r ∈ samplePosPts Z := mem_samplePosPts_labelledSample.mpr ⟨r, rfl, hfr⟩
    refine ⟨S r, hr_pos, ?_, le_refl _⟩
    have hr_gt0 : 0 < (S r : ℝ) := lt_of_le_of_ne (S r).2.1 fun h0 ↦ by
      have hfalse := apply_eq_false_of_coe_eq_zero hf h0.symm
      rw [hfr] at hfalse; exact Bool.noConfusion hfalse
    obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_sup'
      (Finset.insert_nonempty (0 : ℝ)
        (((sampleNegPts Z).filter (· < S r)).image Subtype.val)) id
    have hw_val : leftNegMax Z (S r) = w := hw_eq
    rw [hw_val]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hw_mem
    rcases hw_mem with rfl | ⟨y, ⟨_, hy_lt⟩, rfl⟩
    · exact hr_gt0
    · exact hy_lt

private lemma measurable_finset_sup_real {Ω α : Type*} [MeasurableSpace Ω]
    (s : Finset α) (hs : s.Nonempty) (F : α → Ω → ℝ) (hF : ∀ a ∈ s, Measurable (F a)) :
    Measurable fun ω ↦ s.sup' hs (fun a ↦ F a ω) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.insert_empty, Finset.sup'_singleton]
      exact hF a (Finset.mem_singleton_self a)
    · have heq : (fun ω ↦ (insert a t).sup' hs (fun b ↦ F b ω)) =
          fun ω ↦ max (F a ω) (t.sup' hne (fun b ↦ F b ω)) := by
        ext ω; rw [Finset.sup'_insert hne]
      rw [heq]
      exact (hF a (Finset.mem_insert_self a t)).sup
        (ih hne fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private lemma measurable_posAnchorHypothesis_prod {d : ℕ} {f_star : UnitInterval01 → Bool}
    (hf : f_star ∈ unionOfIocClass d) (m : ℕ) :
    Measurable fun p : (Fin m → UnitInterval01) × UnitInterval01 ↦
      posAnchorHypothesis (labelledSample f_star p.1) p.2 := by
  have hf_meas : Measurable f_star := measurable_of_mem_unionOfIocClass hf
  let leftTerm (i : Fin m) (o : Option (Fin m)) (S : Fin m → UnitInterval01) : ℝ :=
    match o with
    | none => 0
    | some r => if f_star (S r) = false ∧ (S r : ℝ) < (S i : ℝ) then (S r : ℝ) else 0
  let leftFn (i : Fin m) (S : Fin m → UnitInterval01) : ℝ :=
    (Finset.univ : Finset (Option (Fin m))).sup' Finset.univ_nonempty (fun o ↦ leftTerm i o S)
  have hleft_eq : ∀ (S : Fin m → UnitInterval01) (i : Fin m),
      leftNegMax (labelledSample f_star S) (S i) = leftFn i S := fun S i ↦ by
    refine le_antisymm ?_ ?_
    · rw [leftNegMax, Finset.sup'_le_iff]; intro v hv
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        mem_sampleNegPts_labelledSample] at hv
      rcases hv with rfl | ⟨_, ⟨⟨r, rfl, hfr⟩, hr_lt⟩, rfl⟩
      · exact Finset.le_sup' (f := fun o ↦ leftTerm i o S) (Finset.mem_univ none)
      · have hval : (S r : ℝ) = leftTerm i (some r) S := by
          dsimp [leftTerm]; exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hfr, hr_lt⟩ h).symm
        rw [id, hval]
        exact Finset.le_sup' (f := fun o ↦ leftTerm i o S) (Finset.mem_univ (some r))
    · dsimp only [leftFn]; unfold leftNegMax; rw [Finset.sup'_le_iff]; intro o _
      cases o with
      | none => exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)
      | some r =>
        dsimp only [leftTerm]; split_ifs with hcond
        · exact Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨S r, Finset.mem_filter.mpr
              ⟨mem_sampleNegPts_labelledSample.mpr ⟨r, rfl, hcond.1⟩, hcond.2⟩, rfl⟩))
        · exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)
  have hleft_meas : ∀ i : Fin m, Measurable (leftFn i) := fun i ↦
    measurable_finset_sup_real Finset.univ Finset.univ_nonempty _ fun o _ ↦ by
      cases o with
      | none => exact measurable_const
      | some r =>
        have h1 : MeasurableSet {S : Fin m → UnitInterval01 | f_star (S r) = false} :=
          measurableSet_eq_fun (hf_meas.comp (measurable_pi_apply r)) measurable_const
        have h2 : MeasurableSet {S : Fin m → UnitInterval01 | (S r : ℝ) < (S i : ℝ)} :=
          measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply r))
            (measurable_subtype_coe.comp (measurable_pi_apply i))
        exact Measurable.ite (h1.inter h2) (measurable_subtype_coe.comp (measurable_pi_apply r))
          measurable_const
  refine measurable_bool_of_true ?_
  have heq : {p : (Fin m → UnitInterval01) × UnitInterval01 |
      posAnchorHypothesis (labelledSample f_star p.1) p.2 = true} =
      ⋃ i : Fin m,
        {p | f_star (p.1 i) = true} ∩
          ({p | leftFn i p.1 < (p.2 : ℝ)} ∩ {p | (p.2 : ℝ) ≤ (p.1 i : ℝ)}) := by
    ext p
    simp only [Set.mem_ofPred_eq, posAnchorHypothesis, decide_eq_true_eq,
      mem_samplePosPts_labelledSample, mem_subintervalIoc_iff, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl, hfi⟩, hlt, hle⟩
      rw [hleft_eq p.1 i] at hlt
      exact ⟨i, hfi, hlt, hle⟩
    · rintro ⟨i, hfi, hlt, hle⟩
      rw [← hleft_eq p.1 i] at hlt
      exact ⟨p.1 i, ⟨i, rfl, hfi⟩, hlt, hle⟩
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ ?_
  have h1 : MeasurableSet
      {p : (Fin m → UnitInterval01) × UnitInterval01 | f_star (p.1 i) = true} :=
    measurableSet_eq_fun (hf_meas.comp ((measurable_pi_apply i).comp measurable_fst))
      measurable_const
  have h2 : MeasurableSet
      {p : (Fin m → UnitInterval01) × UnitInterval01 | leftFn i p.1 < (p.2 : ℝ)} :=
    measurableSet_lt ((hleft_meas i).comp measurable_fst)
      (measurable_subtype_coe.comp measurable_snd)
  have h3 : MeasurableSet
      {p : (Fin m → UnitInterval01) × UnitInterval01 | (p.2 : ℝ) ≤ (p.1 i : ℝ)} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_snd)
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst))
  exact h1.inter (h2.inter h3)

private lemma badIntervalSet_comp_cast {C : ℝ} {d k m : ℕ} (h : k = m)
    (S : Fin m → UnitInterval01) :
    badIntervalSet C d (fun r : Fin k ↦ S (r.cast h)) = badIntervalSet C d S := by
  subst h; rfl

private lemma badIntervalSet_cast_length {C : ℝ} {d m : ℕ} (f_star : UnitInterval01 → Bool)
    (S : Fin m → UnitInterval01) :
    badIntervalSet C d
        (fun r : Fin (labelledSample f_star S).length ↦ (labelledSample f_star S)[r.val].1) =
      badIntervalSet C d S := by
  have hfun : (fun r : Fin (labelledSample f_star S).length ↦
      (labelledSample f_star S)[r.val].1) =
      fun r ↦ S (r.cast (length_labelledSample f_star S)) := by
    ext r; simp [getElem_labelledSample]; rfl
  rw [hfun, badIntervalSet_comp_cast]

/-- The adversarial Empirical Risk Minimizer $\widehat{f} : \mathcal{Z}^* \to [0, 1] \to
\mathrm{Bool}$ for `unionOfIocClass d`: on all-zero labelled samples it outputs the indicator of
`badIntervalSet C d`, and on samples containing a `true` label it outputs
`posAnchorHypothesis`. -/
def badIntervalERM (C : ℝ) (d : ℕ) : Learner UnitInterval01 := fun Z x ↦
  if Z.all (fun q ↦ !q.2) then
    decide (x ∈ badIntervalSet C d (fun r : Fin Z.length ↦ Z[r.val].1))
  else
    posAnchorHypothesis Z x

theorem badIntervalERM_def (C : ℝ) (d : ℕ) :
    badIntervalERM C d = fun Z x ↦
      if Z.all (fun q ↦ !q.2) then
        decide (x ∈ badIntervalSet C d (fun r : Fin Z.length ↦ Z[r.val].1))
      else
        posAnchorHypothesis Z x := by rfl

theorem learnedFun_badIntervalERM_of_forall_false (C : ℝ) (d : ℕ) {f_star : UnitInterval01 → Bool}
    {m : ℕ} {S : Fin m → UnitInterval01} (h0 : ∀ r : Fin m, f_star (S r) = false)
    (x : UnitInterval01) :
    learnedFun (badIntervalERM C d) f_star S x = decide (x ∈ badIntervalSet C d S) := by
  rw [learnedFun_def, badIntervalERM_def]
  dsimp only
  have hall : (labelledSample f_star S).all (fun q ↦ !q.2) = true := by
    rw [List.all_eq_true]; intro q hq
    obtain ⟨r, rfl⟩ := mem_labelledSample_iff.mp hq; simp [h0 r]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
  simp only [badIntervalSet_cast_length]

@[simp, grind =] theorem learnedFun_badIntervalERM_zeroTarget (C : ℝ) (d : ℕ) {m : ℕ}
    (S : Fin m → UnitInterval01) (x : UnitInterval01) :
    learnedFun (badIntervalERM C d) zeroTarget S x = decide (x ∈ badIntervalSet C d S) :=
  learnedFun_badIntervalERM_of_forall_false C d (fun _ ↦ rfl) x

private lemma measurable_badIntervalSet_prod (C : ℝ) (d m : ℕ) :
    Measurable fun p : (Fin m → UnitInterval01) × UnitInterval01 ↦
      decide (p.2 ∈ badIntervalSet C d p.1) := by
  refine measurable_bool_of_true ?_
  have heq : {p : (Fin m → UnitInterval01) × UnitInterval01 |
      decide (p.2 ∈ badIntervalSet C d p.1) = true} =
      (⋃ q : Fin (m1Count C d m) × Fin (m2Count C d m),
        {S : Fin m → UnitInterval01 | q ∈ L1Set C d S} ×ˢ
          fineSubinterval (m1Count C d m) (m2Count C d m) q) ∪
      (⋃ k : Fin (m3Count C d m),
        {S : Fin m → UnitInterval01 | k ∈ L2Set C d S} ×ˢ
          coarseInterval (m3Count C d m) k) := by
    ext p
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, badIntervalSet_def, mem_union, mem_iUnion,
      Set.mem_prod, Prod.exists]
    exact or_congr
      ⟨fun ⟨a, b, hab, hx⟩ ↦ ⟨a, b, hab, hx⟩, fun ⟨a, b, hab, hx⟩ ↦ ⟨a, b, hab, hx⟩⟩
      ⟨fun ⟨k, hk, hx⟩ ↦ ⟨k, hk, hx⟩, fun ⟨k, hk, hx⟩ ↦ ⟨k, hk, hx⟩⟩
  rw [heq]
  exact (MeasurableSet.iUnion fun q ↦
    (measurableSet_mem_L1Set C d m q).prod (measurableSet_fineSubinterval _ _ q)).union
    (MeasurableSet.iUnion fun k ↦
      (measurableSet_mem_L2Set C d m k).prod (measurableSet_coarseInterval _ k))

/-- For every parameter $C \in \mathbb{R}$ and $d \in \mathbb{N}$, `badIntervalERM C d` is a
jointly Borel-measurable Empirical Risk Minimizer for `unionOfIocClass d`. -/
theorem isERM_badIntervalERM (C : ℝ) (d : ℕ) :
    IsERM (unionOfIocClass d) (badIntervalERM C d) := by
  classical
  rw [isERM_iff]
  refine ⟨fun f_star hf m S ↦ ?_, fun f_star hf m ↦ ?_⟩
  · by_cases h0 : ∀ r : Fin m, f_star (S r) = false
    · have hfun : learnedFun (badIntervalERM C d) f_star S =
          fun x ↦ decide (x ∈ badIntervalSet C d S) :=
        funext (learnedFun_badIntervalERM_of_forall_false C d h0)
      rw [hfun, mem_consistentSubclass_iff]
      refine ⟨decide_badIntervalSet_mem_unionOfIocClass C d S, fun r ↦ ?_⟩
      rw [h0 r, decide_eq_false_iff_not]; exact sample_notMem_badIntervalSet C d S r
    · have hall_false : (labelledSample f_star S).all (fun q ↦ !q.2) = false := by
        rw [Bool.eq_false_iff]; intro hall; rw [List.all_eq_true] at hall
        exact h0 fun r ↦ by simpa using hall _ (mem_labelledSample_iff.mpr ⟨r, rfl⟩)
      have hfun : learnedFun (badIntervalERM C d) f_star S =
          posAnchorHypothesis (labelledSample f_star S) := by
        ext x; rw [learnedFun_def, badIntervalERM_def]; dsimp only; rw [hall_false]; rfl
      rw [hfun]; exact posAnchorHypothesis_consistent_and_mem hf S
  · have hf_meas : Measurable f_star := measurable_of_mem_unionOfIocClass hf
    have hcond : MeasurableSet {p : (Fin m → UnitInterval01) × UnitInterval01 |
        ∀ r : Fin m, f_star (p.1 r) = false} := by
      have heq : {p : (Fin m → UnitInterval01) × UnitInterval01 |
          ∀ r : Fin m, f_star (p.1 r) = false} =
          ⋂ r : Fin m, {p | f_star (p.1 r) = false} := by ext p; simp
      rw [heq]; exact MeasurableSet.iInter fun r ↦
        measurableSet_eq_fun (hf_meas.comp ((measurable_pi_apply r).comp measurable_fst))
          measurable_const
    have hfun : (fun p : (Fin m → UnitInterval01) × UnitInterval01 ↦
        learnedFun (badIntervalERM C d) f_star p.1 p.2) =
        fun p ↦ if (∀ r : Fin m, f_star (p.1 r) = false) then
          decide (p.2 ∈ badIntervalSet C d p.1)
        else
          posAnchorHypothesis (labelledSample f_star p.1) p.2 := by
      ext p; split_ifs with h0
      · exact learnedFun_badIntervalERM_of_forall_false C d h0 p.2
      · have hall_false : (labelledSample f_star p.1).all (fun q ↦ !q.2) = false := by
          rw [Bool.eq_false_iff]; intro hall; rw [List.all_eq_true] at hall
          exact h0 fun r ↦ by simpa using hall _ (mem_labelledSample_iff.mpr ⟨r, rfl⟩)
        rw [learnedFun_def, badIntervalERM_def]; dsimp only; rw [hall_false]; rfl
    rw [hfun]
    exact Measurable.ite hcond (measurable_badIntervalSet_prod C d m)
      (measurable_posAnchorHypothesis_prod hf m)

/-- Both `learnedFun (badIntervalERM C d) zeroTarget S₁` and
`learnedFun (badIntervalERM C d) zeroTarget (appendSample S₁ S₂)` evaluate to `true` on every fine
subinterval $I_{(i, j)}(2m)$ with $(i, j) \in L_1(S_1, S_2)$. -/
theorem badIntervalERM_zeroTarget_eq_true_on_L1Set (C : ℝ) (d : ℕ) {m : ℕ}
    (S₁ S₂ : Fin m → UnitInterval01)
    {p : Fin (m1Count C d (m + m)) × Fin (m2Count C d (m + m))}
    (hp : p ∈ L1Set C d (appendSample S₁ S₂)) {x : UnitInterval01}
    (hx : x ∈ fineSubinterval (m1Count C d (m + m)) (m2Count C d (m + m)) p) :
    learnedFun (badIntervalERM C d) zeroTarget S₁ x = true ∧
      learnedFun (badIntervalERM C d) zeroTarget (appendSample S₁ S₂) x = true := by
  rw [learnedFun_badIntervalERM_zeroTarget, learnedFun_badIntervalERM_zeroTarget,
    decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨?_, by rw [badIntervalSet_def]; exact Or.inl (mem_biUnion hp hx)⟩
  have hi := (mem_emptyFineSecondHalf_iff.mp (smallestPairsUpTo_subset d _ hp)).1
  rw [L1CoarseSet_appendSample_eq_map_L2Set, Finset.mem_map] at hi
  obtain ⟨k, hk, hk_eq⟩ := hi
  have hx_coarse := fineSubinterval_subset_coarseInterval _ _ p hx
  rw [← hk_eq] at hx_coarse
  rw [coarseInterval_congr (m3Count_eq_m1Count_add_self C d m).symm (i₂ := k) rfl] at hx_coarse
  rw [badIntervalSet_def]; exact Or.inr (mem_biUnion hk hx_coarse)

/-- **Deterministic Error Lower Bound for Simon's Prefix Majority-of-Three**: for any samples
$S_1, S_2, S_3 : \mathrm{Fin}\,m \to [0, 1]$ against target `zeroTarget` under `uniform01`,
$$\mathrm{err}_P\!\left(\mathrm{Maj}\!\left(\widehat{f}_{S_1}, \widehat{f}_{(S_1, S_2)},
  \widehat{f}_{(S_1, S_2, S_3)}\right)\right) \ge
  \frac{|L_1(S_1, S_2)|}{m_1(C, d, 2m)\, m_2(C, d, 2m)}.$$ -/
theorem pacError_simonMajOfThree_badIntervalERM_ge (C : ℝ) (d : ℕ) {m : ℕ}
    (S₁ S₂ S₃ : Fin m → UnitInterval01) :
    ((L1Set C d (appendSample S₁ S₂)).card : ℝ) /
        ((m1Count C d (m + m) : ℝ) * (m2Count C d (m + m) : ℝ)) ≤
      pacError uniform01 zeroTarget
        (simonMajOfThree (badIntervalERM C d) zeroTarget S₁ S₂ S₃) := by
  let m₁ := m1Count C d (m + m)
  let m₂ := m2Count C d (m + m)
  let L := L1Set C d (appendSample S₁ S₂)
  let U : Set UnitInterval01 := ⋃ p ∈ L, fineSubinterval m₁ m₂ p
  have hsub : U ⊆ {x : UnitInterval01 |
      simonMajOfThree (badIntervalERM C d) zeroTarget S₁ S₂ S₃ x ≠ zeroTarget x} := by
    intro x hx; simp only [U, mem_iUnion] at hx; obtain ⟨p, hp, hxp⟩ := hx
    obtain ⟨h1, h2⟩ := badIntervalERM_zeroTarget_eq_true_on_L1Set C d S₁ S₂ hp hxp
    rw [Set.mem_ofPred_eq, simonMajOfThree_apply, maj3_ne_iff]
    exact Or.inl ⟨by simp [h1], by simp [h2]⟩
  have hdisj : (L : Set (Fin m₁ × Fin m₂)).PairwiseDisjoint (fineSubinterval m₁ m₂) :=
    fun p _ q _ hpq ↦ pairwiseDisjoint_fineSubinterval m₁ m₂ trivial trivial hpq
  have hU_meas : ∀ p ∈ L, MeasurableSet (fineSubinterval m₁ m₂ p) :=
    fun p _ ↦ measurableSet_fineSubinterval m₁ m₂ p
  have hU_real : uniform01.real U = (L.card : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ)) := by
    rw [Measure.real, measure_biUnion_finset hdisj hU_meas,
      ENNReal.toReal_sum (fun p _ ↦ measure_ne_top uniform01 _)]
    have hterm : ∀ p ∈ L, (uniform01 (fineSubinterval m₁ m₂ p)).toReal =
        1 / ((m₁ : ℝ) * (m₂ : ℝ)) := fun p _ ↦ uniform01_real_fineSubinterval m₁ m₂ p
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [pacError_def, ← hU_real]
  exact measureReal_mono hsub

/-- When $|L_1(S_1, S_2)| = d$, Simon's prefix Majority-of-Three incurs PAC error at least
$d / (m_1(C, d, 2m)\, m_2(C, d, 2m))$ regardless of the third sample piece $S_3$. -/
theorem pacError_simonMajOfThree_badIntervalERM_ge_of_card_eq (C : ℝ) (d : ℕ) {m : ℕ}
    {S₁ S₂ : Fin m → UnitInterval01} (hL₁ : (L1Set C d (appendSample S₁ S₂)).card = d)
    (S₃ : Fin m → UnitInterval01) :
    (d : ℝ) / ((m1Count C d (m + m) : ℝ) * (m2Count C d (m + m) : ℝ)) ≤
      pacError uniform01 zeroTarget
        (simonMajOfThree (badIntervalERM C d) zeroTarget S₁ S₂ S₃) := by
  have h := pacError_simonMajOfThree_badIntervalERM_ge C d S₁ S₂ S₃
  rwa [hL₁] at h

end Papers.arxiv_2403_08831
