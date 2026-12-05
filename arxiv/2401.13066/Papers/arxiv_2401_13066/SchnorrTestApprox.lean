module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenhart K. Schubert, "Predictability and
   Randomness", arXiv:2401.13066 (v1), https://arxiv.org/abs/2401.13066v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13066.Predictors

import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic
import Papers.arxiv_2401_13066.WeightedTestPredictors

/-!
# Section 4 (Helper): Computable Tree-Cut Predictor for Theorem 10

Provides the computable finite-horizon cutoff predictor `schwDist` and proves the backward
direction (`isSchnorrRandomRel_of_isWeaklyOptimalFor_aux`) of Theorem 10 of Lenhart K. Schubert,
*Predictability and Randomness* (`arXiv:2401.13066v1`), `main.tex:1314-1384`.
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology
open scoped ENNReal

/-! ### Prefix-Free Union, Bounded Search, and Numerosity Helpers -/

private lemma isPrefixFree_union_append {F₀ F₁ : Finset (List Bool)} {x : List Bool}
    (hpf₀ : InformationTheory.IsPrefixFree (F₀ : Set (List Bool)))
    (hpf₁ : InformationTheory.IsPrefixFree (F₁ : Set (List Bool)))
    (hsub₀ : ∀ y ∈ F₀, x ++ [false] <+: y) (hsub₁ : ∀ y ∈ F₁, x ++ [true] <+: y) :
    InformationTheory.IsPrefixFree ((F₀ ∪ F₁ : Finset (List Bool)) : Set (List Bool)) := by
  have hd : ∀ a ∈ F₀, ∀ b ∈ F₁, ¬ a <+: b ∧ ¬ b <+: a := fun a ha b hb ↦ by
    obtain ⟨_, ht₀⟩ := hsub₀ a ha; obtain ⟨_, ht₁⟩ := hsub₁ b hb; constructor <;> rintro ⟨_, hs⟩
    · have h := congr_arg (·[x.length]?) hs; rw [← ht₀, ← ht₁] at h; simp at h
    · have h := congr_arg (·[x.length]?) hs; rw [← ht₁, ← ht₀] at h; simp at h
  intro a ha b hb hab; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  exacts [hpf₀ a ha b hb hab, absurd hab (hd a ha b hb).1,
    absurd hab (hd b hb a ha).2, hpf₁ a ha b hb hab]

private lemma disjoint_append_prefix {F₀ F₁ : Finset (List Bool)} {x : List Bool}
    (hsub₀ : ∀ y ∈ F₀, x ++ [false] <+: y) (hsub₁ : ∀ y ∈ F₁, x ++ [true] <+: y) :
    Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun y h₀ h₁ ↦ by
  obtain ⟨_, ht₀⟩ := hsub₀ y h₀; obtain ⟨_, ht₁⟩ := hsub₁ y h₁
  have := congr_arg (·[x.length]?) (ht₀.trans ht₁.symm); simp at this

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} (hP : ComputablePred P) {f : α → β} (hf : Computable f) :
    ComputablePred (fun a ↦ P (f a)) := by
  obtain ⟨g, hg, hgeq⟩ := ComputablePred.computable_iff.mp hP
  exact ComputablePred.computable_iff.mpr ⟨_, hg.comp hf, funext fun a ↦ congr_fun hgeq (f a)⟩

private lemma computablePred_rat_lt_comp {α : Type*} [Primcodable α] {l r : α → ℚ}
    (hl : Computable l) (hr : Computable r) : ComputablePred (fun a : α ↦ l a < r a) :=
  computablePred_comp Computability.computablePred_rat_lt (hl.pair hr)

private lemma computable_decide_of_computablePred {α : Type*} [Primcodable α] {P : α → Prop}
    [DecidablePred P] (hP : ComputablePred P) : Computable (fun a ↦ decide (P a)) := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hP
  exact hf.of_eq fun a ↦ Bool.eq_iff_iff.mpr (by simpa using (congr_fun hfeq a).symm)

private lemma computable_nat_pow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp

private lemma computable_getD_one : Computable₂ (fun (l : List ℕ) (i : ℕ) ↦ l.getD i 1) :=
  Computable₂.mk <| Primrec.option_getD.to_comp.comp
    (Primrec.list_getElem?.to_comp.comp Computable.fst Computable.snd) (Computable.const 1)

private def maxNatRec {α : Type*} (val : α → ℕ → ℕ) (a : α) : ℕ → ℕ
  | 0 => 0 | n + 1 => max (maxNatRec val a n) (val a n)

private lemma le_maxNatRec {α : Type*} (val : α → ℕ → ℕ) (a : α) {i N : ℕ} (hi : i < N) :
    val a i ≤ maxNatRec val a N := by
  induction N with | zero => omega | succ N ih =>
    dsimp [maxNatRec]; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    exacts [(ih h).trans (le_max_left _ _), le_max_right _ _]

private lemma maxNatRec_le_of_forall {α : Type*} (val : α → ℕ → ℕ) (a : α) (N B : ℕ)
    (hB : ∀ i < N, val a i ≤ B) : maxNatRec val a N ≤ B := by
  induction N with | zero => simp [maxNatRec] | succ N ih =>
    exact max_le (ih fun i hi ↦ hB i (Nat.lt_succ_of_lt hi)) (hB N (Nat.lt_succ_self N))

private lemma computable_maxNatRec {α : Type*} [Primcodable α] {N : α → ℕ} (hN : Computable N)
    {val : α → ℕ → ℕ} (hval : Computable₂ val) : Computable (fun a ↦ maxNatRec val a (N a)) :=
  (Computable.nat_rec hN (Computable.const 0) (Primrec.nat_max.to_comp.comp
    (Computable.snd.comp Computable.snd) (hval.comp Computable.fst
      (Computable.fst.comp Computable.snd))).to₂).of_eq fun a ↦ by
    induction N a with | zero => rfl | succ n ih => simp [maxNatRec, ← ih]

private lemma computable_nat_log2 : Computable Nat.log2 := by
  have hval : Computable₂ (fun (n k : ℕ) ↦ if 2 ^ k ≤ n then k else 0) := Computable₂.mk <|
    (Computable.cond (Primrec.nat_le.decide.to_comp.comp
      (computable_nat_pow.comp (Computable.const 2) Computable.snd) Computable.fst)
      Computable.snd (Computable.const 0)).of_eq fun _ ↦ by simp only [Bool.cond_decide]
  refine (computable_maxNatRec Computable.succ hval).of_eq fun n ↦ le_antisymm ?_ ?_
  · refine maxNatRec_le_of_forall _ n n.succ (Nat.log2 n) fun k _ ↦ ?_
    split_ifs with h
    · rcases n with _ | m; · have := Nat.one_le_two_pow (n := k); omega
      · exact (Nat.le_log2 (by omega)).mpr h
    · exact Nat.zero_le _
  · by_cases hn : n = 0; · simp [hn]
    · have hmax := le_maxNatRec (fun n k ↦ if 2 ^ k ≤ n then k else 0) n
        (Nat.lt_succ_of_le <| Nat.lt_two_pow_self.le.trans (Nat.log2_self_le hn))
      rwa [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.log2_self_le hn) h)] at hmax

private lemma nat_log2_mono : Monotone Nat.log2 := fun a b hab ↦ by
  by_cases ha : a = 0; · simp [ha]
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans hab)

private lemma mlTest_downward {p : List Bool → ℝ} {V : Set (List Bool × ℕ)}
    (hV : IsMLSeqTestFor p V) (y : List Bool) {a b : ℕ} (hab : a ≤ b) (hvb : (y, b) ∈ V) :
    (y, a) ∈ V := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab; induction d with
  | zero => simpa using hvb
  | succ d ih =>
    rw [← Nat.add_assoc] at hvb; exact ih ((isMLSeqTestFor_iff.mp hV).2.1 y (a + d) hvb)

private lemma computable_rat_max {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a ↦ max (f a) (g a)) :=
  (Computable.cond (Computability.computablePred_rat_le.decide.comp (hf.pair hg)) hg hf).of_eq
    fun a ↦ by simp [max_def]

private lemma list_lookup_map_fst_self {α β : Type*} [DecidableEq α] (l : List α) (g : α → β)
    {a : α} (ha : a ∈ l) : (l.map fun x ↦ (x, g x)).lookup a = some (g a) := by
  induction l with | nil => simp at ha | cons x xs ih =>
    simp only [List.map_cons, List.lookup_cons]
    by_cases hax : a = x; · subst hax; simp
    · rw [beq_false_of_ne hax]; exact ih ((List.mem_cons.mp ha).resolve_left hax)

/-! ### Tree-Cut Maximum Weight, Rational Approximation, and Cutoff Distribution -/

private noncomputable def treeMaxWeight (p : List Bool → ℝ) (f : List Bool → ℕ)
    (g : ℕ → ℕ) (x : List Bool) : ℕ → ℝ
  | 0 => 0
  | m + 1 => max (if g x.length ≤ f x then (g x.length : ℝ) * p x else 0)
      (treeMaxWeight p f g (x ++ [false]) m + treeMaxWeight p f g (x ++ [true]) m)

private lemma treeMaxWeight_nonneg {p : List Bool → ℝ} (hp : IsPredictor p) (f : List Bool → ℕ)
    (g : ℕ → ℕ) (x : List Bool) : ∀ m : ℕ, 0 ≤ treeMaxWeight p f g x m
  | 0 => le_rfl
  | m + 1 => le_max_of_le_left <| by split_ifs <;> positivity [hp.nonneg x]

private lemma treeMaxWeight_mono {p : List Bool → ℝ} (hp : IsPredictor p) (f : List Bool → ℕ)
    (g : ℕ → ℕ) : ∀ (m : ℕ) (x : List Bool),
      treeMaxWeight p f g x m ≤ treeMaxWeight p f g x (m + 1)
  | 0, x => treeMaxWeight_nonneg hp f g x 1
  | m + 1, x => max_le (le_max_left _ _) ((add_le_add (treeMaxWeight_mono hp f g m (x ++ [false]))
      (treeMaxWeight_mono hp f g m (x ++ [true]))).trans (le_max_right _ _))

private lemma self_le_treeMaxWeight {p : List Bool → ℝ} (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) {m : ℕ} (hm : 1 ≤ m) (hfg : g x.length ≤ f x) :
    (g x.length : ℝ) * p x ≤ treeMaxWeight p f g x m := by
  cases m with | zero => omega | succ m =>
    dsimp [treeMaxWeight]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfg h)]; exact le_max_left _ _

private lemma exists_prefixFree_eq_treeMaxWeight {p : List Bool → ℝ} (hp : IsPredictor p)
    (f : List Bool → ℕ) (g : ℕ → ℕ) : ∀ (m : ℕ) (x : List Bool), ∃ Y : Finset (List Bool),
      InformationTheory.IsPrefixFree (Y : Set (List Bool)) ∧
      (∀ y ∈ Y, x <+: y ∧ y.length < x.length + m) ∧
      (∑ y ∈ Y with g y.length ≤ f y, (g y.length : ℝ) * p y = treeMaxWeight p f g x m)
  | 0, x => ⟨∅, by simp [InformationTheory.isPrefixFree_empty, treeMaxWeight]⟩
  | m + 1, x => by
    let sv : ℝ := if g x.length ≤ f x then (g x.length : ℝ) * p x else 0
    by_cases hle :
        treeMaxWeight p f g (x ++ [false]) m + treeMaxWeight p f g (x ++ [true]) m ≤ sv
    · by_cases hfg : g x.length ≤ f x
      · exact ⟨{x}, by simp [InformationTheory.isPrefixFree_singleton],
          fun y hy ↦ by simp only [Finset.mem_singleton] at hy; subst hy; exact ⟨by simp, by omega⟩,
          by rw [treeMaxWeight, max_eq_left hle]; simp [sv, Finset.filter_singleton, hfg]⟩
      · exact ⟨∅, by simp [InformationTheory.isPrefixFree_empty], by simp,
          by rw [treeMaxWeight, max_eq_left hle]; simp [sv, hfg]⟩
    · obtain ⟨Y₀, hpf₀, hsub₀, heq₀⟩ := exists_prefixFree_eq_treeMaxWeight hp f g m (x ++ [false])
      obtain ⟨Y₁, hpf₁, hsub₁, heq₁⟩ := exists_prefixFree_eq_treeMaxWeight hp f g m (x ++ [true])
      refine ⟨Y₀ ∪ Y₁, isPrefixFree_union_append hpf₀ hpf₁ (fun y hy ↦ (hsub₀ y hy).1)
        (fun y hy ↦ (hsub₁ y hy).1), fun y hy ↦ ?_, by
        rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter
          (disjoint_append_prefix (fun y hy ↦ (hsub₀ y hy).1) (fun y hy ↦ (hsub₁ y hy).1))),
          treeMaxWeight, max_eq_right (le_of_not_ge hle), ← heq₀, ← heq₁]⟩
      rcases Finset.mem_union.mp hy with hy₀ | hy₁
      · obtain ⟨hpfx, hl⟩ := hsub₀ y hy₀
        exact ⟨(List.prefix_append x [false]).trans hpfx, by simp at hl; omega⟩
      · obtain ⟨hpfx, hl⟩ := hsub₁ y hy₁
        exact ⟨(List.prefix_append x [true]).trans hpfx, by simp at hl; omega⟩

private lemma growth_ratio_tendsto_zero {g : ℕ → ℕ} (hg : IsGrowthFunction g) :
    Tendsto (fun k : ℕ ↦ ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k) atTop (𝓝 0) := by
  have h1 : ∀ t : ℕ, 2 * t + 1 < 2 ^ (t + 2) :=
    fun t ↦ by induction t with | zero => norm_num | succ t ih => rw [pow_succ]; omega
  have hdiv : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun m hm ↦ by omega⟩
  have h0 : Tendsto (fun m : ℕ ↦ (4 : ℝ) * (2 : ℝ)⁻¹ ^ (m / 2) + (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).comp hdiv
    simpa using (tendsto_const_nhds.mul hh).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  have ht : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ by positivity)
      fun m ↦ ?_
    have hp : (m : ℝ) ≤ 4 * (2 : ℝ) ^ (m / 2) := by
      have := (Nat.cast_le (α := ℝ)).mpr (by have := h1 (m / 2); omega : m ≤ 2 ^ (m / 2 + 2))
      push_cast at this; rw [pow_add] at this; norm_num at this; linarith
    have hpow_le : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (m / 2 + m / 2) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hpow : (4 * (2 : ℝ) ^ (m / 2)) * (2 : ℝ)⁻¹ ^ m ≤ 4 * (2 : ℝ)⁻¹ ^ (m / 2) := by
      calc (4 * (2 : ℝ) ^ (m / 2)) * (2 : ℝ)⁻¹ ^ m
          ≤ (4 * (2 : ℝ) ^ (m / 2)) * (2 : ℝ)⁻¹ ^ (m / 2 + m / 2) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 4 * (2 : ℝ)⁻¹ ^ (m / 2) := by rw [pow_add, inv_pow]; field_simp
    have hm_le := (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ m)).trans hpow
    rw [add_mul, one_mul]; linarith
  exact ht.comp (tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨N, hN⟩ := (isGrowthFunction_iff.mp hg).2.2 B
    exact ⟨N, fun n hn ↦ hN.trans ((isGrowthFunction_iff.mp hg).2.1 hn)⟩)

private lemma two_mul_self_add_one_inv_pow_le (m : ℕ) (hm : 2 ≤ m) :
    ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m ≤ 3 / 4 := by
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm; induction d with
  | zero => norm_num
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ]; push_cast at ih ⊢
    have : (4 : ℝ) ≤ (2 : ℝ) ^ (2 + d) := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ (2 + d) from Nat.pow_le_pow_right (by omega) (by omega))
    nlinarith

private def treeMaxRat (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (ℓ : ℕ) (x : List Bool) : ℕ → ℚ
  | 0 => 0
  | m + 1 => max (if g x.length ≤ f x then (g x.length : ℚ) * μ x ℓ else 0)
      (treeMaxRat μ f g ℓ (x ++ [false]) m + treeMaxRat μ f g ℓ (x ++ [true]) m)

private lemma abs_treeMaxWeight_sub_treeMaxRat_le {p : List Bool → ℝ} {μ : List Bool → ℕ → ℚ}
    (hμ : ∀ x ℓ, |p x - (μ x ℓ : ℝ)| ≤ (2 : ℝ)⁻¹ ^ ℓ) (f : List Bool → ℕ) {g : ℕ → ℕ}
    (hg : Monotone g) (ℓ : ℕ) : ∀ (m : ℕ) (x : List Bool),
      |treeMaxWeight p f g x m - (treeMaxRat μ f g ℓ x m : ℝ)| ≤
        ((2 : ℕ) ^ m : ℝ) * (g (x.length + m) : ℝ) * (2 : ℝ)⁻¹ ^ ℓ
  | 0, x => by simp [treeMaxWeight, treeMaxRat]
  | m + 1, x => by
    dsimp [treeMaxWeight, treeMaxRat]; rw [Rat.cast_max, Rat.cast_add]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · have hself : |((if g x.length ≤ f x then (g x.length : ℝ) * p x else 0)) -
          ((if g x.length ≤ f x then (g x.length : ℚ) * μ x ℓ else 0 : ℚ) : ℝ)| ≤
          (g x.length : ℝ) * (2 : ℝ)⁻¹ ^ ℓ := by
        split_ifs
        · rw [Rat.cast_mul, Rat.cast_natCast, ← mul_sub, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hμ x ℓ) (Nat.cast_nonneg _)
        · simp
      refine hself.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact one_mul (g x.length : ℝ) ▸ mul_le_mul (by exact_mod_cast Nat.one_le_two_pow)
        (Nat.cast_le.mpr (hg (by omega))) (Nat.cast_nonneg _) (by positivity)
    · have ih0 := abs_treeMaxWeight_sub_treeMaxRat_le hμ f hg ℓ m (x ++ [false])
      have ih1 := abs_treeMaxWeight_sub_treeMaxRat_le hμ f hg ℓ m (x ++ [true])
      rw [show (x ++ [false]).length + m = x.length + (m + 1) by simp; omega] at ih0
      rw [show (x ++ [true]).length + m = x.length + (m + 1) by simp; omega] at ih1
      have htri := abs_add_le
        (treeMaxWeight p f g (x ++ [false]) m - (treeMaxRat μ f g ℓ (x ++ [false]) m : ℝ))
        (treeMaxWeight p f g (x ++ [true]) m - (treeMaxRat μ f g ℓ (x ++ [true]) m : ℝ))
      rw [show (treeMaxWeight p f g (x ++ [false]) m + treeMaxWeight p f g (x ++ [true]) m) -
          ((treeMaxRat μ f g ℓ (x ++ [false]) m : ℝ) + (treeMaxRat μ f g ℓ (x ++ [true]) m : ℝ)) =
          (treeMaxWeight p f g (x ++ [false]) m - (treeMaxRat μ f g ℓ (x ++ [false]) m : ℝ)) +
          (treeMaxWeight p f g (x ++ [true]) m - (treeMaxRat μ f g ℓ (x ++ [true]) m : ℝ))
        by ring]
      refine htri.trans (le_trans (add_le_add ih0 ih1) ?_)
      push_cast; rw [show (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m + (2 : ℝ) ^ m by ring]; linarith

private def treeMaxAssocStep (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (xℓm : (List Bool × ℕ) × ℕ) (k : ℕ) (prev : List (ℕ × ℚ)) : List (ℕ × ℚ) :=
  (Computability.wordsOfLength (xℓm.2 - (k + 1))).map fun w ↦ let y := xℓm.1.1 ++ w
    (Encodable.encode w, max (if g y.length ≤ f y then (g y.length : ℚ) * μ y xℓm.1.2 else 0)
      ((prev.lookup (Encodable.encode (w ++ [false]))).getD 0 +
        (prev.lookup (Encodable.encode (w ++ [true]))).getD 0))

private lemma treeMaxAssocStep_spec (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) (ℓ m : ℕ) : ∀ k ≤ m,
      (@Nat.rec (fun _ ↦ List (ℕ × ℚ)) [] (treeMaxAssocStep μ f g ((x, ℓ), m)) k) =
        @Nat.rec (fun _ ↦ List (ℕ × ℚ)) [] (treeMaxAssocStep μ f g ((x, ℓ), m)) k ∧
      (k = 0 ∨ ∀ w : List Bool, w.length = m - k →
        (@Nat.rec (fun _ ↦ List (ℕ × ℚ)) []
          (treeMaxAssocStep μ f g ((x, ℓ), m)) k).lookup (Encodable.encode w) =
          some (treeMaxRat μ f g ℓ (x ++ w) k)) := fun k hkm ↦ ⟨rfl, by
  induction k with | zero => exact Or.inl rfl | succ k ih =>
    right; intro w hlen
    let prev := @Nat.rec (fun _ ↦ List (ℕ × ℚ)) [] (treeMaxAssocStep μ f g ((x, ℓ), m)) k
    let valFn : List Bool → ℚ := fun u ↦
      max (if g (x ++ u).length ≤ f (x ++ u) then (g (x ++ u).length : ℚ) * μ (x ++ u) ℓ else 0)
        ((prev.lookup (Encodable.encode (u ++ [false]))).getD 0 +
          (prev.lookup (Encodable.encode (u ++ [true]))).getD 0)
    have hmap : ((Computability.wordsOfLength (m - (k + 1))).map
          fun u ↦ (Encodable.encode u, valFn u)) =
        ((Computability.wordsOfLength (m - (k + 1))).map Encodable.encode).map
          fun e ↦ (e, valFn (Option.getD (Encodable.decode (α := List Bool) e) [])) := by
      simp [List.map_map, Function.comp_def, Encodable.encodek]
    change ((Computability.wordsOfLength (m - (k + 1))).map
      fun u ↦ (Encodable.encode u, valFn u)).lookup (Encodable.encode w) = _
    rw [hmap, list_lookup_map_fst_self _ _
      (List.mem_map.mpr ⟨w, Computability.mem_wordsOfLength.mpr hlen, rfl⟩)]
    simp only [Encodable.encodek, Option.getD_some]; congr 1
    rcases ih (Nat.le_of_succ_le hkm) with rfl | ihk
    · simp [valFn, prev, treeMaxRat]
    · have h0 := ihk (w ++ [false]) (by simp; omega)
      have h1 := ihk (w ++ [true]) (by simp; omega)
      dsimp [valFn, prev, treeMaxRat] at h0 h1 ⊢
      rw [← List.append_assoc] at h0 h1; rw [h0, h1]; rfl⟩

private lemma computable_treeMaxRat {μ : List Bool → ℕ → ℚ} (hμ : Computable₂ μ)
    {f : List Bool → ℕ} (hf : Computable f) {g : ℕ → ℕ} (hg : Computable g) :
    Computable (fun q : (List Bool × ℕ) × ℕ ↦ treeMaxRat μ f g q.1.2 q.1.1 q.2) := by
  let prevOf (pw : List (ℕ × ℚ) × List Bool) (b : Bool) : ℚ :=
    (pw.1.lookup (Encodable.encode (pw.2 ++ [b]))).getD 0
  have hprevOf : ∀ b : Bool, Computable (fun pw : List (ℕ × ℚ) × List Bool ↦ prevOf pw b) :=
    fun b ↦ Primrec.option_getD.to_comp.comp ((Primrec.listLookup.to_comp.comp
      (Primrec.encode.to_comp.comp (Primrec.list_append.to_comp.comp Computable.snd
        (Computable.const [b]))) Computable.fst).of_eq fun _ ↦ rfl) (Computable.const (0 : ℚ))
  let Arg := ((List Bool × ℕ) × ℕ) × (ℕ × List (ℕ × ℚ))
  have hwords : Computable (fun a : Arg ↦ Computability.wordsOfLength (a.1.2 - (a.2.1 + 1))) :=
    Computability.primrec_wordsOfLength.to_comp.comp (Primrec.nat_sub.to_comp.comp
      (Computable.snd.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  have hstep : Computable (fun arg : Arg ↦ treeMaxAssocStep μ f g arg.1 arg.2.1 arg.2.2) := by
    refine Computable.list_map hwords (Computable₂.mk ?_)
    have hy : Computable (fun p : Arg × List Bool ↦ p.1.1.1.1 ++ p.2) :=
      Primrec.list_append.to_comp.comp
        (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        Computable.snd
    have hc : Computable (fun p : Arg × List Bool ↦
        decide (g (p.1.1.1.1 ++ p.2).length ≤ f (p.1.1.1.1 ++ p.2))) :=
      Primrec.nat_le.decide.to_comp.to₂.comp
        (hg.comp (Primrec.list_length.to_comp.comp hy)) (hf.comp hy)
    have hm : Computable (fun p : Arg × List Bool ↦
        (g (p.1.1.1.1 ++ p.2).length : ℚ) * μ (p.1.1.1.1 ++ p.2) p.1.1.1.2) :=
      Computability.computable_rat_mul.comp
        (Computability.computable_rat_ofNat.comp (hg.comp (Primrec.list_length.to_comp.comp hy)))
        (hμ.comp hy <|
          Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
    have hself : Computable (fun p : Arg × List Bool ↦
        if g (p.1.1.1.1 ++ p.2).length ≤ f (p.1.1.1.1 ++ p.2) then
          (g (p.1.1.1.1 ++ p.2).length : ℚ) * μ (p.1.1.1.1 ++ p.2) p.1.1.1.2 else 0) :=
      (Computable.cond hc hm (Computable.const (0 : ℚ))).of_eq fun _ ↦ by
        simp only [Bool.cond_decide]
    have hps : Computable (fun p : Arg × List Bool ↦ (p.1.2.2, p.2)) :=
      (Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd
    have hp0 : Computable (fun p : Arg × List Bool ↦ prevOf (p.1.2.2, p.2) false) :=
      (hprevOf false).comp hps
    have hp1 : Computable (fun p : Arg × List Bool ↦ prevOf (p.1.2.2, p.2) true) :=
      (hprevOf true).comp hps
    exact (Primrec.encode.to_comp.comp Computable.snd).pair
      (computable_rat_max hself (Computability.computable_rat_add.comp hp0 hp1))
  have hrec := Computable.nat_rec Computable.snd (Computable.const ([] : List (ℕ × ℚ))) hstep.to₂
  have hlook := (Primrec.listLookup.to_comp.comp
    (Computable.const (Encodable.encode ([] : List Bool))) hrec).of_eq fun _ ↦ rfl
  refine (Primrec.option_getD.to_comp.comp hlook (Computable.const (0 : ℚ))).of_eq
    fun ⟨⟨x, ℓ⟩, m⟩ ↦ ?_
  rcases (treeMaxAssocStep_spec μ f g x ℓ m m le_rfl).2 with rfl | hm; · simp [treeMaxRat]
  · have h0 := hm [] (by simp); simp only [List.append_nil] at h0; rw [h0]; rfl

private lemma prefixFree_sum_le_treeMaxWeight {p : List Bool → ℝ} (hp : IsPredictor p)
    (f : List Bool → ℕ) (g : ℕ → ℕ) : ∀ (m : ℕ) (z : List Bool) (F : Finset (List Bool)),
      InformationTheory.IsPrefixFree (F : Set (List Bool)) →
      (∀ y ∈ F, z <+: y ∧ y.length < z.length + m) →
      ∑ y ∈ F with g y.length ≤ f y, (g y.length : ℝ) * p y ≤ treeMaxWeight p f g z m
  | 0, z, F, _, hF => by
    have hemp : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      absurd (hF y hy).1.length_le (not_le.mpr (by have := (hF y hy).2; omega))
    simp [hemp, treeMaxWeight]
  | m + 1, z, F, hFpf, hF => by
    dsimp [treeMaxWeight]; by_cases hzF : z ∈ F
    · have hsub : F ⊆ {z} := fun y hy ↦
        Finset.mem_singleton.mpr (hFpf z hzF y hy (hF y hy).1).symm
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
        fun y _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hp.nonneg y)).trans (le_max_of_le_left ?_)
      by_cases hfg : g z.length ≤ f z <;> simp [Finset.filter_singleton, hfg]
    · let F₀ := F.filter fun y ↦ z ++ [false] <+: y; let F₁ := F.filter fun y ↦ z ++ [true] <+: y
      have hunion : F = F₀ ∪ F₁ := by
        ext y; simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hy ↦ ?_, fun h ↦ by rcases h with ⟨hy, _⟩ | ⟨hy, _⟩ <;> exact hy⟩
        obtain ⟨⟨t, rfl⟩, _⟩ := hF y hy; cases t with
        | nil => exact absurd (by simpa using hy) hzF
        | cons b ts =>
          cases b <;> [exact Or.inl ⟨hy, ts, by simp⟩; exact Or.inr ⟨hy, ts, by simp⟩]
      rw [hunion, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter
        (disjoint_append_prefix (fun y hy ↦ (Finset.mem_filter.mp hy).2)
          (fun y hy ↦ (Finset.mem_filter.mp hy).2)))]
      refine le_max_of_le_right (add_le_add
        (prefixFree_sum_le_treeMaxWeight hp f g m (z ++ [false]) F₀ (fun a ha b hb ↦
            hFpf a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb))
          fun y hy ↦ ⟨(Finset.mem_filter.mp hy).2,
            by have := (hF y (Finset.mem_of_mem_filter y hy)).2; simp at this ⊢; omega⟩)
        (prefixFree_sum_le_treeMaxWeight hp f g m (z ++ [true]) F₁ (fun a ha b hb ↦
            hFpf a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb))
          fun y hy ↦ ⟨(Finset.mem_filter.mp hy).2,
            by have := (hF y (Finset.mem_of_mem_filter y hy)).2; simp at this ⊢; omega⟩))

private lemma mlTest_sum_le_growth {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : List Bool → ℕ}
    (hf : ∀ x, f x ≤ criticalLevel V x) {g : ℕ → ℕ} (hg : IsGrowthFunction g)
    (hg1 : ∀ n, 1 ≤ g n) {x : List Bool} {k : ℕ} (hxk : x.length ≤ k)
    {Y : Finset (List Bool)} (hYpf : InformationTheory.IsPrefixFree (Y : Set (List Bool)))
    (hYsub : ∀ y ∈ Y, x <+: y ∧ k ≤ y.length)
    (hL2 : ∀ {p : List Bool → ℝ} (_hp : IsSeqDistribution p)
      {V : Set (List Bool × ℕ)} (_hV : IsMLSeqTestFor p V) {g : ℕ → ℕ} (_hg : IsGrowthFunction g)
      (x : List Bool) {k : ℕ} (_hxk : x.length ≤ k) {Y : Finset (List Bool)}
      (_hYpf : InformationTheory.IsPrefixFree (Y : Set (List Bool)))
      (_hYsub : ∀ y ∈ Y, x <+: y ∧ k ≤ y.length)
      [DecidablePred fun y : List Bool ↦ (y, g y.length) ∈ V],
      ∑ y ∈ Y with (y, g y.length) ∈ V, (g y.length : ℝ) * p y ≤
        ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k) :
    ∑ y ∈ Y with g y.length ≤ f y, (g y.length : ℝ) * p y ≤
      ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k := by
  classical
  have hsum_le : (∑ y ∈ Y with g y.length ≤ f y, (g y.length : ℝ) * p y) ≤
      ∑ y ∈ Y with (y, g y.length) ∈ V, (g y.length : ℝ) * p y := by
    rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hpy : 0 < p y
    · by_cases hfg : g y.length ≤ f y
      · have hne : ({k : ℕ | (y, k) ∈ V}).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hf0 : f y = 0 :=
            Nat.le_zero.mp ((hf y).trans (by rw [criticalLevel_def, hemp]; simp))
          exact absurd (hg1 y.length) (by omega)
        have hmem := mlTest_downward hV y (hfg.trans (hf y)) (by
          rw [criticalLevel_def]
          exact Nat.sSup_mem hne (mlSeqTestFor_bddAbove hp.isPredictor hV hpy))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfg h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfg)]
        split_ifs <;> positivity [hp.isPredictor.nonneg y]
    · have hp0 : p y = 0 := le_antisymm (not_lt.mp hpy) (hp.isPredictor.nonneg y); simp [hp0]
  exact hsum_le.trans (hL2 hp hV hg x hxk hYpf hYsub)

private noncomputable def treeStep (p : List Bool → ℝ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) (k : ℕ) : ℝ := treeMaxWeight p f g x (k + 1 - x.length)

private lemma treeStep_children_sum_le {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : List Bool → ℕ}
    (hf : ∀ x, f x ≤ criticalLevel V x) {g : ℕ → ℕ} (hg : IsGrowthFunction g)
    (hg1 : ∀ n, 1 ≤ g n) (x : List Bool) (k₁ k₂ : ℕ) (hk₁ : x.length + 1 ≤ k₁)
    (hL2 : ∀ {p : List Bool → ℝ} (_hp : IsSeqDistribution p)
      {V : Set (List Bool × ℕ)} (_hV : IsMLSeqTestFor p V) {g : ℕ → ℕ} (_hg : IsGrowthFunction g)
      (x : List Bool) {k : ℕ} (_hxk : x.length ≤ k) {Y : Finset (List Bool)}
      (_hYpf : InformationTheory.IsPrefixFree (Y : Set (List Bool)))
      (_hYsub : ∀ y ∈ Y, x <+: y ∧ k ≤ y.length)
      [DecidablePred fun y : List Bool ↦ (y, g y.length) ∈ V],
      ∑ y ∈ Y with (y, g y.length) ∈ V, (g y.length : ℝ) * p y ≤
        ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k) :
    treeStep p f g (x ++ [false]) k₂ + treeStep p f g (x ++ [true]) k₂ ≤
      treeStep p f g x k₁ + ((g k₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k₁ := by
  classical
  let k := max k₁ k₂
  have hsub_x : ∀ b : Bool,
      treeStep p f g (x ++ [b]) k₂ ≤ treeStep p f g (x ++ [b]) k := fun b ↦ by
    dsimp [treeStep]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k₂ + 1 - (x ++ [b]).length ≤
      k + 1 - (x ++ [b]).length by omega)
    rw [hd]; clear hd; induction d with | zero => simp | succ d ih =>
      exact ih.trans (treeMaxWeight_mono hp.isPredictor f g _ _)
  have hsum_k : treeStep p f g (x ++ [false]) k + treeStep p f g (x ++ [true]) k ≤
      treeStep p f g x k₁ + ((g k₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k₁ := by
    obtain ⟨Y, hYpf, hYsub, hYeq⟩ := exists_prefixFree_eq_treeMaxWeight hp.isPredictor f g
      (k + 1 - x.length) x
    have hle_xk : treeStep p f g (x ++ [false]) k + treeStep p f g (x ++ [true]) k ≤
        treeMaxWeight p f g x (k + 1 - x.length) := by
      rw [treeStep, treeStep, show k + 1 - x.length = (k + 1 - (x ++ [false]).length) + 1 by
        simp; omega, show k + 1 - (x ++ [true]).length = k + 1 - (x ++ [false]).length by simp]
      exact le_max_right _ _
    have hsplit : treeMaxWeight p f g x (k + 1 - x.length) =
        (∑ y ∈ (Y.filter fun y ↦ y.length ≤ k₁) with g y.length ≤ f y, (g y.length : ℝ) * p y) +
        (∑ y ∈ (Y.filter fun y ↦ k₁ + 1 ≤ y.length) with g y.length ≤ f y,
          (g y.length : ℝ) * p y) := by
      rw [← hYeq]; simp only [Finset.sum_filter]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y.length ≤ k₁; · simp [hy, show ¬ k₁ + 1 ≤ y.length by omega]
      · simp [hy, show k₁ + 1 ≤ y.length by omega]
    have hleft := prefixFree_sum_le_treeMaxWeight hp.isPredictor f g (k₁ + 1 - x.length) x
      (Y.filter fun y ↦ y.length ≤ k₁) (fun a ha b hb ↦
        hYpf a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb))
      fun y hy ↦ ⟨(hYsub y (Finset.mem_of_mem_filter y hy)).1,
        by have := (Finset.mem_filter.mp hy).2; omega⟩
    have hright := mlTest_sum_le_growth hp hV hf hg hg1 (by omega : x.length ≤ k₁)
      (Y := Y.filter fun y ↦ k₁ + 1 ≤ y.length) (fun a ha b hb ↦
        hYpf a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb))
      (fun y hy ↦ ⟨(hYsub y (Finset.mem_of_mem_filter y hy)).1,
        by have := (Finset.mem_filter.mp hy).2; omega⟩) hL2
    dsimp [treeStep] at *; linarith
  linarith [hsub_x false, hsub_x true]

private lemma treeStep_nonneg {p : List Bool → ℝ} (hp : IsPredictor p) (f : List Bool → ℕ)
    (g : ℕ → ℕ) (x : List Bool) (k : ℕ) : 0 ≤ treeStep p f g x k :=
  treeMaxWeight_nonneg hp f g x _

private def ratStep2 (g : ℕ → ℕ) (k : ℕ) : ℚ := ((g k : ℚ) + 1) * (2 : ℚ)⁻¹ ^ g k

private lemma computable_ratStep2 {g : ℕ → ℕ} (hg : Computable g) : Computable (ratStep2 g) :=
  Computability.computable_rat_mul.comp
    (Computability.computable_rat_add.comp (Computability.computable_rat_ofNat.comp hg)
      (Computable.const (1 : ℚ)))
    (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hg)

private def treeStepRat (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (ℓ : ℕ) (x : List Bool) (k : ℕ) : ℚ := treeMaxRat μ f g ℓ x (k + 1 - x.length)

private lemma abs_treeStep_sub_treeStepRat_le {p : List Bool → ℝ} {μ : List Bool → ℕ → ℚ}
    (hμ : ∀ x ℓ, |p x - (μ x ℓ : ℝ)| ≤ (2 : ℝ)⁻¹ ^ ℓ) (f : List Bool → ℕ)
    {g : ℕ → ℕ} (hg : Monotone g) (ℓ : ℕ) (x : List Bool) (k : ℕ) (hxk : x.length ≤ k + 1) :
    |treeStep p f g x k - (treeStepRat μ f g ℓ x k : ℝ)| ≤
      ((2 : ℕ) ^ (k + 1) : ℝ) * (g (k + 1) : ℝ) * (2 : ℝ)⁻¹ ^ ℓ :=
  (abs_treeMaxWeight_sub_treeMaxRat_le hμ f hg ℓ (k + 1 - x.length) x).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul
      (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
      (Nat.cast_le.mpr (hg (by omega))) (Nat.cast_nonneg _) (by positivity)) (by positivity)

private lemma computable_treeStepRat {μ : List Bool → ℕ → ℚ} (hμ : Computable₂ μ)
    {f : List Bool → ℕ} (hf : Computable f) {g : ℕ → ℕ} (hg : Computable g) :
    Computable (fun q : (ℕ × List Bool) × ℕ ↦ treeStepRat μ f g q.1.1 q.1.2 q.2) :=
  ((computable_treeMaxRat hμ hf hg).comp
    (((Computable.snd.comp Computable.fst).pair (Computable.fst.comp Computable.fst)).pair
      (Primrec.nat_sub.to_comp.comp (Computable.succ.comp Computable.snd)
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))))).of_eq
    fun _ ↦ rfl

private lemma schw_err_pow_le (C ℓ : ℕ) :
    (4 * C : ℝ) * (2 : ℝ)⁻¹ ^ (ℓ + 4 * C + 4) ≤ (2 : ℝ)⁻¹ ^ (ℓ + 2) := by
  have hlt : ∀ n : ℕ, n < 2 ^ (n + 2) :=
    fun n ↦ by induction n with | zero => norm_num | succ n ih => rw [pow_succ]; omega
  have h1 : (4 * C : ℝ) ≤ (2 : ℝ) ^ (4 * C + 2) := by exact_mod_cast (hlt (4 * C)).le
  rw [show ℓ + 4 * C + 4 = (ℓ + 2) + (4 * C + 2) by omega, pow_add]
  calc (4 * C : ℝ) * ((2 : ℝ)⁻¹ ^ (ℓ + 2) * (2 : ℝ)⁻¹ ^ (4 * C + 2))
      ≤ (2 : ℝ) ^ (4 * C + 2) * ((2 : ℝ)⁻¹ ^ (ℓ + 2) * (2 : ℝ)⁻¹ ^ (4 * C + 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (ℓ + 2) := by
        rw [← mul_left_comm, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]

private def schwPairRat (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (L : ℕ) (x : List Bool) (ks : List ℕ) : ℕ → ℚ × ℚ
  | 0 => (0, 1 - ratStep2 g 1)
  | i + 1 =>
    let prev := schwPairRat μ f g L x ks i
    let kprev := if i = 0 then 1 else ks.getD (i - 1) 1; let ki := ks.getD i 1
    (treeStepRat μ f g L (x.take (i + 1)) ki,
      prev.2 / 2 - ratStep2 g ki + (prev.1 + ratStep2 g kprev -
        treeStepRat μ f g L (x.take i ++ [false]) ki -
        treeStepRat μ f g L (x.take i ++ [true]) ki) / 2)

private def schwMaxC (g : ℕ → ℕ) (ks : List ℕ) : ℕ :=
  max (4 * g 2) (maxNatRec (fun ks i ↦ 2 ^ (ks.getD i 1 + 1) * g (ks.getD i 1 + 1)) ks ks.length)

private lemma getD_le_schwMaxC (g : ℕ → ℕ) (ks : List ℕ) {i : ℕ} (hi : i < ks.length) :
    2 ^ (ks.getD i 1 + 1) * g (ks.getD i 1 + 1) ≤ schwMaxC g ks :=
  (le_maxNatRec (fun ks i ↦ 2 ^ (ks.getD i 1 + 1) * g (ks.getD i 1 + 1)) ks hi).trans
    (le_max_right _ _)

private lemma computable_schwMaxC {g : ℕ → ℕ} (hg : Computable g) : Computable (schwMaxC g) := by
  have hval : Computable₂ (fun (ks : List ℕ) (i : ℕ) ↦
      2 ^ (ks.getD i 1 + 1) * g (ks.getD i 1 + 1)) :=
    Computable₂.mk <| Primrec.nat_mul.to_comp.comp
      (computable_nat_pow.comp (Computable.const 2) (Computable.succ.comp computable_getD_one))
      (hg.comp (Computable.succ.comp computable_getD_one))
  exact Primrec.nat_max.to_comp.comp (Computable.const (4 * g 2))
    (computable_maxNatRec (Primrec.list_length.to_comp.comp Computable.id) hval)

private lemma computable_schwPairRat {μ : List Bool → ℕ → ℚ} (hμ : Computable₂ μ)
    {f : List Bool → ℕ} (hf : Computable f) {g : ℕ → ℕ} (hg : Computable g) :
    Computable (fun q : (ℕ × List Bool) × List ℕ ↦
      schwPairRat μ f g q.1.1 q.1.2 q.2 q.1.2.length) := by
  let A := (ℕ × List Bool) × List ℕ; let S := ℕ × (ℚ × ℚ)
  have hts := computable_treeStepRat hμ hf hg; have hrs := computable_ratStep2 hg
  have hL : Computable (fun q : A × S ↦ q.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hx : Computable (fun q : A × S ↦ q.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hks : Computable (fun q : A × S ↦ q.1.2) := Computable.snd.comp Computable.fst
  have hi : Computable (fun q : A × S ↦ q.2.1) := Computable.fst.comp Computable.snd
  have hp1 : Computable (fun q : A × S ↦ q.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hp2 : Computable (fun q : A × S ↦ q.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hkprev : Computable (fun q : A × S ↦ if q.2.1 = 0 then 1 else q.1.2.getD (q.2.1 - 1) 1) :=
    (Computable.cond (Primrec.eq.decide.to_comp.to₂.comp hi (Computable.const 0))
      (Computable.const 1) (computable_getD_one.comp hks (Primrec.nat_sub.to_comp.comp hi
        (Computable.const 1)))).of_eq fun _ ↦ by simp only [Bool.cond_decide]
  have hki : Computable (fun q : A × S ↦ q.1.2.getD q.2.1 1) := computable_getD_one.comp hks hi
  have hti : Computable (fun q : A × S ↦ q.1.1.2.take q.2.1) := Primrec.list_take.to_comp.comp hi hx
  have hti1 : Computable (fun q : A × S ↦ q.1.1.2.take (q.2.1 + 1)) :=
    Primrec.list_take.to_comp.comp (Computable.succ.comp hi) hx
  have hq10 := hts.comp
    ((hL.pair (Primrec.list_append.to_comp.comp hti (Computable.const [false]))).pair hki)
  have hq11 := hts.comp
    ((hL.pair (Primrec.list_append.to_comp.comp hti (Computable.const [true]))).pair hki)
  have hd1 := Computability.computable_rat_sub.comp
    (Computability.computable_rat_div.comp hp2 (Computable.const (2 : ℚ))) (hrs.comp hki)
  have hnum := Computability.computable_rat_sub.comp (Computability.computable_rat_sub.comp
    (Computability.computable_rat_add.comp hp1 (hrs.comp hkprev)) hq10) hq11
  have hstep : Computable (fun q : A × S ↦
      let L := q.1.1.1; let x := q.1.1.2; let ks := q.1.2; let i := q.2.1; let prev := q.2.2
      let kprev := if i = 0 then 1 else ks.getD (i - 1) 1; let ki := ks.getD i 1
      (treeStepRat μ f g L (x.take (i + 1)) ki,
        prev.2 / 2 - ratStep2 g ki + (prev.1 + ratStep2 g kprev -
          treeStepRat μ f g L (x.take i ++ [false]) ki -
          treeStepRat μ f g L (x.take i ++ [true]) ki) / 2)) :=
    (hts.comp ((hL.pair hti1).pair hki)).pair (Computability.computable_rat_add.comp hd1
      (Computability.computable_rat_div.comp hnum (Computable.const (2 : ℚ))))
  have hrec := Computable.nat_rec
    (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))
    (Computable.pair (Computable.const (0 : ℚ))
      (Computability.computable_rat_sub.comp (Computable.const (1 : ℚ))
        (Computable.const (ratStep2 g 1)))) hstep.to₂
  exact hrec.of_eq fun a ↦ by
    have hid : ∀ n, @Nat.rec (fun _ ↦ ℚ × ℚ) (0, 1 - ratStep2 g 1) (fun i prev ↦
        let kprev := if i = 0 then 1 else a.2.getD (i - 1) 1; let ki := a.2.getD i 1
        (treeStepRat μ f g a.1.1 (a.1.2.take (i + 1)) ki,
          prev.2 / 2 - ratStep2 g ki + (prev.1 + ratStep2 g kprev -
            treeStepRat μ f g a.1.1 (a.1.2.take i ++ [false]) ki -
            treeStepRat μ f g a.1.1 (a.1.2.take i ++ [true]) ki) / 2)) n =
        schwPairRat μ f g a.1.1 a.1.2 a.2 n :=
      fun n ↦ by induction n with | zero => rfl | succ n ih => dsimp [schwPairRat]; rw [ih]
    exact hid a.1.2.length

private def schwTotalRat (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) (ks : List ℕ) (n : ℕ) : Bool :=
  let k := n.unpair.1 + x.length + 2; let t := n.unpair.2; let L := t + 4 * schwMaxC g ks + 4
  decide (ratStep2 g k + 2 * (2 : ℚ)⁻¹ ^ (t + 2) < (schwPairRat μ f g L x ks x.length).2 / 2)

private lemma computable_schwTotalRat {μ : List Bool → ℕ → ℚ} (hμ : Computable₂ μ)
    {f : List Bool → ℕ} (hf : Computable f) {g : ℕ → ℕ} (hg : Computable g) :
    Computable₂ (fun (xks : List Bool × List ℕ) (n : ℕ) ↦ schwTotalRat μ f g xks.1 xks.2 n) := by
  let Q := (List Bool × List ℕ) × ℕ
  have hx : Computable (fun q : Q ↦ q.1.1) := Computable.fst.comp Computable.fst
  have hks : Computable (fun q : Q ↦ q.1.2) := Computable.snd.comp Computable.fst
  have hk : Computable (fun q : Q ↦ q.2.unpair.1 + q.1.1.length + 2) :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))
      (Primrec.list_length.to_comp.comp hx)) (Computable.const 2)
  have ht : Computable (fun q : Q ↦ q.2.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hL : Computable (fun q : Q ↦ q.2.unpair.2 + 4 * schwMaxC g q.1.2 + 4) :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp ht (Primrec.nat_mul.to_comp.comp
      (Computable.const 4) ((computable_schwMaxC hg).comp hks))) (Computable.const 4)
  have hlhs := Computability.computable_rat_add.comp ((computable_ratStep2 hg).comp hk)
    (Computability.computable_rat_mul.comp (Computable.const (2 : ℚ))
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        (Primrec.nat_add.to_comp.comp ht (Computable.const 2))))
  have hrhs := Computability.computable_rat_div.comp (Computable.snd.comp
    ((computable_schwPairRat hμ hf hg).comp ((hL.pair hx).pair hks))) (Computable.const (2 : ℚ))
  exact Computable₂.mk <| (computable_decide_of_computablePred
    (computablePred_rat_lt_comp hlhs hrhs)).of_eq fun _ ↦ by simp [schwTotalRat]

private noncomputable def schwPairReal (p : List Bool → ℝ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) (ks : List ℕ) : ℕ → ℝ × ℝ
  | 0 => (0, 1 - ((g 1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g 1)
  | i + 1 =>
    let prev := schwPairReal p f g x ks i
    let kprev := if i = 0 then 1 else ks.getD (i - 1) 1; let ki := ks.getD i 1
    (treeStep p f g (x.take (i + 1)) ki, prev.2 / 2 - ((g ki : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g ki +
      (prev.1 + ((g kprev : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g kprev -
        treeStep p f g (x.take i ++ [false]) ki - treeStep p f g (x.take i ++ [true]) ki) / 2)

private lemma schwPairReal_take_le {p : List Bool → ℝ} (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) (ks : List ℕ) (m : ℕ) :
    ∀ i ≤ m, schwPairReal p f g (x.take m) ks i = schwPairReal p f g x ks i := by
  intro i hi; induction i with | zero => rfl | succ i ih =>
    have ht : ∀ j ≤ m, (x.take m).take j = x.take j :=
      fun j hj ↦ by rw [List.take_take, min_eq_left hj]
    dsimp [schwPairReal]
    rw [ih (Nat.le_of_succ_le hi), ht (i + 1) hi, ht i (Nat.le_of_succ_le hi)]

private lemma abs_schwPairReal_sub_schwPairRat_le {p : List Bool → ℝ} {μ : List Bool → ℕ → ℚ}
    (hμ : ∀ x ℓ, |p x - (μ x ℓ : ℝ)| ≤ (2 : ℝ)⁻¹ ^ ℓ) (f : List Bool → ℕ)
    {g : ℕ → ℕ} (hg : Monotone g) (x : List Bool) (ks : List ℕ)
    (hks : ∀ j < x.length, j + 1 ≤ ks.getD j 1) (t : ℕ) :
    ∀ i ≤ x.length, i ≤ ks.length → let L := t + 4 * schwMaxC g ks + 4
      let pr := schwPairReal p f g x ks i; let qr := schwPairRat μ f g L x ks i
      |pr.1 - (qr.1 : ℝ)| ≤ (2 : ℝ)⁻¹ ^ (t + 2) / 4 ∧
        |pr.2 - (qr.2 : ℝ)| ≤ (2 : ℝ)⁻¹ ^ (t + 2) := by
  intro i hix hiks; induction i with
  | zero =>
    simp only [schwPairReal, schwPairRat, ratStep2, Rat.cast_sub, Rat.cast_one, Rat.cast_mul,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, sub_self,
      abs_zero, Rat.cast_zero]; exact ⟨by positivity, by positivity⟩
  | succ i ih =>
    have ih' := ih (Nat.le_of_succ_le hix) (Nat.le_of_succ_le hiks)
    set L := t + 4 * schwMaxC g ks + 4; set ki := ks.getD i 1
    have herr : ∀ u : List Bool, u.length = i + 1 →
        |treeStep p f g u ki - (treeStepRat μ f g L u ki : ℝ)| ≤ (2 : ℝ)⁻¹ ^ (t + 2) / 4 := by
      intro u hu
      have h1 := (abs_treeStep_sub_treeStepRat_le hμ f hg L u ki (by
        have := hks i hix; omega)).trans <| mul_le_mul_of_nonneg_right
        (by exact_mod_cast getD_le_schwMaxC g ks hiks :
          ((2 : ℕ) ^ (ki + 1) : ℝ) * (g (ki + 1) : ℝ) ≤ (schwMaxC g ks : ℝ)) (by positivity)
      have h2 := schw_err_pow_le (schwMaxC g ks) t; have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ L := by positivity
      linarith
    refine ⟨herr (x.take (i + 1)) (by simp; omega), ?_⟩
    have he0 := herr (x.take i ++ [false]) (by simp; omega)
    have he2 := herr (x.take i ++ [true]) (by simp; omega)
    dsimp [schwPairReal, schwPairRat]; push_cast [ratStep2]
    set a := (schwPairReal p f g x ks i).2; set a' := ((schwPairRat μ f g L x ks i).2 : ℝ)
    set c := (schwPairReal p f g x ks i).1; set c' := ((schwPairRat μ f g L x ks i).1 : ℝ)
    set e := treeStep p f g (x.take i ++ [false]) ki
    set e' := (treeStepRat μ f g L (x.take i ++ [false]) ki : ℝ)
    set f_ := treeStep p f g (x.take i ++ [true]) ki
    set f_' := (treeStepRat μ f g L (x.take i ++ [true]) ki : ℝ)
    rw [show ∀ b d : ℝ, (a / 2 - b + (c + d - e - f_) / 2) -
        (a' / 2 - b + (c' + d - e' - f_') / 2) =
        ((a - a') / 2 + (c - c') / 2) - ((e - e') / 2 + (f_ - f_') / 2) from fun _ _ ↦ by ring]
    have htri : |((a - a') / 2 + (c - c') / 2) - ((e - e') / 2 + (f_ - f_') / 2)| ≤
        |a - a'| / 2 + |c - c'| / 2 + |e - e'| / 2 + |f_ - f_'| / 2 := by
      have h1 := abs_sub ((a - a') / 2 + (c - c') / 2) ((e - e') / 2 + (f_ - f_') / 2)
      have h2 := abs_add_le ((a - a') / 2) ((c - c') / 2)
      have h3 := abs_add_le ((e - e') / 2) ((f_ - f_') / 2)
      simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2 h3; linarith
    have ha := ih'.2; have hc := ih'.1; have hε : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (t + 2) := by positivity
    linarith

private noncomputable def nextSchwKPart (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ)
    (g : ℕ → ℕ) (xks : List Bool × List ℕ) : Part ℕ :=
  (Nat.rfind fun n ↦ (schwTotalRat μ f g xks.1 xks.2 n : Part Bool)).map
    fun n ↦ n.unpair.1 + xks.1.length + 2

private lemma partrec_nextSchwKPart {μ : List Bool → ℕ → ℚ} (hμ : Computable₂ μ)
    {f : List Bool → ℕ} (hf : Computable f) {g : ℕ → ℕ} (hg : Computable g) :
    Partrec (nextSchwKPart μ f g) :=
  (Partrec.rfind (computable_schwTotalRat hμ hf hg).partrec₂).map <| Computable₂.mk <|
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))
      (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.fst)))
      (Computable.const 2)

private noncomputable def schwKsRec (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) : ℕ → Part (List ℕ)
  | 0 => Part.some []
  | i + 1 => (schwKsRec μ f g x i).bind fun ks ↦
      (nextSchwKPart μ f g (x.take i, ks)).map fun k ↦ ks ++ [k]

private noncomputable def schwKsPart (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) : Part (List ℕ) :=
  schwKsRec μ f g x x.length

private lemma partrec_schwKsPart {μ : List Bool → ℕ → ℚ} (hμ : Computable₂ μ)
    {f : List Bool → ℕ} (hf : Computable f) {g : ℕ → ℕ} (hg : Computable g) :
    Partrec (schwKsPart μ f g) := by
  let A := List Bool × (ℕ × List ℕ)
  have harg : Computable (fun a : A ↦ (a.1.take a.2.1, a.2.2)) :=
    (Primrec.list_take.to_comp.comp (Computable.fst.comp Computable.snd)
      Computable.fst).pair (Computable.snd.comp Computable.snd)
  have hp1 : Partrec (fun a : A ↦ nextSchwKPart μ f g (a.1.take a.2.1, a.2.2)) :=
    (partrec_nextSchwKPart hμ hf hg).comp harg
  have hp2 : Computable₂ (fun (a : A) (k : ℕ) ↦ a.2.2 ++ [k]) := Computable₂.mk <|
    Primrec.list_append.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Primrec.list_cons.to_comp.comp Computable.snd (Computable.const ([] : List ℕ)))
  have hh : Partrec₂ (fun (x : List Bool) (iks : ℕ × List ℕ) ↦
      (nextSchwKPart μ f g (x.take iks.1, iks.2)).map fun k ↦ iks.2 ++ [k]) :=
    (hp1.map hp2).to₂
  refine (Partrec.nat_rec Primrec.list_length.to_comp (Computable.const ([] : List ℕ)).partrec
    hh).of_eq fun x ↦ ?_
  have heq : ∀ n, @Nat.rec (fun _ ↦ Part (List ℕ)) (Part.some []) (fun y IH ↦
      IH.bind fun ks ↦ (nextSchwKPart μ f g (x.take y, ks)).map fun k ↦ ks ++ [k]) n =
      schwKsRec μ f g x n :=
    fun n ↦ by induction n with | zero => rfl | succ n ih => dsimp [schwKsRec]; rw [ih]
  exact heq x.length

private lemma schwKsRec_take_le (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) (m : ℕ) :
    ∀ i ≤ m, schwKsRec μ f g (x.take m) i = schwKsRec μ f g x i := by
  intro i hi; induction i with | zero => rfl | succ i ih =>
    dsimp [schwKsRec]
    rw [ih (Nat.le_of_succ_le hi), List.take_take, min_eq_left (Nat.le_of_succ_le hi)]

private lemma schwKsPart_append (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) (b : Bool) : schwKsPart μ f g (x ++ [b]) =
      (schwKsPart μ f g x).bind fun ks ↦ (nextSchwKPart μ f g (x, ks)).map fun k ↦ ks ++ [k] := by
  dsimp [schwKsPart]; rw [List.length_append, List.length_singleton]; dsimp [schwKsRec]
  have ht : (x ++ [b]).take x.length = x := List.take_left
  rw [ht, ← schwKsRec_take_le μ f g (x ++ [b]) x.length x.length le_rfl, ht]

private lemma schwPairReal_append_ks {p : List Bool → ℝ} (f : List Bool → ℕ) (g : ℕ → ℕ)
    (x : List Bool) (ks : List ℕ) (k : ℕ) :
    ∀ i ≤ ks.length, schwPairReal p f g x (ks ++ [k]) i = schwPairReal p f g x ks i := by
  intro i hi; induction i with | zero => rfl | succ i ih =>
    dsimp [schwPairReal]
    have hg1 : (ks ++ [k]).getD i 1 = ks.getD i 1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < ks.length)]
    rw [ih (Nat.le_of_succ_le hi), hg1]; split_ifs with h0
    · rfl
    · have hg0 : (ks ++ [k]).getD (i - 1) 1 = ks.getD (i - 1) 1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i - 1 < ks.length)]
      rw [hg0]

private lemma treeStep_nil_children_sum_le {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : List Bool → ℕ}
    (hf : ∀ x, f x ≤ criticalLevel V x) {g : ℕ → ℕ} (hg : IsGrowthFunction g)
    (hg1 : ∀ n, 1 ≤ g n) (k : ℕ)
    (hL2 : ∀ {p : List Bool → ℝ} (_hp : IsSeqDistribution p)
      {V : Set (List Bool × ℕ)} (_hV : IsMLSeqTestFor p V) {g : ℕ → ℕ} (_hg : IsGrowthFunction g)
      (x : List Bool) {k : ℕ} (_hxk : x.length ≤ k) {Y : Finset (List Bool)}
      (_hYpf : InformationTheory.IsPrefixFree (Y : Set (List Bool)))
      (_hYsub : ∀ y ∈ Y, x <+: y ∧ k ≤ y.length)
      [DecidablePred fun y : List Bool ↦ (y, g y.length) ∈ V],
      ∑ y ∈ Y with (y, g y.length) ∈ V, (g y.length : ℝ) * p y ≤
        ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k) :
    treeStep p f g [false] k + treeStep p f g [true] k ≤ ((g 1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g 1 := by
  classical
  obtain ⟨Y₀, hpf₀, hsub₀, heq₀⟩ :=
    exists_prefixFree_eq_treeMaxWeight hp.isPredictor f g (k + 1 - 1) [false]
  obtain ⟨Y₁, hpf₁, hsub₁, heq₁⟩ :=
    exists_prefixFree_eq_treeMaxWeight hp.isPredictor f g (k + 1 - 1) [true]
  have hpf := isPrefixFree_union_append (x := []) hpf₀ hpf₁ (fun y hy ↦ (hsub₀ y hy).1)
    (fun y hy ↦ (hsub₁ y hy).1)
  have hdisj := disjoint_append_prefix (x := []) (fun y hy ↦ (hsub₀ y hy).1)
    (fun y hy ↦ (hsub₁ y hy).1)
  have hml := mlTest_sum_le_growth hp hV hf hg hg1 (x := []) (k := 1) (Nat.zero_le 1) hpf
    (fun y hy ↦ ⟨List.nil_prefix, by
      rcases Finset.mem_union.mp hy with h₀ | h₁
      exacts [(hsub₀ y h₀).1.length_le, (hsub₁ y h₁).1.length_le]⟩) hL2
  rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj),
    heq₀, heq₁] at hml
  simpa [treeStep] using hml

private lemma schwKsPart_exists {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {f : List Bool → ℕ}
    (hf : ∀ x, f x ≤ criticalLevel V x) {g : ℕ → ℕ} (hg : IsGrowthFunction g)
    (hg2 : ∀ n, 2 ≤ g n) {μ : List Bool → ℕ → ℚ}
    (hμ : ∀ x ℓ, |p x - (μ x ℓ : ℝ)| ≤ (2 : ℝ)⁻¹ ^ ℓ)
    (hL2 : ∀ {p : List Bool → ℝ} (_hp : IsSeqDistribution p)
      {V : Set (List Bool × ℕ)} (_hV : IsMLSeqTestFor p V) {g : ℕ → ℕ} (_hg : IsGrowthFunction g)
      (x : List Bool) {k : ℕ} (_hxk : x.length ≤ k) {Y : Finset (List Bool)}
      (_hYpf : InformationTheory.IsPrefixFree (Y : Set (List Bool)))
      (_hYsub : ∀ y ∈ Y, x <+: y ∧ k ≤ y.length)
      [DecidablePred fun y : List Bool ↦ (y, g y.length) ∈ V],
      ∑ y ∈ Y with (y, g y.length) ∈ V, (g y.length : ℝ) * p y ≤
        ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k) :
    ∀ n : ℕ, ∀ x : List Bool, x.length = n →
      ∃ ks : List ℕ, ks ∈ schwKsPart μ f g x ∧ ks.length = x.length ∧
        (∀ j < x.length, j + 2 ≤ ks.getD j 1) ∧ 0 < (schwPairReal p f g x ks x.length).2
  | 0, x, hx => by
    have hnil : x = [] := List.eq_nil_of_length_eq_zero hx; subst hnil
    have hle := two_mul_self_add_one_inv_pow_le (g 1) (hg2 1)
    exact ⟨[], by simp [schwKsPart, schwKsRec], rfl, fun _ h ↦ by omega,
      by dsimp [schwPairReal]; linarith⟩
  | n + 1, x, hx => by
    cases x using List.reverseRecOn with | nil => simp at hx | append_singleton x₀ b =>
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hx
    obtain ⟨ks, hks_mem, hks_len, hks_ge, hks_pos⟩ :=
      schwKsPart_exists hp hV hf hg hg2 hμ hL2 n x₀ hx
    set r := (schwPairReal p f g x₀ ks x₀.length).2
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      ((growth_ratio_tendsto_zero hg).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r / 4)))
    obtain ⟨t₀, ht₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / 12)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    let a := K₀; let kwit := a + x₀.length + 2; let mwit := Nat.pair a t₀
    have hgk₀ : ((g kwit : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g kwit < r / 4 := hK₀ kwit (by omega)
    have ht₀' : (2 : ℝ)⁻¹ ^ (t₀ + 2) < r / 12 := lt_of_le_of_lt
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) ht₀
    have herr_wit := (abs_schwPairReal_sub_schwPairRat_le hμ f
      (isGrowthFunction_iff.mp hg).2.1 x₀ ks
      (fun j hj ↦ (hks_ge j hj).trans' (by omega)) t₀ x₀.length le_rfl hks_len.symm.le).2
    have hmwit : schwTotalRat μ f g x₀ ks mwit = true := by
      dsimp [schwTotalRat]; rw [Nat.unpair_pair]
      refine decide_eq_true ((Rat.cast_lt (K := ℝ)).mp ?_); push_cast [ratStep2]
      have := (abs_le.mp herr_wit).2; linarith
    obtain ⟨m₀, hm₀_mem, _⟩ := Nat.rfind_min' (p := schwTotalRat μ f g x₀ ks) hmwit
    have hm₀_true : schwTotalRat μ f g x₀ ks m₀ = true := by simpa using Nat.rfind_spec hm₀_mem
    let k := m₀.unpair.1 + x₀.length + 2; let t := m₀.unpair.2
    have hk_mem : k ∈ nextSchwKPart μ f g (x₀, ks) := Part.mem_map _ hm₀_mem
    have herr_m₀ := (abs_schwPairReal_sub_schwPairRat_le hμ f
      (isGrowthFunction_iff.mp hg).2.1 x₀ ks
      (fun j hj ↦ (hks_ge j hj).trans' (by omega)) t x₀.length le_rfl hks_len.symm.le).2
    have hgk_lt : ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k < r / 2 := by
      dsimp [schwTotalRat] at hm₀_true
      have hqR := Rat.cast_strictMono (K := ℝ) (of_decide_eq_true hm₀_true)
      push_cast [ratStep2] at hqR; have := (abs_le.mp herr_m₀).1
      have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (t + 2) := by positivity
      linarith
    refine ⟨ks ++ [k], ?_, by simp [hks_len], fun j hj ↦ ?_, ?_⟩
    · rw [schwKsPart_append]
      exact Part.mem_bind_iff.mpr ⟨ks, hks_mem, Part.mem_map _ hk_mem⟩
    · simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have : (ks ++ [k]).getD j 1 = ks.getD j 1 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < ks.length)]
        rw [this]; exact hks_ge j hlt
      · have : (ks ++ [k]).getD x₀.length 1 = k := by simp [List.getD_eq_getElem?_getD, hks_len]
        rw [this]; omega
    · rw [List.length_append, List.length_singleton]; dsimp [schwPairReal]
      have ht0 : (x₀ ++ [b]).take x₀.length = x₀ := List.take_left
      have hki : (ks ++ [k]).getD x₀.length 1 = k := by
        simp [List.getD_eq_getElem?_getD, hks_len]
      have hprev_eq : schwPairReal p f g (x₀ ++ [b]) (ks ++ [k]) x₀.length =
          schwPairReal p f g x₀ ks x₀.length := by
        rw [schwPairReal_append_ks f g _ ks k x₀.length hks_len.symm.le,
          ← schwPairReal_take_le f g (x₀ ++ [b]) ks x₀.length x₀.length le_rfl, ht0]
      rw [ht0, hki, hprev_eq]
      have hg1 : ∀ m, 1 ≤ g m := fun m ↦ (hg2 m).trans' (by omega)
      have hsum_le : treeStep p f g (x₀ ++ [false]) k + treeStep p f g (x₀ ++ [true]) k ≤
          (schwPairReal p f g x₀ ks x₀.length).1 +
            ((g (if x₀.length = 0 then 1 else (ks ++ [k]).getD (x₀.length - 1) 1) : ℝ) + 1) *
            (2 : ℝ)⁻¹ ^ g (if x₀.length = 0 then 1 else (ks ++ [k]).getD (x₀.length - 1) 1) := by
        rcases Nat.eq_zero_or_pos x₀.length with h0 | hpos
        · have hnil : x₀ = [] := List.eq_nil_of_length_eq_zero h0
          subst hnil; simpa [schwPairReal] using
            treeStep_nil_children_sum_le hp hV hf hg hg1 k hL2
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          have hj_lt : j < x₀.length := by omega
          have hget : (ks ++ [k]).getD (x₀.length - 1) 1 = ks.getD j 1 := by
            have : x₀.length - 1 = j := by omega
            rw [this]; simp [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : j < ks.length)]
          have hprev1 : (schwPairReal p f g x₀ ks x₀.length).1 =
              treeStep p f g x₀ (ks.getD j 1) := by
            rw [hj]; dsimp [schwPairReal]; rw [← Nat.succ_eq_add_one, ← hj, List.take_length]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne'), hget, hprev1]
          exact treeStep_children_sum_le hp hV hf hg hg1 x₀ (ks.getD j 1) k
            (by have := hks_ge j hj_lt; omega) hL2
      linarith

private noncomputable def schwKs (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (hdom : ∀ x, (schwKsPart μ f g x).Dom) (x : List Bool) : List ℕ :=
  (schwKsPart μ f g x).get (hdom x)

private lemma computable_schwKs {μ : List Bool → ℕ → ℚ} (hμ : Computable₂ μ)
    {f : List Bool → ℕ} (hf : Computable f) {g : ℕ → ℕ} (hg : Computable g)
    (hdom : ∀ x, (schwKsPart μ f g x).Dom) : Computable (schwKs μ f g hdom) :=
  (partrec_schwKsPart hμ hf hg).of_eq_tot fun x ↦ Part.get_mem (hdom x)

private lemma schwKs_append (μ : List Bool → ℕ → ℚ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (hdom : ∀ x, (schwKsPart μ f g x).Dom) (x : List Bool) :
    ∃ k : ℕ, schwKs μ f g hdom (x ++ [false]) = schwKs μ f g hdom x ++ [k] ∧
      schwKs μ f g hdom (x ++ [true]) = schwKs μ f g hdom x ++ [k] := by
  have hmem0 : schwKs μ f g hdom (x ++ [false]) ∈
      (schwKsPart μ f g x).bind fun ks ↦ (nextSchwKPart μ f g (x, ks)).map fun k ↦ ks ++ [k] := by
    rw [← schwKsPart_append]; exact Part.get_mem (hdom (x ++ [false]))
  have hmem1 : schwKs μ f g hdom (x ++ [true]) ∈
      (schwKsPart μ f g x).bind fun ks ↦ (nextSchwKPart μ f g (x, ks)).map fun k ↦ ks ++ [k] := by
    rw [← schwKsPart_append]; exact Part.get_mem (hdom (x ++ [true]))
  rcases Part.mem_bind_iff.mp hmem0 with ⟨ks0, hks0, hm0⟩
  rcases (Part.mem_map_iff _).mp hm0 with ⟨k0, hk0, heq0⟩
  rcases Part.mem_bind_iff.mp hmem1 with ⟨ks1, hks1, hm1⟩
  rcases (Part.mem_map_iff _).mp hm1 with ⟨k1, hk1, heq1⟩
  have hx := Part.get_mem (hdom x)
  have hks0e : ks0 = schwKs μ f g hdom x := Part.mem_unique hks0 hx
  have hks1e : ks1 = schwKs μ f g hdom x := Part.mem_unique hks1 hx
  rw [hks0e] at hk0 heq0
  rw [hks1e] at hk1 heq1
  have hk10 : k1 = k0 := Part.mem_unique hk1 hk0
  rw [hk10] at heq1
  exact ⟨k0, heq0.symm, heq1.symm⟩

private noncomputable def schwDist (p : List Bool → ℝ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    (ks : List Bool → List ℕ) (x : List Bool) : ℝ :=
  let pr := schwPairReal p f g x (ks x) x.length
  let kprev := if x.length = 0 then 1 else (ks x).getD (x.length - 1) 1
  pr.1 + ((g kprev : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g kprev + pr.2

private lemma schwDist_pos {p : List Bool → ℝ} (hp : IsPredictor p) (f : List Bool → ℕ)
    (g : ℕ → ℕ) (ks : List Bool → List ℕ) (x : List Bool)
    (hpos : 0 < (schwPairReal p f g x (ks x) x.length).2) : 0 < schwDist p f g ks x := by
  dsimp [schwDist]
  have h1 : 0 ≤ (schwPairReal p f g x (ks x) x.length).1 := by
    cases hx : x.length with | zero => simp [schwPairReal] | succ j =>
      dsimp [schwPairReal]; exact treeStep_nonneg hp f g _ _
  have h2 : 0 ≤ ((g (if x.length = 0 then 1 else (ks x).getD (x.length - 1) 1) : ℝ) + 1) *
      (2 : ℝ)⁻¹ ^ g (if x.length = 0 then 1 else (ks x).getD (x.length - 1) 1) := by positivity
  linarith

private lemma schwDist_append_sum (p : List Bool → ℝ) (f : List Bool → ℕ) (g : ℕ → ℕ)
    {μ : List Bool → ℕ → ℚ} (hdom : ∀ x, (schwKsPart μ f g x).Dom)
    (hlen : ∀ x, (schwKs μ f g hdom x).length = x.length) (x : List Bool) :
    schwDist p f g (schwKs μ f g hdom) (x ++ [false]) +
      schwDist p f g (schwKs μ f g hdom) (x ++ [true]) =
      schwDist p f g (schwKs μ f g hdom) x := by
  obtain ⟨k, h0, h1⟩ := schwKs_append μ f g hdom x
  have hstep : ∀ (b : Bool) (hb : schwKs μ f g hdom (x ++ [b]) = schwKs μ f g hdom x ++ [k]),
      let pr := schwPairReal p f g x (schwKs μ f g hdom x) x.length
      let kprev := if x.length = 0 then 1 else (schwKs μ f g hdom x).getD (x.length - 1) 1
      schwDist p f g (schwKs μ f g hdom) (x ++ [b]) =
        treeStep p f g (x ++ [b]) k + ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k +
          (pr.2 / 2 - ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k +
            (pr.1 + ((g kprev : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g kprev -
              treeStep p f g (x ++ [false]) k - treeStep p f g (x ++ [true]) k) / 2) := by
    intro b hb; dsimp [schwDist]; rw [hb, List.length_append, List.length_singleton]
    have ht1 : (x ++ [b]).take (x.length + 1) = x ++ [b] := by simp
    have ht0 : (x ++ [b]).take x.length = x := List.take_left
    have hki : (schwKs μ f g hdom x ++ [k]).getD x.length 1 = k := by
      simp [List.getD_eq_getElem?_getD, hlen x]
    have hkprev : (if x.length = 0 then 1 else (schwKs μ f g hdom x ++ [k]).getD (x.length - 1) 1)
        = (if x.length = 0 then 1 else (schwKs μ f g hdom x).getD (x.length - 1) 1) := by
      split_ifs with h0; · rfl
      · simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hlen x]; omega : x.length - 1 < _)]
    have hpr : schwPairReal p f g (x ++ [b]) (schwKs μ f g hdom x ++ [k]) x.length =
        schwPairReal p f g x (schwKs μ f g hdom x) x.length := by
      rw [schwPairReal_append_ks f g _ _ k x.length (hlen x).symm.le,
        ← schwPairReal_take_le f g (x ++ [b]) _ x.length x.length le_rfl, ht0]
    dsimp [schwPairReal]; rw [ht1, ht0, hki, hkprev, hpr]
  rw [hstep false h0, hstep true h1]; dsimp [schwDist]; ring

private lemma isSeqDistribution_schwDist {p : List Bool → ℝ} (hp : IsPredictor p)
    (f : List Bool → ℕ) (g : ℕ → ℕ) {μ : List Bool → ℕ → ℚ}
    (hdom : ∀ x, (schwKsPart μ f g x).Dom)
    (hlen : ∀ x, (schwKs μ f g hdom x).length = x.length)
    (hpos : ∀ x, 0 < (schwPairReal p f g x (schwKs μ f g hdom x) x.length).2) :
    IsSeqDistribution (schwDist p f g (schwKs μ f g hdom)) := by
  have hnn : ∀ x, 0 ≤ schwDist p f g (schwKs μ f g hdom) x :=
    fun x ↦ (schwDist_pos hp f g (schwKs μ f g hdom) x (hpos x)).le
  have hsum := schwDist_append_sum p f g hdom hlen
  have hnil : schwDist p f g (schwKs μ f g hdom) [] = 1 := by simp [schwDist, schwPairReal]
  have hle1 : ∀ x, schwDist p f g (schwKs μ f g hdom) x ≤ 1 := fun x ↦ by
    induction x using List.reverseRecOn with | nil => exact hnil.le | append_singleton x b ih =>
      cases b
      · linarith [hsum x, hnn (x ++ [true])]
      · linarith [hsum x, hnn (x ++ [false])]
  exact isSeqDistribution_iff.mpr ⟨isAdditivePredictor_iff.mpr
    ⟨isPredictor_iff.mpr ⟨fun x ↦ ⟨hnn x, hle1 x⟩, fun x ↦ (hsum x).le⟩, hsum⟩, hnil⟩

private lemma isRecursiveRealFn_schwDist {p : List Bool → ℝ} {μ : List Bool → ℕ → ℚ}
    (hμ_comp : Computable₂ μ) (hμ_err : ∀ x ℓ, |p x - (μ x ℓ : ℝ)| ≤ (2 : ℝ)⁻¹ ^ ℓ)
    {f : List Bool → ℕ} (hf_comp : Computable f) {g : ℕ → ℕ} (hg_comp : Computable g)
    (hg_mono : Monotone g) (hdom : ∀ x, (schwKsPart μ f g x).Dom)
    (hlen : ∀ x, (schwKs μ f g hdom x).length = x.length)
    (hge : ∀ x, ∀ j < x.length, j + 1 ≤ (schwKs μ f g hdom x).getD j 1) :
    IsRecursiveRealFn (schwDist p f g (schwKs μ f g hdom)) := by
  let kx := schwKs μ f g hdom
  let qx : List Bool → ℕ → ℚ := fun x ℓ ↦
    let L := (ℓ + 2) + 4 * schwMaxC g (kx x) + 4
    let qr := schwPairRat μ f g L x (kx x) x.length
    let kprev := if x.length = 0 then 1 else (kx x).getD (x.length - 1) 1
    qr.1 + ratStep2 g kprev + qr.2
  refine isRecursiveRealFn_iff.mpr ⟨qx, Computable₂.mk ?_, fun x ℓ ↦ ?_⟩
  · have hkx : Computable (fun q : List Bool × ℕ ↦ kx q.1) :=
      (computable_schwKs hμ_comp hf_comp hg_comp hdom).comp Computable.fst
    have hL : Computable (fun q : List Bool × ℕ ↦ (q.2 + 2) + 4 * schwMaxC g (kx q.1) + 4) :=
      Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2))
        (Primrec.nat_mul.to_comp.comp (Computable.const 4)
          ((computable_schwMaxC hg_comp).comp hkx))) (Computable.const 4)
    have hqr := (computable_schwPairRat hμ_comp hf_comp hg_comp).comp
      ((hL.pair Computable.fst).pair hkx)
    have hxlen : Computable (fun q : List Bool × ℕ ↦ q.1.length) :=
      Primrec.list_length.to_comp.comp Computable.fst
    have hkprev : Computable (fun q : List Bool × ℕ ↦
        if q.1.length = 0 then 1 else (kx q.1).getD (q.1.length - 1) 1) :=
      (Computable.cond (Primrec.eq.decide.to_comp.to₂.comp hxlen (Computable.const 0))
        (Computable.const 1) (computable_getD_one.comp hkx (Primrec.nat_sub.to_comp.comp
          hxlen (Computable.const 1)))).of_eq fun _ ↦ by simp only [Bool.cond_decide]
    exact Computability.computable_rat_add.comp (Computability.computable_rat_add.comp
      (Computable.fst.comp hqr) ((computable_ratStep2 hg_comp).comp hkprev))
      (Computable.snd.comp hqr)
  · have herr := abs_schwPairReal_sub_schwPairRat_le hμ_err f hg_mono x (kx x) (hge x) (ℓ + 2)
      x.length le_rfl (hlen x).symm.le
    dsimp [schwDist, qx]; push_cast [ratStep2]
    set pr := schwPairReal p f g x (kx x) x.length
    set qr := schwPairRat μ f g (ℓ + 2 + 4 * schwMaxC g (kx x) + 4) x (kx x) x.length
    rw [show ∀ b : ℝ, (pr.1 + b + pr.2) - ((qr.1 : ℝ) + b + (qr.2 : ℝ)) =
        (pr.1 - (qr.1 : ℝ)) + (pr.2 - (qr.2 : ℝ)) from fun _ ↦ by ring]
    have htri := abs_add_le (pr.1 - (qr.1 : ℝ)) (pr.2 - (qr.2 : ℝ))
    have hpow : (2 : ℝ)⁻¹ ^ (ℓ + 4) = (2 : ℝ)⁻¹ ^ ℓ * (2 : ℝ)⁻¹ ^ 4 := pow_add _ ℓ 4
    have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ ℓ := by positivity
    have hle : (2 : ℝ)⁻¹ ^ (ℓ + 4) / 4 + (2 : ℝ)⁻¹ ^ (ℓ + 4) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      rw [zpow_neg_nat, hpow]; norm_num; linarith
    linarith [herr.1, herr.2]

/-- Backward direction of **Theorem 10** (`main.tex:1314-1384`), parameterized by Lemma 2. -/
lemma isSchnorrRandomRel_of_isWeaklyOptimalFor_aux {p : List Bool → ℝ}
    (hp : IsRecursiveSeqDist p) {z : ℕ → Bool} (hopt : IsWeaklyOptimalFor p z)
    (hL2 : ∀ {p : List Bool → ℝ} (_hp : IsSeqDistribution p)
      {V : Set (List Bool × ℕ)} (_hV : IsMLSeqTestFor p V) {g : ℕ → ℕ} (_hg : IsGrowthFunction g)
      (x : List Bool) {k : ℕ} (_hxk : x.length ≤ k) {Y : Finset (List Bool)}
      (_hYpf : InformationTheory.IsPrefixFree (Y : Set (List Bool)))
      (_hYsub : ∀ y ∈ Y, x <+: y ∧ k ≤ y.length)
      [DecidablePred fun y : List Bool ↦ (y, g y.length) ∈ V],
      ∑ y ∈ Y with (y, g y.length) ∈ V, (g y.length : ℝ) * p y ≤
        ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k) :
    IsSchnorrRandomRel p z := by
  classical
  refine isSchnorrRandomRel_iff.mpr ?_
  rintro ⟨V, f, g, hV, hf_comp, hf_le, hg, hlim⟩
  obtain ⟨hp_dist, hp_rec⟩ := isRecursiveSeqDist_iff.mp hp
  obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp hp_rec
  obtain ⟨hg_comp, hg_mono, hg_unb⟩ := isGrowthFunction_iff.mp hg
  obtain ⟨c₀, hc₀_posE, hc₀_lt⟩ := EReal.exists_between_coe_real hlim
  have hc₀_pos : 0 < c₀ := EReal.coe_lt_coe_iff.mp hc₀_posE
  let K : ℕ := Nat.ceil (2 / c₀) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have h2K_lt : 2 / (K : ℝ) < c₀ := (div_lt_iff₀ (by positivity : (0 : ℝ) < K)).mpr <| by
    have h1 := (Nat.le_ceil (2 / c₀)).trans_lt (Nat.cast_lt.mpr (by omega : Nat.ceil (2 / c₀) < K))
    rwa [div_lt_iff₀ hc₀_pos, mul_comm] at h1
  let g' : ℕ → ℕ := fun n ↦ g n / K + 2
  have hg' : IsGrowthFunction g' := isGrowthFunction_iff.mpr
    ⟨Primrec.nat_add.to_comp.comp (Primrec.nat_div.to_comp.comp hg_comp (Computable.const K))
      (Computable.const 2), fun _ _ hab ↦ Nat.add_le_add_right (Nat.div_le_div_right (hg_mono hab))
        2, fun B ↦ let ⟨n, hn⟩ := hg_unb (K * B); ⟨n, Nat.le_add_right_of_le <|
          (Nat.le_div_iff_mul_le hK_pos).mpr (by linarith)⟩⟩
  have hg'2 : ∀ n, 2 ≤ g' n := fun n ↦ Nat.le_add_left 2 (g n / K)
  have hks_ex := schwKsPart_exists hp_dist hV hf_le hg' hg'2
    (fun x ℓ ↦ (hμ_err x ℓ).trans_eq (zpow_neg_nat ℓ)) hL2
  have hdom : ∀ x, (schwKsPart μ f g' x).Dom := fun x ↦ by
    obtain ⟨ks, hks, _⟩ := hks_ex x.length x rfl; exact Part.dom_iff_mem.mpr ⟨ks, hks⟩
  have hspec : ∀ x, let kx := schwKs μ f g' hdom x
      kx.length = x.length ∧ (∀ j < x.length, j + 2 ≤ kx.getD j 1) ∧
      0 < (schwPairReal p f g' x kx x.length).2 := fun x ↦ by
    obtain ⟨ks, hks, hlen, hge, hpos⟩ := hks_ex x.length x rfl
    have hkeq : schwKs μ f g' hdom x = ks := Part.mem_unique (Part.get_mem (hdom x)) hks
    dsimp only; rw [hkeq]; exact ⟨hlen, hge, hpos⟩
  let p' := schwDist p f g' (schwKs μ f g' hdom)
  have hp' : IsRecursiveSeqDist p' := isRecursiveSeqDist_iff.mpr
    ⟨isSeqDistribution_schwDist hp_dist.isPredictor f g' hdom (fun x ↦ (hspec x).1)
      (fun x ↦ (hspec x).2.2), isRecursiveRealFn_schwDist hμ_comp
      (fun x ℓ ↦ (hμ_err x ℓ).trans_eq (zpow_neg_nat ℓ)) hf_comp
      (isGrowthFunction_iff.mp hg').1 (isGrowthFunction_iff.mp hg').2.1 hdom
      (fun x ↦ (hspec x).1) (fun x j hj ↦ ((hspec x).2.1 j hj).trans' (by omega))⟩
  let h : ℕ → ℕ := fun n ↦ Nat.log2 (g' n)
  have hh : IsGrowthFunction h := isGrowthFunction_iff.mpr ⟨computable_nat_log2.comp
    (isGrowthFunction_iff.mp hg').1, nat_log2_mono.comp (isGrowthFunction_iff.mp hg').2.1,
    fun B ↦ let ⟨n, hn⟩ := (isGrowthFunction_iff.mp hg').2.2 (2 ^ B); ⟨n,
      (Nat.le_log2 (by have := hg'2 n; omega)).mpr hn⟩⟩
  have hfreq_raw := frequently_lt_of_lt_limsup (by isBoundedDefault) hc₀_lt
  obtain ⟨N₀, hN₀⟩ := hg_unb (2 * K)
  have hfreq1 : ∃ᶠ n in atTop, (1 : EReal) ≤
      (wordRedundancyEReal p' (Computability.prefixWord z n) -
        wordRedundancyEReal p (Computability.prefixWord z n)) / ((h n : ℝ) : EReal) := by
    refine (hfreq_raw.and_eventually (eventually_atTop.mpr ⟨max 1 N₀, fun _ h ↦ h⟩)).mono
      fun n ⟨hlt, hn⟩ ↦ ?_
    let x := Computability.prefixWord z n
    have hlenx : x.length = n := Computability.length_prefixWord z n
    have hgn_ge : 2 * K ≤ g n := hN₀.trans (hg_mono (le_trans (le_max_right _ _) hn))
    have hgn_pos : 0 < (g n : ℝ) := by exact_mod_cast (by omega : 0 < g n)
    rw [← EReal.coe_div, EReal.coe_lt_coe_iff, lt_div_iff₀ hgn_pos] at hlt
    have hg'_le_fx : g' x.length ≤ f x := by
      have h1 : (g' n : ℝ) ≤ (2 : ℝ) * (g n / K : ℕ) := by
        dsimp [g']; have : 2 ≤ g n / K := (Nat.le_div_iff_mul_le hK_pos).mpr (by linarith)
        exact_mod_cast (by omega : g n / K + 2 ≤ 2 * (g n / K))
      have h2 : (2 : ℝ) * (g n / K : ℕ) ≤ 2 * ((g n : ℝ) / K) :=
        mul_le_mul_of_nonneg_left (Nat.cast_div_le) (by positivity)
      have h3 : 2 * ((g n : ℝ) / K) < c₀ * (g n : ℝ) := by
        rw [← mul_div_assoc, mul_comm (2 : ℝ) (g n : ℝ), mul_div_assoc]
        exact (mul_lt_mul_of_pos_left h2K_lt hgn_pos).trans_eq (mul_comm _ _)
      have h4 : (g' n : ℝ) < (f x : ℝ) := by linarith
      rw [hlenx]; exact_mod_cast h4.le
    have hself_le : (g' n : ℝ) * p x ≤ p' x := by
      have h1n : 1 ≤ n := (le_max_left 1 N₀).trans hn
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1n)
      have hj_lt : j < x.length := by rw [hlenx]; omega
      have hk_ge : x.length + 1 ≤ (schwKs μ f g' hdom x).getD j 1 := by
        have := (hspec x).2.1 j hj_lt; omega
      have hp1_ge : (g' x.length : ℝ) * p x ≤
          (schwPairReal p f g' x (schwKs μ f g' hdom x) x.length).1 := by
        have hlen_eq : x.length = j + 1 := by omega
        have : (schwPairReal p f g' x (schwKs μ f g' hdom x) x.length).1 =
            treeStep p f g' x ((schwKs μ f g' hdom x).getD j 1) := by
          conv_lhs =>
            rw [hlen_eq]; dsimp [schwPairReal]
            rw [show x.take (j + 1) = x by rw [← hlen_eq, List.take_length]]
        rw [this]; exact self_le_treeMaxWeight f g' x (by omega) hg'_le_fx
      have hp2_nn (k : ℕ) : 0 ≤ ((g' k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g' k := by positivity
      have hp3_pos := (hspec x).2.2
      have := hp2_nn (if x.length = 0 then 1 else (schwKs μ f g' hdom x).getD (x.length - 1) 1)
      dsimp [p', schwDist] at *; rw [hlenx] at *; linarith
    have hp'_pos : 0 < p' x := schwDist_pos hp_dist.isPredictor f g' _ x (hspec x).2.2
    have hhn_pos : 0 < (h n : ℝ) := by
      have : 1 ≤ h n := (Nat.le_log2 (by have := hg'2 n; omega)).mpr (hg'2 n)
      exact_mod_cast this
    by_cases hpx : p x ≤ 0
    · rw [wordRedundancyEReal_def (p := p), ite_eq_left_iff.mpr (fun h ↦ absurd hpx h),
        wordRedundancyEReal_eq_coe_of_pos hp'_pos]
      simp only [← EReal.coe_add]
      rw [EReal.sub_bot (EReal.coe_ne_bot _),
        EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hhn_pos) (EReal.coe_ne_top _)]
      exact le_top
    · push Not at hpx
      rw [wordRedundancyEReal_eq_coe_of_pos hp'_pos, wordRedundancyEReal_eq_coe_of_pos hpx]
      simp only [← EReal.coe_add]; rw [← EReal.coe_sub, ← EReal.coe_div, EReal.coe_one.symm,
        EReal.coe_le_coe_iff, le_div_iff₀ hhn_pos, one_mul]
      have hpow_le : (2 : ℝ) ^ h n ≤ (g' n : ℝ) := by
        exact_mod_cast Nat.log2_self_le (by have := hg'2 n; omega)
      have hmul_le : (2 : ℝ) ^ h n * p x ≤ p' x :=
        (mul_le_mul_of_nonneg_right hpow_le hpx.le).trans hself_le
      have hlog_le : (h n : ℝ) ≤ Real.logb 2 (p' x / p x) :=
        (Real.le_logb_iff_rpow_le one_lt_two (div_pos hp'_pos hpx)).mpr
          ((le_div_iff₀ hpx).mpr (by simpa [Real.rpow_natCast] using hmul_le))
      rw [Real.logb_div hp'_pos.ne' hpx.ne'] at hlog_le; linarith
  have h1_le : (1 : EReal) ≤ limsup (fun n ↦
      (wordRedundancyEReal p' (Computability.prefixWord z n) -
        wordRedundancyEReal p (Computability.prefixWord z n)) / ((h n : ℝ) : EReal)) atTop :=
    le_limsup_of_frequently_le hfreq1
  have hle0 := (isWeaklyOptimalFor_iff.mp hopt).2 p' h hp' hh
  exact absurd (lt_of_lt_of_le (by norm_num : (0 : EReal) < 1) (h1_le.trans hle0)) (lt_irrefl _)

end Papers.arxiv_2401_13066
