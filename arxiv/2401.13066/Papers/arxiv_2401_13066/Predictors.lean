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

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.ComputableAnalysis.RepresentedSpace
public import Papers.arxiv_2401_13066.Defs

import Mathlib.Tactic

/-!
# Section 2 (Part I): Predictors, Distributions, and Recursive Extensions

Formalizes the basic predictor and distribution lemmas together with Theorem 1 of Lenhart K.
Schubert, *Predictability and Randomness* (`arXiv:2401.13066v1`), Section 2:

- Basic properties of predictors and sequential probability distributions (`IsPredictor.nonneg`,
  `IsPredictor.le_one`, `IsPredictor.children_sum_le`, `IsPredictor.append_singleton_le`,
  `IsPredictor.mono_prefix`, `IsSeqDistribution.isPredictor`, `IsSeqDistribution.children_sum_eq`,
  `IsSeqDistribution.nil_eq_one`, `isSeqDistribution_uniformDistribution`,
  `IsSeqDistribution.add_sum_prefixFlip_eq_one`, `IsPredictor.add_sum_prefixFlip_le_one`).
- **Theorem 1(a)** (`incrementable_seqDist_isRecursive`): every incrementable sequential
  probability distribution is recursive.
- **Theorem 1(b)** (`recursivePredictor_exists_seqDist_ge`): every recursive predictor can be
  increased to a recursive sequential probability distribution.

## Source correspondence

- `main.tex`:
  - Predictors and distributions (`main.tex:442-462`)
  - Theorem 1 (`main.tex:494-512`)
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology

/-! ### Basic Predictor and Distribution Lemmas -/

lemma IsPredictor.nonneg {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) : 0 ≤ p x :=
  ((isPredictor_iff.mp hp).1 x).1

lemma IsPredictor.le_one {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) : p x ≤ 1 :=
  ((isPredictor_iff.mp hp).1 x).2

lemma IsPredictor.children_sum_le {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) :
    p (x ++ [false]) + p (x ++ [true]) ≤ p x :=
  (isPredictor_iff.mp hp).2 x

lemma IsPredictor.append_singleton_le {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool)
    (b : Bool) : p (x ++ [b]) ≤ p x := by
  cases b
  · linarith [hp.children_sum_le x, hp.nonneg (x ++ [true])]
  · linarith [hp.children_sum_le x, hp.nonneg (x ++ [false])]

lemma IsPredictor.mono_prefix {p : List Bool → ℝ} (hp : IsPredictor p) {u v : List Bool}
    (huv : u <+: v) : p v ≤ p u := by
  obtain ⟨t, rfl⟩ := huv
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [← List.append_assoc]
    exact (hp.append_singleton_le (u ++ t) b).trans ih

lemma IsSeqDistribution.isPredictor {p : List Bool → ℝ} (hp : IsSeqDistribution p) :
    IsPredictor p :=
  (isAdditivePredictor_iff.mp (isSeqDistribution_iff.mp hp).1).1

lemma IsSeqDistribution.children_sum_eq {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    (x : List Bool) : p (x ++ [false]) + p (x ++ [true]) = p x :=
  (isAdditivePredictor_iff.mp (isSeqDistribution_iff.mp hp).1).2 x

lemma IsSeqDistribution.nil_eq_one {p : List Bool → ℝ} (hp : IsSeqDistribution p) : p [] = 1 :=
  (isSeqDistribution_iff.mp hp).2

lemma isSeqDistribution_uniformDistribution : IsSeqDistribution uniformDistribution := by
  refine isSeqDistribution_iff.mpr ⟨isAdditivePredictor_iff.mpr
    ⟨isPredictor_iff.mpr ⟨fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩, fun x ↦ ?_⟩, ?_⟩
  · rw [uniformDistribution_apply]
    positivity
  · rw [uniformDistribution_apply]
    exact pow_le_one₀ (by positivity) (by norm_num)
  · simp only [uniformDistribution_apply, List.length_append, List.length_singleton, pow_succ']
    linarith
  · simp only [uniformDistribution_apply, List.length_append, List.length_singleton, pow_succ']
    ring
  · simp only [uniformDistribution_apply, List.length_nil, pow_zero]

/-- Exact telescoping identity for a sequential distribution:
`p x + ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) = 1`. -/
lemma IsSeqDistribution.add_sum_prefixFlip_eq_one {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    (x : List Bool) :
    p x + ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) = 1 := by
  induction x using List.reverseRecOn with
  | nil => simp [hp.nil_eq_one]
  | append_singleton x b ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_Icc_succ_top (by omega)]
    have hsplit : ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip (x ++ [b]) i) =
        ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      simp [List.take_append_of_le_length hi.2]
    have hlast : prefixFlip (x ++ [b]) (x.length + 1) = x ++ [!b] := by
      rw [prefixFlip_def, show (x.length + 1 : ℕ) = (x ++ [b]).length by simp, List.take_length,
        flipLast_append_singleton]
    rw [hsplit, hlast]
    have hsum : p (x ++ [b]) + p (x ++ [!b]) = p x := by
      cases b
      · simpa using hp.children_sum_eq x
      · simp only [Bool.not_true]; linarith [hp.children_sum_eq x]
    linarith

/-- For any predictor `p`, `p x + ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) ≤ 1`. -/
lemma IsPredictor.add_sum_prefixFlip_le_one {p : List Bool → ℝ} (hp : IsPredictor p)
    (x : List Bool) :
    p x + ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) ≤ 1 := by
  induction x using List.reverseRecOn with
  | nil => simpa using hp.le_one []
  | append_singleton x b ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_Icc_succ_top (by omega)]
    have hsplit : ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip (x ++ [b]) i) =
        ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      simp [List.take_append_of_le_length hi.2]
    have hlast : prefixFlip (x ++ [b]) (x.length + 1) = x ++ [!b] := by
      rw [prefixFlip_def, show (x.length + 1 : ℕ) = (x ++ [b]).length by simp, List.take_length,
        flipLast_append_singleton]
    rw [hsplit, hlast]
    have hsum : p (x ++ [b]) + p (x ++ [!b]) ≤ p x := by
      cases b
      · simpa using hp.children_sum_le x
      · simp only [Bool.not_true]; linarith [hp.children_sum_le x]
    linarith

/-! ### Theorem 1: Incrementable Distributions and Recursive Extensions -/

private lemma computable_flipLast : Computable flipLast := by
  have hstep : Primrec (fun p : List Bool × (Bool × (List Bool × List Bool)) ↦
      if p.2.2.1 = [] then [!p.2.1] else p.2.1 :: p.2.2.2) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const ([] : List Bool)))
      (Primrec.list_cons.comp (Primrec.not.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const ([] : List Bool)))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hp : Primrec flipLast := by
    refine (Primrec.list_rec Primrec.id (Primrec.const ([] : List Bool)) hstep.to₂).of_eq
      fun x ↦ ?_
    induction x with
    | nil => simp [flipLast_nil]
    | cons b xs ih =>
      cases xs
      · simp [flipLast_singleton]
      · rw [flipLast_def]
        dsimp only
        rw [← ih]
        simp only [id_eq, reduceCtorEq, ↓reduceIte]
  exact hp.to_comp

private lemma computable_prefixFlip : Computable₂ prefixFlip :=
  Computable₂.mk <|
    (computable_flipLast.comp
      (Primrec.list_take.to_comp.comp Computable.snd Computable.fst)).of_eq fun ab ↦
      (prefixFlip_apply ab.1 ab.2).symm

private lemma computable_rat_range_sum {α : Type*} [Primcodable α] {f : α → ℕ}
    {g : α → ℕ → ℚ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ ∑ j ∈ Finset.range (f a), g a j := by
  refine (Computable.nat_rec hf (Computable.const 0)
    (Computability.computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a ↦ ?_
  induction f a with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, ← ih]

private lemma computable_rat_Icc_sum {α : Type*} [Primcodable α] {f : α → ℕ}
    {g : α → ℕ → ℚ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ ∑ i ∈ Finset.Icc 1 (f a), g a i := by
  have h := computable_rat_range_sum hf (g := fun a j ↦ g a (j + 1))
    (hg.comp Computable.fst (Computable.succ.comp Computable.snd)).to₂
  refine h.of_eq fun a ↦ ?_
  induction f a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Theorem 1(a)** (`main.tex:494-506`): Every incrementable sequential probability
distribution is recursive. -/
theorem incrementable_seqDist_isRecursive {p : List Bool → ℝ}
    (hp : IsSeqDistribution p) (hinc : IsIncrementable p) : IsRecursiveSeqDist p := by
  refine isRecursiveSeqDist_iff.mpr ⟨hp, ?_⟩
  obtain ⟨g, hg⟩ := isIncrementable_iff.mp hinc
  obtain ⟨hg_comp, _, hg_mono, hg_tend⟩ := underlies_iff.mp hg
  let low : List Bool × ℕ → ℚ := g
  let up : List Bool × ℕ → ℚ := fun xn ↦
    1 - ∑ i ∈ Finset.Icc 1 xn.1.length, g (prefixFlip xn.1 i, xn.2)
  have hup_comp : Computable up :=
    Computability.computable_rat_sub.comp (Computable.const 1) <|
      computable_rat_Icc_sum (Primrec.list_length.to_comp.comp Computable.fst)
        (hg_comp.comp ((computable_prefixFlip.comp
          (Computable.fst.comp Computable.fst) Computable.snd).pair
          (Computable.snd.comp Computable.fst))).to₂
  have hlow_le : ∀ x n, (low (x, n) : ℝ) ≤ p x := fun x n ↦
    ge_of_tendsto (hg_tend x)
      (eventually_atTop.mpr ⟨n, fun _ hnm ↦ by exact_mod_cast hg_mono x hnm⟩)
  have hup_ge : ∀ x n, p x ≤ (up (x, n) : ℝ) := fun x n ↦ by
    have hsum : (∑ i ∈ Finset.Icc 1 x.length, (g (prefixFlip x i, n) : ℝ)) ≤
        ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) :=
      Finset.sum_le_sum fun i _ ↦ hlow_le (prefixFlip x i) n
    have hid := hp.add_sum_prefixFlip_eq_one x
    simp only [up, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
    linarith
  have hup_tend : ∀ x : List Bool, Tendsto (fun n : ℕ ↦ (up (x, n) : ℝ)) atTop (𝓝 (p x)) := by
    intro x
    have hid : p x = 1 - ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) := by
      linarith [hp.add_sum_prefixFlip_eq_one x]
    rw [hid]
    simp only [up, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
    exact tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun i _ ↦ hg_tend (prefixFlip x i))
  have hex : ∀ xℓ : List Bool × ℕ,
      ∃ n : ℕ, up (xℓ.1, n) - low (xℓ.1, n) ≤ (2 : ℚ)⁻¹ ^ (xℓ.2 + 1) := by
    intro ⟨x, ℓ⟩
    have ht : Tendsto (fun n : ℕ ↦ (up (x, n) : ℝ) - (low (x, n) : ℝ)) atTop (𝓝 0) := by
      simpa using (hup_tend x).sub (hg_tend x)
    obtain ⟨n, hn⟩ :=
      (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (ℓ + 1)))).exists
    exact ⟨n, Rat.cast_le (K := ℝ).mp (by push_cast; exact hn.le)⟩
  have hpred : ComputablePred fun xℓn : (List Bool × ℕ) × ℕ ↦
      up (xℓn.1.1, xℓn.2) - low (xℓn.1.1, xℓn.2) ≤ (2 : ℚ)⁻¹ ^ (xℓn.1.2 + 1) := by
    let mapFn : (List Bool × ℕ) × ℕ → ℚ × ℚ := fun xℓn ↦
      (up (xℓn.1.1, xℓn.2) - low (xℓn.1.1, xℓn.2), (2 : ℚ)⁻¹ ^ (xℓn.1.2 + 1))
    have hmap : Computable mapFn :=
      (Computability.computable_rat_sub.comp
          (hup_comp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
          (hg_comp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))).pair
        (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
          (Computable.succ.comp (Computable.snd.comp Computable.fst)))
    obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp Computability.computablePred_rat_le
    refine ComputablePred.computable_iff.mpr ⟨fun xℓn ↦ f (mapFn xℓn), hf.comp hmap, ?_⟩
    funext xℓn
    exact congrArg (fun p : (ℚ × ℚ) → Prop ↦ p (mapFn xℓn)) hfeq
  let idx : List Bool × ℕ → ℕ := fun xℓ ↦ Nat.find (hex xℓ)
  have hidx_comp : Computable idx := Computable.find hpred hex
  refine isRecursiveRealFn_iff.mpr ⟨fun x ℓ ↦ low (x, idx (x, ℓ)),
    Computable₂.mk (hg_comp.comp (Computable.fst.pair hidx_comp)), fun x ℓ ↦ ?_⟩
  have hspec : (up (x, idx (x, ℓ)) : ℝ) - (low (x, idx (x, ℓ)) : ℝ) ≤ (2 : ℝ)⁻¹ ^ (ℓ + 1) := by
    have hq := Rat.cast_le (K := ℝ).mpr (Nat.find_spec (hex (x, ℓ)))
    push_cast at hq
    exact hq
  have hlo := hlow_le x (idx (x, ℓ))
  have hup := hup_ge x (idx (x, ℓ))
  have hpow : ((2 : ℝ)⁻¹ ^ (ℓ + 1)) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow, pow_succ]
    have hle : ((2 : ℝ)⁻¹ ^ ℓ) * (2 : ℝ)⁻¹ ≤ ((2 : ℝ)⁻¹ ^ ℓ) * 1 :=
      mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    simpa using hle
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Auxiliary recursive extension function `p'` from Theorem 1(b), defined by recursion on word
length: `p'([]) = 1`, `p'(x0) = p'(x) - p(x1)`, `p'(x1) = p(x1)`. -/
private noncomputable def extDistOfPredictor (p : List Bool → ℝ) (x : List Bool) : ℝ :=
  if h : x = [] then 1
  else
    have : x.dropLast.length < x.length := by
      rw [List.length_dropLast]
      exact Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos
    if x.getLast h then p x else extDistOfPredictor p x.dropLast - p (x.dropLast ++ [true])
termination_by x.length

private lemma extDistOfPredictor_nil (p : List Bool → ℝ) : extDistOfPredictor p [] = 1 := by
  simp [extDistOfPredictor]

private lemma extDistOfPredictor_append_true (p : List Bool → ℝ) (x : List Bool) :
    extDistOfPredictor p (x ++ [true]) = p (x ++ [true]) := by
  rw [extDistOfPredictor]; simp

private lemma extDistOfPredictor_append_false (p : List Bool → ℝ) (x : List Bool) :
    extDistOfPredictor p (x ++ [false]) = extDistOfPredictor p x - p (x ++ [true]) := by
  rw [extDistOfPredictor]; simp

private lemma le_extDistOfPredictor {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) :
    p x ≤ extDistOfPredictor p x := by
  induction x using List.reverseRecOn with
  | nil => simpa [extDistOfPredictor_nil] using hp.le_one []
  | append_singleton x b ih =>
    cases b
    · rw [extDistOfPredictor_append_false]
      linarith [hp.children_sum_le x]
    · rw [extDistOfPredictor_append_true]

private lemma extDistOfPredictor_nonneg {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) :
    0 ≤ extDistOfPredictor p x :=
  (hp.nonneg x).trans (le_extDistOfPredictor hp x)

private lemma extDistOfPredictor_le_one {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) :
    extDistOfPredictor p x ≤ 1 := by
  induction x using List.reverseRecOn with
  | nil => simp [extDistOfPredictor_nil]
  | append_singleton x b ih =>
    cases b
    · rw [extDistOfPredictor_append_false]
      linarith [hp.nonneg (x ++ [true])]
    · rw [extDistOfPredictor_append_true]
      exact hp.le_one _

private lemma isSeqDistribution_extDistOfPredictor {p : List Bool → ℝ} (hp : IsPredictor p) :
    IsSeqDistribution (extDistOfPredictor p) := by
  refine isSeqDistribution_iff.mpr ⟨isAdditivePredictor_iff.mpr
    ⟨isPredictor_iff.mpr ⟨fun x ↦ ⟨extDistOfPredictor_nonneg hp x, extDistOfPredictor_le_one hp x⟩,
      fun x ↦ ?_⟩, fun x ↦ ?_⟩, extDistOfPredictor_nil p⟩
  · rw [extDistOfPredictor_append_false, extDistOfPredictor_append_true]; linarith
  · rw [extDistOfPredictor_append_false, extDistOfPredictor_append_true]; ring

private def extDistApprox (μ : List Bool → ℕ → ℚ) (x : List Bool) (m : ℕ) : ℚ :=
  if h : x = [] then 1
  else
    have : x.dropLast.length < x.length := by
      rw [List.length_dropLast]
      exact Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos
    if x.getLast h then μ x m else extDistApprox μ x.dropLast m - μ (x.dropLast ++ [true]) m
termination_by x.length

private lemma extDistApprox_nil (μ : List Bool → ℕ → ℚ) (m : ℕ) :
    extDistApprox μ [] m = 1 := by simp [extDistApprox]

private lemma extDistApprox_append_true (μ : List Bool → ℕ → ℚ) (x : List Bool) (m : ℕ) :
    extDistApprox μ (x ++ [true]) m = μ (x ++ [true]) m := by
  rw [extDistApprox]; simp

private lemma extDistApprox_append_false (μ : List Bool → ℕ → ℚ) (x : List Bool) (m : ℕ) :
    extDistApprox μ (x ++ [false]) m = extDistApprox μ x m - μ (x ++ [true]) m := by
  rw [extDistApprox]; simp

private def extDistApproxStep (μ : List Bool → ℕ → ℚ) (x : List Bool) (m : ℕ)
    (k : ℕ) (acc : ℚ) : ℚ :=
  let pre := x.take k
  if x.getD k false then μ (pre ++ [true]) m else acc - μ (pre ++ [true]) m

private lemma extDistApprox_eq_rec (μ : List Bool → ℕ → ℚ) (x : List Bool) (m : ℕ) :
    extDistApprox μ x m =
      @Nat.rec (fun _ ↦ ℚ) (1 : ℚ) (fun k acc ↦ extDistApproxStep μ x m k acc) x.length := by
  induction x using List.reverseRecOn with
  | nil => simp [extDistApprox_nil]
  | append_singleton x b ih =>
    have hrec : ∀ k ≤ x.length,
        @Nat.rec (fun _ ↦ ℚ) (1 : ℚ) (fun j acc ↦ extDistApproxStep μ (x ++ [b]) m j acc) k =
          @Nat.rec (fun _ ↦ ℚ) (1 : ℚ) (fun j acc ↦ extDistApproxStep μ x m j acc) k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hk
        have hj : j < x.length := hk
        have htake : (x ++ [b]).take j = x.take j := List.take_append_of_le_length hj.le
        have hget : (x ++ [b]).getD j false = x.getD j false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
        change extDistApproxStep μ (x ++ [b]) m j
            (@Nat.rec (fun _ ↦ ℚ) (1 : ℚ)
              (fun j acc ↦ extDistApproxStep μ (x ++ [b]) m j acc) j) =
          extDistApproxStep μ x m j
            (@Nat.rec (fun _ ↦ ℚ) (1 : ℚ) (fun j acc ↦ extDistApproxStep μ x m j acc) j)
        rw [ihj hj.le]
        simp only [extDistApproxStep, htake, hget]
    rw [List.length_append, List.length_singleton]
    change extDistApprox μ (x ++ [b]) m =
      extDistApproxStep μ (x ++ [b]) m x.length
        (@Nat.rec (fun _ ↦ ℚ) (1 : ℚ) (fun j acc ↦ extDistApproxStep μ (x ++ [b]) m j acc)
          x.length)
    rw [hrec x.length le_rfl, ← ih]
    simp only [extDistApproxStep, List.take_append_of_le_length le_rfl]
    have hget : (x ++ [b]).getD x.length false = b := by simp [List.getD_eq_getElem?_getD]
    rw [hget]
    cases b
    · simp [extDistApprox_append_false]
    · simp [extDistApprox_append_true]

private lemma computable_extDistApprox {μ : List Bool → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ (extDistApprox μ) := by
  have hstep : Computable fun z : (List Bool × ℕ) × (ℕ × ℚ) ↦
      extDistApproxStep μ z.1.1 z.1.2 z.2.1 z.2.2 := by
    have hpre : Computable fun z : (List Bool × ℕ) × (ℕ × ℚ) ↦ z.1.1.take z.2.1 :=
      Primrec.list_take.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.fst.comp Computable.fst)
    have hget : Computable fun z : (List Bool × ℕ) × (ℕ × ℚ) ↦ z.1.1.getD z.2.1 false :=
      Primrec.option_getD.to_comp.comp
        (Primrec.list_getElem?.to_comp.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (Computable.const false)
    have hval : Computable fun z : (List Bool × ℕ) × (ℕ × ℚ) ↦
        μ (z.1.1.take z.2.1 ++ [true]) z.1.2 :=
      hμ.comp (Primrec.list_append.to_comp.comp hpre (Computable.const [true]))
        (Computable.snd.comp Computable.fst)
    refine (Computable.cond hget hval
      (Computability.computable_rat_sub.comp (Computable.snd.comp Computable.snd) hval)).of_eq
      fun z ↦ ?_
    simp only [extDistApproxStep, Bool.cond_eq_ite]
  have hrec := Computable.nat_rec (Primrec.list_length.to_comp.comp Computable.fst)
    (Computable.const (1 : ℚ)) hstep.to₂
  exact Computable₂.mk <| hrec.of_eq fun xm ↦ (extDistApprox_eq_rec μ xm.1 xm.2).symm

private lemma abs_extDistOfPredictor_sub_extDistApprox_le {p : List Bool → ℝ}
    {μ : List Bool → ℕ → ℚ}
    (hμ : ∀ x ℓ, |p x - (μ x ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)))
    (x : List Bool) (m : ℕ) :
    |extDistOfPredictor p x - (extDistApprox μ x m : ℝ)| ≤
      (x.length : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
  induction x using List.reverseRecOn with
  | nil => simp [extDistOfPredictor_nil, extDistApprox_nil]
  | append_singleton x b ih =>
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    cases b
    · rw [extDistOfPredictor_append_false, extDistApprox_append_false, Rat.cast_sub]
      have htri : |(extDistOfPredictor p x - p (x ++ [true])) -
            ((extDistApprox μ x m : ℝ) - (μ (x ++ [true]) m : ℝ))| ≤
          |extDistOfPredictor p x - (extDistApprox μ x m : ℝ)| +
            |p (x ++ [true]) - (μ (x ++ [true]) m : ℝ)| := by
        simpa [sub_sub_sub_comm] using
          abs_sub (extDistOfPredictor p x - (extDistApprox μ x m : ℝ))
            (p (x ++ [true]) - (μ (x ++ [true]) m : ℝ))
      have h1 := hμ (x ++ [true]) m
      linarith
    · rw [extDistOfPredictor_append_true, extDistApprox_append_true]
      have h1 := hμ (x ++ [true]) m
      have hnn : (0 : ℝ) ≤ (x.length : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by positivity
      linarith

/-- **Theorem 1(b)** (`main.tex:495-512`): Every recursive predictor can be increased to a
recursive sequential probability distribution. -/
theorem recursivePredictor_exists_seqDist_ge {p : List Bool → ℝ} (hp : IsRecursivePredictor p) :
    ∃ p' : List Bool → ℝ, IsRecursiveSeqDist p' ∧ ∀ x : List Bool, p x ≤ p' x := by
  obtain ⟨hp_pred, hp_rec⟩ := isRecursivePredictor_iff.mp hp
  obtain ⟨μ, hμ_comp, hμ_spec⟩ := isRecursiveRealFn_iff.mp hp_rec
  refine ⟨extDistOfPredictor p,
    isRecursiveSeqDist_iff.mpr ⟨isSeqDistribution_extDistOfPredictor hp_pred,
      isRecursiveRealFn_iff.mpr ⟨fun x ℓ ↦ extDistApprox μ x (ℓ + x.length), ?_, fun x ℓ ↦ ?_⟩⟩,
    le_extDistOfPredictor hp_pred⟩
  · exact Computable₂.mk <| (computable_extDistApprox hμ_comp).comp Computable.fst
      (Primrec.nat_add.to_comp.comp Computable.snd
        (Primrec.list_length.to_comp.comp Computable.fst))
  · have hbound := abs_extDistOfPredictor_sub_extDistApprox_le hμ_spec x (ℓ + x.length)
    refine hbound.trans ?_
    have hpow : (x.length : ℝ) ≤ (2 : ℝ) ^ x.length := by
      exact_mod_cast x.length.lt_two_pow_self.le
    calc (x.length : ℝ) * (2 : ℝ) ^ (-((ℓ + x.length : ℕ) : ℤ))
        ≤ (2 : ℝ) ^ x.length * (2 : ℝ) ^ (-((ℓ + x.length : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2 : ℝ) ^ (-(ℓ : ℤ)) := by
          rw [← zpow_natCast (2 : ℝ) x.length, ← zpow_add₀ (by norm_num)]
          congr 1; omega

/-- Pointwise bridge: every incrementable function `f : List Bool → ℝ` takes left-computable real
values `Computability.IsLeftComputableReal (f x)`. -/
lemma IsIncrementable.isLeftComputableReal {f : List Bool → ℝ} (hf : IsIncrementable f)
    (x : List Bool) : Computability.IsLeftComputableReal (f x) := by
  obtain ⟨g, hg⟩ := isIncrementable_iff.mp hf
  obtain ⟨hg_comp, _, hg_mono, hg_tend⟩ := underlies_iff.mp hg
  exact Computability.isLeftComputableReal_iff.mpr
    ⟨fun n ↦ g (x, n), hg_comp.comp ((Computable.const x).pair Computable.id),
      hg_mono x, hg_tend x⟩

/-- Equivalence between `IsRecursiveRealFn f` and
`Weihrauch.Representation.natRep`-to-`cauchyRepReal` computability of
`fun n ↦ f (Computability.binaryWordEquiv n)`. -/
theorem isRecursiveRealFn_iff_isComputableMap (f : List Bool → ℝ) :
    IsRecursiveRealFn f ↔
      let seq : ℕ → ℝ := fun n ↦ f (Computability.binaryWordEquiv n)
      Computability.IsComputableMap Weihrauch.Representation.natRep Computability.cauchyRepReal
        seq := by
  dsimp only
  rw [isRecursiveRealFn_iff, Computability.isComputableMap_nat_cauchyRepReal_iff]
  constructor
  · rintro ⟨μ, hμ_comp, hμ_spec⟩
    refine ⟨fun n ℓ ↦ μ (Computability.binaryWordEquiv n) ℓ, ?_, fun n ℓ ↦
      hμ_spec (Computability.binaryWordEquiv n) ℓ⟩
    exact Computable₂.mk <| hμ_comp.comp
      (Computability.computable_binaryWordEquiv.comp Computable.fst) Computable.snd
  · rintro ⟨ν, hν_comp, hν_spec⟩
    refine ⟨fun x ℓ ↦ ν (Computability.binaryWordEquiv.symm x) ℓ, ?_, fun x ↦ ?_⟩
    · exact Computable₂.mk <| hν_comp.comp
        (Computability.computable_binaryWordEquiv_symm.comp Computable.fst) Computable.snd
    · simpa using hν_spec (Computability.binaryWordEquiv.symm x)

/-- Pointwise bridge: every recursive real function `f : List Bool → ℝ` takes computable real
values `Computability.cauchyRepReal.IsComputablePoint (f x)`. -/
lemma IsRecursiveRealFn.isComputablePoint {f : List Bool → ℝ} (hf : IsRecursiveRealFn f)
    (x : List Bool) : Computability.cauchyRepReal.IsComputablePoint (f x) := by
  let seq : ℕ → ℝ := fun n ↦ f (Computability.binaryWordEquiv n)
  have hmap : Computability.IsComputableMap Weihrauch.Representation.natRep
      Computability.cauchyRepReal seq := (isRecursiveRealFn_iff_isComputableMap f).mp hf
  have hpt := hmap.isComputablePoint_apply
    (Weihrauch.Representation.isComputablePoint_natRep (Computability.binaryWordEquiv.symm x))
  simpa [seq] using hpt

end Papers.arxiv_2401_13066
