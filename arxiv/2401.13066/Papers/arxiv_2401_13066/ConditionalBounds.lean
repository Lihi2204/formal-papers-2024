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

import Mathlib.Tactic

/-!
# Section 2 (Part II): Conditional Probability Bounds and Positive-Denominator Approachability

Formalizes Theorems 2 and 3 (positive-denominator part) of Lenhart K. Schubert,
*Predictability and Randomness* (`arXiv:2401.13066v1`), Section 2:

- **Theorem 2** (`condProb_bounds_of_predictor_le_seqDist`,
  `condLowerBound_attained_of_predictor`, `condUpperBound_attained_of_predictor`,
  `condProb_bounds_sharp`): sharpest conditional probability bounds
  `condLowerBound p v w ≤ p'(vw)/p'(v) ≤ condUpperBound p v w` and attaining
  distributions `p'`, `p''`.
- **Theorem 3(a)** (`condLowerBound_incrementable`): for any incrementable predictor `p`,
  `condLowerBound p v w` is approachable from below via a computable nondecreasing sequence.
- **Theorem 3(b)** (`condUpperBound_decrementable`): for any incrementable predictor `p`,
  `condUpperBound p v w` is approachable from above via a computable nonincreasing sequence
  whenever the denominator `1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)` is positive.
- **Theorem 4 inductive identity** (`condProb2_append_singleton`):
  `condProb2 p x (y ++ [w]) = condProb2 p x y * condProb2 p (x ++ y) [w]` whenever `p (x ++ y) ≠ 0`.
- **Non-vacuity** (`condProb_bounds_nonvacuity`): unconditional witness that all hypotheses of
  Theorem 2 and Theorem 3(b) hold simultaneously on a concrete non-degenerate pair `(p, p')`.

Zero-denominator counterexamples for Theorem 3 and Theorem 4 are formalized in
`Papers.arxiv_2401_13066.ConditionalCounterexamples`.

## Source correspondence

- `main.tex`:
  - Theorem 2 (`main.tex:564-616`)
  - Theorem 3 (`main.tex:619-632`)
  - Theorem 4 inductive identity (`main.tex:655`)
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology

/-! ### Private Computability and Summation Helpers -/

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

/-! ### Theorem 2: Sharpest Conditional Probability Bounds -/

private lemma prefixFlip_append_left_eq {u w : List Bool} {i : ℕ} (hi : i ≤ u.length) :
    prefixFlip (u ++ w) i = prefixFlip u i := by
  simp [List.take_append_of_le_length hi]

private lemma sum_prefixFlip_append_eq {p : List Bool → ℝ} (v w : List Bool) :
    ∑ i ∈ Finset.Icc 1 (v ++ w).length, p (prefixFlip (v ++ w) i) =
      (∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)) +
        ∑ i ∈ Finset.Icc (v.length + 1) (v ++ w).length, p (prefixFlip (v ++ w) i) := by
  have hs : Finset.Icc 1 (v ++ w).length =
      Finset.Icc 1 v.length ∪ Finset.Icc (v.length + 1) (v ++ w).length := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, List.length_append]
    omega
  have hdisj : Disjoint (Finset.Icc 1 v.length) (Finset.Icc (v.length + 1) (v ++ w).length) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  rw [hs, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [prefixFlip_append_left_eq hi.2]

private lemma condDenom_nonneg {p : List Bool → ℝ} (hp : IsPredictor p) (v : List Bool) :
    0 ≤ 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) := by
  linarith [hp.add_sum_prefixFlip_le_one v, hp.nonneg v]

/-- **Theorem 2 (bounds)** (`main.tex:564-570`): For any predictor `p` and any sequential
distribution `p'` dominating `p` (`∀ y, p y ≤ p' y`), for all `v` and `w`,
`condLowerBound p v w ≤ p'(vw) / p'(v) ≤ condUpperBound p v w`. -/
theorem condProb_bounds_of_predictor_le_seqDist {p p' : List Bool → ℝ}
    (hp : IsPredictor p) (hp' : IsSeqDistribution p') (hle : ∀ y : List Bool, p y ≤ p' y)
    (v w : List Bool) :
    condLowerBound p v w ≤ p' (v ++ w) / p' v ∧
      p' (v ++ w) / p' v ≤ condUpperBound p v w := by
  have hp'v_nonneg : 0 ≤ p' v := hp'.isPredictor.nonneg v
  have hp'vw_nonneg : 0 ≤ p' (v ++ w) := hp'.isPredictor.nonneg (v ++ w)
  have hsum_v : ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) ≤
      ∑ i ∈ Finset.Icc 1 v.length, p' (prefixFlip v i) :=
    Finset.sum_le_sum fun i _ ↦ hle (prefixFlip v i)
  have hid_v := hp'.add_sum_prefixFlip_eq_one v
  have hid_vw := hp'.add_sum_prefixFlip_eq_one (v ++ w)
  have hden_le : p' v ≤ 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) := by linarith
  have hden_nonneg : 0 ≤ 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) :=
    condDenom_nonneg hp v
  have htail_le : ∑ i ∈ Finset.Icc (v.length + 1) (v ++ w).length, p (prefixFlip (v ++ w) i) ≤
      p' v - p' (v ++ w) := by
    have hsum_tail :
        ∑ i ∈ Finset.Icc (v.length + 1) (v ++ w).length, p (prefixFlip (v ++ w) i) ≤
          ∑ i ∈ Finset.Icc (v.length + 1) (v ++ w).length, p' (prefixFlip (v ++ w) i) :=
      Finset.sum_le_sum fun i _ ↦ hle (prefixFlip (v ++ w) i)
    have hid_split := hid_vw
    rw [sum_prefixFlip_append_eq] at hid_split
    linarith
  by_cases hv0 : p' v = 0
  · have hvw0 : p' (v ++ w) = 0 := by
      have := hp'.isPredictor.mono_prefix (List.prefix_append v w)
      linarith [hp'.isPredictor.nonneg (v ++ w)]
    have hpvw0 : p (v ++ w) = 0 := by linarith [hp.nonneg (v ++ w), hle (v ++ w)]
    simp only [hv0, div_zero, condLowerBound_def, hpvw0, zero_div, le_refl, true_and]
    rw [condUpperBound_def]
    exact div_nonneg (by linarith [hp.add_sum_prefixFlip_le_one (v ++ w), hp.nonneg (v ++ w)])
      hden_nonneg
  · have hv_pos : 0 < p' v := lt_of_le_of_ne hp'v_nonneg (Ne.symm hv0)
    have hden_pos : 0 < 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) :=
      lt_of_lt_of_le hv_pos hden_le
    refine ⟨?_, ?_⟩
    · rw [condLowerBound_def]
      calc p (v ++ w) / (1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i))
          ≤ p' (v ++ w) / (1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)) :=
            div_le_div_of_nonneg_right (hle (v ++ w)) hden_pos.le
        _ ≤ p' (v ++ w) / p' v :=
            div_le_div_of_nonneg_left hp'vw_nonneg hv_pos hden_le
    · rw [condUpperBound_def, sum_prefixFlip_append_eq]
      set Dv := 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)
      set T := ∑ i ∈ Finset.Icc (v.length + 1) (v ++ w).length, p (prefixFlip (v ++ w) i)
      have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ hp.nonneg (prefixFlip (v ++ w) i)
      have hvw_le_v : p' (v ++ w) ≤ p' v := hp'.isPredictor.mono_prefix (List.prefix_append v w)
      have hDv_sub : Dv - T = 1 -
          ((∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)) + T) := by ring
      rw [← hDv_sub, div_le_div_iff₀ hv_pos hden_pos]
      have hprod1 : T * Dv ≤ (p' v - p' (v ++ w)) * Dv :=
        mul_le_mul_of_nonneg_right htail_le hden_nonneg
      have hprod2 : 0 ≤ p' (v ++ w) * T := mul_nonneg hp'vw_nonneg hT_nn
      nlinarith

private lemma flipLast_eq_append_not {u : List Bool} (hu : u ≠ []) :
    ∃ (pre : List Bool) (b : Bool), u = pre ++ [b] ∧ flipLast u = pre ++ [!b] := by
  induction u using List.reverseRecOn with
  | nil => exact False.elim (hu rfl)
  | append_singleton pre b _ => exact ⟨pre, b, rfl, flipLast_append_singleton pre b⟩

private lemma flipLast_not_prefix_self {u v : List Bool} (hu : u ≠ []) (huv : u <+: v) :
    ¬ flipLast u <+: v := by
  intro hfl
  obtain ⟨pre, b, rfl, hfeq⟩ := flipLast_eq_append_not hu
  rw [hfeq] at hfl
  have h1 := List.prefix_iff_eq_take.mp huv
  have h2 := List.prefix_iff_eq_take.mp hfl
  have hget1 : v[pre.length]? = some b := by
    have := congrArg (fun l : List Bool ↦ l[pre.length]?) h1
    simp only [List.getElem?_append_right (le_rfl), Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_take, List.length_append, List.length_singleton, Nat.lt_add_one,
      ↓reduceIte] at this
    exact this.symm
  have hget2 : v[pre.length]? = some (!b) := by
    have := congrArg (fun l : List Bool ↦ l[pre.length]?) h2
    simp only [List.getElem?_append_right (le_rfl), Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_take, List.length_append, List.length_singleton, Nat.lt_add_one,
      ↓reduceIte] at this
    exact this.symm
  rw [hget1] at hget2
  cases b <;> simp at hget2

/-- Complete distribution extension preserving custom values on
`{x | x.dropLast <+: z ∧ x.dropLast ≠ z}`. -/
private noncomputable def treeSplitExt (p : List Bool → ℝ) (z : List Bool) (rv : List Bool → ℝ)
    (x : List Bool) : ℝ :=
  if h : x = [] then 1
  else
    have : x.dropLast.length < x.length := by
      rw [List.length_dropLast]
      exact Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos
    if x.dropLast <+: z ∧ x.dropLast ≠ z then rv x
    else if x.getLast h then p x
    else treeSplitExt p z rv x.dropLast - p (x.dropLast ++ [true])
termination_by x.length

private lemma treeSplitExt_nil (p : List Bool → ℝ) (z : List Bool) (rv : List Bool → ℝ) :
    treeSplitExt p z rv [] = 1 := by simp [treeSplitExt]

private lemma treeSplitExt_append_of_strict_prefix (p : List Bool → ℝ) {z x : List Bool}
    (rv : List Bool → ℝ) (hx : x <+: z ∧ x ≠ z) (b : Bool) :
    treeSplitExt p z rv (x ++ [b]) = rv (x ++ [b]) := by rw [treeSplitExt]; simp [hx]

private lemma treeSplitExt_append_true_of_not_strict_prefix (p : List Bool → ℝ) {z x : List Bool}
    (rv : List Bool → ℝ) (hx : ¬ (x <+: z ∧ x ≠ z)) :
    treeSplitExt p z rv (x ++ [true]) = p (x ++ [true]) := by rw [treeSplitExt]; simp [hx]

private lemma treeSplitExt_append_false_of_not_strict_prefix (p : List Bool → ℝ) {z x : List Bool}
    (rv : List Bool → ℝ) (hx : ¬ (x <+: z ∧ x ≠ z)) :
    treeSplitExt p z rv (x ++ [false]) = treeSplitExt p z rv x - p (x ++ [true]) := by
  rw [treeSplitExt]; simp [hx]

private lemma strict_prefix_of_prefix_ne {z x : List Bool} (hx_ne : x ≠ []) (hxz : x <+: z) :
    x.dropLast <+: z ∧ x.dropLast ≠ z := by
  refine ⟨(List.dropLast_prefix x).trans hxz, fun h ↦ ?_⟩
  have h1 := hxz.length_le
  have h2 : x.dropLast.length = z.length := congrArg List.length h
  rw [List.length_dropLast] at h2; have := List.length_pos_of_ne_nil hx_ne; omega

private lemma treeSplitExt_eq_rv_of_prefix {p : List Bool → ℝ} {z x : List Bool}
    (rv : List Bool → ℝ) (hrv_nil : rv [] = 1) (hxz : x <+: z) :
    treeSplitExt p z rv x = rv x := by
  by_cases hx0 : x = []
  · subst hx0; simp [treeSplitExt_nil, hrv_nil]
  · obtain ⟨pre, b, rfl⟩ : ∃ pre b, x = pre ++ [b] := by
      induction x using List.reverseRecOn with
      | nil => exact False.elim (hx0 rfl)
      | append_singleton pre b _ => exact ⟨pre, b, rfl⟩
    have hsp := strict_prefix_of_prefix_ne hx0 hxz
    simp only [List.dropLast_concat] at hsp
    exact treeSplitExt_append_of_strict_prefix p rv hsp b

private lemma treeSplitExt_spec {p : List Bool → ℝ} (hp : IsPredictor p)
    {z : List Bool} (rv : List Bool → ℝ) (hrv_nil : rv [] = 1)
    (hrv_ge : ∀ x b, x <+: z → x ≠ z → p (x ++ [b]) ≤ rv (x ++ [b]))
    (hrv_sum : ∀ x, x <+: z → x ≠ z → rv (x ++ [false]) + rv (x ++ [true]) = rv x)
    (hrv_le_one : ∀ x b, x <+: z → x ≠ z → rv (x ++ [b]) ≤ 1) :
    IsSeqDistribution (treeSplitExt p z rv) ∧ ∀ x : List Bool, p x ≤ treeSplitExt p z rv x := by
  have hge : ∀ x : List Bool, p x ≤ treeSplitExt p z rv x := fun x ↦ by
    induction x using List.reverseRecOn with
    | nil => rw [treeSplitExt_nil]; exact hp.le_one []
    | append_singleton x b _ =>
      by_cases hx : x <+: z ∧ x ≠ z
      · rw [treeSplitExt_append_of_strict_prefix p rv hx b]; exact hrv_ge x b hx.1 hx.2
      · cases b
        · rw [treeSplitExt_append_false_of_not_strict_prefix p rv hx]
          linarith [hp.children_sum_le x]
        · rw [treeSplitExt_append_true_of_not_strict_prefix p rv hx]
  have hadd : ∀ x : List Bool,
      treeSplitExt p z rv (x ++ [false]) + treeSplitExt p z rv (x ++ [true]) =
        treeSplitExt p z rv x := fun x ↦ by
    by_cases hx : x <+: z ∧ x ≠ z
    · rw [treeSplitExt_append_of_strict_prefix p rv hx false,
        treeSplitExt_append_of_strict_prefix p rv hx true,
        treeSplitExt_eq_rv_of_prefix rv hrv_nil hx.1]
      exact hrv_sum x hx.1 hx.2
    · rw [treeSplitExt_append_false_of_not_strict_prefix p rv hx,
        treeSplitExt_append_true_of_not_strict_prefix p rv hx]; ring
  have hbounds : ∀ x : List Bool, 0 ≤ treeSplitExt p z rv x ∧ treeSplitExt p z rv x ≤ 1 :=
    fun x ↦ by
      refine ⟨(hp.nonneg x).trans (hge x), ?_⟩
      induction x using List.reverseRecOn with
      | nil => simp [treeSplitExt_nil]
      | append_singleton x b _ =>
        by_cases hx : x <+: z ∧ x ≠ z
        · rw [treeSplitExt_append_of_strict_prefix p rv hx b]; exact hrv_le_one x b hx.1 hx.2
        · cases b
          · rw [treeSplitExt_append_false_of_not_strict_prefix p rv hx]
            linarith [hp.nonneg (x ++ [true])]
          · rw [treeSplitExt_append_true_of_not_strict_prefix p rv hx]; exact hp.le_one _
  refine ⟨isSeqDistribution_iff.mpr ⟨isAdditivePredictor_iff.mpr
    ⟨isPredictor_iff.mpr ⟨hbounds, fun x ↦ (hadd x).le⟩, hadd⟩, treeSplitExt_nil p z rv⟩, hge⟩

private noncomputable def targetRV (p : List Bool → ℝ) (z : List Bool) (endZ endFlz : ℝ)
    (x : List Bool) : ℝ :=
  if x = z then endZ
  else if x = flipLast z then endFlz
  else if x <+: z then 1 - ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i)
  else p x

private lemma targetRV_spec {p : List Bool → ℝ} (hp : IsPredictor p) {z : List Bool} (hz : z ≠ [])
    {endZ endFlz : ℝ} (hendZ : p z ≤ endZ) (hendFlz : p (flipLast z) ≤ endFlz)
    (hendSum : endZ + endFlz = 1 - ∑ i ∈ Finset.Icc 1 (z.length - 1), p (prefixFlip z i)) :
    ∃ p' : List Bool → ℝ, IsSeqDistribution p' ∧ (∀ x : List Bool, p x ≤ p' x) ∧
      p' z = endZ ∧ ∀ v : List Bool, v <+: z → v ≠ z →
        p' v = 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) := by
  let rv := targetRV p z endZ endFlz
  have hflz_ne_z : flipLast z ≠ z := fun h ↦
    flipLast_not_prefix_self hz (List.prefix_refl z) (by rw [h])
  have hrv_nil : rv [] = 1 := by
    have hflz_ne_nil : flipLast z ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [length_flipLast, List.length_nil] at this
      exact hz (List.length_eq_zero_iff.mp this)
    simp [rv, targetRV, hz.symm, hflz_ne_nil.symm]
  have hrv_self : rv z = endZ := by simp [rv, targetRV]
  have hrv_flz : rv (flipLast z) = endFlz := by simp [rv, targetRV, hflz_ne_z]
  have hrv_pre : ∀ x : List Bool, x <+: z → x ≠ z →
      rv x = 1 - ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) := by
    intro x hxz hxne
    have hx_ne_flz : x ≠ flipLast z := fun h ↦
      flipLast_not_prefix_self hz (List.prefix_refl z) (by rw [← h]; exact hxz)
    simp [rv, targetRV, hxne, hx_ne_flz, hxz]
  have hge_xb : ∀ (x : List Bool) (b : Bool), x <+: z → x ≠ z → p (x ++ [b]) ≤ rv (x ++ [b]) := by
    intro x b _ _
    by_cases heqz : x ++ [b] = z
    · rwa [heqz, hrv_self]
    · by_cases hflz : x ++ [b] = flipLast z
      · rwa [hflz, hrv_flz]
      · by_cases hpre : x ++ [b] <+: z
        · rw [hrv_pre _ hpre heqz]
          linarith [hp.add_sum_prefixFlip_le_one (x ++ [b])]
        · have : rv (x ++ [b]) = p (x ++ [b]) := by simp [rv, targetRV, heqz, hflz, hpre]
          rw [this]
  have hsum : ∀ x : List Bool, x <+: z → x ≠ z →
      rv (x ++ [false]) + rv (x ++ [true]) = rv x := by
    intro x hxz hxne
    have ⟨t, ht⟩ := hxz
    have ht_ne : t ≠ [] := by intro h0; rw [h0, List.append_nil] at ht; exact hxne ht
    obtain ⟨c, t', rfl⟩ := List.exists_cons_of_ne_nil ht_ne
    have hpre_c : x ++ [c] <+: z :=
      ⟨t', by rw [← ht, List.append_assoc, List.cons_append, List.nil_append]⟩
    have hnot_notc : ¬ x ++ [!c] <+: z := by
      rw [← flipLast_append_singleton]
      exact flipLast_not_prefix_self (by simp) hpre_c
    have hx_val := hrv_pre x hxz hxne
    by_cases heqz : x ++ [c] = z
    · have hz_eq : z = x ++ [c] := heqz.symm
      have hflz : x ++ [!c] = flipLast z := by rw [hz_eq, flipLast_append_singleton]
      have hxlen : z.length - 1 = x.length := by
        have := congrArg List.length hz_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hsum_eq : ∑ i ∈ Finset.Icc 1 (z.length - 1), p (prefixFlip z i) =
          ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) := by
        rw [hxlen]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [hz_eq, prefixFlip_append_left_eq hi.2]
      have heq_c : rv (x ++ [c]) + rv (x ++ [!c]) = rv x := by
        rw [heqz, hrv_self, hflz, hrv_flz, hx_val, hendSum, hsum_eq]
      cases c
      · simpa only [Bool.not_false] using heq_c
      · simp only [Bool.not_true] at heq_c; linarith
    · have hnot_flz : x ++ [!c] ≠ flipLast z := by
        intro h
        obtain ⟨pre, d, rfl, hfd⟩ := flipLast_eq_append_not hz
        rw [hfd] at h
        have hdrop : x = pre := by simpa using congrArg List.dropLast h
        have hrev := congrArg List.reverse h
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons.injEq] at hrev
        have hcd : c = d := by cases c <;> cases d <;> simp_all
        rw [← hdrop, ← hcd] at heqz
        exact heqz rfl
      have hnez_notc : x ++ [!c] ≠ z := fun h ↦ hnot_notc (h ▸ List.prefix_refl z)
      have hvnotc : rv (x ++ [!c]) = p (x ++ [!c]) := by
        simp [rv, targetRV, hnez_notc, hnot_flz, hnot_notc]
      have hsum_step : ∑ i ∈ Finset.Icc 1 (x ++ [c]).length, p (prefixFlip (x ++ [c]) i) =
          (∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i)) + p (x ++ [!c]) := by
        rw [List.length_append, List.length_singleton, Finset.sum_Icc_succ_top (by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          exact congrArg p (prefixFlip_append_left_eq hi.2)
        · rw [prefixFlip_apply]
          have htake : List.take (x.length + 1) (x ++ [c]) = x ++ [c] :=
            List.take_of_length_le (by simp)
          rw [htake, flipLast_append_singleton]
      have heq_c : rv (x ++ [c]) + rv (x ++ [!c]) = rv x := by
        rw [hrv_pre _ hpre_c heqz, hvnotc, hx_val, hsum_step]; ring
      cases c
      · simpa only [Bool.not_false] using heq_c
      · simp only [Bool.not_true] at heq_c; linarith
  have hle_one : ∀ x b, x <+: z → x ≠ z → rv (x ++ [b]) ≤ 1 := by
    intro x b hxz hxne
    have h2 := hge_xb x (!b) hxz hxne
    have hsum_eq := hsum x hxz hxne
    have hle1_x : rv x ≤ 1 := by
      rw [hrv_pre x hxz hxne]
      have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 x.length, p (prefixFlip x i) :=
        Finset.sum_nonneg fun i _ ↦ hp.nonneg _
      linarith
    have hnn_other : 0 ≤ rv (x ++ [!b]) := (hp.nonneg _).trans h2
    cases b
    · simp only [Bool.not_false] at hnn_other; linarith
    · simp only [Bool.not_true] at hnn_other; linarith
  obtain ⟨hp'_dist, hp'_ge⟩ := treeSplitExt_spec hp rv hrv_nil hge_xb hsum hle_one
  refine ⟨treeSplitExt p z rv, hp'_dist, hp'_ge, ?_, fun v hv hvne ↦ ?_⟩
  · rw [treeSplitExt_eq_rv_of_prefix rv hrv_nil (List.prefix_refl z), hrv_self]
  · rw [treeSplitExt_eq_rv_of_prefix rv hrv_nil hv, hrv_pre v hv hvne]

private lemma append_ne_nil_and_split {p : List Bool → ℝ} (v w : List Bool) (hw : w ≠ []) :
    v ++ w ≠ [] ∧ v ≠ v ++ w ∧
      ∑ i ∈ Finset.Icc 1 (v ++ w).length, p (prefixFlip (v ++ w) i) =
        (∑ i ∈ Finset.Icc 1 ((v ++ w).length - 1), p (prefixFlip (v ++ w) i)) +
          p (flipLast (v ++ w)) := by
  have hz : v ++ w ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_nil] at this
    exact hw (List.length_eq_zero_iff.mp (by omega))
  have hv_ne : v ≠ v ++ w := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append] at this
    exact hw (List.length_eq_zero_iff.mp (by omega))
  refine ⟨hz, hv_ne, ?_⟩
  have hlen : 1 ≤ (v ++ w).length := List.length_pos_of_ne_nil hz
  have hsucc : (v ++ w).length - 1 + 1 = (v ++ w).length := by omega
  conv_lhs => rw [← hsucc]
  rw [Finset.sum_Icc_succ_top (by omega)]
  congr 1
  rw [prefixFlip_apply, hsucc, List.take_length]

/-- **Theorem 2 (lower bound attainment)** (`main.tex:573-580`): For any predictor `p` and
any `v`, `w` (with `w` nonempty), there exists a sequential distribution `p' ≥ p` attaining
`p'(vw) / p'(v) = condLowerBound p v w`. -/
theorem condLowerBound_attained_of_predictor {p : List Bool → ℝ} (hp : IsPredictor p)
    (v w : List Bool) (hw : w ≠ []) :
    ∃ p' : List Bool → ℝ, IsSeqDistribution p' ∧ (∀ x : List Bool, p x ≤ p' x) ∧
      p' (v ++ w) / p' v = condLowerBound p v w := by
  obtain ⟨hz, hv_ne, hsum_split⟩ := append_ne_nil_and_split (p := p) v w hw
  have hendFlz : p (flipLast (v ++ w)) ≤
      1 - ∑ i ∈ Finset.Icc 1 ((v ++ w).length - 1), p (prefixFlip (v ++ w) i) - p (v ++ w) := by
    linarith [hp.add_sum_prefixFlip_le_one (v ++ w)]
  obtain ⟨p', hp'_dist, hp'_ge, hp'_z, hp'_pre⟩ :=
    targetRV_spec hp hz le_rfl hendFlz (by ring)
  refine ⟨p', hp'_dist, hp'_ge, ?_⟩
  rw [hp'_z, hp'_pre v (List.prefix_append v w) hv_ne, condLowerBound_def]

/-- **Theorem 2 (upper bound attainment)** (`main.tex:573-580`): For any predictor `p` and
any `v`, `w` (with `w` nonempty), there exists a sequential distribution `p'' ≥ p` attaining
`p''(vw) / p''(v) = condUpperBound p v w`. -/
theorem condUpperBound_attained_of_predictor {p : List Bool → ℝ} (hp : IsPredictor p)
    (v w : List Bool) (hw : w ≠ []) :
    ∃ p'' : List Bool → ℝ, IsSeqDistribution p'' ∧ (∀ x : List Bool, p x ≤ p'' x) ∧
      p'' (v ++ w) / p'' v = condUpperBound p v w := by
  obtain ⟨hz, hv_ne, hsum_split⟩ := append_ne_nil_and_split (p := p) v w hw
  have hendZ : p (v ++ w) ≤
      1 - ∑ i ∈ Finset.Icc 1 (v ++ w).length, p (prefixFlip (v ++ w) i) := by
    linarith [hp.add_sum_prefixFlip_le_one (v ++ w)]
  obtain ⟨p'', hp''_dist, hp''_ge, hp''_z, hp''_pre⟩ :=
    targetRV_spec hp hz hendZ le_rfl (by linarith)
  refine ⟨p'', hp''_dist, hp''_ge, ?_⟩
  rw [hp''_z, hp''_pre v (List.prefix_append v w) hv_ne, condUpperBound_def]

/-- **Theorem 2 (combined sharpness)** (`main.tex:573-580`): For any predictor `p` and any
`v`, `w` (with `w` nonempty), there exist sequential distributions `p' ≥ p` and `p'' ≥ p`
attaining the lower and upper bounds `condLowerBound p v w` and `condUpperBound p v w`. -/
theorem condProb_bounds_sharp {p : List Bool → ℝ} (hp : IsPredictor p)
    (v w : List Bool) (hw : w ≠ []) :
    ∃ p' p'' : List Bool → ℝ,
      IsSeqDistribution p' ∧ IsSeqDistribution p'' ∧
      (∀ x : List Bool, p x ≤ p' x) ∧ (∀ x : List Bool, p x ≤ p'' x) ∧
      p' (v ++ w) / p' v = condLowerBound p v w ∧
      p'' (v ++ w) / p'' v = condUpperBound p v w := by
  obtain ⟨p', hp'_dist, hp'_ge, hp'_eq⟩ := condLowerBound_attained_of_predictor hp v w hw
  obtain ⟨p'', hp''_dist, hp''_ge, hp''_eq⟩ := condUpperBound_attained_of_predictor hp v w hw
  exact ⟨p', p'', hp'_dist, hp''_dist, hp'_ge, hp''_ge, hp'_eq, hp''_eq⟩

/-! ### Theorem 3: Approachability of Conditional Probability Bounds -/

private lemma computable_rat_le_decide {α : Type*} [Primcodable α] {f₁ f₂ : α → ℚ}
    (hf₁ : Computable f₁) (hf₂ : Computable f₂) :
    Computable fun x ↦ decide (f₁ x ≤ f₂ x) := by
  obtain ⟨flt, hflt, hflt_eq⟩ :=
    ComputablePred.computable_iff.mp Computability.computablePred_rat_le
  refine (hflt.comp (hf₁.pair hf₂)).of_eq fun x ↦ ?_
  have h := congrArg (fun pred : ℚ × ℚ → Prop ↦ pred (f₁ x, f₂ x)) hflt_eq
  dsimp only at h
  by_cases hx : f₁ x ≤ f₂ x
  · have hflt_true : flt (f₁ x, f₂ x) = true := h ▸ hx
    simp [hx, hflt_true]
  · have hflt_false : flt (f₁ x, f₂ x) = false := by
      cases hb : flt (f₁ x, f₂ x) <;> simp_all
    simp [hx, hflt_false]

private lemma computable_rat_min_one {α : Type*} [Primcodable α] {f : α → ℚ} (hf : Computable f) :
    Computable fun x ↦ min (1 : ℚ) (f x) := by
  refine (Computable.cond (computable_rat_le_decide (Computable.const 1) hf)
    (Computable.const 1) hf).of_eq fun x ↦ ?_
  rw [Bool.cond_eq_ite]
  by_cases h1 : (1 : ℚ) ≤ f x
  · simp [h1]
  · simp [h1, min_eq_right (le_of_not_ge h1)]

private lemma computable_prefixFlip_compl_sum {gp : List Bool × ℕ → ℚ} (hgp : Computable gp) :
    Computable fun vn : List Bool × ℕ ↦
      1 - ∑ i ∈ Finset.Icc 1 vn.1.length, gp (prefixFlip vn.1 i, vn.2) :=
  Computability.computable_rat_sub.comp (Computable.const 1) <|
    computable_rat_Icc_sum (Primrec.list_length.to_comp.comp Computable.fst)
      (hgp.comp ((computable_prefixFlip.comp
        (Computable.fst.comp Computable.fst) Computable.snd).pair
        (Computable.snd.comp Computable.fst))).to₂

private lemma sum_prefixFlip_append_rat (gp : List Bool × ℕ → ℚ) (v w : List Bool) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (v ++ w).length, gp (prefixFlip (v ++ w) i, n) =
      (∑ i ∈ Finset.Icc 1 v.length, gp (prefixFlip v i, n)) +
        ∑ i ∈ Finset.Icc (v.length + 1) (v ++ w).length, gp (prefixFlip (v ++ w) i, n) := by
  have hs : Finset.Icc 1 (v ++ w).length =
      Finset.Icc 1 v.length ∪ Finset.Icc (v.length + 1) (v ++ w).length := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, List.length_append]; omega
  have hdisj : Disjoint (Finset.Icc 1 v.length) (Finset.Icc (v.length + 1) (v ++ w).length) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hs, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [prefixFlip_append_left_eq hi.2]

/-- **Theorem 3(a)** (`main.tex:619-627`): If `p` is an incrementable predictor, then the
conditional lower bound `condLowerBound p v w` is approachable from below via a computable
`[0, 1]`-valued sequence nondecreasing in `n`. -/
theorem condLowerBound_incrementable {p : List Bool → ℝ} (hp : IsIncrementablePredictor p) :
    ∃ g : (List Bool × List Bool) × ℕ → ℚ,
      Computable g ∧
      (∀ (v w : List Bool) (n : ℕ), 0 ≤ g ((v, w), n) ∧ g ((v, w), n) ≤ 1) ∧
      (∀ v w : List Bool, Monotone fun n : ℕ ↦ g ((v, w), n)) ∧
      (∀ v w : List Bool,
        Tendsto (fun n : ℕ ↦ (g ((v, w), n) : ℝ)) atTop (𝓝 (condLowerBound p v w))) := by
  obtain ⟨hp_pred, hp_inc⟩ := isIncrementablePredictor_iff.mp hp
  obtain ⟨gp, hgp⟩ := isIncrementable_iff.mp hp_inc
  obtain ⟨hgp_comp, hgp_bounds, hgp_mono, hgp_tend⟩ := underlies_iff.mp hgp
  let den : List Bool × ℕ → ℚ := fun vn ↦
    1 - ∑ i ∈ Finset.Icc 1 vn.1.length, gp (prefixFlip vn.1 i, vn.2)
  let g : (List Bool × List Bool) × ℕ → ℚ := fun vwn ↦
    if den (vwn.1.1, vwn.2) ≤ 0 then 0
    else min 1 (gp (vwn.1.1 ++ vwn.1.2, vwn.2) / den (vwn.1.1, vwn.2))
  have hnum_comp : Computable fun vwn : (List Bool × List Bool) × ℕ ↦
      gp (vwn.1.1 ++ vwn.1.2, vwn.2) :=
    hgp_comp.comp ((Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)).pair Computable.snd)
  have hden_val_comp : Computable fun vwn : (List Bool × List Bool) × ℕ ↦
      den (vwn.1.1, vwn.2) :=
    (computable_prefixFlip_compl_sum hgp_comp).comp
      ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hg_comp : Computable g :=
    (Computable.cond (computable_rat_le_decide hden_val_comp (Computable.const 0))
      (Computable.const 0)
      (computable_rat_min_one
        (Computability.computable_rat_div.comp hnum_comp hden_val_comp))).of_eq
      fun vwn ↦ by dsimp only [g]; rw [Bool.cond_eq_ite]; simp only [decide_eq_true_eq]
  have hgp_le : ∀ x n, (gp (x, n) : ℝ) ≤ p x := fun x n ↦
    ge_of_tendsto (hgp_tend x)
      (eventually_atTop.mpr ⟨n, fun _ hnm ↦ Rat.cast_le.mpr (hgp_mono x hnm)⟩)
  have hden_ge : ∀ v n,
      1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) ≤ (den (v, n) : ℝ) := by
    intro v n
    simp only [den, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.Icc 1 v.length) ↦
      hgp_le (prefixFlip v i) n]
  have hden_anti : ∀ v, Antitone fun n : ℕ ↦ den (v, n) := fun v m n hmn ↦ by
    simp only [den]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.Icc 1 v.length) ↦
      hgp_mono (prefixFlip v i) hmn]
  have hden_zero_imp : ∀ v w n, den (v, n) ≤ 0 → gp (v ++ w, n) = 0 := by
    intro v w n hdn
    have h1 : (1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)) ≤ 0 :=
      (hden_ge v n).trans (by exact_mod_cast hdn)
    have hpv_le : p v ≤ 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) := by
      linarith [hp_pred.add_sum_prefixFlip_le_one v]
    have hpv0 : p v = 0 := le_antisymm (hpv_le.trans h1) (hp_pred.nonneg v)
    have hpvw0 : p (v ++ w) = 0 :=
      le_antisymm ((hp_pred.mono_prefix (List.prefix_append v w)).trans hpv0.le)
        (hp_pred.nonneg _)
    have hle : (gp (v ++ w, n) : ℝ) ≤ ((0 : ℚ) : ℝ) := by simpa [hpvw0] using hgp_le (v ++ w) n
    have h0 : ((0 : ℚ) : ℝ) ≤ (gp (v ++ w, n) : ℝ) := Rat.cast_le.mpr (hgp_bounds (v ++ w) n).1
    exact Rat.cast_injective (le_antisymm hle h0)
  refine ⟨g, hg_comp, fun v w n ↦ ?_, fun v w m n hmn ↦ ?_, fun v w ↦ ?_⟩
  · dsimp only [g]
    split_ifs with hd
    · norm_num
    · exact ⟨le_min (by norm_num) (div_nonneg (hgp_bounds _ _).1 (not_le.mp hd).le),
        min_le_left _ _⟩
  · dsimp only [g]
    by_cases hdm : den (v, m) ≤ 0
    · have hdn : den (v, n) ≤ 0 := (hden_anti v hmn).trans hdm
      simp [hdm, hdn]
    · by_cases hdn : den (v, n) ≤ 0
      · have hnum0 : gp (v ++ w, m) = 0 := by
          have h0 : gp (v ++ w, n) = 0 := hden_zero_imp v w n hdn
          exact le_antisymm ((hgp_mono (v ++ w) hmn).trans h0.le) (hgp_bounds _ _).1
        simp [hdm, hdn, hnum0]
      · have hdm_pos : 0 < den (v, m) := lt_of_not_ge hdm
        have hdn_pos : 0 < den (v, n) := lt_of_not_ge hdn
        simp only [hdm, ↓reduceIte, hdn]
        refine min_le_min_left 1 ?_
        calc gp (v ++ w, m) / den (v, m)
            ≤ gp (v ++ w, n) / den (v, m) :=
              div_le_div_of_nonneg_right (hgp_mono (v ++ w) hmn) hdm_pos.le
          _ ≤ gp (v ++ w, n) / den (v, n) :=
              div_le_div_of_nonneg_left (hgp_bounds _ _).1 hdn_pos (hden_anti v hmn)
  · have hden_tend : Tendsto (fun n : ℕ ↦ (den (v, n) : ℝ)) atTop
        (𝓝 (1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i))) := by
      simp only [den, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
      exact tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun i _ ↦ hgp_tend (prefixFlip v i))
    by_cases hd0 : 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) = 0
    · have hpvw0 : p (v ++ w) = 0 := by
        have hle_v : p v ≤ 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) := by
          linarith [hp_pred.add_sum_prefixFlip_le_one v]
        have hpv0 : p v = 0 := le_antisymm (hle_v.trans hd0.le) (hp_pred.nonneg v)
        exact le_antisymm ((hp_pred.mono_prefix (List.prefix_append v w)).trans hpv0.le)
          (hp_pred.nonneg _)
      have hconst0 : ∀ n : ℕ, (g ((v, w), n) : ℝ) = 0 := fun n ↦ by
        have hgn : gp (v ++ w, n) = 0 := by
          have hle : (gp (v ++ w, n) : ℝ) ≤ ((0 : ℚ) : ℝ) := by
            simpa [hpvw0] using hgp_le (v ++ w) n
          have h0 : ((0 : ℚ) : ℝ) ≤ (gp (v ++ w, n) : ℝ) :=
            Rat.cast_le.mpr (hgp_bounds (v ++ w) n).1
          exact Rat.cast_injective (le_antisymm hle h0)
        dsimp only [g]
        split_ifs <;> simp [hgn]
      simp only [hconst0, condLowerBound_def, hd0, div_zero, tendsto_const_nhds]
    · have hd_pos : 0 < 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) :=
        lt_of_le_of_ne (condDenom_nonneg hp_pred v) (Ne.symm hd0)
      have hdiv_tend : Tendsto (fun n : ℕ ↦
            (gp (v ++ w, n) : ℝ) / (den (v, n) : ℝ)) atTop (𝓝 (condLowerBound p v w)) := by
        rw [condLowerBound_def]
        exact (hgp_tend (v ++ w)).div hden_tend hd0
      have hlb_le_one : condLowerBound p v w ≤ 1 := by
        rw [condLowerBound_def]
        exact div_le_one_of_le₀
          (by linarith [hp_pred.mono_prefix (List.prefix_append v w),
            hp_pred.add_sum_prefixFlip_le_one v])
          hd_pos.le
      have hmin_tend : Tendsto (fun n : ℕ ↦
            min (1 : ℝ) ((gp (v ++ w, n) : ℝ) / (den (v, n) : ℝ))) atTop
          (𝓝 (condLowerBound p v w)) := by
        simpa [min_eq_right hlb_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hdiv_tend
      refine hmin_tend.congr' ?_
      filter_upwards with n
      have hdn_pos : 0 < den (v, n) := by
        exact_mod_cast lt_of_lt_of_le hd_pos (hden_ge v n)
      dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hdn_pos)]
      push_cast
      rfl

private def condUpperApproxNum (gp : List Bool × ℕ → ℚ) (vwn : (List Bool × List Bool) × ℕ) : ℚ :=
  1 - ∑ i ∈ Finset.Icc 1 (vwn.1.1 ++ vwn.1.2).length,
    gp (prefixFlip (vwn.1.1 ++ vwn.1.2) i, vwn.2)

private def condUpperApproxDen (gp : List Bool × ℕ → ℚ) (vwn : (List Bool × List Bool) × ℕ) : ℚ :=
  1 - ∑ i ∈ Finset.Icc 1 vwn.1.1.length, gp (prefixFlip vwn.1.1 i, vwn.2)

private def condUpperApprox (gp : List Bool × ℕ → ℚ) (vwn : (List Bool × List Bool) × ℕ) : ℚ :=
  if condUpperApproxDen gp vwn ≤ 0 then 0
  else max 0 (min 1 (condUpperApproxNum gp vwn / condUpperApproxDen gp vwn))

private lemma computable_condUpperApprox {gp : List Bool × ℕ → ℚ} (hgp_comp : Computable gp) :
    Computable (condUpperApprox gp) := by
  have happ : Computable fun vwn : (List Bool × List Bool) × ℕ ↦ (vwn.1.1 ++ vwn.1.2, vwn.2) :=
    (Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)).pair Computable.snd
  have hnum : Computable fun vwn ↦ condUpperApproxNum gp vwn :=
    ((computable_prefixFlip_compl_sum hgp_comp).comp happ).of_eq fun _ ↦ rfl
  have hden : Computable fun vwn ↦ condUpperApproxDen gp vwn :=
    ((computable_prefixFlip_compl_sum hgp_comp).comp
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq fun _ ↦ rfl
  have hmin : Computable fun vwn ↦
      min (1 : ℚ) (condUpperApproxNum gp vwn / condUpperApproxDen gp vwn) :=
    computable_rat_min_one (Computability.computable_rat_div.comp hnum hden)
  have hmax : Computable fun vwn ↦
      max (0 : ℚ) (min 1 (condUpperApproxNum gp vwn / condUpperApproxDen gp vwn)) :=
    (Computable.cond (computable_rat_le_decide (Computable.const 0) hmin)
      hmin (Computable.const 0)).of_eq fun vwn ↦ by
      rw [Bool.cond_eq_ite]; simp only [decide_eq_true_eq]
      by_cases h0 : (0 : ℚ) ≤ min 1 (condUpperApproxNum gp vwn / condUpperApproxDen gp vwn)
      · simp [h0]
      · simp [h0, max_eq_left (le_of_not_ge h0)]
  exact (Computable.cond (computable_rat_le_decide hden (Computable.const 0))
    (Computable.const 0) hmax).of_eq fun vwn ↦ by
    dsimp only [condUpperApprox]; rw [Bool.cond_eq_ite]; simp only [decide_eq_true_eq]

private lemma condUpperApprox_antitone {gp : List Bool × ℕ → ℚ}
    (hgp_nonneg : ∀ x n, 0 ≤ gp (x, n)) (hgp_mono : ∀ x, Monotone fun n ↦ gp (x, n))
    (v w : List Bool) : Antitone fun n : ℕ ↦ condUpperApprox gp ((v, w), n) := by
  intro m n hmn
  have hle1 : condUpperApproxNum gp ((v, w), m) ≤ condUpperApproxDen gp ((v, w), m) := by
    simp only [condUpperApproxNum, condUpperApproxDen]
    rw [sum_prefixFlip_append_rat]
    have ht : 0 ≤ ∑ i ∈ Finset.Icc (v.length + 1) (v ++ w).length,
        gp (prefixFlip (v ++ w) i, m) := Finset.sum_nonneg fun i _ ↦ hgp_nonneg _ _
    linarith
  have hdm_sub : condUpperApproxDen gp ((v, w), m) - condUpperApproxDen gp ((v, w), n) =
      ∑ i ∈ Finset.Icc 1 v.length, (gp (prefixFlip v i, n) - gp (prefixFlip v i, m)) := by
    simp only [condUpperApproxDen, Finset.sum_sub_distrib]; ring
  have hnum_sub : condUpperApproxNum gp ((v, w), m) - condUpperApproxNum gp ((v, w), n) =
      (∑ i ∈ Finset.Icc 1 v.length, (gp (prefixFlip v i, n) - gp (prefixFlip v i, m))) +
        ∑ i ∈ Finset.Icc (v.length + 1) (v ++ w).length,
          (gp (prefixFlip (v ++ w) i, n) - gp (prefixFlip (v ++ w) i, m)) := by
    simp only [condUpperApproxNum, sum_prefixFlip_append_rat, Finset.sum_sub_distrib]; ring
  have hden_diff_nn :
      0 ≤ condUpperApproxDen gp ((v, w), m) - condUpperApproxDen gp ((v, w), n) := by
    rw [hdm_sub]; exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hgp_mono _ hmn)
  have hdiff_le : condUpperApproxDen gp ((v, w), m) - condUpperApproxDen gp ((v, w), n) ≤
      condUpperApproxNum gp ((v, w), m) - condUpperApproxNum gp ((v, w), n) := by
    have h2 : 0 ≤ ∑ i ∈ Finset.Icc (v.length + 1) (v ++ w).length,
        (gp (prefixFlip (v ++ w) i, n) - gp (prefixFlip (v ++ w) i, m)) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hgp_mono _ hmn)
    rw [hdm_sub, hnum_sub]; linarith
  simp only [condUpperApprox]
  by_cases hdm : condUpperApproxDen gp ((v, w), m) ≤ 0
  · have hdn : condUpperApproxDen gp ((v, w), n) ≤ 0 := by linarith
    simp [hdm, hdn]
  · by_cases hdn : condUpperApproxDen gp ((v, w), n) ≤ 0
    · simp [hdm, hdn]
    · have hdm_pos : 0 < condUpperApproxDen gp ((v, w), m) := lt_of_not_ge hdm
      have hdn_pos : 0 < condUpperApproxDen gp ((v, w), n) := lt_of_not_ge hdn
      simp only [hdm, ↓reduceIte, hdn]
      refine max_le_max_left 0 (min_le_min_left 1 ?_)
      rw [div_le_div_iff₀ hdn_pos hdm_pos]
      set am := condUpperApproxNum gp ((v, w), m)
      set bm := condUpperApproxDen gp ((v, w), m)
      set an := condUpperApproxNum gp ((v, w), n)
      set bn := condUpperApproxDen gp ((v, w), n)
      calc an * bm ≤ (am - (bm - bn)) * bm :=
            mul_le_mul_of_nonneg_right (by linarith) hdm_pos.le
        _ = am * bm - (bm - bn) * bm := by ring
        _ ≤ am * bm - (bm - bn) * am :=
            sub_le_sub_left (mul_le_mul_of_nonneg_left hle1 hden_diff_nn) _
        _ = am * bn := by ring

private lemma condUpperApprox_tendsto {p : List Bool → ℝ} (hp_pred : IsPredictor p)
    {gp : List Bool × ℕ → ℚ} (hgp_mono : ∀ x, Monotone fun n ↦ gp (x, n))
    (hgp_tend : ∀ x, Tendsto (fun n : ℕ ↦ (gp (x, n) : ℝ)) atTop (𝓝 (p x)))
    {v w : List Bool} (hd_pos : 0 < 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)) :
    Tendsto (fun n : ℕ ↦ (condUpperApprox gp ((v, w), n) : ℝ)) atTop
      (𝓝 (condUpperBound p v w)) := by
  have hgp_le : ∀ x n, (gp (x, n) : ℝ) ≤ p x := fun x n ↦
    ge_of_tendsto (hgp_tend x)
      (eventually_atTop.mpr ⟨n, fun _ hnm ↦ Rat.cast_le.mpr (hgp_mono x hnm)⟩)
  have hden_ge : ∀ n, 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) ≤
      (condUpperApproxDen gp ((v, w), n) : ℝ) := fun n ↦ by
    simp only [condUpperApproxDen, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.Icc 1 v.length) ↦
      hgp_le (prefixFlip v i) n]
  have hnum_tend : Tendsto (fun n : ℕ ↦ (condUpperApproxNum gp ((v, w), n) : ℝ)) atTop
      (𝓝 (1 - ∑ i ∈ Finset.Icc 1 (v ++ w).length, p (prefixFlip (v ++ w) i))) := by
    simp only [condUpperApproxNum, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
    exact tendsto_const_nhds.sub
      (tendsto_finset_sum_real _ fun i _ ↦ hgp_tend (prefixFlip (v ++ w) i))
  have hden_tend : Tendsto (fun n : ℕ ↦ (condUpperApproxDen gp ((v, w), n) : ℝ)) atTop
      (𝓝 (1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i))) := by
    simp only [condUpperApproxDen, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
    exact tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun i _ ↦ hgp_tend (prefixFlip v i))
  have hdiv_tend : Tendsto (fun n : ℕ ↦
        (condUpperApproxNum gp ((v, w), n) : ℝ) / (condUpperApproxDen gp ((v, w), n) : ℝ)) atTop
      (𝓝 (condUpperBound p v w)) := by
    rw [condUpperBound_def]; exact hnum_tend.div hden_tend (ne_of_gt hd_pos)
  have hub_nonneg : 0 ≤ condUpperBound p v w := by
    rw [condUpperBound_def]; exact div_nonneg (condDenom_nonneg hp_pred (v ++ w)) hd_pos.le
  have hub_le_one : condUpperBound p v w ≤ 1 := by
    rw [condUpperBound_def, sum_prefixFlip_append_eq]
    have ht : 0 ≤ ∑ i ∈ Finset.Icc (v.length + 1) (v ++ w).length, p (prefixFlip (v ++ w) i) :=
      Finset.sum_nonneg fun i _ ↦ hp_pred.nonneg _
    exact div_le_one_of_le₀ (by linarith) hd_pos.le
  have hclamp : Tendsto (fun n : ℕ ↦ max (0 : ℝ) (min (1 : ℝ)
        ((condUpperApproxNum gp ((v, w), n) : ℝ) /
          (condUpperApproxDen gp ((v, w), n) : ℝ)))) atTop (𝓝 (condUpperBound p v w)) := by
    have h1 : Tendsto (fun n : ℕ ↦ min (1 : ℝ) ((condUpperApproxNum gp ((v, w), n) : ℝ) /
          (condUpperApproxDen gp ((v, w), n) : ℝ))) atTop (𝓝 (condUpperBound p v w)) := by
      simpa [min_eq_right hub_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hdiv_tend
    simpa [max_eq_right hub_nonneg] using (tendsto_const_nhds (x := (0 : ℝ))).max h1
  refine hclamp.congr' ?_
  filter_upwards with n
  have hdn_pos : 0 < condUpperApproxDen gp ((v, w), n) := by
    exact_mod_cast lt_of_lt_of_le hd_pos (hden_ge n)
  rw [condUpperApprox, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hdn_pos)]
  push_cast; rfl

/-- **Theorem 3(b)** (`main.tex:619-632`): If `p` is an incrementable predictor, then on all
pairs `(v, w)` with positive denominator `1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) > 0`,
the conditional upper bound `condUpperBound p v w` is approachable from above via a computable
`[0, 1]`-valued sequence nonincreasing in `n`. -/
theorem condUpperBound_decrementable {p : List Bool → ℝ} (hp : IsIncrementablePredictor p) :
    ∃ g : (List Bool × List Bool) × ℕ → ℚ,
      Computable g ∧
      (∀ (v w : List Bool) (n : ℕ), 0 ≤ g ((v, w), n) ∧ g ((v, w), n) ≤ 1) ∧
      (∀ v w : List Bool, Antitone fun n : ℕ ↦ g ((v, w), n)) ∧
      (∀ v w : List Bool,
        0 < 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) →
        Tendsto (fun n : ℕ ↦ (g ((v, w), n) : ℝ)) atTop (𝓝 (condUpperBound p v w))) := by
  obtain ⟨hp_pred, hp_inc⟩ := isIncrementablePredictor_iff.mp hp
  obtain ⟨gp, hgp⟩ := isIncrementable_iff.mp hp_inc
  obtain ⟨hgp_comp, hgp_bounds, hgp_mono, hgp_tend⟩ := underlies_iff.mp hgp
  refine ⟨condUpperApprox gp, computable_condUpperApprox hgp_comp, fun v w n ↦ ?_,
    condUpperApprox_antitone (fun x n ↦ (hgp_bounds x n).1) hgp_mono,
    fun v w hd_pos ↦ condUpperApprox_tendsto hp_pred hgp_mono hgp_tend hd_pos⟩
  simp only [condUpperApprox]
  split_ifs
  · norm_num
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-! ### Joint-Hypothesis Non-Vacuity Witness -/

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2 and Theorem 3(b):
there exist an incrementable predictor `p`, a sequential distribution `p' ≠ p` dominating `p`,
and words `v`, `w` with `w ≠ []` and positive denominator
`1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) > 0`. -/
theorem condProb_bounds_nonvacuity :
    ∃ (p p' : List Bool → ℝ) (v w : List Bool),
      IsIncrementablePredictor p ∧
      IsSeqDistribution p' ∧
      (∀ y : List Bool, p y ≤ p' y) ∧
      w ≠ [] ∧
      0 < 1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) ∧
      p ≠ p' := by
  let p : List Bool → ℝ := fun x ↦ (2 : ℝ)⁻¹ ^ (x.length + 1)
  let gp : List Bool × ℕ → ℚ := fun xn ↦ (2 : ℚ)⁻¹ ^ (xn.1.length + 1)
  have hp_pred : IsPredictor p := by
    refine isPredictor_iff.mpr ⟨fun x ↦ ⟨by positivity, pow_le_one₀ (by positivity)
      (by norm_num)⟩, fun x ↦ ?_⟩
    simp only [p, List.length_append, List.length_singleton, pow_succ']
    linarith
  have hgp_comp : Computable gp :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      (Computable.succ.comp (Primrec.list_length.to_comp.comp Computable.fst))
  have hp_inc : IsIncrementablePredictor p :=
    isIncrementablePredictor_iff.mpr ⟨hp_pred, isIncrementable_iff.mpr ⟨gp,
      underlies_iff.mpr ⟨hgp_comp,
        fun x n ↦ ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩,
        fun _ _ _ _ ↦ le_rfl,
        fun x ↦ by simp [gp, p]⟩⟩⟩
  refine ⟨p, uniformDistribution, [false], [true], hp_inc, isSeqDistribution_uniformDistribution,
    fun y ↦ ?_, by simp, ?_, ?_⟩
  · rw [uniformDistribution_apply]
    dsimp only [p]
    rw [pow_succ']
    have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ y.length := by positivity
    linarith
  · simp only [List.length_singleton, Finset.Icc_self, Finset.sum_singleton, prefixFlip_apply,
      List.take_succ_cons, List.take_zero, flipLast_singleton, Bool.not_false, p]
    norm_num
  · intro heq
    have h0 := congrFun heq []
    simp [p, uniformDistribution_apply] at h0

/-! ### Theorem 4 Inductive Identity -/

/-- **Theorem 4 inductive identity** (`main.tex:655`): For any `p : List Bool → ℝ`,
`x y : List Bool`, and `w : Bool` with `p (x ++ y) ≠ 0`,
`condProb2 p x (y ++ [w]) = condProb2 p x y * condProb2 p (x ++ y) [w]`. -/
lemma condProb2_append_singleton (p : List Bool → ℝ) (x y : List Bool) (w : Bool)
    (hxy : p (x ++ y) ≠ 0) :
    condProb2 p x (y ++ [w]) = condProb2 p x y * condProb2 p (x ++ y) [w] := by
  induction y generalizing x with
  | nil =>
    simp only [List.nil_append, List.append_nil, condProb2_nil] at hxy ⊢
    rw [div_self hxy, one_mul]
  | cons b ys ih =>
    simp only [List.cons_append, condProb2_cons]
    have hxy' : p ((x ++ [b]) ++ ys) ≠ 0 := by simpa [List.append_assoc] using hxy
    rw [ih (x ++ [b]) hxy']
    simp [List.append_assoc, mul_assoc]

/-- Unconditional **Theorem 4 inductive identity** (`main.tex:655`) for any predictor `p`:
`condProb2 p x (y ++ [w]) = condProb2 p x y * condProb2 p (x ++ y) [w]`. -/
lemma condProb2_append_singleton_of_predictor {p : List Bool → ℝ} (hp : IsPredictor p)
    (x y : List Bool) (w : Bool) :
    condProb2 p x (y ++ [w]) = condProb2 p x y * condProb2 p (x ++ y) [w] := by
  by_cases hxy : p (x ++ y) = 0
  · have hzero : ∀ z : List Bool, p z = 0 → condProb2 p z [w] = 0 := fun z hz ↦ by
      have hzw : p (z ++ [w]) = 0 :=
        le_antisymm ((hp.mono_prefix (List.prefix_append z [w])).trans hz.le) (hp.nonneg _)
      simp [hzw]
    rw [hzero (x ++ y) hxy, mul_zero]
    induction y generalizing x with
    | nil =>
      simp only [List.append_nil] at hxy
      simp only [List.nil_append]
      exact hzero x hxy
    | cons b ys ih =>
      simp only [List.cons_append, condProb2_cons]
      rw [ih (x ++ [b]) (by simpa [List.append_assoc] using hxy), mul_zero]
  · exact condProb2_append_singleton p x y w hxy

end Papers.arxiv_2401_13066
