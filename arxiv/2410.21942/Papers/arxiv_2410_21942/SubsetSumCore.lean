module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.Defs
public import Papers.arxiv_2410_21942.Additive
public import Papers.arxiv_2410_21942.LargeItems
public import Papers.arxiv_2410_21942.ColorCoding
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.TotalProbability
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Dimensional Subset Sum Core (`alg:subset-sum-high-dim`, Lemmas 4.4–4.6)

Formalizes Section 4.3 (`sec:high-dim:sec:full`, `main.tex:610-689`):
- **Independent list sampling (`pmfList`)** and union-bound lemmas on `PMF.toOuterMeasure`.
- **Collision-Markov bound (`bad_partition_prob_le`, `main.tex:645`)**: for $K \ge 8$ and $m \ge 2$,
  a uniformly random partition into $K$ buckets has every bucket of size $\le m / 2$ with
  probability at least $1 / 2$.
- **Algorithm 3 (`alg:subset-sum-high-dim`, `fastSubsetSumRec`, `fastSubsetSumPMF`,
  `main.tex:613-637`)** returning a `PMF (SubsetSumTrace d)` with output set, Las Vegas query
  cost, recursion depth, non-trivial recursive call count, and per-level active inputs.
- **Lemma 4.4 (`lem:subset-sum-rec-calls`, `subsetSum_recCalls_prob`, `main.tex:641-647`)**:
  with probability $\ge 1 - 1 / |X|^{40}$, recursion depth is $\le 400 \log |X|$ and the number
  of non-trivial recursive calls is $\le 400 |X| \log |X|$.
- **Lemma 4.5 (`lem:subset-sum-correctness`, `subsetSum_correctness_prob`, `main.tex:649-658`)**:
  exact one-sided soundness and high-probability completeness when $s \ge |\mathcal{S}(X, t)|$.
- **Lemma 4.6 (`lem:subset-sum-time`, `subsetSum_time_prob`, `main.tex:660-689`)**:
  running-time bound
  $O((|X| + (|\mathcal{S}(X, t)| + 1) (|X| + 1)^{1 - 1/(d+1)}) \cdot (\log(\max(s, |X|) +
  2))^{O(d)})$
  via Theorem 3.3 (`card_sum_small_subsetSums_le_exp_mul`), Lemma 4.2 (`largeItems_lv_theorem`),
  and Lemma 2.1 (`sumset_lower_bound_vec`).
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise ENNReal

/-! ### Independent list sampling (`pmfList`) and outer-measure helpers -/

/-- Sample independently from `g a` for each `a` in a list `l`, returning the list of outcomes. -/
noncomputable def pmfList {α β : Type*} (g : α → PMF β) : List α → PMF (List β)
  | [] => PMF.pure []
  | a :: as => (g a).bind fun b ↦ (pmfList g as).map fun bs ↦ b :: bs

theorem toOuterMeasure_map_eq {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have h1 : ∀ b : β, s.indicator (p.map f) b =
      ∑' a : α, if b = f a then (f ⁻¹' s).indicator p a else 0 := by
    intro b
    by_cases hb : b ∈ s
    · simp only [Set.indicator_of_mem hb, PMF.map_apply]
      refine tsum_congr fun a ↦ ?_
      by_cases hba : b = f a
      · subst hba
        have ha : a ∈ f ⁻¹' s := hb
        simp [ha]
      · simp [hba]
    · simp only [Set.indicator_of_notMem hb]
      symm
      refine tsum_eq_zero_iff.2 fun a ↦ ?_
      by_cases hba : b = f a
      · subst hba
        have ha : a ∉ f ⁻¹' s := hb
        simp [ha]
      · simp [hba]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_ite_eq]

theorem toOuterMeasure_pure_apply {α : Type*} (a : α) (s : Set α) [Decidable (a ∈ s)] :
    (PMF.pure a).toOuterMeasure s = if a ∈ s then 1 else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply]
  have h1 : ∀ x : α, s.indicator (PMF.pure a) x =
      if x = a then (if a ∈ s then (1 : ℝ≥0∞) else 0) else 0 := by
    intro x
    by_cases hx : x = a
    · subst hx
      by_cases has : x ∈ s <;> simp [has]
    · by_cases hxs : x ∈ s <;> simp [hx, hxs]
  simp_rw [h1, tsum_ite_eq]

private theorem toOuterMeasure_empty_eq_zero {α : Type*} (p : PMF α) :
    p.toOuterMeasure ∅ = 0 := by
  simp

theorem toOuterMeasure_toReal_mono_on_support {α : Type*} (p : PMF α) {s t : Set α}
    (h : ∀ a ∈ p.support, a ∈ s → a ∈ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal := by
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p t) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · by_cases hs : a ∈ s
    · simp only [Set.indicator_of_mem hs, Set.indicator_of_mem (h a ha hs), le_rfl]
    · simp only [Set.indicator_of_notMem hs, zero_le]
  · have hp0 : p a = 0 := by
      simpa [PMF.mem_support_iff] using ha
    by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [hs, ht, hp0]

theorem toOuterMeasure_union_toReal_le {α : Type*} (p : PMF α) (s t : Set α) :
    (p.toOuterMeasure (s ∪ t)).toReal ≤
      (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal := by
  have h1 : p.toOuterMeasure (s ∪ t) ≤ p.toOuterMeasure s + p.toOuterMeasure t :=
    MeasureTheory.measure_union_le s t
  have hnt : p.toOuterMeasure s + p.toOuterMeasure t ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top p s,
      Cslib.Probability.PMF.toOuterMeasure_ne_top p t⟩
  exact (ENNReal.toReal_mono hnt h1).trans_eq
    (ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top p s)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top p t))

theorem pmfList_support_forall₂ {α β : Type*} (g : α → PMF β) (P : α → β → Prop) :
    ∀ l : List α, (∀ a ∈ l, ∀ b ∈ (g a).support, P a b) →
      ∀ bs ∈ (pmfList g l).support, List.Forall₂ P l bs
  | [], _, bs, hbs => by
    simp only [pmfList, PMF.mem_support_pure_iff] at hbs
    subst hbs; exact List.Forall₂.nil
  | a :: as, hP, ys, hys => by
    simp only [pmfList, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hys
    obtain ⟨b, hb, bs, hbs, rfl⟩ := hys
    exact List.Forall₂.cons (hP a (List.mem_cons_self ..) b hb)
      (pmfList_support_forall₂ g P as (fun x hx ↦ hP x (List.mem_cons_of_mem a hx)) bs hbs)

theorem toOuterMeasure_pmfList_not_forall₂_toReal_le {α β : Type*}
    (g : α → PMF β) (Good : α → β → Prop) :
    ∀ l : List α,
      ((pmfList g l).toOuterMeasure {bs | ¬ List.Forall₂ Good l bs}).toReal ≤
        (l.map fun a ↦ ((g a).toOuterMeasure {b | ¬ Good a b}).toReal).sum
  | [] => by
    have hle : ((pmfList g []).toOuterMeasure {bs | ¬ List.Forall₂ Good [] bs}).toReal ≤
        ((pmfList g []).toOuterMeasure ∅).toReal :=
      toOuterMeasure_toReal_mono_on_support _ fun bs hbs hnot ↦ by
        simp only [pmfList, PMF.mem_support_pure_iff] at hbs
        subst hbs; exact (hnot List.Forall₂.nil).elim
    simpa [toOuterMeasure_empty_eq_zero] using hle
  | a :: as => by
    simp only [pmfList, List.map_cons, List.sum_cons]
    have hnn : 0 ≤ (as.map fun x ↦ ((g x).toOuterMeasure {b | ¬ Good x b}).toReal).sum :=
      List.sum_nonneg fun r hr ↦ by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
        exact ENNReal.toReal_nonneg
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (g a) (fun b ↦ (pmfList g as).map (b :: ·))
      {b | Good a b} {ys | ¬ List.Forall₂ Good (a :: as) ys} hnn fun b _ hb ↦ ?_).trans_eq ?_
    · rw [toOuterMeasure_map_eq]
      have hpre : ((b :: ·) ⁻¹' {ys | ¬ List.Forall₂ Good (a :: as) ys}) =
          {bs | ¬ List.Forall₂ Good as bs} := by
        ext bs
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · intro h h2; exact h (List.Forall₂.cons hb h2)
        · intro h h12
          cases h12 with
          | cons _ h2 => exact h h2
      rw [hpre]
      exact toOuterMeasure_pmfList_not_forall₂_toReal_le g Good as
    · have hcompl : ({b : β | Good a b})ᶜ = {b : β | ¬ Good a b} := rfl
      rw [hcompl, add_comm]

/-! ### Collision-Markov bound (`main.tex:645`) -/

/-- A `K`-partition `f : Fin m → Fin K` is *good* (`main.tex:645`) if every bucket has size at
most `m / 2`. -/
def isGoodPartition {K m : ℕ} (f : Fin m → Fin K) : Prop :=
  ∀ k : Fin K, (Finset.univ.filter fun j : Fin m ↦ f j = k).card ≤ m / 2

instance instDecidableIsGoodPartition {K m : ℕ} (f : Fin m → Fin K) :
    Decidable (isGoodPartition f) :=
  inferInstanceAs (Decidable (∀ k : Fin K, (Finset.univ.filter fun j : Fin m ↦ f j =
    k).card ≤ m / 2))

/-- **Collision-Markov bound (`main.tex:645`)**: for `K ≥ 8` and `m ≥ 2`, a uniformly random
partition `f : Fin m → Fin K` is bad with probability at most `1 / 2`. -/
theorem bad_partition_prob_le {K m : ℕ} (hK : 8 ≤ K) (hm : 2 ≤ m) :
    let _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 (by omega)
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin K)).toOuterMeasure
      {f | ¬ isGoodPartition f}).toReal ≤ (1 : ℝ) / 2 := by
  dsimp only
  let : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 (by omega)
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let bad := Finset.univ.filter fun f : Fin m → Fin K ↦ ¬ isGoodPartition f
  let coll : (Fin m → Fin K) → ℕ := fun f ↦
    ((Finset.univ : Finset (Fin m)).offDiag.filter fun p ↦ f p.1 = f p.2).card
  have hbad_coll : ∀ f ∈ bad, (m / 2 + 1) * (m / 2) ≤ coll f := by
    intro f hf
    have hnot : ¬ isGoodPartition f := (Finset.mem_filter.1 hf).2
    unfold isGoodPartition at hnot
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    set S := Finset.univ.filter fun j : Fin m ↦ f j = k
    have hsub : S.offDiag ⊆ (Finset.univ : Finset (Fin m)).offDiag.filter fun p ↦ f p.1 =
      f p.2 := by
      intro p hp
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.1 hp
      refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩,
        ?_⟩
      rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
    have hcard : S.offDiag.card ≤ coll f := Finset.card_le_card hsub
    rw [Finset.offDiag_card] at hcard
    have hmul : (m / 2 + 1) * (m / 2) ≤ S.card * S.card - S.card := by
      have h1 : S.card * S.card - S.card = S.card * (S.card - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [h1]
      exact Nat.mul_le_mul hk (by omega)
    exact hmul.trans hcard
  have hsum_coll : ∑ f : Fin m → Fin K, coll f = m * (m - 1) * K ^ (m - 1) := by
    have hswap : ∑ f : Fin m → Fin K, coll f =
        ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
          (Finset.univ.filter fun f : Fin m → Fin K ↦ f p.1 = f p.2).card := by
      simp only [coll, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hpair : ∀ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
        (Finset.univ.filter fun f : Fin m → Fin K ↦ f p.1 = f p.2).card = K ^ (m - 1) := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
      let e : {f : Fin m → Fin K // f p.1 = f p.2} ≃ ({j : Fin m // j ≠ p.2} → Fin K) :=
        { toFun := fun f j ↦ f.1 j.1
          invFun := fun g ↦
            ⟨fun j ↦ if h : j = p.2 then g ⟨p.1, hne⟩ else g ⟨j, h⟩, by simp [hne]⟩
          left_inv := fun f ↦ by
            apply Subtype.ext; ext j
            by_cases h : j = p.2
            · subst h; simp [f.2]
            · simp [h]
          right_inv := fun g ↦ by ext j; simp [j.2] }
      have h1 : (Finset.univ.filter fun f : Fin m → Fin K ↦ f p.1 = f p.2).card =
          Fintype.card {f : Fin m → Fin K // f p.1 = f p.2} := (Fintype.card_subtype _).symm
      rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
      congr 1
      have hsub : Fintype.card {j : Fin m // j ≠ p.2} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      exact hsub
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [Nat.mul_sub_left_distrib, mul_one]
  have hmarkov : bad.card * ((m / 2 + 1) * (m / 2)) ≤ m * (m - 1) * K ^ (m - 1) := by
    calc
      bad.card * ((m / 2 + 1) * (m / 2))
        = ∑ _f ∈ bad, (m / 2 + 1) * (m / 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ bad, coll f := Finset.sum_le_sum hbad_coll
      _ ≤ ∑ f : Fin m → Fin K, coll f :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = m * (m - 1) * K ^ (m - 1) := hsum_coll
  have hquad : m * (m - 1) ≤ 4 * ((m / 2 + 1) * (m / 2)) := by
    set q := m / 2
    have hcases : m = 2 * q ∨ m = 2 * q + 1 := by omega
    rcases hcases with hm_eq | hm_eq
    · have hq1 : 1 ≤ q := by omega
      rw [hm_eq]
      have : 2 * q - 1 + 1 = 2 * q := by omega
      have h1 : (2 * q) * (2 * q - 1) + 2 * q = 4 * q * q := by nlinarith
      nlinarith
    · rw [hm_eq, Nat.add_sub_cancel]; nlinarith
  have hbad_le : bad.card ≤ 4 * K ^ (m - 1) := by
    have h1 : bad.card * (m * (m - 1)) ≤ 4 * (bad.card * ((m / 2 + 1) * (m / 2))) := by
      calc
        bad.card * (m * (m - 1)) ≤ bad.card * (4 * ((m / 2 + 1) * (m / 2))) :=
          Nat.mul_le_mul_left _ hquad
        _ = 4 * (bad.card * ((m / 2 + 1) * (m / 2))) := by ring
    have h2 : bad.card * (m * (m - 1)) ≤ (4 * K ^ (m - 1)) * (m * (m - 1)) := by
      have h3 := Nat.mul_le_mul_left 4 hmarkov
      have h4 : 4 * (m * (m - 1) * K ^ (m - 1)) = (4 * K ^ (m - 1)) * (m * (m - 1)) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos (by omega) (by omega))
  have h2bad : 2 * bad.card ≤ K ^ m := by
    have hpow : K ^ m = K * K ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hpow]
    calc
      2 * bad.card ≤ 2 * (4 * K ^ (m - 1)) := Nat.mul_le_mul_left 2 hbad_le
      _ = 8 * K ^ (m - 1) := by ring
      _ ≤ K * K ^ (m - 1) := Nat.mul_le_mul_right _ hK
  have hcard_fn : Fintype.card (Fin m → Fin K) = K ^ m := by
    simp [Fintype.card_pi, Fintype.card_fin]
  have hbad_eq : (Finset.univ.filter fun x : Fin m → Fin K ↦ x ∈ {f | ¬ isGoodPartition f}) =
      bad := by
    ext f; simp [bad]
  rw [hcard_fn, hbad_eq]
  have hreal : 2 * (bad.card : ℝ) ≤ (K : ℝ) ^ m := by exact_mod_cast h2bad
  rw [div_le_div_iff₀ (by exact_mod_cast (pow_pos (by omega : 0 < K) m)) (by norm_num)]
  push_cast
  linarith

/-! ### Algorithm 3 (`alg:subset-sum-high-dim`, `main.tex:613-637`) -/

/-- Execution trace of Algorithm 3 (`FastSubsetSum`): output subset-sum finset, query cost,
recursion depth, non-trivial recursive (non-root) call count, and active non-empty inputs at
each recursion level. -/
structure SubsetSumTrace (d : ℕ) where
  /-- Computed finset of subset sums in `[0 .. t]^d`. -/
  output : Finset (Fin d → ℕ)
  /-- Accumulated running-time cost in the sparse-convolution query model. -/
  cost : ℝ
  /-- Recursion depth of the execution tree (`0` at base cases). -/
  depth : ℕ
  /-- Number of non-trivial recursive (non-root) calls made. -/
  recCalls : ℕ
  /-- List of active non-empty sub-multisets processed at depth `ℓ`. -/
  levelInputs : ℕ → List (List (Fin d → ℕ))

/-- Parameter `K = ⌈100 log(max(s, n) + 2) + log(d + 2)⌉ + 8` for Algorithm 3
(`main.tex:621`). -/
@[expose]
noncomputable def subsetSumK (d n s : ℕ) : ℕ :=
  ⌈100 * Real.log ((max s n : ℝ) + 2) + Real.log ((d : ℝ) + 2)⌉₊ + 8

theorem subsetSumK_ge_eight (d n s : ℕ) : 8 ≤ subsetSumK d n s :=
  Nat.le_add_left 8 _

/-- Lower bound `100 log(max s n + 2) + log(d + 2) + 8 ≤ subsetSumK d n s`. -/
theorem subsetSumK_ge_log (d n s : ℕ) :
    100 * Real.log (max (s : ℝ) (n : ℝ) + 2) + Real.log ((d : ℝ) + 2) + 8 ≤
      (subsetSumK d n s : ℝ) := by
  unfold subsetSumK
  have hc := Nat.le_ceil
    (100 * Real.log ((max s n : ℝ) + 2) + Real.log ((d : ℝ) + 2))
  push_cast; linarith

/-- Upper bound `subsetSumK d n s ≤ 110 * (log(max s n + 2) + log(d + 2) + 1)`. -/
theorem subsetSumK_le_linear (d n s : ℕ) :
    (subsetSumK d n s : ℝ) ≤
      110 * (Real.log (max (s : ℝ) (n : ℝ) + 2) + Real.log ((d : ℝ) + 2) + 1) := by
  unfold subsetSumK
  have hM2 : (2 : ℝ) ≤ max (s : ℝ) (n : ℝ) + 2 := by
    have hnn : (0 : ℝ) ≤ max (s : ℝ) (n : ℝ) := le_trans (Nat.cast_nonneg s) (le_max_left _ _)
    linarith
  have hlogM : 0 ≤ Real.log ((max s n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlogd : 0 ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hc : (⌈100 * Real.log ((max s n : ℝ) + 2) + Real.log ((d : ℝ) + 2)⌉₊ : ℝ) ≤
      100 * Real.log ((max s n : ℝ) + 2) + Real.log ((d : ℝ) + 2) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  push_cast at hc ⊢; linarith

/-- Las Vegas fold computing the sumset of a list of finsets with `lvConvCost C_conv`. -/
noncomputable def lvConvFold {d : ℕ} (C_conv : ℝ) (Zs : List (Finset (Fin d → ℕ))) :
    Finset (Fin d → ℕ) × ℝ :=
  Zs.foldl (fun acc Z ↦ (acc.1 + Z, acc.2 + lvConvCost C_conv acc.1 Z 0)) ({0}, 0)

private theorem lvConvFold_aux {d : ℕ} {C_conv : ℝ} (hC : 0 ≤ C_conv)
    (Zs : List (Finset (Fin d → ℕ))) (h0 : ∀ Z ∈ Zs, (0 : Fin d → ℕ) ∈ Z)
    (acc : Finset (Fin d → ℕ)) (c₀ : ℝ) :
    let res := Zs.foldl (fun p Z ↦ (p.1 + Z, p.2 + lvConvCost C_conv p.1 Z 0)) (acc, c₀)
    res.1 = acc + Zs.sum ∧
    res.2 ≤ c₀ + (Zs.length : ℝ) * C_conv * (((acc + Zs.sum).card + 1 : ℕ) : ℝ) *
      Real.log (((acc + Zs.sum).card : ℝ) + 2) := by
  induction Zs generalizing acc c₀ with
  | nil =>
    simp only [List.foldl_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul, add_zero,
      le_refl, and_true]
  | cons Z Zs ih =>
    have h0Z : (0 : Fin d → ℕ) ∈ Z := h0 Z (List.mem_cons_self ..)
    have h0Zs : ∀ W ∈ Zs, (0 : Fin d → ℕ) ∈ W := fun W hW ↦ h0 W (List.mem_cons_of_mem Z hW)
    have h0sum : (0 : Fin d → ℕ) ∈ Zs.sum := by
      clear h0 h0Z acc c₀ ih
      induction Zs with
      | nil => exact Finset.mem_singleton_self 0
      | cons W Ws ihs =>
        rw [List.sum_cons]
        simpa using Finset.add_mem_add (h0Zs W (List.mem_cons_self ..))
          (ihs fun U hU ↦ h0Zs U (List.mem_cons_of_mem W hU))
    have hstep_sub : acc + Z ⊆ acc + (Z + Zs.sum) := by
      intro x hx
      rw [← add_assoc]
      simpa using Finset.add_mem_add hx h0sum
    have hstep_card : (acc + Z).card ≤ (acc + (Z + Zs.sum)).card := Finset.card_le_card hstep_sub
    have hstep_cost : lvConvCost C_conv acc Z 0 ≤
        C_conv * (((acc + (Z + Zs.sum)).card + 1 : ℕ) : ℝ) *
          Real.log (((acc + (Z + Zs.sum)).card : ℝ) + 2) :=
      lvConvCost_le_of_card_le hC hstep_card 0
    have hih := ih h0Zs (acc + Z) (c₀ + lvConvCost C_conv acc Z 0)
    dsimp only [List.foldl_cons, List.sum_cons, List.length_cons] at hih ⊢
    rw [add_assoc] at hih
    refine ⟨hih.1, hih.2.trans ?_⟩
    push_cast at hstep_cost ⊢
    linarith

theorem lvConvFold_fst {d : ℕ} (C_conv : ℝ) (Zs : List (Finset (Fin d → ℕ))) :
    (lvConvFold C_conv Zs).1 = Zs.sum := by
  have h : ∀ (acc : Finset (Fin d → ℕ)) (c₀ : ℝ),
      (Zs.foldl (fun p Z ↦ (p.1 + Z, p.2 + lvConvCost C_conv p.1 Z 0)) (acc, c₀)).1 =
        acc + Zs.sum := by
    induction Zs with
    | nil => intro acc c₀; simp
    | cons Z Zs ih =>
      intro acc c₀
      simp only [List.foldl_cons, List.sum_cons, ih, add_assoc]
  have h0 := h {0} 0
  have heq0 : ({0} : Finset (Fin d → ℕ)) = 0 := rfl
  rw [lvConvFold, h0, heq0, zero_add]

theorem lvConvFold_snd_le {d : ℕ} {C_conv : ℝ} (hC : 0 ≤ C_conv)
    (Zs : List (Finset (Fin d → ℕ))) (h0 : ∀ Z ∈ Zs, (0 : Fin d → ℕ) ∈ Z) :
    (lvConvFold C_conv Zs).2 ≤
      (Zs.length : ℝ) * C_conv * (((Zs.sum).card + 1 : ℕ) : ℝ) *
        Real.log (((Zs.sum).card : ℝ) + 2) := by
  have h := (lvConvFold_aux hC Zs h0 {0} 0).2
  have heq0 : ({0} : Finset (Fin d → ℕ)) = 0 := rfl
  rw [heq0, zero_add, zero_add] at h
  exact h

/-- Recursive core of **Algorithm 3 (`alg:subset-sum-high-dim`, `main.tex:613-637`)** for fixed
partition parameter `K ≥ 8`. Terminates unconditionally by well-founded recursion on `t`. -/
noncomputable def fastSubsetSumRec (d : ℕ) (C_conv : ℝ) (K : ℕ) (hK : 8 ≤ K)
    (X : List (Fin d → ℕ)) (t : ℕ) : PMF (SubsetSumTrace d) :=
  if hbase : X.length ≤ 1 ∨ t ≤ 1 then
    if X.isEmpty then
      PMF.pure ⟨{0}, 0, 0, 0, fun _ ↦ []⟩
    else
      let prog := bellmanAlg d X t
      PMF.pure ⟨evalProg prog,
        costProg (sumsetWeightOf (lvConvCost C_conv)) prog + 1,
        0, 0, fun ℓ ↦ if ℓ = 0 then [X] else []⟩
  else
    let _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 (by omega)
    let X_S := X.filter fun x ↦ decide (x ∈ box d (t / K ^ 5))
    let X_L := X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d (t / K ^ 5))
    let t' := smallTarget K t
    (Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K)).bind fun f ↦
      (pmfList (fun k : Fin K ↦ fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
        (List.finRange K)).map fun trs ↦
          let convRes := lvConvFold C_conv (trs.map (·.output))
          let Z_small := convRes.1 ∩ box d t
          let largeRes := largeItemsLvExec d C_conv (1 / (K : ℝ) ^ 5) X_L Z_small t
          let childDepth := (trs.map (·.depth)).foldl max 0
          let childRecCalls := ((List.finRange K).zip trs).foldl
            (fun acc p ↦ acc + if (partitionPart X_S f p.1).isEmpty then 0 else 1 + p.2.recCalls)
            0
          { output := largeRes.1
            cost := ((X.length + K + 1 : ℕ) : ℝ) + (trs.map (·.cost)).sum +
              convRes.2 + ((convRes.1.card + 1 : ℕ) : ℝ) + largeRes.2
            depth := 1 + childDepth
            recCalls := childRecCalls
            levelInputs := fun ℓ ↦ match ℓ with
              | 0 => [X]
              | ℓ' + 1 => trs.flatMap (·.levelInputs ℓ') }
termination_by t
decreasing_by
  have h1 : smallTarget K t ≤ t / 2 := smallTarget_le_half_of_ge_four (by omega)
  omega

/-- **Algorithm 3 (`alg:subset-sum-high-dim`, `main.tex:613-637`)**: high-dimensional Subset Sum
with target cardinality estimate `s`. -/
noncomputable def fastSubsetSumPMF (d : ℕ) (C_conv : ℝ)
    (X : List (Fin d → ℕ)) (t s : ℕ) : PMF (SubsetSumTrace d) :=
  fastSubsetSumRec d C_conv (subsetSumK d X.length s) (subsetSumK_ge_eight d X.length s) X t

/-- Unfolding identity for `fastSubsetSumPMF`. -/
theorem fastSubsetSumPMF_eq (d : ℕ) (C_conv : ℝ) (X : List (Fin d → ℕ)) (t s : ℕ) :
    fastSubsetSumPMF d C_conv X t s =
      fastSubsetSumRec d C_conv (subsetSumK d X.length s)
        (subsetSumK_ge_eight d X.length s) X t := by
  simp only [fastSubsetSumPMF]

/-- Base-case unfolding of `fastSubsetSumRec` when `X.length ≤ 1 ∨ t ≤ 1`. -/
theorem fastSubsetSumRec_base (d : ℕ) (C_conv : ℝ) (K : ℕ) (hK : 8 ≤ K)
    (X : List (Fin d → ℕ)) (t : ℕ) (hbase : X.length ≤ 1 ∨ t ≤ 1) :
    fastSubsetSumRec d C_conv K hK X t =
      if X.isEmpty then
        PMF.pure ⟨{0}, 0, 0, 0, fun _ ↦ []⟩
      else
        let prog := bellmanAlg d X t
        PMF.pure ⟨evalProg prog,
          costProg (sumsetWeightOf (lvConvCost C_conv)) prog + 1,
          0, 0, fun ℓ ↦ if ℓ = 0 then [X] else []⟩ := by
  rw [fastSubsetSumRec, dite_eq_left hbase]

/-- Recursive-step unfolding of `fastSubsetSumRec` when `¬ (X.length ≤ 1 ∨ t ≤ 1)`. -/
theorem fastSubsetSumRec_step (d : ℕ) (C_conv : ℝ) (K : ℕ) (hK : 8 ≤ K)
    (X : List (Fin d → ℕ)) (t : ℕ) (hstep : ¬ (X.length ≤ 1 ∨ t ≤ 1)) :
    let _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 (by omega)
    let X_S := X.filter fun x ↦ decide (x ∈ box d (t / K ^ 5))
    let X_L := X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d (t / K ^ 5))
    let t' := smallTarget K t
    fastSubsetSumRec d C_conv K hK X t =
      (Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K)).bind fun f ↦
        (pmfList (fun k : Fin K ↦ fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
          (List.finRange K)).map fun trs ↦
            let convRes := lvConvFold C_conv (trs.map (·.output))
            let Z_small := convRes.1 ∩ box d t
            let largeRes := largeItemsLvExec d C_conv (1 / (K : ℝ) ^ 5) X_L Z_small t
            let childDepth := (trs.map (·.depth)).foldl max 0
            let childRecCalls := ((List.finRange K).zip trs).foldl
              (fun acc p ↦
                acc + if (partitionPart X_S f p.1).isEmpty then 0 else 1 + p.2.recCalls) 0
            { output := largeRes.1
              cost := ((X.length + K + 1 : ℕ) : ℝ) + (trs.map (·.cost)).sum +
                convRes.2 + ((convRes.1.card + 1 : ℕ) : ℝ) + largeRes.2
              depth := 1 + childDepth
              recCalls := childRecCalls
              levelInputs := fun ℓ ↦ match ℓ with
                | 0 => [X]
                | ℓ' + 1 => trs.flatMap (·.levelInputs ℓ') } := by
  dsimp only
  rw [fastSubsetSumRec, dite_eq_right hstep]
  rfl

/-- Elementary bound `exp 1 ≤ 3` used to absorb submultiplicativity factors. -/
theorem real_exp_one_le_three_core : Real.exp 1 ≤ 3 := by
  have h1 : (7 / 8 : ℝ) ≤ (Real.exp ((1 : ℝ) / 8))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 8)]
  have h2 : Real.exp ((1 : ℝ) / 8) ≤ 8 / 7 := by
    have hpos : 0 < Real.exp ((1 : ℝ) / 8) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 : (Real.exp ((1 : ℝ) / 8)) ^ 8 ≤ (8 / 7 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 8
  rw [← Real.exp_nat_mul] at h3
  norm_num at h3
  linarith

/-! ### Deterministic invariants on the support of `fastSubsetSumRec` -/

/-- Upper-bound characterization for `List.foldl max`. -/
theorem foldl_max_le_iff (l : List ℕ) (a b : ℕ) :
    l.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ l, x ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Membership transfer from the right list in `List.Forall₂`. -/
theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => cases hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- Augment a `List.Forall₂` relation with right-list membership. -/
theorem forall₂_and_mem_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ (fun a b ↦ R a b ∧ b ∈ l₂) l₁ l₂ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons ⟨hab, List.mem_cons_self ..⟩
      (ih.imp fun _ _ ⟨hr, hm⟩ ↦ ⟨hr, List.mem_cons_of_mem _ hm⟩)

/-- Disjoint filtering into small (`≤ u`) and large (`≤ t` and `∉ box d u`) items forms a
sub-multiset of `X`. -/
theorem filter_disjoint_add_le {d : ℕ} (X : List (Fin d → ℕ)) (u t : ℕ) :
    ((X.filter fun x ↦ decide (x ∈ box d u) : List (Fin d → ℕ)) : Multiset (Fin d → ℕ)) +
      ((X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d u) : List (Fin d → ℕ)) :
        Multiset (Fin d → ℕ)) ≤ (X : Multiset (Fin d → ℕ)) := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : x ∈ box d u
    · have h2 : ¬ (x ∈ box d t ∧ x ∉ box d u) := fun h ↦ h.2 h1
      simp only [decide_eq_true h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
      rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.cons_add]
      exact Multiset.cons_le_cons x ih
    · by_cases h2 : x ∈ box d t
      · have h12 : x ∈ box d t ∧ x ∉ box d u := ⟨h2, h1⟩
        simp only [decide_eq_false h1, decide_eq_true h12, Bool.false_eq_true, ↓reduceIte]
        rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.add_cons]
        exact Multiset.cons_le_cons x ih
      · have h3 : ¬ (x ∈ box d t ∧ x ∉ box d u) := fun h ↦ h2 h.1
        simp only [decide_eq_false h1, decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
        exact ih.trans (Multiset.le_cons_self _ x)

/-- Every vector kept in the large-items filter `X_L` satisfies the Lemma 4.2 lower bound
`x_i ≥ t / K^5` and `0 < x_i` in some coordinate `i`. -/
theorem large_items_filter_spec {d K : ℕ} (hK : 1 ≤ K) (X : List (Fin d → ℕ)) (t : ℕ) :
    ∀ x ∈ X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d (t / K ^ 5)),
      ∃ i : Fin d, (1 / (K : ℝ) ^ 5) * (t : ℝ) ≤ (x i : ℝ) ∧ 0 < x i := by
  intro x hx
  have hnot : x ∉ box d (t / K ^ 5) := (of_decide_eq_true (List.mem_filter.1 hx).2).2
  have hex : ∃ i : Fin d, t / K ^ 5 < x i := by
    by_contra h
    push Not at h
    exact hnot (mem_box_iff.2 h)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_, Nat.zero_lt_of_lt hi⟩
  have hKpos : (0 : ℝ) < (K : ℝ) ^ 5 := by positivity
  have hdiv : t < (t / K ^ 5 + 1) * K ^ 5 := by
    have := Nat.lt_div_mul_add (a := t) (b := K ^ 5) (pow_pos hK 5)
    nlinarith
  have h1 : (t : ℝ) / (K : ℝ) ^ 5 ≤ ((t / K ^ 5 + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hKpos]
    exact_mod_cast hdiv.le
  have h2 : ((t / K ^ 5 + 1 : ℕ) : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hi
  linarith [show (1 / (K : ℝ) ^ 5) * (t : ℝ) = (t : ℝ) / (K : ℝ) ^ 5 by ring]

/-- Sum of `List.map f (List.finRange K)` equals `∑ k : Fin K, f k`. -/
theorem list_sum_map_finRange {α : Type*} [AddCommMonoid α] {K : ℕ} (f : Fin K → α) :
    ((List.finRange K).map f).sum = ∑ k : Fin K, f k := by
  have h1 : ((List.finRange K).map f).sum = (((List.finRange K).map f : List α) : Multiset α).sum :=
    (Multiset.sum_coe _).symm
  rw [h1]
  have h2 : (((List.finRange K).map f : List α) : Multiset α) =
      (Finset.univ : Finset (Fin K)).val.map f := rfl
  rw [h2]
  rfl

/-- Elementwise subset inclusion lifts to sums of lists of finsets. -/
theorem list_sum_forall₂_subset {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {l₁ l₂ : List (Finset α)} (h : List.Forall₂ (fun A B ↦ A ⊆ B) l₁ l₂) :
    l₁.sum ⊆ l₂.sum := by
  induction h with
  | nil => exact Finset.Subset.rfl
  | cons h1 _ ih =>
    simp only [List.sum_cons]
    exact Finset.add_subset_add h1 ih

/-- Complete deterministic invariant on every trace in the support of `fastSubsetSumRec`. -/
theorem fastSubsetSumRec_support_inv (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (K : ℕ) (hK : 8 ≤ K) (X : List (Fin d → ℕ)) (t : ℕ)
    {tr : SubsetSumTrace d} (htr : tr ∈ (fastSubsetSumRec d C_conv K hK X t).support) :
    tr.output ⊆ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧
    (0 : Fin d → ℕ) ∈ tr.output ∧
    tr.recCalls ≤ tr.depth * X.length ∧
    (∀ ℓ, tr.depth < ℓ → tr.levelInputs ℓ = []) ∧
    (∀ ℓ, (tr.levelInputs ℓ).length ≤ K ^ ℓ) ∧
    (∀ ℓ, ∀ Y ∈ tr.levelInputs ℓ, 1 ≤ Y.length) ∧
    (∀ ℓ, ((tr.levelInputs ℓ).map Multiset.ofList).sum ≤ (X : Multiset (Fin d → ℕ))) := by
  induction t using Nat.strong_induction_on generalizing X tr with
  | ind t ih =>
    by_cases hbase : X.length ≤ 1 ∨ t ≤ 1
    · rw [fastSubsetSumRec_base d C_conv K hK X t hbase] at htr
      by_cases hemp : X.isEmpty
      · simp only [hemp, ↓reduceIte, PMF.mem_support_pure_iff] at htr
        subst htr
        refine ⟨?_, Finset.mem_singleton_self 0, by simp, fun _ _ ↦ rfl,
          fun _ ↦ by simp, fun _ _ h ↦ by simp at h, fun _ ↦ by simp⟩
        intro z hz
        rw [Finset.mem_singleton.1 hz]
        exact zero_mem_subsetSumsUpTo d _ t
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at htr
        subst htr
        have hXpos : 1 ≤ X.length := by
          cases X with
          | nil => simp at hemp
          | cons _ _ => simp
        refine ⟨by simp [bellmanAlg_eval], by simp [bellmanAlg_eval], by simp,
          fun ℓ hℓ ↦ by simp [Nat.ne_of_gt hℓ],
          fun ℓ ↦ by dsimp only; split_ifs with hℓ0 <;> simp [hℓ0],
          fun ℓ Y hY ↦ by
            dsimp only at hY
            split_ifs at hY
            · rw [List.mem_singleton.1 hY]; exact hXpos
            · simp at hY,
          fun ℓ ↦ by dsimp only; split_ifs <;> simp⟩
    · rw [fastSubsetSumRec_step d C_conv K hK X t hbase] at htr
      dsimp only at htr
      set X_S := X.filter fun x ↦ decide (x ∈ box d (t / K ^ 5))
      set X_L := X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d (t / K ^ 5))
      set t' := smallTarget K t
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at htr
      obtain ⟨f, _, trs, htrs_supp, rfl⟩ := htr
      have ht'_lt : t' < t := by
        have := smallTarget_le_half_of_ge_four (t := t) (by omega : 4 ≤ K)
        omega
      have hfor₂ := pmfList_support_forall₂
        (fun k : Fin K ↦ fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
        (fun k ctr ↦
          ctr.output ⊆ subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d → ℕ)) t' ∧
          (0 : Fin d → ℕ) ∈ ctr.output ∧
          ctr.recCalls ≤ ctr.depth * (partitionPart X_S f k).length ∧
          (∀ ℓ, ctr.depth < ℓ → ctr.levelInputs ℓ = []) ∧
          (∀ ℓ, (ctr.levelInputs ℓ).length ≤ K ^ ℓ) ∧
          (∀ ℓ, ∀ Y ∈ ctr.levelInputs ℓ, 1 ≤ Y.length) ∧
          (∀ ℓ, ((ctr.levelInputs ℓ).map Multiset.ofList).sum ≤
            (partitionPart X_S f k : Multiset (Fin d → ℕ))))
        (List.finRange K)
        (fun k _ ctr hctr ↦ ih t' ht'_lt (partitionPart X_S f k) hctr)
        trs htrs_supp
      have hconv_eq : (lvConvFold C_conv (trs.map (·.output))).1 = (trs.map (·.output)).sum :=
        lvConvFold_fst C_conv _
      have hZsmall_sub : (lvConvFold C_conv (trs.map (·.output))).1 ∩ box d t ⊆
          subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t := by
        rw [hconv_eq]
        have hsum_sub : (trs.map (·.output)).sum ⊆
            ∑ k : Fin K, subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d → ℕ)) t' := by
          rw [← list_sum_map_finRange]
          refine list_sum_forall₂_subset ?_
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          exact hfor₂.flip.imp fun _ _ h ↦ h.1
        exact (Finset.inter_subset_inter_right hsum_sub).trans
          (sum_subsetSumsUpTo_partitionPart_subset X_S f t' t)
      have h0_Zsmall : (0 : Fin d → ℕ) ∈ (lvConvFold C_conv (trs.map (·.output))).1 ∩ box d t := by
        refine Finset.mem_inter.2 ⟨?_, zero_mem_box d t⟩
        rw [hconv_eq]
        have h0_all : ∀ Z ∈ trs.map (·.output), (0 : Fin d → ℕ) ∈ Z := by
          intro Z hZ
          obtain ⟨ctr, hctr, rfl⟩ := List.mem_map.1 hZ
          obtain ⟨_, _, hinv⟩ := forall₂_mem_right hfor₂ hctr
          exact hinv.2.1
        have hsum0 : ∀ L : List (Finset (Fin d → ℕ)), (∀ Z ∈ L, (0 : Fin d → ℕ) ∈ Z) →
            (0 : Fin d → ℕ) ∈ L.sum := by
          intro L
          induction L with
          | nil => intro _; exact Finset.mem_singleton_self 0
          | cons Z Zs ihs =>
            intro hZ0
            rw [List.sum_cons]
            simpa using Finset.add_mem_add (hZ0 Z (List.mem_cons_self ..))
              (ihs fun W hW ↦ hZ0 W (List.mem_cons_of_mem Z hW))
        exact hsum0 (trs.map (·.output)) h0_all
      have hlarge := (largeItems_lv_theorem d C_conv hC (1 / (K : ℝ) ^ 5) (by positivity) X_L
        ((lvConvFold C_conv (trs.map (·.output))).1 ∩ box d t) t Finset.inter_subset_right
        (large_items_filter_spec (by omega) X t)).1
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlarge]
        intro z hz
        obtain ⟨hadd, hbox⟩ := Finset.mem_inter.1 hz
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hadd
        have hu' := mem_subsetSumsUpTo_iff.1 (hZsmall_sub hu)
        have hv' := mem_subsetSumsUpTo_iff.1 hv
        refine mem_subsetSumsUpTo_iff.2 ⟨?_, mem_box_iff.1 hbox⟩
        have hadd_mem : u + v ∈ subsetSums ((X_S : Multiset (Fin d → ℕ)) +
            (X_L : Multiset (Fin d → ℕ))) := by
          rw [subsetSums_add]
          exact Finset.add_mem_add hu'.1 hv'.1
        exact subsetSums_mono (filter_disjoint_add_le X (t / K ^ 5) t) hadd_mem
      · rw [hlarge]
        exact Finset.mem_inter.2 ⟨by
          simpa using Finset.add_mem_add h0_Zsmall (zero_mem_subsetSumsUpTo d _ t),
          zero_mem_box d t⟩
      · set D := (trs.map (·.depth)).foldl max 0
        have hstep_le : List.Forall₂
            (fun k (ctr : SubsetSumTrace d) ↦
              (if (partitionPart X_S f k).isEmpty then 0 else 1 + ctr.recCalls) ≤
                (1 + D) * (partitionPart X_S f k).length)
            (List.finRange K) trs := by
          have hD_ge : ∀ ctr ∈ trs, ctr.depth ≤ D := fun ctr hctr ↦
            ((foldl_max_le_iff (trs.map (·.depth)) 0 D).1 le_rfl).2 ctr.depth
              (List.mem_map.2 ⟨ctr, hctr, rfl⟩)
          refine (forall₂_and_mem_right hfor₂).imp fun k ctr ⟨hinv, hmem⟩ ↦ ?_
          by_cases hk : (partitionPart X_S f k).isEmpty
          · simp [hk]
          · simp only [hk, Bool.false_eq_true, ↓reduceIte]
            have hpos : 1 ≤ (partitionPart X_S f k).length := by
              cases h : partitionPart X_S f k with
              | nil => simp [h] at hk
              | cons _ _ => simp
            have hd_le : ctr.depth ≤ D := hD_ge ctr hmem
            have hrc := hinv.2.2.1
            have h1 : ctr.depth * (partitionPart X_S f k).length ≤
                D * (partitionPart X_S f k).length := Nat.mul_le_mul_right _ hd_le
            calc
              1 + ctr.recCalls ≤ (partitionPart X_S f k).length +
                  D * (partitionPart X_S f k).length := by omega
              _ = (1 + D) * (partitionPart X_S f k).length := by ring
        have hsum_rec : ((List.finRange K).zip trs).foldl
            (fun acc p ↦ acc + if (partitionPart X_S f p.1).isEmpty then 0 else 1 + p.2.recCalls)
            0 ≤ (1 + D) * ((List.finRange K).map fun k ↦ (partitionPart X_S f k).length).sum := by
          have haux : ∀ (l₁ : List (Fin K)) (l₂ : List (SubsetSumTrace d)),
              List.Forall₂ (fun k ctr ↦
                (if (partitionPart X_S f k).isEmpty then 0 else 1 + ctr.recCalls) ≤
                  (1 + D) * (partitionPart X_S f k).length) l₁ l₂ →
              ∀ a₀, (l₁.zip l₂).foldl (fun acc p ↦
                acc + if (partitionPart X_S f p.1).isEmpty then 0 else 1 + p.2.recCalls) a₀ ≤
                a₀ + (1 + D) * (l₁.map fun k ↦ (partitionPart X_S f k).length).sum := by
            intro l₁ l₂ h
            induction h with
            | nil => intro a₀; simp
            | @cons k ctr l₁' l₂' h1 _ ihs =>
              intro a₀
              simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, List.sum_cons,
                Nat.mul_add]
              have h2 := ihs (a₀ + if (partitionPart X_S f k).isEmpty then 0 else 1 + ctr.recCalls)
              omega
          simpa using haux (List.finRange K) trs hstep_le 0
        rw [list_sum_map_finRange, sum_length_partitionPart] at hsum_rec
        exact hsum_rec.trans (Nat.mul_le_mul_left _ (List.length_filter_le _ _))
      · intro ℓ hℓ
        cases ℓ with
        | zero => omega
        | succ ℓ' =>
          dsimp only
          rw [List.flatMap_eq_nil_iff]
          intro ctr hctr
          obtain ⟨k, _, hinv⟩ := forall₂_mem_right hfor₂ hctr
          have hd_le : ctr.depth ≤ (trs.map (·.depth)).foldl max 0 :=
            ((foldl_max_le_iff (trs.map (·.depth)) 0 _).1 le_rfl).2 ctr.depth
              (List.mem_map.2 ⟨ctr, hctr, rfl⟩)
          exact hinv.2.2.2.1 ℓ' (by omega)
      · intro ℓ
        cases ℓ with
        | zero => simp
        | succ ℓ' =>
          dsimp only
          rw [List.length_flatMap]
          have hle : ∀ ctr ∈ trs, (ctr.levelInputs ℓ').length ≤ K ^ ℓ' := fun ctr hctr ↦ by
            obtain ⟨_, _, hinv⟩ := forall₂_mem_right hfor₂ hctr
            exact hinv.2.2.2.2.1 ℓ'
          have hsum_le : (trs.map fun ctr ↦ (ctr.levelInputs ℓ').length).sum ≤
              trs.length * K ^ ℓ' := by
            simpa using (List.sum_le_length_nsmul (trs.map fun ctr ↦ (ctr.levelInputs ℓ').length)
              (K ^ ℓ') (fun n hn ↦ by
                obtain ⟨ctr, hctr, rfl⟩ := List.mem_map.1 hn; exact hle ctr hctr))
          have hlen_trs : trs.length = K := by
            rw [← hfor₂.length_eq, List.length_finRange]
          rw [hlen_trs] at hsum_le
          rw [pow_succ']
          exact hsum_le
      · intro ℓ Y hY
        cases ℓ with
        | zero =>
          rw [List.mem_singleton.1 hY]; omega
        | succ ℓ' =>
          obtain ⟨ctr, hctr, hYctr⟩ := List.mem_flatMap.1 hY
          obtain ⟨_, _, hinv⟩ := forall₂_mem_right hfor₂ hctr
          exact hinv.2.2.2.2.2.1 ℓ' Y hYctr
      · intro ℓ
        cases ℓ with
        | zero => simp
        | succ ℓ' =>
          dsimp only
          have hfm : ∀ L : List (SubsetSumTrace d),
              ((L.flatMap (·.levelInputs ℓ')).map Multiset.ofList).sum =
              (L.map fun ctr ↦ ((ctr.levelInputs ℓ').map Multiset.ofList).sum).sum := by
            intro L
            induction L with
            | nil => simp
            | cons c cs ihs =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons, ihs]
          rw [hfm trs]
          have hle_parts : (trs.map fun ctr ↦ ((ctr.levelInputs ℓ').map Multiset.ofList).sum).sum ≤
              ((List.finRange K).map fun k ↦
                (partitionPart X_S f k : Multiset (Fin d → ℕ))).sum := by
            have hfor_sum : List.Forall₂ (fun k (ctr : SubsetSumTrace d) ↦
                ((ctr.levelInputs ℓ').map Multiset.ofList).sum ≤
                  (partitionPart X_S f k : Multiset (Fin d → ℕ)))
                (List.finRange K) trs := hfor₂.imp fun _ _ h ↦ h.2.2.2.2.2.2 ℓ'
            have haux : ∀ (l₁ : List (Fin K)) (l₂ : List (SubsetSumTrace d)),
                List.Forall₂ (fun k (ctr : SubsetSumTrace d) ↦
                  ((ctr.levelInputs ℓ').map Multiset.ofList).sum ≤
                    (partitionPart X_S f k : Multiset (Fin d → ℕ))) l₁ l₂ →
                (l₂.map fun ctr ↦ ((ctr.levelInputs ℓ').map Multiset.ofList).sum).sum ≤
                  (l₁.map fun k ↦ (partitionPart X_S f k : Multiset (Fin d → ℕ))).sum := by
              intro l₁ l₂ h
              induction h with
              | nil => simp
              | cons h1 _ ihs =>
                simp only [List.map_cons, List.sum_cons]
                exact add_le_add h1 ihs
            exact haux (List.finRange K) trs hfor_sum
          rw [list_sum_map_finRange, sum_multiset_partitionPart] at hle_parts
          exact hle_parts.trans (Multiset.coe_le.2 List.filter_sublist.subperm)

/-! ### Lemma 4.4 (`lem:subset-sum-rec-calls`, `main.tex:641-647`) -/

private theorem sum_cube_good_le {K m : ℕ} (a : Fin K → ℕ)
    (hsum : ∑ k : Fin K, a k ≤ m) (hmax : ∀ k : Fin K, a k ≤ m / 2) :
    ∑ k : Fin K, (a k : ℝ) ^ 3 ≤ ((1 : ℝ) / 4) * (m : ℝ) ^ 3 := by
  have hm2 : ∀ k : Fin K, (a k : ℝ) ≤ (m : ℝ) / 2 := fun k ↦ by
    have h1 : 2 * a k ≤ m := by have := hmax k; omega
    have h2 : 2 * (a k : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  calc
    ∑ k : Fin K, (a k : ℝ) ^ 3
      = ∑ k : Fin K, (a k : ℝ) ^ 2 * (a k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k : Fin K, ((m : ℝ) / 2) ^ 2 * (a k : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hm2 k) 2) (Nat.cast_nonneg _)
    _ = ((m : ℝ) / 2) ^ 2 * ∑ k : Fin K, (a k : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ ((m : ℝ) / 2) ^ 2 * (m : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast hsum
    _ = ((1 : ℝ) / 4) * (m : ℝ) ^ 3 := by ring

private theorem sum_cube_le {K m : ℕ} (a : Fin K → ℕ) (hsum : ∑ k : Fin K, a k ≤ m) :
    ∑ k : Fin K, (a k : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := by
  have hmax : ∀ k : Fin K, (a k : ℝ) ≤ (m : ℝ) := fun k ↦ by
    have h1 : a k ≤ ∑ j : Fin K, a j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    exact_mod_cast h1.trans hsum
  calc
    ∑ k : Fin K, (a k : ℝ) ^ 3
      = ∑ k : Fin K, (a k : ℝ) ^ 2 * (a k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k : Fin K, (m : ℝ) ^ 2 * (a k : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax k) 2) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 * ∑ k : Fin K, (a k : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ (m : ℝ) ^ 2 * (m : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast hsum
    _ = (m : ℝ) ^ 3 := by ring

/-- Exponential tail bound on recursion depth of `fastSubsetSumRec`: for every `h ≥ 1`,
`Pr[depth ≥ h] ≤ |X|^3 * (5 / 8)^h`. -/
theorem fastSubsetSumRec_depth_tail (d : ℕ) (C_conv : ℝ) (K : ℕ) (hK : 8 ≤ K)
    (X : List (Fin d → ℕ)) (t h : ℕ) (hh : 1 ≤ h) :
    ((fastSubsetSumRec d C_conv K hK X t).toOuterMeasure {tr | h ≤ tr.depth}).toReal ≤
      (X.length : ℝ) ^ 3 * (5 / 8 : ℝ) ^ h := by
  induction t using Nat.strong_induction_on generalizing X h with
  | ind t ih =>
    by_cases hbase : X.length ≤ 1 ∨ t ≤ 1
    · rw [fastSubsetSumRec_base d C_conv K hK X t hbase]
      split_ifs
      · rw [toOuterMeasure_pure_apply]
        have hnot : ¬ (h ≤ 0) := by omega
        simp only [Set.mem_ofPred_eq, hnot, ↓reduceIte, ENNReal.toReal_zero]
        positivity
      · rw [toOuterMeasure_pure_apply]
        have hnot : ¬ (h ≤ 0) := by omega
        simp only [Set.mem_ofPred_eq, hnot, ↓reduceIte, ENNReal.toReal_zero]
        positivity
    · have hX2 : 2 ≤ X.length := by omega
      by_cases hh1 : h = 1
      · subst hh1
        have hle1 : ((fastSubsetSumRec d C_conv K hK X t).toOuterMeasure
            {tr : SubsetSumTrace d | 1 ≤ tr.depth}).toReal ≤ 1 := by
          have := Cslib.Probability.PMF.toOuterMeasure_le_one
            (fastSubsetSumRec d C_conv K hK X t)
            {tr : SubsetSumTrace d | 1 ≤ tr.depth}
          exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
        have h5 : (1 : ℝ) ≤ (X.length : ℝ) ^ 3 * (5 / 8 : ℝ) ^ 1 := by
          have hx : (2 : ℝ) ≤ (X.length : ℝ) := by exact_mod_cast hX2
          nlinarith [sq_nonneg ((X.length : ℝ) - 2)]
        exact hle1.trans h5
      · rw [fastSubsetSumRec_step d C_conv K hK X t hbase]
        dsimp only
        have hh2 : 2 ≤ h := by omega
        set h' := h - 1
        have hh'1 : 1 ≤ h' := by omega
        have hh_eq : h = h' + 1 := by omega
        let : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 (by omega)
        set X_S := X.filter fun x ↦ decide (x ∈ box d (t / K ^ 5))
        set X_L := X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d (t / K ^ 5))
        set t' := smallTarget K t
        have ht'_lt : t' < t := by
          have := smallTarget_le_half_of_ge_four (t := t) (by omega : 4 ≤ K)
          omega
        let mkTrace : (Fin X_S.length → Fin K) → List (SubsetSumTrace d) → SubsetSumTrace d :=
          fun f trs ↦
            let convRes := lvConvFold C_conv (trs.map (·.output))
            let Z_small := convRes.1 ∩ box d t
            let largeRes := largeItemsLvExec d C_conv (1 / (K : ℝ) ^ 5) X_L Z_small t
            let childDepth := (trs.map (·.depth)).foldl max 0
            let childRecCalls := ((List.finRange K).zip trs).foldl
              (fun acc p ↦
                acc + if (partitionPart X_S f p.1).isEmpty then 0 else 1 + p.2.recCalls) 0
            { output := largeRes.1
              cost := ((X.length + K + 1 : ℕ) : ℝ) + (trs.map (·.cost)).sum +
                convRes.2 + ((convRes.1.card + 1 : ℕ) : ℝ) + largeRes.2
              depth := 1 + childDepth
              recCalls := childRecCalls
              levelInputs := fun ℓ ↦ match ℓ with
                | 0 => [X]
                | ℓ' + 1 => trs.flatMap (·.levelInputs ℓ') }
        have hcond : ∀ f : Fin X_S.length → Fin K,
            (((pmfList (fun k : Fin K ↦
                fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
              (List.finRange K)).map (mkTrace f)).toOuterMeasure
                {tr : SubsetSumTrace d | h ≤ tr.depth}).toReal ≤
              ∑ k : Fin K, ((partitionPart X_S f k).length : ℝ) ^ 3 * (5 / 8 : ℝ) ^ h' := by
          intro f
          rw [toOuterMeasure_map_eq]
          have hsub : (mkTrace f ⁻¹' {tr : SubsetSumTrace d | h ≤ tr.depth}) ⊆
              {trs : List (SubsetSumTrace d) |
                ¬ List.Forall₂ (fun (_ : Fin K) (ctr : SubsetSumTrace d) ↦ ctr.depth < h')
                  (List.finRange K) trs} := by
            intro trs htrs hfor
            have hall : ∀ ctr ∈ trs, ctr.depth ≤ h' - 1 := fun ctr hctr ↦ by
              obtain ⟨_, _, hlt⟩ := forall₂_mem_right hfor hctr
              omega
            have hmax : (trs.map (·.depth)).foldl max 0 ≤ h' - 1 := by
              rw [foldl_max_le_iff]
              refine ⟨Nat.zero_le _, fun n hn ↦ ?_⟩
              obtain ⟨ctr, hctr, rfl⟩ := List.mem_map.1 hn
              exact hall ctr hctr
            have hdep_le : h ≤ 1 + (trs.map (·.depth)).foldl max 0 := htrs
            omega
          let childPMF := pmfList (fun k : Fin K ↦
            fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t') (List.finRange K)
          have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top childPMF _)
            (childPMF.toOuterMeasure.mono hsub)
          refine hmono.trans ((toOuterMeasure_pmfList_not_forall₂_toReal_le _ _ _).trans ?_)
          rw [list_sum_map_finRange]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have heq_set : {ctr : SubsetSumTrace d | ¬ ctr.depth < h'} =
              {ctr : SubsetSumTrace d | h' ≤ ctr.depth} := by
            ext ctr; simp [not_lt]
          rw [heq_set]
          exact ih t' ht'_lt (partitionPart X_S f k) h' hh'1
        by_cases hXS2 : X_S.length ≤ 1
        · have h0 : ∀ f : Fin X_S.length → Fin K,
              (((pmfList (fun k : Fin K ↦
                  fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
                (List.finRange K)).map (mkTrace f)).toOuterMeasure
                  {tr : SubsetSumTrace d | h ≤ tr.depth}).toReal ≤ 0 := by
            intro f
            rw [toOuterMeasure_map_eq]
            have hle0 := toOuterMeasure_toReal_mono_on_support
              (pmfList (fun k : Fin K ↦
                  fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
                (List.finRange K))
              (s := mkTrace f ⁻¹' {tr : SubsetSumTrace d | h ≤ tr.depth})
              (t := ∅) fun trs htrs hdep ↦ by
                have hfor := pmfList_support_forall₂
                  (fun k : Fin K ↦ fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
                  (fun _ ctr ↦ ctr.depth = 0)
                  (List.finRange K)
                  (fun k _ ctr hctr ↦ by
                    have hk_le1 : (partitionPart X_S f k).length ≤ 1 := by
                      have h1 : (partitionPart X_S f k).length ≤ X_S.length := by
                        rw [← sum_length_partitionPart X_S f]
                        exact Finset.single_le_sum (f := fun j ↦ (partitionPart X_S f j).length)
                          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
                      omega
                    rw [fastSubsetSumRec_base d C_conv K hK _ t' (Or.inl hk_le1)] at hctr
                    split_ifs at hctr <;>
                      (simp only [PMF.mem_support_pure_iff] at hctr; subst hctr; rfl))
                  trs htrs
                have hmax : (trs.map (·.depth)).foldl max 0 ≤ 0 := by
                  rw [foldl_max_le_iff]
                  refine ⟨le_rfl, fun n hn ↦ ?_⟩
                  obtain ⟨ctr, hctr, rfl⟩ := List.mem_map.1 hn
                  obtain ⟨_, _, h0d⟩ := forall₂_mem_right hfor hctr
                  omega
                have hdep_le : h ≤ 1 + (trs.map (·.depth)).foldl max 0 := hdep
                omega
            simpa [toOuterMeasure_empty_eq_zero] using hle0
          have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_le
            (Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K))
            (fun f ↦ (pmfList (fun k : Fin K ↦
                fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
              (List.finRange K)).map (mkTrace f))
            {tr : SubsetSumTrace d | h ≤ tr.depth} (error := 0) (fun f ↦ by
              have hle := h0 f
              have hEq0 : (((pmfList (fun k : Fin K ↦
                  fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
                (List.finRange K)).map (mkTrace f)).toOuterMeasure
                  {tr : SubsetSumTrace d | h ≤ tr.depth}).toReal = 0 :=
                le_antisymm hle ENNReal.toReal_nonneg
              have hnt := Cslib.Probability.PMF.toOuterMeasure_ne_top
                ((pmfList (fun k : Fin K ↦
                    fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
                  (List.finRange K)).map (mkTrace f)) {tr : SubsetSumTrace d | h ≤ tr.depth}
              refine le_of_eq ?_
              by_contra hne0
              exact (ENNReal.toReal_pos hne0 hnt).ne' hEq0)
          have hres0 : (((Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K)).bind
              fun f ↦ (pmfList (fun k : Fin K ↦
                fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
              (List.finRange K)).map (mkTrace f)).toOuterMeasure
              {tr : SubsetSumTrace d | h ≤ tr.depth}).toReal = 0 := by
            rw [le_antisymm hbind bot_le, ENNReal.toReal_zero]
          change (((Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K)).bind
              fun f ↦ (pmfList (fun k : Fin K ↦
                fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
              (List.finRange K)).map (mkTrace f)).toOuterMeasure
              {tr : SubsetSumTrace d | h ≤ tr.depth}).toReal ≤ _
          rw [hres0]; positivity
        · have hXS_ge2 : 2 ≤ X_S.length := by omega
          have hXS_le_X : X_S.length ≤ X.length := List.length_filter_le _ _
          have htot := Cslib.Probability.PMF.toOuterMeasure_bind_toReal_le_mul_add_mul
            (Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K))
            (fun f ↦ (pmfList (fun k : Fin K ↦
                fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
              (List.finRange K)).map (mkTrace f))
            {f | isGoodPartition f} {tr : SubsetSumTrace d | h ≤ tr.depth}
            (a₁ := ((1 : ℝ) / 4) * (X.length : ℝ) ^ 3 * (5 / 8 : ℝ) ^ h')
            (a₂ := (X.length : ℝ) ^ 3 * (5 / 8 : ℝ) ^ h')
            (by positivity) (by positivity)
            (fun f _ hgood ↦ (hcond f).trans (by
              rw [← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine sum_cube_good_le (fun k ↦ (partitionPart X_S f k).length)
                ((sum_length_partitionPart X_S f).le.trans hXS_le_X) (fun k ↦ ?_)
              have hlen := length_partitionPart X_S f k
              have hg := hgood k
              omega))
            (fun f _ _ ↦ (hcond f).trans (by
              rw [← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact sum_cube_le (fun k ↦ (partitionPart X_S f k).length)
                ((sum_length_partitionPart X_S f).le.trans hXS_le_X)))
          have hpbad : ((Cslib.Probability.PMF.uniformOfFintype
              (Fin X_S.length → Fin K)).toOuterMeasure ({f | isGoodPartition f})ᶜ).toReal ≤
              (1 : ℝ) / 2 := bad_partition_prob_le hK hXS_ge2
          have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
            (Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K))
            {f | isGoodPartition f}
          have hC_nn : 0 ≤ (X.length : ℝ) ^ 3 * (5 / 8 : ℝ) ^ h' := by positivity
          have hpow_split : (5 / 8 : ℝ) ^ h = (5 / 8 : ℝ) ^ h' * (5 / 8 : ℝ) := by
            rw [hh_eq, pow_succ]
          change (((Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K)).bind
              fun f ↦ (pmfList (fun k : Fin K ↦
                fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
              (List.finRange K)).map (mkTrace f)).toOuterMeasure
              {tr : SubsetSumTrace d | h ≤ tr.depth}).toReal ≤ _
          rw [hpow_split]
          nlinarith

/-- **Lemma 4.4 (`lem:subset-sum-rec-calls`, `main.tex:641-647`)**:
For `1 ≤ X.length`, with probability at least `1 - 1 / |X|^40`, the recursion depth of
Algorithm 3 (`fastSubsetSumPMF`) is at most `400 * log |X|` and the number of non-trivial
recursive calls is at most `400 * |X| * log |X|`. -/
theorem subsetSum_recCalls_prob (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (X : List (Fin d → ℕ)) (hX : 1 ≤ X.length) (t s : ℕ) :
    let p := fastSubsetSumPMF d C_conv X t s
    let good : Set (SubsetSumTrace d) :=
      {tr | (tr.depth : ℝ) ≤ 400 * Real.log (X.length : ℝ) ∧
        (tr.recCalls : ℝ) ≤ 400 * (X.length : ℝ) * Real.log (X.length : ℝ)}
    1 - 1 / (X.length : ℝ) ^ 40 ≤ (p.toOuterMeasure good).toReal := by
  dsimp only
  set p := fastSubsetSumPMF d C_conv X t s
  set good : Set (SubsetSumTrace d) :=
    {tr | (tr.depth : ℝ) ≤ 400 * Real.log (X.length : ℝ) ∧
      (tr.recCalls : ℝ) ≤ 400 * (X.length : ℝ) * Real.log (X.length : ℝ)}
  by_cases hX1 : X.length = 1
  · rw [hX1]; simp only [Nat.cast_one, one_pow, div_one, sub_self]
    exact ENNReal.toReal_nonneg
  · have hX2 : 2 ≤ X.length := by omega
    set h := ⌊400 * Real.log (X.length : ℝ)⌋₊ + 1
    have hlog_pos : (1 : ℝ) / 2 ≤ Real.log (X.length : ℝ) := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
          have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
          have hinv : (1 / 2 : ℝ) ≤ (Real.exp ((1 : ℝ) / 2))⁻¹ := by
            rw [← Real.exp_neg]
            linarith [Real.add_one_le_exp (-(1 : ℝ) / 2)]
          have hmul := mul_le_mul_of_nonneg_right hinv hpos.le
          rw [inv_mul_cancel₀ hpos.ne'] at hmul
          linarith
        exact (Real.le_log_iff_exp_le (by norm_num)).2 h1
      exact hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX2))
    have hh_gt : 400 * Real.log (X.length : ℝ) < (h : ℝ) := by
      dsimp only [h]
      exact_mod_cast Nat.lt_floor_add_one (400 * Real.log (X.length : ℝ))
    have hcompl_sub : ∀ tr ∈ p.support, tr ∈ goodᶜ →
        tr ∈ {tr : SubsetSumTrace d | h ≤ tr.depth} := by
      intro tr htr hnot
      by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      have hdep_le : (tr.depth : ℝ) ≤ 400 * Real.log (X.length : ℝ) := by
        have h1 : tr.depth ≤ ⌊400 * Real.log (X.length : ℝ)⌋₊ := by omega
        exact (Nat.cast_le.2 h1).trans (Nat.floor_le (by linarith))
      rw [show p = fastSubsetSumRec d C_conv (subsetSumK d X.length s)
        (subsetSumK_ge_eight d X.length s) X t from fastSubsetSumPMF_eq ..] at htr
      have hrc := (fastSubsetSumRec_support_inv d C_conv hC _ _ X t htr).2.2.1
      have hrc_r : (tr.recCalls : ℝ) ≤ 400 * (X.length : ℝ) * Real.log (X.length : ℝ) := by
        have h1 : (tr.recCalls : ℝ) ≤ (tr.depth : ℝ) * (X.length : ℝ) := by exact_mod_cast hrc
        nlinarith [Nat.cast_nonneg (α := ℝ) X.length]
      exact hnot ⟨hdep_le, hrc_r⟩
    have htail : (p.toOuterMeasure {tr : SubsetSumTrace d | h ≤ tr.depth}).toReal ≤
        (X.length : ℝ) ^ 3 * (5 / 8 : ℝ) ^ h := by
      rw [show p = fastSubsetSumRec d C_conv (subsetSumK d X.length s)
        (subsetSumK_ge_eight d X.length s) X t from fastSubsetSumPMF_eq ..]
      exact fastSubsetSumRec_depth_tail d C_conv (subsetSumK d X.length s)
        (subsetSumK_ge_eight d X.length s) X t h (by omega)
    have hpow_le : (5 / 8 : ℝ) ^ h ≤ Real.exp (-(150 * Real.log (X.length : ℝ))) := by
      have h58 : (5 / 8 : ℝ) ≤ Real.exp (-(3 / 8 : ℝ)) := by
        have := Real.add_one_le_exp (-(3 / 8 : ℝ))
        linarith
      have h1 : (5 / 8 : ℝ) ^ h ≤ (Real.exp (-(3 / 8 : ℝ))) ^ h :=
        pow_le_pow_left₀ (by norm_num) h58 h
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.2 ?_)
      linarith
    have hXpos : (0 : ℝ) < (X.length : ℝ) := Nat.cast_pos.2 hX
    have hexp_eq : Real.exp (-(150 * Real.log (X.length : ℝ))) = (X.length : ℝ) ^ (-150 : ℝ) := by
      rw [Real.rpow_def_of_pos hXpos]; congr 1; ring
    have h40 : (X.length : ℝ) ^ 3 * (5 / 8 : ℝ) ^ h ≤ 1 / (X.length : ℝ) ^ 40 := by
      calc
        (X.length : ℝ) ^ 3 * (5 / 8 : ℝ) ^ h
          ≤ (X.length : ℝ) ^ 3 * (X.length : ℝ) ^ (-150 : ℝ) := by
              rw [← hexp_eq]
              exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (X.length : ℝ) ^ ((3 : ℝ) + (-150 : ℝ)) := by
              rw [← Real.rpow_natCast (X.length : ℝ) 3, ← Real.rpow_add hXpos]; norm_num
        _ = (X.length : ℝ) ^ (-147 : ℝ) := by norm_num
        _ ≤ (X.length : ℝ) ^ (-40 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)
        _ = 1 / (X.length : ℝ) ^ 40 := by
              rw [show (-40 : ℝ) = -((40 : ℕ) : ℝ) by norm_num, Real.rpow_neg hXpos.le,
                Real.rpow_natCast, one_div]
    have hbad : (p.toOuterMeasure goodᶜ).toReal ≤ 1 / (X.length : ℝ) ^ 40 :=
      (toOuterMeasure_toReal_mono_on_support p hcompl_sub).trans (htail.trans h40)
    have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p good
    linarith


end Papers.arxiv_2410_21942
