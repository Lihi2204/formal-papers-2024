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
import Papers.arxiv_2401_13066.SchnorrTestApprox
import Papers.arxiv_2401_13066.WeightedTestPredictors

/-!
# Section 4: Schnorr Randomness, Weak Optimality, and Existence of Random Sequences

Formalizes Section 4 of Lenhart K. Schubert, *Predictability and Randomness*
(`arXiv:2401.13066v1`):

- **Lemma 2** (`sum_prefixFree_mlTest_growth_le`, `main.tex:1281-1295`): prefix-free weighted sum
  bound `∑_{y ∈ Y ∩ V_{g(|y|)}} g(|y|) p(y) ≤ (g(k) + 1) 2^{-g(k)}`.
- **Theorem 10** (`isSchnorrRandomRel_iff_isWeaklyOptimalFor`, `main.tex:1298-1384`): `z` is
  Schnorr random relative to `p` iff `p` is weakly optimal for `z`.
- **Corollary** (`isSchnorrRandom_iff_not_isPredictable`, `main.tex:1398-1402`): `z` is Schnorr
  random iff `z` is not predictable.
- **Existence & Non-Vacuity** (`exists_isMLRandomRel_of_pos`, `isMLRandomRel_nonvacuity`,
  `isSchnorrRandomRel_nonvacuity`): every positive recursive distribution admits a sequence that is
  Martin-Löf random, Schnorr random, and weakly optimal relative to it.
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology
open scoped ENNReal

/-! ### Helper Lemmas for Prefix Extensions, Numerosity, and Computable Search -/

private lemma disjoint_append_prefix {F₀ F₁ : Finset (List Bool)} {x : List Bool}
    (hsub₀ : ∀ y ∈ F₀, x ++ [false] <+: y) (hsub₁ : ∀ y ∈ F₁, x ++ [true] <+: y) :
    Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun y h₀ h₁ ↦ by
  obtain ⟨_, ht₀⟩ := hsub₀ y h₀; obtain ⟨_, ht₁⟩ := hsub₁ y h₁
  have := congr_arg (·[x.length]?) (ht₀.trans ht₁.symm); simp at this

private noncomputable def extWordsFinset (y : List Bool) (N : ℕ) : Finset (List Bool) :=
  (Computability.stringsOfLength N).filter (fun w ↦ y <+: w)

private lemma mem_extWordsFinset {y w : List Bool} {N : ℕ} :
    w ∈ extWordsFinset y N ↔ w.length = N ∧ y <+: w := by
  simp [extWordsFinset, Computability.mem_stringsOfLength]

private lemma extWordsFinset_self (y : List Bool) : extWordsFinset y y.length = {y} := by
  ext w; simp only [mem_extWordsFinset, Finset.mem_singleton]
  refine ⟨fun ⟨hl, t, ht⟩ ↦ ?_, fun h ↦ ⟨by simp [h], by simp [h]⟩⟩
  have h0 : t = [] := by have := congr_arg List.length ht; simpa [hl] using this
  simpa [h0] using ht.symm

private lemma extWordsFinset_succ (y : List Bool) {N : ℕ} (_hN : y.length ≤ N) :
    extWordsFinset y (N + 1) =
      (extWordsFinset y N).biUnion (fun u ↦ {u ++ [false], u ++ [true]}) := by
  ext w; simp only [mem_extWordsFinset, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hpref⟩ ↦ ?_, fun ⟨u, ⟨hlen, hp⟩, h⟩ ↦ ?_⟩
  · cases w using List.reverseRecOn with | nil => simp at hlen | append_singleton u b =>
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
    refine ⟨u, ⟨hlen, ?_⟩, by cases b <;> simp⟩
    rcases hpref with ⟨t, ht⟩; cases t using List.reverseRecOn with
    | nil => have := congr_arg List.length ht; simp at this; omega
    | append_singleton t' _ =>
      rw [← List.append_assoc] at ht; exact ⟨t', by simpa using congr_arg List.dropLast ht⟩
  · rcases h with rfl | rfl <;> exact ⟨by simp [hlen], hp.trans (List.prefix_append u _)⟩

private lemma seqDist_sum_extWordsFinset_eq {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    (y : List Bool) {N : ℕ} (hN : y.length ≤ N) : ∑ w ∈ extWordsFinset y N, p w = p y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN; clear hN; induction k with
  | zero => simp [extWordsFinset_self]
  | succ k ih =>
    rw [← Nat.add_assoc, extWordsFinset_succ y (Nat.le_add_right y.length k), Finset.sum_biUnion]
    · exact (Finset.sum_congr rfl fun u _ ↦ by
        rw [Finset.sum_pair (by simp)]; exact hp.children_sum_eq u).trans ih
    · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;>
        exact hne (by simpa using congr_arg List.dropLast h)

private lemma sum_eq_sum_biUnion_extWordsFinset {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    (F : Finset (List Bool)) (hFpf : InformationTheory.IsPrefixFree (F : Set (List Bool)))
    {N : ℕ} (hN : ∀ y ∈ F, y.length ≤ N) :
    ∑ y ∈ F, p y = ∑ w ∈ F.biUnion (fun y ↦ extWordsFinset y N), p w := by
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun y hy ↦ (seqDist_sum_extWordsFinset_eq hp y (hN y hy)).symm
  · intro y₁ hy₁ y₂ hy₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rw [mem_extWordsFinset] at hw₁ hw₂
    rcases List.prefix_or_prefix_of_prefix hw₁.2 hw₂.2 with h | h
    exacts [hne (hFpf y₁ hy₁ y₂ hy₂ h), hne.symm (hFpf y₂ hy₂ y₁ hy₁ h)]

private lemma seqDist_sum_prefixFree_le_one {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {F : Finset (List Bool)} (hF : InformationTheory.IsPrefixFree (F : Set (List Bool))) :
    ∑ y ∈ F, p y ≤ 1 := by
  let N := F.sup List.length
  rw [sum_eq_sum_biUnion_extWordsFinset hp F hF fun _ hy ↦ Finset.le_sup hy]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_)
    fun _ _ _ ↦ hp.isPredictor.nonneg _).trans
    ((seqDist_sum_extWordsFinset_eq hp [] (Nat.zero_le N)).trans hp.nil_eq_one).le
  obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp hw
  exact mem_extWordsFinset.mpr ⟨(mem_extWordsFinset.mp hw').1, List.nil_prefix⟩

private lemma tsum_subtype_length_eq {n : ℕ} (P : List Bool → Prop) [DecidablePred P]
    (f : List Bool → ℝ) :
    (∑' y : {x : List Bool // x.length = n ∧ P x}, f y.1) =
      ∑ x ∈ (Computability.stringsOfLength n).filter P, f x := by
  have : Fintype {x : List Bool // x.length = n ∧ P x} := Fintype.subtype
    ((Computability.stringsOfLength n).filter P) (by simp [Computability.mem_stringsOfLength])
  rw [tsum_fintype]; refine Finset.sum_bij (fun y _ ↦ y.1)
    (fun y _ ↦ by simp [Computability.mem_stringsOfLength, y.2.1, y.2.2])
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ by
      simp only [Finset.mem_filter, Computability.mem_stringsOfLength] at hx
      exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma primrec_isPrefix : PrimrecPred (fun p : List Bool × List Bool ↦ p.1 <+: p.2) :=
  (Primrec.eq.comp (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
    Primrec.fst).of_eq fun p ↦ ⟨fun h ↦ ⟨p.2.drop p.1.length, by
      have ht := List.take_append_drop p.1.length p.2; rwa [h] at ht⟩,
      fun ⟨t, ht⟩ ↦ by rw [← ht, List.take_left]⟩

private lemma rePred_exists {α β : Type*} [Primcodable α] [Primcodable β] {R : α × β → Prop}
    (hR : ComputablePred R) : REPred (fun a : α ↦ ∃ b : β, R (a, b)) := by
  classical
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hR
  let g : α × ℕ → Bool :=
    fun an ↦ Option.casesOn (Encodable.decode (α := β) an.2) false (fun b ↦ f (an.1, b))
  have hg : Computable g := Computable.option_casesOn (Computable.decode.comp Computable.snd)
    (Computable.const false)
    (hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine (Partrec.rfind hg.partrec.to₂).dom_re.of_eq fun a ↦ ?_
  let p : ℕ →. Bool := fun n ↦ pure (g (a, n))
  change (Nat.rfind p).Dom ↔ _; rw [Nat.rfind_dom]; refine ⟨fun ⟨n, hn, _⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · dsimp [p, g] at hn; cases hdec : Encodable.decode (α := β) n with
    | none => simp only [hdec, Part.mem_some_iff] at hn; cases hn
    | some b =>
      simp only [hdec, Part.mem_some_iff] at hn; exact ⟨b, (congr_fun hfeq (a, b)).mpr hn.symm⟩
  · have hex : ∃ n, true ∈ p n :=
      ⟨Encodable.encode b, by simp [p, g, Encodable.encodek, (congr_fun hfeq (a, b)).mp hb]⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun {m} _ ↦ by simp [p]⟩

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} (hP : ComputablePred P) {f : α → β} (hf : Computable f) :
    ComputablePred (fun a ↦ P (f a)) := by
  obtain ⟨g, hg, hgeq⟩ := ComputablePred.computable_iff.mp hP
  exact ComputablePred.computable_iff.mpr ⟨_, hg.comp hf, funext fun a ↦ congr_fun hgeq (f a)⟩

private lemma computablePred_and {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred (fun a : α ↦ P a ∧ Q a) := by
  obtain ⟨bp, hbp, hp⟩ := ComputablePred.computable_iff.mp hP
  obtain ⟨bq, hbq, hq⟩ := ComputablePred.computable_iff.mp hQ
  exact ComputablePred.computable_iff.mpr ⟨fun a ↦ bp a && bq a, Primrec.and.to_comp.comp hbp hbq,
    funext fun a ↦ propext (by rw [congr_fun hp a, congr_fun hq a, Bool.and_eq_true])⟩

private lemma computablePred_rat_lt_comp {α : Type*} [Primcodable α] {l r : α → ℚ}
    (hl : Computable l) (hr : Computable r) : ComputablePred (fun a : α ↦ l a < r a) :=
  computablePred_comp Computability.computablePred_rat_lt (hl.pair hr)

private lemma computable_decide_of_computablePred {α : Type*} [Primcodable α] {P : α → Prop}
    [DecidablePred P] (hP : ComputablePred P) : Computable (fun a ↦ decide (P a)) := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hP
  exact hf.of_eq fun a ↦ Bool.eq_iff_iff.mpr (by simpa using (congr_fun hfeq a).symm)

private def anyNatRec {α : Type*} (P : α → ℕ → Bool) (a : α) : ℕ → Bool
  | 0 => false | n + 1 => anyNatRec P a n || P a n

private lemma anyNatRec_eq_true_iff {α : Type*} (P : α → ℕ → Bool) (a : α) (N : ℕ) :
    anyNatRec P a N = true ↔ ∃ i < N, P a i = true := by
  induction N with | zero => simp [anyNatRec] | succ N ih =>
    simp only [anyNatRec, Bool.or_eq_true, ih]
    exact ⟨by rintro (⟨i, hi, hp⟩ | hp); exacts [⟨i, by omega, hp⟩, ⟨N, by omega, hp⟩],
      fun ⟨i, hi, hp⟩ ↦ if h : i < N then Or.inl ⟨i, h, hp⟩
        else Or.inr (by convert hp using 2; omega)⟩

private lemma computable_anyNatRec {α : Type*} [Primcodable α] {N : α → ℕ} (hN : Computable N)
    {P : α → ℕ → Bool} (hP : Computable₂ P) : Computable (fun a ↦ anyNatRec P a (N a)) :=
  (Computable.nat_rec hN (Computable.const false) (Primrec.or.to_comp.comp
    (Computable.snd.comp Computable.snd) (hP.comp Computable.fst
      (Computable.fst.comp Computable.snd))).to₂).of_eq fun a ↦ by
    induction N a with | zero => rfl | succ n ih => simp [anyNatRec, ← ih]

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

private lemma mlTest_downward {p : List Bool → ℝ} {V : Set (List Bool × ℕ)}
    (hV : IsMLSeqTestFor p V) (y : List Bool) {a b : ℕ} (hab : a ≤ b) (hvb : (y, b) ∈ V) :
    (y, a) ∈ V := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab; induction d with
  | zero => simpa using hvb
  | succ d ih =>
    rw [← Nat.add_assoc] at hvb; exact ih ((isMLSeqTestFor_iff.mp hV).2.1 y (a + d) hvb)

private lemma sum_prefixFree_minimalPrefixes_le {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    (n : ℕ) (S : Set (List Bool)) (hS : ∀ y ∈ S, y.length ≤ n) (A : Finset (List Bool))
    (hA : ∀ x ∈ A, x.length = n ∧ ∃ y ∈ S, y <+: x)
    (hMfin : (Computability.minimalPrefixes S).Finite) :
    ∑ x ∈ A, p x ≤ ∑ y ∈ hMfin.toFinset, p y := by
  classical
  let F := hMfin.toFinset
  have hAsub : A ⊆ F.biUnion (fun y ↦ extWordsFinset y n) := fun x hx ↦ by
    obtain ⟨hlen, y, hyS, hyx⟩ := hA x hx
    obtain ⟨z, hzM, hzy⟩ := Computability.exists_mem_minimalPrefixes_isPrefix hyS
    exact Finset.mem_biUnion.mpr ⟨z, hMfin.mem_toFinset.mpr hzM,
      mem_extWordsFinset.mpr ⟨hlen, hzy.trans hyx⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hAsub fun _ _ _ ↦
    hp.isPredictor.nonneg _).trans_eq (sum_eq_sum_biUnion_extWordsFinset hp F
    (fun a ha b hb ↦ Computability.isPrefixFree_minimalPrefixes S a
      (hMfin.mem_toFinset.mp (Finset.mem_coe.mp ha)) b
      (hMfin.mem_toFinset.mp (Finset.mem_coe.mp hb)))
    fun y hy ↦ hS y (Computability.minimalPrefixes_subset S (hMfin.mem_toFinset.mp hy))).symm

/-! ### Lemma 2: Prefix-Free Weighted Sum Bound (`main.tex:1281-1295`) -/

private lemma mlSeqTestFor_sum_prefixFree_le {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {F : Finset (List Bool)}
    (hFpf : InformationTheory.IsPrefixFree (F : Set (List Bool))) (m : ℕ)
    [DecidablePred fun y : List Bool ↦ (y, m) ∈ V] :
    ∑ y ∈ F with (y, m) ∈ V, p y ≤ (2 : ℝ)⁻¹ ^ m := by
  classical
  let Fm := F.filter (fun y ↦ (y, m) ∈ V); let N := Fm.sup List.length
  have hFm : {y ∈ F | (y, m) ∈ V} = Fm := by ext y; simp [Fm]
  rw [Finset.sum_congr hFm (fun _ _ ↦ rfl), sum_eq_sum_biUnion_extWordsFinset hp Fm
    (fun a ha b hb ↦ hFpf a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb))
    fun _ hy ↦ Finset.le_sup hy]
  refine le_trans ?_ ((isMLSeqTestFor_iff.mp hV).2.2.1 m N)
  rw [tsum_subtype_length_eq (fun x ↦ (x, m) ∈ V) p]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_)
    (fun w _ _ ↦ hp.isPredictor.nonneg w)
  obtain ⟨y, hy, hw_ext⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨hw_len, ⟨t, rfl⟩⟩ := mem_extWordsFinset.mp hw_ext
  exact Finset.mem_filter.mpr ⟨Computability.mem_stringsOfLength.mpr hw_len,
    (isMLSeqTestFor_iff.mp hV).2.2.2 y t m (Finset.mem_filter.mp hy).2⟩

private lemma sum_Icc_two_inv_pow_le (a b : ℕ) :
    ∑ j ∈ Finset.Icc (a + 1) b, (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ a := by
  by_cases hab : a + 1 ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have htele : ∀ d : ℕ, ∑ j ∈ Finset.Icc (a + 1) (a + 1 + d), (2 : ℝ)⁻¹ ^ j ≤
        (2 : ℝ)⁻¹ ^ a - (2 : ℝ)⁻¹ ^ (a + 1 + d) := fun d ↦ by
      induction d with
      | zero => simp [pow_succ']; linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ a by positivity]
      | succ d ih =>
        rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), pow_succ' (2 : ℝ)⁻¹ (a + 1 + d)]
        linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (a + 1 + d) by positivity]
    linarith [htele d, show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (a + 1 + d) by positivity]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- **Lemma 2** (`main.tex:1281-1295`): For any Martin-Löf sequential test `V` for a distribution
`p`, growth function `g`, `k ≥ |x|`, and finite prefix-free `Y ⊆ x X^{k - |x|} X*`,
`∑_{y ∈ Y ∩ V_{g(|y|)}} g(|y|) p(y) ≤ (g(k) + 1) 2^{-g(k)}`. -/
theorem sum_prefixFree_mlTest_growth_le {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {g : ℕ → ℕ} (hg : IsGrowthFunction g)
    (x : List Bool) {k : ℕ} (_hxk : x.length ≤ k) {Y : Finset (List Bool)}
    (hYpf : InformationTheory.IsPrefixFree (Y : Set (List Bool)))
    (hYsub : ∀ y ∈ Y, x <+: y ∧ k ≤ y.length)
    [DecidablePred fun y : List Bool ↦ (y, g y.length) ∈ V] :
    ∑ y ∈ Y with (y, g y.length) ∈ V, (g y.length : ℝ) * p y ≤
      ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k := by
  classical
  have hg_mono := (isGrowthFunction_iff.mp hg).2.1
  let Y' := Y.filter (fun y ↦ (y, g y.length) ∈ V); let M := Y'.sup (fun y ↦ g y.length)
  have hY'pf : InformationTheory.IsPrefixFree (Y' : Set (List Bool)) := fun a ha b hb ↦
    hYpf a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb)
  have hterm : ∀ y ∈ Y', (g y.length : ℝ) * p y ≤ ((if (y, g k) ∈ V then (g k : ℝ) else 0) +
      ∑ j ∈ Finset.Icc (g k + 1) M, if (y, j) ∈ V then (1 : ℝ) else 0) * p y := fun y hy ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (hp.isPredictor.nonneg y)
    obtain ⟨hyY, hyV⟩ := Finset.mem_filter.mp hy; have hgk_le := hg_mono (hYsub y hyY).2
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mlTest_downward hV y hgk_le hyV) h)]
    have hsum_ge : ((g y.length - g k : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Icc (g k + 1) M, if (y, j) ∈ V then (1 : ℝ) else 0 := calc
      ((g y.length - g k : ℕ) : ℝ) = ∑ j ∈ Finset.Icc (g k + 1) (g y.length), (1 : ℝ) := by simp
      _ = ∑ j ∈ Finset.Icc (g k + 1) (g y.length), if (y, j) ∈ V then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j hj ↦ (ite_eq_left_iff.mpr
            (fun h ↦ absurd (mlTest_downward hV y (Finset.mem_Icc.mp hj).2 hyV) h)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Finset.le_sup (f := fun w ↦ g w.length) hy))
          fun _ _ _ ↦ by split_ifs <;> norm_num
    have hcast : ((g y.length - g k : ℕ) : ℝ) = (g y.length : ℝ) - (g k : ℝ) :=
      Nat.cast_sub hgk_le
    linarith
  rw [show (∑ y ∈ Y with (y, g y.length) ∈ V, (g y.length : ℝ) * p y) =
    ∑ y ∈ Y', (g y.length : ℝ) * p y by simp only [Y', Finset.sum_filter]]
  calc ∑ y ∈ Y', (g y.length : ℝ) * p y
      ≤ ∑ y ∈ Y', ((if (y, g k) ∈ V then (g k : ℝ) else 0) +
          ∑ j ∈ Finset.Icc (g k + 1) M, if (y, j) ∈ V then (1 : ℝ) else 0) * p y :=
        Finset.sum_le_sum hterm
    _ = (g k : ℝ) * (∑ y ∈ Y' with (y, g k) ∈ V, p y) +
          ∑ j ∈ Finset.Icc (g k + 1) M, (∑ y ∈ Y' with (y, j) ∈ V, p y) := by
        simp_rw [Finset.sum_filter, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
          Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    _ ≤ (g k : ℝ) * (2 : ℝ)⁻¹ ^ g k + ∑ j ∈ Finset.Icc (g k + 1) M, (2 : ℝ)⁻¹ ^ j :=
        add_le_add (mul_le_mul_of_nonneg_left (mlSeqTestFor_sum_prefixFree_le hp hV hY'pf (g k))
          (Nat.cast_nonneg _))
          (Finset.sum_le_sum fun j _ ↦ mlSeqTestFor_sum_prefixFree_le hp hV hY'pf j)
    _ ≤ (g k : ℝ) * (2 : ℝ)⁻¹ ^ g k + (2 : ℝ)⁻¹ ^ g k :=
        add_le_add le_rfl (sum_Icc_two_inv_pow_le (g k) M)
    _ = ((g k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g k := by ring

/-! ### Theorem 10: Forward Direction (`main.tex:1304-1313`) -/

private lemma growth_eventually_pos {g : ℕ → ℕ} (hg : IsGrowthFunction g) :
    ∀ᶠ n in atTop, 1 ≤ g n := by
  obtain ⟨_, hg_mono, hg_unb⟩ := isGrowthFunction_iff.mp hg
  obtain ⟨N, hN⟩ := hg_unb 1; exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN.trans (hg_mono hn)⟩

private lemma mlSeqTestFor_of_strict_growth_ratio {p p' : List Bool → ℝ}
    (hp : IsRecursiveSeqDist p) (hp' : IsRecursiveSeqDist p') {g : ℕ → ℕ}
    (hg : IsGrowthFunction g) : IsMLSeqTestFor p {xm : List Bool × ℕ | ∃ y : List Bool,
      y <+: xm.1 ∧ xm.2 ≤ g y.length ∧ (2 : ℝ) ^ xm.2 * p y < p' y} := by
  classical
  let V : Set (List Bool × ℕ) :=
    {xm | ∃ y, y <+: xm.1 ∧ xm.2 ≤ g y.length ∧ (2 : ℝ) ^ xm.2 * p y < p' y}
  obtain ⟨hp_dist, hp_rec⟩ := isRecursiveSeqDist_iff.mp hp
  obtain ⟨hp'_dist, hp'_rec⟩ := isRecursiveSeqDist_iff.mp hp'
  obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp hp_rec
  obtain ⟨μ', hμ'_comp, hμ'_err⟩ := isRecursiveRealFn_iff.mp hp'_rec
  obtain ⟨hg_comp, _, _⟩ := isGrowthFunction_iff.mp hg
  refine isMLSeqTestFor_iff.mpr ⟨?_, fun _ _ ⟨y, hyx, hmy, hlt⟩ ↦ ⟨y, hyx, Nat.le_of_succ_le hmy,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ _))
      (hp_dist.isPredictor.nonneg y)) hlt⟩, ?_,
    fun _ w _ ⟨y, hyx, hmg, hlt⟩ ↦ ⟨y, hyx.trans (List.prefix_append _ w), hmg, hlt⟩⟩
  · let Q2 := (List Bool × ℕ) × (List Bool × (ℕ × ℕ))
    let lhs2 : Q2 → ℚ := fun q ↦ (2 : ℚ) ^ q.1.2 * (μ q.2.1 q.2.2.1 + (2 : ℚ)⁻¹ ^ q.2.2.1)
    let rhs2 : Q2 → ℚ := fun q ↦ μ' q.2.1 q.2.2.2 - (2 : ℚ)⁻¹ ^ q.2.2.2
    have hq21 : Computable (fun q : Q2 ↦ q.2.1) := Computable.fst.comp Computable.snd
    have hq221 : Computable (fun q : Q2 ↦ q.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hq222 : Computable (fun q : Q2 ↦ q.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hR : ComputablePred (fun q : Q2 ↦
        q.2.1 <+: q.1.1 ∧ q.1.2 ≤ g q.2.1.length ∧ lhs2 q < rhs2 q) :=
      computablePred_and (primrec_isPrefix.comp
          ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp Primrec.fst))).computablePred
        (computablePred_and (computablePred_comp Primrec.nat_le.computablePred
          ((Computable.snd.comp Computable.fst).pair (hg_comp.comp
            (Primrec.list_length.to_comp.comp hq21))))
          (computablePred_rat_lt_comp (Computability.computable_rat_mul.comp
            (Computability.computable_rat_pow.comp (Computable.const 2)
              (Computable.snd.comp Computable.fst))
            (Computability.computable_rat_add.comp (hμ_comp.comp hq21 hq221)
              (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hq221)))
            (Computability.computable_rat_sub.comp (hμ'_comp.comp hq21 hq222)
              (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hq222))))
    refine (rePred_exists hR).of_eq fun xm ↦
      ⟨fun ⟨b, hyx, hmg, hq⟩ ↦ ?_, fun ⟨y, hyx, hmg, hlt⟩ ↦ ?_⟩
    · have herr := (abs_le.mp (hμ_err b.1 b.2.1)).2; rw [zpow_neg_nat] at herr
      have herr' := (abs_le.mp (hμ'_err b.1 b.2.2)).1; rw [zpow_neg_nat] at herr'
      have hqR := Rat.cast_strictMono (K := ℝ) hq
      dsimp only [lhs2, rhs2] at hqR; push_cast at hqR
      have := mul_le_mul_of_nonneg_left (by linarith : p b.1 ≤ (μ b.1 b.2.1 : ℝ) +
        (2 : ℝ)⁻¹ ^ b.2.1) (by positivity : 0 ≤ (2 : ℝ) ^ xm.2)
      exact ⟨b.1, hyx, hmg, by linarith⟩
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity :
        0 < (p' y - (2 : ℝ) ^ xm.2 * p y) / (4 * (2 : ℝ) ^ xm.2)) (by norm_num : (2 : ℝ)⁻¹ < 1)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
        (by positivity : 0 < (p' y - (2 : ℝ) ^ xm.2 * p y) / 4) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have herr := (abs_le.mp (hμ_err y k)).1; rw [zpow_neg_nat] at herr
      have herr' := (abs_le.mp (hμ'_err y n)).2; rw [zpow_neg_nat] at herr'
      have h1 := (mul_lt_mul_of_pos_left hk (by positivity : (0 : ℝ) < 4 * (2 : ℝ) ^ xm.2))
        |>.trans_eq (mul_div_cancel₀ _ (by positivity))
      refine ⟨(y, (k, n)), hyx, hmg, (Rat.cast_lt (K := ℝ)).mp ?_⟩
      dsimp only [lhs2, rhs2]; push_cast
      have h2 := mul_le_mul_of_nonneg_left (by linarith : (μ y k : ℝ) + (2 : ℝ)⁻¹ ^ k ≤
        p y + 2 * (2 : ℝ)⁻¹ ^ k) (by positivity : 0 ≤ (2 : ℝ) ^ xm.2); nlinarith
  · intro m n; let S : Set (List Bool) := {y | y.length ≤ n ∧ (2 : ℝ) ^ m * p y < p' y}
    have hMfin : (Computability.minimalPrefixes S).Finite :=
      ((Computability.finite_length_lt (n + 1)).subset fun y (hy : y ∈ S) ↦
        Nat.lt_succ_of_le hy.1).subset (Computability.minimalPrefixes_subset S)
    let A : Finset (List Bool) := (Computability.stringsOfLength n).filter (fun x ↦ (x, m) ∈ V)
    have hsumA := sum_prefixFree_minimalPrefixes_le hp_dist n S (fun _ hy ↦ hy.1) A (fun x hx ↦ by
      simp only [A, Finset.mem_filter, Computability.mem_stringsOfLength] at hx
      obtain ⟨hlen, y, hyx, _, hlt⟩ := hx; exact ⟨hlen, y, ⟨hlen ▸ hyx.length_le, hlt⟩, hyx⟩)
      hMfin
    rw [tsum_subtype_length_eq (fun x ↦ (x, m) ∈ V) p]
    have hmul : (2 : ℝ) ^ m * ∑ y ∈ hMfin.toFinset, p y ≤ 1 := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun y hy ↦
        (Computability.minimalPrefixes_subset S (hMfin.mem_toFinset.mp hy)).2.le).trans
        (seqDist_sum_prefixFree_le_one hp'_dist
          (by simpa using Computability.isPrefixFree_minimalPrefixes S))
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [inv_pow]; calc ∑ x ∈ A, p x ≤ ∑ y ∈ hMfin.toFinset, p y := hsumA
      _ = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * ∑ y ∈ hMfin.toFinset, p y) := by field_simp [hpos.ne']
      _ ≤ ((2 : ℝ) ^ m)⁻¹ := (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq (mul_one _)

private lemma schnorrRandomRel_eventually_lower_bound {p : List Bool → ℝ}
    (hp : IsRecursiveSeqDist p) {z : ℕ → Bool} (hS : IsSchnorrRandomRel p z) :
    ∀ᶠ n in atTop, (2 : ℝ)⁻¹ ^ (2 * n + 4) ≤ p (Computability.prefixWord z n) := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, p (Computability.prefixWord z n) < (2 : ℝ)⁻¹ ^ (2 * n + 4) := by
    simpa [Filter.Frequently, not_lt] using hnot
  obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp (isRecursiveSeqDist_iff.mp hp).2
  have hg_id : IsGrowthFunction id :=
    isGrowthFunction_iff.mpr ⟨Computable.id, monotone_id, fun B ↦ ⟨B, le_rfl⟩⟩
  let V : Set (List Bool × ℕ) := {xm | ∃ y : List Bool, y <+: xm.1 ∧
    xm.2 ≤ id y.length ∧ (2 : ℝ) ^ xm.2 * p y < uniformDistribution y}
  let f : List Bool → ℕ := fun x ↦
    if μ x (2 * x.length + 3) < (2 : ℚ)⁻¹ ^ (2 * x.length + 1) then x.length else 0
  have hf_comp : Computable f := by
    have hlen : Computable (fun x : List Bool ↦ 2 * x.length) := Primrec.nat_mul.to_comp.comp
      (Computable.const 2) (Primrec.list_length.to_comp.comp Computable.id)
    have hdec := computable_decide_of_computablePred (computablePred_rat_lt_comp
      (hμ_comp.comp Computable.id (Primrec.nat_add.to_comp.comp hlen (Computable.const 3)))
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        (Primrec.nat_add.to_comp.comp hlen (Computable.const 1))))
    exact (Computable.cond hdec (Primrec.list_length.to_comp.comp Computable.id)
      (Computable.const 0)).of_eq fun x ↦ by simp only [f, id_eq, Bool.cond_decide]
  have hV_bdd : ∀ x, BddAbove {m | (x, m) ∈ V} :=
    fun x ↦ ⟨x.length, fun _ ⟨_, hyx, hmy, _⟩ ↦ hmy.trans hyx.length_le⟩
  have hf_le : ∀ x, f x ≤ criticalLevel V x := fun x ↦ by
    dsimp only [f]; split_ifs with hq
    · have herr := (abs_le.mp (hμ_err x (2 * x.length + 3))).2; rw [zpow_neg_nat] at herr
      have hqR := Rat.cast_strictMono (K := ℝ) hq; push_cast at hqR
      have hpow : (2 : ℝ)⁻¹ ^ (2 * x.length + 1) + (2 : ℝ)⁻¹ ^ (2 * x.length + 3) <
          (2 : ℝ)⁻¹ ^ (2 * x.length) := by
        rw [pow_add _ (2 * x.length) 3, pow_add _ (2 * x.length) 1]; norm_num
        linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * x.length) by positivity]
      have hmul : (2 : ℝ) ^ x.length * p x < uniformDistribution x := by
        rw [uniformDistribution_apply]
        calc (2 : ℝ) ^ x.length * p x < (2 : ℝ) ^ x.length * (2 : ℝ)⁻¹ ^ (2 * x.length) :=
              mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ x.length := by
              rw [show 2 * x.length = x.length + x.length by omega, pow_add, ← mul_assoc,
                inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
      rw [criticalLevel_def]; exact le_csSup (hV_bdd x) ⟨x, List.prefix_refl x, le_rfl, hmul⟩
    · exact Nat.zero_le _
  refine isSchnorrRandomRel_iff.mp hS ⟨V, f, id, mlSeqTestFor_of_strict_growth_ratio hp
    recSeqDist_uniform hg_id, hf_comp, hf_le, hg_id, ?_⟩
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2))
    (le_limsup_of_frequently_le (hfreq.mp (eventually_atTop.mpr ⟨1, fun n hn hlt ↦ ?_⟩)))
  have herr := (abs_le.mp (hμ_err (Computability.prefixWord z n) (2 * n + 3))).1
  rw [zpow_neg_nat] at herr
  have hpow : (2 : ℝ)⁻¹ ^ (2 * n + 4) + (2 : ℝ)⁻¹ ^ (2 * n + 3) < (2 : ℝ)⁻¹ ^ (2 * n + 1) := by
    rw [show 2 * n + 4 = (2 * n + 1) + 3 by omega, show 2 * n + 3 = (2 * n + 1) + 2 by omega,
      pow_add _ (2 * n + 1) 3, pow_add _ (2 * n + 1) 2]; norm_num
    linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * n + 1) by positivity]
  have hlenz := Computability.length_prefixWord z n
  have hq : μ (Computability.prefixWord z n) (2 * n + 3) <
      (2 : ℚ)⁻¹ ^ (2 * (Computability.prefixWord z n).length + 1) := by
    rw [hlenz]; exact (Rat.cast_lt (K := ℝ)).mp (by push_cast; linarith)
  have hfn : f (Computability.prefixWord z n) = n := by
    dsimp only [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq (by simpa [hlenz] using h)), hlenz]
  change ((1 / 2 : ℝ) : EReal) ≤
    ((f (Computability.prefixWord z n) : ℝ) : EReal) / ((n : ℝ) : EReal)
  rw [hfn, ← EReal.coe_div, div_self (by positivity : (n : ℝ) ≠ 0)]
  exact EReal.coe_le_coe_iff.mpr (by norm_num)

private lemma isWeaklyOptimalFor_of_isSchnorrRandomRel {p : List Bool → ℝ}
    (hp : IsRecursiveSeqDist p) {z : ℕ → Bool} (hS : IsSchnorrRandomRel p z) :
    IsWeaklyOptimalFor p z := by
  classical
  refine isWeaklyOptimalFor_iff.mpr ⟨hp, fun p' g hp' hg ↦ ?_⟩; by_contra hnot; push Not at hnot
  obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp (isRecursiveSeqDist_iff.mp hp).2
  obtain ⟨μ', hμ'_comp, hμ'_err⟩ := isRecursiveRealFn_iff.mp (isRecursiveSeqDist_iff.mp hp').2
  obtain ⟨hg_comp, hg_mono, hg_unb⟩ := isGrowthFunction_iff.mp hg
  obtain ⟨c₀, hc₀_posE, hc₀_lt⟩ := EReal.exists_between_coe_real hnot
  let c : ℝ := min c₀ (1 / 2)
  have hc_pos : 0 < c := lt_min (EReal.coe_lt_coe_iff.mp hc₀_posE) (by norm_num)
  have hfreq_raw : ∃ᶠ n in atTop, ((c : ℝ) : EReal) <
      (wordRedundancyEReal p' (Computability.prefixWord z n) -
        wordRedundancyEReal p (Computability.prefixWord z n)) / ((g n : ℝ) : EReal) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault)
      ((EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans_lt hc₀_lt)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (schnorrRandomRel_eventually_lower_bound hp hS)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (growth_eventually_pos hg)
  obtain ⟨N₃, hN₃⟩ := hg_unb (Nat.ceil (8 / c) + 1)
  let V : Set (List Bool × ℕ) :=
    {xm | ∃ y, y <+: xm.1 ∧ xm.2 ≤ g y.length ∧ (2 : ℝ) ^ xm.2 * p y < p' y}
  let precOf (x : List Bool) : ℕ := g x.length + 2 * x.length + 5
  have hprec_comp : Computable precOf := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (hg_comp.comp (Primrec.list_length.to_comp.comp Computable.id))
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (Primrec.list_length.to_comp.comp Computable.id))) (Computable.const 5)
  let checkPair (x : List Bool) (mi : ℕ × ℕ) : Bool := let y := x.take mi.2
    decide (mi.1 ≤ g y.length) && decide ((2 : ℚ) ^ mi.1 *
      (μ y (precOf x) + (2 : ℚ)⁻¹ ^ precOf x) < μ' y (precOf x) - (2 : ℚ)⁻¹ ^ precOf x)
  have hcheckPair_comp : Computable₂ checkPair := by
    let Q := List Bool × (ℕ × ℕ)
    have hy : Computable (fun q : Q ↦ q.1.take q.2.2) :=
      Primrec.list_take.to_comp.comp (Computable.snd.comp Computable.snd) Computable.fst
    have hpx : Computable (fun q : Q ↦ precOf q.1) := hprec_comp.comp Computable.fst
    have h2px := Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hpx
    have hlhs := Computability.computable_rat_mul.comp (Computability.computable_rat_pow.comp
      (Computable.const (2 : ℚ)) (Computable.fst.comp Computable.snd))
      (Computability.computable_rat_add.comp (hμ_comp.comp hy hpx) h2px)
    have hrhs := Computability.computable_rat_sub.comp (hμ'_comp.comp hy hpx) h2px
    have hc1 : Computable (fun q : Q ↦ decide (q.2.1 ≤ g (q.1.take q.2.2).length)) :=
      Primrec.nat_le.decide.to_comp.to₂.comp (Computable.fst.comp Computable.snd)
        (hg_comp.comp ((Primrec.list_length (α := Bool)).to_comp.comp hy))
    exact Computable₂.mk <| (Primrec.and.to_comp.comp hc1
      (computable_decide_of_computablePred (computablePred_rat_lt_comp hlhs hrhs))).of_eq
      fun q ↦ by simp [checkPair]
  let f : List Bool → ℕ := fun x ↦ maxNatRec (fun x m ↦
    if anyNatRec (fun xm i ↦ checkPair xm.1 (xm.2, i)) (x, m) (x.length + 1) then m else 0)
    x (g x.length + 1)
  have hf_comp : Computable f := by
    have hany := computable_anyNatRec (Primrec.succ.to_comp.comp
      (Primrec.list_length.to_comp.comp Computable.fst))
      (hcheckPair_comp.comp (Computable.fst.comp Computable.fst)
        ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂
    exact computable_maxNatRec (Primrec.succ.to_comp.comp
      (hg_comp.comp (Primrec.list_length.to_comp.comp Computable.id)))
      (Computable₂.mk <| (Computable.cond (hany.comp (Computable.fst.pair Computable.snd))
        Computable.snd (Computable.const 0)).of_eq fun xm ↦ by simp only [Bool.cond_eq_ite])
  have hV_bdd : ∀ x : List Bool, BddAbove {m : ℕ | (x, m) ∈ V} :=
    fun x ↦ ⟨g x.length, fun m ⟨y, hyx, hmy, _⟩ ↦ hmy.trans (hg_mono hyx.length_le)⟩
  have hf_le : ∀ x : List Bool, f x ≤ criticalLevel V x := fun x ↦
    maxNatRec_le_of_forall _ x (g x.length + 1) (criticalLevel V x) fun m _ ↦ by
      split_ifs with hany
      · obtain ⟨i, _, hchk⟩ := (anyNatRec_eq_true_iff _ _ _).mp hany
        simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at hchk
        have herr := (abs_le.mp (hμ_err (x.take i) (precOf x))).2; rw [zpow_neg_nat] at herr
        have herr' := (abs_le.mp (hμ'_err (x.take i) (precOf x))).1; rw [zpow_neg_nat] at herr'
        have hqR := Rat.cast_strictMono (K := ℝ) hchk.2; push_cast at hqR
        have := mul_le_mul_of_nonneg_left (by linarith : p (x.take i) ≤
          (μ (x.take i) (precOf x) : ℝ) + (2 : ℝ)⁻¹ ^ precOf x) (by positivity : 0 ≤ (2 : ℝ) ^ m)
        rw [criticalLevel_def]
        exact le_csSup (hV_bdd x) ⟨x.take i, List.take_prefix i x, hchk.1, by linarith⟩
      · exact Nat.zero_le _
  refine isSchnorrRandomRel_iff.mp hS
    ⟨V, f, g, mlSeqTestFor_of_strict_growth_ratio hp hp' hg, hf_comp, hf_le, hg, ?_⟩
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by positivity : (0 : ℝ) < c / 4))
    (le_limsup_of_frequently_le (hfreq_raw.mp (eventually_atTop.mpr
      ⟨max N₁ (max N₂ N₃), fun n hn hlt ↦ ?_⟩)))
  let x := Computability.prefixWord z n
  have hlenx : x.length = n := Computability.length_prefixWord z n
  have hp_low := hN₁ n ((le_max_left _ _).trans hn)
  have hp_pos : 0 < p x := lt_of_lt_of_le (by positivity) hp_low
  have hgn_pos : 1 ≤ g n := hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hgn_big := hN₃.trans (hg_mono (((le_max_right _ _).trans (le_max_right _ _)).trans hn))
  have hcg_gt : 8 < c * (g n : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left ((Nat.le_ceil (8 / c)).trans_lt
      (Nat.cast_lt.mpr (by omega : Nat.ceil (8 / c) < g n))) hc_pos
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at h1
  have hp'_pos : 0 < p' x := by
    by_contra hp'0; push Not at hp'0
    rw [wordRedundancyEReal_def (p := p'), ite_eq_left_iff.mpr (fun h ↦ absurd hp'0 h),
      wordRedundancyEReal_eq_coe_of_pos hp_pos, EReal.bot_sub] at hlt
    exact absurd (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hc_pos) (hlt.le.trans
      (EReal.div_nonpos_of_nonpos_of_nonneg bot_le (by exact_mod_cast (Nat.cast_nonneg (g n))))))
      (lt_irrefl _)
  rw [wordRedundancyEReal_eq_coe_of_pos hp'_pos, wordRedundancyEReal_eq_coe_of_pos hp_pos] at hlt
  simp only [← EReal.coe_add] at hlt; rw [← EReal.coe_sub, ← EReal.coe_div,
    EReal.coe_lt_coe_iff, lt_div_iff₀ (by positivity : (0 : ℝ) < (g n : ℝ))] at hlt
  have hlog : (2 : ℝ) ^ (c * (g n : ℝ)) * p x < p' x := by
    have hsub : Real.logb 2 (p' x / p x) > c * (g n : ℝ) := by
      rw [Real.logb_div hp'_pos.ne' hp_pos.ne']; linarith
    rwa [gt_iff_lt, Real.lt_logb_iff_rpow_lt one_lt_two (div_pos hp'_pos hp_pos),
      lt_div_iff₀ hp_pos] at hsub
  let m : ℕ := Nat.floor ((c / 2) * (g n : ℝ))
  have hm_ge : (c / 2) * (g n : ℝ) - 1 ≤ (m : ℝ) := (Nat.sub_one_lt_floor _).le
  have hm_ge2 : 2 ≤ m := Nat.le_floor (by linarith)
  have hm_le_gn : m ≤ g n := Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [min_le_right c₀ (1 / 2)]))
  have h2m_le : ((2 * m : ℕ) : ℝ) ≤ c * (g n : ℝ) := by
    have := Nat.floor_le (by positivity : 0 ≤ (c / 2) * (g n : ℝ)); push_cast; linarith
  have hpow_2m : (2 : ℝ) ^ (2 * m) * p x < p' x := (Real.rpow_natCast 2 (2 * m)).symm ▸
    ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two h2m_le)
      hp_pos.le).trans_lt hlog)
  have hgap : (2 : ℝ)⁻¹ ^ (2 * n + 2) ≤ p' x - (2 : ℝ) ^ m * p x := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ m :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2) ▸ pow_le_pow_right₀ one_le_two hm_ge2
    have h12 : (4 : ℝ) ≤ ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ m := by nlinarith
    have hpow4 : (2 : ℝ)⁻¹ ^ (2 * n + 2) = 4 * (2 : ℝ)⁻¹ ^ (2 * n + 4) := by
      rw [show 2 * n + 4 = (2 * n + 2) + 2 by omega, pow_add]; norm_num; ring
    have h2m : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
      rw [show 2 * m = m + m by omega, pow_add]
    nlinarith [mul_le_mul h12 hp_low (by positivity) (by positivity)]
  have herr := (abs_le.mp (hμ_err x (precOf x))).1; rw [zpow_neg_nat] at herr
  have herr' := (abs_le.mp (hμ'_err x (precOf x))).2; rw [zpow_neg_nat] at herr'
  have hpow_prec : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ precOf x ≤ (2 : ℝ)⁻¹ ^ (2 * n + 5) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num)
      (by dsimp only [precOf]; rw [hlenx]; omega : m + (2 * n + 5) ≤ precOf x))
      (by positivity)).trans_eq (by rw [pow_add, ← mul_assoc, inv_pow,
        mul_inv_cancel₀ (by positivity), one_mul])
  have hpow_prec2 : (2 : ℝ)⁻¹ ^ precOf x ≤ (2 : ℝ)⁻¹ ^ (2 * n + 5) := pow_le_pow_of_le_one
    (by positivity) (by norm_num) (by dsimp only [precOf]; rw [hlenx]; omega)
  have hq_real : (2 : ℝ) ^ m * ((μ x (precOf x) : ℝ) + (2 : ℝ)⁻¹ ^ precOf x) <
      (μ' x (precOf x) : ℝ) - (2 : ℝ)⁻¹ ^ precOf x := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : (μ x (precOf x) : ℝ) +
      (2 : ℝ)⁻¹ ^ precOf x ≤ p x + 2 * (2 : ℝ)⁻¹ ^ precOf x) (by positivity : 0 ≤ (2 : ℝ) ^ m)
    have hpow4 : 4 * (2 : ℝ)⁻¹ ^ (2 * n + 5) < (2 : ℝ)⁻¹ ^ (2 * n + 2) := by
      rw [show 2 * n + 5 = (2 * n + 2) + 3 by omega, pow_add]; norm_num
      linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * n + 2) by positivity]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have hm_le_fx : m ≤ f x := by
    have hchk : checkPair x (m, x.length) = true := by
      simp only [checkPair, List.take_length, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlenx ▸ hm_le_gn, (Rat.cast_lt (K := ℝ)).mp (by push_cast; exact hq_real)⟩
    have hle := le_maxNatRec (fun x k ↦ if anyNatRec (fun xm i ↦ checkPair xm.1 (xm.2, i))
      (x, k) (x.length + 1) then k else 0) x (i := m) (N := g x.length + 1)
      (Nat.lt_succ_of_le (hlenx ▸ hm_le_gn))
    dsimp only [f]; rwa [ite_eq_left_iff.mpr (fun h ↦ absurd
      ((anyNatRec_eq_true_iff _ _ _).mpr ⟨x.length, Nat.lt_succ_self _, hchk⟩) h)] at hle
  have : (c / 4) * (g n : ℝ) ≤ (f x : ℝ) := by
    have : (m : ℝ) ≤ (f x : ℝ) := Nat.cast_le.mpr hm_le_fx; linarith
  change ((c / 4 : ℝ) : EReal) ≤ ((f x : ℝ) : EReal) / ((g n : ℝ) : EReal)
  rw [← EReal.coe_div]; exact EReal.coe_le_coe_iff.mpr <|
    (div_le_div_of_nonneg_right this (by positivity)).trans_eq' <| by
      rw [mul_div_cancel_right₀ _ (by positivity : (g n : ℝ) ≠ 0)]

/-! ### Theorem 10 and Its Corollary (`main.tex:1298-1402`) -/

/-- **Theorem 10** (`main.tex:1298-1384`): For any recursive distribution `p` and `z : ℕ → Bool`,
`z` is Schnorr random relative to `p` iff `p` is weakly optimal for `z`. -/
theorem isSchnorrRandomRel_iff_isWeaklyOptimalFor {p : List Bool → ℝ}
    (hp : IsRecursiveSeqDist p) (z : ℕ → Bool) :
    IsSchnorrRandomRel p z ↔ IsWeaklyOptimalFor p z :=
  ⟨isWeaklyOptimalFor_of_isSchnorrRandomRel hp, fun hopt ↦
    isSchnorrRandomRel_of_isWeaklyOptimalFor_aux hp hopt
      (fun {_} hp' {_} hV' {_} hg' x {_} hxk {_} hYpf hYsub _ ↦
        sum_prefixFree_mlTest_growth_le hp' hV' hg' x hxk hYpf hYsub)⟩

private lemma wordRedundancyEReal_mono_of_le {p p' : List Bool → ℝ} {x : List Bool}
    (hle : p x ≤ p' x) : wordRedundancyEReal p x ≤ wordRedundancyEReal p' x := by
  by_cases hpx : p x ≤ 0
  · rw [wordRedundancyEReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpx h)]; exact bot_le
  · push Not at hpx
    rw [wordRedundancyEReal_eq_coe_of_pos hpx, wordRedundancyEReal_eq_coe_of_pos (hpx.trans_le hle)]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [Real.logb_le_logb_of_le one_lt_two hpx hle]

/-- **Corollary of Theorem 10** (`main.tex:1398-1402`): A sequence `z : ℕ → Bool` is Schnorr
random iff it is not predictable. -/
theorem isSchnorrRandom_iff_not_isPredictable (z : ℕ → Bool) :
    IsSchnorrRandom z ↔ ¬ IsPredictable z := by
  rw [isSchnorrRandom_iff,
    isSchnorrRandomRel_iff_isWeaklyOptimalFor recSeqDist_uniform z,
    isWeaklyOptimalFor_iff, isPredictable_iff]
  simp only [wordRedundancyEReal_uniform, sub_zero,
    recSeqDist_uniform, true_and, not_exists, not_and, not_lt]
  refine ⟨fun h p g hp hg ↦ ?_, fun h p' g hp' hg ↦
    h p' g (isRecursivePredictor_iff.mpr ⟨(isRecursiveSeqDist_iff.mp hp').1.isPredictor,
      (isRecursiveSeqDist_iff.mp hp').2⟩) hg⟩
  obtain ⟨p', hp', hle⟩ := recursivePredictor_exists_seqDist_ge hp
  refine le_trans (limsup_le_limsup (Eventually.of_forall fun n ↦
    EReal.div_le_div_right_of_nonneg (by exact_mod_cast Nat.cast_nonneg _)
      (wordRedundancyEReal_mono_of_le (hle _)))) (h p' g hp' hg)

/-! ### Existence of Relatively Random Sequences and Non-Vacuity Witnesses -/

private noncomputable def extMass (p : List Bool → ℝ) (F : Finset (List Bool))
    (u : List Bool) : ℝ :=
  if ∃ x ∈ F, x <+: u then p u else ∑ x ∈ F with u <+: x, p x

private lemma extMass_le_self {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {F : Finset (List Bool)} (hF : InformationTheory.IsPrefixFree (F : Set (List Bool)))
    (u : List Bool) : extMass p F u ≤ p u := by
  classical
  dsimp [extMass]; split_ifs with hex
  · exact le_rfl
  · let G := F.filter (fun x ↦ u <+: x)
    let N := max u.length (G.sup List.length)
    have hGpf : InformationTheory.IsPrefixFree (G : Set (List Bool)) := fun a ha b hb ↦
      hF a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb)
    have hGN : ∀ y ∈ G, y.length ≤ N := fun y hy ↦ (Finset.le_sup hy).trans (le_max_right _ _)
    have hsum : ∑ x ∈ G, p x = ∑ w ∈ G.biUnion (fun y ↦ extWordsFinset y N), p w :=
      sum_eq_sum_biUnion_extWordsFinset hp G hGpf hGN
    rw [show (∑ x ∈ F with u <+: x, p x) = ∑ x ∈ G, p x from rfl, hsum]
    calc ∑ w ∈ G.biUnion (fun y ↦ extWordsFinset y N), p w
        ≤ ∑ w ∈ extWordsFinset u N, p w := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_)
            fun _ _ _ ↦ hp.isPredictor.nonneg _
          obtain ⟨y, hyG, hw_ext⟩ := Finset.mem_biUnion.mp hw
          obtain ⟨hwlen, hyw⟩ := mem_extWordsFinset.mp hw_ext
          exact mem_extWordsFinset.mpr ⟨hwlen, (Finset.mem_filter.mp hyG).2.trans hyw⟩
      _ = p u := seqDist_sum_extWordsFinset_eq hp u (le_max_left _ _)

private lemma extMass_mono {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {F₁ F₂ : Finset (List Bool)} (hsub : F₁ ⊆ F₂)
    (hF₂ : InformationTheory.IsPrefixFree (F₂ : Set (List Bool))) (u : List Bool) :
    extMass p F₁ u ≤ extMass p F₂ u := by
  classical
  have hF₁ : InformationTheory.IsPrefixFree (F₁ : Set (List Bool)) :=
    fun a ha b hb ↦ hF₂ a (hsub ha) b (hsub hb)
  by_cases h₁ : ∃ x ∈ F₁, x <+: u
  · obtain ⟨x, hx₁, hxu⟩ := h₁
    have h₁' : ∃ x ∈ F₁, x <+: u := ⟨x, hx₁, hxu⟩
    have h₂ : ∃ y ∈ F₂, y <+: u := ⟨x, hsub hx₁, hxu⟩
    simp [extMass, h₁', h₂]
  · by_cases h₂ : ∃ x ∈ F₂, x <+: u
    · calc extMass p F₁ u ≤ p u := extMass_le_self hp hF₁ u
        _ = extMass p F₂ u := by simp [extMass, h₂]
    · simp only [extMass, ite_eq_right_iff.mpr (fun h ↦ absurd h h₁),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h₂)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
        fun _ _ _ ↦ hp.isPredictor.nonneg _

private lemma extMass_children_sum {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {F : Finset (List Bool)} (hF : InformationTheory.IsPrefixFree (F : Set (List Bool)))
    (u : List Bool) : extMass p F (u ++ [false]) + extMass p F (u ++ [true]) = extMass p F u := by
  classical
  by_cases hu : ∃ x ∈ F, x <+: u
  · obtain ⟨x, hxF, hxu⟩ := hu
    have hu' : ∃ x ∈ F, x <+: u := ⟨x, hxF, hxu⟩
    have h0 : ∃ y ∈ F, y <+: u ++ [false] := ⟨x, hxF, hxu.trans (List.prefix_append u _)⟩
    have h1 : ∃ y ∈ F, y <+: u ++ [true] := ⟨x, hxF, hxu.trans (List.prefix_append u _)⟩
    simp only [extMass, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hu' h)]
    exact hp.children_sum_eq u
  · have hchild : ∀ b : Bool, extMass p F (u ++ [b]) = ∑ x ∈ F with u ++ [b] <+: x, p x := by
      intro b; dsimp [extMass]; split_ifs with hb
      · obtain ⟨x, hxF, hxu⟩ := hb
        have hxlen : ¬ x.length ≤ u.length := fun hle ↦ hu ⟨x, hxF, by
          have htake := List.prefix_iff_eq_take.mp hxu
          rw [List.take_append_of_le_length hle] at htake
          exact htake ▸ List.take_prefix x.length u⟩
        have hxeq : x = u ++ [b] := by
          have htake := List.prefix_iff_eq_take.mp hxu
          have hlen_eq : x.length = (u ++ [b]).length := by
            have := hxu.length_le; simp at this ⊢; omega
          rwa [hlen_eq, List.take_length] at htake
        have hubF : u ++ [b] ∈ F := hxeq ▸ hxF
        have hfilt : F.filter (fun y ↦ u ++ [b] <+: y) = {u ++ [b]} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hyF, hy⟩ ↦ (hF (u ++ [b]) hubF y hyF hy).symm,
            fun heq ↦ by subst heq; exact ⟨hubF, List.prefix_refl _⟩⟩
        rw [show (∑ y ∈ F with u ++ [b] <+: y, p y) =
          ∑ y ∈ F.filter (fun y ↦ u ++ [b] <+: y), p y from rfl, hfilt, Finset.sum_singleton]
      · rfl
    have huF : u ∉ F := fun hmem ↦ hu ⟨u, hmem, List.prefix_refl u⟩
    have hsplit : F.filter (fun x ↦ u <+: x) =
        F.filter (fun x ↦ u ++ [false] <+: x) ∪ F.filter (fun x ↦ u ++ [true] <+: x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hxF, hux⟩ ↦ ?_, ?_⟩
      · obtain ⟨t, rfl⟩ := hux
        cases t with
        | nil => exact absurd (by simpa using hxF) huF
        | cons b ts =>
          cases b <;> [exact Or.inl ⟨hxF, ts, by simp⟩; exact Or.inr ⟨hxF, ts, by simp⟩]
      · rintro (⟨hxF, h⟩ | ⟨hxF, h⟩)
        exacts [⟨hxF, (List.prefix_append u [false]).trans h⟩,
          ⟨hxF, (List.prefix_append u [true]).trans h⟩]
    have hdisj : Disjoint (F.filter fun x ↦ u ++ [false] <+: x)
        (F.filter fun x ↦ u ++ [true] <+: x) :=
      Finset.disjoint_left.mpr fun y h₀ h₁ ↦ by
        obtain ⟨_, ht₀⟩ := (Finset.mem_filter.mp h₀).2
        obtain ⟨_, ht₁⟩ := (Finset.mem_filter.mp h₁).2
        have := congr_arg (·[u.length]?) (ht₀.trans ht₁.symm); simp at this
    rw [hchild false, hchild true]
    change (∑ x ∈ F.filter (fun x ↦ u ++ [false] <+: x), p x) +
      (∑ x ∈ F.filter (fun x ↦ u ++ [true] <+: x), p x) = extMass p F u
    rw [← Finset.sum_union hdisj, ← hsplit]
    dsimp [extMass]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]

private lemma extMass_nil_le {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {V : Set (List Bool × ℕ)} (hV : IsMLSeqTestFor p V) {m : ℕ} {F : Finset (List Bool)}
    (hFpf : InformationTheory.IsPrefixFree (F : Set (List Bool)))
    (hFsub : ∀ x ∈ F, (x, m) ∈ V) : extMass p F [] ≤ (2 : ℝ)⁻¹ ^ m := by
  classical
  dsimp [extMass]; split_ifs with h
  · obtain ⟨x, hxF, hxnil⟩ := h
    have hx0 : x = [] := List.prefix_nil.mp hxnil
    have hmem : ([], m) ∈ V := hx0 ▸ hFsub x hxF
    have hnum := (isMLSeqTestFor_iff.mp hV).2.2.1 m 0
    rw [tsum_subtype_length_eq (fun y ↦ (y, m) ∈ V) p] at hnum
    have hmem' : [] ∈ (Computability.stringsOfLength 0).filter (fun y ↦ (y, m) ∈ V) :=
      Finset.mem_filter.mpr ⟨Computability.mem_stringsOfLength.mpr rfl, hmem⟩
    exact (Finset.single_le_sum (fun x _ ↦ hp.isPredictor.nonneg x) hmem').trans hnum
  · have hfilt : F.filter (fun x ↦ [] <+: x) = F.filter (fun x ↦ (x, m) ∈ V) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨hx.1, hFsub x hx.1⟩, fun hx ↦ ⟨hx.1, List.nil_prefix⟩⟩
    change (∑ x ∈ F.filter (fun x ↦ [] <+: x), p x) ≤ (2 : ℝ)⁻¹ ^ m
    rw [hfilt]
    exact mlSeqTestFor_sum_prefixFree_le hp hV hFpf m

/-- **Existence of Relatively Random Sequences**: Every strictly positive recursive sequential
probability distribution `p` admits an infinite binary sequence `z` that is Martin-Löf random
relative to `p`, Schnorr random relative to `p`, and for which `p` is weakly optimal. -/
theorem exists_isMLRandomRel_of_pos {p : List Bool → ℝ} (hp : IsRecursiveSeqDist p)
    (hp_pos : ∀ x : List Bool, 0 < p x) :
    ∃ z : ℕ → Bool, IsMLRandomRel p z ∧ IsSchnorrRandomRel p z ∧ IsWeaklyOptimalFor p z := by
  classical
  obtain ⟨hp_dist, _⟩ := isRecursiveSeqDist_iff.mp hp
  have hEmpty : IsMLSeqTestFor p ∅ := by
    refine isMLSeqTestFor_iff.mpr ⟨(Partrec.none (α := List Bool × ℕ) (σ := Unit)).dom_re.of_eq
      (fun _ ↦ by simp), fun _ _ h ↦ h, fun m n ↦ ?_, fun _ _ _ h ↦ h⟩
    have : IsEmpty {x : List Bool // x.length = n ∧ (x, m) ∈ (∅ : Set (List Bool × ℕ))} :=
      ⟨fun y ↦ y.2.2⟩
    rw [tsum_empty]; positivity
  let codeSet (e : ℕ) : Set (List Bool × ℕ) :=
    {xm : List Bool × ℕ |
      ((Denumerable.ofNat Nat.Partrec.Code e).eval (Encodable.encode xm)).Dom}
  let V_e (e : ℕ) : Set (List Bool × ℕ) :=
    if IsMLSeqTestFor p (codeSet e) then codeSet e else ∅
  have hV_e : ∀ e : ℕ, IsMLSeqTestFor p (V_e e) := fun e ↦ by
    dsimp [V_e]; split_ifs with h <;> assumption
  have hEnum : ∀ V : Set (List Bool × ℕ), IsMLSeqTestFor p V → ∃ e : ℕ, V_e e = V := by
    intro V hV
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (isMLSeqTestFor_iff.mp hV).1
    refine ⟨Encodable.encode c, ?_⟩
    have hcs : codeSet (Encodable.encode c) = V := by
      ext xm
      have ha := congr_fun hc (Encodable.encode xm)
      simp only [Encodable.encodek] at ha
      change ((Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c)).eval
        (Encodable.encode xm)).Dom ↔ xm ∈ V
      rw [Denumerable.ofNat_encode, ha, Part.dom_iff_mem]; simp
    dsimp [V_e]; rw [hcs, ite_eq_left_iff.mpr (fun h ↦ absurd hV h)]
  let M_e (e : ℕ) : Set (List Bool) :=
    Computability.minimalPrefixes {x : List Bool | (x, e + 2) ∈ V_e e}
  have hNE : ∀ e, Nonempty {F : Finset (List Bool) // (F : Set (List Bool)) ⊆ M_e e} :=
    fun _ ↦ ⟨⟨∅, by simp⟩⟩
  let μ (e : ℕ) (u : List Bool) : ℝ :=
    ⨆ F : {F : Finset (List Bool) // (F : Set (List Bool)) ⊆ M_e e}, extMass p F.1 u
  have hBdd : ∀ e u, BddAbove
      (Set.range fun F : {F : Finset (List Bool) // (F : Set (List Bool)) ⊆ M_e e} ↦
        extMass p F.1 u) := fun e u ↦ ⟨p u, by
    rintro _ ⟨F, rfl⟩
    exact extMass_le_self hp_dist
      (fun a ha b hb ↦ Computability.isPrefixFree_minimalPrefixes _ a (F.2 ha) b (F.2 hb)) u⟩
  have hμ_nonneg : ∀ e u, 0 ≤ μ e u := fun e u ↦ by
    have h0 : extMass p (∅ : Finset (List Bool)) u = 0 := by simp [extMass]
    exact h0 ▸ le_ciSup (hBdd e u) ⟨∅, by simp⟩
  have hμ_sub : ∀ e u, μ e (u ++ [false]) + μ e (u ++ [true]) ≤ μ e u := fun e u ↦ by
    have : Nonempty {F : Finset (List Bool) // (F : Set (List Bool)) ⊆ M_e e} := hNE e
    rw [← le_sub_iff_add_le]; refine ciSup_le fun F₀ ↦ ?_
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]; refine ciSup_le fun F₁ ↦ ?_
    rw [le_sub_iff_add_le, add_comm]
    let F : {F : Finset (List Bool) // (F : Set (List Bool)) ⊆ M_e e} :=
      ⟨F₀.1 ∪ F₁.1, by simp only [Finset.coe_union, Set.union_subset_iff]; exact ⟨F₀.2, F₁.2⟩⟩
    have hFpf : InformationTheory.IsPrefixFree (F.1 : Set (List Bool)) :=
      fun a ha b hb ↦ Computability.isPrefixFree_minimalPrefixes _ a (F.2 ha) b (F.2 hb)
    calc extMass p F₀.1 (u ++ [false]) + extMass p F₁.1 (u ++ [true])
        ≤ extMass p F.1 (u ++ [false]) + extMass p F.1 (u ++ [true]) :=
          add_le_add (extMass_mono hp_dist Finset.subset_union_left hFpf _)
            (extMass_mono hp_dist Finset.subset_union_right hFpf _)
      _ = extMass p F.1 u := extMass_children_sum hp_dist hFpf u
      _ ≤ μ e u := le_ciSup (hBdd e u) F
  have hμ_nil : ∀ e, μ e [] ≤ (2 : ℝ)⁻¹ ^ (e + 2) := fun e ↦ by
    have : Nonempty {F : Finset (List Bool) // (F : Set (List Bool)) ⊆ M_e e} := hNE e
    exact ciSup_le fun F ↦ extMass_nil_le hp_dist (hV_e e)
      (fun a ha b hb ↦ Computability.isPrefixFree_minimalPrefixes _ a (F.2 ha) b (F.2 hb))
      fun x hx ↦ (Computability.minimalPrefixes_subset _ (F.2 hx))
  have hμ_le_nil : ∀ e u, μ e u ≤ μ e [] := fun e u ↦ by
    induction u using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton u b ih =>
      have h1 : μ e (u ++ [b]) ≤ μ e (u ++ [false]) + μ e (u ++ [true]) := by
        cases b <;> linarith [hμ_nonneg e (u ++ [false]), hμ_nonneg e (u ++ [true])]
      exact (h1.trans (hμ_sub e u)).trans ih
  have hpow_summ : Summable (fun e : ℕ ↦ (2 : ℝ)⁻¹ ^ (e + 2)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      (fun _ _ h ↦ by omega)
  have hμ_summ : ∀ u, Summable (fun e : ℕ ↦ μ e u) := fun u ↦
    hpow_summ.of_nonneg_of_le (fun e ↦ hμ_nonneg e u) fun e ↦ (hμ_le_nil e u).trans (hμ_nil e)
  let Φ (u : List Bool) : ℝ := ∑' e : ℕ, μ e u
  have hΦ_nil : Φ [] ≤ 1 / 2 := by
    have hsum_eq : (∑' e : ℕ, (2 : ℝ)⁻¹ ^ (e + 2)) = 1 / 2 := by
      have hgeo : (∑' e : ℕ, (2 : ℝ)⁻¹ ^ e) = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      simp_rw [pow_add]
      rw [tsum_mul_right, hgeo]; norm_num
    exact ((hμ_summ []).tsum_le_tsum hμ_nil hpow_summ).trans_eq hsum_eq
  have hΦ_sub : ∀ u, Φ (u ++ [false]) + Φ (u ++ [true]) ≤ Φ u := fun u ↦ by
    rw [← (hμ_summ (u ++ [false])).tsum_add (hμ_summ (u ++ [true]))]
    exact ((hμ_summ (u ++ [false])).add (hμ_summ (u ++ [true]))).tsum_le_tsum
      (fun e ↦ hμ_sub e u) (hμ_summ u)
  let zStep : ℕ → List Bool := Nat.rec [] fun _ w ↦
    w ++ [if Φ (w ++ [false]) < p (w ++ [false]) then false else true]
  let z : ℕ → Bool := fun n ↦
    if Φ (zStep n ++ [false]) < p (zStep n ++ [false]) then false else true
  have hzPref : ∀ n, Computability.prefixWord z n = zStep n := fun n ↦ by
    induction n with
    | zero => exact Computability.prefixWord_zero z
    | succ n ih => rw [Computability.prefixWord_succ, ih]
  have hzLt : ∀ n, Φ (zStep n) < p (zStep n) := fun n ↦ by
    induction n with
    | zero =>
      change Φ [] < p []
      rw [hp_dist.nil_eq_one]; exact hΦ_nil.trans_lt (by norm_num)
    | succ n ih =>
      dsimp only [zStep]; split_ifs with h0
      · exact h0
      · push Not at h0
        have := hΦ_sub (zStep n); have := hp_dist.children_sum_eq (zStep n); linarith
  have hML : IsMLRandomRel p z := by
    refine isMLRandomRel_iff.mpr fun V hV htend ↦ ?_
    obtain ⟨e, rfl⟩ := hEnum V hV
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend (e + 2)
    have hmem : (Computability.prefixWord z N, e + 2) ∈ V_e e :=
      mem_of_le_criticalLevel hp_dist.isPredictor (hV_e e) (hp_pos _) (by omega) (hN N le_rfl)
    obtain ⟨x, hxM, hxpref⟩ := Computability.exists_mem_minimalPrefixes_isPrefix
      (S := {x : List Bool | (x, e + 2) ∈ V_e e}) hmem
    have hμ_ge : p (Computability.prefixWord z N) ≤ μ e (Computability.prefixWord z N) := by
      have hsub : (({x} : Finset (List Bool)) : Set (List Bool)) ⊆ M_e e := by
        simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hxM
      have hsing : extMass p {x} (Computability.prefixWord z N) =
          p (Computability.prefixWord z N) := by
        simp [extMass, hxpref]
      exact hsing ▸ le_ciSup (hBdd e (Computability.prefixWord z N)) ⟨{x}, hsub⟩
    have hΦ_ge : p (Computability.prefixWord z N) ≤ Φ (Computability.prefixWord z N) :=
      hμ_ge.trans ((hμ_summ (Computability.prefixWord z N)).le_tsum e fun e' _ ↦ hμ_nonneg e' _)
    rw [hzPref N] at hΦ_ge
    exact absurd hΦ_ge (not_le.mpr (hzLt N))
  have hS : IsSchnorrRandomRel p z := by
    refine isSchnorrRandomRel_iff.mpr ?_
    rintro ⟨V, f, g, hV, _, hf_le, hg, hlim⟩
    obtain ⟨c, hc_posE, hc_lt⟩ := EReal.exists_between_coe_real hlim
    have hc_pos : 0 < c := EReal.coe_lt_coe_iff.mp hc_posE
    have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hc_lt
    have hmono : Monotone (fun n : ℕ ↦ criticalLevel V (Computability.prefixWord z n)) :=
      monotone_nat_of_le_succ fun n ↦ criticalLevel_mono_of_pos hp_dist.isPredictor hV
        (by rw [← Computability.take_prefixWord z (Nat.le_succ n)]; exact List.take_prefix n _)
        (hp_pos _)
    have htend : Tendsto (fun n : ℕ ↦
        criticalLevel V (Computability.prefixWord z n)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ?_
      obtain ⟨N₁, hN₁⟩ := (isGrowthFunction_iff.mp hg).2.2 (Nat.ceil ((B : ℝ) / c) + 1)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (growth_eventually_pos hg)
      obtain ⟨n, hlt, hn⟩ := (hfreq.and_eventually (eventually_atTop.mpr
        ⟨max N₁ N₂, fun _ h ↦ h⟩)).exists
      refine ⟨n, fun k hk ↦ le_trans ?_ (hmono hk)⟩
      have hgn_pos : 0 < (g n : ℝ) := by exact_mod_cast hN₂ n ((le_max_right _ _).trans hn)
      rw [← EReal.coe_div, EReal.coe_lt_coe_iff, lt_div_iff₀ hgn_pos] at hlt
      have hgn_big : (B : ℝ) / c < (g n : ℝ) := by
        have h1 := hN₁.trans ((isGrowthFunction_iff.mp hg).2.1 ((le_max_left _ _).trans hn))
        have h2 : (B : ℝ) / c ≤ ((Nat.ceil ((B : ℝ) / c) : ℕ) : ℝ) := Nat.le_ceil _
        have h3 : ((Nat.ceil ((B : ℝ) / c) : ℕ) : ℝ) < (g n : ℝ) := by exact_mod_cast (by omega)
        linarith
      have hB_lt : (B : ℝ) < (f (Computability.prefixWord z n) : ℝ) := by
        have hcb := lt_of_eq_of_lt (mul_div_cancel₀ (B : ℝ) hc_pos.ne').symm
          (mul_lt_mul_of_pos_left hgn_big hc_pos)
        linarith
      exact (Nat.cast_lt.mp hB_lt).le.trans (hf_le _)
    exact isMLRandomRel_iff.mp hML V hV htend
  exact ⟨z, hML, hS, (isSchnorrRandomRel_iff_isWeaklyOptimalFor hp z).mp hS⟩

/-- Unconditional non-vacuity witness for **Theorem 5** (`isMLRandomRel_iff_isOptimalFor`). -/
theorem isMLRandomRel_nonvacuity :
    ∃ (p : List Bool → ℝ) (z : ℕ → Bool), IsRecursiveSeqDist p ∧ IsMLRandomRel p z := by
  obtain ⟨z, hz, _⟩ := exists_isMLRandomRel_of_pos recSeqDist_uniform fun x ↦ by
    rw [uniformDistribution_apply]; positivity
  exact ⟨uniformDistribution, z, recSeqDist_uniform, hz⟩

/-- Unconditional non-vacuity witness for **Theorem 10**
(`isSchnorrRandomRel_iff_isWeaklyOptimalFor`). -/
theorem isSchnorrRandomRel_nonvacuity :
    ∃ (p : List Bool → ℝ) (z : ℕ → Bool),
      IsRecursiveSeqDist p ∧ IsSchnorrRandomRel p z ∧ IsWeaklyOptimalFor p z := by
  obtain ⟨z, _, hzS, hzW⟩ := exists_isMLRandomRel_of_pos recSeqDist_uniform fun x ↦ by
    rw [uniformDistribution_apply]; positivity
  exact ⟨uniformDistribution, z, recSeqDist_uniform, hzS, hzW⟩

/-! ### Martingale Characterization -/

private lemma nat_le_two_pow_real (u : ℝ) (hu : 0 ≤ u) : u ≤ (2 : ℝ) ^ u := by
  let m : ℕ := Nat.floor u
  have hm_powR : ((m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.lt_two_pow_self : m + 1 ≤ 2 ^ m)
  have hpow_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ u := by
    rw [← Real.rpow_natCast 2 m]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hu)
  linarith [Nat.lt_floor_add_one u]

private lemma isRecursiveRealFn_add {f₁ f₂ : List Bool → ℝ}
    (hf₁ : IsRecursiveRealFn f₁) (hf₂ : IsRecursiveRealFn f₂) :
    IsRecursiveRealFn (fun x ↦ f₁ x + f₂ x) := by
  obtain ⟨μ₁, hμ₁_comp, hμ₁_err⟩ := isRecursiveRealFn_iff.mp hf₁
  obtain ⟨μ₂, hμ₂_comp, hμ₂_err⟩ := isRecursiveRealFn_iff.mp hf₂
  refine isRecursiveRealFn_iff.mpr ⟨fun x ℓ ↦ μ₁ x (ℓ + 1) + μ₂ x (ℓ + 1),
    Computable₂.mk (Computability.computable_rat_add.comp
      (hμ₁_comp.comp Computable.fst (Computable.succ.comp Computable.snd))
      (hμ₂_comp.comp Computable.fst (Computable.succ.comp Computable.snd))), fun x ℓ ↦ ?_⟩
  push_cast
  have htri : |f₁ x + f₂ x - ((μ₁ x (ℓ + 1) : ℝ) + (μ₂ x (ℓ + 1) : ℝ))| ≤
      |f₁ x - (μ₁ x (ℓ + 1) : ℝ)| + |f₂ x - (μ₂ x (ℓ + 1) : ℝ)| := by
    rw [show f₁ x + f₂ x - ((μ₁ x (ℓ + 1) : ℝ) + (μ₂ x (ℓ + 1) : ℝ)) =
      (f₁ x - (μ₁ x (ℓ + 1) : ℝ)) + (f₂ x - (μ₂ x (ℓ + 1) : ℝ)) by ring]
    exact abs_add_le _ _
  have hhalf : (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(ℓ : ℤ)) := by rw [zpow_neg_nat, zpow_neg_nat, pow_succ]; ring
  linarith [hμ₁_err x (ℓ + 1), hμ₂_err x (ℓ + 1)]

private lemma isRecursiveRealFn_mul_two_pow {f : List Bool → ℝ} (hf : IsRecursiveRealFn f) :
    IsRecursiveRealFn (fun x ↦ (2 : ℝ) ^ x.length * f x) := by
  obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp hf
  refine isRecursiveRealFn_iff.mpr ⟨fun x ℓ ↦ (2 : ℚ) ^ x.length * μ x (ℓ + x.length),
    Computable₂.mk (Computability.computable_rat_mul.comp
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ))
        (Primrec.list_length.to_comp.comp Computable.fst))
      (hμ_comp.comp Computable.fst (Primrec.nat_add.to_comp.comp Computable.snd
        (Primrec.list_length.to_comp.comp Computable.fst)))), fun x ℓ ↦ ?_⟩
  push_cast
  rw [show (2 : ℝ) ^ x.length * f x - (2 : ℝ) ^ x.length * (μ x (ℓ + x.length) : ℝ) =
    (2 : ℝ) ^ x.length * (f x - (μ x (ℓ + x.length) : ℝ)) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (hμ_err x (ℓ + x.length))
    (by positivity : 0 ≤ (2 : ℝ) ^ x.length)
  have hpow : (2 : ℝ) ^ x.length * (2 : ℝ) ^ (-((ℓ + x.length : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [zpow_neg_nat, zpow_neg_nat, inv_pow, inv_pow, pow_add]; field_simp
  linarith

private lemma isRecursiveRealFn_inv_two_pow_mul {f : List Bool → ℝ} (hf : IsRecursiveRealFn f) :
    IsRecursiveRealFn (fun x ↦ (2 : ℝ)⁻¹ ^ x.length * f x) := by
  obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp hf
  refine isRecursiveRealFn_iff.mpr ⟨fun x ℓ ↦ (2 : ℚ)⁻¹ ^ x.length * μ x ℓ,
    Computable₂.mk (Computability.computable_rat_mul.comp
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        (Primrec.list_length.to_comp.comp Computable.fst))
      (hμ_comp.comp Computable.fst Computable.snd)), fun x ℓ ↦ ?_⟩
  push_cast
  rw [show (2 : ℝ)⁻¹ ^ x.length * f x - (2 : ℝ)⁻¹ ^ x.length * (μ x ℓ : ℝ) =
    (2 : ℝ)⁻¹ ^ x.length * (f x - (μ x ℓ : ℝ)) by ring, abs_mul, abs_of_nonneg (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (hμ_err x ℓ) (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ x.length)
  have h2 := mul_le_mul_of_nonneg_right
    (pow_le_one₀ (by positivity) (by norm_num) : (2 : ℝ)⁻¹ ^ x.length ≤ 1)
    (by positivity : 0 ≤ (2 : ℝ) ^ (-(ℓ : ℤ)))
  linarith

private lemma binaryMartingale_le_pow_mul_nil {f : List Bool → ℝ} (hf : IsBinaryMartingale f)
    (x : List Bool) : f x ≤ (2 : ℝ) ^ x.length * f [] := by
  obtain ⟨hf_pos, hf_mart⟩ := isBinaryMartingale_iff.mp hf
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x b ih =>
    have hchild : f (x ++ [b]) ≤ f (x ++ [false]) + f (x ++ [true]) := by
      cases b <;> linarith [hf_pos (x ++ [false]), hf_pos (x ++ [true])]
    have h2 : f (x ++ [false]) + f (x ++ [true]) = 2 * f x := by linarith [hf_mart x]
    rw [List.length_append, List.length_singleton, pow_succ']; linarith

private lemma isRecursiveRealFn_div_nil_pos {f : List Bool → ℝ} (hf : IsRecursiveRealFn f)
    (hfnil : 0 < f []) : IsRecursiveRealFn (fun x ↦ f x / f []) := by
  obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp hf
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < f [] / 2 by positivity)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hnil_ge : (2 : ℝ)⁻¹ ^ (K + 1) ≤ f [] := by rw [pow_succ]; linarith [hK.le]
  let prec : List Bool → ℕ → ℕ := fun x ℓ ↦ ℓ + 2 * (K + 2) + 3 + (μ x 0).num.natAbs
  have hprec_comp : Computable₂ prec := by
    have hnatAbs : Computable (fun q : ℚ ↦ q.num.natAbs) :=
      Computability.primrec_int_natAbs.to_comp.comp Computability.computable_rat_num
    exact Computable₂.mk <| Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const (2 * (K + 2))))
        (Computable.const 3))
      ((hnatAbs.comp (hμ_comp.comp Computable.id (Computable.const 0))).comp Computable.fst)
  refine isRecursiveRealFn_iff.mpr ⟨fun x ℓ ↦ μ x (prec x ℓ) / μ [] (prec x ℓ),
    Computable₂.mk (Computability.computable_rat_div.comp
      (hμ_comp.comp Computable.fst hprec_comp)
      (hμ_comp.comp (Computable.const []) hprec_comp)), fun x ℓ ↦ ?_⟩
  set m := prec x ℓ
  have herr_x : |f x - (μ x m : ℝ)| ≤ (2 : ℝ)⁻¹ ^ m := by
    have h := hμ_err x m; rwa [zpow_neg_nat] at h
  have herr_nil : |f [] - (μ [] m : ℝ)| ≤ (2 : ℝ)⁻¹ ^ m := by
    have h := hμ_err [] m; rwa [zpow_neg_nat] at h
  have hpow_nil : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (K + 2) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by dsimp [m, prec]; omega)
  have hμ_nil_ge : (2 : ℝ)⁻¹ ^ (K + 2) ≤ (μ [] m : ℝ) := by
    have hsub1 : f [] - (2 : ℝ)⁻¹ ^ m ≤ (μ [] m : ℝ) :=
      sub_le_comm.mp (abs_le.mp herr_nil).2
    calc (2 : ℝ)⁻¹ ^ (K + 2) = (2 : ℝ)⁻¹ ^ (K + 1) - (2 : ℝ)⁻¹ ^ (K + 2) := by
          rw [pow_succ]; ring
      _ ≤ f [] - (2 : ℝ)⁻¹ ^ m := sub_le_sub hnil_ge hpow_nil
      _ ≤ (μ [] m : ℝ) := hsub1
  have hμ_nil_pos : (0 : ℝ) < (μ [] m : ℝ) := lt_of_lt_of_le (by positivity) hμ_nil_ge
  have hmxm_pow : |(μ x m : ℝ)| ≤ (2 : ℝ) ^ ((μ x 0).num.natAbs + 2) := by
    have herr0 : |f x - (μ x 0 : ℝ)| ≤ 1 := by have h := hμ_err x 0; simpa using h
    have herrm1 : |f x - (μ x m : ℝ)| ≤ 1 :=
      herr_x.trans (pow_le_one₀ (by positivity) (by norm_num))
    have hbd0 : |(μ x 0 : ℝ)| ≤ ((μ x 0).num.natAbs : ℝ) := by
      rw [Rat.cast_def, abs_div, abs_of_pos (Nat.cast_pos.mpr (μ x 0).pos : (0 : ℝ) < _),
        ← Int.cast_abs, ← Int.natCast_natAbs]
      exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (μ x 0).pos : (1 : ℝ) ≤ _)
    have h0a := (abs_le.mp herr0).1; have h0b := (abs_le.mp herr0).2
    have hma := (abs_le.mp herrm1).1; have hmb := (abs_le.mp herrm1).2
    have hba := (abs_le.mp hbd0).1; have hbb := (abs_le.mp hbd0).2
    have htri : |(μ x m : ℝ)| ≤ ((μ x 0).num.natAbs : ℝ) + 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact htri.trans (by exact_mod_cast (Nat.lt_two_pow_self.le :
      (μ x 0).num.natAbs + 2 ≤ 2 ^ ((μ x 0).num.natAbs + 2)))
  push_cast
  have hdiff : f x / f [] - (μ x m : ℝ) / (μ [] m : ℝ) =
      ((f x - (μ x m : ℝ)) * (μ [] m : ℝ) + (μ x m : ℝ) * ((μ [] m : ℝ) - f [])) /
        (f [] * (μ [] m : ℝ)) := by
    field_simp [hfnil.ne', hμ_nil_pos.ne']; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hfnil hμ_nil_pos)]
  have hden_ge : (2 : ℝ)⁻¹ ^ (2 * (K + 2)) ≤ f [] * (μ [] m : ℝ) := by
    have h1 : (2 : ℝ)⁻¹ ^ (K + 2) ≤ f [] :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)).trans hnil_ge
    rw [show 2 * (K + 2) = (K + 2) + (K + 2) by omega, pow_add]
    exact mul_le_mul h1 hμ_nil_ge (by positivity) (by positivity)
  have hnum_le : |(f x - (μ x m : ℝ)) * (μ [] m : ℝ) + (μ x m : ℝ) * ((μ [] m : ℝ) - f [])| ≤
      (2 : ℝ)⁻¹ ^ m * (μ [] m : ℝ) + |(μ x m : ℝ)| * (2 : ℝ)⁻¹ ^ m := by
    calc |(f x - (μ x m : ℝ)) * (μ [] m : ℝ) + (μ x m : ℝ) * ((μ [] m : ℝ) - f [])|
        ≤ |(f x - (μ x m : ℝ)) * (μ [] m : ℝ)| + |(μ x m : ℝ) * ((μ [] m : ℝ) - f [])| :=
          abs_add_le _ _
      _ = |f x - (μ x m : ℝ)| * (μ [] m : ℝ) + |(μ x m : ℝ)| * |f [] - (μ [] m : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hμ_nil_pos, abs_sub_comm (μ [] m : ℝ) (f [])]
      _ ≤ (2 : ℝ)⁻¹ ^ m * (μ [] m : ℝ) + |(μ x m : ℝ)| * (2 : ℝ)⁻¹ ^ m := by gcongr
  have hterm1 : (2 : ℝ)⁻¹ ^ m * (μ [] m : ℝ) / (f [] * (μ [] m : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (ℓ + 1) := by
    rw [mul_div_mul_right _ _ hμ_nil_pos.ne', div_le_iff₀ hfnil]
    exact ((pow_le_pow_of_le_one (by positivity) (by norm_num)
      (by dsimp [m, prec]; omega)).trans_eq (pow_add _ _ _)).trans
      (mul_le_mul_of_nonneg_left hnil_ge (by positivity))
  have hterm2 :
      |(μ x m : ℝ)| * (2 : ℝ)⁻¹ ^ m / (f [] * (μ [] m : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (ℓ + 1) := by
    rw [div_le_iff₀ (mul_pos hfnil hμ_nil_pos)]
    have hpow_m : (2 : ℝ)⁻¹ ^ m ≤
        (2 : ℝ)⁻¹ ^ (ℓ + 1 + 2 * (K + 2)) * (2 : ℝ)⁻¹ ^ ((μ x 0).num.natAbs + 2) :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num)
        (by dsimp [m, prec]; omega)).trans_eq (pow_add _ _ _)
    have h1 : |(μ x m : ℝ)| * (2 : ℝ)⁻¹ ^ ((μ x 0).num.natAbs + 2) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right hmxm_pow
        (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ ((μ x 0).num.natAbs + 2))
      rwa [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow] at hmul
    have hprod1 : |(μ x m : ℝ)| * (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (ℓ + 1 + 2 * (K + 2)) := by
      calc |(μ x m : ℝ)| * (2 : ℝ)⁻¹ ^ m
          ≤ |(μ x m : ℝ)| *
              ((2 : ℝ)⁻¹ ^ (ℓ + 1 + 2 * (K + 2)) * (2 : ℝ)⁻¹ ^ ((μ x 0).num.natAbs + 2)) :=
            mul_le_mul_of_nonneg_left hpow_m (abs_nonneg _)
        _ = (2 : ℝ)⁻¹ ^ (ℓ + 1 + 2 * (K + 2)) *
              (|(μ x m : ℝ)| * (2 : ℝ)⁻¹ ^ ((μ x 0).num.natAbs + 2)) := by ring
        _ ≤ (2 : ℝ)⁻¹ ^ (ℓ + 1 + 2 * (K + 2)) * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (ℓ + 1 + 2 * (K + 2)) := mul_one _
    exact hprod1.trans
      ((pow_add (2 : ℝ)⁻¹ (ℓ + 1) (2 * (K + 2))).symm ▸
        mul_le_mul_of_nonneg_left hden_ge (by positivity))
  have hdiv_mono :
      (|(f x - (μ x m : ℝ)) * (μ [] m : ℝ) + (μ x m : ℝ) * ((μ [] m : ℝ) - f [])|) /
          (f [] * (μ [] m : ℝ)) ≤
        (2 : ℝ)⁻¹ ^ m * (μ [] m : ℝ) / (f [] * (μ [] m : ℝ)) +
          |(μ x m : ℝ)| * (2 : ℝ)⁻¹ ^ m / (f [] * (μ [] m : ℝ)) :=
    (div_le_div_of_nonneg_right hnum_le (mul_pos hfnil hμ_nil_pos).le).trans_eq (add_div _ _ _)
  have hhalf : (2 : ℝ)⁻¹ ^ (ℓ + 1) + (2 : ℝ)⁻¹ ^ (ℓ + 1) = (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [zpow_neg_nat, pow_succ]; ring
  linarith

private lemma exists_recursive_binaryMartingale_of_isPredictable (z : ℕ → Bool)
    (hz : IsPredictable z) :
    ∃ (f : List Bool → ℝ) (g : ℕ → ℕ),
      IsBinaryMartingale f ∧ IsRecursiveRealFn f ∧ IsGrowthFunction g ∧
      (0 : EReal) < limsup (fun n : ℕ ↦
        (((f (Computability.prefixWord z n) / (g n : ℝ)) : ℝ) : EReal)) atTop := by
  obtain ⟨p, g, hp_recPred, hg, hlim⟩ := isPredictable_iff.mp hz
  obtain ⟨p', hp'_recDist, hle⟩ := recursivePredictor_exists_seqDist_ge hp_recPred
  obtain ⟨hp'_dist, hp'_rec⟩ := isRecursiveSeqDist_iff.mp hp'_recDist
  let p'' : List Bool → ℝ := fun x ↦ (p' x + uniformDistribution x) / 2
  have hp''_pos : ∀ x : List Bool, 0 < p'' x := fun x ↦ by
    have h1 := hp'_dist.isPredictor.nonneg x
    have h2 : 0 < uniformDistribution x := by rw [uniformDistribution_apply]; positivity
    dsimp [p'']; positivity
  have hp''_dist : IsSeqDistribution p'' := by
    refine isSeqDistribution_iff.mpr ⟨isAdditivePredictor_iff.mpr
      ⟨isPredictor_iff.mpr ⟨fun x ↦ ⟨(hp''_pos x).le, ?_⟩, fun x ↦ ?_⟩, fun x ↦ ?_⟩, ?_⟩
    · have h1 := hp'_dist.isPredictor.le_one x
      have h2 := isSeqDistribution_uniformDistribution.isPredictor.le_one x
      dsimp [p'']; linarith
    · have h1 := hp'_dist.children_sum_eq x
      have h2 := isSeqDistribution_uniformDistribution.children_sum_eq x
      dsimp [p'']; linarith
    · have h1 := hp'_dist.children_sum_eq x
      have h2 := isSeqDistribution_uniformDistribution.children_sum_eq x
      dsimp [p'']; linarith
    · have h1 := hp'_dist.nil_eq_one; have h2 := isSeqDistribution_uniformDistribution.nil_eq_one
      dsimp [p'']; linarith
  have hp''_rec : IsRecursiveRealFn p'' := by
    obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp
      (isRecursiveRealFn_add hp'_rec (isRecursiveSeqDist_iff.mp recSeqDist_uniform).2)
    refine isRecursiveRealFn_iff.mpr ⟨fun x ℓ ↦ μ x ℓ / 2,
      Computable₂.mk (Computability.computable_rat_div.comp
        (hμ_comp.comp Computable.fst Computable.snd) (Computable.const (2 : ℚ))), fun x ℓ ↦ ?_⟩
    push_cast
    rw [show p'' x - (μ x ℓ : ℝ) / 2 = (p' x + uniformDistribution x - (μ x ℓ : ℝ)) / 2 by
      dsimp [p'']; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hμ_err x ℓ, show (0 : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) by positivity]
  let f : List Bool → ℝ := fun x ↦ (2 : ℝ) ^ x.length * p'' x
  have hf_mart : IsBinaryMartingale f := by
    refine isBinaryMartingale_iff.mpr ⟨fun x ↦ mul_pos (by positivity) (hp''_pos x), fun x ↦ ?_⟩
    have hsum := hp''_dist.children_sum_eq x
    dsimp [f]; simp only [List.length_append, List.length_singleton, pow_succ]
    calc (2 : ℝ) ^ x.length * p'' x
        = (2 : ℝ) ^ x.length * (p'' (x ++ [false]) + p'' (x ++ [true])) := by rw [hsum]
      _ = ((2 : ℝ) ^ x.length * 2 * p'' (x ++ [false]) +
          (2 : ℝ) ^ x.length * 2 * p'' (x ++ [true])) / 2 := by ring
  have hf_rec : IsRecursiveRealFn f := isRecursiveRealFn_mul_two_pow hp''_rec
  have hlim_p'' : (0 : EReal) < limsup (fun n : ℕ ↦
      wordRedundancyEReal p'' (Computability.prefixWord z n) / ((g n : ℝ) : EReal)) atTop := by
    obtain ⟨c, hc_posE, hc_lt⟩ := EReal.exists_between_coe_real hlim
    have hc_pos : 0 < c := EReal.coe_lt_coe_iff.mp hc_posE
    have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hc_lt
    obtain ⟨_, hg_mono, hg_unb⟩ := isGrowthFunction_iff.mp hg
    obtain ⟨N₀, hN₀⟩ := hg_unb (Nat.ceil (2 / c) + 1)
    have hfreq2 : ∃ᶠ n in atTop, ((c / 2 : ℝ) : EReal) ≤
        wordRedundancyEReal p'' (Computability.prefixWord z n) / ((g n : ℝ) : EReal) := by
      refine (hfreq.and_eventually (eventually_atTop.mpr ⟨N₀, fun _ h ↦ h⟩)).mono
        fun n ⟨hn, hnN₀⟩ ↦ ?_
      have hgn_ge : Nat.ceil (2 / c) + 1 ≤ g n := hN₀.trans (hg_mono hnN₀)
      have hgn_pos : (0 : ℝ) < (g n : ℝ) := by
        have : 1 ≤ g n := (by omega : 1 ≤ Nat.ceil (2 / c) + 1).trans hgn_ge; positivity
      have hgn_big : 2 / c ≤ (g n : ℝ) := by
        have h1 : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (2 / c) : ℝ) ≤ (g n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (2 / c) ≤ g n)
        linarith
      have hinv_le : 1 / (g n : ℝ) ≤ c / 2 := by
        rw [div_le_div_iff₀ hgn_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul : 2 ≤ c * (g n : ℝ) := by
          calc (2 : ℝ) = c * (2 / c) := (mul_div_cancel₀ 2 hc_pos.ne').symm
            _ ≤ c * (g n : ℝ) := mul_le_mul_of_nonneg_left hgn_big hc_pos.le
        linarith
      have hpn_pos : 0 < p (Computability.prefixWord z n) := by
        by_contra hle0; push Not at hle0
        have hbot : wordRedundancyEReal p (Computability.prefixWord z n) = ⊥ := by
          rw [wordRedundancyEReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hle0 h)]
        rw [hbot, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hgn_pos)
          (EReal.coe_ne_top _)] at hn
        exact absurd hn (not_lt.mpr bot_le)
      rw [wordRedundancyEReal_eq_coe_of_pos hpn_pos] at hn
      have hnR : c < (((Computability.prefixWord z n).length : ℝ) +
          Real.logb 2 (p (Computability.prefixWord z n))) / (g n : ℝ) := by
        change (c : EReal) < (((((Computability.prefixWord z n).length : ℝ) +
            Real.logb 2 (p (Computability.prefixWord z n))) / (g n : ℝ) : ℝ) : EReal) at hn
        exact EReal.coe_lt_coe_iff.mp hn
      have hle2 : p (Computability.prefixWord z n) ≤ 2 * p'' (Computability.prefixWord z n) := by
        have h1 := hle (Computability.prefixWord z n)
        have h2 : 0 ≤ uniformDistribution (Computability.prefixWord z n) :=
          isSeqDistribution_uniformDistribution.isPredictor.nonneg _
        dsimp [p'']; linarith
      have hlog1 := logb2_le hpn_pos hle2
      have hlog2 : Real.logb 2 (2 * p'' (Computability.prefixWord z n)) =
          1 + Real.logb 2 (p'' (Computability.prefixWord z n)) := by
        rw [Real.logb_mul (by norm_num) (hp''_pos _).ne', Real.logb_self_eq_one one_lt_two]
      have hsub1 : c / 2 ≤ c - 1 / (g n : ℝ) := by linarith
      have hsub2 : c - 1 / (g n : ℝ) ≤
          (((Computability.prefixWord z n).length : ℝ) +
            Real.logb 2 (p'' (Computability.prefixWord z n))) / (g n : ℝ) := by
        rw [add_div] at hnR ⊢
        have hdiv1 : Real.logb 2 (p (Computability.prefixWord z n)) / (g n : ℝ) ≤
            (1 + Real.logb 2 (p'' (Computability.prefixWord z n))) / (g n : ℝ) :=
          div_le_div_of_nonneg_right (hlog1.trans_eq hlog2) hgn_pos.le
        rw [add_div] at hdiv1; linarith
      rw [wordRedundancyEReal_eq_coe_of_pos (hp''_pos _)]
      exact EReal.coe_le_coe_iff.mpr (hsub1.trans hsub2)
    exact (EReal.coe_pos.mpr (by positivity : 0 < c / 2)).trans_le
      (le_limsup_of_frequently_le hfreq2)
  obtain ⟨c, hc_posE, hc_lt⟩ := EReal.exists_between_coe_real hlim_p''
  have hc_pos : 0 < c := EReal.coe_lt_coe_iff.mp hc_posE
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc_pos
  let h : ℕ → ℕ := fun n ↦ g n / (k + 1)
  have hh : IsGrowthFunction h := by
    obtain ⟨hg_comp, hg_mono, hg_unb⟩ := isGrowthFunction_iff.mp hg
    refine isGrowthFunction_iff.mpr
      ⟨Primrec.nat_div.to_comp.comp hg_comp (Computable.const (k + 1)),
        fun a b hab ↦ Nat.div_le_div_right (hg_mono hab), fun B ↦ ?_⟩
    obtain ⟨N, hN⟩ := hg_unb ((k + 1) * B)
    exact ⟨N, (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (by rw [mul_comm]; exact hN)⟩
  refine ⟨f, h, hf_mart, hf_rec, hh, ?_⟩
  have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hc_lt
  obtain ⟨_, hh_mono, hh_unb⟩ := isGrowthFunction_iff.mp hh
  obtain ⟨N₁, hN₁⟩ := hh_unb 1
  have hfreq_ge1 : ∃ᶠ n in atTop, (1 : EReal) ≤
      (((f (Computability.prefixWord z n) / (h n : ℝ)) : ℝ) : EReal) := by
    refine (hfreq.and_eventually (eventually_atTop.mpr ⟨N₁, fun _ h ↦ h⟩)).mono
      fun n ⟨hn, hnN₁⟩ ↦ ?_
    have hhn_pos : (0 : ℝ) < (h n : ℝ) := by
      have : 1 ≤ h n := hN₁.trans (hh_mono hnN₁); positivity
    have hgn_pos : (0 : ℝ) < (g n : ℝ) := by
      have : 1 ≤ g n := (hN₁.trans (hh_mono hnN₁)).trans (Nat.div_le_self _ _); positivity
    rw [wordRedundancyEReal_eq_coe_of_pos (hp''_pos _)] at hn
    have hnR : c * (g n : ℝ) < ((Computability.prefixWord z n).length : ℝ) +
        Real.logb 2 (p'' (Computability.prefixWord z n)) := by
      change (c : EReal) < (((((Computability.prefixWord z n).length : ℝ) +
          Real.logb 2 (p'' (Computability.prefixWord z n))) / (g n : ℝ) : ℝ) : EReal) at hn
      exact (lt_div_iff₀ hgn_pos).mp (EReal.coe_lt_coe_iff.mp hn)
    have hdiv_le : (h n : ℝ) ≤ (g n : ℝ) / ((k : ℝ) + 1) := by
      have hreal : (h n : ℝ) * ((k : ℝ) + 1) ≤ (g n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (g n) (k + 1)
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr hreal
    have hmul_le : (g n : ℝ) / ((k : ℝ) + 1) ≤ c * (g n : ℝ) := by
      rw [div_eq_mul_inv, mul_comm (g n : ℝ) _]
      exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hk.le) hgn_pos.le
    have hhn_le_red : (h n : ℝ) ≤ ((Computability.prefixWord z n).length : ℝ) +
        Real.logb 2 (p'' (Computability.prefixWord z n)) := by linarith
    have hf_eq_rpow : f (Computability.prefixWord z n) =
        (2 : ℝ) ^ (((Computability.prefixWord z n).length : ℝ) +
          Real.logb 2 (p'' (Computability.prefixWord z n))) := by
      dsimp [f]; rw [Real.rpow_add two_pos, Real.rpow_natCast,
        Real.rpow_logb two_pos one_lt_two.ne' (hp''_pos _)]
    have hrpow_mono : (2 : ℝ) ^ (h n : ℝ) ≤ f (Computability.prefixWord z n) := by
      rw [hf_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hhn_le_red
    have hfn_ge := (nat_le_two_pow_real (h n : ℝ) (Nat.cast_nonneg _)).trans hrpow_mono
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hhn_pos).mpr (by linarith))
  exact (EReal.coe_pos.mpr zero_lt_one).trans_le (le_limsup_of_frequently_le hfreq_ge1)

private def natLog2Step (n k acc : ℕ) : ℕ :=
  if 2 ^ (k + 1) ≤ n then k + 1 else acc

private def natLog2Aux (n : ℕ) : ℕ :=
  @Nat.rec (fun _ ↦ ℕ) 0 (natLog2Step n) n

private lemma natLog2Aux_eq (n : ℕ) : natLog2Aux n = Nat.log2 n := by
  have hle_m : ∀ m : ℕ, @Nat.rec (fun _ ↦ ℕ) 0 (natLog2Step n) m ≤ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => change natLog2Step n k _ ≤ k + 1; dsimp [natLog2Step]; split_ifs <;> omega
  have hrec : ∀ m : ℕ, @Nat.rec (fun _ ↦ ℕ) 0 (natLog2Step n) m ≤ Nat.log2 n := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      change natLog2Step n k _ ≤ Nat.log2 n; dsimp [natLog2Step]; split_ifs with h
      · cases n with
        | zero => have := Nat.one_le_two_pow (n := k + 1); omega
        | succ n' => exact (Nat.le_log2 (by omega)).mpr h
      · exact ih
  have hge : ∀ k ≤ n, 2 ^ k ≤ n → k ≤ @Nat.rec (fun _ ↦ ℕ) 0 (natLog2Step n) n := by
    intro k hk hpow; cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have hmono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
          @Nat.rec (fun _ ↦ ℕ) 0 (natLog2Step n) m₁ ≤
            @Nat.rec (fun _ ↦ ℕ) 0 (natLog2Step n) m₂ := by
        intro m₁ m₂ hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [← Nat.add_assoc]; refine (ihd (Nat.le_add_right m₁ d)).trans ?_
          change _ ≤ natLog2Step n (m₁ + d) _; dsimp [natLog2Step]; split_ifs
          · exact (hle_m (m₁ + d)).trans (by omega)
          · exact le_rfl
      have hsucc : k' + 1 ≤ @Nat.rec (fun _ ↦ ℕ) 0 (natLog2Step n) (k' + 1) := by
        change k' + 1 ≤ natLog2Step n k' _; dsimp [natLog2Step]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpow h)]
      exact hsucc.trans (hmono (k' + 1) n hk)
  refine le_antisymm (hrec n) ?_
  cases n with
  | zero => simp [natLog2Aux]
  | succ n' =>
    exact hge (Nat.log2 (n' + 1)) (Nat.lt_two_pow_self.le.trans (Nat.log2_self_le (by omega)))
      (Nat.log2_self_le (by omega))

private lemma computable_nat_log2' : Computable Nat.log2 := by
  have hstep : Computable (fun p : ℕ × (ℕ × ℕ) ↦ natLog2Step p.1 p.2.1 p.2.2) := by
    have hpow : Computable (fun p : ℕ × (ℕ × ℕ) ↦ 2 ^ (p.2.1 + 1)) :=
      (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.const 2)
        (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))
    have hle : Computable (fun p : ℕ × (ℕ × ℕ) ↦ decide (2 ^ (p.2.1 + 1) ≤ p.1)) :=
      Primrec.nat_le.decide.to_comp.comp hpow Computable.fst
    exact (Computable.cond hle (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).of_eq fun _ ↦ by
        simp only [natLog2Step, Bool.cond_decide]
  exact (Computable.nat_rec Computable.id (Computable.const 0) hstep.to₂).of_eq fun n ↦
    natLog2Aux_eq n

private lemma isPredictable_of_exists_recursive_binaryMartingale (z : ℕ → Bool)
    (hz : ∃ (f : List Bool → ℝ) (g : ℕ → ℕ),
      IsBinaryMartingale f ∧ IsRecursiveRealFn f ∧ IsGrowthFunction g ∧
      (0 : EReal) < limsup (fun n : ℕ ↦
        (((f (Computability.prefixWord z n) / (g n : ℝ)) : ℝ) : EReal)) atTop) :
    IsPredictable z := by
  obtain ⟨f, g, hf_mart, hf_rec, hg, hlim⟩ := hz
  obtain ⟨hf_pos, hf_eq⟩ := isBinaryMartingale_iff.mp hf_mart
  have hfnil : 0 < f [] := hf_pos []
  let p : List Bool → ℝ := fun x ↦ (2 : ℝ)⁻¹ ^ x.length * (f x / f [])
  have hp_pos : ∀ x : List Bool, 0 < p x := fun x ↦
    mul_pos (by positivity) (div_pos (hf_pos x) hfnil)
  have hp_dist : IsSeqDistribution p := by
    have hchild_sum : ∀ x, p (x ++ [false]) + p (x ++ [true]) = p x := fun x ↦ by
      have hm := hf_eq x; dsimp [p]; simp only [List.length_append, List.length_singleton, pow_succ]
      calc (2 : ℝ)⁻¹ ^ x.length * 2⁻¹ * (f (x ++ [false]) / f []) +
            (2 : ℝ)⁻¹ ^ x.length * 2⁻¹ * (f (x ++ [true]) / f [])
          = (2 : ℝ)⁻¹ ^ x.length * (((f (x ++ [false]) + f (x ++ [true])) / 2) / f []) := by ring
        _ = (2 : ℝ)⁻¹ ^ x.length * (f x / f []) := by rw [← hm]
    refine isSeqDistribution_iff.mpr ⟨isAdditivePredictor_iff.mpr
      ⟨isPredictor_iff.mpr ⟨fun x ↦ ⟨(hp_pos x).le, ?_⟩, fun x ↦ (hchild_sum x).le⟩, hchild_sum⟩,
      by simp [p, hfnil.ne']⟩
    have hdiv : f x / f [] ≤ (2 : ℝ) ^ x.length :=
      (div_le_iff₀ hfnil).mpr (binaryMartingale_le_pow_mul_nil hf_mart x)
    calc (2 : ℝ)⁻¹ ^ x.length * (f x / f [])
        ≤ (2 : ℝ)⁻¹ ^ x.length * (2 : ℝ) ^ x.length :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have hp_recPred : IsRecursivePredictor p := isRecursivePredictor_iff.mpr ⟨hp_dist.isPredictor,
    isRecursiveRealFn_inv_two_pow_mul (isRecursiveRealFn_div_nil_pos hf_rec hfnil)⟩
  obtain ⟨c, hc_posE, hc_lt⟩ := EReal.exists_between_coe_real hlim
  have hc_pos : 0 < c := EReal.coe_lt_coe_iff.mp hc_posE
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
  let h : ℕ → ℕ := fun n ↦ Nat.log2 (g n + 1)
  have hh : IsGrowthFunction h := by
    obtain ⟨hg_comp, hg_mono, hg_unb⟩ := isGrowthFunction_iff.mp hg
    refine isGrowthFunction_iff.mpr ⟨computable_nat_log2'.comp (Computable.succ.comp hg_comp),
      fun a b hab ↦ (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans
        (Nat.succ_le_succ (hg_mono hab))), fun B ↦ ?_⟩
    obtain ⟨N, hN⟩ := hg_unb (2 ^ B); exact ⟨N, (Nat.le_log2 (by positivity)).mpr (by omega)⟩
  refine isPredictable_iff.mpr ⟨p, h, hp_recPred, hh, ?_⟩
  have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hc_lt
  obtain ⟨B0, hB0⟩ := exists_nat_gt (2 * ((k : ℝ) + Real.logb 2 (f []) + 2))
  obtain ⟨_, hh_mono, hh_unb⟩ := isGrowthFunction_iff.mp hh
  obtain ⟨N₁, hN₁⟩ := hh_unb (max 1 B0)
  have hfreq_half : ∃ᶠ n in atTop, ((1 / 2 : ℝ) : EReal) ≤
      wordRedundancyEReal p (Computability.prefixWord z n) / ((h n : ℝ) : EReal) := by
    refine (hfreq.and_eventually (eventually_atTop.mpr ⟨N₁, fun _ h ↦ h⟩)).mono
      fun n ⟨hn, hnN₁⟩ ↦ ?_
    have hhn_ge : max 1 B0 ≤ h n := hN₁.trans (hh_mono hnN₁)
    have hhn_ge1 : 1 ≤ h n := (le_max_left _ _).trans hhn_ge
    have hhn_pos : (0 : ℝ) < (h n : ℝ) := by positivity
    have hpow2_le_gn : 2 ^ (h n - 1) ≤ g n := by
      have hle0 : 2 ^ h n ≤ g n + 1 := Nat.log2_self_le (by omega : g n + 1 ≠ 0)
      have hpow_eq : 2 ^ h n = 2 ^ (h n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hhn_ge1]
      have h1 : 1 ≤ 2 ^ (h n - 1) := Nat.one_le_two_pow; omega
    have hgn_pos : (0 : ℝ) < (g n : ℝ) := by
      have h1 : 1 ≤ g n := (Nat.one_le_two_pow : 1 ≤ 2 ^ (h n - 1)).trans hpow2_le_gn; positivity
    rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hgn_pos] at hn
    have hpow_k_lt : (2 : ℝ)⁻¹ ^ k * (g n : ℝ) < f (Computability.prefixWord z n) := by
      have h1 := mul_lt_mul_of_pos_right hk hgn_pos; linarith
    have hlog_fn : -((k : ℝ)) + Real.logb 2 (g n : ℝ) ≤
        Real.logb 2 (f (Computability.prefixWord z n)) := by
      have hle := logb2_le (by positivity : 0 < (2 : ℝ)⁻¹ ^ k * (g n : ℝ)) hpow_k_lt.le
      rwa [Real.logb_mul (by positivity) hgn_pos.ne', inv_pow, Real.logb_inv, logb2_pow] at hle
    have hgn_ge_half_pow : (2 : ℝ) ^ ((h n : ℝ) - 1) ≤ (g n : ℝ) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hhn_ge1, Real.rpow_natCast]
      exact_mod_cast hpow2_le_gn
    have hlog_gn : (h n : ℝ) - 1 ≤ Real.logb 2 (g n : ℝ) := by
      have hle := logb2_le (by positivity : 0 < (2 : ℝ) ^ ((h n : ℝ) - 1)) hgn_ge_half_pow
      rwa [Real.logb_rpow zero_lt_two one_lt_two.ne'] at hle
    have hred_eq : ((Computability.prefixWord z n).length : ℝ) +
          Real.logb 2 (p (Computability.prefixWord z n)) =
        Real.logb 2 (f (Computability.prefixWord z n)) - Real.logb 2 (f []) := by
      dsimp [p]; rw [Real.logb_mul (by positivity) (div_pos (hf_pos _) hfnil).ne',
        inv_pow, Real.logb_inv, logb2_pow, Real.logb_div (hf_pos _).ne' hfnil.ne']; ring
    have hB0' : (B0 : ℝ) ≤ (h n : ℝ) := by exact_mod_cast (le_max_right 1 B0).trans hhn_ge
    rw [wordRedundancyEReal_eq_coe_of_pos (hp_pos _)]
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hhn_pos).mpr (by linarith))
  exact (EReal.coe_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
    (le_limsup_of_frequently_le hfreq_half)

/-- **Corollary of Theorem 10 (Martingale Equivalence for Predictability)** (`main.tex:1414-1436`):
an infinite binary sequence `z : ℕ → Bool` is predictable iff there exist a recursive binary
martingale `f : List Bool → ℝ` and a growth function `g : ℕ → ℕ` such that
`0 < limsup_{n → ∞} f(z(n)) / g(n)`. -/
theorem isPredictable_iff_exists_recursive_binaryMartingale (z : ℕ → Bool) :
    IsPredictable z ↔
      ∃ (f : List Bool → ℝ) (g : ℕ → ℕ),
        IsBinaryMartingale f ∧ IsRecursiveRealFn f ∧ IsGrowthFunction g ∧
        (0 : EReal) < limsup (fun n : ℕ ↦
          (((f (Computability.prefixWord z n) / (g n : ℝ)) : ℝ) : EReal)) atTop :=
  ⟨exists_recursive_binaryMartingale_of_isPredictable z,
    isPredictable_of_exists_recursive_binaryMartingale z⟩

/-- **Corollary of Theorem 10 (Martingale Characterization of Schnorr Randomness)**
(`main.tex:1414-1436`): an infinite binary sequence `z : ℕ → Bool` is Schnorr random iff no
recursive binary martingale succeeds on `z` at any growth rate `g`. -/
theorem isSchnorrRandom_iff_not_exists_recursive_binaryMartingale (z : ℕ → Bool) :
    IsSchnorrRandom z ↔
      ¬ ∃ (f : List Bool → ℝ) (g : ℕ → ℕ),
        IsBinaryMartingale f ∧ IsRecursiveRealFn f ∧ IsGrowthFunction g ∧
        (0 : EReal) < limsup (fun n : ℕ ↦
          (((f (Computability.prefixWord z n) / (g n : ℝ)) : ℝ) : EReal)) atTop := by
  rw [isSchnorrRandom_iff_not_isPredictable, isPredictable_iff_exists_recursive_binaryMartingale]

end Papers.arxiv_2401_13066
