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

public import Papers.arxiv_2401_13066.EndlessProcesses

import PaperLib.Computability.AlgorithmicRandomness.Basic
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2401_13066.DyadicBranchPartition

/-!
# Section 5 (Part IIIb): Constructive Binary-Computable Processes and Corollaries 1–2

Formalizes Theorem 13 (Willis / Zvonkin–Levin), Corollaries 1 and 2, and a joint-hypothesis
non-vacuity witness from Lenhart K. Schubert, *Predictability and Randomness*
(`arXiv:2401.13066v1`, `main.tex:1769-1905`):

- **Theorem 13** (`isBinaryComputableDist_iff_exists_isEndlessProcess`): `p` is a
  binary-computable sequential distribution iff `p = solomonoffPredictor f` for some endless
  process `f`.
- **Corollary 1** (`isBinaryComputableDist_iff_exists_endless_recursiveProcess`,
  `isBinaryComputableDist_iff_exists_endless_totalComputableProcess`): `f` may additionally be
  taken total (`∀ x, (f x).Dom`, i.e., a total computable endless process).
- **Corollary 2**
  (`isBinaryComputableDist_iff_exists_endless_recursiveProcess_unique_reducedEncoding`):
  `p` is a binary-computable distribution iff there is a total-domain endless process `f` with
  `p = solomonoffPredictor f` such that `p(y) = ∑' n, [∃! x, |x| = n ∧ f(x) ↦>> y] * 2 ^ (-n)`.
- **Non-Vacuity** (`binaryComputableDist_endlessProcess_nonvacuity`).
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology
open scoped ENNReal

/-! ### Part 3: Recursive Dyadic Code Tree and Total Computable Process -/

private def dyadicCodeTreeStep (q : List Bool → ℚ) (acc : List (List Bool) × List Bool)
    (b : Bool) : List (List Bool) × List Bool :=
  let pair := dyadicBranchPartition acc.1 (q (acc.2 ++ [false])) (q (acc.2 ++ [true]))
  (if b = false then pair.1 else pair.2, acc.2 ++ [b])

private def dyadicCodeTree (q : List Bool → ℚ) (y : List Bool) : List (List Bool) :=
  (y.foldl (dyadicCodeTreeStep q) ([[]], [])).1

private lemma dyadicCodeTree_nil (q : List Bool → ℚ) : dyadicCodeTree q [] = [[]] := rfl

private lemma dyadicCodeTree_foldl_snd (q : List Bool → ℚ) (y accy : List Bool)
    (accS : List (List Bool)) :
    (y.foldl (dyadicCodeTreeStep q) (accS, accy)).2 = accy ++ y := by
  induction y generalizing accS accy with
  | nil => simp
  | cons b t ih => simp only [List.foldl_cons, dyadicCodeTreeStep]; rw [ih, List.append_assoc]; rfl

private lemma dyadicCodeTree_append_singleton (q : List Bool → ℚ) (y : List Bool) (b : Bool) :
    dyadicCodeTree q (y ++ [b]) =
      let pair := dyadicBranchPartition (dyadicCodeTree q y) (q (y ++ [false])) (q (y ++ [true]))
      if b = false then pair.1 else pair.2 := by
  simp only [dyadicCodeTree, List.foldl_append, List.foldl_cons, List.foldl_nil,
    dyadicCodeTreeStep, dyadicCodeTree_foldl_snd, List.nil_append]

private lemma computable_dyadicCodeTree {q : List Bool → ℚ} (hq : Computable q) :
    Computable (dyadicCodeTree q) := by
  have hstep : Computable₂ fun (_ : List Bool) (p : (List (List Bool) × List Bool) × Bool) ↦
      dyadicCodeTreeStep q p.1 p.2 := by
    refine Computable₂.mk ?_
    let Arg := List Bool × ((List (List Bool) × List Bool) × Bool)
    have haccS : Computable fun a : Arg ↦ a.2.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.snd)
    have haccy : Computable fun a : Arg ↦ a.2.1.2 :=
      Computable.snd.comp (Computable.fst.comp Computable.snd)
    have hb : Computable fun a : Arg ↦ a.2.2 := Computable.snd.comp Computable.snd
    have hpair : Computable fun a : Arg ↦
        dyadicBranchPartition a.2.1.1 (q (a.2.1.2 ++ [false])) (q (a.2.1.2 ++ [true])) :=
      computable_dyadicBranchPartition.comp (haccS.pair
        ((hq.comp (Primrec.list_append.to_comp.comp haccy (Computable.const [false]))).pair
         (hq.comp (Primrec.list_append.to_comp.comp haccy (Computable.const [true])))))
    have hcond : Computable fun a : Arg ↦
        if a.2.2 = false then
          (dyadicBranchPartition a.2.1.1 (q (a.2.1.2 ++ [false])) (q (a.2.1.2 ++ [true]))).1
        else
          (dyadicBranchPartition a.2.1.1 (q (a.2.1.2 ++ [false])) (q (a.2.1.2 ++ [true]))).2 :=
      (Computable.cond (Primrec.not.to_comp.comp hb)
        (Computable.fst.comp hpair) (Computable.snd.comp hpair)).of_eq fun a ↦ by
        cases a.2.2 <;> simp
    exact (hcond.pair (Primrec.list_append.to_comp.comp haccy
      (Primrec.list_cons.to_comp.comp hb (Computable.const [])))).of_eq fun _ ↦ rfl
  exact (Computable.fst.comp
    (computable_list_foldl Computable.id (Computable.const ([[]], [])) hstep)).of_eq fun _ ↦ rfl

private lemma dyadicCodeTree_spec {q : List Bool → ℚ}
    (hq_nn : ∀ y, 0 ≤ q y) (hq_dy : ∀ y, IsDyadicRat (q y))
    (hq_nil : q [] = 1) (hq_add : ∀ y, q y = q (y ++ [false]) + q (y ++ [true]))
    (n : ℕ) :
    (∀ y, y.length = n →
      ((dyadicCodeTree q y).map List.length).Nodup ∧
      InformationTheory.IsPrefixFree {w | w ∈ dyadicCodeTree q y} ∧
      kraftSum (dyadicCodeTree q y) = q y) ∧
    (∀ y₁ y₂, y₁.length = n → y₂.length = n → y₁ ≠ y₂ →
      ∀ w₁ ∈ dyadicCodeTree q y₁, ∀ w₂ ∈ dyadicCodeTree q y₂,
        ¬ w₁ <+: w₂ ∧ ¬ w₂ <+: w₁) ∧
    (⋃ y ∈ Computability.wordsOfLength n, ⋃ w ∈ dyadicCodeTree q y, PiNat.wordCylinder w) =
      Set.univ := by
  induction n with
  | zero =>
    refine ⟨fun y hy ↦ ?_, fun y₁ y₂ h1 h2 hne ↦ ?_, ?_⟩
    · obtain rfl : y = [] := List.length_eq_zero_iff.mp hy
      simp [dyadicCodeTree_nil, InformationTheory.isPrefixFree_singleton, kraftSum_cons,
        kraftSum_nil, hq_nil]
    · obtain rfl : y₁ = [] := List.length_eq_zero_iff.mp h1
      obtain rfl : y₂ = [] := List.length_eq_zero_iff.mp h2
      exact absurd rfl hne
    · simp [Computability.wordsOfLength_zero, dyadicCodeTree_nil]
  | succ n ih =>
    rcases ih with ⟨ih_self, ih_cross, ih_cov⟩
    have hsplit {y : List Bool} (hy : y.length = n) :=
      dyadicBranchPartition_spec (ih_self y hy).1 (ih_self y hy).2.1 (hq_nn (y ++ [false]))
        (hq_nn (y ++ [true])) (hq_dy (y ++ [false])) (hq_dy (y ++ [true]))
        ((ih_self y hy).2.2.trans (hq_add y))
    refine ⟨fun y hy ↦ ?_, fun y₁ y₂ h1 h2 hne w₁ hw₁ w₂ hw₂ ↦ ?_, ?_⟩
    · have hy_ne : y ≠ [] := fun h0 ↦ by simp [h0] at hy
      obtain ⟨p, b, rfl⟩ : ∃ p b, y = p ++ [b] :=
        ⟨y.dropLast, y.getLast hy_ne, (List.dropLast_append_getLast hy_ne).symm⟩
      have hp_len : p.length = n := by simp at hy; omega
      rw [dyadicCodeTree_append_singleton]; have hs := hsplit hp_len; cases b
      · exact ⟨hs.1, fun u hu v hv ↦
          hs.2.2.2.1 u (List.mem_append_left _ hu) v (List.mem_append_left _ hv), hs.2.2.2.2.2.2.1⟩
      · exact ⟨hs.2.1, fun u hu v hv ↦
          hs.2.2.2.1 u (List.mem_append_right _ hu) v (List.mem_append_right _ hv),
            hs.2.2.2.2.2.2.2⟩
    · have hy1_ne : y₁ ≠ [] := fun h0 ↦ by simp [h0] at h1
      have hy2_ne : y₂ ≠ [] := fun h0 ↦ by simp [h0] at h2
      obtain ⟨p₁, b₁, rfl⟩ : ∃ p b, y₁ = p ++ [b] :=
        ⟨y₁.dropLast, y₁.getLast hy1_ne, (List.dropLast_append_getLast hy1_ne).symm⟩
      obtain ⟨p₂, b₂, rfl⟩ : ∃ p b, y₂ = p ++ [b] :=
        ⟨y₂.dropLast, y₂.getLast hy2_ne, (List.dropLast_append_getLast hy2_ne).symm⟩
      have hp1_len : p₁.length = n := by simp at h1; omega
      have hp2_len : p₂.length = n := by simp at h2; omega
      rw [dyadicCodeTree_append_singleton] at hw₁ hw₂
      have hmem_pair : ∀ (p : List Bool) (c : Bool) (w : List Bool),
          w ∈ (if c = false then
            (dyadicBranchPartition (dyadicCodeTree q p) (q (p ++ [false])) (q (p ++ [true]))).1
            else
            (dyadicBranchPartition (dyadicCodeTree q p) (q (p ++ [false])) (q (p ++ [true]))).2) →
            w ∈ (dyadicBranchPartition (dyadicCodeTree q p) (q (p ++ [false]))
              (q (p ++ [true]))).1 ++
              (dyadicBranchPartition (dyadicCodeTree q p) (q (p ++ [false]))
                (q (p ++ [true]))).2 := by
        intro p c w hw; cases c
        · simp only [↓reduceIte] at hw; exact List.mem_append_left _ hw
        · simp only [Bool.true_eq_false, ↓reduceIte] at hw; exact List.mem_append_right _ hw
      by_cases hp : p₁ = p₂
      · subst hp; have hb : b₁ ≠ b₂ := fun hbeq ↦ hne (by rw [hbeq])
        have hs := hsplit hp1_len
        have hne_w : w₁ ≠ w₂ := by
          intro heq; subst heq; cases b₁ <;> cases b₂
          · exact hb rfl
          · exact (List.nodup_append.mp hs.2.2.1).2.2 w₁ hw₁ w₁ hw₂ rfl
          · exact (List.nodup_append.mp hs.2.2.1).2.2 w₁ hw₂ w₁ hw₁ rfl
          · exact hb rfl
        exact ⟨fun h ↦ hne_w (hs.2.2.2.1 w₁ (hmem_pair p₁ b₁ w₁ hw₁) w₂ (hmem_pair p₁ b₂ w₂ hw₂) h),
          fun h ↦ hne_w.symm (hs.2.2.2.1 w₂ (hmem_pair p₁ b₂ w₂ hw₂) w₁ (hmem_pair p₁ b₁ w₁ hw₁) h)⟩
      · obtain ⟨u₁, hu₁, huw₁⟩ := (hsplit hp1_len).2.2.2.2.2.1 w₁ (hmem_pair p₁ b₁ w₁ hw₁)
        obtain ⟨u₂, hu₂, huw₂⟩ := (hsplit hp2_len).2.2.2.2.2.1 w₂ (hmem_pair p₂ b₂ w₂ hw₂)
        have hcross := ih_cross p₁ p₂ hp1_len hp2_len hp u₁ hu₁ u₂ hu₂
        constructor
        · intro h12; rcases List.prefix_or_prefix_of_prefix (huw₁.trans h12) huw₂ with h | h
          exacts [hcross.1 h, hcross.2 h]
        · intro h21; rcases List.prefix_or_prefix_of_prefix huw₁ (huw₂.trans h21) with h | h
          exacts [hcross.1 h, hcross.2 h]
    · apply Set.eq_univ_iff_forall.mpr fun z ↦ ?_
      rcases Set.mem_iUnion₂.mp (ih_cov ▸ Set.mem_univ z) with ⟨p, hp, hz_u⟩
      rcases Set.mem_iUnion₂.mp hz_u with ⟨u, hu, hzu⟩
      have hp_len : p.length = n := Computability.mem_wordsOfLength.mp hp
      have hs := hsplit hp_len
      have hz_sp : z ∈ ⋃ w ∈ (dyadicBranchPartition (dyadicCodeTree q p)
          (q (p ++ [false])) (q (p ++ [true]))).1 ++
          (dyadicBranchPartition (dyadicCodeTree q p)
          (q (p ++ [false])) (q (p ++ [true]))).2, PiNat.wordCylinder w := by
        rw [hs.2.2.2.2.1]; exact Set.mem_iUnion₂.mpr ⟨u, hu, hzu⟩
      rcases Set.mem_iUnion₂.mp hz_sp with ⟨w, hw, hzw⟩
      rcases List.mem_append.mp hw with hw0 | hw1
      · refine Set.mem_iUnion₂.mpr ⟨p ++ [false],
          Computability.mem_wordsOfLength.mpr (by simp [hp_len]),
          Set.mem_iUnion₂.mpr ⟨w, ?_, hzw⟩⟩
        rw [dyadicCodeTree_append_singleton]; simpa using hw0
      · refine Set.mem_iUnion₂.mpr ⟨p ++ [true],
          Computability.mem_wordsOfLength.mpr (by simp [hp_len]),
          Set.mem_iUnion₂.mpr ⟨w, ?_, hzw⟩⟩
        rw [dyadicCodeTree_append_singleton]; simpa using hw1

private lemma dyadicCodeTree_anc {q : List Bool → ℚ}
    (hq_nn : ∀ y, 0 ≤ q y) (hq_dy : ∀ y, IsDyadicRat (q y))
    (hq_nil : q [] = 1) (hq_add : ∀ y, q y = q (y ++ [false]) + q (y ++ [true]))
    {y₁ y₂ : List Bool} (hy : y₁ <+: y₂) :
    ∀ w₂ ∈ dyadicCodeTree q y₂, ∃ w₁ ∈ dyadicCodeTree q y₁, w₁ <+: w₂ := by
  obtain ⟨t, rfl⟩ := hy
  induction t using List.reverseRecOn with
  | nil => intro w₂ hw₂; exact ⟨w₂, by simpa using hw₂, List.prefix_refl _⟩
  | append_singleton t b ih =>
    intro w₂ hw₂
    rw [← List.append_assoc, dyadicCodeTree_append_singleton] at hw₂
    have hspec := dyadicCodeTree_spec hq_nn hq_dy hq_nil hq_add (y₁ ++ t).length
    have hs := dyadicBranchPartition_spec (hspec.1 _ rfl).1 (hspec.1 _ rfl).2.1
      (hq_nn _) (hq_nn _) (hq_dy _) (hq_dy _) ((hspec.1 _ rfl).2.2.trans (hq_add _))
    have hw2_par : w₂ ∈ (dyadicBranchPartition (dyadicCodeTree q (y₁ ++ t))
        (q (y₁ ++ t ++ [false])) (q (y₁ ++ t ++ [true]))).1 ++
        (dyadicBranchPartition (dyadicCodeTree q (y₁ ++ t))
        (q (y₁ ++ t ++ [false])) (q (y₁ ++ t ++ [true]))).2 := by
      cases b
      · simp only [↓reduceIte] at hw₂
        exact List.mem_append_left _ (by simpa only [List.append_assoc] using hw₂)
      · simp only [Bool.true_eq_false, ↓reduceIte] at hw₂
        exact List.mem_append_right _ (by simpa only [List.append_assoc] using hw₂)
    obtain ⟨v, hv, hvw₂⟩ := hs.2.2.2.2.2.1 w₂ hw2_par
    obtain ⟨w₁, hw₁, hw₁v⟩ := ih v hv
    exact ⟨w₁, hw₁, hw₁v.trans hvw₂⟩

private lemma dyadicCodeTree_comparable_of_prefix {q : List Bool → ℚ}
    (hq_nn : ∀ y, 0 ≤ q y) (hq_dy : ∀ y, IsDyadicRat (q y))
    (hq_nil : q [] = 1) (hq_add : ∀ y, q y = q (y ++ [false]) + q (y ++ [true]))
    {y₁ y₂ w₁ w₂ : List Bool} (hw₁ : w₁ ∈ dyadicCodeTree q y₁) (hw₂ : w₂ ∈ dyadicCodeTree q y₂)
    (hpref : w₁ <+: w₂) : y₁ <+: y₂ ∨ y₂ <+: y₁ := by
  rcases le_total y₁.length y₂.length with h | h
  · obtain ⟨u₁, hu₁, hu₁w₂⟩ := dyadicCodeTree_anc hq_nn hq_dy hq_nil hq_add
      (List.take_prefix y₁.length y₂) w₂ hw₂
    by_cases hy : y₁ = y₂.take y₁.length
    · left; rw [hy]; exact List.take_prefix _ _
    · exfalso
      have hspec := dyadicCodeTree_spec hq_nn hq_dy hq_nil hq_add y₁.length
      have hcross := hspec.2.1 y₁ (y₂.take y₁.length) rfl (by simp [h]) hy w₁ hw₁ u₁ hu₁
      rcases List.prefix_or_prefix_of_prefix hpref hu₁w₂ with h' | h'
      exacts [hcross.1 h', hcross.2 h']
  · obtain ⟨u₂, hu₂, hu₂w₁⟩ := dyadicCodeTree_anc hq_nn hq_dy hq_nil hq_add
      (List.take_prefix y₂.length y₁) w₁ hw₁
    by_cases hy : y₁.take y₂.length = y₂
    · right; rw [← hy]; exact List.take_prefix _ _
    · exfalso
      have hspec := dyadicCodeTree_spec hq_nn hq_dy hq_nil hq_add y₂.length
      have hcross := hspec.2.1 (y₁.take y₂.length) y₂ (by simp [h]) rfl hy u₂ hu₂ w₂ hw₂
      exact hcross.1 (hu₂w₁.trans hpref)

private lemma dyadicCodeTree_cov_word {q : List Bool → ℚ}
    (hq_nn : ∀ y, 0 ≤ q y) (hq_dy : ∀ y, IsDyadicRat (q y))
    (hq_nil : q [] = 1) (hq_add : ∀ y, q y = q (y ++ [false]) + q (y ++ [true]))
    (n : ℕ) (z : ℕ → Bool) :
    ∃ y : List Bool, y.length = n ∧ ∃ w ∈ dyadicCodeTree q y, z ∈ PiNat.wordCylinder w := by
  have hz : z ∈ ⋃ y ∈ Computability.wordsOfLength n,
      ⋃ w ∈ dyadicCodeTree q y, PiNat.wordCylinder w := by
    rw [(dyadicCodeTree_spec hq_nn hq_dy hq_nil hq_add n).2.2]; exact Set.mem_univ z
  rcases Set.mem_iUnion₂.mp hz with ⟨y, hy, hz_w⟩
  rcases Set.mem_iUnion₂.mp hz_w with ⟨w, hw, hzw⟩
  exact ⟨y, Computability.mem_wordsOfLength.mp hy, w, hw, hzw⟩

private def hasPrefixIn (q : List Bool → ℚ) (x y : List Bool) : Bool :=
  (dyadicCodeTree q y).any fun w ↦ decide (w <+: x)
private def pickLonger (b z : List Bool) : List Bool :=
  if b.length ≤ z.length then z else b
private def dyadicTotalProcess (q : List Bool → ℚ) (x : List Bool) : List Bool :=
  (((List.range (x.length + 1)).flatMap Computability.wordsOfLength).filter
    (hasPrefixIn q x)).foldl pickLonger []

private lemma hasPrefixIn_def (q : List Bool → ℚ) (x y : List Bool) :
    hasPrefixIn q x y = (dyadicCodeTree q y).any fun w ↦ decide (w <+: x) := rfl
private lemma pickLonger_def (b z : List Bool) :
    pickLonger b z = if b.length ≤ z.length then z else b := rfl
private lemma dyadicTotalProcess_def (q : List Bool → ℚ) (x : List Bool) :
    dyadicTotalProcess q x =
      (((List.range (x.length + 1)).flatMap Computability.wordsOfLength).filter
        (hasPrefixIn q x)).foldl pickLonger [] := rfl
attribute [local irreducible] hasPrefixIn pickLonger dyadicTotalProcess

private lemma computable_hasPrefixIn {q : List Bool → ℚ} (hq : Computable q) :
    Computable₂ (hasPrefixIn q) := by
  refine Computable₂.mk ?_
  have hp_prefix : PrimrecRel fun a b : List Bool ↦ a <+: b :=
    ((Primrec.eq.comp Primrec.fst (Primrec.list_take.comp
      (Primrec.list_length.comp Primrec.fst) Primrec.snd)).of_eq
      fun _ ↦ List.prefix_iff_eq_take.symm).primrecRel
  have hstep : Computable₂ fun (xy : List Bool × List Bool) (accw : Bool × List Bool) ↦
      accw.1 || decide (accw.2 <+: xy.1) :=
    Computable₂.mk <| Primrec.or.to_comp.comp (Computable.fst.comp Computable.snd)
      (hp_prefix.decide.to_comp.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.fst))
  exact (computable_list_foldl ((computable_dyadicCodeTree hq).comp Computable.snd)
    (Computable.const false) hstep).of_eq fun xy ↦ by
      rw [hasPrefixIn_def]
      suffices ∀ acc : Bool, (dyadicCodeTree q xy.2).foldl
          (fun acc w ↦ acc || decide (w <+: xy.1)) acc =
          (acc || (dyadicCodeTree q xy.2).any fun w ↦ decide (w <+: xy.1)) by
        simpa using this false
      induction dyadicCodeTree q xy.2 with
      | nil => intro acc; simp
      | cons w t ih => intro acc; simp [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

private lemma computable_pickLonger : Computable₂ pickLonger := by
  refine Computable₂.mk ?_
  have hle : Computable fun p : List Bool × List Bool ↦ decide (p.1.length ≤ p.2.length) :=
    Primrec.nat_le.decide.to_comp.comp (Primrec.list_length.to_comp.comp Computable.fst)
      (Primrec.list_length.to_comp.comp Computable.snd)
  exact (Computable.cond hle Computable.snd Computable.fst).of_eq fun p ↦ by
    rw [pickLonger_def]; simp [Bool.cond_eq_ite]

private lemma computable_dyadicTotalProcess {q : List Bool → ℚ} (hq : Computable q) :
    Computable (dyadicTotalProcess q) := by
  have hwords : Computable₂ fun (_ : List Bool) (n : ℕ) ↦ Computability.wordsOfLength n :=
    Computable₂.mk <| Computability.primrec_wordsOfLength.to_comp.comp Computable.snd
  have hcands0 : Computable fun x : List Bool ↦
      (List.range (x.length + 1)).flatMap Computability.wordsOfLength :=
    computable_list_flatMap
      (Primrec.list_range.to_comp.comp (Computable.succ.comp Primrec.list_length.to_comp)) hwords
  have hcands : Computable fun x : List Bool ↦
      ((List.range (x.length + 1)).flatMap Computability.wordsOfLength).filter (hasPrefixIn q x) :=
    computable_list_filter hcands0 (computable_hasPrefixIn hq)
  have hstep : Computable₂ fun (_ : List Bool) (accb : List Bool × List Bool) ↦
      pickLonger accb.1 accb.2 :=
    Computable₂.mk <| computable_pickLonger.comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  exact (computable_list_foldl hcands (Computable.const ([] : List Bool)) hstep).of_eq fun x ↦
    (dyadicTotalProcess_def q x).symm

private lemma foldl_pickLonger_spec {P : List Bool → Prop} {L : List (List Bool)}
    {init : List Bool} (hinit : P init) (hL : ∀ z ∈ L, P z) :
    P (L.foldl pickLonger init) ∧ init.length ≤ (L.foldl pickLonger init).length ∧
      ∀ z ∈ L, z.length ≤ (L.foldl pickLonger init).length := by
  induction L generalizing init with
  | nil => exact ⟨hinit, le_rfl, by simp⟩
  | cons a t ih =>
    simp only [List.foldl_cons, pickLonger_def]
    have ha : P a := hL a List.mem_cons_self
    have ht : ∀ z ∈ t, P z := fun z hz ↦ hL z (List.mem_cons_of_mem _ hz)
    split_ifs with hle
    · obtain ⟨hp, hlen, hmax⟩ := ih ha ht
      refine ⟨hp, hle.trans hlen, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      exacts [hlen, hmax z hz]
    · obtain ⟨hp, hlen, hmax⟩ := ih hinit ht
      refine ⟨hp, hlen, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      exacts [(Nat.lt_of_not_ge hle).le.trans hlen, hmax z hz]

private lemma dyadicTotalProcess_cands_props {q : List Bool → ℚ}
    (hq_nn : ∀ y, 0 ≤ q y) (hq_dy : ∀ y, IsDyadicRat (q y))
    (hq_nil : q [] = 1) (hq_add : ∀ y, q y = q (y ++ [false]) + q (y ++ [true]))
    (x : List Bool) :
    let cands := ((List.range (x.length + 1)).flatMap Computability.wordsOfLength).filter
      (hasPrefixIn q x)
    [] ∈ cands ∧
      (∀ y ∈ cands, y.length ≤ x.length ∧ ∃ w ∈ dyadicCodeTree q y, w <+: x) ∧
      (∀ y, y.length ≤ x.length → (∃ w ∈ dyadicCodeTree q y, w <+: x) → y ∈ cands) ∧
      (∀ y₁ ∈ cands, ∀ y₂ ∈ cands, y₁ <+: y₂ ∨ y₂ <+: y₁) := by
  intro cands
  have hmem_iff (y : List Bool) :
      y ∈ cands ↔ y.length ≤ x.length ∧ ∃ w ∈ dyadicCodeTree q y, w <+: x := by
    simp only [cands, hasPrefixIn_def, List.mem_filter, List.mem_flatMap, List.mem_range,
      Computability.mem_wordsOfLength, List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨_, _, rfl⟩, hw⟩ ↦ ⟨by omega, hw⟩, fun ⟨hle, hw⟩ ↦ ⟨⟨y.length, by omega, rfl⟩, hw⟩⟩
  refine ⟨(hmem_iff []).mpr ⟨Nat.zero_le _, [], by simp [dyadicCodeTree_nil], List.nil_prefix⟩,
    fun y hy ↦ (hmem_iff y).mp hy, fun y hy hw ↦ (hmem_iff y).mpr ⟨hy, hw⟩, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  obtain ⟨_, w₁, hw₁, hw₁x⟩ := (hmem_iff y₁).mp hy₁
  obtain ⟨_, w₂, hw₂, hw₂x⟩ := (hmem_iff y₂).mp hy₂
  rcases List.prefix_or_prefix_of_prefix hw₁x hw₂x with h | h
  exacts [dyadicCodeTree_comparable_of_prefix hq_nn hq_dy hq_nil hq_add hw₁ hw₂ h,
    (dyadicCodeTree_comparable_of_prefix hq_nn hq_dy hq_nil hq_add hw₂ hw₁ h).symm]

private lemma dyadicTotalProcess_mem_iff_prefix {q : List Bool → ℚ}
    (hq_nn : ∀ y, 0 ≤ q y) (hq_dy : ∀ y, IsDyadicRat (q y))
    (hq_nil : q [] = 1) (hq_add : ∀ y, q y = q (y ++ [false]) + q (y ++ [true]))
    {x y : List Bool} (hy : y.length ≤ x.length) :
    y <+: dyadicTotalProcess q x ↔ ∃ w ∈ dyadicCodeTree q y, w <+: x := by
  let cands := ((List.range (x.length + 1)).flatMap Computability.wordsOfLength).filter
    (hasPrefixIn q x)
  obtain ⟨hnil, hmem, hmk, hcomp⟩ := dyadicTotalProcess_cands_props hq_nn hq_dy hq_nil hq_add x
  obtain ⟨hres_mem, _, hres_max⟩ := foldl_pickLonger_spec hnil fun _ h ↦ h
  have hres_eq : dyadicTotalProcess q x = cands.foldl pickLonger [] := dyadicTotalProcess_def q x
  constructor
  · intro hyf
    obtain ⟨_, w, hw, hwx⟩ := hmem _ hres_mem
    obtain ⟨w', hw', hw'w⟩ := dyadicCodeTree_anc hq_nn hq_dy hq_nil hq_add (hres_eq ▸ hyf) w hw
    exact ⟨w', hw', hw'w.trans hwx⟩
  · intro hwx
    have hy_mem : y ∈ cands := hmk y hy hwx
    have hle_res : y.length ≤ (dyadicTotalProcess q x).length := hres_eq ▸ hres_max y hy_mem
    rcases hcomp y hy_mem (dyadicTotalProcess q x) (hres_eq ▸ hres_mem) with h1 | h2
    · exact h1
    · exact eq_of_prefix_len h2 (le_antisymm h2.length_le hle_res) ▸ List.prefix_refl _

private lemma dyadicTotalProcess_length_eq {q : List Bool → ℚ}
    (hq_nn : ∀ y, 0 ≤ q y) (hq_dy : ∀ y, IsDyadicRat (q y))
    (hq_nil : q [] = 1) (hq_add : ∀ y, q y = q (y ++ [false]) + q (y ++ [true]))
    (x : List Bool) :
    (dyadicTotalProcess q x).length ≤ x.length := by
  obtain ⟨hnil, hmem, _, _⟩ := dyadicTotalProcess_cands_props hq_nn hq_dy hq_nil hq_add x
  rw [dyadicTotalProcess_def]
  exact (hmem _ (foldl_pickLonger_spec hnil fun _ h ↦ h).1).1

private lemma dyadicTotalProcess_isEndless {q : List Bool → ℚ} (hq_comp : Computable q)
    (hq_nn : ∀ y, 0 ≤ q y) (hq_dy : ∀ y, IsDyadicRat (q y)) (hq_nil : q [] = 1)
    (hq_add : ∀ y, q y = q (y ++ [false]) + q (y ++ [true])) :
    IsEndlessProcess (fun x ↦ Part.some (dyadicTotalProcess q x)) := by
  have hproc : IsProcess (fun x ↦ Part.some (dyadicTotalProcess q x)) := by
    refine isProcess_iff.mpr ⟨(computable_dyadicTotalProcess hq_comp).partrec,
      fun x t u v hu hv ↦ ?_⟩
    simp only [Part.mem_some_iff] at hu hv; subst hu hv
    have hlen : (dyadicTotalProcess q x).length ≤ (x ++ t).length :=
      (dyadicTotalProcess_length_eq hq_nn hq_dy hq_nil hq_add x).trans (by simp)
    rw [dyadicTotalProcess_mem_iff_prefix hq_nn hq_dy hq_nil hq_add hlen]
    have hself : dyadicTotalProcess q x <+: dyadicTotalProcess q x := List.prefix_refl _
    rw [dyadicTotalProcess_mem_iff_prefix hq_nn hq_dy hq_nil hq_add
      (dyadicTotalProcess_length_eq hq_nn hq_dy hq_nil hq_add x)] at hself
    obtain ⟨w, hw, hwx⟩ := hself
    exact ⟨w, hw, hwx.trans (List.prefix_append x t)⟩
  refine isEndlessProcess_iff.mpr ⟨hproc, fun z ↦ ?_⟩
  have hex_len : ∀ n : ℕ,
      ∃ k : ℕ, n ≤ (dyadicTotalProcess q (Computability.prefixWord z k)).length := by
    intro n
    obtain ⟨y, hy_len, w, hw, hzw⟩ := dyadicCodeTree_cov_word hq_nn hq_dy hq_nil hq_add n z
    let k := max n w.length
    have hwx : w <+: Computability.prefixWord z k :=
      (Computability.mem_wordCylinder_iff_isPrefix (le_max_right n w.length)).mp hzw
    have hyk : y.length ≤ (Computability.prefixWord z k).length := by
      rw [(Computability.prefixWord_eq_iff.mp rfl).1, hy_len]; exact le_max_left _ _
    exact ⟨k, hy_len ▸ ((dyadicTotalProcess_mem_iff_prefix hq_nn hq_dy hq_nil hq_add hyk).mpr
      ⟨w, hw, hwx⟩).length_le⟩
  by_contra hfin
  have hfin' : Set.Finite
      {u : List Bool | ∃ n : ℕ, u = dyadicTotalProcess q (Computability.prefixWord z n)} := by
    simpa [Part.mem_some_iff] using hfin
  obtain ⟨k, hk⟩ := hex_len (hfin'.toFinset.sup List.length + 1)
  have hle := Finset.le_sup (f := List.length) (hfin'.mem_toFinset.mpr ⟨k, rfl⟩)
  omega

private lemma wordCylinder_biUnion_eq_univ_of_sum_eq_one {S : Finset (List Bool)}
    (hSpf : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (hSsum : (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1) :
    (⋃ s ∈ S, PiNat.wordCylinder s) = Set.univ := by
  by_contra hne
  have hopen : IsOpen (Set.univ \ ⋃ s ∈ S, PiNat.wordCylinder s) :=
    isOpen_univ.sdiff (isClosed_biUnion_finset fun s _ ↦ PiNat.isClosed_wordCylinder s)
  have hne' : (Set.univ \ ⋃ s ∈ S, PiNat.wordCylinder s).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hne (Set.eq_univ_iff_forall.mpr fun w ↦ by
      by_contra hnw; have : w ∈ Set.univ \ ⋃ s ∈ S, PiNat.wordCylinder s := ⟨Set.mem_univ _, hnw⟩
      rw [h0] at this; exact this)
  obtain ⟨w₀, hw₀⟩ := hne'
  obtain ⟨n₀, hn₀⟩ := Computability.exists_prefixWord_wordCylinder_subset hopen hw₀
  have hpos : 0 < Computability.fairCoinMeasure (Set.univ \ ⋃ s ∈ S, PiNat.wordCylinder s) := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hn₀)
    rw [Computability.fairCoinMeasure_wordCylinder]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
  have hmeas : Computability.fairCoinMeasure
      (⋃ s ∈ (S : Set (List Bool)), PiNat.wordCylinder s) = 1 := by
    rw [Computability.fairCoinMeasure_biUnion_of_isPrefixFree hSpf,
      Finset.tsum_subtype' S fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length]
    have hsum_enn : ∑ s ∈ S, (2 : ℝ≥0∞)⁻¹ ^ s.length =
        ENNReal.ofReal (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]; simp
    rw [hsum_enn, hSsum, ENNReal.ofReal_one]
  have hmeas' : Computability.fairCoinMeasure (⋃ s ∈ S, PiNat.wordCylinder s) = 1 := by
    simpa using hmeas
  have hzero : Computability.fairCoinMeasure (Set.univ \ ⋃ s ∈ S, PiNat.wordCylinder s) = 0 := by
    rw [show Set.univ \ (⋃ s ∈ S, PiNat.wordCylinder s) =
        (⋃ s ∈ S, PiNat.wordCylinder s)ᶜ by ext; simp,
      MeasureTheory.measure_compl (Finset.measurableSet_biUnion S fun s _ ↦
        PiNat.measurableSet_wordCylinder s) (by rw [hmeas']; simp),
      Computability.fairCoinMeasure_univ, hmeas', tsub_self]
  exact hpos.ne' hzero

private lemma tsum_two_inv_pow_toReal {W : List (List Bool)} (hW : W.Nodup) :
    (∑' w : {w | w ∈ W}, (2 : ℝ≥0∞)⁻¹ ^ w.1.length).toReal = (kraftSum W : ℝ) := by
  have hset : {w | w ∈ W} = (W.toFinset : Set (List Bool)) := by ext; simp
  rw [tsum_congr_set_coe (fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length) hset,
    Finset.tsum_subtype' W.toFinset fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length,
    ENNReal.toReal_sum fun s _ ↦ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  exact kraftSum_toFinset_real hW

private lemma tsum_two_inv_pow_ne_top (W : List (List Bool)) :
    (∑' w : {w | w ∈ W}, (2 : ℝ≥0∞)⁻¹ ^ w.1.length) ≠ ⊤ := by
  have hset : {w | w ∈ W} = (W.toFinset : Set (List Bool)) := by ext; simp
  rw [tsum_congr_set_coe (fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length) hset,
    Finset.tsum_subtype' W.toFinset fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length]
  exact ENNReal.sum_ne_top.mpr fun s _ ↦ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)

private lemma dyadicTotalProcess_reducedEncoding_iff {q : List Bool → ℚ}
    (hq_nn : ∀ y, 0 ≤ q y) (hq_dy : ∀ y, IsDyadicRat (q y)) (hq_nil : q [] = 1)
    (hq_add : ∀ y, q y = q (y ++ [false]) + q (y ++ [true])) (x y : List Bool) :
    IsReducedEncoding (fun x ↦ Part.some (dyadicTotalProcess q x)) x y ↔
      x ∈ dyadicCodeTree q y := by
  let f : List Bool →. List Bool := fun x ↦ Part.some (dyadicTotalProcess q x)
  have hS_cov : ∀ {x₀ : List Bool} (S : Finset (List Bool)),
      InformationTheory.IsPrefixFree (S : Set (List Bool)) →
      (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1 →
      (∀ s ∈ S, y <+: dyadicTotalProcess q (x₀ ++ s)) →
      PiNat.wordCylinder x₀ ⊆ ⋃ w ∈ dyadicCodeTree q y, PiNat.wordCylinder w := by
    intro x₀ S hSpf hSsum hSy z hz
    have hz_tail : (fun k ↦ z (x₀.length + k)) ∈ Set.univ := Set.mem_univ _
    rw [← wordCylinder_biUnion_eq_univ_of_sum_eq_one hSpf hSsum] at hz_tail
    rcases Set.mem_iUnion₂.mp hz_tail with ⟨s, hs, hzs⟩
    have hzxs : z ∈ PiNat.wordCylinder (x₀ ++ s) := by
      rw [PiNat.mem_wordCylinder_iff] at hz hzs ⊢
      intro i hi; by_cases hix : i < x₀.length
      · rw [List.getElem_append_left hix]; exact hz i hix
      · have hge : x₀.length ≤ i := Nat.le_of_not_lt hix
        rw [List.getElem_append_right hge]
        have hlen : i - x₀.length < s.length := by rw [List.length_append] at hi; omega
        have := hzs (i - x₀.length) hlen; rwa [Nat.add_sub_cancel' hge] at this
    have hys : y <+: dyadicTotalProcess q (x₀ ++ s) := hSy s hs
    have hlen_y : y.length ≤ (x₀ ++ s).length :=
      hys.length_le.trans (dyadicTotalProcess_length_eq hq_nn hq_dy hq_nil hq_add (x₀ ++ s))
    obtain ⟨w, hw, hww'⟩ :=
      (dyadicTotalProcess_mem_iff_prefix hq_nn hq_dy hq_nil hq_add hlen_y).mp hys
    exact Set.mem_iUnion₂.mpr ⟨w, hw, hww'.wordCylinder_subset hzxs⟩
  have hcov_x (x₀ : List Bool) (hx₀ : x₀ ∈ dyadicCodeTree q y) :
      ∃ S : Finset (List Bool),
        InformationTheory.IsPrefixFree (S : Set (List Bool)) ∧
        (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1 ∧
        ∀ s ∈ S, ∃ u ∈ f (x₀ ++ s), y <+: u := by
    let k := max 0 (y.length - x₀.length)
    refine ⟨Computability.stringsOfLength k,
      InformationTheory.IsPrefixFree.of_length_eq k fun s hs ↦
        Computability.mem_stringsOfLength.mp hs, ?_, fun s hs ↦ ?_⟩
    · rw [Finset.sum_congr rfl fun s hs ↦ by rw [Computability.mem_stringsOfLength.mp hs],
        Finset.sum_const, Computability.card_stringsOfLength, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← mul_pow]; norm_num
    · have hs_len : s.length = k := Computability.mem_stringsOfLength.mp hs
      have hlen_y : y.length ≤ (x₀ ++ s).length := by rw [List.length_append, hs_len]; omega
      exact ⟨dyadicTotalProcess q (x₀ ++ s), Part.mem_some _,
        (dyadicTotalProcess_mem_iff_prefix hq_nn hq_dy hq_nil hq_add hlen_y).mpr
          ⟨x₀, hx₀, List.prefix_append x₀ s⟩⟩
  have hno_strict : ∀ {x₀ w : List Bool}, x₀ ∉ dyadicCodeTree q y → w ∈ dyadicCodeTree q y →
      x₀ <+: w →
      (PiNat.wordCylinder x₀ ⊆ ⋃ w' ∈ dyadicCodeTree q y, PiNat.wordCylinder w') → False := by
    intro x₀ w hx₀_not hw hxw hcyl₀
    let W := (dyadicCodeTree q y).filter fun w' ↦ decide (x₀ <+: w')
    have htree_pf := ((dyadicCodeTree_spec hq_nn hq_dy hq_nil hq_add y.length).1 y rfl).2.1
    have hW_cov : PiNat.wordCylinder x₀ ⊆ ⋃ w' ∈ W, PiNat.wordCylinder w' := by
      intro z' hz'
      rcases Set.mem_iUnion₂.mp (hcyl₀ hz') with ⟨w', hw', hzw'⟩
      have hx₀w' : x₀ <+: w' := by
        rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hz' hzw' with h1 | h2
        · exact h1
        · exfalso
          have heq : w' = w := htree_pf w' hw' w hw (h2.trans hxw)
          have hx₀_eq : x₀ = w := eq_of_prefix_len hxw (by
            have := h2.length_le; have := hxw.length_le; rw [heq] at *; omega)
          exact hx₀_not (hx₀_eq ▸ hw)
      exact Set.mem_iUnion₂.mpr ⟨w', List.mem_filter.mpr ⟨hw', by simp [hx₀w']⟩, hzw'⟩
    have hW_nd : (W.map List.length).Nodup :=
      List.Sublist.nodup (List.filter_sublist.map List.length)
        ((dyadicCodeTree_spec hq_nn hq_dy hq_nil hq_add y.length).1 y rfl).1
    have hW_gt : ∀ w' ∈ W, x₀.length < w'.length := by
      intro w' hw'; simp only [W, List.mem_filter, decide_eq_true_eq] at hw'
      obtain ⟨t, ht⟩ := hw'.2; cases t with
      | nil => simp only [List.append_nil] at ht; exact absurd (ht ▸ hw'.1) hx₀_not
      | cons _ _ => simp [← ht]
    have hsum_lt : kraftSum W < (2 : ℚ)⁻¹ ^ x₀.length := kraftSum_lt_of_gt_nodup hW_nd hW_gt
    have hmeas_le := MeasureTheory.measure_mono (μ := Computability.fairCoinMeasure) hW_cov
    have hmeas_W : Computability.fairCoinMeasure (⋃ w' ∈ W, PiNat.wordCylinder w') ≤
        ∑' w' : {w' | w' ∈ W}, (2 : ℝ≥0∞)⁻¹ ^ w'.1.length :=
      Computability.fairCoinMeasure_biUnion_le_tsum {w' | w' ∈ W}
    have hleR := ENNReal.toReal_mono (tsum_two_inv_pow_ne_top W) (hmeas_le.trans hmeas_W)
    rw [Computability.fairCoinMeasure_wordCylinder, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, tsum_two_inv_pow_toReal (List.Nodup.of_map List.length hW_nd)] at hleR
    have hleQ : (2 : ℚ)⁻¹ ^ x₀.length ≤ kraftSum W := Rat.cast_le (K := ℝ).mp (by simpa using hleR)
    linarith
  constructor
  · intro hx
    obtain ⟨⟨S, hSpf, hSsum, hSmap⟩, hmin⟩ := isReducedEncoding_iff.mp hx
    have hcyl := hS_cov S hSpf hSsum fun s hs ↦ by
      obtain ⟨u, hu, hyu⟩ := hSmap s hs; rw [Part.mem_some_iff] at hu; exact hu ▸ hyu
    obtain ⟨z, hzx⟩ := PiNat.wordCylinder_nonempty (α := Bool) x
    rcases Set.mem_iUnion₂.mp (hcyl hzx) with ⟨w, hw, hzw⟩
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hzx hzw with hxw | hwx
    · by_cases hx_mem : x ∈ dyadicCodeTree q y
      exacts [hx_mem, False.elim (hno_strict hx_mem hw hxw hcyl)]
    · by_cases hwx_eq : w = x
      exacts [hwx_eq ▸ hw, absurd (hcov_x w hw) (hmin w hwx hwx_eq)]
  · intro hx
    obtain ⟨S, hSpf, hSsum, hSmap⟩ := hcov_x x hx
    refine isReducedEncoding_iff.mpr ⟨⟨S, hSpf, hSsum, hSmap⟩, fun x' hx' hne hcov' ↦ ?_⟩
    obtain ⟨S', hS'pf, hS'sum, hS'map⟩ := hcov'
    have hcyl := hS_cov S' hS'pf hS'sum fun s hs ↦ by
      obtain ⟨u, hu, hyu⟩ := hS'map s hs; rw [Part.mem_some_iff] at hu; exact hu ▸ hyu
    have htree_pf := ((dyadicCodeTree_spec hq_nn hq_dy hq_nil hq_add y.length).1 y rfl).2.1
    exact hno_strict (fun hx'_mem ↦ hne (htree_pf x' hx'_mem x hx hx')) hx hx' hcyl

private lemma rat_props_of_isSeqDistribution {p : List Bool → ℝ} {q : List Bool → ℚ}
    (hp_dist : IsSeqDistribution p) (hq_eq : ∀ y, p y = (q y : ℝ)) :
    (∀ y, 0 ≤ q y) ∧ q [] = 1 ∧ (∀ y, q y = q (y ++ [false]) + q (y ++ [true])) := by
  have hadd := (isSeqDistribution_iff.mp hp_dist).1
  have hp_nil : p [] = 1 := (isSeqDistribution_iff.mp hp_dist).2
  have hp_nn : ∀ y, 0 ≤ p y :=
    fun y ↦ ((isPredictor_iff.mp (isAdditivePredictor_iff.mp hadd).1).1 y).1
  have hp_add : ∀ y, p (y ++ [false]) + p (y ++ [true]) = p y :=
    (isAdditivePredictor_iff.mp hadd).2
  refine ⟨fun y ↦ Rat.cast_nonneg (K := ℝ).mp (hq_eq y ▸ hp_nn y),
    Rat.cast_injective (α := ℝ) (by rw [← hq_eq [], hp_nil, Rat.cast_one]),
    fun y ↦ Rat.cast_injective (α := ℝ) (by rw [Rat.cast_add, ← hq_eq, ← hq_eq, ← hq_eq, hp_add y])⟩

private lemma dyadicTotalProcess_spec {p : List Bool → ℝ} {q : List Bool → ℚ}
    (hq_comp : Computable q) (hq_dy : ∀ y, IsDyadicRat (q y))
    (hp_dist : IsSeqDistribution p) (hq_eq : ∀ y, p y = (q y : ℝ)) :
    IsEndlessProcess (fun x ↦ Part.some (dyadicTotalProcess q x)) ∧
      p = solomonoffPredictor (fun x ↦ Part.some (dyadicTotalProcess q x)) ∧
      ∀ x y, IsReducedEncoding (fun x ↦ Part.some (dyadicTotalProcess q x)) x y ↔
        x ∈ dyadicCodeTree q y := by
  obtain ⟨hq_nn, hq_nil, hq_add⟩ := rat_props_of_isSeqDistribution hp_dist hq_eq
  have hend := dyadicTotalProcess_isEndless hq_comp hq_nn hq_dy hq_nil hq_add
  have hred := dyadicTotalProcess_reducedEncoding_iff hq_nn hq_dy hq_nil hq_add
  refine ⟨hend, ?_, hred⟩
  funext y; symm
  let f : List Bool →. List Bool := fun x ↦ Part.some (dyadicTotalProcess q x)
  change solomonoffPredictor f y = p y
  rw [← solomonoffPredictor_eq_tsum_reducedEncoding (isEndlessProcess_iff.mp hend).1 y]
  have hspec := (dyadicCodeTree_spec hq_nn hq_dy hq_nil hq_add y.length).1 y rfl
  have hnd : (dyadicCodeTree q y).Nodup := List.Nodup.of_map List.length hspec.1
  have hset : {x : List Bool | IsReducedEncoding f x y} =
      ((dyadicCodeTree q y).toFinset : Set (List Bool)) := by ext x; simp [f, hred x y]
  change (∑' x : {x : List Bool | IsReducedEncoding f x y}, (2 : ℝ)⁻¹ ^ x.1.length) = p y
  rw [tsum_congr_set_coe (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length) hset,
    Finset.tsum_subtype' (dyadicCodeTree q y).toFinset fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length,
    kraftSum_toFinset_real hnd, hspec.2.2, hq_eq y]

private lemma eq_of_map_nodup {α β : Type*} {f : α → β} :
    ∀ {L : List α}, (L.map f).Nodup → ∀ {x y : α}, x ∈ L → y ∈ L → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: t, h, x, y, hx, hy, heq => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem hy') h.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem hx') h.1
    · exact eq_of_map_nodup h.2 hx' hy' heq

/-! ### Part 4: Theorem 13, Corollaries 1–2, and Non-Vacuity -/

/-- Equivalent integer-exponent formulation of `IsBinaryComputableDist`: `p` is a sequential
distribution admitting computable functions `a : List Bool → ℤ` and `k : List Bool → ℕ` such
that `p x = (a x : ℝ) / (2 : ℝ) ^ k x` for all `x`. -/
theorem isBinaryComputableDist_iff_exists_dyadic_pair (p : List Bool → ℝ) :
    IsBinaryComputableDist p ↔
      IsSeqDistribution p ∧
        ∃ (a : List Bool → ℤ) (k : List Bool → ℕ),
          Computable a ∧ Computable k ∧
          ∀ x : List Bool, p x = (a x : ℝ) / (2 : ℝ) ^ k x := by
  constructor
  · intro hp
    obtain ⟨hp_dist, q, hq_comp, hq_dy, hq_eq⟩ := isBinaryComputableDist_iff.mp hp
    refine ⟨hp_dist, fun x ↦ (q x * (2 : ℚ) ^ dyadExp (q x)).num,
      fun x ↦ dyadExp (q x), ?_, computable_dyadExp.comp hq_comp, fun x ↦ ?_⟩
    · exact Computability.computable_rat_num.comp
        (Computability.computable_rat_mul.comp hq_comp
          (Computability.computable_rat_pow.comp (Computable.const 2)
            (computable_dyadExp.comp hq_comp)))
    · have hden : (q x * (2 : ℚ) ^ dyadExp (q x)).den = 1 :=
        rat_mul_two_pow_den_eq_one_of_le (hq_dy x) le_rfl
      have hqnum : q x * (2 : ℚ) ^ dyadExp (q x) =
          ((q x * (2 : ℚ) ^ dyadExp (q x)).num : ℚ) :=
        ((Rat.den_eq_one_iff _).mp hden).symm
      have hqval : q x =
          ((q x * (2 : ℚ) ^ dyadExp (q x)).num : ℚ) / (2 : ℚ) ^ dyadExp (q x) :=
        eq_div_of_mul_eq (by positivity) hqnum
      rw [hq_eq x, hqval]
      push_cast
      rfl
  · rintro ⟨hp_dist, a, k, ha_comp, hk_comp, hpk⟩
    refine isBinaryComputableDist_iff.mpr
      ⟨hp_dist, fun x ↦ (a x : ℚ) / (2 : ℚ) ^ k x, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · exact Computability.computable_rat_div.comp
        (Computability.computable_rat_ofInt.comp ha_comp)
        (Computability.computable_rat_pow.comp (Computable.const 2) hk_comp)
    · exact isDyadicRat_iff.mpr ⟨a x, k x, rfl⟩
    · rw [hpk x]
      push_cast
      rfl

/-- **Theorem 13** (`main.tex:1769-1816`, Willis / Zvonkin–Levin): a function `p : List Bool → ℝ`
is a binary-computable sequential distribution iff `p = solomonoffPredictor f` for some endless
process `f`. -/
theorem isBinaryComputableDist_iff_exists_isEndlessProcess (p : List Bool → ℝ) :
    IsBinaryComputableDist p ↔
      ∃ f : List Bool →. List Bool, IsEndlessProcess f ∧ p = solomonoffPredictor f := by
  constructor
  · intro hp
    obtain ⟨hp_dist, q, hq_comp, hq_dy, hq_eq⟩ := isBinaryComputableDist_iff.mp hp
    obtain ⟨hend, heq, _⟩ := dyadicTotalProcess_spec hq_comp hq_dy hp_dist hq_eq
    exact ⟨fun x ↦ Part.some (dyadicTotalProcess q x), hend, heq⟩
  · rintro ⟨f, hf, rfl⟩
    exact isBinaryComputableDist_solomonoffPredictor_of_isEndlessProcess hf

/-- **Corollary 1 of Theorem 13** (`main.tex:1819-1835`, total-domain form): `p` is a
binary-computable distribution iff `p = solomonoffPredictor f` for some endless process `f` whose
domain is all of `List Bool`. -/
theorem isBinaryComputableDist_iff_exists_endless_recursiveProcess (p : List Bool → ℝ) :
    IsBinaryComputableDist p ↔
      ∃ f : List Bool →. List Bool,
        IsEndlessProcess f ∧ (∀ x : List Bool, (f x).Dom) ∧ p = solomonoffPredictor f := by
  constructor
  · intro hp
    obtain ⟨hp_dist, q, hq_comp, hq_dy, hq_eq⟩ := isBinaryComputableDist_iff.mp hp
    obtain ⟨hend, heq, _⟩ := dyadicTotalProcess_spec hq_comp hq_dy hp_dist hq_eq
    exact ⟨fun x ↦ Part.some (dyadicTotalProcess q x), hend, fun _ ↦ trivial, heq⟩
  · rintro ⟨f, hf, _, rfl⟩
    exact isBinaryComputableDist_solomonoffPredictor_of_isEndlessProcess hf

/-- **Corollary 1 of Theorem 13** (`main.tex:1819-1835`, explicit total computable function form):
`p` is a binary-computable distribution iff `p = solomonoffPredictor (fun x ↦ Part.some (f x))`
for some total computable endless process `f : List Bool → List Bool`. -/
theorem isBinaryComputableDist_iff_exists_endless_totalComputableProcess (p : List Bool → ℝ) :
    IsBinaryComputableDist p ↔
      ∃ f : List Bool → List Bool,
        Computable f ∧
        IsEndlessProcess (fun x ↦ Part.some (f x)) ∧
        p = solomonoffPredictor (fun x ↦ Part.some (f x)) := by
  constructor
  · intro hp
    obtain ⟨hp_dist, q, hq_comp, hq_dy, hq_eq⟩ := isBinaryComputableDist_iff.mp hp
    obtain ⟨hend, heq, _⟩ := dyadicTotalProcess_spec hq_comp hq_dy hp_dist hq_eq
    exact ⟨dyadicTotalProcess q, computable_dyadicTotalProcess hq_comp, hend, heq⟩
  · rintro ⟨f, _, hf, rfl⟩
    exact isBinaryComputableDist_solomonoffPredictor_of_isEndlessProcess hf

/-- **Corollary 2 of Theorem 13** (`main.tex:1888-1905`): `p` is a binary-computable distribution
iff there exists a total-domain endless process `f` with `p = solomonoffPredictor f` whose
reduced encodings of every `y` have pairwise distinct lengths, so each binary digit of `p(y)` is
determined by at most one reduced encoding (`[∃! x, |x| = n ∧ f(x) ↦>> y]`). -/
theorem isBinaryComputableDist_iff_exists_endless_recursiveProcess_unique_reducedEncoding
    (p : List Bool → ℝ) :
    IsBinaryComputableDist p ↔
      ∃ f : List Bool →. List Bool,
        IsEndlessProcess f ∧ (∀ x : List Bool, (f x).Dom) ∧ p = solomonoffPredictor f ∧
        (∀ y : List Bool, ∀ n : ℕ,
          (∃ x : List Bool, x.length = n ∧ IsReducedEncoding f x y) →
          ∃! x : List Bool, x.length = n ∧ IsReducedEncoding f x y) ∧
        ∀ y : List Bool,
          (∑' n : ℕ,
            @ite ℝ (∃! x : List Bool, x.length = n ∧ IsReducedEncoding f x y)
              (Classical.propDecidable _) ((2 : ℝ)⁻¹ ^ n) 0) = p y := by
  classical
  constructor
  · intro hp
    obtain ⟨hp_dist, q, hq_comp, hq_dy, hq_eq⟩ := isBinaryComputableDist_iff.mp hp
    obtain ⟨hq_nn, hq_nil, hq_add⟩ := rat_props_of_isSeqDistribution hp_dist hq_eq
    obtain ⟨hend, heq, hred⟩ := dyadicTotalProcess_spec hq_comp hq_dy hp_dist hq_eq
    let f : List Bool →. List Bool := fun x ↦ Part.some (dyadicTotalProcess q x)
    have huniq : ∀ y : List Bool, ∀ n : ℕ,
        (∃ x : List Bool, x.length = n ∧ IsReducedEncoding f x y) →
        ∃! x : List Bool, x.length = n ∧ IsReducedEncoding f x y := by
      rintro y n ⟨x, rfl, hx⟩
      refine ⟨x, ⟨rfl, hx⟩, fun x' ⟨hx'len, hx'⟩ ↦ ?_⟩
      have hnd := ((dyadicCodeTree_spec hq_nn hq_dy hq_nil hq_add y.length).1 y rfl).1
      rw [hred x y] at hx; rw [hred x' y] at hx'
      exact eq_of_map_nodup hnd hx' hx hx'len
    refine ⟨f, hend, fun _ ↦ trivial, heq, huniq, fun y ↦ ?_⟩
    have htsum : (∑' n : ℕ, if ∃! x : List Bool, x.length = n ∧ IsReducedEncoding f x y
        then (2 : ℝ)⁻¹ ^ n else 0) =
        ∑' x : {x : List Bool // IsReducedEncoding f x y}, (2 : ℝ)⁻¹ ^ x.1.length := by
      let S : Finset ℕ := ((dyadicCodeTree q y).map List.length).toFinset
      have hfin_n : ∀ n ∉ S, (if ∃! x : List Bool, x.length = n ∧ IsReducedEncoding f x y
          then (2 : ℝ)⁻¹ ^ n else (0 : ℝ)) = 0 := by
        intro n hn; rw [ite_eq_right_iff]; rintro ⟨x, ⟨rfl, hx⟩, _⟩
        rw [hred x y] at hx
        exact False.elim (hn (List.mem_toFinset.mpr (List.mem_map_of_mem hx)))
      rw [tsum_eq_sum hfin_n]
      have hset : {x : List Bool | IsReducedEncoding f x y} =
          ((dyadicCodeTree q y).toFinset : Set (List Bool)) := by ext x; simp [f, hred x y]
      change _ = ∑' x : {x : List Bool | IsReducedEncoding f x y}, (2 : ℝ)⁻¹ ^ x.1.length
      rw [tsum_congr_set_coe (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length) hset,
        Finset.tsum_subtype' (dyadicCodeTree q y).toFinset fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length]
      have hnd := ((dyadicCodeTree_spec hq_nn hq_dy hq_nil hq_add y.length).1 y rfl).1
      have hnd0 : (dyadicCodeTree q y).Nodup := List.Nodup.of_map List.length hnd
      have hsum1 : ∑ x ∈ (dyadicCodeTree q y).toFinset, (2 : ℝ)⁻¹ ^ x.length =
          ((dyadicCodeTree q y).map fun x ↦ (2 : ℝ)⁻¹ ^ x.length).sum :=
        list_sum_map_toFinset hnd0 _
      have hsum2 : ∑ n ∈ S, (if ∃! x : List Bool, x.length = n ∧ IsReducedEncoding f x y
          then (2 : ℝ)⁻¹ ^ n else (0 : ℝ)) =
          ((dyadicCodeTree q y).map fun x ↦ (2 : ℝ)⁻¹ ^ x.length).sum := by
        rw [list_sum_map_toFinset hnd, List.map_map]; congr 1
        exact List.map_congr_left fun x hx ↦
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (huniq y x.length ⟨x, rfl, (hred x y).mpr hx⟩))
      rw [hsum1, hsum2]
    rw [htsum, solomonoffPredictor_eq_tsum_reducedEncoding (isEndlessProcess_iff.mp hend).1 y,
      ← heq]
  · rintro ⟨f, hf, _, rfl, _, _⟩
    exact isBinaryComputableDist_solomonoffPredictor_of_isEndlessProcess hf

/-- Joint-hypothesis non-vacuity witness for Theorem 13 and Corollaries 1–2 (`uniformDistribution`
admits a total-domain endless process with pairwise distinct-length reduced encodings). -/
theorem binaryComputableDist_endlessProcess_nonvacuity :
    ∃ (p : List Bool → ℝ) (f : List Bool →. List Bool),
      IsBinaryComputableDist p ∧ IsEndlessProcess f ∧ (∀ x : List Bool, (f x).Dom) ∧
      p = solomonoffPredictor f ∧
      ∀ y : List Bool, ∀ n : ℕ,
        (∃ x : List Bool, x.length = n ∧ IsReducedEncoding f x y) →
        ∃! x : List Bool, x.length = n ∧ IsReducedEncoding f x y := by
  have hunif_add : ∀ x : List Bool,
      uniformDistribution (x ++ [false]) + uniformDistribution (x ++ [true]) =
        uniformDistribution x := fun x ↦ by simp [uniformDistribution_apply, pow_succ']; ring
  have hunif_dist : IsSeqDistribution uniformDistribution :=
    isSeqDistribution_iff.mpr ⟨isAdditivePredictor_iff.mpr ⟨isPredictor_iff.mpr
      ⟨fun x ↦ ⟨by rw [uniformDistribution_apply]; positivity,
        by rw [uniformDistribution_apply]; exact pow_le_one₀ (by positivity) (by norm_num)⟩,
        fun x ↦ (hunif_add x).le⟩, hunif_add⟩, by simp⟩
  have hunif : IsBinaryComputableDist uniformDistribution :=
    isBinaryComputableDist_iff.mpr ⟨hunif_dist, fun x ↦ (2 : ℚ)⁻¹ ^ x.length,
      Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        Primrec.list_length.to_comp,
      fun x ↦ isDyadicRat_iff.mpr ⟨1, x.length, by simp [inv_pow]⟩,
      fun x ↦ by simp [uniformDistribution_apply]⟩
  obtain ⟨f, hf, hdom, heq, huniq, _⟩ :=
    (isBinaryComputableDist_iff_exists_endless_recursiveProcess_unique_reducedEncoding
      uniformDistribution).mp hunif
  exact ⟨uniformDistribution, f, hunif, hf, hdom, heq, huniq⟩

end Papers.arxiv_2401_13066
