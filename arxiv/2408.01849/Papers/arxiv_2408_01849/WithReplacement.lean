module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Breandan Considine, "A Tree Sampler for
   Bounded Context-Free Languages", arXiv:2408.01849, https://arxiv.org/abs/2408.01849. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2408_01849.ParseForest

/-!
# Sampling Parse Trees With Replacement (`Γ`)

This module formalizes Section 2.1 (`main.tex:615-635`) of Breandan Considine, *A Tree Sampler for
Bounded Context-Free Languages* (`arXiv:2408.01849`): the recursive Multinoulli tree sampler
`Γ : 𝕋₂ ⇝ BTree` (`sampleWithReplacement`), its soundness and exact-width / zero-rejection
guarantee (`main.tex:635`), its completeness for strictly positive branch weights, exact uniform
sampling under subtree-count weights, and exact Bayes-conditioned PCFG sampling under inside
weights.

## Main definitions

* `Papers.arxiv_2408_01849.pmfMap`, `uniformFinsetPMF`, `uniformFintypePMF`, `multinoulliPMF`:
  finite pushforward, uniform, and Multinoulli `PMF` constructions over Mathlib's `PMF`.
* `Papers.arxiv_2408_01849.sampleWithReplacement`: the recursive tree sampler `Γ`
  (`main.tex:617-624`).
* `Papers.arxiv_2408_01849.countWeight`, `branchRuleWeight`, `parseTreeWeight`, `insideWeight`,
  `pcfgChildWeight`: subtree-count weights and PCFG inside weights.

## Main results

* `Papers.arxiv_2408_01849.sampleWithReplacement_bcfl_sound_and_exact_width`: every tree drawn
  from `Γ(F)` is a valid BCFL parse tree of exact yield length `n` with zero rejection
  (`main.tex:635`).
* `Papers.arxiv_2408_01849.mem_support_sampleWithReplacement_iff`: full support over
  `T.allTrees` whenever branch weights are positive.
* `Papers.arxiv_2408_01849.sampleWithReplacement_countWeight_eq_uniform`: exact uniform tree
  distribution under subtree-count weights.
* `Papers.arxiv_2408_01849.insideWeight_eq_sum_allTrees` and
  `sampleWithReplacement_pcfg_apply_of_mem`: exact Bayes-conditioned PCFG distribution under inside
  weights (`main.tex:617-624`).
-/

public section

namespace Papers.arxiv_2408_01849

open Cslib ENNReal NNReal

/-! ### Finite `PMF` Pushforward, Uniform, and Multinoulli Helpers -/

/-- Pushforward of a `PMF` along a map `f : α → β`, defined via `PMF.bind` and `PMF.pure`. -/
noncomputable def pmfMap {α β : Type*} (f : α → β) (p : PMF α) : PMF β :=
  p.bind fun a ↦ PMF.pure (f a)

/-- Pointwise evaluation of `pmfMap`. -/
theorem pmfMap_apply {α β : Type*} [DecidableEq β] (f : α → β) (p : PMF α) (b : β) :
    pmfMap f p b = ∑' a, if b = f a then p a else 0 := by
  classical
  simp only [pmfMap, PMF.bind_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]

/-- Pointwise evaluation of `pmfMap` at `f a` when `f` is injective. -/
theorem pmfMap_apply_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (p : PMF α) (a : α) :
    pmfMap f p (f a) = p a := by
  classical
  rw [pmfMap_apply, tsum_eq_single a]
  · simp
  · intro a' ha'
    rw [ite_eq_right]
    intro h
    exact ha' (hf h.symm)

/-- Pointwise evaluation of `pmfMap` outside the range of `f`. -/
theorem pmfMap_apply_of_notMem_range {α β : Type*} {f : α → β} (p : PMF α) {b : β}
    (hb : b ∉ Set.range f) :
    pmfMap f p b = 0 := by
  classical
  rw [pmfMap_apply, tsum_eq_zero_iff]
  intro a
  rw [ite_eq_right]
  intro h
  exact hb ⟨a, h.symm⟩

/-- Support characterization of `pmfMap`. -/
theorem mem_support_pmfMap_iff {α β : Type*} (f : α → β) (p : PMF α) (b : β) :
    b ∈ (pmfMap f p).support ↔ ∃ a ∈ p.support, f a = b := by
  simp only [pmfMap, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, eq_comm]

/-- Construct a `PMF` on a finite type from weights summing to `1`. -/
noncomputable def pmfOfFintype {α : Type*} [Fintype α] (f : α → ℝ≥0∞)
    (hf : ∑ a, f a = 1) : PMF α :=
  ⟨f, hf ▸ hasSum_fintype f⟩

/-- Evaluation of `pmfOfFintype`. -/
theorem pmfOfFintype_apply {α : Type*} [Fintype α] (f : α → ℝ≥0∞)
    (hf : ∑ a, f a = 1) (a : α) :
    pmfOfFintype f hf a = f a := by
  rfl

/-- Uniform `PMF` on a nonempty finite set `s : Finset α`. -/
noncomputable def uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine ⟨fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0, ?_⟩
  have hfin : HasSum (fun a : α ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0)
      (∑ a ∈ s, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0)) :=
    hasSum_sum_of_ne_finset_zero (fun a ha ↦ by simp [ha])
  have hsum : (∑ a ∈ s, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0)) = 1 := by
    have hcard0 : (s.card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
    simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hcard0 (ENNReal.natCast_ne_top s.card)
  rwa [hsum] at hfin

/-- Evaluation of `uniformFinsetPMF` on a member of `s`. -/
theorem uniformFinsetPMF_apply_of_mem {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {a : α} (ha : a ∈ s) :
    uniformFinsetPMF s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  classical
  change (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) = (s.card : ℝ≥0∞)⁻¹
  simp [ha]

/-- Evaluation of `uniformFinsetPMF` outside `s`. -/
theorem uniformFinsetPMF_apply_of_notMem {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {a : α} (ha : a ∉ s) :
    uniformFinsetPMF s hs a = 0 := by
  classical
  change (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) = 0
  simp [ha]

/-- Uniform `PMF` on a nonempty finite type `α`. -/
noncomputable def uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformFinsetPMF Finset.univ Finset.univ_nonempty

/-- Pointwise evaluation of `uniformFintypePMF`. -/
theorem uniformFintypePMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformFintypePMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformFintypePMF, uniformFinsetPMF_apply_of_mem _ (Finset.mem_univ a), Finset.card_univ]

/-- Pushing forward a uniform distribution along an equivalence yields the uniform distribution. -/
theorem uniformFintypePMF_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    pmfMap e (uniformFintypePMF α) = uniformFintypePMF β := by
  ext b
  have hb : b = e (e.symm b) := (e.apply_symm_apply b).symm
  conv_lhs => rw [hb]
  rw [pmfMap_apply_of_injective e.injective, uniformFintypePMF_apply, uniformFintypePMF_apply,
    Fintype.card_congr e]

/-- Multinoulli (categorical) probability mass function on `Fin m` proportional to nonnegative
weights `w : Fin m → ℝ≥0` with nonzero total weight (`main.tex:621`). -/
noncomputable def multinoulliPMF {m : ℕ} (w : Fin m → ℝ≥0)
    (hw : ∑ i : Fin m, w i ≠ 0) : PMF (Fin m) :=
  pmfOfFintype (fun i ↦ (w i : ℝ≥0∞) / ∑ j : Fin m, (w j : ℝ≥0∞)) <| by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsumCoe : (∑ j : Fin m, (w j : ℝ≥0∞)) = ((∑ j : Fin m, w j : ℝ≥0) : ℝ≥0∞) := by
      simp
    have hne0 : (∑ j : Fin m, (w j : ℝ≥0∞)) ≠ 0 := by
      rw [hsumCoe]
      exact ENNReal.coe_ne_zero.mpr hw
    have hnetop : (∑ j : Fin m, (w j : ℝ≥0∞)) ≠ ⊤ := by
      rw [hsumCoe]
      exact ENNReal.coe_ne_top
    exact ENNReal.mul_inv_cancel hne0 hnetop

/-- Pointwise evaluation of `multinoulliPMF`. -/
theorem multinoulliPMF_apply {m : ℕ} (w : Fin m → ℝ≥0) (hw : ∑ i : Fin m, w i ≠ 0) (i : Fin m) :
    multinoulliPMF w hw i = (w i : ℝ≥0∞) / ∑ j : Fin m, (w j : ℝ≥0∞) :=
  pmfOfFintype_apply _ _ i

/-- Support characterization of `multinoulliPMF`. -/
theorem mem_support_multinoulliPMF_iff {m : ℕ} {w : Fin m → ℝ≥0}
    (hw : ∑ i : Fin m, w i ≠ 0) {i : Fin m} :
    i ∈ (multinoulliPMF w hw).support ↔ w i ≠ 0 := by
  rw [PMF.mem_support_iff, multinoulliPMF_apply]
  have hsumCoe : (∑ j : Fin m, (w j : ℝ≥0∞)) = ((∑ j : Fin m, w j : ℝ≥0) : ℝ≥0∞) := by
    simp
  have hnetop : (∑ j : Fin m, (w j : ℝ≥0∞)) ≠ ⊤ := by
    rw [hsumCoe]; exact ENNReal.coe_ne_top
  rw [ne_eq, ENNReal.div_eq_zero_iff]
  simp [hnetop]

/-! ### Recursive With-Replacement Tree Sampler `Γ` (`main.tex:617-635`) -/

private lemma sum_coe_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) :
    (∑ i ∈ s, (f i : ℝ≥0∞)) = ((∑ i ∈ s, f i : ℝ≥0) : ℝ≥0∞) := by
  simp

/-- Helper sampling one weighted child-pair entry from a nonempty list `head :: tail` and
combining its two independently sampled subtrees under `BTree.branch r`. -/
noncomputable def chooseAndBranch {α : Type*} (r : α)
    (head : ℝ≥0 × PMF (BTree α) × PMF (BTree α))
    (tail : List (ℝ≥0 × PMF (BTree α) × PMF (BTree α))) : PMF (BTree α) :=
  let items := head :: tail
  have : Nonempty (Fin items.length) := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  let step : PMF (Fin items.length) :=
    if hw : ∑ i : Fin items.length, (items[i]).1 ≠ 0 then
      multinoulliPMF (fun i : Fin items.length ↦ (items[i]).1) hw
    else
      uniformFintypePMF (Fin items.length)
  step.bind fun i ↦
    let entry := items[i]
    entry.2.1.bind fun b₁ ↦ pmfMap (fun b₂ ↦ BTree.branch r b₁ b₂) entry.2.2

mutual
  /-- Recursive with-replacement tree sampler `Γ : 𝕋₂ ⇝ BTree` (`main.tex:617-624`), recursively
  sampling child pairs according to a Multinoulli distribution parameterized by `w` and pairing
  independent recursive draws on the left and right sub-forests. -/
  noncomputable def sampleWithReplacement {α : Type*}
      (w : α → ParseForest α × ParseForest α → ℝ≥0) : ParseForest α → PMF (BTree α)
    | .mk r [] => PMF.pure (.leaf r)
    | .mk r ((l, t) :: rest) =>
        chooseAndBranch r
          (w r (l, t), sampleWithReplacement w l, sampleWithReplacement w t)
          (sampleChildPairs w r rest)

  /-- Auxiliary recursive evaluation of `(weight, Γ l, Γ r)` across a list of child pairs. -/
  noncomputable def sampleChildPairs {α : Type*}
      (w : α → ParseForest α × ParseForest α → ℝ≥0) (r : α) :
      List (ParseForest α × ParseForest α) → List (ℝ≥0 × PMF (BTree α) × PMF (BTree α))
    | [] => []
    | (l, t) :: rest =>
        (w r (l, t), sampleWithReplacement w l, sampleWithReplacement w t) ::
          sampleChildPairs w r rest
end

/-- `sampleChildPairs` maps each child pair `(l, t)` to `(w r (l, t), Γ l, Γ t)`. -/
theorem sampleChildPairs_eq_map {α : Type*}
    (w : α → ParseForest α × ParseForest α → ℝ≥0) (r : α)
    (cs : List (ParseForest α × ParseForest α)) :
    sampleChildPairs w r cs =
      cs.map (fun p ↦ (w r p, sampleWithReplacement w p.1, sampleWithReplacement w p.2)) := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨l, t⟩
    simp [sampleChildPairs, ih]

mutual
  /-- Predicate expressing that every child pair at every internal node of `T` has strictly
  positive weight under `w`. -/
  def AllBranchWeightsPos {α : Type*} (w : α → ParseForest α × ParseForest α → ℝ≥0) :
      ParseForest α → Prop
    | .mk _ [] => True
    | .mk r cs => AllBranchWeightsPosList w r cs

  /-- List-level helper for `AllBranchWeightsPos`. -/
  def AllBranchWeightsPosList {α : Type*} (w : α → ParseForest α × ParseForest α → ℝ≥0) (r : α) :
      List (ParseForest α × ParseForest α) → Prop
    | [] => True
    | (l, t) :: rest =>
        w r (l, t) ≠ 0 ∧ AllBranchWeightsPos w l ∧ AllBranchWeightsPos w t ∧
          AllBranchWeightsPosList w r rest
end

private theorem allBranchWeightsPosList_iff {α : Type*}
    (w : α → ParseForest α × ParseForest α → ℝ≥0) (r : α)
    (cs : List (ParseForest α × ParseForest α)) :
    AllBranchWeightsPosList w r cs ↔
      ∀ p ∈ cs, w r p ≠ 0 ∧ AllBranchWeightsPos w p.1 ∧ AllBranchWeightsPos w p.2 := by
  induction cs with
  | nil => simp [AllBranchWeightsPosList]
  | cons p rest ih =>
    rcases p with ⟨l, t⟩
    simp only [AllBranchWeightsPosList, ih, List.mem_cons, forall_eq_or_imp]
    tauto

mutual
  /-- Soundness of `sampleWithReplacement`: every tree in the support of `Γ(T)` belongs to
  `T.allTrees`, for any weight function `w`. -/
  theorem mem_support_sampleWithReplacement_subset {α : Type*}
      (w : α → ParseForest α × ParseForest α → ℝ≥0) :
      ∀ (T : ParseForest α) {b : BTree α},
        b ∈ (sampleWithReplacement w T).support → b ∈ T.allTrees
    | .mk r [], b, hb => by
      simp only [sampleWithReplacement, PMF.support_pure, Set.mem_singleton_iff] at hb
      subst hb
      simp
    | .mk r ((l, t) :: rest), b, hb => by
      let cs := (l, t) :: rest
      let items := (w r (l, t), sampleWithReplacement w l, sampleWithReplacement w t) ::
        sampleChildPairs w r rest
      have hmap : items = cs.map (fun q ↦
          (w r q, sampleWithReplacement w q.1, sampleWithReplacement w q.2)) := by
        simp [items, cs, sampleChildPairs_eq_map]
      simp only [sampleWithReplacement, chooseAndBranch, PMF.mem_support_bind_iff,
        mem_support_pmfMap_iff] at hb
      rcases hb with ⟨i, -, b₁, hb₁, b₂, hb₂, rfl⟩
      have hlen : items.length = cs.length := by rw [hmap, List.length_map]
      have hiLen : i.val < cs.length := hlen ▸ i.isLt
      have hget : items[i.val]'i.isLt =
          (w r (cs[i.val]'hiLen),
            sampleWithReplacement w (cs[i.val]'hiLen).1,
            sampleWithReplacement w (cs[i.val]'hiLen).2) := by
        have h1 : items[i.val]'i.isLt =
            (cs.map (fun q ↦
              (w r q, sampleWithReplacement w q.1, sampleWithReplacement w q.2)))[i.val]'(by
                rw [List.length_map]; exact hiLen) := by
          simp [hmap]
        rw [h1, List.getElem_map]
      change b₁ ∈ (items[i.val]'i.isLt).2.1.support at hb₁
      change b₂ ∈ (items[i.val]'i.isLt).2.2.support at hb₂
      rw [hget] at hb₁ hb₂
      have hsub := mem_support_sampleChildPairs_subset w r cs _ (List.getElem_mem hiLen)
      exact (ParseForest.mem_allTrees_mk_of_ne_nil (List.cons_ne_nil _ _)).mpr
        ⟨cs[i.val]'hiLen, List.getElem_mem hiLen, b₁, hsub.1 hb₁, b₂, hsub.2 hb₂, rfl⟩

  private theorem mem_support_sampleChildPairs_subset {α : Type*}
      (w : α → ParseForest α × ParseForest α → ℝ≥0) (r : α) :
      ∀ (cs : List (ParseForest α × ParseForest α)),
        ∀ q ∈ cs,
          (∀ {b₁}, b₁ ∈ (sampleWithReplacement w q.1).support → b₁ ∈ q.1.allTrees) ∧
          (∀ {b₂}, b₂ ∈ (sampleWithReplacement w q.2).support → b₂ ∈ q.2.allTrees)
    | [], _, h => by cases h
    | (l, t) :: rest, q, hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨fun hb ↦ mem_support_sampleWithReplacement_subset w l hb,
          fun hb ↦ mem_support_sampleWithReplacement_subset w t hb⟩
      · exact mem_support_sampleChildPairs_subset w r rest q hq'
end

mutual
  /-- Completeness of `sampleWithReplacement`: when every branch weight in `T` is nonzero, the
  support of `Γ(T)` is *exact*ly `{ b | b ∈ T.allTrees }`. -/
  theorem mem_support_sampleWithReplacement_iff {α : Type*}
      (w : α → ParseForest α × ParseForest α → ℝ≥0) :
      ∀ (T : ParseForest α), AllBranchWeightsPos w T →
        ∀ {b : BTree α}, b ∈ (sampleWithReplacement w T).support ↔ b ∈ T.allTrees
    | .mk r [], _, b => by
      simp [sampleWithReplacement]
    | .mk r ((l, t) :: rest), hpos, b => by
      constructor
      · exact mem_support_sampleWithReplacement_subset w (.mk r ((l, t) :: rest))
      · intro hb
        let cs := (l, t) :: rest
        let items := (w r (l, t), sampleWithReplacement w l, sampleWithReplacement w t) ::
          sampleChildPairs w r rest
        have hmap : items = cs.map (fun q ↦
            (w r q, sampleWithReplacement w q.1, sampleWithReplacement w q.2)) := by
          simp [items, cs, sampleChildPairs_eq_map]
        have hlen : items.length = cs.length := by rw [hmap, List.length_map]
        have hposList : AllBranchWeightsPosList w r cs := by
          simpa [AllBranchWeightsPos, cs] using hpos
        rcases (ParseForest.mem_allTrees_mk_of_ne_nil (List.cons_ne_nil _ _)).mp hb with
          ⟨q, hq, b₁, hb₁, b₂, hb₂, rfl⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
        have hidx' : idx < items.length := hlen.symm ▸ hidx
        let i : Fin items.length := ⟨idx, hidx'⟩
        have hget : items[i.val]'i.isLt =
            (w r (cs[idx]'hidx),
              sampleWithReplacement w (cs[idx]'hidx).1,
              sampleWithReplacement w (cs[idx]'hidx).2) := by
          have h1 : items[i.val]'i.isLt =
              (cs.map (fun q ↦
                (w r q, sampleWithReplacement w q.1, sampleWithReplacement w q.2)))[idx]'(by
                  rw [List.length_map]; exact hidx) := by
            simp [hmap, i]
          rw [h1, List.getElem_map]
        have hqPos := (allBranchWeightsPosList_iff w r cs).mp hposList
          (cs[idx]'hidx) (List.getElem_mem hidx)
        have hsumNe : ∑ j : Fin items.length, (items[j]).1 ≠ 0 := by
          intro hzero
          have hzeroAt : (items[i]).1 = 0 :=
            (Finset.sum_eq_zero_iff.mp hzero) i (Finset.mem_univ i)
          change (items[i.val]'i.isLt).1 = 0 at hzeroAt
          rw [hget] at hzeroAt
          exact hqPos.1 hzeroAt
        have hrec := mem_support_sampleChildPairs_iff w r cs hposList
          (cs[idx]'hidx) (List.getElem_mem hidx)
        have hb₁' : b₁ ∈ (sampleWithReplacement w (cs[idx]'hidx).1).support := hrec.1.mpr hb₁
        have hb₂' : b₂ ∈ (sampleWithReplacement w (cs[idx]'hidx).2).support := hrec.2.mpr hb₂
        simp only [sampleWithReplacement, chooseAndBranch, PMF.mem_support_bind_iff,
          mem_support_pmfMap_iff]
        refine ⟨i, ?_, b₁, ?_, b₂, ?_, rfl⟩
        · rw [dite_eq_left hsumNe, mem_support_multinoulliPMF_iff]
          change (items[i.val]'i.isLt).1 ≠ 0
          rw [hget]
          exact hqPos.1
        · change b₁ ∈ (items[i.val]'i.isLt).2.1.support
          rw [hget]
          exact hb₁'
        · change b₂ ∈ (items[i.val]'i.isLt).2.2.support
          rw [hget]
          exact hb₂'

  private theorem mem_support_sampleChildPairs_iff {α : Type*}
      (w : α → ParseForest α × ParseForest α → ℝ≥0) (r : α) :
      ∀ (cs : List (ParseForest α × ParseForest α)),
        AllBranchWeightsPosList w r cs →
        ∀ q ∈ cs,
          (∀ {b₁}, b₁ ∈ (sampleWithReplacement w q.1).support ↔ b₁ ∈ q.1.allTrees) ∧
          (∀ {b₂}, b₂ ∈ (sampleWithReplacement w q.2).support ↔ b₂ ∈ q.2.allTrees)
    | [], _, _, h => by cases h
    | (l, t) :: rest, hpos, q, hq => by
      have hpos' : w r (l, t) ≠ 0 ∧ AllBranchWeightsPos w l ∧ AllBranchWeightsPos w t ∧
          AllBranchWeightsPosList w r rest := by
        simpa [AllBranchWeightsPosList] using hpos
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨fun {b₁} ↦ mem_support_sampleWithReplacement_iff w l hpos'.2.1,
          fun {b₂} ↦ mem_support_sampleWithReplacement_iff w t hpos'.2.2.1⟩
      · exact mem_support_sampleChildPairs_iff w r rest hpos'.2.2.2 q hq'
end

/-- Soundness and exact-width / zero-rejection guarantee for `sampleWithReplacement` on a BCFL
parse forest (`main.tex:635`): every tree drawn from `Γ(F)` is a valid CNF parse tree completing
`σ` and necessarily has yield length `n`. -/
theorem sampleWithReplacement_bcfl_sound_and_exact_width {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (hn : 0 < n)
    (σ : Fin n → Option T) {F : ParseForest (ForestSym T G.NT)}
    (hF : bcflForest G σ = some F)
    (w : ForestSym T G.NT →
      ParseForest (ForestSym T G.NT) × ParseForest (ForestSym T G.NT) → ℝ≥0)
    {b : BTree (ForestSym T G.NT)} (hb : b ∈ (sampleWithReplacement w F).support) :
    IsParseTree G G.initial b ∧
      (∃ σ' ∈ completionSet σ, b.yield = List.ofFn σ') ∧
      b.yield.length = n := by
  have hall : b ∈ F.allTrees := mem_support_sampleWithReplacement_subset w F hb
  obtain ⟨hparse, hcomp⟩ := ((bcflForest_sound_and_complete G hn σ hF).2 b).mp hall
  exact ⟨hparse, hcomp, bcflForest_exact_width G hn σ hF hall⟩

private lemma isDisjointForest_children_nodup {α : Type*} {r : α}
    {cs : List (ParseForest α × ParseForest α)}
    (hdisj : (ParseForest.mk r cs).IsDisjointForest) :
    (∀ q ∈ cs, q.1.IsDisjointForest ∧ q.2.IsDisjointForest) ∧
      ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        ∀ b₁ b₂, b₁ ∈ (cs[i]'hi).1.allTrees → b₂ ∈ (cs[i]'hi).2.allTrees →
          b₁ ∈ (cs[j]'hj).1.allTrees → b₂ ∈ (cs[j]'hj).2.allTrees → False := by
  cases cs with
  | nil =>
    exact ⟨(fun _ h ↦ by cases h), (fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _))⟩
  | cons p rest =>
    have hnd := hdisj.nodup
    rw [ParseForest.allTrees_eq_flatMap (List.cons_ne_nil _ _)] at hnd
    have haux : ∀ (l : List (ParseForest α × ParseForest α)),
        (l.flatMap fun q ↦ q.1.allTrees.flatMap fun b₁ ↦
          q.2.allTrees.map fun b₂ ↦ BTree.branch r b₁ b₂).Nodup →
        (∀ q ∈ l, q.1.IsDisjointForest ∧ q.2.IsDisjointForest) ∧
        (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j →
          ∀ b₁ b₂, b₁ ∈ (l[i]'hi).1.allTrees → b₂ ∈ (l[i]'hi).2.allTrees →
            b₁ ∈ (l[j]'hj).1.allTrees → b₂ ∈ (l[j]'hj).2.allTrees → False) := by
      intro l
      induction l with
      | nil =>
        intro _
        exact ⟨(fun _ h ↦ by cases h), (fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _))⟩
      | cons q qs ih =>
        intro hqnd
        rw [List.flatMap_cons, List.nodup_append] at hqnd
        rcases hqnd with ⟨hhead, htail, hdisjHT⟩
        obtain ⟨ihSub, ihPair⟩ := ih htail
        have hqSub : q.1.IsDisjointForest ∧ q.2.IsDisjointForest := by
          rw [ParseForest.isDisjointForest_iff, ParseForest.isDisjointForest_iff]
          rw [List.nodup_flatMap] at hhead
          rcases hhead with ⟨hinner, hpair1⟩
          have h1pos : 0 < q.1.allTrees.length := by
            rw [ParseForest.allTrees_length]; exact q.1.treeCount_pos
          have h2pos : 0 < q.2.allTrees.length := by
            rw [ParseForest.allTrees_length]; exact q.2.treeCount_pos
          obtain ⟨x₁, hx₁⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h1pos)
          obtain ⟨x₂, hx₂⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h2pos)
          constructor
          · rw [List.nodup_iff_pairwise_ne]
            refine hpair1.imp ?_
            intro a b hab heq
            subst heq
            exact hab (List.mem_map.mpr ⟨x₂, hx₂, rfl⟩) (List.mem_map.mpr ⟨x₂, hx₂, rfl⟩)
          · exact List.Nodup.of_map _ (hinner x₁ hx₁)
        refine ⟨?_, ?_⟩
        · intro q' hq'
          rcases List.mem_cons.mp hq' with rfl | hq''
          · exact hqSub
          · exact ihSub q' hq''
        · intro i j hi hj hij b₁ b₂ hb₁ hb₂ hb₁' hb₂'
          cases i with
          | zero =>
            cases j with
            | zero => exact hij rfl
            | succ j =>
              have hx : BTree.branch r b₁ b₂ ∈
                  q.1.allTrees.flatMap (fun b₁ ↦ q.2.allTrees.map fun b₂ ↦ BTree.branch r b₁ b₂) :=
                List.mem_flatMap.mpr ⟨b₁, hb₁, List.mem_map.mpr ⟨b₂, hb₂, rfl⟩⟩
              have hy : BTree.branch r b₁ b₂ ∈
                  qs.flatMap (fun q' ↦ q'.1.allTrees.flatMap fun b₁ ↦
                    q'.2.allTrees.map fun b₂ ↦ BTree.branch r b₁ b₂) :=
                List.mem_flatMap.mpr ⟨qs[j]'(Nat.lt_of_succ_lt_succ hj),
                  List.getElem_mem (Nat.lt_of_succ_lt_succ hj),
                  List.mem_flatMap.mpr ⟨b₁, hb₁', List.mem_map.mpr ⟨b₂, hb₂', rfl⟩⟩⟩
              exact hdisjHT _ hx _ hy rfl
          | succ i =>
            cases j with
            | zero =>
              have hx : BTree.branch r b₁ b₂ ∈
                  q.1.allTrees.flatMap (fun b₁ ↦ q.2.allTrees.map fun b₂ ↦ BTree.branch r b₁ b₂) :=
                List.mem_flatMap.mpr ⟨b₁, hb₁', List.mem_map.mpr ⟨b₂, hb₂', rfl⟩⟩
              have hy : BTree.branch r b₁ b₂ ∈
                  qs.flatMap (fun q' ↦ q'.1.allTrees.flatMap fun b₁ ↦
                    q'.2.allTrees.map fun b₂ ↦ BTree.branch r b₁ b₂) :=
                List.mem_flatMap.mpr ⟨qs[i]'(Nat.lt_of_succ_lt_succ hi),
                  List.getElem_mem (Nat.lt_of_succ_lt_succ hi),
                  List.mem_flatMap.mpr ⟨b₁, hb₁, List.mem_map.mpr ⟨b₂, hb₂, rfl⟩⟩⟩
              exact hdisjHT _ hx _ hy rfl
            | succ j =>
              exact ihPair i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                (by omega) b₁ b₂ hb₁ hb₂ hb₁' hb₂'
    exact haux (p :: rest) hnd

private lemma sampleWithReplacement_branch_apply {α : Type*}
    (w : α → ParseForest α × ParseForest α → ℝ≥0)
    {r : α} {l₀ t₀ : ParseForest α}
    {rest : List (ParseForest α × ParseForest α)}
    (hdisj : (ParseForest.mk r ((l₀, t₀) :: rest)).IsDisjointForest)
    (hw : ∑ i : Fin ((l₀, t₀) :: rest).length, w r (((l₀, t₀) :: rest)[i]) ≠ 0)
    {k : Fin ((l₀, t₀) :: rest).length} {b₁ b₂ : BTree α}
    (hb₁ : b₁ ∈ (((l₀, t₀) :: rest)[k]).1.allTrees)
    (hb₂ : b₂ ∈ (((l₀, t₀) :: rest)[k]).2.allTrees) :
    sampleWithReplacement w (.mk r ((l₀, t₀) :: rest)) (.branch r b₁ b₂) =
      ((w r (((l₀, t₀) :: rest)[k]) : ℝ≥0∞) /
        ∑ j : Fin ((l₀, t₀) :: rest).length, (w r (((l₀, t₀) :: rest)[j]) : ℝ≥0∞)) *
        sampleWithReplacement w (((l₀, t₀) :: rest)[k]).1 b₁ *
        sampleWithReplacement w (((l₀, t₀) :: rest)[k]).2 b₂ := by
  have hpair := (isDisjointForest_children_nodup hdisj).2
  let cs := (l₀, t₀) :: rest
  let items := (w r (l₀, t₀), sampleWithReplacement w l₀, sampleWithReplacement w t₀) ::
    sampleChildPairs w r rest
  have hmap : items = cs.map (fun q ↦
      (w r q, sampleWithReplacement w q.1, sampleWithReplacement w q.2)) := by
    simp [items, cs, sampleChildPairs_eq_map]
  have hlen : items.length = cs.length := by rw [hmap, List.length_map]
  have hget : ∀ (j : Fin items.length),
      items[j] = (w r (cs[j.val]'(by omega)),
        sampleWithReplacement w (cs[j.val]'(by omega)).1,
        sampleWithReplacement w (cs[j.val]'(by omega)).2) := by
    intro j
    have h1 : items[j.val]'j.isLt =
        (cs.map (fun q ↦
          (w r q, sampleWithReplacement w q.1, sampleWithReplacement w q.2)))[j.val]'(by
            rw [List.length_map]; omega) := by
      simp [hmap]
    change items[j.val]'j.isLt = _
    rw [h1, List.getElem_map]
  have hsumEq : (∑ j : Fin items.length, (items[j]).1) = ∑ j : Fin cs.length, w r (cs[j]) := by
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h; ext; simpa using congrArg Fin.val h
    · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro j _; rw [hget j]; rfl
  have hsumNe : ∑ j : Fin items.length, (items[j]).1 ≠ 0 := by rwa [hsumEq]
  have hsumCoe : (∑ j : Fin items.length, ((items[j]).1 : ℝ≥0∞)) =
      ∑ j : Fin cs.length, (w r (cs[j]) : ℝ≥0∞) := by
    rw [sum_coe_ennreal, sum_coe_ennreal, hsumEq]
  let k' : Fin items.length := ⟨k.val, hlen.symm ▸ k.isLt⟩
  change chooseAndBranch r
    (w r (l₀, t₀), sampleWithReplacement w l₀, sampleWithReplacement w t₀)
    (sampleChildPairs w r rest) (.branch r b₁ b₂) = _
  simp only [chooseAndBranch, PMF.bind_apply]
  rw [tsum_eq_single k']
  · split_ifs with hw'
    · rw [multinoulliPMF_apply, hsumCoe]
      change ((items[k']).1 : ℝ≥0∞) / _ *
        ((items[k']).2.1.bind fun x₁ ↦ pmfMap (fun x₂ ↦ BTree.branch r x₁ x₂) (items[k']).2.2)
        (BTree.branch r b₁ b₂) = _
      rw [hget k']
      have hbranchEval :
          ((sampleWithReplacement w (cs[k]).1).bind fun x₁ ↦
            pmfMap (fun x₂ ↦ BTree.branch r x₁ x₂) (sampleWithReplacement w (cs[k]).2))
            (BTree.branch r b₁ b₂) =
          sampleWithReplacement w (cs[k]).1 b₁ * sampleWithReplacement w (cs[k]).2 b₂ := by
        rw [PMF.bind_apply, tsum_eq_single b₁]
        · congr 1
          exact pmfMap_apply_of_injective (fun _ _ h ↦ by cases h; rfl) _ b₂
        · intro x₁ hx₁
          have h0 : pmfMap (fun x₂ ↦ BTree.branch r x₁ x₂) (sampleWithReplacement w (cs[k]).2)
              (BTree.branch r b₁ b₂) = 0 := by
            refine pmfMap_apply_of_notMem_range _ ?_
            rintro ⟨x₂, hEq⟩
            cases hEq
            exact hx₁ rfl
          rw [h0, mul_zero]
      exact (by rw [hbranchEval, mul_assoc] :
        ((w r (cs[k]) : ℝ≥0∞) / ∑ j : Fin cs.length, (w r (cs[j]) : ℝ≥0∞)) *
          ((sampleWithReplacement w (cs[k]).1).bind fun x₁ ↦
            pmfMap (fun x₂ ↦ BTree.branch r x₁ x₂) (sampleWithReplacement w (cs[k]).2))
          (BTree.branch r b₁ b₂) =
        ((w r (cs[k]) : ℝ≥0∞) / ∑ j : Fin cs.length, (w r (cs[j]) : ℝ≥0∞)) *
          sampleWithReplacement w (cs[k]).1 b₁ * sampleWithReplacement w (cs[k]).2 b₂)
    · exact absurd hsumNe hw'
  · intro j hjk
    have hjne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
    have h0 : ((items[j]).2.1.bind fun x₁ ↦
        pmfMap (fun x₂ ↦ BTree.branch r x₁ x₂) (items[j]).2.2)
        (BTree.branch r b₁ b₂) = 0 := by
      by_contra hne0
      have hsupp : BTree.branch r b₁ b₂ ∈
          ((items[j]).2.1.bind fun x₁ ↦
            pmfMap (fun x₂ ↦ BTree.branch r x₁ x₂) (items[j]).2.2).support :=
        (PMF.mem_support_iff _ _).mpr hne0
      rw [PMF.mem_support_bind_iff] at hsupp
      rcases hsupp with ⟨x₁, hx₁, hsupp₂⟩
      rw [mem_support_pmfMap_iff] at hsupp₂
      rcases hsupp₂ with ⟨x₂, hx₂, hEq⟩
      cases hEq
      rw [hget j] at hx₁ hx₂
      exact hpair j.val k.val (hlen ▸ j.isLt) k.isLt hjne b₁ b₂
        (mem_support_sampleWithReplacement_subset w _ hx₁)
        (mem_support_sampleWithReplacement_subset w _ hx₂)
        hb₁ hb₂
    exact mul_eq_zero_of_right _ h0

/-- Subtree-count weights `w(l, r) = |l| · |r|` yielding exact uniform tree sampling under `Γ`. -/
@[expose] def countWeight {α : Type*} (_ : α) (p : ParseForest α × ParseForest α) : ℝ≥0 :=
  ((p.1.treeCount * p.2.treeCount : ℕ) : ℝ≥0)

mutual
  /-- Exact uniformity of `sampleWithReplacement countWeight` on any disjoint `ParseForest`:
  every tree in `T.allTrees` receives probability `|T|⁻¹`. -/
  theorem sampleWithReplacement_countWeight_apply_of_mem {α : Type*} :
      ∀ (T : ParseForest α), T.IsDisjointForest → ∀ {b : BTree α}, b ∈ T.allTrees →
        sampleWithReplacement countWeight T b = (T.treeCount : ℝ≥0∞)⁻¹
    | .mk r [], _, b, hb => by
      simp only [ParseForest.allTrees_mk_nil, List.mem_singleton] at hb
      subst hb
      simp [sampleWithReplacement]
    | .mk r ((l₀, t₀) :: rest), hdisj, b, hb => by
      rcases (ParseForest.mem_allTrees_mk_of_ne_nil (List.cons_ne_nil _ _)).mp hb with
        ⟨q, hq, b₁, hb₁, b₂, hb₂, rfl⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
      let cs := (l₀, t₀) :: rest
      let k : Fin cs.length := ⟨idx, hidx⟩
      have hsub := (isDisjointForest_children_nodup hdisj).1
      have hsumNat : (∑ j : Fin cs.length, (cs[j]).1.treeCount * (cs[j]).2.treeCount) =
          (ParseForest.mk r cs).treeCount := by
        rw [ParseForest.treeCount_eq_sum_map (List.cons_ne_nil _ _)]
        have haux : ∀ (l : List (ParseForest α × ParseForest α)),
            (∑ j : Fin l.length, (l[j]).1.treeCount * (l[j]).2.treeCount) =
              (l.map fun p ↦ p.1.treeCount * p.2.treeCount).sum := by
          intro l
          induction l with
          | nil => simp
          | cons y ys ih =>
            change (∑ j : Fin (ys.length + 1),
              ((y :: ys)[j.val]'j.isLt).1.treeCount * ((y :: ys)[j.val]'j.isLt).2.treeCount) = _
            rw [Fin.sum_univ_succ]
            simpa using congrArg (y.1.treeCount * y.2.treeCount + ·) ih
        exact haux cs
      have hsumNN : (∑ j : Fin cs.length, countWeight r (cs[j])) =
          ((ParseForest.mk r cs).treeCount : ℝ≥0) := by
        simp only [countWeight, ← Nat.cast_sum, hsumNat]
      have hsumNe : ∑ j : Fin cs.length, countWeight r (cs[j]) ≠ 0 := by
        rw [hsumNN]
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (ParseForest.treeCount_pos _))
      have hsumENN : (∑ j : Fin cs.length, (countWeight r (cs[j]) : ℝ≥0∞)) =
          ((ParseForest.mk r cs).treeCount : ℝ≥0∞) := by
        rw [sum_coe_ennreal, hsumNN]
        simp
      rw [sampleWithReplacement_branch_apply countWeight hdisj hsumNe (k := k) hb₁ hb₂, hsumENN]
      have hkRec := sampleWithReplacement_countWeight_list cs hsub (cs[k]) (List.getElem_mem k.isLt)
      rw [hkRec.1 hb₁, hkRec.2 hb₂]
      have hl0 : ((cs[k]).1.treeCount : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (cs[k]).1.treeCount_pos)
      have hr0 : ((cs[k]).2.treeCount : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (cs[k]).2.treeCount_pos)
      have hlTop : ((cs[k]).1.treeCount : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hrTop : ((cs[k]).2.treeCount : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hcw : (countWeight r (cs[k]) : ℝ≥0∞) =
          ((cs[k]).1.treeCount : ℝ≥0∞) * ((cs[k]).2.treeCount : ℝ≥0∞) := by
        simp [countWeight]
      rw [hcw, div_eq_mul_inv]
      calc
        ((cs[k]).1.treeCount : ℝ≥0∞) * (cs[k]).2.treeCount *
            ((ParseForest.mk r cs).treeCount : ℝ≥0∞)⁻¹ *
            ((cs[k]).1.treeCount : ℝ≥0∞)⁻¹ * ((cs[k]).2.treeCount : ℝ≥0∞)⁻¹
          = (((cs[k]).1.treeCount : ℝ≥0∞) * ((cs[k]).1.treeCount : ℝ≥0∞)⁻¹) *
            (((cs[k]).2.treeCount : ℝ≥0∞) * ((cs[k]).2.treeCount : ℝ≥0∞)⁻¹) *
            ((ParseForest.mk r cs).treeCount : ℝ≥0∞)⁻¹ := by ring
        _ = 1 * 1 * ((ParseForest.mk r cs).treeCount : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_inv_cancel hl0 hlTop, ENNReal.mul_inv_cancel hr0 hrTop]
        _ = ((ParseForest.mk r cs).treeCount : ℝ≥0∞)⁻¹ := by simp

  private theorem sampleWithReplacement_countWeight_list {α : Type*} :
      ∀ (cs : List (ParseForest α × ParseForest α)),
        (∀ q ∈ cs, q.1.IsDisjointForest ∧ q.2.IsDisjointForest) →
        ∀ q ∈ cs,
          (∀ {b₁}, b₁ ∈ q.1.allTrees →
            sampleWithReplacement countWeight q.1 b₁ = (q.1.treeCount : ℝ≥0∞)⁻¹) ∧
          (∀ {b₂}, b₂ ∈ q.2.allTrees →
            sampleWithReplacement countWeight q.2 b₂ = (q.2.treeCount : ℝ≥0∞)⁻¹)
    | [], _, _, h => by cases h
    | (l, t) :: rest, hsub, q, hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · have hlt := hsub (l, t) List.mem_cons_self
        exact ⟨sampleWithReplacement_countWeight_apply_of_mem l hlt.1,
          sampleWithReplacement_countWeight_apply_of_mem t hlt.2⟩
      · exact sampleWithReplacement_countWeight_list rest
          (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) q hq'
end

/-- Outside `T.allTrees`, `sampleWithReplacement w T` assigns probability `0`. -/
theorem sampleWithReplacement_apply_of_notMem {α : Type*}
    (w : α → ParseForest α × ParseForest α → ℝ≥0)
    {T : ParseForest α} {b : BTree α} (hb : b ∉ T.allTrees) :
    sampleWithReplacement w T b = 0 := by
  by_contra hne0
  exact hb (mem_support_sampleWithReplacement_subset w T ((PMF.mem_support_iff _ _).mpr hne0))

/-- `sampleWithReplacement countWeight T` equals `uniformFinsetPMF` on `T.allTrees.toFinset` for
every disjoint parse forest `T`. -/
theorem sampleWithReplacement_countWeight_eq_uniform {α : Type*} [DecidableEq α]
    (T : ParseForest α) (hdisj : T.IsDisjointForest) :
    let hs : T.allTrees.toFinset.Nonempty := by
      have hpos : 0 < T.allTrees.length := by
        rw [ParseForest.allTrees_length]; exact T.treeCount_pos
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
      exact ⟨b, List.mem_toFinset.mpr hb⟩
    sampleWithReplacement countWeight T = uniformFinsetPMF T.allTrees.toFinset hs := by
  intro hs
  ext b
  by_cases hb : b ∈ T.allTrees
  · rw [sampleWithReplacement_countWeight_apply_of_mem T hdisj hb,
      uniformFinsetPMF_apply_of_mem hs (List.mem_toFinset.mpr hb), hdisj.card_toFinset]
  · rw [sampleWithReplacement_apply_of_notMem countWeight hb,
      uniformFinsetPMF_apply_of_notMem hs (by simpa using hb)]

/-! ### Exact Bayes-Conditioned PCFG Sampling Under Inside Weights (`main.tex:617-624`) -/

/-- Production weight of a single branching step `(parent, leftRoot, rightRoot)` under a PCFG
weight assignment `p : ChomskyNormalFormRule T N → ℝ≥0`. -/
@[expose] def branchRuleWeight {T N : Type*} (p : ChomskyNormalFormRule T N → ℝ≥0) :
    ForestSym T N → ForestSym T N → ForestSym T N → ℝ≥0
  | .nonterminal A, .terminal a, .eps => p (.leaf A a)
  | .nonterminal A, .nonterminal B, .nonterminal C => p (.node A B C)
  | _, _, _ => 0

/-- Total PCFG weight of a concrete parse tree `b : BTree (ForestSym T N)`, multiplying the
production weights of all internal branches. -/
@[expose] def parseTreeWeight {T N : Type*} (p : ChomskyNormalFormRule T N → ℝ≥0) :
    BTree (ForestSym T N) → ℝ≥0
  | .leaf _ => 1
  | .branch r l t => branchRuleWeight p r l.root t.root * parseTreeWeight p l * parseTreeWeight p t

mutual
  /-- Inside (partition-function) weight of a `ParseForest` under a PCFG weight assignment `p`. -/
  @[expose] def insideWeight {T N : Type*} (p : ChomskyNormalFormRule T N → ℝ≥0) :
      ParseForest (ForestSym T N) → ℝ≥0
    | .mk _ [] => 1
    | .mk r cs => insideWeightList p r cs

  /-- Sum of `branchRuleWeight * insideWeight l * insideWeight t` over a list of child pairs. -/
  @[expose] def insideWeightList {T N : Type*} (p : ChomskyNormalFormRule T N → ℝ≥0)
      (r : ForestSym T N) :
      List (ParseForest (ForestSym T N) × ParseForest (ForestSym T N)) → ℝ≥0
    | [] => 0
    | (l, t) :: rest =>
        branchRuleWeight p r l.root t.root * insideWeight p l * insideWeight p t +
          insideWeightList p r rest
end

/-- Child-pair weight for exact conditional PCFG sampling via `sampleWithReplacement`. -/
@[expose] def pcfgChildWeight {T N : Type*} (p : ChomskyNormalFormRule T N → ℝ≥0)
    (r : ForestSym T N)
    (q : ParseForest (ForestSym T N) × ParseForest (ForestSym T N)) : ℝ≥0 :=
  branchRuleWeight p r q.1.root q.2.root * insideWeight p q.1 * insideWeight p q.2

/-- Every tree decoded from a `ParseForest` has the same root label as the forest. -/
theorem root_eq_of_mem_allTrees {α : Type*} {T : ParseForest α} {b : BTree α}
    (hb : b ∈ T.allTrees) : b.root = T.root := by
  cases T with
  | mk r cs =>
    cases cs with
    | nil =>
      simp only [ParseForest.allTrees_mk_nil, List.mem_singleton] at hb
      subst hb; rfl
    | cons q rest =>
      rcases (ParseForest.mem_allTrees_mk_of_ne_nil (List.cons_ne_nil _ _)).mp hb with
        ⟨_, _, _, _, _, _, rfl⟩
      rfl

private lemma sum_parseTreeWeight_flatMap {T N : Type*}
    (p : ChomskyNormalFormRule T N → ℝ≥0) (r lRoot tRoot : ForestSym T N)
    (bs₁ bs₂ : List (BTree (ForestSym T N)))
    (hbs₁ : ∀ b₁ ∈ bs₁, b₁.root = lRoot) (hbs₂ : ∀ b₂ ∈ bs₂, b₂.root = tRoot) :
    branchRuleWeight p r lRoot tRoot *
      (bs₁.map (parseTreeWeight p)).sum * (bs₂.map (parseTreeWeight p)).sum =
    ((bs₁.flatMap fun b₁ ↦ bs₂.map fun b₂ ↦ BTree.branch r b₁ b₂).map
      (parseTreeWeight p)).sum := by
  induction bs₁ with
  | nil => simp
  | cons b₁ bs₁ ih₁ =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      mul_add, add_mul, ih₁ (fun x hx ↦ hbs₁ x (List.mem_cons_of_mem _ hx))]
    congr 1
    have hb₁r : b₁.root = lRoot := hbs₁ b₁ List.mem_cons_self
    clear ih₁ hbs₁
    induction bs₂ with
    | nil => simp
    | cons b₂ bs₂ ih₂ =>
      have hb₂r : b₂.root = tRoot := hbs₂ b₂ List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, parseTreeWeight, hb₁r, hb₂r, mul_add]
      rw [ih₂ (fun x hx ↦ hbs₂ x (List.mem_cons_of_mem _ hx))]

mutual
  /-- Partition-function identity: for any `ParseForest`, `insideWeight p F` equals the sum of
  `parseTreeWeight p b` over all `b ∈ F.allTrees`. -/
  theorem insideWeight_eq_sum_allTrees {T N : Type*} (p : ChomskyNormalFormRule T N → ℝ≥0) :
      ∀ (F : ParseForest (ForestSym T N)),
        insideWeight p F = (F.allTrees.map (parseTreeWeight p)).sum
    | .mk r [] => by simp [insideWeight, parseTreeWeight]
    | .mk r (q :: rest) => by
      simp only [insideWeight, ParseForest.allTrees]
      exact insideWeightList_eq_sum_allTreesList p r (q :: rest)

  private theorem insideWeightList_eq_sum_allTreesList {T N : Type*}
      (p : ChomskyNormalFormRule T N → ℝ≥0) (r : ForestSym T N) :
      ∀ (cs : List (ParseForest (ForestSym T N) × ParseForest (ForestSym T N))),
        insideWeightList p r cs =
          ((ParseForest.allTreesList r cs).map (parseTreeWeight p)).sum
    | [] => by simp [insideWeightList, ParseForest.allTreesList]
    | (l, t) :: rest => by
      simp only [insideWeightList, ParseForest.allTreesList, List.map_append, List.sum_append,
        insideWeightList_eq_sum_allTreesList p r rest]
      congr 1
      rw [insideWeight_eq_sum_allTrees p l, insideWeight_eq_sum_allTrees p t]
      exact sum_parseTreeWeight_flatMap p r l.root t.root l.allTrees t.allTrees
        (fun _ h ↦ root_eq_of_mem_allTrees h) (fun _ h ↦ root_eq_of_mem_allTrees h)
end

/-- Any single tree in `F.allTrees` has PCFG weight bounded above by `insideWeight p F`. -/
theorem parseTreeWeight_le_insideWeight {T N : Type*} (p : ChomskyNormalFormRule T N → ℝ≥0)
    {F : ParseForest (ForestSym T N)} {b : BTree (ForestSym T N)} (hb : b ∈ F.allTrees) :
    parseTreeWeight p b ≤ insideWeight p F := by
  rw [insideWeight_eq_sum_allTrees p F]
  exact List.single_le_sum (fun _ _ ↦ zero_le) _ (List.mem_map.mpr ⟨b, hb, rfl⟩)

mutual
  /-- Exact Bayes-conditioned PCFG distribution theorem (`main.tex:617-624`): for any disjoint
  `ParseForest` `F` with nonzero inside weight `insideWeight p F ≠ 0`,
  `sampleWithReplacement (pcfgChildWeight p) F` assigns every tree `b ∈ F.allTrees` exact
  probability `parseTreeWeight p b / insideWeight p F`. -/
  theorem sampleWithReplacement_pcfg_apply_of_mem {T N : Type*}
      (p : ChomskyNormalFormRule T N → ℝ≥0) :
      ∀ (F : ParseForest (ForestSym T N)), F.IsDisjointForest → insideWeight p F ≠ 0 →
        ∀ {b : BTree (ForestSym T N)}, b ∈ F.allTrees →
          sampleWithReplacement (pcfgChildWeight p) F b =
            (parseTreeWeight p b : ℝ≥0∞) / (insideWeight p F : ℝ≥0∞)
    | .mk r [], _, _, b, hb => by
      simp only [ParseForest.allTrees_mk_nil, List.mem_singleton] at hb
      subst hb
      simp [sampleWithReplacement, insideWeight, parseTreeWeight]
    | .mk r ((l₀, t₀) :: rest), hdisj, hZ, b, hb => by
      rcases (ParseForest.mem_allTrees_mk_of_ne_nil (List.cons_ne_nil _ _)).mp hb with
        ⟨x, hx, b₁, hb₁, b₂, hb₂, rfl⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      let cs := (l₀, t₀) :: rest
      let k : Fin cs.length := ⟨idx, hidx⟩
      have hsub := (isDisjointForest_children_nodup hdisj).1
      have hsumNN : (∑ j : Fin cs.length, pcfgChildWeight p r (cs[j])) =
          insideWeight p (.mk r cs) := by
        have haux : ∀ (l : List (ParseForest (ForestSym T N) × ParseForest (ForestSym T N))),
            (∑ j : Fin l.length, pcfgChildWeight p r (l[j])) = insideWeightList p r l := by
          intro l
          induction l with
          | nil => simp [insideWeightList]
          | cons y ys ih =>
            rcases y with ⟨l', t'⟩
            change (∑ j : Fin (ys.length + 1), pcfgChildWeight p r (((l', t') :: ys)[j.val]'j.isLt))
              = insideWeightList p r ((l', t') :: ys)
            rw [Fin.sum_univ_succ]
            simpa [insideWeightList, pcfgChildWeight] using
              congrArg (pcfgChildWeight p r (l', t') + ·) ih
        simpa [cs, insideWeight] using haux cs
      have hsumNe : ∑ j : Fin cs.length, pcfgChildWeight p r (cs[j]) ≠ 0 := by rwa [hsumNN]
      have hsumENN : (∑ j : Fin cs.length, (pcfgChildWeight p r (cs[j]) : ℝ≥0∞)) =
          (insideWeight p (.mk r cs) : ℝ≥0∞) := by
        rw [sum_coe_ennreal, hsumNN]
      rw [sampleWithReplacement_branch_apply (pcfgChildWeight p) hdisj hsumNe (k := k) hb₁ hb₂,
        hsumENN]
      have hb₁r : b₁.root = (cs[k]).1.root := root_eq_of_mem_allTrees hb₁
      have hb₂r : b₂.root = (cs[k]).2.root := root_eq_of_mem_allTrees hb₂
      by_cases hZl : insideWeight p (cs[k]).1 = 0
      · have hw1 : parseTreeWeight p b₁ = 0 :=
          le_antisymm ((parseTreeWeight_le_insideWeight p hb₁).trans hZl.le) zero_le
        have hpcfg0 : pcfgChildWeight p r (cs[k]) = 0 := by
          rw [pcfgChildWeight, hZl, mul_zero, zero_mul]
        change (pcfgChildWeight p r (cs[k]) : ℝ≥0∞) / _ * _ * _ = _
        rw [hpcfg0, parseTreeWeight, hw1]
        simp
      · by_cases hZr : insideWeight p (cs[k]).2 = 0
        · have hw2 : parseTreeWeight p b₂ = 0 :=
            le_antisymm ((parseTreeWeight_le_insideWeight p hb₂).trans hZr.le) zero_le
          have hpcfg0 : pcfgChildWeight p r (cs[k]) = 0 := by
            rw [pcfgChildWeight, hZr, mul_zero]
          change (pcfgChildWeight p r (cs[k]) : ℝ≥0∞) / _ * _ * _ = _
          rw [hpcfg0, parseTreeWeight, hw2]
          simp
        · have hkRec := sampleWithReplacement_pcfg_list p cs hsub (cs[k]) (List.getElem_mem k.isLt)
          rw [hkRec.1 hZl hb₁, hkRec.2 hZr hb₂]
          have hZl0 : (insideWeight p (cs[k]).1 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hZl
          have hZr0 : (insideWeight p (cs[k]).2 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hZr
          have hZlTop : (insideWeight p (cs[k]).1 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
          have hZrTop : (insideWeight p (cs[k]).2 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
          simp only [pcfgChildWeight, parseTreeWeight, hb₁r, hb₂r, ENNReal.coe_mul,
            div_eq_mul_inv]
          calc
            (branchRuleWeight p r (cs[k]).1.root (cs[k]).2.root : ℝ≥0∞) *
                (insideWeight p (cs[k]).1 : ℝ≥0∞) * (insideWeight p (cs[k]).2 : ℝ≥0∞) *
                (insideWeight p (.mk r cs) : ℝ≥0∞)⁻¹ *
                ((parseTreeWeight p b₁ : ℝ≥0∞) * (insideWeight p (cs[k]).1 : ℝ≥0∞)⁻¹) *
                ((parseTreeWeight p b₂ : ℝ≥0∞) * (insideWeight p (cs[k]).2 : ℝ≥0∞)⁻¹)
              = (branchRuleWeight p r (cs[k]).1.root (cs[k]).2.root : ℝ≥0∞) *
                (parseTreeWeight p b₁ : ℝ≥0∞) * (parseTreeWeight p b₂ : ℝ≥0∞) *
                ((insideWeight p (cs[k]).1 : ℝ≥0∞) * (insideWeight p (cs[k]).1 : ℝ≥0∞)⁻¹) *
                ((insideWeight p (cs[k]).2 : ℝ≥0∞) * (insideWeight p (cs[k]).2 : ℝ≥0∞)⁻¹) *
                (insideWeight p (.mk r cs) : ℝ≥0∞)⁻¹ := by ring
            _ = (branchRuleWeight p r (cs[k]).1.root (cs[k]).2.root : ℝ≥0∞) *
                (parseTreeWeight p b₁ : ℝ≥0∞) * (parseTreeWeight p b₂ : ℝ≥0∞) *
                1 * 1 * (insideWeight p (.mk r cs) : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.mul_inv_cancel hZl0 hZlTop, ENNReal.mul_inv_cancel hZr0 hZrTop]
            _ = (branchRuleWeight p r (cs[k]).1.root (cs[k]).2.root : ℝ≥0∞) *
                (parseTreeWeight p b₁ : ℝ≥0∞) * (parseTreeWeight p b₂ : ℝ≥0∞) *
                (insideWeight p (.mk r cs) : ℝ≥0∞)⁻¹ := by simp

  private theorem sampleWithReplacement_pcfg_list {T N : Type*}
      (p : ChomskyNormalFormRule T N → ℝ≥0) :
      ∀ (cs : List (ParseForest (ForestSym T N) × ParseForest (ForestSym T N))),
        (∀ x ∈ cs, x.1.IsDisjointForest ∧ x.2.IsDisjointForest) →
        ∀ x ∈ cs,
          (insideWeight p x.1 ≠ 0 → ∀ {b₁}, b₁ ∈ x.1.allTrees →
            sampleWithReplacement (pcfgChildWeight p) x.1 b₁ =
              (parseTreeWeight p b₁ : ℝ≥0∞) / (insideWeight p x.1 : ℝ≥0∞)) ∧
          (insideWeight p x.2 ≠ 0 → ∀ {b₂}, b₂ ∈ x.2.allTrees →
            sampleWithReplacement (pcfgChildWeight p) x.2 b₂ =
              (parseTreeWeight p b₂ : ℝ≥0∞) / (insideWeight p x.2 : ℝ≥0∞))
    | [], _, _, h => by cases h
    | (l, t) :: rest, hsub, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hlt := hsub (l, t) List.mem_cons_self
        exact ⟨sampleWithReplacement_pcfg_apply_of_mem p l hlt.1,
          sampleWithReplacement_pcfg_apply_of_mem p t hlt.2⟩
      · exact sampleWithReplacement_pcfg_list p rest
          (fun y hy ↦ hsub y (List.mem_cons_of_mem _ hy)) x hx'
end

end Papers.arxiv_2408_01849
