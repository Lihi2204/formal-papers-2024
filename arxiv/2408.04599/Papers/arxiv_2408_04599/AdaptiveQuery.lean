module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import PaperLib.Probability.Percolation.GraphPercolation

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Measure-Preserving Adaptive Edge-Query Bijections

This module formalizes the generic measure-preserving adaptive edge-query policy framework (in
both one-coordinate and two-coordinate forms) used to analyze modified breadth-first search
explorations in Diskin–Krivelevich (`arXiv:2408.04599`):

1. **One-coordinate adaptive edge-query policies**:
   `Papers.arxiv_2408_04599.AdaptiveQueryPolicy`, sequential edge selection
   (`askedSeq`, `querySeq`, `queryEquiv`), forward reconstruction (`runState`, `runFromBits`), bit
   extraction (`extractBits`), the bundled bijection `adaptiveQueryEquiv`, measure preservation
   `measurePreserving_runFromBits`, and prefix binomial count projection
   `measureReal_prefix_count_le`.
2. **Two-coordinate adaptive edge-query policies**:
   `Papers.arxiv_2408_04599.AdaptiveQueryPolicy2` (`askedSeq2`, `querySeq2`,
   `queryEquiv2`, `runState2`, `runFromBits2`, `extractBits2`, `adaptiveQueryEquiv2`,
   `measurePreserving_runFromBits2`) for double-exposure percolation arguments.
3. **Deterministic unasked-edge fallback**:
   `Papers.arxiv_2408_04599.defaultUnaskedEdge`.

## Main declarations

- `Papers.arxiv_2408_04599.AdaptiveQueryPolicy`,
  `Papers.arxiv_2408_04599.askedSeq`,
  `Papers.arxiv_2408_04599.querySeq`,
  `Papers.arxiv_2408_04599.queryEquiv`,
  `Papers.arxiv_2408_04599.extractBits`,
  `Papers.arxiv_2408_04599.runState`,
  `Papers.arxiv_2408_04599.runFromBits`,
  `Papers.arxiv_2408_04599.adaptiveQueryEquiv`,
  `Papers.arxiv_2408_04599.card_true_runFromBits`,
  `Papers.arxiv_2408_04599.measurePreserving_runFromBits`,
  `Papers.arxiv_2408_04599.measureReal_prefix_count_le`.
- `Papers.arxiv_2408_04599.AdaptiveQueryPolicy2`,
  `Papers.arxiv_2408_04599.askedSeq2`,
  `Papers.arxiv_2408_04599.querySeq2`,
  `Papers.arxiv_2408_04599.queryEquiv2`,
  `Papers.arxiv_2408_04599.extractBits2`,
  `Papers.arxiv_2408_04599.runState2`,
  `Papers.arxiv_2408_04599.runFromBits2`,
  `Papers.arxiv_2408_04599.adaptiveQueryEquiv2`,
  `Papers.arxiv_2408_04599.measurePreserving_runFromBits2`.
- `Papers.arxiv_2408_04599.defaultUnaskedEdge`,
  `Papers.arxiv_2408_04599.defaultUnaskedEdge_not_mem`.

## Source correspondence

- Supports the modified BFS, Lemma `\label{l: gap statement}`, Lemma
  `\label{l: large components are well spread}`, and the two-stage BFS proof of Lemma
  `\label{l: uniqueness}` in `main.tex` (`arXiv:2408.04599`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open SimpleGraph

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

/-! ### Private Generic Query Core -/

section CoreProofs

private structure CorePolicy (E β : Type*) [Fintype E] [DecidableEq E] where
  choose : Finset E → (E → β) → E
  congr : ∀ asked f₁ f₂, (∀ e ∈ asked, f₁ e = f₂ e) → choose asked f₁ = choose asked f₂
  not_mem : ∀ asked f, asked ≠ Finset.univ → choose asked f ∉ asked

private def coreAsked {E β : Type*} [Fintype E] [DecidableEq E]
    (p : CorePolicy E β) (f : E → β) : ℕ → Finset E
  | 0 => ∅
  | k + 1 => insert (p.choose (coreAsked p f k) f) (coreAsked p f k)

private def coreSeq {E β : Type*} [Fintype E] [DecidableEq E]
    (p : CorePolicy E β) (f : E → β) (t : Fin (Fintype.card E)) : E :=
  p.choose (coreAsked p f t.1) f

private lemma coreAsked_mono {E β : Type*} [Fintype E] [DecidableEq E]
    (p : CorePolicy E β) (f : E → β) : Monotone (coreAsked p f) :=
  monotone_nat_of_le_succ fun _ ↦ Finset.subset_insert _ _

private lemma card_coreAsked {E β : Type*} [Fintype E] [DecidableEq E]
    (p : CorePolicy E β) (f : E → β) : ∀ k ≤ Fintype.card E, (coreAsked p f k).card = k
  | 0, _ => by simp [coreAsked]
  | k + 1, hk => by
    have hc := card_coreAsked p f k (Nat.le_of_succ_le hk)
    have hne : coreAsked p f k ≠ Finset.univ := fun h ↦ by
      have h1 : (coreAsked p f k).card = Fintype.card E := by rw [h, Finset.card_univ]
      omega
    rw [coreAsked, Finset.card_insert_of_notMem (p.not_mem _ f hne), hc]

private lemma coreSeq_not_mem {E β : Type*} [Fintype E] [DecidableEq E]
    (p : CorePolicy E β) (f : E → β) (t : Fin (Fintype.card E)) :
    coreSeq p f t ∉ coreAsked p f t.1 := by
  have hc := card_coreAsked p f t.1 t.2.le
  exact p.not_mem _ f fun h ↦ by
    have h1 : (coreAsked p f t.1).card = Fintype.card E := by rw [h, Finset.card_univ]
    omega

private lemma coreSeq_injective {E β : Type*} [Fintype E] [DecidableEq E]
    (p : CorePolicy E β) (f : E → β) : Function.Injective (coreSeq p f) := by
  intro i j hij; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact coreSeq_not_mem p f j
      (hij ▸ coreAsked_mono p f (Nat.succ_le_of_lt hlt) (Finset.mem_insert_self _ _))
  · exact coreSeq_not_mem p f i
      (hij.symm ▸ coreAsked_mono p f (Nat.succ_le_of_lt hlt) (Finset.mem_insert_self _ _))

private def coreRunState {E β : Type*} [Fintype E] [DecidableEq E] [Inhabited β]
    (p : CorePolicy E β) (X : Fin (Fintype.card E) → β) : ℕ → Finset E × (E → β)
  | 0 => (∅, fun _ ↦ default)
  | k + 1 => if hk : k < Fintype.card E then let st := coreRunState p X k
      let e := p.choose st.1 st.2; (insert e st.1, Function.update st.2 e (X ⟨k, hk⟩))
    else coreRunState p X k

private lemma coreRunState_card {E β : Type*} [Fintype E] [DecidableEq E] [Inhabited β]
    (p : CorePolicy E β) (X : Fin (Fintype.card E) → β) :
    ∀ k ≤ Fintype.card E, (coreRunState p X k).1.card = k
  | 0, _ => by simp [coreRunState]
  | k + 1, hk => by
    have hk_lt : k < Fintype.card E := hk
    have hc := coreRunState_card p X k hk_lt.le
    have hnot := p.not_mem (coreRunState p X k).1 (coreRunState p X k).2 fun h ↦ by
      have h1 : (coreRunState p X k).1.card = Fintype.card E := by rw [h, Finset.card_univ]
      omega
    simp [coreRunState, hk_lt, Finset.card_insert_of_notMem hnot, hc]

private lemma coreRunState_agree {E β : Type*} [Fintype E] [DecidableEq E] [Inhabited β]
    (p : CorePolicy E β) (X : Fin (Fintype.card E) → β) {k : ℕ} :
    ∀ j, k ≤ j → j ≤ Fintype.card E →
      (coreRunState p X k).1 ⊆ (coreRunState p X j).1 ∧
        ∀ e ∈ (coreRunState p X k).1, (coreRunState p X j).2 e = (coreRunState p X k).2 e := by
  intro j hkj hj; induction j with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkj
    exact ⟨Finset.Subset.rfl, fun _ _ ↦ rfl⟩
  | succ j ih =>
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · exact ⟨Finset.Subset.rfl, fun _ _ ↦ rfl⟩
    · obtain ⟨hsub, hagree⟩ := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hj)
      have hj_lt : j < Fintype.card E := hj; have hc := coreRunState_card p X j hj_lt.le
      have hnot := p.not_mem (coreRunState p X j).1 (coreRunState p X j).2 fun h ↦ by
        have h1 : (coreRunState p X j).1.card = Fintype.card E := by rw [h, Finset.card_univ]
        omega
      simp only [coreRunState, hj_lt, ↓reduceDIte]
      refine ⟨hsub.trans (Finset.subset_insert _ _), fun e he ↦ ?_⟩
      have hne : e ≠ p.choose (coreRunState p X j).1 (coreRunState p X j).2 :=
        fun heq ↦ hnot (heq ▸ hsub he)
      rw [Function.update_of_ne hne, hagree e he]

private lemma coreRunState_asked_eq {E β : Type*} [Fintype E] [DecidableEq E] [Inhabited β]
    (p : CorePolicy E β) (X : Fin (Fintype.card E) → β) :
    ∀ k ≤ Fintype.card E,
      (coreRunState p X k).1 = coreAsked p (coreRunState p X (Fintype.card E)).2 k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk_lt : k < Fintype.card E := hk; have hih := coreRunState_asked_eq p X k hk_lt.le
    have hagree := (coreRunState_agree p X (Fintype.card E) hk_lt.le le_rfl).2
    have hch : p.choose (coreRunState p X k).1 (coreRunState p X k).2 =
        p.choose (coreAsked p (coreRunState p X (Fintype.card E)).2 k)
          (coreRunState p X (Fintype.card E)).2 := by
      rw [← hih]; exact p.congr _ _ _ fun e he ↦ (hagree e he).symm
    simp only [coreRunState, hk_lt, ↓reduceDIte, coreAsked]; rw [hch, hih]

private lemma coreExtract_coreRun {E β : Type*} [Fintype E] [DecidableEq E] [Inhabited β]
    (p : CorePolicy E β) (X : Fin (Fintype.card E) → β) (t : Fin (Fintype.card E)) :
    (coreRunState p X (Fintype.card E)).2
      (coreSeq p (coreRunState p X (Fintype.card E)).2 t) = X t := by
  have hasked := coreRunState_asked_eq p X t.1 t.2.le
  have hagree := (coreRunState_agree p X (Fintype.card E) t.2.le le_rfl).2
  have hch : coreSeq p (coreRunState p X (Fintype.card E)).2 t =
      p.choose (coreRunState p X t.1).1 (coreRunState p X t.1).2 := by
    rw [coreSeq, ← hasked]; exact p.congr _ _ _ fun e he ↦ hagree e he
  have hmem : coreSeq p (coreRunState p X (Fintype.card E)).2 t ∈
      (coreRunState p X (t.1 + 1)).1 := by
    simp only [coreRunState, t.2, ↓reduceDIte, hch, Finset.mem_insert, true_or]
  rw [(coreRunState_agree p X (Fintype.card E) t.2 le_rfl).2 _ hmem]; simp [coreRunState, t.2, hch]

private lemma coreRunState_of_extract {E β : Type*} [Fintype E] [DecidableEq E] [Inhabited β]
    (p : CorePolicy E β) (f : E → β) :
    ∀ k ≤ Fintype.card E,
      (coreRunState p (fun t ↦ f (coreSeq p f t)) k).1 = coreAsked p f k ∧
        ∀ e ∈ coreAsked p f k, (coreRunState p (fun t ↦ f (coreSeq p f t)) k).2 e = f e
  | 0, _ => ⟨rfl, fun _ h ↦ by simp [coreAsked] at h⟩
  | k + 1, hk => by
    have hk_lt : k < Fintype.card E := hk; obtain ⟨hasked, hagree⟩ :=
      coreRunState_of_extract p f k hk_lt.le
    have hch : p.choose (coreRunState p (fun t ↦ f (coreSeq p f t)) k).1
        (coreRunState p (fun t ↦ f (coreSeq p f t)) k).2 = coreSeq p f ⟨k, hk_lt⟩ := by
      rw [hasked, coreSeq]; exact p.congr _ _ _ hagree
    have hnot := coreSeq_not_mem p f ⟨k, hk_lt⟩
    simp only [coreRunState, hk_lt, ↓reduceDIte, coreAsked]; rw [hch, hasked]
    refine ⟨rfl, fun e he ↦ ?_⟩; simp only [coreSeq] at hnot ⊢
    rcases Finset.mem_insert.mp he with rfl | he_prev
    · simp
    · have hne : e ≠ p.choose (coreAsked p f k) f := fun heq ↦ hnot (heq ▸ he_prev)
      rw [Function.update_of_ne hne]; exact hagree e he_prev

private lemma coreRun_coreExtract {E β : Type*} [Fintype E] [DecidableEq E] [Inhabited β]
    (p : CorePolicy E β) (f : E → β) :
    (coreRunState p (fun t ↦ f (coreSeq p f t)) (Fintype.card E)).2 = f := by
  have huniv := Finset.eq_univ_of_card _ (card_coreAsked p f (Fintype.card E) le_rfl)
  ext e; exact (coreRunState_of_extract p f (Fintype.card E) le_rfl).2 e (huniv ▸ Finset.mem_univ e)

end CoreProofs

/-! ### One-Coordinate Adaptive Edge-Query Bijections -/

section AdaptiveQueryPolicy

/-- Adaptive edge-query policy on `E`, choosing the next unqueried edge from `asked` and
`ω` restricted to `asked`. -/
structure AdaptiveQueryPolicy (E : Type*) [Fintype E] [DecidableEq E] where
  /-- Edge selected next given `asked` and `ω`. -/
  chooseEdge : Finset E → (E → Bool) → E
  /-- Dependence only on `ω` restricted to `asked`. -/
  chooseEdge_congr : ∀ asked ω₁ ω₂, (∀ e ∈ asked, ω₁ e = ω₂ e) →
    chooseEdge asked ω₁ = chooseEdge asked ω₂
  /-- Freshness whenever `asked ≠ Finset.univ`. -/
  chooseEdge_not_mem : ∀ asked ω, asked ≠ Finset.univ → chooseEdge asked ω ∉ asked

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Prefix set of edges queried by `policy` under `ω` after `k` steps. -/
def askedSeq (policy : AdaptiveQueryPolicy E) (ω : E → Bool) : ℕ → Finset E
  | 0 => ∅
  | k + 1 => insert (policy.chooseEdge (askedSeq policy ω k) ω) (askedSeq policy ω k)

@[simp, grind =] theorem askedSeq_zero (policy : AdaptiveQueryPolicy E) (ω : E → Bool) :
    askedSeq policy ω 0 = ∅ := rfl

@[simp, grind =] theorem askedSeq_succ (policy : AdaptiveQueryPolicy E) (ω : E → Bool) (k : ℕ) :
    askedSeq policy ω (k + 1) =
      insert (policy.chooseEdge (askedSeq policy ω k) ω) (askedSeq policy ω k) := rfl

/-- Sequence of `Fintype.card E` edges queried by `policy` under `ω`. -/
def querySeq (policy : AdaptiveQueryPolicy E) (ω : E → Bool) (t : Fin (Fintype.card E)) : E :=
  policy.chooseEdge (askedSeq policy ω t.1) ω

/-- Definitional expansion of `querySeq`. -/
theorem querySeq_def (policy : AdaptiveQueryPolicy E) (ω : E → Bool) (t : Fin (Fintype.card E)) :
    querySeq policy ω t = policy.chooseEdge (askedSeq policy ω t.1) ω := rfl

private def AdaptiveQueryPolicy.toCore (p : AdaptiveQueryPolicy E) : CorePolicy E Bool :=
  ⟨p.chooseEdge, p.chooseEdge_congr, p.chooseEdge_not_mem⟩

private lemma askedSeq_eq_core (p : AdaptiveQueryPolicy E) (ω : E → Bool) :
    ∀ k, askedSeq p ω k = coreAsked p.toCore ω k
  | 0 => rfl
  | k + 1 => by simp [askedSeq, coreAsked, askedSeq_eq_core p ω k, AdaptiveQueryPolicy.toCore]

private lemma querySeq_eq_core (p : AdaptiveQueryPolicy E) (ω : E → Bool) :
    querySeq p ω = coreSeq p.toCore ω := by
  ext t; simp [querySeq, coreSeq, askedSeq_eq_core, AdaptiveQueryPolicy.toCore]

/-- The edge query sequence `querySeq policy ω` is injective. -/
theorem querySeq_injective (policy : AdaptiveQueryPolicy E) (ω : E → Bool) :
    Function.Injective (querySeq policy ω) := by
  rw [querySeq_eq_core]; exact coreSeq_injective policy.toCore ω

/-- The edge query sequence `querySeq policy ω` is bijective. -/
theorem querySeq_bijective (policy : AdaptiveQueryPolicy E) (ω : E → Bool) :
    Function.Bijective (querySeq policy ω) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨querySeq_injective policy ω, by simp⟩

/-- Bundled equivalence `Fin (Fintype.card E) ≃ E` ordering the edges queried under `ω`. -/
noncomputable def queryEquiv (policy : AdaptiveQueryPolicy E) (ω : E → Bool) :
    Fin (Fintype.card E) ≃ E := Equiv.ofBijective _ (querySeq_bijective policy ω)

@[simp, grind =] theorem coe_queryEquiv (policy : AdaptiveQueryPolicy E) (ω : E → Bool) :
    (queryEquiv policy ω : Fin (Fintype.card E) → E) = querySeq policy ω := rfl

/-- Extracts the sequential query answer bits from an edge configuration `ω`. -/
def extractBits (policy : AdaptiveQueryPolicy E) (ω : E → Bool) :
    Fin (Fintype.card E) → Bool := fun t ↦ ω (querySeq policy ω t)

/-- Definitional expansion of `extractBits`. -/
theorem extractBits_def (policy : AdaptiveQueryPolicy E) (ω : E → Bool) :
    extractBits policy ω = fun t ↦ ω (querySeq policy ω t) := rfl

@[simp, grind =] theorem extractBits_apply_eq (policy : AdaptiveQueryPolicy E) (ω : E → Bool)
    (t : Fin (Fintype.card E)) : extractBits policy ω t = ω (querySeq policy ω t) := rfl

/-- Intermediate state `(asked, ω_k)` when reconstructing an edge configuration from bits `X`. -/
def runState (policy : AdaptiveQueryPolicy E) (X : Fin (Fintype.card E) → Bool) :
    ℕ → Finset E × (E → Bool)
  | 0 => (∅, fun _ ↦ false)
  | k + 1 => if hk : k < Fintype.card E then let st := runState policy X k
      let e := policy.chooseEdge st.1 st.2; (insert e st.1, Function.update st.2 e (X ⟨k, hk⟩))
    else runState policy X k

@[simp, grind =] theorem runState_zero (policy : AdaptiveQueryPolicy E)
    (X : Fin (Fintype.card E) → Bool) :
    runState policy X 0 = (∅, fun _ ↦ false) := rfl

@[simp, grind =] theorem runState_succ (policy : AdaptiveQueryPolicy E)
    (X : Fin (Fintype.card E) → Bool) (k : ℕ) :
    runState policy X (k + 1) =
      if hk : k < Fintype.card E then
        let st := runState policy X k
        let e := policy.chooseEdge st.1 st.2
        (insert e st.1, Function.update st.2 e (X ⟨k, hk⟩))
      else runState policy X k := rfl

/-- Constructs the edge configuration on `E` determined by sequential query outcomes `X`. -/
def runFromBits (policy : AdaptiveQueryPolicy E) (X : Fin (Fintype.card E) → Bool) : E → Bool :=
  (runState policy X (Fintype.card E)).2

/-- Definitional expansion of `runFromBits`. -/
theorem runFromBits_def (policy : AdaptiveQueryPolicy E) (X : Fin (Fintype.card E) → Bool) :
    runFromBits policy X = (runState policy X (Fintype.card E)).2 := rfl

private lemma runState_eq_core (p : AdaptiveQueryPolicy E) (X : Fin (Fintype.card E) → Bool) :
    ∀ k, runState p X k = coreRunState p.toCore X k
  | 0 => rfl
  | k + 1 => by
    by_cases hk : k < Fintype.card E <;>
      simp [runState, coreRunState, hk, runState_eq_core p X k, AdaptiveQueryPolicy.toCore]

/-- Extracting query bits from `runFromBits policy X` recovers `X`. -/
@[simp, grind =] theorem extractBits_runFromBits (policy : AdaptiveQueryPolicy E)
    (X : Fin (Fintype.card E) → Bool) : extractBits policy (runFromBits policy X) = X := by
  ext t; rw [extractBits_apply_eq, runFromBits_def, runState_eq_core, querySeq_eq_core]
  exact coreExtract_coreRun policy.toCore X t

/-- Running `policy` on extracted bits recovers the original edge configuration `ω`. -/
@[simp, grind =] theorem runFromBits_extractBits (policy : AdaptiveQueryPolicy E) (ω : E → Bool) :
    runFromBits policy (extractBits policy ω) = ω := by
  rw [runFromBits_def, runState_eq_core]
  simpa [extractBits_def, querySeq_eq_core] using coreRun_coreExtract policy.toCore ω

/-- Bundled equivalence `(Fin (Fintype.card E) → Bool) ≃ (E → Bool)` induced by `policy`. -/
def adaptiveQueryEquiv (policy : AdaptiveQueryPolicy E) :
    (Fin (Fintype.card E) → Bool) ≃ (E → Bool) where
  toFun := runFromBits policy; invFun := extractBits policy
  left_inv := extractBits_runFromBits policy; right_inv := runFromBits_extractBits policy

@[simp, grind =] theorem adaptiveQueryEquiv_apply (policy : AdaptiveQueryPolicy E)
    (X : Fin (Fintype.card E) → Bool) : adaptiveQueryEquiv policy X = runFromBits policy X := rfl

@[simp, grind =] theorem adaptiveQueryEquiv_symm_apply (policy : AdaptiveQueryPolicy E)
    (ω : E → Bool) : (adaptiveQueryEquiv policy).symm ω = extractBits policy ω := rfl

/-- `runFromBits policy` preserves the number of `true` entries. -/
theorem card_true_runFromBits (policy : AdaptiveQueryPolicy E) (X : Fin (Fintype.card E) → Bool) :
    (Finset.univ.filter fun e ↦ runFromBits policy X e = true).card =
      (Finset.univ.filter fun t ↦ X t = true).card := by
  let q := queryEquiv policy (runFromBits policy X); symm
  refine Finset.card_bij (fun t _ ↦ q t) (fun t ht ↦ ?_)
    (fun _ _ _ _ h ↦ q.injective h) (fun e he ↦ ⟨q.symm e, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have hq : runFromBits policy X (q t) = extractBits policy (runFromBits policy X) t := rfl
    rw [hq, extractBits_runFromBits]; exact ht
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have hq : extractBits policy (runFromBits policy X) (q.symm e) =
        runFromBits policy X (q (q.symm e)) := rfl
    rw [extractBits_runFromBits] at hq; simpa [hq] using he

/-- `runFromBits policy` is measure-preserving from `bernoulliHomMeasure (Fin (Fintype.card E)) p`
to `bernoulliHomMeasure E p`. -/
theorem measurePreserving_runFromBits (policy : AdaptiveQueryPolicy E) (p : unitInterval) :
    MeasurePreserving (runFromBits policy)
      (bernoulliHomMeasure (Fin (Fintype.card E)) p) (bernoulliHomMeasure E p) := by
  have hm : Measurable (runFromBits policy) := fun s _ ↦ by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  refine ⟨hm, Measure.ext_of_singleton fun ω ↦ ?_⟩
  have hpre : runFromBits policy ⁻¹' {ω} = {extractBits policy ω} := by
    ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, extractBits_runFromBits], fun h ↦ by rw [h, runFromBits_extractBits]⟩
  rw [Measure.map_apply hm (measurableSet_singleton ω), hpre, bernoulliHomMeasure_def,
    bernoulliHomMeasure_def, bernoulliProdMeasure_singleton, bernoulliProdMeasure_singleton]
  exact Fintype.prod_equiv (queryEquiv policy ω) _ _ fun t ↦ by
    simp only [coe_queryEquiv, extractBits_apply_eq]; rfl

/-- The `bernoulliHomMeasure (Fin M) p`-probability that at most `k` of the first `N ≤ M` bits
are `true` equals the corresponding `bernoulliHomMeasure (Fin N) p`-probability. -/
theorem measureReal_prefix_count_le {M N : ℕ} (p : unitInterval) (hN : N ≤ M) (k : ℕ) :
    (bernoulliHomMeasure (Fin M) p).real
        {X | (Finset.univ.filter fun i : Fin N ↦
          X ⟨i.1, Nat.lt_of_lt_of_le i.2 hN⟩ = true).card ≤ k} =
      (bernoulliHomMeasure (Fin N) p).real
        {Y | (Finset.univ.filter fun i : Fin N ↦ Y i = true).card ≤ k} := by
  let g : Fin N → Fin M := fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hN⟩
  have hg : Function.Injective g := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hm : Measurable (fun X : Fin M → Bool ↦ fun i : Fin N ↦ X (g i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (g i)
  have hmeas : MeasurableSet
      {Y : Fin N → Bool | (Finset.univ.filter fun i : Fin N ↦ Y i = true).card ≤ k} := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  rw [← map_precomp_bernoulliHomMeasure hg p, map_measureReal_apply hm hmeas]; rfl

/-- Deterministic fallback edge outside `asked` when `asked ≠ Finset.univ`. -/
noncomputable def defaultUnaskedEdge [Nonempty E] (asked : Finset E) : E := by
  classical exact if h : (Finset.univ \ asked).Nonempty then h.choose else Classical.arbitrary E

/-- `defaultUnaskedEdge asked` does not belong to `asked` whenever `asked ≠ Finset.univ`. -/
theorem defaultUnaskedEdge_not_mem [Nonempty E] {asked : Finset E} (hasked : asked ≠ Finset.univ) :
    defaultUnaskedEdge asked ∉ asked := by
  classical
  have hne : (Finset.univ \ asked).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun hsub ↦ hasked (Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x))
  simp only [defaultUnaskedEdge, hne, ↓reduceDIte]
  exact (Finset.mem_sdiff.mp hne.choose_spec).2

end AdaptiveQueryPolicy

/-! ### Two-Coordinate Adaptive Edge-Query Bijections -/

section AdaptiveQueryPolicy2

/-- Two-coordinate adaptive edge-query policy on `E`. -/
structure AdaptiveQueryPolicy2 (E : Type*) [Fintype E] [DecidableEq E] where
  /-- Edge selected next given `asked` and `(ω₁, ω₂)`. -/
  chooseEdge : Finset E → (E → Bool) → (E → Bool) → E
  /-- Dependence only on `(ω₁, ω₂)` restricted to `asked`. -/
  chooseEdge_congr : ∀ asked ω₁ ω₁' ω₂ ω₂',
    (∀ e ∈ asked, ω₁ e = ω₁' e) → (∀ e ∈ asked, ω₂ e = ω₂' e) →
      chooseEdge asked ω₁ ω₂ = chooseEdge asked ω₁' ω₂'
  /-- Freshness whenever `asked ≠ Finset.univ`. -/
  chooseEdge_not_mem : ∀ asked ω₁ ω₂, asked ≠ Finset.univ → chooseEdge asked ω₁ ω₂ ∉ asked

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Prefix set of edges queried by a two-coordinate policy under `z = (ω₁, ω₂)` after `k` steps. -/
def askedSeq2 (policy : AdaptiveQueryPolicy2 E) (z : (E → Bool) × (E → Bool)) : ℕ → Finset E
  | 0 => ∅
  | k + 1 => insert (policy.chooseEdge (askedSeq2 policy z k) z.1 z.2) (askedSeq2 policy z k)

@[simp, grind =] theorem askedSeq2_zero (policy : AdaptiveQueryPolicy2 E)
    (z : (E → Bool) × (E → Bool)) : askedSeq2 policy z 0 = ∅ := rfl

@[simp, grind =] theorem askedSeq2_succ (policy : AdaptiveQueryPolicy2 E)
    (z : (E → Bool) × (E → Bool)) (k : ℕ) :
    askedSeq2 policy z (k + 1) =
      insert (policy.chooseEdge (askedSeq2 policy z k) z.1 z.2) (askedSeq2 policy z k) := rfl

/-- Sequence of `Fintype.card E` edges queried by a two-coordinate policy under `(ω₁, ω₂)`. -/
def querySeq2 (policy : AdaptiveQueryPolicy2 E) (z : (E → Bool) × (E → Bool))
    (t : Fin (Fintype.card E)) : E := policy.chooseEdge (askedSeq2 policy z t.1) z.1 z.2

/-- Definitional expansion of `querySeq2`. -/
theorem querySeq2_def (policy : AdaptiveQueryPolicy2 E) (z : (E → Bool) × (E → Bool))
    (t : Fin (Fintype.card E)) :
    querySeq2 policy z t = policy.chooseEdge (askedSeq2 policy z t.1) z.1 z.2 := rfl

private def AdaptiveQueryPolicy2.toCore (p : AdaptiveQueryPolicy2 E) :
    CorePolicy E (Bool × Bool) where
  choose asked f := p.chooseEdge asked (fun e ↦ (f e).1) (fun e ↦ (f e).2)
  congr asked _ _ h := p.chooseEdge_congr asked _ _ _ _
    (fun e he ↦ congrArg Prod.fst (h e he)) (fun e he ↦ congrArg Prod.snd (h e he))
  not_mem asked _ h := p.chooseEdge_not_mem asked _ _ h

private lemma askedSeq2_eq_core (p : AdaptiveQueryPolicy2 E) (z : (E → Bool) × (E → Bool)) :
    ∀ k, askedSeq2 p z k = coreAsked p.toCore (fun e ↦ (z.1 e, z.2 e)) k
  | 0 => rfl
  | k + 1 => by simp [askedSeq2, coreAsked, askedSeq2_eq_core p z k, AdaptiveQueryPolicy2.toCore]

private lemma querySeq2_eq_core (p : AdaptiveQueryPolicy2 E) (z : (E → Bool) × (E → Bool)) :
    querySeq2 p z = coreSeq p.toCore (fun e ↦ (z.1 e, z.2 e)) := by
  ext t; simp [querySeq2, coreSeq, askedSeq2_eq_core, AdaptiveQueryPolicy2.toCore]

/-- The two-coordinate query sequence `querySeq2 policy z` is injective. -/
theorem querySeq2_injective (policy : AdaptiveQueryPolicy2 E) (z : (E → Bool) × (E → Bool)) :
    Function.Injective (querySeq2 policy z) := by
  rw [querySeq2_eq_core]; exact coreSeq_injective policy.toCore _

/-- The two-coordinate query sequence `querySeq2 policy z` is bijective. -/
theorem querySeq2_bijective (policy : AdaptiveQueryPolicy2 E) (z : (E → Bool) × (E → Bool)) :
    Function.Bijective (querySeq2 policy z) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨querySeq2_injective policy z, by simp⟩

/-- Bundled equivalence `Fin (Fintype.card E) ≃ E` ordering the edges queried by `policy`. -/
noncomputable def queryEquiv2 (policy : AdaptiveQueryPolicy2 E) (z : (E → Bool) × (E → Bool)) :
    Fin (Fintype.card E) ≃ E := Equiv.ofBijective _ (querySeq2_bijective policy z)

@[simp, grind =] theorem coe_queryEquiv2 (policy : AdaptiveQueryPolicy2 E)
    (z : (E → Bool) × (E → Bool)) :
    (queryEquiv2 policy z : Fin (Fintype.card E) → E) = querySeq2 policy z := rfl

/-- Extracts the pair of sequential query answer bitstreams from `z : (E → Bool) × (E → Bool)`. -/
def extractBits2 (policy : AdaptiveQueryPolicy2 E) (z : (E → Bool) × (E → Bool)) :
    (Fin (Fintype.card E) → Bool) × (Fin (Fintype.card E) → Bool) :=
  (fun t ↦ z.1 (querySeq2 policy z t), fun t ↦ z.2 (querySeq2 policy z t))

/-- Definitional expansion of `extractBits2`. -/
theorem extractBits2_def (policy : AdaptiveQueryPolicy2 E) (z : (E → Bool) × (E → Bool)) :
    extractBits2 policy z =
      (fun t ↦ z.1 (querySeq2 policy z t), fun t ↦ z.2 (querySeq2 policy z t)) := rfl

@[simp, grind =] theorem extractBits2_fst_apply_eq (policy : AdaptiveQueryPolicy2 E)
    (z : (E → Bool) × (E → Bool)) (t : Fin (Fintype.card E)) :
    (extractBits2 policy z).1 t = z.1 (querySeq2 policy z t) := rfl

@[simp, grind =] theorem extractBits2_snd_apply_eq (policy : AdaptiveQueryPolicy2 E)
    (z : (E → Bool) × (E → Bool)) (t : Fin (Fintype.card E)) :
    (extractBits2 policy z).2 t = z.2 (querySeq2 policy z t) := rfl

/-- Intermediate state `(asked, ω₁_k, ω₂_k)` reconstructing two-coordinate configurations. -/
def runState2 (policy : AdaptiveQueryPolicy2 E)
    (Z : (Fin (Fintype.card E) → Bool) × (Fin (Fintype.card E) → Bool)) :
    ℕ → Finset E × (E → Bool) × (E → Bool)
  | 0 => (∅, fun _ ↦ false, fun _ ↦ false)
  | k + 1 => if hk : k < Fintype.card E then let st := runState2 policy Z k
      let e := policy.chooseEdge st.1 st.2.1 st.2.2
      (insert e st.1, Function.update st.2.1 e (Z.1 ⟨k, hk⟩),
        Function.update st.2.2 e (Z.2 ⟨k, hk⟩))
    else runState2 policy Z k

@[simp, grind =] theorem runState2_zero (policy : AdaptiveQueryPolicy2 E)
    (Z : (Fin (Fintype.card E) → Bool) × (Fin (Fintype.card E) → Bool)) :
    runState2 policy Z 0 = (∅, fun _ ↦ false, fun _ ↦ false) := rfl

@[simp, grind =] theorem runState2_succ (policy : AdaptiveQueryPolicy2 E)
    (Z : (Fin (Fintype.card E) → Bool) × (Fin (Fintype.card E) → Bool)) (k : ℕ) :
    runState2 policy Z (k + 1) =
      if hk : k < Fintype.card E then
        let st := runState2 policy Z k
        let e := policy.chooseEdge st.1 st.2.1 st.2.2
        (insert e st.1, Function.update st.2.1 e (Z.1 ⟨k, hk⟩),
          Function.update st.2.2 e (Z.2 ⟨k, hk⟩))
      else runState2 policy Z k := rfl

/-- Constructs the pair of edge configurations on `E` determined by bitstreams `Z`. -/
def runFromBits2 (policy : AdaptiveQueryPolicy2 E)
    (Z : (Fin (Fintype.card E) → Bool) × (Fin (Fintype.card E) → Bool)) :
    (E → Bool) × (E → Bool) := (runState2 policy Z (Fintype.card E)).2

/-- Definitional expansion of `runFromBits2`. -/
theorem runFromBits2_def (policy : AdaptiveQueryPolicy2 E)
    (Z : (Fin (Fintype.card E) → Bool) × (Fin (Fintype.card E) → Bool)) :
    runFromBits2 policy Z = (runState2 policy Z (Fintype.card E)).2 := rfl

private lemma runState2_eq_core (p : AdaptiveQueryPolicy2 E)
    (Z : (Fin (Fintype.card E) → Bool) × (Fin (Fintype.card E) → Bool)) :
    ∀ k, (runState2 p Z k).1 = (coreRunState p.toCore (fun t ↦ (Z.1 t, Z.2 t)) k).1 ∧
      ∀ e, ((runState2 p Z k).2.1 e, (runState2 p Z k).2.2 e) =
        (coreRunState p.toCore (fun t ↦ (Z.1 t, Z.2 t)) k).2 e
  | 0 => ⟨rfl, fun _ ↦ rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := runState2_eq_core p Z k
    by_cases hk : k < Fintype.card E
    · have hch : p.toCore.choose (coreRunState p.toCore (fun t ↦ (Z.1 t, Z.2 t)) k).1
            (coreRunState p.toCore (fun t ↦ (Z.1 t, Z.2 t)) k).2 =
          p.chooseEdge (runState2 p Z k).1 (runState2 p Z k).2.1 (runState2 p Z k).2.2 := by
        rw [← h1]
        exact p.chooseEdge_congr _ _ _ _ _ (fun e _ ↦ (congrArg Prod.fst (h2 e)).symm)
          (fun e _ ↦ (congrArg Prod.snd (h2 e)).symm)
      simp only [runState2, coreRunState, hk, ↓reduceDIte]
      have h1' := h1
      rw [hch]
      refine ⟨by rw [h1'], fun e ↦ ?_⟩
      by_cases he : e = p.chooseEdge (runState2 p Z k).1 (runState2 p Z k).2.1 (runState2 p Z k).2.2
      · subst he; simp
      · simp [Function.update_of_ne he, h2 e]
    · simp [runState2, coreRunState, hk, h1, h2]

/-- Extracting two-coordinate bits from `runFromBits2 policy Z` recovers `Z`. -/
@[simp, grind =] theorem extractBits2_runFromBits2 (policy : AdaptiveQueryPolicy2 E)
    (Z : (Fin (Fintype.card E) → Bool) × (Fin (Fintype.card E) → Bool)) :
    extractBits2 policy (runFromBits2 policy Z) = Z := by
  have h2 : (fun e ↦ ((runFromBits2 policy Z).1 e, (runFromBits2 policy Z).2 e)) =
      (coreRunState policy.toCore (fun t ↦ (Z.1 t, Z.2 t)) (Fintype.card E)).2 :=
    funext fun e ↦ (runState2_eq_core policy Z (Fintype.card E)).2 e
  have h1 : ∀ t, ((runFromBits2 policy Z).1 (querySeq2 policy (runFromBits2 policy Z) t),
      (runFromBits2 policy Z).2 (querySeq2 policy (runFromBits2 policy Z) t)) = (Z.1 t, Z.2 t) := by
    intro t
    have hc := coreExtract_coreRun policy.toCore (fun i ↦ (Z.1 i, Z.2 i)) t
    have hq : querySeq2 policy (runFromBits2 policy Z) t =
        coreSeq policy.toCore (coreRunState policy.toCore (fun i ↦ (Z.1 i, Z.2 i))
          (Fintype.card E)).2 t := by rw [querySeq2_eq_core, h2]
    have h2e := congrFun h2 (querySeq2 policy (runFromBits2 policy Z) t)
    rw [h2e, hq]; exact hc
  exact Prod.ext (funext fun t ↦ congrArg Prod.fst (h1 t))
    (funext fun t ↦ congrArg Prod.snd (h1 t))

/-- Running `policy` on extracted two-coordinate bits recovers `z`. -/
@[simp, grind =] theorem runFromBits2_extractBits2 (policy : AdaptiveQueryPolicy2 E)
    (z : (E → Bool) × (E → Bool)) : runFromBits2 policy (extractBits2 policy z) = z := by
  have h2 := (runState2_eq_core policy (extractBits2 policy z) (Fintype.card E)).2
  have hc := coreRun_coreExtract policy.toCore (fun e ↦ (z.1 e, z.2 e))
  have hq : (fun t ↦ ((extractBits2 policy z).1 t, (extractBits2 policy z).2 t)) =
      fun t ↦ (z.1 (coreSeq policy.toCore (fun e ↦ (z.1 e, z.2 e)) t),
        z.2 (coreSeq policy.toCore (fun e ↦ (z.1 e, z.2 e)) t)) := by
    ext t <;> simp [extractBits2_def, querySeq2_eq_core]
  rw [← hq] at hc
  rw [runFromBits2_def]
  exact Prod.ext
    (funext fun e ↦ congrArg Prod.fst ((h2 e).trans (congrFun hc e)))
    (funext fun e ↦ congrArg Prod.snd ((h2 e).trans (congrFun hc e)))

/-- Bundled two-coordinate adaptive query equivalence. -/
def adaptiveQueryEquiv2 (policy : AdaptiveQueryPolicy2 E) :
    ((Fin (Fintype.card E) → Bool) × (Fin (Fintype.card E) → Bool)) ≃
      ((E → Bool) × (E → Bool)) where
  toFun := runFromBits2 policy; invFun := extractBits2 policy
  left_inv := extractBits2_runFromBits2 policy; right_inv := runFromBits2_extractBits2 policy

@[simp, grind =] theorem adaptiveQueryEquiv2_apply (policy : AdaptiveQueryPolicy2 E)
    (Z : (Fin (Fintype.card E) → Bool) × (Fin (Fintype.card E) → Bool)) :
    adaptiveQueryEquiv2 policy Z = runFromBits2 policy Z := rfl

@[simp, grind =] theorem adaptiveQueryEquiv2_symm_apply (policy : AdaptiveQueryPolicy2 E)
    (z : (E → Bool) × (E → Bool)) :
    (adaptiveQueryEquiv2 policy).symm z = extractBits2 policy z := rfl

private lemma measurableSet_of_finite_prod_bool {α β : Type*} [Finite α] [Finite β]
    (A : Set ((α → Bool) × (β → Bool))) : MeasurableSet A :=
  Set.Countable.measurableSet (Set.to_countable A)

private lemma bernoulliHomMeasure_prod_singleton {ι : Type*} [Fintype ι]
    (p₁ p₂ : unitInterval) (x₁ x₂ : ι → Bool) :
    ((bernoulliHomMeasure ι p₁).prod (bernoulliHomMeasure ι p₂)) {(x₁, x₂)} =
      ∏ i : ι, (if x₁ i then (toNNReal p₁ : ℝ≥0∞) else (toNNReal (σ p₁) : ℝ≥0∞)) *
        (if x₂ i then (toNNReal p₂ : ℝ≥0∞) else (toNNReal (σ p₂) : ℝ≥0∞)) := by
  rw [show ({(x₁, x₂)} : Set ((ι → Bool) × (ι → Bool))) = {x₁} ×ˢ {x₂} by
      ext ⟨a, b⟩; simp [Prod.ext_iff],
    Measure.prod_prod, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
    bernoulliProdMeasure_singleton, bernoulliProdMeasure_singleton, Finset.prod_mul_distrib]

/-- `runFromBits2 policy` is measure-preserving between the product Bernoulli measures on
`Fin (Fintype.card E)` and `E`. -/
theorem measurePreserving_runFromBits2 (policy : AdaptiveQueryPolicy2 E) (p₁ p₂ : unitInterval) :
    MeasurePreserving (runFromBits2 policy)
      ((bernoulliHomMeasure (Fin (Fintype.card E)) p₁).prod
        (bernoulliHomMeasure (Fin (Fintype.card E)) p₂))
      ((bernoulliHomMeasure E p₁).prod (bernoulliHomMeasure E p₂)) := by
  have hm : Measurable (runFromBits2 policy) := fun s _ ↦ measurableSet_of_finite_prod_bool _
  refine ⟨hm, Measure.ext_of_singleton fun z ↦ ?_⟩
  rcases z with ⟨ω₁, ω₂⟩
  have hpre : runFromBits2 policy ⁻¹' {(ω₁, ω₂)} = {extractBits2 policy (ω₁, ω₂)} := by
    ext Z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, extractBits2_runFromBits2],
      fun h ↦ by rw [h, runFromBits2_extractBits2]⟩
  rw [Measure.map_apply hm (measurableSet_singleton (ω₁, ω₂)), hpre,
    show {extractBits2 policy (ω₁, ω₂)} =
      {((extractBits2 policy (ω₁, ω₂)).1, (extractBits2 policy (ω₁, ω₂)).2)} from rfl,
    bernoulliHomMeasure_prod_singleton, bernoulliHomMeasure_prod_singleton]
  exact Fintype.prod_equiv (queryEquiv2 policy (ω₁, ω₂)) _ _ fun t ↦ by
    simp only [coe_queryEquiv2, extractBits2_fst_apply_eq, extractBits2_snd_apply_eq]; rfl

end AdaptiveQueryPolicy2

end Papers.arxiv_2408_04599
