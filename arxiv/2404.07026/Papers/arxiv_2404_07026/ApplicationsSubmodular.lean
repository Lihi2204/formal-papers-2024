module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janani Sundaresan, "Optimal Communication
   Complexity of Chained Index", arXiv:2404.07026, https://arxiv.org/abs/2404.07026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Computability.RandomizedCost
public import Papers.arxiv_2404_07026.LowerBound
public import Papers.arxiv_2404_07026.Model
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_07026.SubmodularCoverage

/-!
# Streaming Application: Monotone Submodular Maximization (Section 4.2)

This module formalizes Section 4.2 (`applications.tex:30-56`) of Janani Sundaresan,
*Optimal Communication Complexity of Chained Index* (`arXiv:2404.07026`), proving the reduction
from `chain_{|V|/ℓ, ℓ}` to `(1/2 + ε)`-approximate streaming monotone submodular maximization
under cardinality constraint `ℓ` and the resulting `Ω(|V| ε / ℓ² - ε log |V|)` space lower bound.

## Main definitions

* `Papers.arxiv_2404_07026.SubmodularStreamAlg`: `s`-bit value-oracle streaming algorithm with
  explicit memory-invariance.
* `Papers.arxiv_2404_07026.ApproximatesSubmodular`: expected `ρ`-approximation predicate on
  duplicate-free streams of length `N`.

## Main results

* `Papers.arxiv_2404_07026.chain_of_streamingSubmodular`: **Proposition 4.3**
  (`prop:chain-submod-maxim`, Feldman–Norouzi-Fard–Svensson–Zenklusen 2020, Thms. 1.3–1.4).
* `Papers.arxiv_2404_07026.streamingSubmodular_space_lower_bound`: **Corollary 4.4**
  (`cor:submod-max-chain`).
-/

public section

namespace Papers.arxiv_2404_07026

open Cslib Cslib.Probability.PMF
open Cslib.Algorithms.Lean.Submodular (IsSubmodular)
open scoped ENNReal

universe u

/-! ### Section 4.2: Streaming Submodular Maximization -/

/-- A deterministic `s`-bit value-oracle streaming algorithm for cardinality-`ℓ` submodular
maximization over an ambient finite element universe `E` (`applications.tex:43`):
each `s`-bit state `st` represents a subset `stored st ⊆ E` currently held in memory; when a new
element `e : E` arrives, the algorithm queries the oracle `f` ONLY on subsets of
`insert e (stored st)` and updates its `s`-bit state without fabricating unstored elements. -/
structure SubmodularStreamAlg (E : Type*) [DecidableEq E] (ℓ s : ℕ) where
  /-- Initial `s`-bit state. -/
  init : Fin s → Bool
  /-- Elements currently stored in memory by state `st`. -/
  stored : (Fin s → Bool) → Finset E
  /-- Initially memory stores no elements. -/
  stored_init : stored init = ∅
  /-- State transition on arriving `e`, receiving `f` restricted to `insert e (stored st)`. -/
  step : (e : E) → (st : Fin s → Bool) →
    (Finset { x : E // x ∈ insert e (stored st) } → ℝ) → (Fin s → Bool)
  /-- Memory invariant: only previously stored elements or the arriving element `e` may be kept. -/
  stored_step_subset : ∀ e st oracle, stored (step e st oracle) ⊆ insert e (stored st)
  /-- Final subset of cardinality `≤ ℓ` selected from the terminal stored elements. -/
  output : (st : Fin s → Bool) → (Finset { x : E // x ∈ stored st } → ℝ) → Finset E
  /-- Output uses only stored elements. -/
  output_subset : ∀ st oracle, output st oracle ⊆ stored st
  /-- Output satisfies the cardinality constraint `≤ ℓ`. -/
  output_card_le : ∀ st oracle, (output st oracle).card ≤ ℓ

/-- Run `alg` across a list of arriving elements `xs : List E` with value oracle `f`. -/
def SubmodularStreamAlg.runList {E : Type*} [DecidableEq E] {ℓ s : ℕ}
    (alg : SubmodularStreamAlg E ℓ s) (f : Finset E → ℝ) (st : Fin s → Bool) :
    List E → Fin s → Bool
  | [] => st
  | e :: es =>
      let st' := alg.step e st fun T => f (T.image Subtype.val)
      alg.runList f st' es

/-- Terminal output subset of `alg` after processing stream `xs : List E` with oracle `f`. -/
def SubmodularStreamAlg.run {E : Type*} [DecidableEq E] {ℓ s : ℕ}
    (alg : SubmodularStreamAlg E ℓ s) (f : Finset E → ℝ) (xs : List E) : Finset E :=
  let st := alg.runList f alg.init xs
  alg.output st fun T => f (T.image Subtype.val)

theorem SubmodularStreamAlg.run_card_le {E : Type*} [DecidableEq E] {ℓ s : ℕ}
    (alg : SubmodularStreamAlg E ℓ s) (f : Finset E → ℝ) (xs : List E) :
    (alg.run f xs).card ≤ ℓ :=
  alg.output_card_le _ _

private theorem SubmodularStreamAlg.stored_runList_subset {E : Type*} [DecidableEq E] {ℓ s : ℕ}
    (alg : SubmodularStreamAlg E ℓ s) (f : Finset E → ℝ) (st : Fin s → Bool) (xs : List E) :
    ∀ e ∈ alg.stored (alg.runList f st xs), e ∈ alg.stored st ∨ e ∈ xs := by
  induction xs generalizing st with
  | nil => intro e he; exact Or.inl he
  | cons a tl ih =>
    intro e he
    rcases ih (alg.step a st fun T => f (T.image Subtype.val)) e he with hst' | htl
    · have hsub := alg.stored_step_subset a st (fun T => f (T.image Subtype.val)) hst'
      rcases Finset.mem_insert.mp hsub with rfl | hst
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl hst
    · exact Or.inr (List.mem_cons_of_mem a htl)

private theorem SubmodularStreamAlg.runList_congr {E : Type*} [DecidableEq E] {ℓ s : ℕ}
    (alg : SubmodularStreamAlg E ℓ s) {f g : Finset E → ℝ} (st : Fin s → Bool) (xs : List E)
    {P : E → Prop} (hstP : ∀ e ∈ alg.stored st, P e) (hxsP : ∀ e ∈ xs, P e)
    (hfg : ∀ T : Finset E, (∀ e ∈ T, P e) → f T = g T) :
    alg.runList f st xs = alg.runList g st xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons a tl ih =>
    simp only [SubmodularStreamAlg.runList]
    have haP : P a := hxsP a (List.mem_cons_self ..)
    have hstep :
        alg.step a st (fun T => f (T.image Subtype.val)) =
        alg.step a st (fun T => g (T.image Subtype.val)) := by
      congr 1; funext T
      apply hfg
      intro e he
      rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
      rcases Finset.mem_insert.mp x.2 with hxa | hx
      · rw [hxa]; exact haP
      · exact hstP x.1 hx
    rw [hstep]
    refine ih _ ?_ (fun e he => hxsP e (List.mem_cons_of_mem a he))
    intro e he
    rcases Finset.mem_insert.mp (alg.stored_step_subset a st _ he) with rfl | hst
    · exact haP
    · exact hstP e hst

private theorem SubmodularStreamAlg.runList_append {E : Type*} [DecidableEq E] {ℓ s : ℕ}
    (alg : SubmodularStreamAlg E ℓ s) (f : Finset E → ℝ) (st : Fin s → Bool) (xs ys : List E) :
    alg.runList f st (xs ++ ys) = alg.runList f (alg.runList f st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons a tl ih => exact ih _

/-- A randomized `s`-bit streaming algorithm `μ` achieves expected approximation factor at least
`ρ` on streams of length `N` (cardinality constraint `ℓ`) over universe `E` if for every
monotone submodular `f : Finset E → ℝ` with `f ∅ = 0`, every duplicate-free stream `xs` of length
`N`, and every feasible solution `S* ⊆ xs.toFinset` with `|S*| ≤ ℓ`,
`ρ * f S* ≤ E_{alg ~ μ}[f (alg.run f xs)]`. -/
def ApproximatesSubmodular (E : Type*) [DecidableEq E] (N ℓ s : ℕ) (ρ : ℝ)
    (μ : PMF (SubmodularStreamAlg E ℓ s)) : Prop :=
  ∀ (f : Finset E → ℝ),
    f ∅ = 0 → Monotone f → IsSubmodular f →
    ∀ (xs : List E), xs.Nodup → xs.length = N →
    ∀ (Sstar : Finset E), Sstar ⊆ xs.toFinset → Sstar.card ≤ ℓ →
      ρ * f Sstar ≤ ∑' alg : SubmodularStreamAlg E ℓ s, (μ alg).toReal * f (alg.run f xs)

section SubmodularConstruction

/-- The `n`-element layer stream produced by player `i` from `X_i : Fin n → Bool`:
at coordinate `j : Fin n`, emits `Sum.inl (i, j)` if `X_i j = true`, and `Sum.inr (i, j)` if
`X_i j = false`. Every layer has exact length `n`, zero duplicates, and depends ONLY on `X_i`. -/
private def layerStream {n ℓ : ℕ} (i : Fin ℓ) (Xi : Fin n → Bool) : List (SubmodElem n ℓ) :=
  (List.finRange n).map fun j => if Xi j then Sum.inl (i, j) else Sum.inr (i, j)

/-- Full `(n * ℓ)`-element stream concatenating `layerStream 0`, ..., `layerStream (ℓ - 1)`. -/
private def fullSubmodStream {n ℓ : ℕ} (X : Fin ℓ → Fin n → Bool) : List (SubmodElem n ℓ) :=
  (List.finRange ℓ).flatMap fun i => layerStream i (X i)

private theorem fullSubmodStream_length {n ℓ : ℕ} (X : Fin ℓ → Fin n → Bool) :
    (fullSubmodStream X).length = n * ℓ := by
  simp only [fullSubmodStream, List.length_flatMap, layerStream, List.length_map,
    List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]

private theorem fullSubmodStream_nodup {n ℓ : ℕ} (X : Fin ℓ → Fin n → Bool) :
    (fullSubmodStream X).Nodup := by
  rw [fullSubmodStream, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · apply List.Nodup.map _ (List.nodup_finRange n)
    intro j₁ j₂ h
    by_cases h1 : X i j₁ <;> by_cases h2 : X i j₂ <;> simp_all
  · apply (List.nodup_finRange ℓ).imp
    intro i₁ i₂ hne e he₁ he₂
    simp only [layerStream, List.mem_map] at he₁ he₂
    rcases he₁ with ⟨j₁, _, rfl⟩
    rcases he₂ with ⟨j₂, _, heq⟩
    by_cases h1 : X i₁ j₁ <;> by_cases h2 : X i₂ j₂ <;> simp_all

private theorem mem_fullSubmodStream_inl {n ℓ : ℕ} (X : Fin ℓ → Fin n → Bool)
    (i : Fin ℓ) (j : Fin n) :
    Sum.inl (i, j) ∈ fullSubmodStream X ↔ X i j = true := by
  simp only [fullSubmodStream, List.mem_flatMap, List.mem_finRange, true_and, layerStream,
    List.mem_map]
  constructor
  · rintro ⟨i', j', h⟩
    by_cases h1 : X i' j'
    · simp only [h1, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact h1
    · simp [h1] at h
  · intro h
    exact ⟨i, j, by simp [h]⟩

/-- `r` independent draws from an arbitrary `PMF α` (no `Finite α` assumption needed). -/
private noncomputable def iidPMF {α : Type*} (μ : PMF α) : (r : ℕ) → PMF (Fin r → α)
  | 0 => PMF.pure Fin.elim0
  | r + 1 => μ.bind fun a => (iidPMF μ r).map (Fin.cons a)

private theorem iidPMF_toOuterMeasure_forall {α : Type*} (μ : PMF α) (A : Set α) :
    ∀ r : ℕ, (iidPMF μ r).toOuterMeasure { f : Fin r → α | ∀ i, f i ∈ A } =
      (μ.toOuterMeasure A) ^ r
  | 0 => by
    rw [iidPMF, PMF.toOuterMeasure_apply, pow_zero]
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → α)]
    · simp [Set.indicator]
    · intro f hf
      exact absurd (Subsingleton.elim f Fin.elim0) hf
  | r + 1 => by
    classical
    rw [iidPMF, PMF.toOuterMeasure_bind_apply]
    have hterm (a : α) :
        μ a * ((iidPMF μ r).map (Fin.cons a)).toOuterMeasure
          { f : Fin (r + 1) → α | ∀ i, f i ∈ A } =
        A.indicator μ a * (μ.toOuterMeasure A) ^ r := by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases ha : a ∈ A
      · have hpre : Fin.cons a ⁻¹' { f : Fin (r + 1) → α | ∀ i, f i ∈ A } =
            { g : Fin r → α | ∀ i, g i ∈ A } := by
          ext g
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          constructor
          · intro h i; simpa using h i.succ
          · intro h i
            cases i using Fin.cases with
            | zero => simpa using ha
            | succ j => simpa using h j
        rw [hpre, iidPMF_toOuterMeasure_forall μ A r, Set.indicator_of_mem ha]
      · have hpre : Fin.cons a ⁻¹' { f : Fin (r + 1) → α | ∀ i, f i ∈ A } = ∅ := by
          ext g
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_forall]
          exact ⟨0, by simpa using ha⟩
        rw [hpre]
        simp [Set.indicator_of_notMem ha]
    simp_rw [hterm, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, pow_succ']

/-- Transport `covObj sel` onto an arbitrary ambient universe `V` along an embedding `emb`. -/
private noncomputable def covObjOn {n ℓ : ℕ} {V : Type*}
    (emb : SubmodElem n ℓ ↪ V) (sel : Fin ℓ → Fin n) (S : Finset V) : ℝ :=
  covObj sel (S.preimage emb emb.injective.injOn)

private theorem covObjOn_empty {n ℓ : ℕ} {V : Type*}
    (emb : SubmodElem n ℓ ↪ V) (sel : Fin ℓ → Fin n) : covObjOn emb sel ∅ = 0 := by
  simp [covObjOn, covObj_empty]

private theorem covObjOn_monotone {n ℓ : ℕ} {V : Type*}
    (emb : SubmodElem n ℓ ↪ V) (sel : Fin ℓ → Fin n) : Monotone (covObjOn emb sel) :=
  fun _ _ h => covObj_monotone sel fun _ hx =>
    Finset.mem_preimage.mpr (h (Finset.mem_preimage.mp hx))

private theorem covObjOn_submodular {n ℓ : ℕ} {V : Type*} [DecidableEq V]
    (emb : SubmodElem n ℓ ↪ V) (sel : Fin ℓ → Fin n) : IsSubmodular (covObjOn emb sel) :=
  fun A B => by
    have hinter : (A ∩ B).preimage emb emb.injective.injOn =
        A.preimage emb emb.injective.injOn ∩ B.preimage emb emb.injective.injOn := by
      ext x; simp
    rw [covObjOn, covObjOn, covObjOn, covObjOn, Finset.preimage_union, hinter]
    exact covObj_submodular sel _ _

private theorem covObjOn_nonneg {n ℓ : ℕ} {V : Type*}
    (emb : SubmodElem n ℓ ↪ V) (sel : Fin ℓ → Fin n) (S : Finset V) :
    0 ≤ covObjOn emb sel S :=
  covObj_nonneg sel _

private theorem covObjOn_le_one {n ℓ : ℕ} {V : Type*}
    (emb : SubmodElem n ℓ ↪ V) (sel : Fin ℓ → Fin n) (S : Finset V) :
    covObjOn emb sel S ≤ 1 :=
  covObj_le_one sel _

private theorem covObjOn_image {n ℓ : ℕ} {V : Type*} [DecidableEq V]
    (emb : SubmodElem n ℓ ↪ V) (sel : Fin ℓ → Fin n) (S : Finset (SubmodElem n ℓ)) :
    covObjOn emb sel (S.image emb) = covObj sel S := by
  rw [covObjOn]; congr 1; ext x; simp

private theorem covObjOn_congr_prefix {n ℓ : ℕ} {V : Type*}
    (emb : SubmodElem n ℓ ↪ V) {σ₁ σ₂ : Fin ℓ → Fin n} (i : Fin ℓ)
    (hσ : ∀ r : Fin ℓ, r < i → σ₁ r = σ₂ r)
    {T : Finset V} (hT : ∀ v ∈ T, ∃ u : SubmodElem n ℓ, emb u = v ∧ elemLayer u ≤ i) :
    covObjOn emb σ₁ T = covObjOn emb σ₂ T := by
  refine covObj_congr_prefix i hσ ?_
  intro u hu
  rcases hT (emb u) (Finset.mem_preimage.mp hu) with ⟨u', hu', hle⟩
  rwa [emb.injective hu'] at hle

/-- Run `r` streaming algorithms in parallel across `ℓ` blackboard rounds (`ℓ * r * s` bits),
returning `true` iff at least one copy achieves `covObjOn emb sel (output) > 1 / 2 + ε / 2`. -/
private noncomputable def submodParallelProtoAux {V : Type*} [DecidableEq V] {n ℓ s r : ℕ}
    (hn : 0 < n) (ε : ℝ) (emb : SubmodElem n ℓ ↪ V)
    (algs : Fin r → SubmodularStreamAlg V ℓ s) :
    (d : ℕ) → (hd : d ≤ ℓ) → (sts : Fin r → Fin s → Bool) →
    (σPrev : Fin (ℓ - d) → Fin n) →
    BlackboardProtocol d (fun _ => Fin n → Bool) (fun _ => Fin n)
  | 0, _, sts, σPrev =>
      let σFull : Fin ℓ → Fin n := fun i => σPrev ⟨i.1, by omega⟩
      BlackboardProtocol.finish (@decide (∃ c : Fin r,
        1 / 2 + ε / 2 < covObjOn emb σFull
          ((algs c).output (sts c) fun T => covObjOn emb σFull (T.image Subtype.val)))
        (Classical.dec _))
  | d + 1, hd, sts, σPrev =>
      let m := ℓ - (d + 1)
      have hm : m < ℓ := by omega
      let i : Fin ℓ := ⟨m, hm⟩
      let σPad : Fin ℓ → Fin n := fun u =>
        if hu : u.1 < m then σPrev ⟨u.1, hu⟩ else ⟨0, hn⟩
      let nextSts (Xi : Fin n → Bool) (c : Fin r) : Fin s → Bool :=
        (algs c).runList (covObjOn emb σPad) (sts c) ((layerStream i Xi).map emb)
      BlackboardProtocol.round (MsgTree.sendBits (r * s)
        (fun Xi idx => nextSts Xi (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
        (fun bits σi =>
          let sts' : Fin r → Fin s → Bool := fun c j => bits (finProdFinEquiv (c, j))
          let σPrev' : ∀ u : Fin (ℓ - d), Fin n := fun u =>
            if hu : u.1 < m then σPrev ⟨u.1, hu⟩ else σi
          submodParallelProtoAux hn ε emb algs d (by omega) sts' σPrev'))

private theorem commAt_submodParallelProtoAux {V : Type*} [DecidableEq V] {n ℓ s r : ℕ}
    (hn : 0 < n) (ε : ℝ) (emb : SubmodElem n ℓ ↪ V)
    (algs : Fin r → SubmodularStreamAlg V ℓ s) :
    ∀ (d : ℕ) (hd : d ≤ ℓ) (sts : Fin r → Fin s → Bool)
      (σPrev : Fin (ℓ - d) → Fin n)
      (x : Fin d → Fin n → Bool) (rev : Fin d → Fin n),
      (submodParallelProtoAux hn ε emb algs d hd sts σPrev).commAt x rev = d * (r * s)
  | 0, _, _, _, _, _ => by simp [submodParallelProtoAux, BlackboardProtocol.commAt_finish]
  | d + 1, hd, sts, σPrev, x, rev => by
    simp only [submodParallelProtoAux, BlackboardProtocol.commAt_round,
      MsgTree.transcript_length_sendBits, MsgTree.run_sendBits,
      commAt_submodParallelProtoAux hn ε emb algs d (by omega)]
    ring

private def prefixSubmodStream {n ℓ : ℕ} (X : Fin ℓ → Fin n → Bool) (m : ℕ) (hm : m ≤ ℓ) :
    List (SubmodElem n ℓ) :=
  (List.finRange m).flatMap fun u => layerStream ⟨u.1, u.2.trans_le hm⟩ (X ⟨u.1, u.2.trans_le hm⟩)

private theorem prefixSubmodStream_succ {n ℓ : ℕ} (X : Fin ℓ → Fin n → Bool)
    (m : ℕ) (hm : m < ℓ) :
    prefixSubmodStream X (m + 1) hm =
      prefixSubmodStream X m hm.le ++ layerStream ⟨m, hm⟩ (X ⟨m, hm⟩) := by
  simp only [prefixSubmodStream, List.finRange_succ_last, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatMap_map]
  rfl

private theorem prefixSubmodStream_full {n ℓ : ℕ} (X : Fin ℓ → Fin n → Bool) :
    prefixSubmodStream X ℓ le_rfl = fullSubmodStream X := by
  rfl

private theorem elemLayer_lt_of_mem_prefix {n ℓ : ℕ} (X : Fin ℓ → Fin n → Bool)
    (m : ℕ) (hm : m ≤ ℓ) {e : SubmodElem n ℓ} (he : e ∈ prefixSubmodStream X m hm) :
    (elemLayer e).1 < m := by
  simp only [prefixSubmodStream, List.mem_flatMap, List.mem_finRange, true_and, layerStream,
    List.mem_map] at he
  rcases he with ⟨u, j, _, rfl⟩
  split_ifs <;> simp [u.2]

private theorem eval_submodParallelProtoAux {V : Type*} [DecidableEq V] {n ℓ s r : ℕ}
    (hn : 0 < n) (ε : ℝ) (emb : SubmodElem n ℓ ↪ V)
    (algs : Fin r → SubmodularStreamAlg V ℓ s)
    (X : Fin ℓ → Fin n → Bool) (sel : Fin ℓ → Fin n) :
    ∀ (d : ℕ) (hd : d ≤ ℓ) (sts : Fin r → Fin s → Bool)
      (σPrev : Fin (ℓ - d) → Fin n),
      (∀ c : Fin r, sts c =
        (algs c).runList (covObjOn emb sel) (algs c).init
          ((prefixSubmodStream X (ℓ - d) (Nat.sub_le _ _)).map emb)) →
      (∀ u : Fin (ℓ - d), σPrev u = sel ⟨u.1, by omega⟩) →
      (submodParallelProtoAux hn ε emb algs d hd sts σPrev).eval
        (fun j => X ⟨ℓ - d + j.1, by omega⟩) (fun j => sel ⟨ℓ - d + j.1, by omega⟩) =
      @decide (∃ c : Fin r,
          1 / 2 + ε / 2 < covObjOn emb sel
            ((algs c).run (covObjOn emb sel) ((fullSubmodStream X).map emb)))
        (Classical.dec _)
  | 0, _, sts, σPrev, hsts, hσ => by
    have hσ_eq : (fun i : Fin ℓ => σPrev ⟨i.1, by omega⟩) = sel := by
      funext i; rw [hσ ⟨i.1, by omega⟩]
    have hsts_eq : ∀ c : Fin r,
        sts c = (algs c).runList (covObjOn emb sel) (algs c).init
          ((fullSubmodStream X).map emb) := by
      intro c
      have hc := hsts c
      simpa only [Nat.sub_zero, prefixSubmodStream_full] using hc
    have hprop :
        (∃ c : Fin r, 1 / 2 + ε / 2 < covObjOn emb sel
          ((algs c).output (sts c) fun T => covObjOn emb sel (T.image Subtype.val))) ↔
        (∃ c : Fin r, 1 / 2 + ε / 2 < covObjOn emb sel
          ((algs c).run (covObjOn emb sel) ((fullSubmodStream X).map emb))) := by
      constructor <;> rintro ⟨c, hc⟩
      · exact ⟨c, by rwa [SubmodularStreamAlg.run, ← hsts_eq c]⟩
      · exact ⟨c, by rwa [SubmodularStreamAlg.run, ← hsts_eq c] at hc⟩
    simp only [submodParallelProtoAux, BlackboardProtocol.eval_finish, hσ_eq]
    have hbool : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
    exact hbool _ _ (by simp only [decide_eq_true_eq, hprop])
  | d + 1, hd, sts, σPrev, hsts, hσ => by
    let m := ℓ - (d + 1)
    have hm : m < ℓ := by omega
    let i : Fin ℓ := ⟨m, hm⟩
    let σPad : Fin ℓ → Fin n := fun u =>
      if hu : u.1 < m then σPrev ⟨u.1, hu⟩ else ⟨0, hn⟩
    simp only [submodParallelProtoAux, BlackboardProtocol.eval_round, MsgTree.run_sendBits]
    have h0 : (⟨ℓ - (d + 1) + (0 : Fin (d + 1)).1, by omega⟩ : Fin ℓ) = i := by
      ext; simp [i, m]
    rw [h0]
    have htailX : (fun j : Fin d => X ⟨ℓ - (d + 1) + j.succ.1, by omega⟩) =
        fun j : Fin d => X ⟨ℓ - d + j.1, by omega⟩ := by
      funext j; congr 1; ext; simp only [Fin.val_succ]; omega
    have htailσ : (fun j : Fin d => sel ⟨ℓ - (d + 1) + j.succ.1, by omega⟩) =
        fun j : Fin d => sel ⟨ℓ - d + j.1, by omega⟩ := by
      funext j; congr 1; ext; simp only [Fin.val_succ]; omega
    rw [htailX, htailσ]
    refine eval_submodParallelProtoAux hn ε emb algs X sel d (by omega) _ _ ?_ ?_
    · intro c
      have hsimp : (fun j : Fin s =>
          (algs (finProdFinEquiv.symm (finProdFinEquiv (c, j))).1).runList
            (covObjOn emb σPad)
            (sts (finProdFinEquiv.symm (finProdFinEquiv (c, j))).1)
            ((layerStream i (X i)).map emb)
            (finProdFinEquiv.symm (finProdFinEquiv (c, j))).2) =
          (algs c).runList (covObjOn emb σPad) (sts c) ((layerStream i (X i)).map emb) := by
        funext j; simp only [Equiv.symm_apply_apply]
      rw [hsimp]
      have hcongr :
          (algs c).runList (covObjOn emb σPad) (sts c) ((layerStream i (X i)).map emb) =
          (algs c).runList (covObjOn emb sel) (sts c) ((layerStream i (X i)).map emb) := by
        refine (algs c).runList_congr
          (P := fun v => ∃ u : SubmodElem n ℓ, emb u = v ∧ elemLayer u ≤ i)
          (sts c) ((layerStream i (X i)).map emb) ?_ ?_ ?_
        · intro v hv
          rw [hsts c] at hv
          rcases (algs c).stored_runList_subset _ _ _ v hv with hinit | hmem
          · rw [(algs c).stored_init] at hinit; simp at hinit
          · rcases List.mem_map.mp hmem with ⟨u, hu, rfl⟩
            exact ⟨u, rfl, le_of_lt (elemLayer_lt_of_mem_prefix X m (Nat.sub_le _ _) hu)⟩
        · intro v hv
          rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
          simp only [layerStream, List.mem_map] at hu
          rcases hu with ⟨j, _, rfl⟩
          exact ⟨_, rfl, by split_ifs <;> simp⟩
        · intro T hT
          refine covObjOn_congr_prefix emb i ?_ hT
          intro u hu
          have hum : u.1 < m := hu
          simp only [σPad, hum, ↓reduceDIte, hσ ⟨u.1, hum⟩]
      rw [hcongr, hsts c, ← SubmodularStreamAlg.runList_append]
      have hpre_eq :
          (prefixSubmodStream X m (Nat.sub_le _ _)).map emb ++ (layerStream i (X i)).map emb =
          (prefixSubmodStream X (ℓ - d) (Nat.sub_le _ _)).map emb := by
        rw [← List.map_append]
        congr 1
        have h1 := prefixSubmodStream_succ X m hm
        have h2 : prefixSubmodStream X (m + 1) hm =
            prefixSubmodStream X (ℓ - d) (Nat.sub_le _ _) := by
          congr 1; omega
        exact h1.symm.trans h2
      rw [hpre_eq]
    · intro u
      split_ifs with hu
      · exact hσ ⟨u.1, hu⟩
      · have hueq : u.1 = m := by omega
        congr 1; ext; exact hueq.symm

end SubmodularConstruction


/-- **Proposition 4.3** (`prop:chain-submod-maxim`, `applications.tex:47-50`,
Feldman–Norouzi-Fard–Svensson–Zenklusen 2020 Thms. 1.3–1.4): for every `ε > 0`, there exists
`ℓ₀ = max 2 ⌈(12 / ε)^4⌉` such that for any finite ground set `V` with `|V| ≥ 2 * n * ℓ`,
all `ℓ ≥ ℓ₀`, and all `n ≥ 1`, any `s`-bit randomized value-oracle streaming algorithm achieving
expected `(1 / 2 + ε)`-approximation for cardinality-`ℓ` monotone submodular maximization on
streams of length `n * ℓ` yields a public-coin blackboard protocol for `chain_{n, ℓ}` solving it
with error `≤ 1 / 3` and communication at most `ℓ * ⌈2 / ε⌉ * s` (`= s * O(ℓ / ε)`) bits. -/
theorem chain_of_streamingSubmodular {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀ : ℕ, 2 ≤ ℓ₀ ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] {n ℓ s : ℕ},
      1 ≤ n → ℓ₀ ≤ ℓ → 2 * n * ℓ ≤ Fintype.card V →
      ∀ μ : PMF (SubmodularStreamAlg V ℓ s),
        ApproximatesSubmodular V (n * ℓ) ℓ s (1 / 2 + ε) μ →
        ∃ ν : PMF (BlackboardProtocol ℓ (fun _ => Fin n → Bool) (fun _ => Fin n)),
          (blackboardRandomizedCost ℓ (fun _ => Fin n → Bool) (fun _ => Fin n)).Solves
            ν (1 / 3) (ChainRel n ℓ) (ChainPromise n ℓ) ∧
          maxCost (blackboardRandomizedCost ℓ (fun _ => Fin n → Bool) (fun _ => Fin n)).cost ν ≤
            ℓ * Nat.ceil (2 / ε) * s := by
  classical
  refine ⟨max 2 (Nat.ceil ((12 / ε) ^ 4)), le_max_left _ _, ?_⟩
  intro V _ _ n ℓ s hn hℓ hcardV μ happrox
  have hℓ2 : 2 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ0 : 0 < ℓ := by omega
  have hcard_elem : Fintype.card (SubmodElem n ℓ) ≤ Fintype.card V := by
    have h : Fintype.card (SubmodElem n ℓ) = 2 * n * ℓ := by
      change Fintype.card ((Fin ℓ × Fin n) ⊕ (Fin ℓ × Fin n)) = 2 * n * ℓ
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    linarith
  have hemb_ne : Nonempty (SubmodElem n ℓ ↪ V) :=
    Function.Embedding.nonempty_of_card_le hcard_elem
  let emb : SubmodElem n ℓ ↪ V := Classical.arbitrary _
  set r := Nat.ceil (2 / ε)
  let protoOf (algs : Fin r → SubmodularStreamAlg V ℓ s) :
      BlackboardProtocol ℓ (fun _ => Fin n → Bool) (fun _ => Fin n) :=
    submodParallelProtoAux hn ε emb algs ℓ le_rfl (fun c => (algs c).init)
      (fun u => absurd u.2 (by omega))
  refine ⟨(iidPMF μ r).map protoOf, ?_, ?_⟩
  · intro p hp
    rcases mem_chainPromise_iff.mp hp with ⟨z, hz⟩
    let X := p.1
    let sel := p.2
    have heval (algs : Fin r → SubmodularStreamAlg V ℓ s) :
        (protoOf algs).eval X sel =
        @decide (∃ c : Fin r,
          1 / 2 + ε / 2 < covObjOn emb sel
            ((algs c).run (covObjOn emb sel) ((fullSubmodStream X).map emb)))
          (Classical.dec _) := by
      have h1 := eval_submodParallelProtoAux hn ε emb algs X sel ℓ le_rfl
        (fun c => (algs c).init) (fun u => absurd u.2 (by omega))
        (fun c => by
          have hpre0 : prefixSubmodStream X (ℓ - ℓ) (Nat.sub_le _ _) = [] := by
            simp [prefixSubmodStream]
          rw [hpre0, List.map_nil, SubmodularStreamAlg.runList])
        (fun u => absurd u.2 (by omega))
      have hXeq : (fun j : Fin ℓ => X ⟨ℓ - ℓ + j.1, by omega⟩) = X := by
        funext j; congr 1; ext; simp
      have hσeq : (fun j : Fin ℓ => sel ⟨ℓ - ℓ + j.1, by omega⟩) = sel := by
        funext j; congr 1; ext; simp
      rw [hXeq, hσeq] at h1
      exact h1
    simp only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
      blackboardRandomizedCost_eval, PMF.toOuterMeasure_map_apply]
    cases z
    · -- `z = false`: EVERY algorithm achieves `covObjOn emb sel (alg.run) ≤ 1/2 + ε/2`.
      have hpre_empty :
          protoOf ⁻¹' { π | ¬ChainRel n ℓ p (π.eval X sel) } = ∅ := by
        ext algs
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_not, chainRel_iff]
        have hnone : ¬∃ c : Fin r,
            1 / 2 + ε / 2 < covObjOn emb sel
              ((algs c).run (covObjOn emb sel) ((fullSubmodStream X).map emb)) := by
          rintro ⟨c, hc⟩
          let S := (algs c).run (covObjOn emb sel) ((fullSubmodStream X).map emb)
          have havoid : ∀ i : Fin ℓ, Sum.inl (i, sel i) ∉
              S.preimage emb emb.injective.injOn := by
            intro i hiS
            have himem : emb (Sum.inl (i, sel i)) ∈ S := Finset.mem_preimage.mp hiS
            have hst := (algs c).output_subset _ _ himem
            rcases (algs c).stored_runList_subset _ _ _ _ hst with hinit | hmem
            · rw [(algs c).stored_init] at hinit; simp at hinit
            · rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
              have hu_eq : u = Sum.inl (i, sel i) := emb.injective heq
              subst hu_eq
              have htrue := (mem_fullSubmodStream_inl X i (sel i)).mp hu
              have hzi : X i (sel i) = false := hz i
              rw [hzi] at htrue
              exact Bool.noConfusion htrue
          have hcard_pre : (S.preimage emb emb.injective.injOn).card ≤ ℓ := by
            have hle : (S.preimage emb emb.injective.injOn).card ≤ S.card :=
              Finset.card_le_card_of_injOn emb (fun _ hx => Finset.mem_preimage.mp hx)
                emb.injective.injOn
            exact hle.trans ((algs c).run_card_le _ _)
          have h1 := covObj_avoid_planted_le hℓ2 sel havoid hcard_pre
          have h2 := submod_gap_le_half_eps hε hℓ
          change 1 / 2 + ε / 2 < covObj sel (S.preimage emb emb.injective.injOn) at hc
          linarith
        intro i
        rw [hz i, heval algs]
        exact (@decide_eq_false _ (Classical.dec _) hnone).symm
      rw [hpre_empty]
      simp
    · -- `z = true`: reverse Markov gives `Pr[Good] ≥ ε`, so `r` copies fail with prob `≤ 1/3`.
      let Sstar : Finset V :=
        (Finset.univ.image fun i : Fin ℓ => Sum.inl (i, sel i)).image emb
      have hSstar_sub : Sstar ⊆ ((fullSubmodStream X).map emb).toFinset := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨Sum.inl (i, sel i), ?_, rfl⟩
        rw [mem_fullSubmodStream_inl]
        exact hz i
      have hSstar_card : Sstar.card ≤ ℓ :=
        (Finset.card_image_le).trans ((Finset.card_image_le).trans (by simp))
      have hnodup : ((fullSubmodStream X).map emb).Nodup :=
        (fullSubmodStream_nodup X).map emb.injective
      have hlen : ((fullSubmodStream X).map emb).length = n * ℓ := by
        rw [List.length_map, fullSubmodStream_length]
      have hexp := happrox (covObjOn emb sel) (covObjOn_empty emb sel)
        (covObjOn_monotone emb sel) (covObjOn_submodular emb sel)
        ((fullSubmodStream X).map emb) hnodup hlen Sstar hSstar_sub hSstar_card
      rw [covObjOn_image, covObj_planted_eq_one hℓ0 sel, mul_one] at hexp
      let Good : Set (SubmodularStreamAlg V ℓ s) :=
        { alg | 1 / 2 + ε / 2 <
            covObjOn emb sel (alg.run (covObjOn emb sel) ((fullSubmodStream X).map emb)) }
      have hsumm_μ : Summable fun alg => (μ alg).toReal :=
        ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
      have htsum_μ : ∑' alg, (μ alg).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq (fun alg => PMF.apply_ne_top μ alg), μ.tsum_coe,
          ENNReal.toReal_one]
      have hsumm_obj : Summable fun alg =>
          (μ alg).toReal *
            covObjOn emb sel (alg.run (covObjOn emb sel) ((fullSubmodStream X).map emb)) := by
        refine Summable.of_nonneg_of_le (fun alg =>
            mul_nonneg ENNReal.toReal_nonneg (covObjOn_nonneg emb sel _))
          (fun alg => by
            simpa using mul_le_mul_of_nonneg_left (covObjOn_le_one emb sel _)
              (ENNReal.toReal_nonneg (a := μ alg))) hsumm_μ
      have hε_le_half : ε ≤ 1 / 2 := by
        have hle1 :
            ∑' alg, (μ alg).toReal *
              covObjOn emb sel (alg.run (covObjOn emb sel) ((fullSubmodStream X).map emb)) ≤
            1 := by
          calc
            _ ≤ ∑' alg, (μ alg).toReal := hsumm_obj.tsum_le_tsum
                (fun alg => by
                  simpa using mul_le_mul_of_nonneg_left (covObjOn_le_one emb sel _)
                    (ENNReal.toReal_nonneg (a := μ alg))) hsumm_μ
            _ = 1 := htsum_μ
        linarith
      have hsumm_ind : Summable fun alg => (Good.indicator (fun a => (μ a).toReal)) alg :=
        hsumm_μ.indicator Good
      have htsum_good : ∑' alg, Good.indicator (fun a => (μ a).toReal) alg =
          (μ.toOuterMeasure Good).toReal := by
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun a => by
          by_cases ha : a ∈ Good <;> simp [Set.indicator, ha, PMF.apply_ne_top])]
        refine tsum_congr fun a => ?_
        by_cases ha : a ∈ Good <;> simp [Set.indicator, ha]
      have hmarkov :
          1 / 2 + ε ≤ (1 / 2 + ε / 2) + (1 / 2 - ε / 2) * (μ.toOuterMeasure Good).toReal := by
        have hstep : ∀ alg,
            (μ alg).toReal *
              covObjOn emb sel (alg.run (covObjOn emb sel) ((fullSubmodStream X).map emb)) ≤
            (1 / 2 + ε / 2) * (μ alg).toReal +
              (1 / 2 - ε / 2) * Good.indicator (fun a => (μ a).toReal) alg := by
          intro alg
          by_cases hg : alg ∈ Good
          · rw [Set.indicator_of_mem hg]
            have hle1 := covObjOn_le_one emb sel
              (alg.run (covObjOn emb sel) ((fullSubmodStream X).map emb))
            have hnn : 0 ≤ (μ alg).toReal := ENNReal.toReal_nonneg
            nlinarith
          · rw [Set.indicator_of_notMem hg, mul_zero, add_zero]
            have hle :
                covObjOn emb sel (alg.run (covObjOn emb sel) ((fullSubmodStream X).map emb)) ≤
                  1 / 2 + ε / 2 :=
              not_lt.mp hg
            have hnn : 0 ≤ (μ alg).toReal := ENNReal.toReal_nonneg
            nlinarith
        have hsum_rhs : Summable fun alg =>
            (1 / 2 + ε / 2) * (μ alg).toReal +
              (1 / 2 - ε / 2) * Good.indicator (fun a => (μ a).toReal) alg :=
          (hsumm_μ.mul_left _).add (hsumm_ind.mul_left _)
        have hle := hsumm_obj.tsum_le_tsum hstep hsum_rhs
        rw [Summable.tsum_add (hsumm_μ.mul_left _) (hsumm_ind.mul_left _),
          tsum_mul_left, tsum_mul_left, htsum_μ, htsum_good, mul_one] at hle
        linarith
      have hgood_ge : ε ≤ (μ.toOuterMeasure Good).toReal := by
        have h1 : ε / 2 ≤ (1 / 2 - ε / 2) * (μ.toOuterMeasure Good).toReal := by linarith
        have h2 : (1 / 2 - ε / 2) * (μ.toOuterMeasure Good).toReal ≤
            (1 / 2) * (μ.toOuterMeasure Good).toReal := by
          nlinarith [ENNReal.toReal_nonneg (a := μ.toOuterMeasure Good)]
        linarith
      have hbad_le : (μ.toOuterMeasure Goodᶜ).toReal ≤ 1 - ε := by
        have hcomp := toOuterMeasure_toReal_add_compl μ Good
        linarith
      have hpre_sub :
          protoOf ⁻¹' { π | ¬ChainRel n ℓ p (π.eval X sel) } ⊆
          { algs : Fin r → SubmodularStreamAlg V ℓ s | ∀ c : Fin r, algs c ∈ Goodᶜ } := by
        intro algs halgs c hc
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, chainRel_iff] at halgs
        apply halgs
        intro i
        rw [hz i, heval algs]
        have hex : ∃ c : Fin r, 1 / 2 + ε / 2 <
            covObjOn emb sel
              ((algs c).run (covObjOn emb sel) ((fullSubmodStream X).map emb)) := ⟨c, hc⟩
        exact (@decide_eq_true _ (Classical.dec _) hex).symm
      have hfail_le :
          ((iidPMF μ r).toOuterMeasure
            (protoOf ⁻¹' { π | ¬ChainRel n ℓ p (π.eval X sel) })).toReal ≤ (1 - ε) ^ r := by
        have hmono :
            (iidPMF μ r).toOuterMeasure (protoOf ⁻¹' { π | ¬ChainRel n ℓ p (π.eval X sel) }) ≤
            (iidPMF μ r).toOuterMeasure
              { algs : Fin r → SubmodularStreamAlg V ℓ s | ∀ c : Fin r, algs c ∈ Goodᶜ } :=
          (iidPMF μ r).toOuterMeasure.mono hpre_sub
        rw [iidPMF_toOuterMeasure_forall μ Goodᶜ r] at hmono
        have hto := ENNReal.toReal_mono (ENNReal.pow_ne_top (toOuterMeasure_ne_top _ _)) hmono
        rw [ENNReal.toReal_pow] at hto
        exact hto.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hbad_le r)
      have hpow_le : (1 - ε) ^ r ≤ Real.exp (-2) := by
        have h1 : 1 - ε ≤ Real.exp (-ε) := by
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-ε)
        have h2 : (1 - ε) ^ r ≤ (Real.exp (-ε)) ^ r :=
          pow_le_pow_left₀ (by linarith) h1 r
        rw [← Real.exp_nat_mul] at h2
        refine h2.trans (Real.exp_le_exp.mpr ?_)
        have hr_ge : 2 / ε ≤ (r : ℝ) := Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_left hr_ge hε.le
        rw [mul_div_cancel₀ _ hε.ne'] at hmul
        linarith
      have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
        have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      exact hfail_le.trans (hpow_le.trans hexp2)
  · refine maxCost_le_iff.mpr fun π hπ => ?_
    obtain ⟨algs, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hπ
    have hcost : (protoOf algs).worstCaseCost ≤ ℓ * r * s := by
      rw [BlackboardProtocol.worstCaseCost_le_iff]
      intro x rev
      rw [commAt_submodParallelProtoAux hn ε emb algs ℓ le_rfl, mul_assoc]
    rw [blackboardRandomizedCost_cost]
    exact Nat.cast_le.mpr hcost

/-- **Corollary 4.4** (`cor:submod-max-chain`, `applications.tex:54-56`): for every `ε > 0`,
there exists `ℓ₀ = max 2 ⌈(12 / ε)^4⌉` such that for any finite ground set `V` with
`|V| ≥ 2 * n * ℓ`, all `ℓ ≥ ℓ₀`, and all `n ≥ 1`, any `s`-bit randomized value-oracle streaming
algorithm achieving expected `(1 / 2 + ε)`-approximation for cardinality-`ℓ` monotone submodular
maximization on streams of length `n * ℓ` requires
`s ≥ (n * ℓ * ε) / (225 * ℓ²) - (ε / 3) * log₂ n` (`= Ω(|V| ε / ℓ² - ε log |V|)`) bits of
space. -/
theorem streamingSubmodular_space_lower_bound {ε : ℝ} (hε0 : 0 < ε) :
    ∃ ℓ₀ : ℕ, 2 ≤ ℓ₀ ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] {n ℓ s : ℕ},
      1 ≤ n → ℓ₀ ≤ ℓ → 2 * n * ℓ ≤ Fintype.card V →
      ∀ μ : PMF (SubmodularStreamAlg V ℓ s),
        ApproximatesSubmodular V (n * ℓ) ℓ s (1 / 2 + ε) μ →
        (((n * ℓ : ℕ) : ℝ) * ε) / (225 * (ℓ : ℝ) ^ 2) - (ε / 3) * Real.logb 2 n ≤ (s : ℝ) := by
  obtain ⟨ℓ₀, hℓ₀2, hred⟩ := chain_of_streamingSubmodular hε0
  refine ⟨ℓ₀, hℓ₀2, fun {V} _ _ {n ℓ s} hn hℓ hcardV μ happrox => ?_⟩
  by_cases hε1 : ε ≤ 1 / 2
  · obtain ⟨ν, hsol, hcost⟩ := hred hn hℓ hcardV μ happrox
    have hℓ1 : 1 ≤ ℓ := by omega
    have hlb := (chain_comm_lower_bound hn hℓ1 ν hsol hcost).1
    have hceil_le : (Nat.ceil (2 / ε) : ℝ) ≤ 3 / ε := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / ε)
      have h1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr (by linarith)
      have h2 : (2 : ℝ) / ε + 1 / ε = 3 / ε := by ring
      linarith
    have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
    have hr_pos : (0 : ℝ) < (ℓ : ℝ) * (3 / ε) := by positivity
    have hs_mul : ((ℓ * Nat.ceil (2 / ε) * s : ℕ) : ℝ) ≤ ((ℓ : ℝ) * (3 / ε)) * (s : ℝ) := by
      push_cast
      have h1 : (ℓ : ℝ) * (Nat.ceil (2 / ε) : ℝ) ≤ (ℓ : ℝ) * (3 / ε) :=
        mul_le_mul_of_nonneg_left hceil_le hℓ_pos.le
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg s)
    have hcomb : (n : ℝ) / 75 - (ℓ : ℝ) * Real.logb 2 n ≤ ((ℓ : ℝ) * (3 / ε)) * (s : ℝ) :=
      hlb.trans hs_mul
    have hdiv := div_le_div_of_nonneg_right hcomb hr_pos.le
    have hrhs : (((ℓ : ℝ) * (3 / ε)) * (s : ℝ)) / ((ℓ : ℝ) * (3 / ε)) = (s : ℝ) := by field_simp
    have hlhs : ((n : ℝ) / 75 - (ℓ : ℝ) * Real.logb 2 n) / ((ℓ : ℝ) * (3 / ε)) =
        (((n * ℓ : ℕ) : ℝ) * ε) / (225 * (ℓ : ℝ) ^ 2) - (ε / 3) * Real.logb 2 n := by
      push_cast; field_simp; ring
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  · -- When `1 / 2 < ε`, no algorithm can achieve `> 1` approximation on a unit step function.
    exfalso
    have hε_gt : 1 / 2 < ε := lt_of_not_ge hε1
    have hcard_pos : 0 < Fintype.card V := by
      have : 2 ≤ ℓ := hℓ₀2.trans hℓ
      nlinarith
    have hne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp hcard_pos
    have hsub_le : n * ℓ ≤ Fintype.card V := by nlinarith
    obtain ⟨xs, hxs_nodup, hxs_len⟩ : ∃ xs : List V, xs.Nodup ∧ xs.length = n * ℓ := by
      obtain ⟨S, -, hS_card⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa using hsub_le)
      exact ⟨S.toList, S.nodup_toList, by simp [hS_card]⟩
    have hxs_ne : xs ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hxs_len
      have : 2 ≤ ℓ := hℓ₀2.trans hℓ
      nlinarith
    obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil xs hxs_ne
    let f : Finset V → ℝ := fun S => if S.Nonempty then 1 else 0
    have hf0 : f ∅ = 0 := by simp [f]
    have hf_mono : Monotone f := by
      intro A B hAB
      simp only [f]
      split_ifs with hA hB
      · exact le_rfl
      · exact absurd (hA.mono hAB) hB
      · norm_num
      · exact le_rfl
    have hf_sub : IsSubmodular f := by
      intro A B
      simp only [f]
      by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
      · have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
        simp only [hA, hB, hAB, ↓reduceIte]
        split_ifs <;> norm_num
      · have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
        have hinter : ¬(A ∩ B).Nonempty := fun ⟨x, hx⟩ => hB ⟨x, (Finset.mem_inter.mp hx).2⟩
        simp [hA, hB, hAB, hinter]
      · have hAB : (A ∪ B).Nonempty := hB.mono Finset.subset_union_right
        have hinter : ¬(A ∩ B).Nonempty := fun ⟨x, hx⟩ => hA ⟨x, (Finset.mem_inter.mp hx).1⟩
        simp [hA, hB, hAB, hinter]
      · have hAB : ¬(A ∪ B).Nonempty := by
          rintro ⟨x, hx⟩
          rcases Finset.mem_union.mp hx with hxA | hxB
          · exact hA ⟨x, hxA⟩
          · exact hB ⟨x, hxB⟩
        have hinter : ¬(A ∩ B).Nonempty := fun ⟨x, hx⟩ => hA ⟨x, (Finset.mem_inter.mp hx).1⟩
        simp [hA, hB, hAB, hinter]
    have hSstar_sub : ({v0} : Finset V) ⊆ xs.toFinset := by
      simpa [Finset.singleton_subset_iff, List.mem_toFinset] using hv0
    have hSstar_card : ({v0} : Finset V).card ≤ ℓ := by
      have : 2 ≤ ℓ := hℓ₀2.trans hℓ
      simp; omega
    have hexp := happrox f hf0 hf_mono hf_sub xs hxs_nodup hxs_len {v0} hSstar_sub hSstar_card
    have hf_v0 : f {v0} = 1 := by simp [f]
    rw [hf_v0, mul_one] at hexp
    have hsumm_μ : Summable fun alg => (μ alg).toReal :=
      ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    have htsum_μ : ∑' alg, (μ alg).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun alg => PMF.apply_ne_top μ alg), μ.tsum_coe,
        ENNReal.toReal_one]
    have hle1 : ∀ alg, (μ alg).toReal * f (alg.run f xs) ≤ (μ alg).toReal := fun alg => by
      have hf1 : f (alg.run f xs) ≤ 1 := by simp only [f]; split_ifs <;> norm_num
      simpa using mul_le_mul_of_nonneg_left hf1 (ENNReal.toReal_nonneg (a := μ alg))
    have hsumm_f : Summable fun alg => (μ alg).toReal * f (alg.run f xs) :=
      Summable.of_nonneg_of_le
        (fun alg => mul_nonneg ENNReal.toReal_nonneg (by simp only [f]; split_ifs <;> norm_num))
        hle1 hsumm_μ
    have htsum_le : ∑' alg, (μ alg).toReal * f (alg.run f xs) ≤ 1 :=
      (hsumm_f.tsum_le_tsum hle1 hsumm_μ).trans_eq htsum_μ
    linarith

/-- Non-degenerate joint-hypothesis witness showing that `ApproximatesSubmodular` is inhabited on
any finite universe `V` (for all `N, ℓ` and `ε ≤ 1 / 2`) by a deterministic `|V|`-bit streaming
algorithm storing all seen elements and returning an exact cardinality-`≤ ℓ` maximizer. -/
theorem streamingSubmodular_nonvacuity_witness (V : Type*) [Fintype V] [DecidableEq V]
    (N ℓ : ℕ) {ε : ℝ} (hε1 : ε ≤ 1 / 2) :
    ∃ μ : PMF (SubmodularStreamAlg V ℓ (Fintype.card V)),
      ApproximatesSubmodular V N ℓ (Fintype.card V) (1 / 2 + ε) μ := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let storedFn (st : Fin (Fintype.card V) → Bool) : Finset V :=
    Finset.univ.filter fun x => st (e x) = true
  let outFn (st : Fin (Fintype.card V) → Bool)
      (oracle : Finset { x : V // x ∈ storedFn st } → ℝ) : Finset V :=
    let cands : Finset (Finset { x : V // x ∈ storedFn st }) :=
      Finset.univ.filter fun T => T.card ≤ ℓ
    have hne : cands.Nonempty := ⟨∅, by simp [cands]⟩
    ((Finset.exists_max_image cands oracle hne).choose).image Subtype.val
  let alg : SubmodularStreamAlg V ℓ (Fintype.card V) :=
    { init := fun _ => false
      stored := storedFn
      stored_init := by ext x; simp [storedFn]
      step := fun a st _ => Function.update st (e a) true
      stored_step_subset := fun a st _ x hx => by
        simp only [storedFn, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_insert]
        by_cases hxa : x = a
        · exact Or.inl hxa
        · right
          simp only [storedFn, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [Function.update_of_ne (e.injective.ne hxa)] at hx
      output := outFn
      output_subset := fun st oracle x hx => by
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        exact y.2
      output_card_le := fun st oracle => by
        dsimp only [outFn]
        refine Finset.card_image_le.trans ?_
        have hmem := (Finset.exists_max_image
          (Finset.univ.filter fun T : Finset { x : V // x ∈ storedFn st } => T.card ≤ ℓ)
          oracle ⟨∅, by simp⟩).choose_spec.1
        exact (Finset.mem_filter.mp hmem).2 }
  have hstored_runList (f : Finset V → ℝ) :
      ∀ (xs : List V) (st : Fin (Fintype.card V) → Bool),
        alg.stored (alg.runList f st xs) = alg.stored st ∪ xs.toFinset := by
    intro xs
    induction xs with
    | nil => intro st; simp [SubmodularStreamAlg.runList]
    | cons a tl ih =>
      intro st
      rw [SubmodularStreamAlg.runList, ih, List.toFinset_cons]
      ext x
      simp only [alg, storedFn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [Function.update_self]
      · simp [hxa]
  refine ⟨PMF.pure alg, fun f hf0 hmono _ xs _ _ Sstar hSsub hScard => ?_⟩
  have hterm :
      ∑' a : SubmodularStreamAlg V ℓ (Fintype.card V),
        ((PMF.pure alg) a).toReal * f (a.run f xs) = f (alg.run f xs) := by
    rw [tsum_eq_single alg]
    · simp
    · intro a ha; simp [PMF.pure_apply_of_ne _ _ ha]
  rw [hterm]
  set stFin := alg.runList f alg.init xs
  have hstored_eq : storedFn stFin = xs.toFinset := by
    have h := hstored_runList f xs alg.init
    simpa [alg.stored_init] using h
  let Tstar : Finset { x : V // x ∈ storedFn stFin } :=
    (storedFn stFin).attach.filter fun x => x.1 ∈ Sstar
  have hTstar_img : Tstar.image Subtype.val = Sstar := by
    ext x
    simp only [Tstar, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨y, _, hy, rfl⟩; exact hy
    · intro hx; exact ⟨x, hstored_eq ▸ hSsub hx, hx, rfl⟩
  have hTstar_card : Tstar.card ≤ ℓ := by
    rw [← Finset.card_image_of_injective Tstar Subtype.val_injective, hTstar_img]
    exact hScard
  have hmax : f (Tstar.image Subtype.val) ≤ f (alg.run f xs) := by
    have hspec := (Finset.exists_max_image
      (Finset.univ.filter fun T : Finset { x : V // x ∈ storedFn stFin } => T.card ≤ ℓ)
      (fun T => f (T.image Subtype.val)) ⟨∅, by simp⟩).choose_spec.2
    exact hspec Tstar (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTstar_card⟩)
  rw [hTstar_img] at hmax
  have hf_nn : 0 ≤ f Sstar := hf0 ▸ hmono (Finset.empty_subset Sstar)
  nlinarith

end Papers.arxiv_2404_07026
