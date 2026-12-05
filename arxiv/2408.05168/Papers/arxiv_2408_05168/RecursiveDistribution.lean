module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Eslava, Sergio I. López, Marco L.
   Ortiz, "A degree-biased cutting process for random recursive trees", arXiv:2408.05168,
   https://arxiv.org/abs/2408.05168. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2408_05168.Defs
public import Papers.arxiv_2408_05168.SplittingAndSize

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Recursive Distribution of Deletion Times and Truncation Impossibility

First-step Markov decomposition for the sequential degree-biased cutting process, exact recursive
distribution of the deletion time $K_n$, and largest-atom truncation analysis from Laura Eslava,
Sergio I. López, and Marco L. Ortiz, *A degree-biased cutting process for random recursive trees*,
`arXiv:2408.05168v2` (`arXiv:2408.05168`), Sections 3 and 3.1:

1. First-step Markov factorization of `cutProcessMeasure n` and exact recursive distribution of
   $K_n$ (`deletionCuts n`) in terms of the cut-size distribution (`\label{prop: recursive}`).
2. Auxiliary cut-size weight $f_n(k)$ (`cutSizeWeight`), non-existence of any unbounded integer law
   whose truncations match $|T_n^{(v_1)}|$ (`\label{eq: contradiction}` / `\label{eq: equiv}`), and
   largest-atom asymptotics at $k = n$ (`\label{rmk: atom}`).

## Main declarations

- Recursive distribution of $K_n$: `firstCutOfProcess`, `map_firstCutOfProcess`,
  `size_cuttingTreeSeq_one`, `measureReal_deletionCuts_two_eq_one`,
  `measureReal_deletionCuts_three_eq_one`, `measureReal_deletionCuts_eq_one`,
  `measureReal_deletionCuts_eq_of_two_le`.
- Truncation impossibility and atom comparison: `cutSizeWeight`,
  `oneCutMeasure_cutSubtreeSize_eq_cutSizeWeight`, `cond_eq_cutSubtreeSize_iff_equiv`,
  `measureReal_singleton_eq_harmonicJumpMass_of_equiv`, `harmonicJumpMass_not_equiv_self`,
  `no_pmf_cond_eq_cutSize`, `no_measure_div_Iic_eq_cutSize`,
  `oneCutMeasure_cutSubtreeSize_self_eq_mul_harmonicJumpMass`,
  `isEquivalent_oneCutMeasure_cutSubtreeSize_self`.

## Source correspondence

- `\label{prop: recursive}`, `\label{eq: K=1}`, `\label{eq: K>1}` in
  `Arxive2.tex`: `measureReal_deletionCuts_two_eq_one`,
  `measureReal_deletionCuts_three_eq_one`, `measureReal_deletionCuts_eq_one`,
  `measureReal_deletionCuts_eq_of_two_le`.
- `\label{dfn: f}`, `\label{eq: contradiction}`, `\label{eq: equiv}`, `\label{rmk: atom}` in
  `Arxive2.tex`: `cutSizeWeight`,
  `oneCutMeasure_cutSubtreeSize_eq_cutSizeWeight`, `cond_eq_cutSubtreeSize_iff_equiv`,
  `measureReal_singleton_eq_harmonicJumpMass_of_equiv`, `harmonicJumpMass_not_equiv_self`,
  `no_pmf_cond_eq_cutSize`, `no_measure_div_Iic_eq_cutSize`,
  `oneCutMeasure_cutSubtreeSize_self_eq_mul_harmonicJumpMass`,
  `isEquivalent_oneCutMeasure_cutSubtreeSize_self`.
-/

public section

namespace Papers.arxiv_2408_05168

open Asymptotics Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Nat Topology

private lemma relabelToIccOfCardEq_comp {V : Type*} [Fintype V] [LinearOrder V] {m₁ m₂ : ℕ}
    (hm₁ : Fintype.card V = m₁) (hm₂ : Fintype.card (Set.Icc 1 m₁) = m₂)
    (T : SimpleGraph.IncreasingTree V) :
    relabelToIccOfCardEq hm₂ (relabelToIccOfCardEq hm₁ T) =
      relabelToIccOfCardEq (hm₁.trans ((card_vertexSet m₁).symm.trans hm₂)) T := by
  have heq : (orderIsoIccOfCardEq hm₂).trans (orderIsoIccOfCardEq hm₁) =
      orderIsoIccOfCardEq (hm₁.trans ((card_vertexSet m₁).symm.trans hm₂)) := orderIso_unique _ _
  ext u v
  rw [relabelToIccOfCardEq_apply_val, SimpleGraph.comap_adj, relabelToIccOfCardEq_apply_val,
    SimpleGraph.comap_adj, relabelToIccOfCardEq_apply_val, SimpleGraph.comap_adj,
    ← OrderIso.trans_apply, ← OrderIso.trans_apply, heq]

/-! ### 4. First-Step Markov Decomposition and Recursive Distribution of $K_n$ -/

private noncomputable def firstCutFromPair {n : ℕ} (hn : 2 ≤ n)
    (q : RecursiveTree n × StepChoice n) : OneCutSpace n :=
  (oneCutEquivProdFin (by omega)).symm
    (q.1, Fin.cast (Nat.max_eq_left (show 1 ≤ n - 1 by omega)) (q.2 ⟨n, Nat.lt_succ_self n⟩))

private lemma measurable_firstCutFromPair {n : ℕ} (hn : 2 ≤ n) :
    Measurable (firstCutFromPair hn) :=
  .of_discrete

/-- First cut `(T_n, e_0)` extracted at step `0` from `ω : CutProcessSpace n` (`2 ≤ n`). -/
noncomputable def firstCutOfProcess {n : ℕ} (hn : 2 ≤ n) (ω : CutProcessSpace n) : OneCutSpace n :=
  firstCutFromPair hn (ω.1, ω.2 0)

private lemma measurable_firstCutOfProcess {n : ℕ} (hn : 2 ≤ n) :
    Measurable (firstCutOfProcess hn) :=
  (measurable_firstCutFromPair hn).comp (measurable_id.prodMap (measurable_pi_apply 0))

private lemma cutStep_congr {n : ℕ} {s₁ s₂ : CutTreeState n} (hs : s₁ = s₂)
    (i₁ : Fin (s₁.size - 1)) (i₂ : Fin (s₂.size - 1)) (hi : i₁.1 = i₂.1) :
    s₁.cutStep i₁ = s₂.cutStep i₂ := by
  subst hs; obtain rfl : i₁ = i₂ := Fin.ext hi; rfl

private lemma stepChoice_val_congr {n : ℕ} (c : StepChoice n) {m₁ m₂ : Fin (n + 1)}
    (hm : m₁ = m₂) : (c m₁).1 = (c m₂).1 := by
  subst hm; rfl

/-- Size of `cuttingTreeSeq n 1 ω` (`2 ≤ n`) equals `oneCutRootSize (firstCutOfProcess hn ω)`. -/
theorem size_cuttingTreeSeq_one {n : ℕ} (hn : 2 ≤ n) (ω : CutProcessSpace n) :
    (cuttingTreeSeq n 1 ω).size = oneCutRootSize (firstCutOfProcess hn ω) := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  have hsz0 : 2 ≤ (cuttingTreeSeq n 0 ω).size := by simp [hn]
  let idx₀ : Fin ((CutTreeState.ofRecursiveTree ω.1).size - 1) :=
    Fin.cast (by rw [CutTreeState.size_ofRecursiveTree])
      (Fin.cast (Nat.max_eq_left (show 1 ≤ n - 1 by omega)) (ω.2 0 ⟨n, Nat.lt_succ_self n⟩))
  have hstep : cuttingTreeSeq n 1 ω = (CutTreeState.ofRecursiveTree ω.1).cutStep idx₀ := by
    rw [cuttingTreeSeq_succ_of_two_le hsz0]
    refine cutStep_congr (cuttingTreeSeq_zero n ω) _ idx₀ ?_
    simp only [Fin.val_cast, idx₀]
    exact stepChoice_val_congr (ω.2 0) (Fin.ext (by simp))
  rw [hstep, CutTreeState.size_cutStep_ofRecursiveTree, oneCutRootSize_def, oneCutSubtreeSize_eq]
  have h1 : (firstCutOfProcess hn ω).1 =
      (ω.1, (treeEdgeEquivFin ω.1 (Fin.cast (by rw [card_vertexSet])
        (Fin.cast (Nat.max_eq_left (show 1 ≤ n - 1 by omega))
          (ω.2 0 ⟨n, Nat.lt_succ_self n⟩)))).1) :=
    oneCutEquivProdFin_symm_val (by omega) _
  rw [congrArg Prod.fst h1, congrArg Prod.snd h1]
  congr 2

private lemma relabel_congr {n ℓ : ℕ} {s₁ s₂ : CutTreeState n} (hs : s₁ = s₂)
    (h₁ : s₁.verts.Nonempty) (h₂ : s₂.verts.Nonempty)
    (hc₁ : Fintype.card (Set.Icc 1 s₁.size) = ℓ) (hc₂ : Fintype.card (Set.Icc 1 s₂.size) = ℓ) :
    relabelToIccOfCardEq hc₁ (s₁.relabel h₁) = relabelToIccOfCardEq hc₂ (s₂.relabel h₂) := by
  subst hs; rfl

private lemma ofRecursiveTree_relabel_eq_self {ℓ : ℕ} (t : RecursiveTree ℓ)
    (hne : (CutTreeState.ofRecursiveTree t).verts.Nonempty) :
    relabelToIccOfCardEq ((card_vertexSet _).trans (CutTreeState.size_ofRecursiveTree t))
      ((CutTreeState.ofRecursiveTree t).relabel hne) = t := by
  let f : Set.Icc 1 ℓ ≃o (CutTreeState.ofRecursiveTree t).verts :=
    ⟨⟨fun x ↦ ⟨x, (CutTreeState.ofRecursiveTree_verts t).symm ▸ Finset.mem_univ x⟩,
      Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hT : (CutTreeState.ofRecursiveTree t).toIncreasingTree hne =
      IncreasingTree.congrOrderIso f t := by
    ext a b
    rw [CutTreeState.toIncreasingTree_val, IncreasingTree.congrOrderIso_apply,
      SimpleGraph.induce_adj, SimpleGraph.comap_adj, CutTreeState.ofRecursiveTree_graph]
    simp [f]
  rw [CutTreeState.relabel_def, relabelToIccOfCardEq_comp, hT, relabelToIccOfCardEq_congrOrderIso,
    relabelToIccOfCardEq_self]

private lemma ofRecursiveTree_cutStep_size_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {T₁ : RecursiveTree m₁} {T₂ : RecursiveTree m₂}
    (hT : relabelToIccOfCardEq ((card_vertexSet m₁).trans hm) T₁ = T₂)
    (i₁ : Fin ((CutTreeState.ofRecursiveTree T₁).size - 1))
    (i₂ : Fin ((CutTreeState.ofRecursiveTree T₂).size - 1)) (hi : i₁.1 = i₂.1) :
    ((CutTreeState.ofRecursiveTree T₁).cutStep i₁).size =
      ((CutTreeState.ofRecursiveTree T₂).cutStep i₂).size := by
  subst hm; rw [relabelToIccOfCardEq_self] at hT; subst hT
  obtain rfl : i₁ = i₂ := Fin.ext hi; rfl

private lemma ofRecursiveTree_cutStep_relabel_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {T₁ : RecursiveTree m₁} {T₂ : RecursiveTree m₂}
    (hT : relabelToIccOfCardEq ((card_vertexSet m₁).trans hm) T₁ = T₂)
    (i₁ : Fin ((CutTreeState.ofRecursiveTree T₁).size - 1))
    (i₂ : Fin ((CutTreeState.ofRecursiveTree T₂).size - 1)) (hi : i₁.1 = i₂.1)
    (h₁ : ((CutTreeState.ofRecursiveTree T₁).cutStep i₁).verts.Nonempty)
    (h₂ : ((CutTreeState.ofRecursiveTree T₂).cutStep i₂).verts.Nonempty)
    (hc : Fintype.card (Set.Icc 1 ((CutTreeState.ofRecursiveTree T₁).cutStep i₁).size) =
      ((CutTreeState.ofRecursiveTree T₂).cutStep i₂).size) :
    relabelToIccOfCardEq hc (((CutTreeState.ofRecursiveTree T₁).cutStep i₁).relabel h₁) =
      ((CutTreeState.ofRecursiveTree T₂).cutStep i₂).relabel h₂ := by
  subst hm; rw [relabelToIccOfCardEq_self] at hT; subst hT
  obtain rfl : i₁ = i₂ := Fin.ext hi; simp

private def restrictStepChoice {n ℓ : ℕ} (hℓn : ℓ ≤ n) (c : StepChoice n) : StepChoice ℓ :=
  fun m ↦ c ⟨m.1, by omega⟩

private lemma relabel_cuttingTreeSeq_one {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (ω : CutProcessSpace n) (hsz : oneCutRootSize (firstCutOfProcess hn ω) = ℓ)
    (hne : (cuttingTreeSeq n 1 ω).verts.Nonempty) :
    relabelToIccOfCardEq ((card_vertexSet _).trans ((size_cuttingTreeSeq_one hn ω).trans hsz))
      ((cuttingTreeSeq n 1 ω).relabel hne) =
      oneCutRootRelabeledMap hℓ1 (firstCutOfProcess hn ω) := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  let x := firstCutOfProcess hn ω
  have hopt : oneCutRootRelabeledOpt ℓ x = some (oneCutRootRelabeledMap hℓ1 x) :=
    oneCutRootRelabeledOpt_eq_some_map hℓ1 hsz
  rcases (oneCutRootRelabeledOpt_eq_some_iff hℓ1 x _).mp hopt with ⟨hv_x, hc_x, ht_x⟩
  have hsz0 : 2 ≤ (cuttingTreeSeq n 0 ω).size := by simp [hn]
  let idx₀ : Fin ((CutTreeState.ofRecursiveTree ω.1).size - 1) :=
    Fin.cast (by rw [CutTreeState.size_ofRecursiveTree])
      (Fin.cast (Nat.max_eq_left (show 1 ≤ n - 1 by omega)) (ω.2 0 ⟨n, Nat.lt_succ_self n⟩))
  have hstep : cuttingTreeSeq n 1 ω = (CutTreeState.ofRecursiveTree ω.1).cutStep idx₀ := by
    rw [cuttingTreeSeq_succ_of_two_le hsz0]
    refine cutStep_congr (cuttingTreeSeq_zero n ω) _ idx₀ ?_
    simp only [Fin.val_cast, idx₀]
    exact stepChoice_val_congr (ω.2 0) (Fin.ext (by simp))
  have hne' : ((CutTreeState.ofRecursiveTree ω.1).cutStep idx₀).verts.Nonempty := hstep ▸ hne
  have hx1 : x.1 = (ω.1, (treeEdgeEquivFin ω.1 (Fin.cast (by simp) idx₀)).1) := by
    have hval := oneCutEquivProdFin_symm_val (by omega)
      (ω.1, Fin.cast (Nat.max_eq_left (show 1 ≤ n - 1 by omega)) (ω.2 0 ⟨n, Nat.lt_succ_self n⟩))
    refine hval.trans (Prod.ext rfl ?_)
    apply congrArg (fun j ↦ (treeEdgeEquivFin ω.1 j).1); ext; simp [idx₀]
  have hx_fst : x.1.1 = ω.1 := congrArg Prod.fst hx1
  have hx_snd : x.1.2 = (treeEdgeEquivFin ω.1 (Fin.cast (by simp) idx₀)).1 :=
    congrArg Prod.snd hx1
  have hv₀ : cutLowerVertex (treeEdgeEquivFin ω.1 (Fin.cast (by simp) idx₀)).1 ≠
      minVertex (Set.Icc 1 n) := hx_snd ▸ hv_x
  have hrel0 := CutTreeState.relabel_cutStep_ofRecursiveTree ω.1 idx₀ hv₀ hne'
  rw [relabel_congr hstep hne hne' _
    ((card_vertexSet _).trans ((congrArg CutTreeState.size hstep).symm.trans
      ((size_cuttingTreeSeq_one hn ω).trans hsz)))]
  rw [← ht_x]
  have hcr : ∀ (t₁ t₂ : RecursiveTree n) (e₁ e₂ : Sym2 (Set.Icc 1 n)) (ht : t₁ = t₂)
      (he : e₁ = e₂) (hv₁ : cutLowerVertex e₁ ≠ minVertex (Set.Icc 1 n))
      (hv₂ : cutLowerVertex e₂ ≠ minVertex (Set.Icc 1 n))
      (hc₁ : Fintype.card (Set.Icc 1 (Fintype.card (Set.Icc 1 n) - cutSubtreeSize t₁ e₁)) = ℓ)
      (hc₂ : Fintype.card (Set.Icc 1 (Fintype.card (Set.Icc 1 n) - cutSubtreeSize t₂ e₂)) = ℓ),
      relabelToIccOfCardEq hc₁ (cutRootRelabeled t₁ e₁ hv₁) =
        relabelToIccOfCardEq hc₂ (cutRootRelabeled t₂ e₂ hv₂) := by
    intro t₁ t₂ e₁ e₂ ht he _ _ _ _; subst ht; subst he; rfl
  rw [hcr x.1.1 ω.1 x.1.2 _ hx_fst hx_snd hv_x hv₀ hc_x
    ((card_vertexSet _).trans ((congrArg (· - cutSubtreeSize _ _) (card_vertexSet n)).trans
      ((CutTreeState.size_cutStep_ofRecursiveTree ω.1 idx₀).symm.trans
        ((congrArg CutTreeState.size hstep).symm.trans
          ((size_cuttingTreeSeq_one hn ω).trans hsz)))))]
  rw [← hrel0, relabelToIccOfCardEq_comp]

private lemma cuttingTreeSeq_succ_sim {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (ω : CutProcessSpace n) (hsz1 : oneCutRootSize (firstCutOfProcess hn ω) = ℓ) :
    let ω' : CutProcessSpace ℓ :=
      (oneCutRootRelabeledMap hℓ1 (firstCutOfProcess hn ω),
        fun t ↦ restrictStepChoice hℓn (ω.2 (t + 1)))
    ∀ t : ℕ, ∃ hsz : (cuttingTreeSeq n (t + 1) ω).size = (cuttingTreeSeq ℓ t ω').size,
      ∀ (h₁ : (cuttingTreeSeq n (t + 1) ω).verts.Nonempty)
        (h₂ : (cuttingTreeSeq ℓ t ω').verts.Nonempty),
        relabelToIccOfCardEq ((card_vertexSet _).trans hsz)
          ((cuttingTreeSeq n (t + 1) ω).relabel h₁) = (cuttingTreeSeq ℓ t ω').relabel h₂ := by
  intro ω' t
  induction t with
  | zero =>
    have hsz : (cuttingTreeSeq n 1 ω).size = (cuttingTreeSeq ℓ 0 ω').size := by
      rw [size_cuttingTreeSeq_one hn ω, hsz1, cuttingTreeSeq_zero,
        CutTreeState.size_ofRecursiveTree]
    refine ⟨hsz, fun h₁ h₂ ↦ ?_⟩
    have h₂' : (CutTreeState.ofRecursiveTree ω'.1).verts.Nonempty :=
      (cuttingTreeSeq_zero ℓ ω') ▸ h₂
    apply (relabelToIccOfCardEq ((card_vertexSet _).trans
      ((congrArg CutTreeState.size (cuttingTreeSeq_zero ℓ ω')).trans
        (CutTreeState.size_ofRecursiveTree ω'.1)))).injective
    rw [relabelToIccOfCardEq_comp, relabel_cuttingTreeSeq_one hn hℓ1 ω hsz1 h₁,
      relabel_congr (cuttingTreeSeq_zero ℓ ω') h₂ h₂' _
        ((card_vertexSet _).trans (CutTreeState.size_ofRecursiveTree ω'.1)),
      ofRecursiveTree_relabel_eq_self ω'.1 h₂']
  | succ t ih =>
    rcases ih with ⟨hsz, hrel⟩
    by_cases h2 : 2 ≤ (cuttingTreeSeq n (t + 1) ω).size
    · have h2' : 2 ≤ (cuttingTreeSeq ℓ t ω').size := hsz ▸ h2
      let s₁ := cuttingTreeSeq n (t + 1) ω
      let s₂ := cuttingTreeSeq ℓ t ω'
      have hs₁_2 : 2 ≤ s₁.size := h2
      have hs₂_2 : 2 ≤ s₂.size := h2'
      have hs₁ : s₁.verts.Nonempty := Finset.card_pos.mp (by rw [← CutTreeState.size_def]; omega)
      have hs₂ : s₂.verts.Nonempty := Finset.card_pos.mp (by rw [← CutTreeState.size_def]; omega)
      have hstep₁ := cuttingTreeSeq_succ_of_two_le h2
      have hstep₂ := cuttingTreeSeq_succ_of_two_le h2'
      let idx₁ : Fin (s₁.size - 1) := Fin.cast (Nat.max_eq_left (by omega))
        (ω.2 (t + 1) ⟨s₁.size, Nat.lt_succ_of_le s₁.size_le⟩)
      let idx₂ : Fin (s₂.size - 1) := Fin.cast (Nat.max_eq_left (by omega))
        (ω'.2 t ⟨s₂.size, Nat.lt_succ_of_le s₂.size_le⟩)
      have hidx : (Fin.cast (by simp) idx₁ :
          Fin ((CutTreeState.ofRecursiveTree (s₁.relabel hs₁)).size - 1)).1 =
          (Fin.cast (by simp) idx₂ :
            Fin ((CutTreeState.ofRecursiveTree (s₂.relabel hs₂)).size - 1)).1 := by
        simp only [Fin.val_cast, idx₁, idx₂, ω', restrictStepChoice]
        exact stepChoice_val_congr (ω.2 (t + 1)) (Fin.ext hsz)
      have hsz_next : (cuttingTreeSeq n (t + 2) ω).size = (cuttingTreeSeq ℓ (t + 1) ω').size := by
        rw [hstep₁, hstep₂, ← s₁.size_cutStep_ofRecursiveTree_relabel idx₁ hs₁,
          ← s₂.size_cutStep_ofRecursiveTree_relabel idx₂ hs₂]
        exact ofRecursiveTree_cutStep_size_congr hsz (hrel hs₁ hs₂) _ _ hidx
      refine ⟨hsz_next, fun hne₁ hne₂ ↦ ?_⟩
      have hne₁' : (s₁.cutStep idx₁).verts.Nonempty := hstep₁ ▸ hne₁
      have hne₂' : (s₂.cutStep idx₂).verts.Nonempty := hstep₂ ▸ hne₂
      have hne₁₀ : ((CutTreeState.ofRecursiveTree (s₁.relabel hs₁)).cutStep
          (Fin.cast (by simp) idx₁)).verts.Nonempty :=
        Finset.card_pos.mp (by
          rw [← CutTreeState.size_def, s₁.size_cutStep_ofRecursiveTree_relabel idx₁ hs₁]
          exact Finset.card_pos.mpr hne₁')
      have hne₂₀ : ((CutTreeState.ofRecursiveTree (s₂.relabel hs₂)).cutStep
          (Fin.cast (by simp) idx₂)).verts.Nonempty :=
        Finset.card_pos.mp (by
          rw [← CutTreeState.size_def, s₂.size_cutStep_ofRecursiveTree_relabel idx₂ hs₂]
          exact Finset.card_pos.mpr hne₂')
      apply (relabelToIccOfCardEq ((card_vertexSet _).trans
        (congrArg CutTreeState.size hstep₂))).injective
      rw [relabelToIccOfCardEq_comp,
        relabel_congr hstep₁ hne₁ hne₁' _
          ((card_vertexSet _).trans ((congrArg CutTreeState.size hstep₁).symm.trans
            (hsz_next.trans (congrArg CutTreeState.size hstep₂)))),
        relabel_congr hstep₂ hne₂ hne₂' _ (card_vertexSet _), relabelToIccOfCardEq_self,
        ← s₁.relabel_cutStep_ofRecursiveTree_relabel idx₁ hs₁ hne₁' hne₁₀,
        ← s₂.relabel_cutStep_ofRecursiveTree_relabel idx₂ hs₂ hne₂' hne₂₀,
        relabelToIccOfCardEq_comp]
      apply (relabelToIccOfCardEq ((card_vertexSet _).trans
        (s₂.size_cutStep_ofRecursiveTree_relabel idx₂ hs₂).symm)).injective
      rw [relabelToIccOfCardEq_comp, relabelToIccOfCardEq_comp, relabelToIccOfCardEq_self]
      exact ofRecursiveTree_cutStep_relabel_congr hsz (hrel hs₁ hs₂) _ _ hidx hne₁₀ hne₂₀ _
    · have hlt₁ : (cuttingTreeSeq n (t + 1) ω).size < 2 := lt_of_not_ge h2
      have hlt₂ : (cuttingTreeSeq ℓ t ω').size < 2 := hsz ▸ hlt₁
      have hstep₁ := cuttingTreeSeq_succ_of_lt_two hlt₁
      have hstep₂ := cuttingTreeSeq_succ_of_lt_two hlt₂
      have hsz_next : (cuttingTreeSeq n (t + 2) ω).size = (cuttingTreeSeq ℓ (t + 1) ω').size := by
        rw [hstep₁, hstep₂, hsz]
      refine ⟨hsz_next, fun hne₁ hne₂ ↦ ?_⟩
      have hne₁' : (cuttingTreeSeq n (t + 1) ω).verts.Nonempty := hstep₁ ▸ hne₁
      have hne₂' : (cuttingTreeSeq ℓ t ω').verts.Nonempty := hstep₂ ▸ hne₂
      apply (relabelToIccOfCardEq ((card_vertexSet _).trans
        (congrArg CutTreeState.size hstep₂))).injective
      rw [relabelToIccOfCardEq_comp,
        relabel_congr hstep₁ hne₁ hne₁' _ ((card_vertexSet _).trans hsz),
        relabel_congr hstep₂ hne₂ hne₂' _ (card_vertexSet _), relabelToIccOfCardEq_self]
      exact hrel hne₁' hne₂'

private lemma deletionCuts_eq_succ_of_rootSize {n ℓ : ℕ} (hn : 4 ≤ n) (hℓ2 : 2 ≤ ℓ)
    (hℓn : ℓ ≤ n - 2) (ω : CutProcessSpace n)
    (hsz1 : oneCutRootSize (firstCutOfProcess (by omega) ω) = ℓ) :
    deletionCuts n ω =
      deletionCuts ℓ
        (oneCutRootRelabeledMap (by omega) (firstCutOfProcess (by omega) ω),
          fun t ↦ restrictStepChoice (by omega) (ω.2 (t + 1))) + 1 := by
  set ω' : CutProcessSpace ℓ :=
    (oneCutRootRelabeledMap (by omega) (firstCutOfProcess (by omega) ω),
      fun t ↦ restrictStepChoice (by omega) (ω.2 (t + 1)))
  have hsim := fun t ↦ (cuttingTreeSeq_succ_sim (by omega) (by omega) (by omega) ω hsz1 t).1
  have hiff : ∀ m : ℕ, 1 ≤ m → (deletionCuts n ω ≤ m + 1 ↔ deletionCuts ℓ ω' ≤ m) := fun m hm ↦ by
    rw [deletionCuts_le_iff (by omega) (by omega) ω, deletionCuts_le_iff hℓ2 hm ω', hsim m]
  have hd_ge1 : 1 ≤ deletionCuts ℓ ω' := one_le_deletionCuts hℓ2 ω'
  have hn_not_le1 : ¬ deletionCuts n ω ≤ 1 := by
    rw [deletionCuts_le_iff (by omega) le_rfl ω, size_cuttingTreeSeq_one (by omega) ω, hsz1]; omega
  have hn_ge2 : 2 ≤ deletionCuts n ω := by omega
  refine le_antisymm ((hiff _ hd_ge1).mpr le_rfl) ?_
  have hle := (hiff (deletionCuts n ω - 1) (by omega)).mp (by omega)
  omega

private lemma prod_uniformOn_univ {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite α] [Nonempty α] [MeasurableSpace β] [DiscreteMeasurableSpace β] [Finite β] :
    (uniformOn (Set.univ : Set α)).prod (uniformOn (Set.univ : Set β)) =
      uniformOn (Set.univ : Set (α × β)) := by
  cases nonempty_fintype α; cases nonempty_fintype β
  refine Measure.ext_of_singleton fun p ↦ ?_
  have hp : ({p} : Set (α × β)) = {p.1} ×ˢ {p.2} := by ext q; simp [Prod.ext_iff]
  rw [hp, Measure.prod_prod, ← hp]
  simp only [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton, Finset.mem_univ,
    ↓reduceIte, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]

private lemma map_fst_equiv_uniformOn_univ {α β γ : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Finite α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] [Finite β] [Nonempty β] [MeasurableSpace γ]
    [DiscreteMeasurableSpace γ] [Finite γ] [Nonempty γ] (e : α ≃ β × γ) :
    (uniformOn (Set.univ : Set α)).map (fun a ↦ (e a).1) = uniformOn (Set.univ : Set β) := by
  have hcomp : (fun a ↦ (e a).1) = Prod.fst ∘ e := rfl
  rw [hcomp, ← Measure.map_map measurable_fst .of_discrete, Equiv.map_uniformOn_univ e,
    ← prod_uniformOn_univ, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_firstCutChoice {n : ℕ} (hn : 2 ≤ n) :
    (uniformOn (Set.univ : Set (StepChoice n))).map
      (fun c : StepChoice n ↦ Fin.cast (Nat.max_eq_left (show 1 ≤ n - 1 by omega))
        (c ⟨n, Nat.lt_succ_self n⟩)) =
      uniformOn (Set.univ : Set (Fin (n - 1))) := by
  let _inst : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let e : StepChoice n ≃ Fin (n - 1) ×
      (∀ m : {m : Fin (n + 1) // m ≠ ⟨n, Nat.lt_succ_self n⟩}, Fin (max (m.1.1 - 1) 1)) :=
    (Equiv.piSplitAt ⟨n, Nat.lt_succ_self n⟩ (fun m : Fin (n + 1) ↦ Fin (max (m.1 - 1) 1))).trans
      (Equiv.prodCongr (finCongr (Nat.max_eq_left (show 1 ≤ n - 1 by omega))) (Equiv.refl _))
  let _instG : Nonempty (∀ m : {m : Fin (n + 1) // m ≠ ⟨n, Nat.lt_succ_self n⟩},
      Fin (max (m.1.1 - 1) 1)) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  exact map_fst_equiv_uniformOn_univ e

private lemma map_restrictStepChoice {n ℓ : ℕ} (hℓn : ℓ ≤ n) :
    (uniformOn (Set.univ : Set (StepChoice n))).map (restrictStepChoice hℓn) =
      uniformOn (Set.univ : Set (StepChoice ℓ)) := by
  let eqSub : {m : Fin (n + 1) // m.1 < ℓ + 1} ≃ Fin (ℓ + 1) :=
    { toFun := fun m ↦ ⟨m.1.1, m.2⟩
      invFun := fun m ↦ ⟨⟨m.1, by omega⟩, m.2⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  let e : StepChoice n ≃ StepChoice ℓ ×
      (∀ m : {m : Fin (n + 1) // ¬ m.1 < ℓ + 1}, Fin (max (m.1.1 - 1) 1)) :=
    (Equiv.piEquivPiSubtypeProd (fun m : Fin (n + 1) ↦ m.1 < ℓ + 1)
      (fun m ↦ Fin (max (m.1 - 1) 1))).trans
      (Equiv.prodCongr (Equiv.piCongrLeft' _ eqSub) (Equiv.refl _))
  let _instG : Nonempty (∀ m : {m : Fin (n + 1) // ¬ m.1 < ℓ + 1}, Fin (max (m.1.1 - 1) 1)) :=
    ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hfun : restrictStepChoice hℓn = fun c ↦ (e c).1 := by
    funext c m
    simp [e, eqSub, restrictStepChoice, Equiv.piEquivPiSubtypeProd, Equiv.piCongrLeft'_apply]
  rw [hfun]; exact map_fst_equiv_uniformOn_univ e

private lemma map_shiftSplit_infinitePi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun ξ : ℕ → α ↦ (ξ 0, fun t ↦ ξ (t + 1))) =
      ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  let sh : (ℕ → α) → α × (ℕ → α) := fun ξ ↦ (ξ 0, fun t ↦ ξ (t + 1))
  let unsh : α × (ℕ → α) → (ℕ → α) := fun p t ↦ Nat.casesOn t p.1 p.2
  have hsh : Measurable sh :=
    (measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + 1))
  have hunsh : Measurable unsh :=
    measurable_pi_iff.mpr fun t ↦ Nat.casesOn t measurable_fst
      (fun k ↦ (measurable_pi_apply k).comp measurable_snd)
  have hmap_unsh : (ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map unsh =
      Measure.infinitePi fun _ : ℕ ↦ ν := by
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ ν) fun s t ht ↦ ?_
    let A₀ : Set α := if 0 ∈ s then t 0 else Set.univ
    let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
    have hpre : unsh ⁻¹' Set.pi (s : Set ℕ) t = A₀ ×ˢ Set.pi (s' : Set ℕ) (fun j ↦ t (j + 1)) := by
      ext ⟨x₀, ξ⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A₀, s',
        Finset.mem_preimage]
      constructor
      · intro h
        refine ⟨?_, fun j hj ↦ h (j + 1) hj⟩
        split_ifs with h0
        · exact h 0 h0
        · exact Set.mem_univ _
      · rintro ⟨hx₀, hξ⟩ k hk
        cases k with
        | zero => simp only [hk, ↓reduceIte] at hx₀; exact hx₀
        | succ j => exact hξ j hk
    rw [Measure.map_apply hunsh (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i), hpre,
      Measure.prod_prod, Measure.infinitePi_pi (fun _ : ℕ ↦ ν) (fun j _ ↦ ht (j + 1))]
    by_cases h0 : 0 ∈ s
    · have hs_eq : s = insert 0 (s'.map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext k; cases k <;> simp [s', h0]
      have h0_not : 0 ∉ s'.map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
      dsimp only [A₀]; rw [ite_eq_left h0]
      conv_rhs => rw [hs_eq, Finset.prod_insert h0_not, Finset.prod_map]
      rfl
    · have hs_eq : s = s'.map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext k; cases k <;> simp [s', h0]
      dsimp only [A₀]; rw [ite_eq_right h0, measure_univ, one_mul]
      conv_rhs => rw [hs_eq, Finset.prod_map]
      rfl
  calc
    (Measure.infinitePi fun _ : ℕ ↦ ν).map sh
      = ((ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map unsh).map sh := by rw [hmap_unsh]
    _ = (ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map (sh ∘ unsh) := Measure.map_map hsh hunsh
    _ = ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
        have hid : sh ∘ unsh = id := funext fun ⟨_, _⟩ ↦ rfl
        rw [hid, Measure.map_id]

private lemma map_prod_stepChoice_eq_oneCutMeasure {n : ℕ} (hn : 2 ≤ n) :
    ((rrtMeasure n).prod (uniformOn (Set.univ : Set (StepChoice n)))).map (firstCutFromPair hn) =
      oneCutMeasure n := by
  let _instR : Nonempty (RecursiveTree n) := nonempty_recursiveTree (by omega)
  let _instF : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let _instD : DiscreteMeasurableSpace (OneCutSpace n) := ⟨measurableSet_oneCutSpace⟩
  let _instP1 : IsProbabilityMeasure (rrtMeasure n) := isProbabilityMeasure_rrtMeasure (by omega)
  let g₁ : StepChoice n → Fin (n - 1) := fun c ↦
    Fin.cast (Nat.max_eq_left (show 1 ≤ n - 1 by omega)) (c ⟨n, Nat.lt_succ_self n⟩)
  have hcomp : firstCutFromPair hn = (oneCutEquivProdFin (by omega)).symm ∘ Prod.map id g₁ := rfl
  rw [hcomp, ← Measure.map_map .of_discrete (measurable_id.prodMap .of_discrete),
    ← Measure.map_prod_map _ _ measurable_id .of_discrete,
    Measure.map_id, map_firstCutChoice hn, rrtMeasure_def, prod_uniformOn_univ,
    Equiv.map_uniformOn_univ, oneCutMeasure_def]

/-- Pushforward of `cutProcessMeasure n` under `firstCutOfProcess hn` (`2 ≤ n`) equals
`oneCutMeasure n`. -/
theorem map_firstCutOfProcess {n : ℕ} (hn : 2 ≤ n) :
    (cutProcessMeasure n).map (firstCutOfProcess hn) = oneCutMeasure n := by
  let _instP : IsProbabilityMeasure (rrtMeasure n) := isProbabilityMeasure_rrtMeasure (by omega)
  have hcomp : firstCutOfProcess hn =
      firstCutFromPair hn ∘ Prod.map id (fun ξ : ℕ → StepChoice n ↦ ξ 0) := rfl
  rw [cutProcessMeasure_def, hcomp,
    ← Measure.map_map (measurable_firstCutFromPair hn)
      (measurable_id.prodMap (measurable_pi_apply 0)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0),
    Measure.map_id, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦
      (uniformOn Set.univ : Measure (StepChoice n))) 0,
    map_prod_stepChoice_eq_oneCutMeasure hn]

private lemma map_firstCut_and_tail {n ℓ : ℕ} (hn : 2 ≤ n) (hℓn : ℓ ≤ n) :
    (cutProcessMeasure n).map
      (fun ω : CutProcessSpace n ↦
        (firstCutOfProcess hn ω, fun t ↦ restrictStepChoice hℓn (ω.2 (t + 1)))) =
      (oneCutMeasure n).prod
        (Measure.infinitePi fun _ : ℕ ↦ (uniformOn Set.univ : Measure (StepChoice ℓ))) := by
  let _instPr : IsProbabilityMeasure (rrtMeasure n) := isProbabilityMeasure_rrtMeasure (by omega)
  let νn : Measure (StepChoice n) := uniformOn Set.univ
  let sh : (ℕ → StepChoice n) → StepChoice n × (ℕ → StepChoice n) :=
    fun ξ ↦ (ξ 0, fun t ↦ ξ (t + 1))
  have hsh : Measurable sh :=
    (measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + 1))
  let f2 : (ℕ → StepChoice n) → (ℕ → StepChoice ℓ) :=
    fun ξ t ↦ restrictStepChoice hℓn (ξ t)
  have hf1 : Measurable (firstCutFromPair hn) := measurable_firstCutFromPair hn
  have hf2 : Measurable f2 :=
    measurable_pi_iff.mpr fun t ↦
      (Measurable.of_discrete (f := restrictStepChoice hℓn)).comp (measurable_pi_apply t)
  have hassoc : ((rrtMeasure n).prod (νn.prod (Measure.infinitePi fun _ : ℕ ↦ νn))).map
      (MeasurableEquiv.prodAssoc).symm =
      ((rrtMeasure n).prod νn).prod (Measure.infinitePi fun _ : ℕ ↦ νn) := by
    rw [← Measure.prodAssoc_prod, Measure.map_map (MeasurableEquiv.prodAssoc).symm.measurable
      (MeasurableEquiv.prodAssoc).measurable]
    have hid : (MeasurableEquiv.prodAssoc (α := RecursiveTree n) (β := StepChoice n)
        (γ := ℕ → StepChoice n)).symm ∘ MeasurableEquiv.prodAssoc = id :=
      funext fun _ ↦ rfl
    rw [hid, Measure.map_id]
  have htot : (fun ω : CutProcessSpace n ↦
      (firstCutOfProcess hn ω, fun t ↦ restrictStepChoice hℓn (ω.2 (t + 1)))) =
      (Prod.map (firstCutFromPair hn) f2 ∘ (MeasurableEquiv.prodAssoc).symm) ∘
        Prod.map id sh := rfl
  rw [cutProcessMeasure_def, htot,
    ← Measure.map_map ((hf1.prodMap hf2).comp (MeasurableEquiv.prodAssoc).symm.measurable)
      (measurable_id.prodMap hsh),
    ← Measure.map_prod_map _ _ measurable_id hsh,
    Measure.map_id, map_shiftSplit_infinitePi νn,
    ← Measure.map_map (hf1.prodMap hf2) (MeasurableEquiv.prodAssoc).symm.measurable,
    hassoc,
    ← Measure.map_prod_map _ _ hf1 hf2,
    map_prod_stepChoice_eq_oneCutMeasure hn]
  dsimp only [f2, νn]
  rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ uniformOn Set.univ) (fun _ ↦ Measurable.of_discrete)]
  simp_rw [map_restrictStepChoice hℓn]

/-- Under `cutProcessMeasure 2`, $K_2 = 1$ with probability `1` (Proposition 3.2). -/
theorem measureReal_deletionCuts_two_eq_one :
    (cutProcessMeasure 2).real {ω : CutProcessSpace 2 | deletionCuts 2 ω = 1} = 1 := by
  let _inst : IsProbabilityMeasure (cutProcessMeasure 2) :=
    isProbabilityMeasure_cutProcessMeasure (by decide)
  simp [probReal_univ]

/-- Under `cutProcessMeasure 3`, $K_3 = 1$ with probability `1` (Proposition 3.2). -/
theorem measureReal_deletionCuts_three_eq_one :
    (cutProcessMeasure 3).real {ω : CutProcessSpace 3 | deletionCuts 3 ω = 1} = 1 := by
  let _inst : IsProbabilityMeasure (cutProcessMeasure 3) :=
    isProbabilityMeasure_cutProcessMeasure (by decide)
  simp [probReal_univ]

/-- Probability of erasing $T_n$ in a single degree-biased cut (`2 ≤ n`, Proposition 3.2,
`\eqref{eq: K=1}`):
$\mathbf{P}(K_n = 1) = \frac{H_{n - 2}}{(n - 1)^2} + \frac{H_{n - 1}}{n - 1}$. -/
theorem measureReal_deletionCuts_eq_one {n : ℕ} (hn : 2 ≤ n) :
    (cutProcessMeasure n).real {ω : CutProcessSpace n | deletionCuts n ω = 1} =
      (harmonic (n - 2) : ℝ) / (((n : ℝ) - 1) ^ 2) +
        (harmonic (n - 1) : ℝ) / ((n : ℝ) - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [measureReal_deletionCuts_two_eq_one]; norm_num
  · have hm := measurable_firstCutOfProcess hn
    have hev : {ω : CutProcessSpace n | deletionCuts n ω = 1} =
        firstCutOfProcess hn ⁻¹'
          ({x : OneCutSpace n | oneCutSubtreeSize x = n - 1} ∪
            {x : OneCutSpace n | oneCutSubtreeSize x = n}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union]
      have hge1 := one_le_deletionCuts hn ω
      have hle_n := oneCutSubtreeSize_le (firstCutOfProcess hn ω)
      have h1 : deletionCuts n ω = 1 ↔ deletionCuts n ω ≤ 1 := by omega
      rw [h1, deletionCuts_le_iff hn le_rfl ω, size_cuttingTreeSeq_one hn ω, oneCutRootSize_def]
      omega
    let _instP : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn
    have hdisj : Disjoint {x : OneCutSpace n | oneCutSubtreeSize x = n - 1}
        {x : OneCutSpace n | oneCutSubtreeSize x = n} := by
      rw [Set.disjoint_left]; intro x h1 h2
      change oneCutSubtreeSize x = n - 1 at h1; change oneCutSubtreeSize x = n at h2; omega
    rw [hev, ← map_measureReal_apply hm ((measurableSet_oneCutSpace _).union
        (measurableSet_oneCutSpace _)), map_firstCutOfProcess hn,
      measureReal_union hdisj (measurableSet_oneCutSpace _),
      oneCutMeasure_cutSubtreeSize_eq hn (n - 1),
      ite_eq_left (show 2 ≤ n - 1 ∧ n - 1 < n by omega),
      oneCutMeasure_cutSubtreeSize_eq hn n,
      ite_eq_right (show ¬ (2 ≤ n ∧ n < n) by omega), ite_eq_left rfl]
    congr 1
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    rw [show n - 1 - 1 = n - 2 by omega, hn_sub, show (n : ℝ) - 1 + 1 = (n : ℝ) by ring]
    field_simp

/-- Recursive distribution of $K_n$ (`4 ≤ n`, `2 ≤ j`, Proposition 3.2, `\eqref{eq: K>1}`):
$\mathbf{P}(K_n = j) = \sum_{k = 2}^{n - 2} \frac{n H_{k - 1}}{k(k + 1)(n - 1)}
\mathbf{P}(K_{n - k} = j - 1)$. -/
theorem measureReal_deletionCuts_eq_of_two_le {n j : ℕ} (hn : 4 ≤ n) (hj : 2 ≤ j) :
    (cutProcessMeasure n).real {ω : CutProcessSpace n | deletionCuts n ω = j} =
      ∑ k ∈ Finset.Icc 2 (n - 2),
        ((n : ℝ) * (harmonic (k - 1) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) - 1))) *
          (cutProcessMeasure (n - k)).real
            {ω' : CutProcessSpace (n - k) | deletionCuts (n - k) ω' = j - 1} := by
  classical
  let _instPn : IsProbabilityMeasure (cutProcessMeasure n) :=
    isProbabilityMeasure_cutProcessMeasure (by omega)
  have hm_fc := measurable_firstCutOfProcess (n := n) (by omega)
  have hpart : {ω : CutProcessSpace n | deletionCuts n ω = j} =
      ⋃ k ∈ Finset.Icc 2 (n - 2),
        {ω : CutProcessSpace n |
          oneCutSubtreeSize (firstCutOfProcess (by omega) ω) = k ∧ deletionCuts n ω = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    refine ⟨fun hdj ↦ ⟨oneCutSubtreeSize (firstCutOfProcess (by omega) ω), ⟨?_, ?_⟩, rfl, hdj⟩,
      fun ⟨_, _, _, hdj⟩ ↦ hdj⟩
    · exact two_le_oneCutSubtreeSize _
    · by_contra hgt
      have hle1 : (cuttingTreeSeq n 1 ω).size ≤ 1 := by
        rw [size_cuttingTreeSeq_one (by omega) ω, oneCutRootSize_def]; omega
      have hd1 := (deletionCuts_le_iff (by omega) le_rfl ω).mpr hle1
      omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 (n - 2) : Set ℕ)
      (fun k ↦ {ω : CutProcessSpace n |
        oneCutSubtreeSize (firstCutOfProcess (by omega) ω) = k ∧ deletionCuts n ω = j}) := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hmeas_piece : ∀ k ∈ Finset.Icc 2 (n - 2), MeasurableSet {ω : CutProcessSpace n |
      oneCutSubtreeSize (firstCutOfProcess (by omega) ω) = k ∧ deletionCuts n ω = j} :=
    fun k _ ↦
      (hm_fc (measurableSet_oneCutSpace {x : OneCutSpace n | oneCutSubtreeSize x = k})).inter
      (measurable_deletionCuts n (measurableSet_singleton j))
  rw [hpart, measureReal_biUnion_finset hdisj hmeas_piece]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn2⟩
  set ℓ := n - k
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓn : ℓ ≤ n - 2 := by omega
  let Φ : CutProcessSpace n → OneCutSpace n × (ℕ → StepChoice ℓ) :=
    fun ω ↦ (firstCutOfProcess (by omega) ω, fun t ↦ restrictStepChoice (by omega) (ω.2 (t + 1)))
  have hΦ : Measurable Φ :=
    hm_fc.prodMk (measurable_pi_iff.mpr fun t ↦
      (Measurable.of_discrete (f := restrictStepChoice (n := n) (ℓ := ℓ) (by omega))).comp
        ((measurable_pi_apply (t + 1)).comp measurable_snd))
  let A : RecursiveTree ℓ → Set (OneCutSpace n) :=
    fun t'' ↦ {x : OneCutSpace n | oneCutRootRelabeledOpt ℓ x = some t''}
  let B : RecursiveTree ℓ → Set (ℕ → StepChoice ℓ) :=
    fun t'' ↦ {ξ : ℕ → StepChoice ℓ | deletionCuts ℓ (t'', ξ) = j - 1}
  have hB : ∀ t'', MeasurableSet (B t'') := fun t'' ↦
    ((measurable_deletionCuts ℓ).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton (j - 1))
  have hE_meas : MeasurableSet (⋃ t'' ∈ (Finset.univ : Finset (RecursiveTree ℓ)),
      A t'' ×ˢ B t'') :=
    Finset.measurableSet_biUnion _ fun t'' _ ↦ (measurableSet_oneCutSpace _).prod (hB t'')
  have hpre : {ω : CutProcessSpace n |
      oneCutSubtreeSize (firstCutOfProcess (by omega) ω) = k ∧ deletionCuts n ω = j} =
      Φ ⁻¹' (⋃ t'' ∈ (Finset.univ : Finset (RecursiveTree ℓ)), A t'' ×ˢ B t'') := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, Finset.mem_univ, exists_prop,
      true_and, Set.mem_prod, Φ, A, B]
    constructor
    · rintro ⟨hsz_k, hdj⟩
      have hroot : oneCutRootSize (firstCutOfProcess (by omega) ω) = ℓ := by
        rw [oneCutRootSize_def, hsz_k]
      let t'' := oneCutRootRelabeledMap (by omega : 1 ≤ ℓ) (firstCutOfProcess (by omega) ω)
      refine ⟨t'', oneCutRootRelabeledOpt_eq_some_map (by omega) hroot, ?_⟩
      · have hsucc := deletionCuts_eq_succ_of_rootSize hn hℓ2 hℓn ω hroot
        change deletionCuts n ω = deletionCuts ℓ (t'', _) + 1 at hsucc
        change deletionCuts ℓ (t'', _) = j - 1
        omega
    · rintro ⟨t'', hopt, hdel⟩
      rcases oneCutRootSize_and_map_of_opt (by omega : 1 ≤ ℓ) hopt with ⟨hroot, hmap_eq⟩
      have hsz_k : oneCutSubtreeSize (firstCutOfProcess (by omega) ω) = k := by
        have hle := oneCutSubtreeSize_le (firstCutOfProcess (by omega) ω)
        rw [oneCutRootSize_def] at hroot; omega
      have hsucc := deletionCuts_eq_succ_of_rootSize hn hℓ2 hℓn ω hroot
      rw [hmap_eq] at hsucc
      exact ⟨hsz_k, by omega⟩
  let μtail : Measure (ℕ → StepChoice ℓ) :=
    Measure.infinitePi fun _ : ℕ ↦ (uniformOn Set.univ : Measure (StepChoice ℓ))
  let _instP1 : IsProbabilityMeasure (oneCutMeasure n) :=
    isProbabilityMeasure_oneCutMeasure (by omega)
  let _instPr : IsProbabilityMeasure (rrtMeasure ℓ) :=
    isProbabilityMeasure_rrtMeasure (by omega)
  let _instPℓ : IsProbabilityMeasure (cutProcessMeasure ℓ) :=
    isProbabilityMeasure_cutProcessMeasure (by omega)
  have hdisjE : Set.PairwiseDisjoint (Finset.univ : Finset (RecursiveTree ℓ))
      (fun t'' ↦ A t'' ×ˢ B t'') := by
    intro t₁ _ t₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun q h1 h2 ↦ hne (Option.some.inj (h1.1.symm.trans h2.1))
  rw [hpre, ← map_measureReal_apply hΦ hE_meas, map_firstCut_and_tail (by omega) (by omega),
    measureReal_biUnion_finset hdisjE (fun t'' _ ↦ (measurableSet_oneCutSpace _).prod (hB t''))]
  have hterm : ∀ t'' : RecursiveTree ℓ,
      ((oneCutMeasure n).prod μtail).real (A t'' ×ˢ B t'') =
        ((n : ℝ) * (harmonic (k - 1) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) - 1))) *
          (cutProcessMeasure ℓ).real ({t''} ×ˢ B t'') := fun t'' ↦ by
    have hp1 : ((oneCutMeasure n).prod μtail).real (A t'' ×ˢ B t'') =
        (oneCutMeasure n).real (A t'') * μtail.real (B t'') := by
      simp only [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    have hp2 : (cutProcessMeasure ℓ).real ({t''} ×ˢ B t'') =
        (rrtMeasure ℓ).real {t''} * μtail.real (B t'') := by
      simp only [cutProcessMeasure_def, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
      rfl
    rw [hp1, hp2, oneCutMeasure_relabeled_root_eq hk2 (by omega) t'',
      rrtMeasure_singleton (by omega) t'']
    have hfac : ((n - k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    exact mul_right_comm _ _ _
  rw [Finset.sum_congr rfl fun t'' _ ↦ hterm t'', ← Finset.mul_sum]
  congr 1
  have hdisjC : Set.PairwiseDisjoint (Finset.univ : Finset (RecursiveTree ℓ))
      (fun t'' : RecursiveTree ℓ ↦ ({t''} : Set (RecursiveTree ℓ)) ×ˢ B t'') := by
    intro t₁ _ t₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun q h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [← measureReal_biUnion_finset hdisjC
    (fun t'' _ ↦ (measurableSet_singleton t'').prod (hB t''))]
  congr 1; ext ⟨t'', ξ⟩; simp [B]

/-! ### 5. Cut-Size Weight $f_n(k)$, Truncation Impossibility, and Largest-Atom Asymptotics -/

/-- Auxiliary cut-size weight $f_n(k) = \frac{H_{k - 1}}{k(k + 1)}\mathbf{1}_{2 \le k < n}
+ \frac{H_{k - 1}}{k}\mathbf{1}_{k = n}$ (`\label{dfn: f}`). -/
noncomputable def cutSizeWeight (n k : ℕ) : ℝ :=
  if 2 ≤ k ∧ k < n then (harmonic (k - 1) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))
  else if k = n then (harmonic (k - 1) : ℝ) / (k : ℝ)
  else 0

/-- Representation $\mathbf{P}(|T_n^{(v_1)}| = k) = f_n(k) \frac{n}{n - 1}$ (`2 ≤ n`,
Section 3.1). -/
theorem oneCutMeasure_cutSubtreeSize_eq_cutSizeWeight {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeSize ω = k} =
      cutSizeWeight n k * (n : ℝ) / ((n : ℝ) - 1) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [oneCutMeasure_cutSubtreeSize_eq hn k, cutSizeWeight]
  split_ifs with hkn hkeq
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · subst k
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_mul_cancel₀ _ hn0]
  · ring

private lemma cutSizeWeight_pos {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    0 < cutSizeWeight n k := by
  have hharm : (0 : ℝ) < (harmonic (k - 1) : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by omega : 1 < k - 1 + 1)))
      (log_add_one_le_harmonic (k - 1))
  rw [cutSizeWeight]
  rcases lt_or_eq_of_le hkn with hlt | rfl
  · rw [ite_eq_left ⟨hk2, hlt⟩]; positivity
  · rw [ite_eq_right (by omega), ite_eq_left rfl]; positivity

private lemma tendsto_natCast_div_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + (-1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / ((n : ℝ) + (-1))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h0
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [← sub_eq_add_neg]; field_simp; ring

/-- Rearranged truncation relation `\eqref{eq: equiv}` for a law `μ` on `ℕ` supported
on `{2, 3, …}`:
for `2 ≤ k ≤ n` with `μ (Set.Iic n) ≠ 0`,
$\mathbf{P}_\mu(\zeta = k \mid \zeta \le n) = \mathbf{P}(|T_n^{(v_1)}| = k)$ iff
$\frac{n}{n - 1} \sum_{i = 2}^n \mu(\{i\}) = \frac{\mu(\{k\})}{f_n(k)}$. -/
theorem cond_eq_cutSubtreeSize_iff_equiv {μ : Measure ℕ} [IsFiniteMeasure μ]
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hpos : μ (Set.Iic n) ≠ 0) :
    (ProbabilityTheory.cond μ (Set.Iic n)).real {k} =
      (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeSize ω = k} ↔
      ((n : ℝ) / ((n : ℝ) - 1)) * (∑ i ∈ Finset.Icc 2 n, μ.real {i}) =
        μ.real {k} / cutSizeWeight n k := by
  have hsub : ({k} : Set ℕ) ⊆ Set.Iic n := fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hkn
  rw [ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete hsub,
    oneCutMeasure_cutSubtreeSize_eq_cutSizeWeight hn k]
  have hiic : μ.real (Set.Iic n) = ∑ i ∈ Finset.Icc 2 n, μ.real {i} := by
    have hset : Set.Iic n = ({0} : Set ℕ) ∪ ({1} ∪ (Finset.Icc 2 n : Set ℕ)) := by
      ext m; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
        Finset.mem_Icc]; omega
    have hd1 : Disjoint ({0} : Set ℕ) ({1} ∪ (Finset.Icc 2 n : Set ℕ)) := by simp
    have hd2 : Disjoint ({1} : Set ℕ) (Finset.Icc 2 n : Set ℕ) := by simp
    have hd_icc : Set.PairwiseDisjoint (Finset.Icc 2 n : Set ℕ) (fun i : ℕ ↦ ({i} : Set ℕ)) :=
      fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij
    rw [hset, measureReal_union hd1 MeasurableSet.of_discrete,
      measureReal_union hd2 MeasurableSet.of_discrete, Measure.real_def, h0, Measure.real_def, h1,
      ENNReal.toReal_zero, zero_add, zero_add,
      ← measureReal_biUnion_finset (μ := μ) hd_icc (fun _ _ ↦ MeasurableSet.of_discrete)]
    congr 1; ext m; simp
  have hS_ne : (∑ i ∈ Finset.Icc 2 n, μ.real {i}) ≠ 0 := by
    rw [← hiic]; exact fun hr ↦ hpos ((measureReal_eq_zero_iff).mp hr)
  have hf_ne : cutSizeWeight n k ≠ 0 := (cutSizeWeight_pos hk2 hkn).ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hiic]
  field_simp
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Any probability measure `μ` on `ℕ` supported on `{2, 3, …}` satisfying `\eqref{eq: equiv}` for
all `2 ≤ k ≤ n` necessarily has point masses `μ.real {k} = harmonicJumpMass k` for all `2 ≤ k`. -/
theorem measureReal_singleton_eq_harmonicJumpMass_of_equiv {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (heq : ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), 2 ≤ k → k ≤ n →
      ((n : ℝ) / ((n : ℝ) - 1)) * (∑ i ∈ Finset.Icc 2 n, μ.real {i}) =
        μ.real {k} / cutSizeWeight n k)
    {k : ℕ} (hk : 2 ≤ k) :
    μ.real {k} = harmonicJumpMass k := by
  let S : ℕ → Set ℕ := fun n ↦ ↑(Finset.range (n + 1))
  have hmono : Monotone S := fun a b hab x hx ↦ by
    simp only [S, Finset.coe_range, Set.mem_Iio] at hx ⊢; omega
  have huniv : (⋃ n, S n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, S, Finset.coe_range, Set.mem_Iio, Set.mem_univ, iff_true]
    exact ⟨x, Nat.lt_succ_self x⟩
  have htend_m : Tendsto (fun n : ℕ ↦ μ (S n)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [huniv, measure_univ] at ht
  have htend_partial : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), μ.real {i})
      atTop (𝓝 1) := by
    have ht_real : Tendsto (fun n : ℕ ↦ μ.real (S n)) atTop (𝓝 1) := by
      change Tendsto (ENNReal.toReal ∘ fun n ↦ μ (S n)) atTop (𝓝 (ENNReal.toReal 1))
      exact (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend_m
    refine ht_real.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have hd : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) (fun i : ℕ ↦ ({i} : Set ℕ)) :=
      fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij
    rw [← measureReal_biUnion_finset (μ := μ) hd (fun _ _ ↦ MeasurableSet.of_discrete)]
    congr 1; ext m; simp [S]
  have hsum_eq : ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.Icc 2 n, μ.real {i}) = ∑ i ∈ Finset.range (n + 1), μ.real {i} := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hsub : Finset.Icc 2 n ⊆ Finset.range (n + 1) := fun i hi ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
    refine Finset.sum_subset hsub fun i hi hni ↦ ?_
    have hi_lt : i < 2 := by
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hni; omega
    interval_cases i <;> simp [Measure.real_def, h0, h1]
  have htend_icc : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 2 n, μ.real {i}) atTop (𝓝 1) :=
    htend_partial.congr' (EventuallyEq.symm hsum_eq)
  have htend_lhs : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) * (∑ i ∈ Finset.Icc 2 n, μ.real {i}))
      atTop (𝓝 1) := by
    simpa using tendsto_natCast_div_sub_one.mul htend_icc
  have hev_const : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) / ((n : ℝ) - 1)) * (∑ i ∈ Finset.Icc 2 n, μ.real {i}) =
        μ.real {k} / harmonicJumpMass k := by
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    rw [heq n (by omega) k hk (by omega), cutSizeWeight, ite_eq_left ⟨hk, by omega⟩,
      harmonicJumpMass_of_two_le hk]
  have hlim : μ.real {k} / harmonicJumpMass k = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hev_const)) htend_lhs
  have hcsw : cutSizeWeight (k + 1) k = harmonicJumpMass k := by
    rw [cutSizeWeight, ite_eq_left ⟨hk, Nat.lt_succ_self k⟩, harmonicJumpMass_of_two_le hk]
  exact (div_eq_one_iff_eq (hcsw ▸ (cutSizeWeight_pos (n := k + 1) hk (by omega)).ne')).mp hlim

/-- Equation `\eqref{eq: equiv}` fails for `harmonicJumpMass` at `k = n` for every `3 ≤ n`. -/
theorem harmonicJumpMass_not_equiv_self {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) / ((n : ℝ) - 1)) * (∑ i ∈ Finset.Icc 2 n, harmonicJumpMass i) ≠
      harmonicJumpMass n / cutSizeWeight n n := by
  have hharm : (0 : ℝ) < (harmonic (n - 1) : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by omega : 1 < n - 1 + 1)))
      (log_add_one_le_harmonic (n - 1))
  have hrhs : harmonicJumpMass n / cutSizeWeight n n = 1 / ((n : ℝ) + 1) := by
    rw [harmonicJumpMass_of_two_le (by omega), cutSizeWeight, ite_eq_right (by omega),
      ite_eq_left rfl]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hh0 : (harmonic (n - 1) : ℝ) ≠ 0 := hharm.ne'
    field_simp
  have h23_sub : ({2, 3} : Finset ℕ) ⊆ Finset.Icc 2 n := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]; rcases hi with rfl | rfl <;> omega
  have hsum_ge : (7 : ℝ) / 24 ≤ ∑ i ∈ Finset.Icc 2 n, harmonicJumpMass i := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg h23_sub
      (fun i _ _ ↦ harmonicJumpMass_nonneg i)
    rw [Finset.sum_pair (by decide), harmonicJumpMass_of_two_le (by decide),
      harmonicJumpMass_of_two_le (by decide)] at hle
    have hval : (harmonic 1 : ℝ) / ((2 : ℝ) * (2 + 1)) +
        (harmonic 2 : ℝ) / ((3 : ℝ) * (3 + 1)) = 7 / 24 := by
      norm_num [harmonic]
    linarith
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrat_ge : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hlhs : (7 : ℝ) / 24 ≤
      ((n : ℝ) / ((n : ℝ) - 1)) * (∑ i ∈ Finset.Icc 2 n, harmonicJumpMass i) := by
    nlinarith
  have hrhs_le : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [hrhs]; linarith

/-- No measure `μ` on `ℕ` satisfies `μ.real {k} / μ.real (Set.Iic n) = P(|T_n^{(v_1)}| = k)` for all
`2 ≤ k ≤ n` (already contradicted by `n = 3` and `n = 4`). -/
theorem no_measure_div_Iic_eq_cutSize :
    ¬ ∃ μ : Measure ℕ, ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), 2 ≤ k → k ≤ n →
      μ.real {k} / μ.real (Set.Iic n) =
        (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeSize ω = k} := by
  rintro ⟨μ, h⟩
  have h32 := h 3 (by decide) 2 (by decide) (by decide)
  have h33 := h 3 (by decide) 3 (by decide) (by decide)
  have h42 := h 4 (by decide) 2 (by decide) (by decide)
  have h43 := h 4 (by decide) 3 (by decide) (by decide)
  rw [oneCutMeasure_cutSubtreeSize_eq (by decide) 2, ite_eq_left (by decide)] at h32 h42
  rw [oneCutMeasure_cutSubtreeSize_eq (by decide) 3, ite_eq_right (by decide),
    ite_eq_left rfl] at h33
  rw [oneCutMeasure_cutSubtreeSize_eq (by decide) 3, ite_eq_left (by decide)] at h43
  norm_num [harmonic] at h32 h33 h42 h43
  have hS4_ne : μ.real (Set.Iic 4) ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at h42; norm_num at h42
  have hp2 : μ.real {2} = 2 / 9 * μ.real (Set.Iic 4) := (div_eq_iff hS4_ne).mp h42
  have hp3_4 : μ.real {3} = 1 / 6 * μ.real (Set.Iic 4) := (div_eq_iff hS4_ne).mp h43
  have hp2_ne : μ.real {2} ≠ 0 := by rw [hp2]; exact mul_ne_zero (by norm_num) hS4_ne
  have hS3_ne : μ.real (Set.Iic 3) ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at h32; norm_num at h32
  have hp2_3 : μ.real {2} = 1 / 4 * μ.real (Set.Iic 3) := (div_eq_iff hS3_ne).mp h32
  have hp3_3 : μ.real {3} = 3 / 4 * μ.real (Set.Iic 3) := (div_eq_iff hS3_ne).mp h33
  apply hp2_ne
  linarith

/-- Non-existence of any probability measure `μ` on `ℕ` whose conditional laws given `{· ≤ n}` match
the cut-size laws of $|T_n^{(v_1)}|$ for all `2 ≤ k ≤ n` (`\eqref{eq: contradiction}`). -/
theorem no_pmf_cond_eq_cutSize :
    ¬ ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), 2 ≤ k → k ≤ n →
        (ProbabilityTheory.cond μ (Set.Iic n)).real {k} =
          (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeSize ω = k} := by
  rintro ⟨μ, hprob, h⟩
  let _inst : IsProbabilityMeasure μ := hprob
  have hdiv : ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), 2 ≤ k → k ≤ n →
      μ.real {k} / μ.real (Set.Iic n) =
        (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeSize ω = k} := by
    intro n hn k hk2 hkn
    have hsub : ({k} : Set ℕ) ⊆ Set.Iic n := fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]; exact hkn
    rw [← ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete hsub]
    exact h n hn k hk2 hkn
  have h22 := hdiv 2 (by decide) 2 (by decide) (by decide)
  rw [oneCutMeasure_cutSubtreeSize_eq (by decide) 2, ite_eq_right (by decide),
    ite_eq_left rfl] at h22
  norm_num [harmonic] at h22
  have hS2_ne : μ.real (Set.Iic 2) ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at h22; norm_num at h22
  have hp2_eq : μ.real {2} = μ.real (Set.Iic 2) := (div_eq_one_iff_eq hS2_ne).mp h22
  have hiic2 : μ.real (Set.Iic 2) = μ.real {0} + μ.real {1} + μ.real {2} := by
    have hset : Set.Iic 2 = ({0} : Set ℕ) ∪ ({1} ∪ {2}) := by ext m; simp; omega
    rw [hset, measureReal_union (by simp) MeasurableSet.of_discrete,
      measureReal_union (by simp) MeasurableSet.of_discrete, add_assoc]
  have h0_nn : 0 ≤ μ.real {0} := measureReal_nonneg
  have h1_nn : 0 ≤ μ.real {1} := measureReal_nonneg
  have h0 : μ {0} = 0 := (measureReal_eq_zero_iff).mp (by linarith)
  have h1 : μ {1} = 0 := (measureReal_eq_zero_iff).mp (by linarith)
  have hpos_iic : ∀ (n : ℕ), 2 ≤ n → μ (Set.Iic n) ≠ 0 := fun n hn h0n ↦
    hS2_ne ((measureReal_eq_zero_iff).mpr
      (measure_mono_null (Set.Iic_subset_Iic.mpr hn) h0n))
  have hequiv : ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), 2 ≤ k → k ≤ n →
      ((n : ℝ) / ((n : ℝ) - 1)) * (∑ i ∈ Finset.Icc 2 n, μ.real {i}) =
        μ.real {k} / cutSizeWeight n k :=
    fun n hn k hk2 hkn ↦
      (cond_eq_cutSubtreeSize_iff_equiv h0 h1 hn hk2 hkn (hpos_iic n hn)).mp (h n hn k hk2 hkn)
  have hmass : ∀ (k : ℕ), 2 ≤ k → μ.real {k} = harmonicJumpMass k :=
    fun k hk ↦ measureReal_singleton_eq_harmonicJumpMass_of_equiv h0 h1 hequiv hk
  have h3 := hequiv 3 (by decide) 3 (by decide) (by decide)
  have hsum3 : (∑ i ∈ Finset.Icc 2 3, μ.real {i}) = ∑ i ∈ Finset.Icc 2 3, harmonicJumpMass i :=
    Finset.sum_congr rfl fun i hi ↦ hmass i (Finset.mem_Icc.mp hi).1
  rw [hsum3, hmass 3 (by decide)] at h3
  exact harmonicJumpMass_not_equiv_self (n := 3) (by decide) h3

/-- At the largest atom `k = n` (`2 ≤ n`), $\mathbf{P}(|T_n^{(v_1)}| = n)$ exceeds
$\frac{n}{n - 1} \mathbf{P}(\zeta = n)$ by the factor `n + 1` (Remark 3.3, `\label{rmk: atom}`). -/
theorem oneCutMeasure_cutSubtreeSize_self_eq_mul_harmonicJumpMass {n : ℕ} (hn : 2 ≤ n) :
    (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeSize ω = n} =
      ((n : ℝ) + 1) * (((n : ℝ) / ((n : ℝ) - 1)) * harmonicJumpMass n) := by
  rw [oneCutMeasure_cutSubtreeSize_eq hn n, ite_eq_right (by omega), ite_eq_left rfl,
    harmonicJumpMass_of_two_le hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp

/-- Asymptotic equivalence of the instant-erasure probability (`\label{rmk: atom}`):
$\mathbf{P}(|T_n^{(v_1)}| = n) = \frac{H_{n - 1}}{n - 1} \sim \frac{\ln n}{n}$ as $n \to \infty$. -/
theorem isEquivalent_oneCutMeasure_cutSubtreeSize_self :
    (fun n : ℕ ↦ (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeSize ω = n}) ~[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have htend_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have htend_up : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop htend_log
      simpa using tendsto_const_nhds.add h0
    have htend_harm : Tendsto (fun n : ℕ ↦ (harmonic (n - 1) : ℝ) / Real.log (n : ℝ))
        atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_up ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        have hlow := log_add_one_le_harmonic (n - 1)
        rw [show ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel (by omega)]
          at hlow
        exact (le_div_iff₀ hlog_pos).mpr (by linarith)
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        have hup := harmonic_le_one_add_log (n - 1)
        have hlog_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le n 1))
        rw [div_le_iff₀ hlog_pos]
        have hdiv : 1 / Real.log (n : ℝ) * Real.log (n : ℝ) = 1 :=
          one_div_mul_cancel hlog_pos.ne'
        linarith
    have hprod : Tendsto (fun n : ℕ ↦
        ((harmonic (n - 1) : ℝ) / Real.log (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1))) atTop (𝓝 1) := by
      simpa using htend_harm.mul tendsto_natCast_div_sub_one
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [Pi.div_apply]
    rw [oneCutMeasure_cutSubtreeSize_eq hn n, ite_eq_right (by omega), ite_eq_left rfl]
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_ne_zero (Real.log_pos (by exact_mod_cast hn)).ne' (Nat.cast_ne_zero.mpr (by omega))

end Papers.arxiv_2408_05168
