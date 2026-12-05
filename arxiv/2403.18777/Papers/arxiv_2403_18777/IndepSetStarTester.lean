module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.PropertyTesting.DenseGraph.Canonical
public import Papers.arxiv_2403_18777.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Uniform
import Papers.arxiv_2403_18777.HypergeometricMedian
import Papers.arxiv_2403_18777.SatCorollaries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Adaptive Independent-Set-Star Tester and Completeness

This module defines the non-adaptive `(r.choose 2 + r * s)`-query independent-set-star tester
from Section 4.5 (`main.tex:1080-1088`) of Eric Blais and Cameron Seth, *New Graph and Hypergraph
Container Lemmas with Applications in Property Testing* (`arXiv:2403.18777`), proves its worst-case
query bound, exact product-uniformity acceptance formula, and completeness `≥ 1/4` via
`powersetCard_inter_median_ge_half`, and provides the exact `n.choose 2`-query small-`n` tester and
combinatorial/analytic helpers for the soundness analysis in `IndepSetQueryTesting.lean`.

## Main definitions

* `Papers.arxiv_2403_18777.queryCross`: non-adaptive `r * s`-query cross-adjacency oracle.
* `Papers.arxiv_2403_18777.HasSampleIndepSetStar`: sample-pair acceptance predicate.
* `Papers.arxiv_2403_18777.indepSetStarTester`: the non-adaptive `(r.choose 2 + r * s)`-query
  tester on `Fin n`.
* `Papers.arxiv_2403_18777.exactIndepSetTester`: deterministic `n.choose 2`-query exact tester.

## Main results

* `Papers.arxiv_2403_18777.isQueryBounded_indepSetStarTester`: worst-case query bound
  `r.choose 2 + r * s`.
* `Papers.arxiv_2403_18777.acceptProb_indepSetStarTester`: exact acceptance probability over
  uniform pairs `(R, S) ∈ univ.powersetCard r ×ˢ univ.powersetCard s`.
* `Papers.arxiv_2403_18777.indepSetStarTester_completeness`: completeness `≥ 1/4`.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024, Section 4.5.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset SimpleGraph Cslib Cslib.Probability Cslib.DenseGraphTesting

/-! ### 1. Cross-Query Oracle Subroutine and Independent-Set-Star Tester -/

section TesterDefs

/-- Query all `r * s` cross pairs `(u i, v j)` non-adaptively by iterating `queryRow`. -/
def queryCross {n : ℕ} :
    (r : ℕ) → (Fin r → Fin n) → (s : ℕ) → (Fin s → Fin n) →
      ProbOracleComp (pairSpec (Fin n)) (Fin r → Fin s → Bool)
  | 0, _, _, _ => pure Fin.elim0
  | r + 1, u, s, v => do
    let row ← queryRow (u 0) s v
    let rest ← queryCross r (fun i => u i.succ) s v
    pure (Fin.cons row rest)

theorem isQueryBounded_queryCross {n : ℕ} (r : ℕ) (u : Fin r → Fin n)
    (s : ℕ) (v : Fin s → Fin n) :
    ProbOracleComp.IsQueryBounded (queryCross r u s v) (r * s) := by
  induction r with
  | zero =>
      rw [queryCross, Nat.zero_mul]
      exact .pure _ _
  | succ r ih =>
      rw [queryCross]
      refine ((isQueryBounded_queryRow (u 0) s v).bind fun row =>
        (ih (fun i => u i.succ)).bind (m := 0) fun rest => .pure _ 0).mono ?_
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem evalWith_queryCross {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (u : Fin r → Fin n) (s : ℕ) (v : Fin s → Fin n) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (adjOracle G))
      (queryCross r u s v) = PMF.pure (fun i j => decide (G.Adj (u i) (v j))) := by
  induction r with
  | zero =>
      rw [queryCross, OracleComp.evalWith_pure]
      exact congrArg PMF.pure (funext fun i => i.elim0)
  | succ r ih =>
      rw [queryCross, OracleComp.evalWith_bind, evalWith_queryRow, PMF.pure_bind,
        OracleComp.evalWith_bind, ih, PMF.pure_bind, OracleComp.evalWith_pure]
      refine congrArg PMF.pure (funext fun i => Fin.cases ?_ (fun _ => rfl) i)
      funext j
      exact decide_eq_decide.mpr (G.adj_comm (v j) (u 0))

/-- The decision predicate of `indepSetStarTester` on vertex subsets `(R, S)` of `Fin n`:
there exist `I ⊆ R` independent in `G` of size `kR` and `J ⊆ S` of size `kS` with no edges
between `I` and `J`. -/
def HasSampleIndepSetStar {n : ℕ} (G : SimpleGraph (Fin n)) (kR kS : ℕ)
    (R S : Finset (Fin n)) : Prop :=
  ∃ (I J : Finset (Fin n)), I ⊆ R ∧ J ⊆ S ∧ G.IsIndepSet (I : Set (Fin n)) ∧
    #I = kR ∧ #J = kS ∧ ∀ u ∈ I, ∀ v ∈ J, ¬ G.Adj u v

theorem hasSampleIndepSetStar_iff {n : ℕ} {G : SimpleGraph (Fin n)} {kR kS : ℕ}
    {R S : Finset (Fin n)} :
    HasSampleIndepSetStar G kR kS R S ↔
      ∃ (I J : Finset (Fin n)), I ⊆ R ∧ J ⊆ S ∧ G.IsIndepSet (I : Set (Fin n)) ∧
        #I = kR ∧ #J = kS ∧ ∀ u ∈ I, ∀ v ∈ J, ¬ G.Adj u v :=
  Iff.rfl

/-- The non-adaptive independent-set-star tester (`main.tex:1080-1085`): draws two independent
uniform permutations `σ, τ` of `Fin n` (giving uniform `r`- and `s`-vertex subsets `R, S`),
queries all `r.choose 2` pairs in `R` and all `r * s` pairs in `R × S`, and accepts iff `R`
contains an independent set of size `kR` with no edges to some `kS`-subset of `S`. -/
noncomputable def indepSetStarTester (n r s : ℕ) (hr : r ≤ n) (hs : s ≤ n) (kR kS : ℕ) :
    Tester n := by
  classical
  exact do
    let σ ← ProbOracleComp.sample (ProbComp.uniform (Equiv.Perm (Fin n)))
    let τ ← ProbOracleComp.sample (ProbComp.uniform (Equiv.Perm (Fin n)))
    let K ← queryInduced r fun i => σ (Fin.castLE hr i)
    let M ← queryCross r (fun i => σ (Fin.castLE hr i)) s (fun j => τ (Fin.castLE hs j))
    pure (decide (∃ (I : Finset (Fin r)) (J : Finset (Fin s)),
      K.IsIndepSet (I : Set (Fin r)) ∧ #I = kR ∧ #J = kS ∧
      ∀ i ∈ I, ∀ j ∈ J, M i j = false))

theorem isQueryBounded_indepSetStarTester (n r s : ℕ) (hr : r ≤ n) (hs : s ≤ n) (kR kS : ℕ) :
    ProbOracleComp.IsQueryBounded (indepSetStarTester n r s hr hs kR kS) (r.choose 2 + r * s) := by
  classical
  unfold indepSetStarTester
  refine ((ProbOracleComp.IsQueryBounded.sample (spec := pairSpec (Fin n))
    (ProbComp.uniform (Equiv.Perm (Fin n)))).bind fun σ =>
      (ProbOracleComp.IsQueryBounded.sample (spec := pairSpec (Fin n))
        (ProbComp.uniform (Equiv.Perm (Fin n)))).bind fun τ =>
        (isQueryBounded_queryInduced r fun i => σ (Fin.castLE hr i)).bind fun K =>
          (isQueryBounded_queryCross r (fun i => σ (Fin.castLE hr i)) s
            (fun j => τ (Fin.castLE hs j))).bind (m := 0) fun M => .pure _ 0).mono ?_
  omega

/-- The labelled induced/cross query predicate on `(σ, τ)` is equivalent to
`HasSampleIndepSetStar G kR kS (permPrefixSet hr σ) (permPrefixSet hs τ)`. -/
private lemma testerPred_iff_hasSampleIndepSetStar {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (kR kS : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    (∃ (I : Finset (Fin r)) (J : Finset (Fin s)),
      (G.comap fun i => σ (Fin.castLE hr i)).IsIndepSet (I : Set (Fin r)) ∧ #I = kR ∧ #J = kS ∧
      ∀ i ∈ I, ∀ j ∈ J, decide (G.Adj (σ (Fin.castLE hr i)) (τ (Fin.castLE hs j))) = false) ↔
      HasSampleIndepSetStar G kR kS (permPrefixSet hr σ) (permPrefixSet hs τ) := by
  let fR : Fin r → Fin n := fun i => σ (Fin.castLE hr i)
  let fS : Fin s → Fin n := fun j => τ (Fin.castLE hs j)
  have hfR : Function.Injective fR := σ.injective.comp (Fin.castLE_injective hr)
  have hfS : Function.Injective fS := τ.injective.comp (Fin.castLE_injective hs)
  rw [hasSampleIndepSetStar_iff]
  constructor
  · rintro ⟨I, J, hIind, hIc, hJc, hno⟩
    refine ⟨I.image fR, J.image fS, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rw [mem_permPrefixSet_iff]
      simp [fR]
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      rw [mem_permPrefixSet_iff]
      simp [fS]
    · intro u hu v hv huv hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨i₂, hi₂, rfl⟩
      have hne : i₁ ≠ i₂ := fun h => huv (congrArg fR h)
      exact hIind (Finset.mem_coe.mpr hi₁) (Finset.mem_coe.mpr hi₂) hne hadj
    · rw [Finset.card_image_of_injective I hfR, hIc]
    · rw [Finset.card_image_of_injective J hfS, hJc]
    · intro u hu v hv
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      exact of_decide_eq_false (hno i hi j hj)
  · rintro ⟨I, J, hIR, hJS, hIind, hIc, hJc, hno⟩
    let I' : Finset (Fin r) := Finset.univ.filter fun i => fR i ∈ I
    let J' : Finset (Fin s) := Finset.univ.filter fun j => fS j ∈ J
    have hI'img : I'.image fR = I := by
      ext u
      simp only [I', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hu
        have hlt := (mem_permPrefixSet_iff hr σ u).mp (hIR hu)
        have heq : fR ⟨(σ.symm u).val, hlt⟩ = u := by
          dsimp only [fR]
          rw [show Fin.castLE hr ⟨(σ.symm u).val, hlt⟩ = σ.symm u by ext; rfl, σ.apply_symm_apply]
        exact ⟨⟨(σ.symm u).val, hlt⟩, heq.symm ▸ hu, heq⟩
    have hJ'img : J'.image fS = J := by
      ext v
      simp only [J', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hv
        have hlt := (mem_permPrefixSet_iff hs τ v).mp (hJS hv)
        have heq : fS ⟨(τ.symm v).val, hlt⟩ = v := by
          dsimp only [fS]
          rw [show Fin.castLE hs ⟨(τ.symm v).val, hlt⟩ = τ.symm v by ext; rfl, τ.apply_symm_apply]
        exact ⟨⟨(τ.symm v).val, hlt⟩, heq.symm ▸ hv, heq⟩
    refine ⟨I', J', ?_, ?_, ?_, ?_⟩
    · intro i₁ hi₁ i₂ hi₂ hne hadj
      have h1 : fR i₁ ∈ I := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
      have h2 : fR i₂ ∈ I := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
      exact hIind h1 h2 (fun h => hne (hfR h)) hadj
    · rw [← Finset.card_image_of_injective I' hfR, hI'img, hIc]
    · rw [← Finset.card_image_of_injective J' hfS, hJ'img, hJc]
    · intro i hi j hj
      have hiI : fR i ∈ I := (Finset.mem_filter.mp hi).2
      have hjJ : fS j ∈ J := (Finset.mem_filter.mp hj).2
      exact decide_eq_false (hno (fR i) hiI (fS j) hjJ)

/-- Exact uniform-pair pushforward for two independent uniform permutations of `Fin n`. -/
private lemma uniformPerm_prod_image_prob (n r s : ℕ) (hr : r ≤ n) (hs : s ≤ n)
    (P : Finset (Fin n) → Finset (Fin n) →
      Prop) [DecidablePred fun p : Finset (Fin n) × Finset (Fin n) => P p.1 p.2] :
    ((Cslib.Probability.PMF.uniformOfFintype
        (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).toOuterMeasure
      {p | P (permPrefixSet hr p.1) (permPrefixSet hs p.2)}).toReal =
      (#(((Finset.univ.powersetCard r) ×ˢ (Finset.univ.powersetCard s)).filter
          fun q => P q.1 q.2) : ℝ) /
        ((n.choose r : ℝ) * (n.choose s : ℝ)) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let A : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun p => p ∈ {p | P (permPrefixSet hr p.1) (permPrefixSet hs p.2)}
  let B : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((Finset.univ.powersetCard r) ×ˢ (Finset.univ.powersetCard s)).filter fun q => P q.1 q.2
  let f : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Finset (Fin n) × Finset (Fin n) :=
    fun p => (permPrefixSet hr p.1, permPrefixSet hs p.2)
  have hmaps : Set.MapsTo f (A : Set _) (B : Set _) := by
    intro p hp
    simp only [A, B, f, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq,
      true_and, Finset.mem_product] at hp ⊢
    exact ⟨⟨permPrefixSet_mem_powersetCard hr p.1, permPrefixSet_mem_powersetCard hs p.2⟩, hp⟩
  have hfiber : ∀ q ∈ B,
      #(A.filter fun p => f p = q) =
        (r.factorial * (n - r).factorial) * (s.factorial * (n - s).factorial) := by
    rintro ⟨R, S⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hqProd, hPq⟩
    rcases Finset.mem_product.mp hqProd with ⟨hq1, hq2⟩
    have hq1c : #R = r := (Finset.mem_powersetCard.mp hq1).2
    have hq2c : #S = s := (Finset.mem_powersetCard.mp hq2).2
    have hfeq : A.filter (fun p => f p = (R, S)) =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPrefixSet hr σ = R) ×ˢ
        (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => permPrefixSet hs τ = S) := by
      ext ⟨σ, τ⟩
      simp only [A, f, Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and,
        Finset.mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ h2 ▸ hPq, h1, h2⟩
    rw [hfeq, Finset.card_product, card_perm_prefixSet_eq hr hq1c, card_perm_prefixSet_eq hs hq2c]
  have hcount : #A =
    #B * ((r.factorial * (n - r).factorial) * (s.factorial * (n - s).factorial)) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul]
  have hcard_perm : Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) =
      n.factorial * n.factorial := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  have hch_r : n.choose r * (r.factorial * (n - r).factorial) = n.factorial := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hr
  have hch_s : n.choose s * (s.factorial * (n - s).factorial) = n.factorial := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hs
  change (#A : ℝ) / (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℝ) =
    (#B : ℝ) / ((n.choose r : ℝ) * (n.choose s : ℝ))
  rw [hcount, hcard_perm]
  have hch_r_r : (n.choose r : ℝ) * ((r.factorial * (n - r).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hch_r
  have hch_s_r : (n.choose s : ℝ) * ((s.factorial * (n - s).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hch_s
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) * (n.choose s : ℝ) := by
    have : 0 < n.choose r := Nat.choose_pos hr
    have : 0 < n.choose s := Nat.choose_pos hs
    positivity
  have hfac_ne : (n.factorial : ℝ) * (n.factorial : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  push_cast
  rw [div_eq_div_iff hfac_ne hch_pos.ne']
  have hprod_fac : (n.factorial : ℝ) * (n.factorial : ℝ) =
      ((n.choose r : ℝ) * ((r.factorial * (n - r).factorial : ℕ) : ℝ)) *
      ((n.choose s : ℝ) * ((s.factorial * (n - s).factorial : ℕ) : ℝ)) := by
    rw [hch_r_r, hch_s_r]
  rw [hprod_fac]
  push_cast
  ring

/-- Acceptance probability of `indepSetStarTester` equals the fraction of pairs
`(R, S) ∈ univ.powersetCard r ×ˢ univ.powersetCard s` satisfying `HasSampleIndepSetStar`. -/
theorem acceptProb_indepSetStarTester (n r s : ℕ) (hr : r ≤ n) (hs : s ≤ n) (kR kS : ℕ)
    (G : SimpleGraph (Fin n))
    [DecidablePred fun q : Finset (Fin n) × Finset (Fin n) =>
      HasSampleIndepSetStar G kR kS q.1 q.2] :
    acceptProb (indepSetStarTester n r s hr hs kR kS) G =
      (#(((Finset.univ.powersetCard r) ×ˢ (Finset.univ.powersetCard s)).filter
          fun q => HasSampleIndepSetStar G kR kS q.1 q.2) : ℝ) /
        ((n.choose r : ℝ) * (n.choose s : ℝ)) := by
  classical
  rw [acceptProb_eq, indepSetStarTester, OracleComp.evalWith_bind,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_uniform]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (adjOracle G))
        (do
          let τ ← ProbOracleComp.sample (ProbComp.uniform (Equiv.Perm (Fin n)))
          let K ← queryInduced r fun i => σ (Fin.castLE hr i)
          let M ← queryCross r (fun i => σ (Fin.castLE hr i)) s (fun j => τ (Fin.castLE hs j))
          pure (decide (∃ (I : Finset (Fin r)) (J : Finset (Fin s)),
            K.IsIndepSet (I : Set (Fin r)) ∧ #I = kR ∧ #J = kS ∧
            ∀ i ∈ I, ∀ j ∈ J, M i j = false))) =
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun τ =>
        decide (HasSampleIndepSetStar G kR kS (permPrefixSet hr σ) (permPrefixSet hs τ)) := by
    intro σ
    rw [OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
      ProbComp.eval_uniform]
    change ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun τ => _) =
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun τ => PMF.pure _
    congr 1 with τ : 1
    rw [OracleComp.evalWith_bind, evalWith_queryInduced, PMF.pure_bind,
      OracleComp.evalWith_bind, evalWith_queryCross, PMF.pure_bind, OracleComp.evalWith_pure]
    congr 1
    simp only [decide_eq_decide]
    exact testerPred_iff_hasSampleIndepSetStar hr hs G kR kS σ τ
  simp_rw [hinner]
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_map, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  have hpre : (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      decide (HasSampleIndepSetStar G kR kS (permPrefixSet hr p.1) (permPrefixSet hs p.2))) ⁻¹'
        {true} =
      {p | HasSampleIndepSetStar G kR kS (permPrefixSet hr p.1) (permPrefixSet hs p.2)} := by
    ext p; simp
  rw [hpre]
  convert uniformPerm_prod_image_prob n r s hr hs (HasSampleIndepSetStar G kR kS)

/-- Exact deterministic `n.choose 2`-query tester for `HasRhoIndepSet ρ` (used when
`n ≤ r_target`). -/
noncomputable def exactIndepSetTester (n : ℕ) (ρ : ℝ) : Tester n := by
  classical
  exact do
    let K ← queryInduced n id
    pure (decide (HasRhoIndepSet ρ K))

theorem isQueryBounded_exactIndepSetTester (n : ℕ) (ρ : ℝ) :
    ProbOracleComp.IsQueryBounded (exactIndepSetTester n ρ) (n.choose 2) := by
  classical
  unfold exactIndepSetTester
  exact ((isQueryBounded_queryInduced n id).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

theorem acceptProb_exactIndepSetTester_of_pos (n : ℕ) (ρ : ℝ) {G : SimpleGraph (Fin n)}
    (hG : HasRhoIndepSet ρ G) :
    acceptProb (exactIndepSetTester n ρ) G = 1 := by
  classical
  rw [acceptProb_eq, exactIndepSetTester, OracleComp.evalWith_bind, evalWith_queryInduced,
    PMF.pure_bind, OracleComp.evalWith_pure]
  have hcomap : G.comap id = G := by ext u v; rfl
  rw [hcomap]
  simp [hG]

theorem acceptProb_exactIndepSetTester_of_neg (n : ℕ) (ρ : ℝ) {G : SimpleGraph (Fin n)}
    (hG : ¬ HasRhoIndepSet ρ G) :
    acceptProb (exactIndepSetTester n ρ) G = 0 := by
  classical
  rw [acceptProb_eq, exactIndepSetTester, OracleComp.evalWith_bind, evalWith_queryInduced,
    PMF.pure_bind, OracleComp.evalWith_pure]
  have hcomap : G.comap id = G := by ext u v; rfl
  rw [hcomap]
  simp [hG]

end TesterDefs

/-! ### 2. Completeness of `indepSetStarTester` (`main.tex:1087-1088`) -/

section Completeness

/-- **Completeness (`main.tex:1087-1088`)**: if `G` satisfies `HasRhoIndepSet ρ` (`n ≥ 1`) and
`kR = ⌊ρ' r⌋`, `kS = ⌊ρ' s⌋` with `ρ' = ⌈ρ n⌉ / n`, then `indepSetStarTester` accepts `G` with
probability at least `1 / 4`. -/
theorem indepSetStarTester_completeness {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ n) (hn : 0 < n)
    {ρ : ℝ} {G : SimpleGraph (Fin n)} (hG : HasRhoIndepSet ρ G) :
    let ρ' : ℝ := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
    (1 / 4 : ℝ) ≤
      acceptProb (indepSetStarTester n r s hr hs (Nat.floor (ρ' * (r : ℝ)))
        (Nat.floor (ρ' * (s : ℝ)))) G := by
  classical
  intro ρ'
  rw [acceptProb_indepSetStarTester]
  rcases hasRhoIndepSet_iff.mp hG with ⟨Istar, hIstar, hIstar_card⟩
  rw [Fintype.card_fin] at hIstar_card
  have hM_le : Nat.ceil (ρ * (n : ℝ)) ≤ #Istar := Nat.ceil_le.mpr hIstar_card
  set kR := Nat.floor (ρ' * (r : ℝ))
  set kS := Nat.floor (ρ' * (s : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkR_le : kR ≤ Nat.floor (((r : ℝ) * (#Istar : ℝ)) / (n : ℝ)) := by
    refine Nat.floor_mono ?_
    dsimp only [ρ']
    have hMr : (Nat.ceil (ρ * (n : ℝ)) : ℝ) ≤ (#Istar : ℝ) := by exact_mod_cast hM_le
    rw [div_mul_eq_mul_div, mul_comm (Nat.ceil (ρ * (n : ℝ)) : ℝ) (r : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMr (Nat.cast_nonneg r)) hn_pos.le
  have hkS_le : kS ≤ Nat.floor (((s : ℝ) * (#Istar : ℝ)) / (n : ℝ)) := by
    refine Nat.floor_mono ?_
    dsimp only [ρ']
    have hMr : (Nat.ceil (ρ * (n : ℝ)) : ℝ) ≤ (#Istar : ℝ) := by exact_mod_cast hM_le
    rw [div_mul_eq_mul_div, mul_comm (Nat.ceil (ρ * (n : ℝ)) : ℝ) (s : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMr (Nat.cast_nonneg s)) hn_pos.le
  let goodR := ((Finset.univ : Finset (Fin n)).powersetCard r).filter fun R =>
    Nat.floor (((r : ℝ) * (#Istar : ℝ)) / (n : ℝ)) ≤ #(R ∩ Istar)
  let goodS := ((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S =>
    Nat.floor (((s : ℝ) * (#Istar : ℝ)) / (n : ℝ)) ≤ #(S ∩ Istar)
  have hsub : goodR ×ˢ goodS ⊆
      ((Finset.univ.powersetCard r) ×ˢ (Finset.univ.powersetCard s)).filter
        fun q => HasSampleIndepSetStar G kR kS q.1 q.2 := by
    intro ⟨R, S⟩ hRS
    rcases Finset.mem_product.mp hRS with ⟨hR, hS⟩
    rcases Finset.mem_filter.mp hR with ⟨hRpow, hRcnt⟩
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hScnt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hRpow, hSpow⟩, ?_⟩
    obtain ⟨I, hIsub, hIc⟩ := Finset.exists_subset_card_eq (hkR_le.trans hRcnt)
    obtain ⟨J, hJsub, hJc⟩ := Finset.exists_subset_card_eq (hkS_le.trans hScnt)
    rw [hasSampleIndepSetStar_iff]
    refine ⟨I, J, hIsub.trans Finset.inter_subset_left, hJsub.trans Finset.inter_subset_left,
      ?_, hIc, hJc, ?_⟩
    · intro u hu v hv huv hadj
      exact hIstar (hIsub hu |> Finset.mem_inter.mp |>.2) (hIsub hv |> Finset.mem_inter.mp |>.2)
        huv hadj
    · intro u hu v hv hadj
      exact hIstar (hIsub hu |> Finset.mem_inter.mp |>.2) (hJsub hv |> Finset.mem_inter.mp |>.2)
        hadj.ne hadj
  have hmedR : (1 / 2 : ℝ) ≤ (#goodR : ℝ) / (n.choose r : ℝ) := by
    have h := powersetCard_inter_median_ge_half (Finset.univ : Finset (Fin n)) Istar
      (Finset.subset_univ Istar) (by simpa using hr) (by simpa using hn)
    simpa [goodR] using h
  have hmedS : (1 / 2 : ℝ) ≤ (#goodS : ℝ) / (n.choose s : ℝ) := by
    have h := powersetCard_inter_median_ge_half (Finset.univ : Finset (Fin n)) Istar
      (Finset.subset_univ Istar) (by simpa using hs) (by simpa using hn)
    simpa [goodS] using h
  have hprod_le : (#goodR : ℝ) * (#goodS : ℝ) ≤
      (#(((Finset.univ.powersetCard r) ×ˢ (Finset.univ.powersetCard s)).filter
        fun q => HasSampleIndepSetStar G kR kS q.1 q.2) : ℝ) := by
    have hcard : #(goodR ×ˢ goodS) ≤ _ := Finset.card_le_card hsub
    rw [Finset.card_product] at hcard
    exact_mod_cast hcard
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) * (n.choose s : ℝ) := by
    have : 0 < n.choose r := Nat.choose_pos hr
    have : 0 < n.choose s := Nat.choose_pos hs
    positivity
  calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
    _ ≤ ((#goodR : ℝ) / (n.choose r : ℝ)) * ((#goodS : ℝ) / (n.choose s : ℝ)) :=
        mul_le_mul hmedR hmedS (by norm_num) (by positivity)
    _ = ((#goodR : ℝ) * (#goodS : ℝ)) / ((n.choose r : ℝ) * (n.choose s : ℝ)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hprod_le hch_pos.le

end Completeness

/-! ### 3. Combinatorial & Analytic Helpers for Soundness -/

section SoundnessHelpers

/-- Exact binomial identity `n.choose k * (n - k).choose (r - k) = n.choose r * r.choose k`. -/
theorem choose_mul_choose_sub {n r k : ℕ} (hkr : k ≤ r) (hrn : r ≤ n) :
    n.choose k * (n - k).choose (r - k) = n.choose r * r.choose k := by
  have hpos : 0 < k.factorial * (r - k).factorial * (n - r).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hsub : (n - k) - (r - k) = n - r := by omega
  have h1 : (n - k).choose (r - k) * (r - k).factorial * (n - r).factorial = (n - k).factorial := by
    rw [← hsub]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (hkr.trans hrn)
  have h3 : r.choose k * k.factorial * (r - k).factorial = r.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkr
  have h4 : n.choose r * r.factorial * (n - r).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hrn
  calc n.choose k * (n - k).choose (r - k) *
        (k.factorial * (r - k).factorial * (n - r).factorial)
      = n.choose k * k.factorial *
          ((n - k).choose (r - k) * (r - k).factorial * (n - r).factorial) := by ring
    _ = n.choose k * k.factorial * (n - k).factorial := by rw [h1]
    _ = n.factorial := h2
    _ = n.choose r * r.factorial * (n - r).factorial := h4.symm
    _ = n.choose r * (r.choose k * k.factorial * (r - k).factorial) * (n - r).factorial := by
        rw [h3]
    _ = n.choose r * r.choose k * (k.factorial * (r - k).factorial * (n - r).factorial) := by ring

/-- Standard upper bound `r.choose k ≤ r ^ k` for all `r, k : ℕ`. -/
theorem choose_le_pow_self (r k : ℕ) : (r.choose k : ℝ) ≤ (r : ℝ) ^ k := by
  have hnat : r.choose k ≤ r ^ k := by
    calc r.choose k ≤ r.descFactorial k := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          exact Nat.div_le_self _ _
      _ ≤ r ^ k := Nat.descFactorial_le_pow r k
  exact_mod_cast hnat

/-- For `0 ≤ k ≤ K ≤ N` with `k < N`, removing `k` marked elements from a population of size `N`
does not increase the marked density: `(K - k) / (N - k) ≤ K / N`. -/
theorem sub_div_sub_le_div {N K k : ℕ} (hkK : k ≤ K) (hKN : K ≤ N) (hkN : k < N) :
    ((K - k : ℕ) : ℝ) / ((N - k : ℕ) : ℝ) ≤ (K : ℝ) / (N : ℝ) := by
  have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - k by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [div_le_div_iff₀ hNk_pos hN_pos]
  have hnat : (K - k) * N ≤ K * (N - k) := by
    have h1 : (K - k) * N + k * N = K * N := by rw [← Nat.add_mul, Nat.sub_add_cancel hkK]
    have h2 : K * (N - k) + K * k = K * N := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h3 : K * k ≤ k * N := by rw [mul_comm K k]; exact Nat.mul_le_mul_left k hKN
    omega
  exact_mod_cast hnat

/-- For any `F ⊆ Finset.univ` of size `k ≤ r ≤ n`, the map `R ↦ R \ F` bijects
`{R ∈ univ.powersetCard r | F ⊆ R}` onto `(univ \ F).powersetCard (r - k)`, preserving
intersections with `C \ F`. -/
theorem card_filter_supset_eq {n r k : ℕ} {F C : Finset (Fin n)} (hFk : #F = k)
    (hkr : k ≤ r) (P : ℕ → Prop) [DecidablePred P] :
    #(((Finset.univ : Finset (Fin n)).powersetCard r).filter fun R =>
        F ⊆ R ∧ P #((R \ F) ∩ (C \ F))) =
      #((((Finset.univ : Finset (Fin n)) \ F).powersetCard (r - k)).filter fun R' =>
        P #(R' ∩ (C \ F))) := by
  refine Finset.card_bij (fun R _ => R \ F) ?_ ?_ ?_
  · intro R hR
    rcases Finset.mem_filter.mp hR with ⟨hRpow, hFR, hP⟩
    have hRc : #R = r := (Finset.mem_powersetCard.mp hRpow).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hP⟩
    · exact Finset.sdiff_subset_sdiff (Finset.subset_univ R) le_rfl
    · rw [Finset.card_sdiff_of_subset hFR, hRc, hFk]
  · intro R₁ hR₁ R₂ hR₂ heq
    have h1 : F ⊆ R₁ := (Finset.mem_filter.mp hR₁).2.1
    have h2 : F ⊆ R₂ := (Finset.mem_filter.mp hR₂).2.1
    calc R₁ = F ∪ (R₁ \ F) := (Finset.union_sdiff_of_subset h1).symm
      _ = F ∪ (R₂ \ F) := by rw [heq]
      _ = R₂ := Finset.union_sdiff_of_subset h2
  · intro R' hR'
    rcases Finset.mem_filter.mp hR' with ⟨hR'pow, hP⟩
    rcases Finset.mem_powersetCard.mp hR'pow with ⟨hR'sub, hR'c⟩
    have hdisj : Disjoint R' F := Finset.disjoint_of_subset_left hR'sub Finset.sdiff_disjoint
    refine ⟨R' ∪ F, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.subset_union_right, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hR'c, hFk]; omega
    · rwa [Finset.union_sdiff_cancel_right hdisj]
    · exact Finset.union_sdiff_cancel_right hdisj

/-- Counting `r`-subsets of `Fin n` containing a fixed `k`-subset `F`. -/
theorem card_powersetCard_supset {n r k : ℕ} {F : Finset (Fin n)} (hFk : #F = k)
    (hkr : k ≤ r) :
    #(((Finset.univ : Finset (Fin n)).powersetCard r).filter fun R => F ⊆ R) =
      (n - k).choose (r - k) := by
  have h := card_filter_supset_eq (C := ∅) hFk hkr (fun _ => True)
  have h1 : (((Finset.univ : Finset (Fin n)).powersetCard r).filter fun R => F ⊆ R) =
      ((Finset.univ : Finset (Fin n)).powersetCard r).filter fun R =>
        F ⊆ R ∧ True := by ext R; simp
  rw [h1, h]
  simp only [Finset.filter_true, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin, hFk]

/-- Geometric tail bound: `∑ t ∈ Icc 1 N, exp (-(11 * t)) ≤ 1 / 16` for every `N : ℕ`. -/
theorem sum_exp_neg_eleven_le (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, Real.exp (-(11 * (t : ℝ))) ≤ (1 / 16 : ℝ) := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ 11 < Real.exp 11 := by
    have h1 : (2 : ℝ) ^ 11 < (Real.exp 1) ^ 11 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h1
    simpa using h1
  have hq_le : Real.exp (-11 : ℝ) ≤ (1 / 32 : ℝ) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 11) (by norm_num)]
    have hnum : (32 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
    linarith
  have hq_pos : 0 < Real.exp (-11 : ℝ) := Real.exp_pos _
  set q : ℝ := Real.exp (-11 : ℝ)
  have hterm : ∀ t : ℕ, Real.exp (-(11 * (t : ℝ))) = q ^ t := fun t => by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  have hgeom : ∑ t ∈ Finset.Icc 1 N, q ^ t ≤ q / (1 - q) := by
    have hsub : Finset.Icc 1 N ⊆ (Finset.range (N + 1)).erase 0 := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have h1 : ∑ t ∈ Finset.Icc 1 N, q ^ t ≤ ∑ t ∈ (Finset.range (N + 1)).erase 0, q ^ t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq_pos.le _
    have hsum_range : ∑ t ∈ Finset.range (N + 1), q ^ t = (q ^ (N + 1) - 1) / (q - 1) :=
      geom_sum_eq (by linarith) (N + 1)
    have h0mem : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
    have hsplit : ∑ t ∈ (Finset.range (N + 1)).erase 0, q ^ t =
        (∑ t ∈ Finset.range (N + 1), q ^ t) - q ^ 0 := by
      rw [Finset.sum_erase_eq_sub h0mem]
    have hle_rhs : (q ^ (N + 1) - 1) / (q - 1) - 1 ≤ q / (1 - q) := by
      have h1mq : 0 < 1 - q := by linarith
      have hrew : (q ^ (N + 1) - 1) / (q - 1) - 1 = (q - q ^ (N + 1)) / (1 - q) := by
        field_simp [h1mq.ne', (show q - 1 ≠ 0 by linarith)]
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le (N + 1)]) h1mq.le
    rw [hsplit, pow_zero, hsum_range] at h1
    exact h1.trans hle_rhs
  have hq_div : q / (1 - q) ≤ (1 / 16 : ℝ) := by
    have h1mq : 0 < 1 - q := by linarith
    rw [div_le_iff₀ h1mq]
    linarith
  exact hgeom.trans hq_div

/-- Key parameter bounds for `r_target = ⌈4096 * (ρ'^2 / (ε √ε)) * L^2⌉`:
`r_target ≥ 4096 * (ρ'^2 / (ε √ε)) * L^2`, `Real.log r_target ≤ 12 * L`,
`2 * T_max + 1 ≤ ρ' * r_target`, and `2 * T_max < r_target`. -/
theorem r_target_props {ρ' ε : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hε0 : 0 < ε)
    (hε_half : ε ≤ 1 / 2) (hεlt : ε < ρ' ^ 2 / 2)
    (hLgt : (1.375 : ℝ) < Real.log (2 * ρ' / ε)) :
    let L := Real.log (2 * ρ' / ε)
    let r_real := (4096 : ℝ) * (ρ' ^ 2 / (ε * Real.sqrt ε)) * L ^ 2
    let r := Nat.ceil r_real
    (1 : ℝ) ≤ r_real ∧
    (r : ℝ) ≤ 2 * r_real ∧
    Real.log (r : ℝ) ≤ 12 * L ∧
    2 * ((8 * ρ' ^ 2 / ε) * L) + 1 ≤ ρ' * (r : ℝ) ∧
    2 * ((8 * ρ' ^ 2 / ε) * L) < (r : ℝ) := by
  intro L r_real r
  have hL_pos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_sqrt : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
  have hratio_gt : (1.41 : ℝ) < ρ' / Real.sqrt ε := by
    rw [lt_div_iff₀ hsqrt_pos]
    have hsq : (1.41 * Real.sqrt ε) ^ 2 < ρ' ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε0.le]
      have : (1.41 : ℝ) ^ 2 < 2 := by norm_num
      nlinarith
    nlinarith
  have hr_ge_one : (1 : ℝ) ≤ r_real := by
    dsimp only [r_real]
    have h1 : (2 : ℝ) < ρ' ^ 2 / ε := (lt_div_iff₀ hε0).mpr (by linarith)
    have h2 : (1 : ℝ) < 1 / Real.sqrt ε := by
      rw [lt_div_iff₀ hsqrt_pos, one_mul]
      have : Real.sqrt ε ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt hε0.le]; linarith
      nlinarith
    have h3 : (1 : ℝ) < L ^ 2 := by nlinarith
    have hrew : ρ' ^ 2 / (ε * Real.sqrt ε) = (ρ' ^ 2 / ε) * (1 / Real.sqrt ε) := by ring
    rw [hrew]
    have hprod : (2 : ℝ) < (ρ' ^ 2 / ε) * (1 / Real.sqrt ε) := by nlinarith
    nlinarith
  have hr_le_2 : (r : ℝ) ≤ 2 * r_real := by
    have hlt : (r : ℝ) < r_real + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hr_ge : r_real ≤ (r : ℝ) := Nat.le_ceil r_real
  -- Log bound: `r ≤ 2 * 4096 * (X^2 / 4) * X^2 = 2048 * X^4`, so `ln r ≤ ln 2048 + 4 L ≤ 12 L`
  have hlog_r : Real.log (r : ℝ) ≤ 12 * L := by
    set X : ℝ := 2 * ρ' / ε
    have hX_pos : 0 < X := by positivity
    have hsqrt_le1 : Real.sqrt ε ≤ 1 := by
      have : Real.sqrt ε ^ 2 ≤ 1 ^ 2 := by rw [Real.sq_sqrt hε0.le]; linarith
      nlinarith
    have hfrac_le : ρ' ^ 2 / (ε * Real.sqrt ε) ≤ X ^ 2 / 4 := by
      have h1 : ρ' ^ 2 / (ε * Real.sqrt ε) = (ρ' / ε) * (ρ' / Real.sqrt ε) := by ring
      have h2 : ρ' / Real.sqrt ε ≤ ρ' / ε := by
        rw [div_le_div_iff₀ hsqrt_pos hε0]
        have : ε ≤ Real.sqrt ε := by
          have : Real.sqrt ε * Real.sqrt ε ≤ Real.sqrt ε * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_le1 hsqrt_pos.le
          linarith
        exact mul_le_mul_of_nonneg_left this hρ'0.le
      have h3 : (ρ' / ε) * (ρ' / Real.sqrt ε) ≤ (ρ' / ε) * (ρ' / ε) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (ρ' / ε) * (ρ' / ε) = X ^ 2 / 4 := by dsimp only [X]; ring
      linarith
    have hL_le_X : L ≤ X := by
      have h := Real.log_le_sub_one_of_pos hX_pos
      dsimp only [L, X] at h ⊢
      linarith
    have hL2_le : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_X 2
    have hr_upper : (r : ℝ) ≤ (2048 : ℝ) * X ^ 4 := by
      have h1 : r_real ≤ (1024 : ℝ) * X ^ 4 := by
        dsimp only [r_real]
        have hmul : (ρ' ^ 2 / (ε * Real.sqrt ε)) * L ^ 2 ≤ (X ^ 2 / 4) * X ^ 2 :=
          mul_le_mul hfrac_le hL2_le (by positivity) (by positivity)
        linarith
      linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hlog2048 : Real.log (2048 : ℝ) ≤ 8 * L := by
      have hexp11 : (2048 : ℝ) < Real.exp 11 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h11 : (2 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
          pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at h11
        norm_num at h11
        exact h11
      have hlt : Real.log (2048 : ℝ) < 11 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp11
      linarith
    calc Real.log (r : ℝ) ≤ Real.log ((2048 : ℝ) * X ^ 4) := Real.log_le_log hr_pos hr_upper
      _ = Real.log (2048 : ℝ) + Real.log (X ^ 4) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log (2048 : ℝ) + 4 * L := by rw [Real.log_pow]; norm_cast
      _ ≤ 12 * L := by linarith
  -- `2 * T_max + 1 ≤ ρ' * r`
  have h2Tmax_le : 2 * ((8 * ρ' ^ 2 / ε) * L) + 1 ≤ ρ' * (r : ℝ) := by
    have hprod_gt : (1.9 : ℝ) < (ρ' / Real.sqrt ε) * L := by
      have : (1.41 : ℝ) * 1.375 < (ρ' / Real.sqrt ε) * L :=
        mul_lt_mul hratio_gt hLgt.le (by norm_num) (by positivity)
      linarith
    have hTmax_gt : (22 : ℝ) < (8 * ρ' ^ 2 / ε) * L := by
      have h1 : (2 : ℝ) < ρ' ^ 2 / ε := (lt_div_iff₀ hε0).mpr (by linarith)
      have h2 : (16 : ℝ) < 8 * ρ' ^ 2 / ε := by
        have : 8 * (ρ' ^ 2 / ε) = 8 * ρ' ^ 2 / ε := by ring
        linarith
      have h3 : (16 : ℝ) * 1.375 < (8 * ρ' ^ 2 / ε) * L :=
        mul_lt_mul h2 hLgt.le (by norm_num) (by positivity)
      linarith
    have hrew : ρ' * r_real = (512 : ℝ) * ((8 * ρ' ^ 2 / ε) * L) * ((ρ' / Real.sqrt ε) * L) := by
      dsimp only [r_real]; ring
    have hmul : (512 : ℝ) * ((8 * ρ' ^ 2 / ε) * L) * (1.9 : ℝ) <
        (512 : ℝ) * ((8 * ρ' ^ 2 / ε) * L) * ((ρ' / Real.sqrt ε) * L) :=
      mul_lt_mul_of_pos_left hprod_gt (by positivity)
    have hρr_ge : ρ' * r_real ≤ ρ' * (r : ℝ) := mul_le_mul_of_nonneg_left hr_ge hρ'0.le
    linarith
  have h2Tmax_lt_r : 2 * ((8 * ρ' ^ 2 / ε) * L) < (r : ℝ) := by
    have : ρ' * (r : ℝ) ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right hρ'1 (Nat.cast_nonneg r)
    linarith
  exact ⟨hr_ge_one, hr_le_2, hlog_r, h2Tmax_le, h2Tmax_lt_r⟩

end SoundnessHelpers


end Papers.arxiv_2403_18777
