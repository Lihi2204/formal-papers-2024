module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Katz, Ben Sela, "A Quantum
   "Lifting Theorem" for Constructions of Pseudorandom Generators from Random Oracles",
   arXiv:2401.14319, https://arxiv.org/abs/2401.14319. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14319.TranscriptFinder

/-!
# Lifting Theorem for Classical PRGs (`arXiv:2401.14319`, Section 3)

This module completes Section 3 of Jonathan Katz and Ben Sela (`arXiv:2401.14319`,
`main.tex:459–473, 598–712`) unconditionally under standard Lean axioms:

## Main definitions

* `Papers.arxiv_2401_14319.classicalDistinguisherOfDelta`: repaired classical randomized
  distinguisher `B^H(g)` (Algorithm 1, `alg:B`, `main.tex:459–473`) running `A^{|H'⟩}(g)` for
  `H' ← Func_{n,m}(h)` on all inputs so that `Rand_{B,G} = Rand_{A,G}` identically.

## Main results

* `Papers.arxiv_2401_14319.randExpGiven_classicalDistinguisher_eq`,
  `randExp_classicalDistinguisher_eq`: exact identity
  `Pr[Rand_{B,G}(g) = 1] = Pr[Rand_{A,G}(g) = 1]` for every `g`.
* `Papers.arxiv_2401_14319.hyb1_oracle_eq`: exact `PRG_{A,G}(g) = Hyb_1(g)` transition
  (`main.tex:652–662`).
* `Papers.arxiv_2401_14319.main_lemma_of_delta`, `main_lemma` (`lemma:mainLemma`,
  `main.tex:598–683`): `|Pr[PRG_{A,G} = 1] - Pr[PRG_{B,G} = 1]| ≤ Adv_{A,G}^{PRG} / 2`.
* `Papers.arxiv_2401_14319.lifting_theorem_classical_prg` (`theorem:lifting1`,
  `main.tex:687–711`): explicit polynomial-query classical lifting with `Adv_{B,G}^{PRG} ≥ ε / 2`.
* `Papers.arxiv_2401_14319.algB_literal_rand_counterexample`: compiling witness showing that
  returning `0` when `g ∉ range(G)` in literal Algorithm 1 (`main.tex:461–463`) collapses the
  advantage to `0` on an example where `Adv_{A,G}^{PRG} = 3/4`.
-/

public section

namespace Papers.arxiv_2401_14319

open Cslib Cslib.Quantum Cslib.Probability Finset
open scoped BigOperators ENNReal

section ClassicalLiftingTheorem

variable {n m k l : ℕ} {W : Type*} [Fintype W]

/-- Repaired classical distinguisher `B^H(g)` (Algorithm 1, `alg:B`, `main.tex:459–473`)
parameterized by threshold `δ`.

On input `g`, it executes `findTranscriptTree G g δ` to obtain a partial function `h` of queried
entries (making at most `findTranscriptLimit G.queries δ` classical queries), samples a uniform
oracle `H' ← Func_{n,m}(h)` consistent with `h`, and simulates `A^{|H'⟩}(g)`. -/
noncomputable def classicalDistinguisherOfDelta
    (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (A : QuantumOracleAlg n m (BitString l) Bool W) (δ : ℝ) :
    ClassicalRandAlg n m (BitString l) Bool where
  queries := findTranscriptLimit G.queries δ
  tree g := (findTranscriptTree G g δ).map fun h ↦ (uniformConsistent h).bind fun H' ↦ A.run H' g
  depth_le g := by
    rw [ClassicalQueryTree.depth_map]
    exact depth_findTranscriptTree_le G g δ

/-- Query budget of `classicalDistinguisherOfDelta G A δ`. -/
@[simp] theorem classicalDistinguisherOfDelta_queries
    (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (A : QuantumOracleAlg n m (BitString l) Bool W) (δ : ℝ) :
    (classicalDistinguisherOfDelta G A δ).queries = findTranscriptLimit G.queries δ := by
  rfl

/-- Any deterministic query tree returning its own transcript leaves the uniform oracle
distribution invariant after uniformly resampling unqueried coordinates (`main.tex:710`). -/
theorem uniformOracle_bind_uniformConsistent_eq
    (t : ClassicalQueryTree (BitString n) (BitString m) (PartialFunc n m))
    (ht : ∀ H, t.eval H = t.transcript H) :
    (uniformOracle n m).bind (fun H ↦ uniformConsistent (t.eval H)) = uniformOracle n m := by
  classical
  ext H₁
  rw [PMF.bind_apply, tsum_fintype]
  let h₁ := t.eval H₁
  have hiff (H : Oracle n m) : Consistent H₁ (t.eval H) ↔ Consistent H h₁ := by
    rw [ht H]
    constructor
    · intro hcons
      have heq := (ClassicalQueryTree.transcript_eq_iff_consistent t).mpr hcons
      have hH : Consistent H (t.transcript H) := ClassicalQueryTree.consistent_transcript H t
      rw [← heq, ← ht H₁] at hH
      exact hH
    · intro hcons
      have hcons' : Consistent H (t.transcript H₁) := ht H₁ ▸ hcons
      have heq := (ClassicalQueryTree.transcript_eq_iff_consistent t).mpr hcons'
      rw [heq]
      exact ClassicalQueryTree.consistent_transcript H₁ t
  have heq_of_cons {H : Oracle n m} (hcons : Consistent H h₁) : t.eval H = h₁ := by
    rw [ht H, show h₁ = t.transcript H₁ from ht H₁]
    exact (ClassicalQueryTree.transcript_eq_iff_consistent t).mpr (ht H₁ ▸ hcons)
  have hsum :
      ∑ H : Oracle n m, uniformOracle n m H * uniformConsistent (t.eval H) H₁ =
        ∑ H ∈ consistentFinset h₁,
          (Fintype.card (Oracle n m) : ℝ≥0∞)⁻¹ * ((consistentFinset h₁).card : ℝ≥0∞)⁻¹ := by
    rw [consistentFinset_eq_filter h₁, Finset.sum_filter]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [uniformOracle_apply, uniformConsistent_apply]
    by_cases hH : Consistent H h₁
    · have heq : t.eval H = h₁ := heq_of_cons hH
      have h1 : Consistent H₁ h₁ := heq ▸ (hiff H).mpr hH
      simp only [hH, heq, h1, ↓reduceIte, consistentFinset_eq_filter]
    · have h1 : ¬ Consistent H₁ (t.eval H) := mt (hiff H).mp hH
      simp [hH, h1]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, uniformOracle_apply]
  have hcf_ne : ((consistentFinset h₁).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (consistentFinset_nonempty h₁).card_pos.ne'
  have hcf_top : ((consistentFinset h₁).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← mul_assoc, mul_comm ((consistentFinset h₁).card : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel hcf_ne hcf_top, mul_one]

/-- Exact ideal-game invariance (`main.tex:710`): for every `g` and every `δ`,
`Rand_{B,G}(g)` has the exact same distribution as `Rand_{A,G}(g)`. -/
theorem randExpGiven_classicalDistinguisher_eq
    (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (A : QuantumOracleAlg n m (BitString l) Bool W) (δ : ℝ) (g : BitString l) :
    randExpGiven (classicalDistinguisherOfDelta G A δ).run g = randExpGiven A.run g := by
  rw [randExpGiven_eq, randExpGiven_eq]
  simp only [ClassicalRandAlg.run_eq, classicalDistinguisherOfDelta, ClassicalQueryTree.eval_map]
  rw [← PMF.bind_bind,
    uniformOracle_bind_uniformConsistent_eq (findTranscriptTree G g δ)
      (eval_findTranscriptTree_eq_transcript G g δ)]

/-- Exact ideal-game invariance across uniform `g`: `Rand_{B,G} = Rand_{A,G}` (`main.tex:710`). -/
theorem randExp_classicalDistinguisher_eq
    (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (A : QuantumOracleAlg n m (BitString l) Bool W) (δ : ℝ) :
    randExp (classicalDistinguisherOfDelta G A δ).run = randExp A.run := by
  ext b
  have hswap (D : Oracle n m → BitString l → PMF Bool) :
      randExp D b =
        ∑ g : BitString l, PMF.uniformOfFintype (BitString l) g * randExpGiven D g b := by
    rw [randExp_eq, PMF.bind_apply, tsum_fintype]
    simp only [PMF.bind_apply, tsum_fintype, randExpGiven_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun H _ ↦ ?_
    ring
  rw [hswap, hswap]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [randExpGiven_classicalDistinguisher_eq]

/-- Hybrid 1 (`PRG_{A,G}(g) → Hyb_1(g)`, `main.tex:652–662`): resampling `H₁ ← O_{g, h}` where
`h = findTranscript^H(g, δ)` leaves the oracle distribution `O_g` identically unchanged. -/
theorem hyb1_oracle_eq (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (hne : InRange G g) (δ : ℝ) :
    ((oracleGivenOutput G g hne).bind fun H ↦
      if hdef : CondDefined G g ((findTranscriptTree G g δ).eval H) then
        condOracle G g ((findTranscriptTree G g δ).eval H) hdef
      else uniformOracle n m) = oracleGivenOutput G g hne := by
  classical
  ext H₁
  rw [PMF.bind_apply, tsum_fintype]
  let t := findTranscriptTree G g δ
  by_cases hH₁_supp : H₁ ∈ (oracleGivenOutput G g hne).support
  · have hH₁_supp' : H₁ ∈ (condOracle G g emptyPartial hne).support :=
      oracleGivenOutput_eq G g hne ▸ hH₁_supp
    have hH₁_ex : ∃ s, G.eval H₁ s = g := (mem_support_condOracle_iff.mp hH₁_supp').2
    let h₁ := t.eval H₁
    have hcons₁ : Consistent H₁ h₁ := by
      dsimp only [h₁, t]
      rw [eval_findTranscriptTree_eq_transcript]
      exact ClassicalQueryTree.consistent_transcript H₁ (findTranscriptTree G g δ)
    have hdef₁ : CondDefined G g h₁ := by
      obtain ⟨s, hs⟩ := hH₁_ex
      exact ⟨(H₁, s), mem_goodPairs.mpr ⟨hcons₁, hs⟩⟩
    have hiff (H : Oracle n m) : Consistent H₁ (t.eval H) ↔ Consistent H h₁ := by
      rw [eval_findTranscriptTree_eq_transcript G g δ H]
      constructor
      · intro hcons
        have heq := (ClassicalQueryTree.transcript_eq_iff_consistent t).mpr hcons
        have hH := ClassicalQueryTree.consistent_transcript H t
        rw [← heq, ← eval_findTranscriptTree_eq_transcript G g δ H₁] at hH
        exact hH
      · intro hcons
        have hcons' : Consistent H (t.transcript H₁) :=
          eval_findTranscriptTree_eq_transcript G g δ H₁ ▸ hcons
        have heq := (ClassicalQueryTree.transcript_eq_iff_consistent t).mpr hcons'
        rw [heq]
        exact ClassicalQueryTree.consistent_transcript H₁ t
    have heq_of_cons {H : Oracle n m} (hcons : Consistent H h₁) : t.eval H = h₁ :=
      (eval_findTranscriptTree_eq_iff_consistent G g δ H₁ H).mpr hcons
    have hsum :
        (∑ H : Oracle n m, oracleGivenOutput G g hne H *
            (if hdef : CondDefined G g (t.eval H) then condOracle G g (t.eval H) hdef
              else uniformOracle n m) H₁) =
          (∑ H ∈ consistentFinset h₁, oracleGivenOutput G g hne H) *
            condOracle G g h₁ hdef₁ H₁ := by
      rw [Finset.sum_mul, consistentFinset_eq_filter h₁, Finset.sum_filter]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      by_cases hH : Consistent H h₁
      · have heq : t.eval H = h₁ := heq_of_cons hH
        have hdefH : CondDefined G g (t.eval H) := heq ▸ hdef₁
        simp only [hH, ↓reduceIte, hdefH, ↓reduceDIte]
        congr 1
        simp only [condOracle_apply, heq]
      · simp only [hH, ↓reduceIte]
        by_cases hsuppH : H ∈ (oracleGivenOutput G g hne).support
        · have hsuppH' : H ∈ (condOracle G g emptyPartial hne).support :=
            oracleGivenOutput_eq G g hne ▸ hsuppH
          have hdefH : CondDefined G g (t.eval H) := by
            obtain ⟨_, s, hs⟩ := mem_support_condOracle_iff.mp hsuppH'
            exact ⟨(H, s), mem_goodPairs.mpr
              ⟨by dsimp only [t]; rw [eval_findTranscriptTree_eq_transcript];
                  exact ClassicalQueryTree.consistent_transcript H _, hs⟩⟩
          simp only [hdefH, ↓reduceDIte]
          have hzero : condOracle G g (t.eval H) hdefH H₁ = 0 := by
            by_contra hne0
            have hmem := (PMF.mem_support_iff _ _).mpr hne0
            rw [mem_support_condOracle_iff] at hmem
            exact hH ((hiff H).mp hmem.1)
          rw [hzero, mul_zero]
        · have hzeroH : oracleGivenOutput G g hne H = 0 := by
            by_contra hne0
            exact hsuppH ((PMF.mem_support_iff _ _).mpr hne0)
          rw [hzeroH, zero_mul]
    rw [hsum]
    have hmass_h₁ :
        ∑ H ∈ consistentFinset h₁, oracleGivenOutput G g hne H =
          ((goodPairs G g h₁).card : ℝ≥0∞) / ((goodPairs G g emptyPartial).card : ℝ≥0∞) := by
      simp_rw [oracleGivenOutput_eq, condOracle_apply, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      congr 1
      norm_cast
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨H, s⟩
        simp [mem_goodPairs, mem_consistentFinset]
      · intro Hₐ _ H_b _ hne'
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne' ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfilter_eq :
        ((goodPairs G g h₁).filter fun p ↦ p.1 = H₁) =
          ((goodPairs G g emptyPartial).filter fun p ↦ p.1 = H₁) := by
      ext ⟨H, s⟩
      simp only [Finset.mem_filter, mem_goodPairs, consistent_emptyPartial, true_and]
      constructor
      · rintro ⟨⟨_, hG⟩, rfl⟩
        exact ⟨hG, rfl⟩
      · rintro ⟨hG, rfl⟩
        exact ⟨⟨hcons₁, hG⟩, rfl⟩
    rw [hmass_h₁, condOracle_apply, hfilter_eq, oracleGivenOutput_eq, condOracle_apply]
    have hcard_ne : ((goodPairs G g h₁).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast hdef₁.card_pos.ne'
    have hcard_top : ((goodPairs G g h₁).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc
      (((goodPairs G g h₁).card : ℝ≥0∞) / ((goodPairs G g emptyPartial).card : ℝ≥0∞)) *
          ((((goodPairs G g emptyPartial).filter fun p ↦ p.1 = H₁).card : ℝ≥0∞) /
            ((goodPairs G g h₁).card : ℝ≥0∞))
        = ((((goodPairs G g emptyPartial).filter fun p ↦ p.1 = H₁).card : ℝ≥0∞) /
            ((goodPairs G g emptyPartial).card : ℝ≥0∞)) *
            (((goodPairs G g h₁).card : ℝ≥0∞) * ((goodPairs G g h₁).card : ℝ≥0∞)⁻¹) := by
          simp only [div_eq_mul_inv]; ring
      _ = (((goodPairs G g emptyPartial).filter fun p ↦ p.1 = H₁).card : ℝ≥0∞) /
            ((goodPairs G g emptyPartial).card : ℝ≥0∞) := by
          rw [ENNReal.mul_inv_cancel hcard_ne hcard_top, mul_one]
  · have hzero₁ : oracleGivenOutput G g hne H₁ = 0 := by
      by_contra hne0
      exact hH₁_supp ((PMF.mem_support_iff _ _).mpr hne0)
    rw [hzero₁]
    refine Finset.sum_eq_zero fun H _ ↦ ?_
    by_cases hsuppH : H ∈ (oracleGivenOutput G g hne).support
    · have hsuppH' : H ∈ (condOracle G g emptyPartial hne).support :=
        oracleGivenOutput_eq G g hne ▸ hsuppH
      have hdefH : CondDefined G g (t.eval H) := by
        obtain ⟨_, s, hs⟩ := mem_support_condOracle_iff.mp hsuppH'
        exact ⟨(H, s), mem_goodPairs.mpr
          ⟨by dsimp only [t]; rw [eval_findTranscriptTree_eq_transcript];
              exact ClassicalQueryTree.consistent_transcript H _, hs⟩⟩
      have hite : (if hdef : CondDefined G g (t.eval H) then condOracle G g (t.eval H) hdef
          else uniformOracle n m) H₁ = condOracle G g (t.eval H) hdefH H₁ := by
        simp [hdefH]
      rw [hite]
      have hzero : condOracle G g (t.eval H) hdefH H₁ = 0 := by
        by_contra hne0
        have hmem := (PMF.mem_support_iff _ _).mpr hne0
        rw [mem_support_condOracle_iff] at hmem
        obtain ⟨_, s, hs⟩ := hmem
        apply hH₁_supp
        rw [oracleGivenOutput_eq, mem_support_condOracle_iff]
        exact ⟨consistent_emptyPartial H₁, s, hs⟩
      rw [hzero, mul_zero]
    · have hzeroH : oracleGivenOutput G g hne H = 0 := by
        by_contra hne0
        exact hsuppH ((PMF.mem_support_iff _ _).mpr hne0)
      rw [hzeroH, zero_mul]

/-- Per-output hybrid bound (`main.tex:681`): for every `g` in the range of `G` and every `δ > 0`,
`|Pr[PRG_{A,G}(g) = 1] - Pr[PRG_{B,G}(g) = 1]| ≤ 2 * Q_A * √δ + δ`. -/
theorem prgExpGiven_sub_classicalDistinguisher_le
    (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (A : QuantumOracleAlg n m (BitString l) Bool W)
    (g : BitString l) (hne : InRange G g) {δ : ℝ} (hδ : 0 < δ) :
    |(prgExpGiven G A.run g hne true).toReal -
      (prgExpGiven G (classicalDistinguisherOfDelta G A δ).run g hne true).toReal| ≤
      2 * (A.queries : ℝ) * Real.sqrt δ + δ := by
  classical
  let t := findTranscriptTree G g δ
  let O_g := oracleGivenOutput G g hne
  let hyb1_dist (H : Oracle n m) : PMF (Oracle n m) :=
    if hdef : CondDefined G g (t.eval H) then condOracle G g (t.eval H) hdef else uniformOracle n m
  have hhyb1 : prgExpGiven G A.run g hne =
      O_g.bind fun H ↦ (hyb1_dist H).bind fun H₁ ↦ A.run H₁ g := by
    rw [prgExpGiven_eq, ← hyb1_oracle_eq G g hne δ, PMF.bind_bind]
  have hdiff_eq :
      (prgExpGiven G A.run g hne true).toReal -
        (prgExpGiven G (classicalDistinguisherOfDelta G A δ).run g hne true).toReal =
        ∑ H : Oracle n m, (O_g H).toReal *
          ((((hyb1_dist H).bind fun H₁ ↦ A.run H₁ g) true).toReal -
            (((uniformConsistent (t.eval H)).bind fun H₀ ↦ A.run H₀ g) true).toReal) := by
    rw [hhyb1, Cslib.Probability.PMF.bind_apply_toReal, prgExpGiven_eq,
      Cslib.Probability.PMF.bind_apply_toReal, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    simp only [ClassicalRandAlg.run_eq, classicalDistinguisherOfDelta, ClassicalQueryTree.eval_map,
      t, O_g]
    ring
  have hper_good (H : Oracle n m) (hgood : IsGoodPartial G g δ (t.eval H)) :
      |(((hyb1_dist H).bind fun H₁ ↦ A.run H₁ g) true).toReal -
        (((uniformConsistent (t.eval H)).bind fun H₀ ↦ A.run H₀ g) true).toReal| ≤
        2 * (A.queries : ℝ) * Real.sqrt δ := by
    obtain ⟨hdef, hbound⟩ := isGoodPartial_iff.mp hgood
    have h1 : hyb1_dist H = reprogrammedCondOracle G g (t.eval H) hdef := by
      simp only [hyb1_dist, hdef, ↓reduceDIte]
      exact (reprogram_transcript_dist_eq G g (t.eval H) hdef).symm
    let R_dist : PMF (PartialFunc n m) :=
      (condTranscript G g (t.eval H) hdef).map fun τ ↦ sdiffPartial τ (t.eval H)
    have hreprog :
        (reprogrammedCondOracle G g (t.eval H) hdef).bind (fun H₁ ↦ A.run H₁ g) =
          (uniformConsistent (t.eval H)).bind fun H₀ ↦
            R_dist.bind fun R ↦ A.run (reprogram H₀ R) g := by
      ext b
      rw [reprogrammedCondOracle_eq]
      simp only [R_dist, PMF.bind_map, PMF.bind_bind, PMF.bind_apply, tsum_fintype,
        Function.comp_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun H₀ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    rw [h1, hreprog, Cslib.Probability.PMF.bind_apply_toReal,
      Cslib.Probability.PMF.bind_apply_toReal, ← Finset.sum_sub_distrib]
    have hR_bound (z : BitString n) :
        (∑ R : PartialFunc n m, if z ∈ dom R then (R_dist R).toReal else 0) ≤ δ := by
      have hmap_sum :
          (∑ R : PartialFunc n m, if z ∈ dom R then (R_dist R).toReal else 0) =
            ∑ τ : PartialFunc n m,
              if z ∈ dom (sdiffPartial τ (t.eval H)) then
                (condTranscript G g (t.eval H) hdef τ).toReal else 0 := by
        have hR_apply (R : PartialFunc n m) :
            (R_dist R).toReal =
              ∑ τ : PartialFunc n m,
                if R = sdiffPartial τ (t.eval H) then
                  (condTranscript G g (t.eval H) hdef τ).toReal else 0 := by
          dsimp only [R_dist]
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun τ _ ↦ by
              split_ifs
              · exact PMF.apply_ne_top _ _
              · exact ENNReal.zero_ne_top)]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases heq : R = sdiffPartial τ (t.eval H) <;> simp [heq]
        simp_rw [hR_apply]
        calc
          ∑ R : PartialFunc n m,
              (if z ∈ dom R then ∑ τ : PartialFunc n m,
                if R = sdiffPartial τ (t.eval H) then
                  (condTranscript G g (t.eval H) hdef τ).toReal else 0 else 0)
              = ∑ R : PartialFunc n m, ∑ τ : PartialFunc n m,
                  if R = sdiffPartial τ (t.eval H) ∧ z ∈ dom R then
                    (condTranscript G g (t.eval H) hdef τ).toReal else 0 := by
                refine Finset.sum_congr rfl fun R _ ↦ ?_
                by_cases hz : z ∈ dom R
                · simp only [hz, ↓reduceIte, and_true]
                · simp only [hz, ↓reduceIte, and_false, Finset.sum_const_zero]
          _ = ∑ τ : PartialFunc n m, ∑ R : PartialFunc n m,
                if R = sdiffPartial τ (t.eval H) ∧ z ∈ dom R then
                  (condTranscript G g (t.eval H) hdef τ).toReal else 0 := Finset.sum_comm
          _ = ∑ τ : PartialFunc n m,
                if z ∈ dom (sdiffPartial τ (t.eval H)) then
                  (condTranscript G g (t.eval H) hdef τ).toReal else 0 := by
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                rw [Finset.sum_eq_single (sdiffPartial τ (t.eval H))]
                · simp
                · intro R _ hneR
                  simp [hneR]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hmap_sum]
      by_cases hz : z ∈ dom (t.eval H)
      · have hzero :
            ∑ τ : PartialFunc n m,
                (if z ∈ dom (sdiffPartial τ (t.eval H)) then
                  (condTranscript G g (t.eval H) hdef τ).toReal else 0) = 0 := by
          refine Finset.sum_eq_zero fun τ _ ↦ ?_
          simp [dom_sdiffPartial, hz]
        rw [hzero]
        exact le_of_lt hδ
      · have heq_hit :
            ∑ τ : PartialFunc n m,
                (if z ∈ dom (sdiffPartial τ (t.eval H)) then
                  (condTranscript G g (t.eval H) hdef τ).toReal else 0) =
              queryHitProb G g (t.eval H) hdef z := by
          rw [queryHitProb_eq_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          simp [dom_sdiffPartial, hz]
        rw [heq_hit]
        exact hbound z hz
    calc
      |∑ H₀ : Oracle n m,
          ((uniformConsistent (t.eval H) H₀).toReal *
              ((R_dist.bind fun R ↦ A.run (reprogram H₀ R) g) true).toReal -
            (uniformConsistent (t.eval H) H₀).toReal * (A.run H₀ g true).toReal)|
          ≤ ∑ H₀ : Oracle n m,
              |(uniformConsistent (t.eval H) H₀).toReal *
                (((R_dist.bind fun R ↦ A.run (reprogram H₀ R) g) true).toReal -
                  (A.run H₀ g true).toReal)| := by
            have hfac : ∀ H₀ : Oracle n m,
                (uniformConsistent (t.eval H) H₀).toReal *
                    ((R_dist.bind fun R ↦ A.run (reprogram H₀ R) g) true).toReal -
                  (uniformConsistent (t.eval H) H₀).toReal * (A.run H₀ g true).toReal =
                (uniformConsistent (t.eval H) H₀).toReal *
                  (((R_dist.bind fun R ↦ A.run (reprogram H₀ R) g) true).toReal -
                    (A.run H₀ g true).toReal) := fun _ ↦ by ring
            simp_rw [hfac]
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ H₀ : Oracle n m,
            (uniformConsistent (t.eval H) H₀).toReal * (2 * (A.queries : ℝ) * Real.sqrt δ) := by
            refine Finset.sum_le_sum fun H₀ _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left
              (reprogramming_quantumOracleAlg A g H₀ R_dist hR_bound) ENNReal.toReal_nonneg
      _ = 2 * (A.queries : ℝ) * Real.sqrt δ := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hper_any (H : Oracle n m) :
      |(((hyb1_dist H).bind fun H₁ ↦ A.run H₁ g) true).toReal -
        (((uniformConsistent (t.eval H)).bind fun H₀ ↦ A.run H₀ g) true).toReal| ≤ 1 := by
    let p₁ := (hyb1_dist H).bind fun H₁ ↦ A.run H₁ g
    let p₂ := (uniformConsistent (t.eval H)).bind fun H₀ ↦ A.run H₀ g
    have h1 : (p₁ true).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one p₁ true)
    have h2 : (p₂ true).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one p₂ true)
    have h1' : 0 ≤ (p₁ true).toReal := ENNReal.toReal_nonneg
    have h2' : 0 ≤ (p₂ true).toReal := ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  have hgood_prob :
      1 - δ ≤ ∑ H : Oracle n m, if IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0 :=
    findTranscript_good_sum_ge G g hne hδ
  have hbad_prob :
      (∑ H : Oracle n m, if ¬ IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0) ≤ δ := by
    have hsum :
        (∑ H : Oracle n m, if IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0) +
          (∑ H : Oracle n m, if ¬ IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0) =
          1 := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ H : Oracle n m,
            ((if IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0) +
              if ¬ IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0)
            = ∑ H : Oracle n m, (O_g H).toReal := by
              refine Finset.sum_congr rfl fun H _ ↦ ?_
              by_cases hg : IsGoodPartial G g δ (t.eval H) <;> simp [hg]
        _ = 1 := Cslib.Probability.PMF.sum_toReal _
    linarith
  rw [hdiff_eq]
  calc
    |∑ H : Oracle n m, (O_g H).toReal *
        ((((hyb1_dist H).bind fun H₁ ↦ A.run H₁ g) true).toReal -
          (((uniformConsistent (t.eval H)).bind fun H₀ ↦ A.run H₀ g) true).toReal)|
        ≤ ∑ H : Oracle n m, (O_g H).toReal *
            |(((hyb1_dist H).bind fun H₁ ↦ A.run H₁ g) true).toReal -
              (((uniformConsistent (t.eval H)).bind fun H₀ ↦ A.run H₀ g) true).toReal| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ H : Oracle n m,
          ((if IsGoodPartial G g δ (t.eval H) then
              (O_g H).toReal * (2 * (A.queries : ℝ) * Real.sqrt δ) else 0) +
            (if ¬ IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0)) := by
          refine Finset.sum_le_sum fun H _ ↦ ?_
          by_cases hg : IsGoodPartial G g δ (t.eval H)
          · simp only [hg, ↓reduceIte, not_true_eq_false, add_zero]
            exact mul_le_mul_of_nonneg_left (hper_good H hg) ENNReal.toReal_nonneg
          · simp only [hg, ↓reduceIte, not_false_eq_true, zero_add]
            calc
              (O_g H).toReal *
                  |(((hyb1_dist H).bind fun H₁ ↦ A.run H₁ g) true).toReal -
                    (((uniformConsistent (t.eval H)).bind fun H₀ ↦ A.run H₀ g) true).toReal|
                  ≤ (O_g H).toReal * 1 :=
                    mul_le_mul_of_nonneg_left (hper_any H) ENNReal.toReal_nonneg
              _ = (O_g H).toReal := mul_one _
    _ = (∑ H : Oracle n m, if IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0) *
          (2 * (A.queries : ℝ) * Real.sqrt δ) +
        ∑ H : Oracle n m, if ¬ IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          split_ifs <;> ring
    _ ≤ 1 * (2 * (A.queries : ℝ) * Real.sqrt δ) + δ := by
          have hle1 :
              (∑ H : Oracle n m, if IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0) ≤
                1 := by
            calc
              (∑ H : Oracle n m, if IsGoodPartial G g δ (t.eval H) then (O_g H).toReal else 0)
                  ≤ ∑ H : Oracle n m, (O_g H).toReal := by
                    refine Finset.sum_le_sum fun H _ ↦ ?_
                    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
              _ = 1 := Cslib.Probability.PMF.sum_toReal _
          have hpos : 0 ≤ 2 * (A.queries : ℝ) * Real.sqrt δ := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_right hle1 hpos) hbad_prob
    _ = 2 * (A.queries : ℝ) * Real.sqrt δ + δ := by ring

/-- General threshold form of **Lemma 7** (`lemma:mainLemma`, `main.tex:598–683`): for any
`δ > 0`, `|Pr[PRG_{A,G} = 1] - Pr[PRG_{B,G} = 1]| ≤ 2 * Q_A * √δ + δ`. -/
theorem main_lemma_of_delta (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (A : QuantumOracleAlg n m (BitString l) Bool W) {δ : ℝ} (hδ : 0 < δ) :
    |(prgExp G.run A.run true).toReal -
      (prgExp G.run (classicalDistinguisherOfDelta G A δ).run true).toReal| ≤
      2 * (A.queries : ℝ) * Real.sqrt δ + δ := by
  rw [prgExp_eq_sum_prgExpGiven G A.run,
    prgExp_eq_sum_prgExpGiven G (classicalDistinguisherOfDelta G A δ).run,
    ← Finset.sum_sub_distrib]
  calc
    |∑ g : BitString l,
        ((prgOutputDist G g).toReal *
            (if hne : InRange G g then (prgExpGiven G A.run g hne true).toReal else 0) -
          (prgOutputDist G g).toReal *
            (if hne : InRange G g then
              (prgExpGiven G (classicalDistinguisherOfDelta G A δ).run g hne true).toReal
            else 0))|
        ≤ ∑ g : BitString l,
            |(prgOutputDist G g).toReal *
              ((if hne : InRange G g then (prgExpGiven G A.run g hne true).toReal else 0) -
                (if hne : InRange G g then
                  (prgExpGiven G (classicalDistinguisherOfDelta G A δ).run g hne true).toReal
                else 0))| := by
          have hfac : ∀ g : BitString l,
              (prgOutputDist G g).toReal *
                  (if hne : InRange G g then (prgExpGiven G A.run g hne true).toReal else 0) -
                (prgOutputDist G g).toReal *
                  (if hne : InRange G g then
                    (prgExpGiven G (classicalDistinguisherOfDelta G A δ).run g hne true).toReal
                  else 0) =
              (prgOutputDist G g).toReal *
                ((if hne : InRange G g then (prgExpGiven G A.run g hne true).toReal else 0) -
                  (if hne : InRange G g then
                    (prgExpGiven G (classicalDistinguisherOfDelta G A δ).run g hne true).toReal
                  else 0)) := fun _ ↦ by ring
          simp_rw [hfac]
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : BitString l,
          (prgOutputDist G g).toReal * (2 * (A.queries : ℝ) * Real.sqrt δ + δ) := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hne : InRange G g
          · simp only [hne, ↓reduceDIte]
            exact prgExpGiven_sub_classicalDistinguisher_le G A g hne hδ
          · simp only [hne, ↓reduceDIte, sub_self, abs_zero]
            positivity
    _ = 2 * (A.queries : ℝ) * Real.sqrt δ + δ := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- **Lemma 7** (`lemma:mainLemma`, `main.tex:598–683`): with `δ = (Adv_{A,G}^{PRG} / (6 Q_A))²`
(when `Q_A ≥ 1` and `Adv_{A,G}^{PRG} > 0`), the classical distinguisher `B` satisfies
`|Pr[PRG_{A,G} = 1] - Pr[PRG_{B,G} = 1]| ≤ (1/2) * Adv_{A,G}^{PRG}`. -/
theorem main_lemma (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (A : QuantumOracleAlg n m (BitString l) Bool W)
    (hQ : 1 ≤ A.queries) (hAdv : 0 < prgAdvantage G.run A.run) :
    let δ := (prgAdvantage G.run A.run / (6 * (A.queries : ℝ))) ^ 2
    |(prgExp G.run A.run true).toReal -
      (prgExp G.run (classicalDistinguisherOfDelta G A δ).run true).toReal| ≤
      prgAdvantage G.run A.run / 2 := by
  intro δ
  have hQ_pos : (0 : ℝ) < (A.queries : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ)
  have hQ_ge1 : (1 : ℝ) ≤ (A.queries : ℝ) := by exact_mod_cast hQ
  have hAdv_le1 : prgAdvantage G.run A.run ≤ 1 := prgAdvantage_le_one G.run A.run
  have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos hAdv (by positivity))
  have hbound := main_lemma_of_delta G A hδ_pos
  have hsqrt : Real.sqrt δ = prgAdvantage G.run A.run / (6 * (A.queries : ℝ)) :=
    Real.sqrt_sq (le_of_lt (div_pos hAdv (by positivity)))
  rw [hsqrt] at hbound
  have h1 : 2 * (A.queries : ℝ) * (prgAdvantage G.run A.run / (6 * (A.queries : ℝ))) =
      prgAdvantage G.run A.run / 3 := by
    field_simp
    ring
  have h2 : δ ≤ prgAdvantage G.run A.run / 36 := by
    have hdenom : (36 : ℝ) ≤ (6 * (A.queries : ℝ)) ^ 2 := by nlinarith
    have hsq : prgAdvantage G.run A.run ^ 2 ≤ prgAdvantage G.run A.run := by nlinarith
    calc
      δ = prgAdvantage G.run A.run ^ 2 / (6 * (A.queries : ℝ)) ^ 2 := by
            dsimp only [δ]; rw [div_pow]
      _ ≤ prgAdvantage G.run A.run / (6 * (A.queries : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ prgAdvantage G.run A.run / 36 :=
            div_le_div_of_nonneg_left (le_of_lt hAdv) (by norm_num) hdenom
  linarith

/-- **Theorem 1 (Lifting Theorem for Classical PRGs)** (`theorem:lifting1`, `main.tex:687–711`):
For any deterministic `Q_G`-query classical PRG `G : {0,1}^k → {0,1}^l` and any `Q_A`-query
quantum distinguisher `A` with advantage `ε = Adv_{A,G}^{PRG}`, there exists a randomized
classical distinguisher `B` achieving `Adv_{B,G}^{PRG} ≥ ε / 2` and making at most
`⌊1296 · Q_G · Q_A⁴ / ε⁴⌋ + 1` classical queries (and `0` queries when `Q_A = 0` or `ε = 0`). -/
theorem lifting_theorem_classical_prg
    (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (A : QuantumOracleAlg n m (BitString l) Bool W) :
    let ε := prgAdvantage G.run A.run
    ∃ B : ClassicalRandAlg n m (BitString l) Bool,
      B.queries ≤ (if A.queries = 0 ∨ ε = 0 then 0 else
        Nat.floor (1296 * (G.queries : ℝ) * (A.queries : ℝ) ^ 4 / ε ^ 4) + 1) ∧
      ε / 2 ≤ prgAdvantage G.run B.run := by
  intro ε
  by_cases hε0 : ε = 0
  · refine ⟨⟨0, fun _ ↦ .leaf (PMF.pure false), fun _ ↦ by simp⟩, ?_, ?_⟩
    · simp [hε0]
    · rw [hε0, zero_div]
      exact prgAdvantage_nonneg _ _
  · by_cases hQ0 : A.queries = 0
    · let B₀ : ClassicalRandAlg n m (BitString l) Bool :=
        ⟨0, fun g ↦ .leaf (A.run (fun _ ↦ 0) g), fun _ ↦ by simp⟩
      refine ⟨B₀, ?_, ?_⟩
      · simp [hQ0, B₀]
      · have hrun_eq : ∀ H g, A.run (fun _ ↦ 0) g = A.run H g := by
          intro H g
          rw [A.run_eq, A.run_eq]
          have hst := A.finalState_eq_of_queries_zero hQ0 (fun _ ↦ 0) H g
          congr 1
        have hprg_eq : prgExp G.run (fun H g ↦ A.run (fun _ ↦ 0) g) = prgExp G.run A.run := by
          rw [prgExp_eq, prgExp_eq]
          congr 1; funext H; congr 1; funext s; congr 1; funext g
          exact hrun_eq H g
        have hrand_eq : randExp (fun (_ : Oracle n m) g ↦ A.run (fun _ ↦ 0) g) = randExp A.run := by
          rw [randExp_eq, randExp_eq]
          congr 1; funext H; congr 1; funext g
          exact hrun_eq H g
        have hadv_eq :
            prgAdvantage G.run (fun (_ : Oracle n m) g ↦ A.run (fun _ ↦ 0) g) = ε := by
          rw [prgAdvantage_eq, hprg_eq, hrand_eq, ← prgAdvantage_eq]
        have hrun_B : B₀.run = fun _ g ↦ A.run (fun _ ↦ 0) g := by
          funext H g
          rw [ClassicalRandAlg.run_eq]
          simp [B₀]
        rw [hrun_B, hadv_eq]
        linarith [prgAdvantage_nonneg G.run A.run]
    · have hε_pos : 0 < ε := lt_of_le_of_ne (prgAdvantage_nonneg G.run A.run) (Ne.symm hε0)
      have hQ_ge1 : 1 ≤ A.queries := Nat.one_le_iff_ne_zero.mpr hQ0
      let δ := (ε / (6 * (A.queries : ℝ))) ^ 2
      let B := classicalDistinguisherOfDelta G A δ
      refine ⟨B, ?_, ?_⟩
      · simp only [hQ0, hε0, or_self, ↓reduceIte, B, classicalDistinguisherOfDelta,
          findTranscriptLimit_eq]
        have hval : (G.queries : ℝ) / δ ^ 2 =
            1296 * (G.queries : ℝ) * (A.queries : ℝ) ^ 4 / ε ^ 4 := by
          dsimp only [δ]
          have hQ_ne : (A.queries : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ0
          field_simp
          ring
        rw [hval]
      · have hmain :
            |(prgExp G.run A.run true).toReal - (prgExp G.run B.run true).toReal| ≤ ε / 2 :=
          main_lemma G A hQ_ge1 hε_pos
        have hrand : (randExp B.run true).toReal = (randExp A.run true).toReal := by
          rw [randExp_classicalDistinguisher_eq G A δ]
        have htri :
            ε - |(prgExp G.run A.run true).toReal - (prgExp G.run B.run true).toReal| ≤
              prgAdvantage G.run B.run := by
          dsimp only [ε]
          rw [prgAdvantage_eq, prgAdvantage_eq, hrand]
          have hsub :
              (prgExp G.run A.run true).toReal - (randExp A.run true).toReal =
                ((prgExp G.run A.run true).toReal - (prgExp G.run B.run true).toReal) +
                  ((prgExp G.run B.run true).toReal - (randExp A.run true).toReal) := by ring
          have habs := abs_add_le
            ((prgExp G.run A.run true).toReal - (prgExp G.run B.run true).toReal)
            ((prgExp G.run B.run true).toReal - (randExp A.run true).toReal)
          rw [← hsub] at habs
          linarith
        linarith

/-- **Counterexample to lines 1–2 of literal Algorithm 1 (`main.tex:461–463`)**:
For the constant `0`-query PRG `G^H(s) = 0 ∈ {0,1}²` and the `0`-query distinguisher
`A(g) = (g ≠ 0)`, `Adv_{A,G}^{PRG} = 3/4`, whereas the literal `B_lit` returning `0` whenever
`¬ InRange G g` achieves distinguishing advantage `0 < (3/4) / 2`. -/
theorem algB_literal_rand_counterexample :
    ∃ (G : ClassicalDetAlg 1 1 (BitString 1) (BitString 2))
      (A : QuantumOracleAlg 1 1 (BitString 2) Bool Bool),
      let B_lit : Oracle 1 1 → BitString 2 → PMF Bool :=
        fun H g ↦ if InRange G g then A.run H g else PMF.pure false
      prgAdvantage G.run A.run = 3 / 4 ∧ prgAdvantage G.run B_lit = 0 := by
  let G : ClassicalDetAlg 1 1 (BitString 1) (BitString 2) :=
    { queries := 0
      tree := fun _ ↦ .leaf 0
      depth_le := fun _ ↦ by simp }
  let A : QuantumOracleAlg 1 1 (BitString 2) Bool Bool :=
    { queries := 0
      initState := fun g ↦ ket (0, 0, decide (g ≠ 0))
      norm_initState := fun _ ↦ norm_ket _
      unitary := fun _ _ ↦ LinearIsometry.id
      readout := fun p ↦ p.2.2 }
  have hrun (H : Oracle 1 1) (g : BitString 2) : A.run H g = PMF.pure (decide (g ≠ 0)) := by
    rw [A.run_eq]
    simp only [QuantumOracleAlg.finalState_eq_runValue, A, runValue, LinearIsometry.id_apply]
    exact measureOut_ket (0, 0, decide (g ≠ 0)) (fun p ↦ p.2.2)
  have hGeval (H : Oracle 1 1) (s : BitString 1) : G.eval H s = 0 := by
    rw [G.eval_eq]
    simp [G]
  refine ⟨G, A, ?_, ?_⟩
  · have hprg : (prgExp G.run A.run true).toReal = 0 := by
      rw [prgExp_true_toReal]
      refine Finset.sum_eq_zero fun H _ ↦ ?_
      have hzero : ∀ s : BitString 1,
          ∑ g : BitString 2, (G.run H s g).toReal * (A.run H g true).toReal = 0 := by
        intro s
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        rw [hrun, G.run_eq, hGeval]
        by_cases hg : g = 0
        · subst hg; simp
        · simp [hg]
      simp [hzero]
    have hrand : (randExp A.run true).toReal = 3 / 4 := by
      rw [randExp_true_toReal]
      have hinner (H : Oracle 1 1) :
          ∑ g : BitString 2, (PMF.uniformOfFintype (BitString 2) g).toReal *
              (A.run H g true).toReal = 3 / 4 := by
        have hterm (g : BitString 2) :
            (PMF.uniformOfFintype (BitString 2) g).toReal * (A.run H g true).toReal =
              if g ≠ 0 then (1 / 4 : ℝ) else 0 := by
          rw [hrun, PMF.uniformOfFintype_apply]
          by_cases hg : g = 0
          · subst hg; simp
          · simp [hg]
        simp_rw [hterm]
        rw [← Finset.sum_filter (s := Finset.univ), Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter fun g : BitString 2 ↦ g ≠ 0).card = 3 := by
          have heq : (Finset.univ.filter fun g : BitString 2 ↦ g ≠ 0) =
              Finset.univ.erase (0 : BitString 2) := by
            ext g; simp
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, BitString.card]
          norm_num
        rw [hcard]
        norm_num
      simp_rw [hinner, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    rw [prgAdvantage_eq, hprg, hrand]
    norm_num
  · have hBlit (H : Oracle 1 1) (g : BitString 2) :
        (if InRange G g then A.run H g else PMF.pure false) = PMF.pure false := by
      by_cases hg : g = 0
      · subst hg
        have hin : InRange G 0 :=
          ⟨(fun _ ↦ 0, 0), mem_goodPairs.mpr ⟨consistent_emptyPartial _, hGeval _ _⟩⟩
        simp [hin, hrun]
      · have hnot : ¬ InRange G g := by
          rintro ⟨⟨H', s'⟩, hp⟩
          exact hg ((hGeval H' s').symm.trans (mem_goodPairs.mp hp).2).symm
        simp [hnot]
    have hprg : (prgExp G.run (fun H g ↦ if InRange G g then A.run H g else PMF.pure false)
        true).toReal = 0 := by
      rw [prgExp_true_toReal]
      refine Finset.sum_eq_zero fun H _ ↦ ?_
      simp [hBlit]
    have hrand : (randExp (fun H g ↦ if InRange G g then A.run H g else PMF.pure false)
        true).toReal = 0 := by
      rw [randExp_true_toReal]
      refine Finset.sum_eq_zero fun H _ ↦ ?_
      simp [hBlit]
    rw [prgAdvantage_eq, hprg, hrand]
    norm_num

end ClassicalLiftingTheorem

end Papers.arxiv_2401_14319
