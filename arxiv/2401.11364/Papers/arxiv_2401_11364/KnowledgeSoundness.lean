module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aard Vark, Yan X Zhang, "Folding Custom
   Gates with Verifier Input", arXiv:2401.11364, https://arxiv.org/abs/2401.11364. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Probability.PMF
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Papers.arxiv_2401_11364.AGM
public import Papers.arxiv_2401_11364.StateRestoration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Knowledge Soundness of Folding Custom Gates with Verifier Input (Appendix A)

This module formalizes Appendix A (`\label{app:soundness}`, `main.tex:578-772`) of Aard Vark and
Yan X Zhang, *Folding Custom Gates with Verifier Input* (`arXiv:2401.11364`), proving
state-restoration witness-extended emulation (sr-wee) knowledge soundness of the KZG/AGM folding
protocol (`Protocol 3.3`) under standard Lean axioms, building on
`Papers.arxiv_2401_11364.AGM` and `Papers.arxiv_2401_11364.StateRestoration`.

## Main definitions

* `Papers.arxiv_2401_11364.GateCGVISystem`: a CGVI constraint system whose `l` gates each have
  uniform degree `gateDeg j ≥ 1` across `tE + 1` rows/coordinates (`main.tex:663-683`).
* `Papers.arxiv_2401_11364.FoldStepMsg`, `Papers.arxiv_2401_11364.FoldingTranscript`,
  `Papers.arxiv_2401_11364.CumState`, `Papers.arxiv_2401_11364.FoldPrefix`,
  `Papers.arxiv_2401_11364.IPAccepts`: AGM transcript, cumulative verifier state, partial folding
  transcript before `r^{(i)}`, and final verification predicate (`main.tex:685-691, 708-711`).
* `Papers.arxiv_2401_11364.badChFold`, `Papers.arxiv_2401_11364.badChIP`: bad-challenge sets
  covering Case 1 (KZG form), Case 2 (Equation (A.1)), and `IP_0` challenges (`main.tex:701-736`).
* `Papers.arxiv_2401_11364.foldExtractor`: straight-line AGM extractor `e` recovering
  `(w^{(1)}, ..., w^{(N)})` via `e_0` (`main.tex:737-742`).

## Main results

* `Papers.arxiv_2401_11364.card_badChFold_le`: every folding prefix has at most `max_j d_j`
  bad challenges.
* `Papers.arxiv_2401_11364.reverse_induction_extract_valid`: deterministic reverse induction
  showing that an accepted transcript with no final KZG-representation mismatch and no bad folding
  challenges yields accepted `IP_0` transcripts for every `i : Fin N` (`main.tex:755-768`).
* `Papers.arxiv_2401_11364.appendixA_sr_wee_knowledge_soundness`: main knowledge soundness
  theorem (`main.tex:663-696`), proving the repaired general `q`-query bound
  `q * ε + N * p_fail + p_dlog`.
* `Papers.arxiv_2401_11364.appendixA_sr_wee_knowledge_soundness_paper_bound` and
  `Papers.arxiv_2401_11364.appendixA_sr_wee_knowledge_soundness_asymptotic`: specialization to
  `q ≤ 2 * N + 1` with joint failure bound (`(2N + 1) * ε + p_fail + p_dlog`) and asymptotic
  `Cslib.Crypto.Negligible` form (`+ Negl(λ)`, `main.tex:695`).
* `Papers.arxiv_2401_11364.knowledgeSoundness_nonvacuous_witness`: non-degenerate intended-domain
  witness inhabiting all hypotheses of `appendixA_sr_wee_knowledge_soundness` over `ZMod 7`.
-/

public section

namespace Papers.arxiv_2401_11364

open Cslib Cslib.OracleComp Cslib.ProbOracleComp Cslib.Probability
open MvPolynomial
open scoped ENNReal

/-! ### Part 1: Folding Protocol `IP`, Bad-Challenge Sets, and Reverse Induction -/

/-- A CGVI constraint system organized into `l` polynomial gates, each evaluated across `tE + 1`
coordinates (`Fin l × Fin (tE + 1)`), with uniform degree bound `gateDeg j ≥ 1` per gate `j`,
partial trace `Fin (t₀ + 1) → F`, completion trace `Fin (t₁ + 1) → F`, and verifier input
`ιR → F` (`main.tex:663-691`). -/
@[ext]
structure GateCGVISystem (F : Type*) [CommSemiring F] (t₀ t₁ tE l : ℕ) (ιR : Type*) where
  /-- Constraint polynomials `f_{j, m}` for gate `j : Fin l` and coordinate `m : Fin (tE + 1)`. -/
  polys : Fin l × Fin (tE + 1) → MvPolynomial (Fin (t₀ + 1) ⊕ Fin (t₁ + 1) ⊕ ιR) F
  /-- Degree bound `d_j ≥ 1` for gate `j : Fin l`. -/
  gateDeg : Fin l → ℕ
  /-- Positivity `1 ≤ d_j`. -/
  gateDeg_pos : ∀ j, 1 ≤ gateDeg j
  /-- Total degree bound `(f_{j, m}).totalDegree ≤ d_j`. -/
  totalDegree_le : ∀ j m, (polys (j, m)).totalDegree ≤ gateDeg j

/-- View a `GateCGVISystem` as a `CGVISystem`. -/
@[expose] def GateCGVISystem.toCGVISystem {F : Type*} [CommSemiring F] {t₀ t₁ tE l : ℕ}
    {ιR : Type*} (S : GateCGVISystem F t₀ t₁ tE l ιR) :
    CGVISystem F (Fin (t₀ + 1)) (Fin (t₁ + 1)) ιR (Fin l × Fin (tE + 1)) where
  polys := S.polys
  deg jm := S.gateDeg jm.1
  deg_pos jm := S.gateDeg_pos jm.1
  totalDegree_le jm := S.totalDegree_le jm.1 jm.2

/-- Messages exchanged in one step `i` of the KZG/AGM folding protocol `IP` (`main.tex:685-711`). -/
@[ext]
structure FoldStepMsg (F Ch₀ : Type*) [Zero F] (t₀ t₁ tE l : ℕ) (Aux : Type*) where
  /-- Prover's AGM commitment `[T̄_0^{(i)}]` to the partial trace. -/
  comT₀ : AGMRepr F t₀ Aux
  /-- Verifier's `IP_0` challenge `R^{(i)}`. -/
  chalR : Ch₀
  /-- Prover's AGM commitment `[T̄_1^{(i)}]` to the completion trace. -/
  comT₁ : AGMRepr F t₁ Aux
  /-- Prover's AGM cross-term commitments `[B̄_{j, k}^{(i)}]`. -/
  comB : Fin l → ℕ → AGMRepr F tE Aux
  /-- Verifier's folding challenge `r^{(i)}`. -/
  foldChal : F

/-- Complete AGM transcript of `N` steps of Protocol 3.3 followed by the final revealed witness
`(T^{cml}, E^{cml})` (`main.tex:685-691`). -/
@[ext]
structure FoldingTranscript (F Ch₀ : Type*) [Zero F] (t₀ t₁ tE l : ℕ) (Aux : Type*) (N : ℕ) where
  /-- Messages for each of the `N` folding steps. -/
  steps : Fin N → FoldStepMsg F Ch₀ t₀ t₁ tE l Aux
  /-- Final opened partial trace `T_0^{cml}`. -/
  finalT₀ : Fin (t₀ + 1) → F
  /-- Final opened completion trace `T_1^{cml}`. -/
  finalT₁ : Fin (t₁ + 1) → F
  /-- Final opened slack vectors `E_j^{cml}` (`j : Fin l`). -/
  finalE : Fin l → Fin (tE + 1) → F

/-- Cumulative verifier/AGM state `(u^{cml}, R^{cml}, [T̄_0^{cml}], [T̄_1^{cml}], [Ē^{cml}])`. -/
@[ext]
structure CumState (F : Type*) [Zero F] (t₀ t₁ tE l : ℕ) (ιR Aux : Type*) where
  /-- Cumulative scalar `u^{cml}`. -/
  u : F
  /-- Cumulative public verifier input `R^{cml}`. -/
  verifIn : ιR → F
  /-- Cumulative AGM representation `[T̄_0^{cml}]`. -/
  comT₀ : AGMRepr F t₀ Aux
  /-- Cumulative AGM representation `[T̄_1^{cml}]`. -/
  comT₁ : AGMRepr F t₁ Aux
  /-- Cumulative AGM representations `[Ē_j^{cml}]`. -/
  comE : Fin l → AGMRepr F tE Aux

/-- Partial transcript `τ` immediately before verifier folding challenge `r^{(i)}`
(`main.tex:708-711`). -/
@[ext]
structure FoldPrefix (F : Type*) [Zero F] (t₀ t₁ tE l : ℕ) (ιR Aux : Type*) where
  /-- Cumulative state before step `i`. -/
  cum : CumState F t₀ t₁ tE l ιR Aux
  /-- Embedded verifier input `R^{(i)}` for step `i`. -/
  stepR : ιR → F
  /-- Prover's AGM commitment `[T̄_0^{(i)}]`. -/
  stepT₀ : AGMRepr F t₀ Aux
  /-- Prover's AGM commitment `[T̄_1^{(i)}]`. -/
  stepT₁ : AGMRepr F t₁ Aux
  /-- Prover's AGM cross-term commitments `[B̄_{j, k}^{(i)}]`. -/
  stepB : Fin l → ℕ → AGMRepr F tE Aux

section ProtocolMechanics

variable {F G Ch₀ ιR Aux : Type*} [Field F] [AddCommGroup G] [Module F G]
  {t₀ t₁ tE l : ℕ}

/-- Initial all-zero cumulative state (`main.tex:310`). -/
@[expose] def zeroCumState : CumState F t₀ t₁ tE l ιR Aux where
  u := 0
  verifIn := 0
  comT₀ := 0
  comT₁ := 0
  comE := 0

/-- Update cumulative AGM state by folding a `FoldPrefix` with challenge `r` (`main.tex:249, 326`).
Note that promoted instances have `u^{(i)} = 1` and `E^{(i)} = 0` (`main.tex:315`). -/
noncomputable def foldCumState (gateDeg : Fin l → ℕ) (pref : FoldPrefix F t₀ t₁ tE l ιR Aux)
    (r : F) : CumState F t₀ t₁ tE l ιR Aux where
  u := pref.cum.u + r * 1
  verifIn := pref.cum.verifIn + r • pref.stepR
  comT₀ := pref.cum.comT₀ + r • pref.stepT₀
  comT₁ := pref.cum.comT₁ + r • pref.stepT₁
  comE j := foldRepr (gateDeg j) (pref.cum.comE j) 0 (pref.stepB j) r

/-- Cumulative AGM state after the first `k ≤ N` folding steps. -/
noncomputable def cumStateAt (gateDeg : Fin l → ℕ) (embedR : Ch₀ → ιR → F) {N : ℕ}
    (τ : FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N) :
    (k : ℕ) → k ≤ N → CumState F t₀ t₁ tE l ιR Aux
  | 0, _ => zeroCumState
  | k + 1, hk =>
    let st := τ.steps ⟨k, hk⟩
    foldCumState gateDeg
      ⟨cumStateAt gateDeg embedR τ k (Nat.le_of_succ_le hk),
        embedR st.chalR, st.comT₀, st.comT₁, st.comB⟩
      st.foldChal

/-- Folding prefix immediately before the `i`-th folding challenge `r^{(i)}`. -/
noncomputable def foldPrefixAt (gateDeg : Fin l → ℕ) (embedR : Ch₀ → ιR → F) {N : ℕ}
    (τ : FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N) (i : Fin N) :
    FoldPrefix F t₀ t₁ tE l ιR Aux where
  cum := cumStateAt gateDeg embedR τ i.val (Nat.le_of_lt i.isLt)
  stepR := embedR (τ.steps i).chalR
  stepT₀ := (τ.steps i).comT₀
  stepT₁ := (τ.steps i).comT₁
  stepB := (τ.steps i).comB

/-- Extract the underlying relaxed CGVI pair from a cumulative state's KZG coefficients. -/
@[expose] def CumState.toRelaxedPair (c : CumState F t₀ t₁ tE l ιR Aux) :
    CGVIRelaxedPair F (Fin (t₀ + 1)) (Fin (t₁ + 1)) ιR (Fin l × Fin (tE + 1)) where
  u := c.u
  t₀ := c.comT₀.kzgCoeffs
  t₁ := c.comT₁.kzgCoeffs
  verifIn := c.verifIn
  slack jm := (c.comE jm.1).kzgCoeffs jm.2

/-- All cumulative AGM commitments in `c` have KZG form. -/
@[expose] def CumState.AllKZG (c : CumState F t₀ t₁ tE l ιR Aux) : Prop :=
  IsKZGRepr c.comT₀ ∧ IsKZGRepr c.comT₁ ∧ ∀ j, IsKZGRepr (c.comE j)

/-- Verifier acceptance predicate for the modified Protocol 3.3 (`main.tex:689-691`):
final KZG commitments match the accumulated commitments and the final opened witness satisfies
all homogenized polynomial constraints. -/
@[expose] def IPAccepts (S : GateCGVISystem F t₀ t₁ tE l ιR)
    (embedR : Ch₀ → ιR → F)
    (setup₀ : KZGSetup F G t₀ Aux) (setup₁ : KZGSetup F G t₁ Aux)
    (setupE : KZGSetup F G tE Aux) {N : ℕ}
    (τ : FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N) : Prop :=
  let finalCum := cumStateAt S.gateDeg embedR τ N le_rfl
  evalAGM setup₀ finalCum.comT₀ = kzgCommit setup₀ τ.finalT₀ ∧
  evalAGM setup₁ finalCum.comT₁ = kzgCommit setup₁ τ.finalT₁ ∧
  (∀ j, evalAGM setupE (finalCum.comE j) = kzgCommit setupE (τ.finalE j)) ∧
  S.toCGVISystem.SatisfiesRelaxed
    ⟨finalCum.u, τ.finalT₀, τ.finalT₁, finalCum.verifIn, fun jm => τ.finalE jm.1 jm.2⟩

/-- Final opening matches the AGM representations (no discrete-log / linear-relation break at the
final commitment check, `main.tex:749-754`). -/
@[expose] def FinalReprMatches (gateDeg : Fin l → ℕ) (embedR : Ch₀ → ιR → F) {N : ℕ}
    (τ : FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N) : Prop :=
  let finalCum := cumStateAt gateDeg embedR τ N le_rfl
  finalCum.comT₀ = kzgRepr τ.finalT₀ ∧
  finalCum.comT₁ = kzgRepr τ.finalT₁ ∧
  ∀ j, finalCum.comE j = kzgRepr (τ.finalE j)

/-- If `IPAccepts` holds while `FinalReprMatches` fails, then the prover has produced a nontrivial
linear relation among the group elements of one of the KZG setups (`main.tex:746-754`). -/
theorem exists_nontrivialLinearRelation_of_not_finalReprMatches
    (S : GateCGVISystem F t₀ t₁ tE l ιR) (embedR : Ch₀ → ιR → F)
    (setup₀ : KZGSetup F G t₀ Aux) (setup₁ : KZGSetup F G t₁ Aux)
    (setupE : KZGSetup F G tE Aux) {N : ℕ}
    {τ : FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N}
    (hacc : IPAccepts S embedR setup₀ setup₁ setupE τ)
    (hnot : ¬ FinalReprMatches S.gateDeg embedR τ) :
    (∃ v, IsNontrivialLinearRelation setup₀ v) ∨
    (∃ v, IsNontrivialLinearRelation setup₁ v) ∨
    (∃ v, IsNontrivialLinearRelation setupE v) := by
  rcases hacc with ⟨hT₀, hT₁, hE, _⟩
  by_cases h0 : (cumStateAt S.gateDeg embedR τ N le_rfl).comT₀ = kzgRepr τ.finalT₀
  · by_cases h1 : (cumStateAt S.gateDeg embedR τ N le_rfl).comT₁ = kzgRepr τ.finalT₁
    · right; right
      have hex : ∃ j, (cumStateAt S.gateDeg embedR τ N le_rfl).comE j ≠ kzgRepr (τ.finalE j) := by
        by_contra hall
        push Not at hall
        exact hnot ⟨h0, h1, hall⟩
      obtain ⟨j, hj⟩ := hex
      exact ⟨_, nontrivialLinearRelation_of_kzg_mismatch setupE (hE j) hj⟩
    · right; left
      exact ⟨_, nontrivialLinearRelation_of_kzg_mismatch setup₁ hT₁ h1⟩
  · left
    exact ⟨_, nontrivialLinearRelation_of_kzg_mismatch setup₀ hT₀ h0⟩

/-- Extracted KZG coefficients of the `B_{j, k}` commitments in a `FoldPrefix`. -/
@[expose] def FoldPrefix.crossCoeffs (pref : FoldPrefix F t₀ t₁ tE l ιR Aux) :
    Fin l × Fin (tE + 1) → ℕ → F :=
  fun jm k => (pref.stepB jm.1 k).kzgCoeffs jm.2

/-- Promoted relaxed CGVI pair corresponding to the KZG coefficients of `pref`'s step trace. -/
@[expose] def FoldPrefix.stepRelaxedPair (pref : FoldPrefix F t₀ t₁ tE l ιR Aux) :
    CGVIRelaxedPair F (Fin (t₀ + 1)) (Fin (t₁ + 1)) ιR (Fin l × Fin (tE + 1)) :=
  CGVISystem.promote pref.stepT₀.kzgCoeffs pref.stepT₁.kzgCoeffs pref.stepR

/-- Bad-challenge set `BadCh(τ)` for a folding prefix `pref` (`main.tex:712-736`), separating
Case 1 (failure of KZG form on `T_0`, `T_1`, or `E_j`/`B_{j,k}`) and Case 2 (failure of
Equation (A.1)). -/
noncomputable def badChFold [Fintype F] (S : GateCGVISystem F t₀ t₁ tE l ιR)
    (pref : FoldPrefix F t₀ t₁ tE l ιR Aux) : Finset F := by
  classical
  exact
    if ¬ (IsKZGRepr pref.cum.comT₀ ∧ IsKZGRepr pref.stepT₀) then
      Finset.univ.filter fun r : F => IsKZGRepr (pref.cum.comT₀ + r • pref.stepT₀)
    else if ¬ (IsKZGRepr pref.cum.comT₁ ∧ IsKZGRepr pref.stepT₁) then
      Finset.univ.filter fun r : F => IsKZGRepr (pref.cum.comT₁ + r • pref.stepT₁)
    else if hE : ∃ j : Fin l, ¬ (IsKZGRepr (pref.cum.comE j) ∧
        ∀ k ∈ Finset.Icc 1 (S.gateDeg j - 1), IsKZGRepr (pref.stepB j k)) then
      let j := Classical.choose hE
      Finset.univ.filter fun r : F =>
        IsKZGRepr (foldRepr (S.gateDeg j) (pref.cum.comE j) 0 (pref.stepB j) r)
    else if hPoly : ∃ jm : Fin l × Fin (tE + 1),
        foldLhsPoly S.toCGVISystem pref.cum.toRelaxedPair pref.stepRelaxedPair jm ≠
        foldRhsPoly S.toCGVISystem pref.cum.toRelaxedPair pref.stepRelaxedPair
          pref.crossCoeffs jm then
      let jm := Classical.choose hPoly
      Finset.univ.filter fun r : F =>
        (foldLhsPoly S.toCGVISystem pref.cum.toRelaxedPair pref.stepRelaxedPair jm).eval r =
        (foldRhsPoly S.toCGVISystem pref.cum.toRelaxedPair pref.stepRelaxedPair
          pref.crossCoeffs jm).eval r
    else
      ∅

/-- **Cardinality bound on `badChFold` (`main.tex:728-736`)**: if `1 ≤ D` and every gate degree
satisfies `S.gateDeg j ≤ D`, then `(badChFold S pref).card ≤ D` for every folding prefix `pref`. -/
theorem card_badChFold_le [Fintype F] (S : GateCGVISystem F t₀ t₁ tE l ιR)
    (pref : FoldPrefix F t₀ t₁ tE l ιR Aux) {D : ℕ} (hD1 : 1 ≤ D)
    (hD : ∀ j, S.gateDeg j ≤ D) :
    (badChFold S pref).card ≤ D := by
  classical
  unfold badChFold
  by_cases hT₀ : ¬ (IsKZGRepr pref.cum.comT₀ ∧ IsKZGRepr pref.stepT₀)
  · simp only [hT₀]
    exact (card_badCh_kzg_linear_le hT₀ _ fun _ hr => (Finset.mem_filter.mp hr).2).trans hD1
  · simp only [hT₀, ↓reduceIte]
    by_cases hT₁ : ¬ (IsKZGRepr pref.cum.comT₁ ∧ IsKZGRepr pref.stepT₁)
    · simp only [hT₁]
      exact (card_badCh_kzg_linear_le hT₁ _ fun _ hr => (Finset.mem_filter.mp hr).2).trans hD1
    · simp only [hT₁, ↓reduceIte]
      by_cases hE : ∃ j : Fin l, ¬ (IsKZGRepr (pref.cum.comE j) ∧
          ∀ k ∈ Finset.Icc 1 (S.gateDeg j - 1), IsKZGRepr (pref.stepB j k))
      · simp only [hE, ↓reduceDIte]
        let j := Classical.choose hE
        have hj : ¬ (IsKZGRepr (pref.cum.comE j) ∧ IsKZGRepr (0 : AGMRepr F tE Aux) ∧
            ∀ k ∈ Finset.Icc 1 (S.gateDeg j - 1), IsKZGRepr (pref.stepB j k)) := by
          intro h
          exact Classical.choose_spec hE ⟨h.1, h.2.2⟩
        exact (card_badCh_kzg_poly_le (S.gateDeg_pos j) hj _
          fun _ hr => (Finset.mem_filter.mp hr).2).trans (hD j)
      · simp only [hE, ↓reduceDIte]
        by_cases hPoly : ∃ jm : Fin l × Fin (tE + 1),
            foldLhsPoly S.toCGVISystem pref.cum.toRelaxedPair pref.stepRelaxedPair jm ≠
            foldRhsPoly S.toCGVISystem pref.cum.toRelaxedPair pref.stepRelaxedPair
              pref.crossCoeffs jm
        · simp only [hPoly, ↓reduceDIte]
          let jm := Classical.choose hPoly
          have hjm := Classical.choose_spec hPoly
          exact (card_badCh_eqA1_le S.toCGVISystem pref.cum.toRelaxedPair pref.stepRelaxedPair
            pref.crossCoeffs hjm _ fun _ hr => (Finset.mem_filter.mp hr).2).trans (hD jm.1)
        · simp only [hPoly, ↓reduceDIte, Finset.card_empty, Nat.zero_le]

/-- One step of the reverse induction (`main.tex:755-768`): if the folded cumulative state
`foldCumState S.gateDeg pref r` has all KZG-form commitments and satisfies all relaxed constraints,
and `r ∉ badChFold S pref`, then:
1. `pref.cum` has all KZG-form commitments and satisfies all relaxed constraints,
2. `pref.stepT₀` and `pref.stepT₁` have KZG form, and
3. the extracted step `(pref.stepT₀.kzgCoeffs, pref.stepT₁.kzgCoeffs, pref.stepR)` is valid for
   `IP_0`. -/
theorem reverse_step_of_not_mem_badChFold [Fintype F] (S : GateCGVISystem F t₀ t₁ tE l ιR)
    (pref : FoldPrefix F t₀ t₁ tE l ιR Aux) (r : F)
    (hkzg_out : (foldCumState S.gateDeg pref r).AllKZG)
    (hsat_out : S.toCGVISystem.SatisfiesRelaxed (foldCumState S.gateDeg pref r).toRelaxedPair)
    (hr : r ∉ badChFold S pref) :
    pref.cum.AllKZG ∧
    S.toCGVISystem.SatisfiesRelaxed pref.cum.toRelaxedPair ∧
    IsKZGRepr pref.stepT₀ ∧
    IsKZGRepr pref.stepT₁ ∧
    S.toCGVISystem.IsValid pref.stepT₀.kzgCoeffs pref.stepT₁.kzgCoeffs pref.stepR := by
  classical
  rcases hkzg_out with ⟨hkT₀, hkT₁, hkE⟩
  have hT₀ : IsKZGRepr pref.cum.comT₀ ∧ IsKZGRepr pref.stepT₀ := by
    by_contra hfail
    apply hr
    unfold badChFold
    simp only [hfail]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hkT₀⟩
  have hT₁ : IsKZGRepr pref.cum.comT₁ ∧ IsKZGRepr pref.stepT₁ := by
    by_contra hfail
    apply hr
    unfold badChFold
    have hnt0 : ¬ ¬ (IsKZGRepr pref.cum.comT₀ ∧ IsKZGRepr pref.stepT₀) := not_not.mpr hT₀
    simp only [hnt0, hfail, ↓reduceIte]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hkT₁⟩
  have hE : ∀ j : Fin l, IsKZGRepr (pref.cum.comE j) ∧
      ∀ k ∈ Finset.Icc 1 (S.gateDeg j - 1), IsKZGRepr (pref.stepB j k) := by
    by_contra hfail
    have hex : ∃ j : Fin l, ¬ (IsKZGRepr (pref.cum.comE j) ∧
        ∀ k ∈ Finset.Icc 1 (S.gateDeg j - 1), IsKZGRepr (pref.stepB j k)) := by
      push Not at hfail
      obtain ⟨j, hj⟩ := hfail
      exact ⟨j, fun h => by obtain ⟨k, hk, hnk⟩ := hj h.1; exact hnk (h.2 k hk)⟩
    apply hr
    unfold badChFold
    have hnt0 : ¬ ¬ (IsKZGRepr pref.cum.comT₀ ∧ IsKZGRepr pref.stepT₀) := not_not.mpr hT₀
    have hnt1 : ¬ ¬ (IsKZGRepr pref.cum.comT₁ ∧ IsKZGRepr pref.stepT₁) := not_not.mpr hT₁
    simp only [hnt0, hnt1, ↓reduceIte, hex, ↓reduceDIte]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hkE (Classical.choose hex)⟩
  have hnotE : ¬ ∃ j : Fin l, ¬ (IsKZGRepr (pref.cum.comE j) ∧
      ∀ k ∈ Finset.Icc 1 (S.gateDeg j - 1), IsKZGRepr (pref.stepB j k)) := by
    rintro ⟨j, hj⟩; exact hj (hE j)
  have hPoly : ∀ jm : Fin l × Fin (tE + 1),
      foldLhsPoly S.toCGVISystem pref.cum.toRelaxedPair pref.stepRelaxedPair jm =
      foldRhsPoly S.toCGVISystem pref.cum.toRelaxedPair pref.stepRelaxedPair
        pref.crossCoeffs jm := by
    by_contra hfail
    push Not at hfail
    apply hr
    unfold badChFold
    have hnt0 : ¬ ¬ (IsKZGRepr pref.cum.comT₀ ∧ IsKZGRepr pref.stepT₀) := not_not.mpr hT₀
    have hnt1 : ¬ ¬ (IsKZGRepr pref.cum.comT₁ ∧ IsKZGRepr pref.stepT₁) := not_not.mpr hT₁
    simp only [hnt0, hnt1, ↓reduceIte, hnotE, ↓reduceDIte, hfail]
    let jm := Classical.choose hfail
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
    rw [eval_foldLhsPoly, eval_foldRhsPoly]
    have hsat_jm := hsat_out jm
    have hslack_eq :
        (foldCumState S.gateDeg pref r).toRelaxedPair.slack jm =
          pref.cum.toRelaxedPair.slack jm +
            r ^ S.toCGVISystem.deg jm * pref.stepRelaxedPair.slack jm +
            ∑ k ∈ Finset.Icc 1 (S.toCGVISystem.deg jm - 1), r ^ k * pref.crossCoeffs jm k := by
      simp only [CumState.toRelaxedPair, foldCumState, foldRepr_kzgCoeffs, AGMRepr.zero_kzgCoeffs,
        Pi.zero_apply, mul_zero, FoldPrefix.stepRelaxedPair, CGVISystem.promote_slack,
        FoldPrefix.crossCoeffs, GateCGVISystem.toCGVISystem]
    have harg_eq :
        Option.elim' (pref.cum.toRelaxedPair.u + r * pref.stepRelaxedPair.u)
          (cgviAssign (pref.cum.toRelaxedPair.t₀ + r • pref.stepRelaxedPair.t₀)
            (pref.cum.toRelaxedPair.t₁ + r • pref.stepRelaxedPair.t₁)
            (pref.cum.toRelaxedPair.verifIn + r • pref.stepRelaxedPair.verifIn)) =
        Option.elim' (foldCumState S.gateDeg pref r).toRelaxedPair.u
          (cgviAssign (foldCumState S.gateDeg pref r).toRelaxedPair.t₀
            (foldCumState S.gateDeg pref r).toRelaxedPair.t₁
            (foldCumState S.gateDeg pref r).toRelaxedPair.verifIn) := by
      rfl
    rw [harg_eq, ← hslack_eq]
    exact hsat_jm
  have heq_parts : ∀ jm : Fin l × Fin (tE + 1),
      (eval (Option.elim' pref.cum.toRelaxedPair.u
          (cgviAssign pref.cum.toRelaxedPair.t₀ pref.cum.toRelaxedPair.t₁
            pref.cum.toRelaxedPair.verifIn))
          (homogenize (S.toCGVISystem.deg jm) (S.toCGVISystem.polys jm)) =
        pref.cum.toRelaxedPair.slack jm) ∧
      (eval (Option.elim' pref.stepRelaxedPair.u
          (cgviAssign pref.stepRelaxedPair.t₀ pref.stepRelaxedPair.t₁
            pref.stepRelaxedPair.verifIn))
          (homogenize (S.toCGVISystem.deg jm) (S.toCGVISystem.polys jm)) =
        pref.stepRelaxedPair.slack jm) := fun jm => by
    have h := (eqA1_iff_satisfied_and_crossTerms S.toCGVISystem pref.cum.toRelaxedPair
      pref.stepRelaxedPair pref.crossCoeffs jm).mp (hPoly jm)
    exact ⟨h.1, h.2.1⟩
  have hstep_sat : S.toCGVISystem.SatisfiesRelaxed pref.stepRelaxedPair :=
    fun jm => (heq_parts jm).2
  have hstep_valid :
      S.toCGVISystem.IsValid pref.stepT₀.kzgCoeffs pref.stepT₁.kzgCoeffs pref.stepR :=
    (S.toCGVISystem.satisfiesRelaxed_promote_iff _ _ _).mp hstep_sat
  exact ⟨⟨hT₀.1, hT₁.1, fun j => (hE j).1⟩, fun jm => (heq_parts jm).1, hT₀.2, hT₁.2, hstep_valid⟩

/-- **Reverse induction theorem (`main.tex:755-768`)**: if a complete AGM transcript `τ` is
accepted by `V`, has no final KZG representation mismatch, and avoids `badChFold` at every step
`i : Fin N`, then every step `i` has KZG-form commitments `(T_0^{(i)}, T_1^{(i)})` whose
extracted values form an accepted transcript for `IP_0`. -/
theorem reverse_induction_extract_valid [Fintype F]
    (S : GateCGVISystem F t₀ t₁ tE l ιR) (embedR : Ch₀ → ιR → F)
    (setup₀ : KZGSetup F G t₀ Aux) (setup₁ : KZGSetup F G t₁ Aux)
    (setupE : KZGSetup F G tE Aux) {N : ℕ}
    (τ : FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N)
    (hacc : IPAccepts S embedR setup₀ setup₁ setupE τ)
    (hmatch : FinalReprMatches S.gateDeg embedR τ)
    (hgood : ∀ i : Fin N, (τ.steps i).foldChal ∉ badChFold S (foldPrefixAt S.gateDeg embedR τ i)) :
    ∀ i : Fin N,
      IsKZGRepr (τ.steps i).comT₀ ∧
      IsKZGRepr (τ.steps i).comT₁ ∧
      S.toCGVISystem.IsValid (τ.steps i).comT₀.kzgCoeffs (τ.steps i).comT₁.kzgCoeffs
        (embedR (τ.steps i).chalR) := by
  have hinv : ∀ (d : ℕ) (k : ℕ) (hk : k ≤ N), N - k = d →
      (cumStateAt S.gateDeg embedR τ k hk).AllKZG ∧
      S.toCGVISystem.SatisfiesRelaxed (cumStateAt S.gateDeg embedR τ k hk).toRelaxedPair := by
    intro d
    induction d with
    | zero =>
      intro k hk hdiff
      have hkN : k = N := by omega
      subst hkN
      rcases hmatch with ⟨hm0, hm1, hmE⟩
      rcases hacc with ⟨_, _, _, hsat⟩
      refine ⟨⟨by rw [hm0]; rfl, by rw [hm1]; rfl, fun j => by rw [hmE j]; rfl⟩, ?_⟩
      intro jm
      have hsat_jm := hsat jm
      simpa only [CumState.toRelaxedPair, hm0, hm1, hmE, kzgRepr_kzgCoeffs] using hsat_jm
    | succ d ih =>
      intro k hk hdiff
      have hlt : k < N := by omega
      have hnext := ih (k + 1) hlt (by omega)
      have hstep := reverse_step_of_not_mem_badChFold S
        (foldPrefixAt S.gateDeg embedR τ ⟨k, hlt⟩)
        (τ.steps ⟨k, hlt⟩).foldChal
        hnext.1 hnext.2 (hgood ⟨k, hlt⟩)
      exact ⟨hstep.1, hstep.2.1⟩
  intro i
  have hnext := hinv (N - (i.val + 1)) (i.val + 1) i.isLt rfl
  have hstep := reverse_step_of_not_mem_badChFold S
    (foldPrefixAt S.gateDeg embedR τ i)
    (τ.steps i).foldChal
    hnext.1 hnext.2 (hgood i)
  exact ⟨hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2⟩

end ProtocolMechanics

/-! ### Part 3: Main Appendix A Knowledge Soundness Theorem (`main.tex:663-772`) -/

section MainTheorem

variable {F G Ch₀ ιR Aux Stmt Wit : Type}
  [Field F] [Fintype F] [AddCommGroup G] [Module F G]
  [Fintype Ch₀] [Nonempty Ch₀]
  {t₀ t₁ tE l : ℕ}

/-- Combined state-restoration query type for Protocol `IP`: either an `IP_0` partial trace
commitment `[T̄_0]` (receiving `Ch₀`) or a folding prefix `FoldPrefix` (receiving `F`). -/
abbrev IPQuery (F : Type) [Zero F] (t₀ t₁ tE l : ℕ) (ιR Aux : Type) : Type :=
  AGMRepr F t₀ Aux ⊕ FoldPrefix F t₀ t₁ tE l ιR Aux

/-- Challenge response type for each query in `IPQuery`. -/
@[reducible, expose] def IPChalSpec (F Ch₀ : Type) [Zero F] (t₀ t₁ tE l : ℕ) (ιR Aux : Type) :
    IPQuery F t₀ t₁ tE l ιR Aux → Type
  | .inl _ => Ch₀
  | .inr _ => F

instance instFintypeIPChalSpec (q : IPQuery F t₀ t₁ tE l ιR Aux) :
    Fintype (IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux q) :=
  match q with
  | .inl _ => inferInstanceAs (Fintype Ch₀)
  | .inr _ => inferInstanceAs (Fintype F)

instance instNonemptyIPChalSpec (q : IPQuery F t₀ t₁ tE l ιR Aux) :
    Nonempty (IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux q) :=
  match q with
  | .inl _ => inferInstanceAs (Nonempty Ch₀)
  | .inr _ => inferInstanceAs (Nonempty F)

/-- Combined bad-challenge family for `IP` (`main.tex:701-736`):
on an `IP_0` query `[T̄_0]`, returns `badCh₀ T_0` if `[T̄_0]` has KZG form (else `∅`);
on a folding query `pref`, returns `badChFold S pref`. -/
noncomputable def badChIP (S : GateCGVISystem F t₀ t₁ tE l ιR)
    (badCh₀ : (Fin (t₀ + 1) → F) → Finset Ch₀) :
    (q : IPQuery F t₀ t₁ tE l ιR Aux) → Finset (IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux q)
  | .inl comT₀ => by
    classical
    exact if IsKZGRepr comT₀ then badCh₀ comT₀.kzgCoeffs else ∅
  | .inr pref => badChFold S pref

/-- Every challenge used in `τ` (`R^{(i)}` and `r^{(i)}`) was issued by the state-restoration
oracle in `log` for the corresponding partial transcript. -/
@[expose] def TranscriptMatchesOracleLog (gateDeg : Fin l → ℕ) (embedR : Ch₀ → ιR → F) {N : ℕ}
    (τ : FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N)
    (log : List (Sigma (IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux))) : Prop :=
  ∀ i : Fin N,
    (⟨Sum.inl (τ.steps i).comT₀, (τ.steps i).chalR⟩ ∈ log) ∧
    (⟨Sum.inr (foldPrefixAt gateDeg embedR τ i), (τ.steps i).foldChal⟩ ∈ log)

/-- Straight-line AGM extractor `e` (`main.tex:737-742`): at each step `i`, if `[T̄_0^{(i)}]` and
`[T̄_1^{(i)}]` have KZG form, applies `e₀` to the extracted `IP_0` transcript; otherwise returns
`none`. -/
noncomputable def foldExtractor
    (e₀ : Stmt → (Fin (t₀ + 1) → F) → Ch₀ → (Fin (t₁ + 1) → F) → Wit) {N : ℕ}
    (xs : Fin N → Stmt) (τ : FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N) :
    Fin N → Option Wit := by
  classical
  exact fun i =>
    if IsKZGRepr (τ.steps i).comT₀ ∧ IsKZGRepr (τ.steps i).comT₁ then
      some (e₀ (xs i) (τ.steps i).comT₀.kzgCoeffs (τ.steps i).chalR (τ.steps i).comT₁.kzgCoeffs)
    else
      none

/-- Cumulative relation `R^{cml}` (`main.tex:694`): every instance `x_i` has a valid extracted
witness `w_i` with `Rel (xs i) w_i`. -/
@[expose] def CumRelSatisfied (Rel : Stmt → Wit → Prop) {N : ℕ}
    (xs : Fin N → Stmt) (ws : Fin N → Option Wit) : Prop :=
  ∀ i : Fin N, ∃ w : Wit, ws i = some w ∧ Rel (xs i) w

/-- Per-step `IP_0` extraction failure event at coordinate `i` (`main.tex:682`): step `i` yields
an accepted `IP_0` transcript with `R^{(i)} ∉ badCh₀`, yet `e₀` fails to extract a valid witness
for `xs i`. -/
@[expose] def StepIP0ExtractFails (S : GateCGVISystem F t₀ t₁ tE l ιR)
    (embedR : Ch₀ → ιR → F) (badCh₀ : (Fin (t₀ + 1) → F) → Finset Ch₀)
    (Rel : Stmt → Wit → Prop)
    (e₀ : Stmt → (Fin (t₀ + 1) → F) → Ch₀ → (Fin (t₁ + 1) → F) → Wit) {N : ℕ}
    (xs : Fin N → Stmt) (i : Fin N)
    (τ : FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N) : Prop :=
  S.toCGVISystem.IsValid (τ.steps i).comT₀.kzgCoeffs (τ.steps i).comT₁.kzgCoeffs
    (embedR (τ.steps i).chalR) ∧
  (τ.steps i).chalR ∉ badCh₀ (τ.steps i).comT₀.kzgCoeffs ∧
  ¬ Rel (xs i) (e₀ (xs i) (τ.steps i).comT₀.kzgCoeffs (τ.steps i).chalR
    (τ.steps i).comT₁.kzgCoeffs)

/-- Shared helper: per-query bad-challenge density of `badChIP` is bounded by `ε`. -/
private lemma badChIP_density_le (S : GateCGVISystem F t₀ t₁ tE l ιR)
    (badCh₀ : (Fin (t₀ + 1) → F) → Finset Ch₀) {ε : ℝ≥0∞}
    (hbad₀ : ∀ t₀, ((badCh₀ t₀).card : ℝ≥0∞) ≤ ε * Fintype.card Ch₀)
    (hdeg_eps : ∀ j, (S.gateDeg j : ℝ≥0∞) ≤ ε * Fintype.card F)
    (hone_eps : (1 : ℝ≥0∞) ≤ ε * Fintype.card F) :
    ∀ τ : IPQuery F t₀ t₁ tE l ιR Aux,
      ((badChIP S badCh₀ τ).card : ℝ≥0∞) *
        (Fintype.card (IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux τ) : ℝ≥0∞)⁻¹ ≤ ε := by
  intro τ
  cases τ with
  | inl comT₀ =>
    have hpos : (Fintype.card Ch₀ : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := Ch₀)
    have hne_top : (Fintype.card Ch₀ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    change ((badChIP S badCh₀ (Sum.inl comT₀)).card : ℝ≥0∞) * (Fintype.card Ch₀ : ℝ≥0∞)⁻¹ ≤ ε
    dsimp only [badChIP]
    split_ifs
    · calc
        ((badCh₀ comT₀.kzgCoeffs).card : ℝ≥0∞) * (Fintype.card Ch₀ : ℝ≥0∞)⁻¹
            ≤ (ε * Fintype.card Ch₀) * (Fintype.card Ch₀ : ℝ≥0∞)⁻¹ :=
          mul_le_mul' (hbad₀ _) le_rfl
        _ = ε := by rw [mul_assoc, ENNReal.mul_inv_cancel hpos hne_top, mul_one]
    · simp
  | inr pref =>
    have hpos : (Fintype.card F : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := F)
    have hne_top : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    let D : ℕ := max 1 (Finset.univ.sup S.gateDeg)
    have hD1 : 1 ≤ D := le_max_left _ _
    have hDj : ∀ j, S.gateDeg j ≤ D := fun j =>
      (Finset.le_sup (f := S.gateDeg) (Finset.mem_univ j)).trans (le_max_right _ _)
    have hcard : (badChFold S pref).card ≤ D := card_badChFold_le S pref hD1 hDj
    have hDeps : (D : ℝ≥0∞) ≤ ε * Fintype.card F := by
      have hsup : ((Finset.univ.sup S.gateDeg : ℕ) : ℝ≥0∞) ≤ ε * Fintype.card F := by
        by_cases hl : l = 0
        · subst hl; simp
        · have hne : (Finset.univ : Finset (Fin l)).Nonempty :=
            ⟨⟨0, Nat.pos_of_ne_zero hl⟩, Finset.mem_univ _⟩
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup _ hne S.gateDeg
          rw [hj]
          exact hdeg_eps j
      rcases le_total 1 (Finset.univ.sup S.gateDeg) with h | h
      · have hD : D = Finset.univ.sup S.gateDeg := max_eq_right h
        rw [hD]
        exact hsup
      · have hD : D = 1 := max_eq_left h
        rw [hD, Nat.cast_one]
        exact hone_eps
    change ((badChFold S pref).card : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤ ε
    calc
      ((badChFold S pref).card : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹
          ≤ (D : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ :=
        mul_le_mul' (Nat.cast_le.mpr hcard) le_rfl
      _ ≤ (ε * Fintype.card F) * (Fintype.card F : ℝ≥0∞)⁻¹ :=
        mul_le_mul' hDeps le_rfl
      _ = ε := by rw [mul_assoc, ENNReal.mul_inv_cancel hpos hne_top, mul_one]

omit [Fintype Ch₀] [Nonempty Ch₀] in
/-- Shared helper: on good oracle logs, acceptance + extraction failure implies either a final
representation mismatch (DLog break) or `StepIP0ExtractFails` at some index `i : Fin N`. -/
private lemma goodLog_extractFail_imp (S : GateCGVISystem F t₀ t₁ tE l ιR)
    (embedR : Ch₀ → ιR → F)
    (setup₀ : KZGSetup F G t₀ Aux) (setup₁ : KZGSetup F G t₁ Aux)
    (setupE : KZGSetup F G tE Aux)
    (Rel : Stmt → Wit → Prop) (badCh₀ : (Fin (t₀ + 1) → F) → Finset Ch₀)
    (e₀ : Stmt → (Fin (t₀ + 1) → F) → Ch₀ → (Fin (t₁ + 1) → F) → Wit) {N : ℕ}
    (xs : Fin N → Stmt)
    {τ : FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N}
    {log : List (Sigma (IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux))}
    (hacc : IPAccepts S embedR setup₀ setup₁ setupE τ)
    (hlog : TranscriptMatchesOracleLog S.gateDeg embedR τ log)
    (hfail : ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs τ))
    (hnobad : NoBadOnLog (badChIP S badCh₀) log) :
    (IPAccepts S embedR setup₀ setup₁ setupE τ ∧ ¬ FinalReprMatches S.gateDeg embedR τ) ∨
    ∃ i : Fin N, StepIP0ExtractFails S embedR badCh₀ Rel e₀ xs i τ := by
  classical
  by_cases hmatch : FinalReprMatches S.gateDeg embedR τ
  · right
    have hgood_fold : ∀ i : Fin N,
        (τ.steps i).foldChal ∉ badChFold S (foldPrefixAt S.gateDeg embedR τ i) :=
      fun i => hnobad ⟨Sum.inr (foldPrefixAt S.gateDeg embedR τ i), (τ.steps i).foldChal⟩
        (hlog i).2
    have hextr := reverse_induction_extract_valid S embedR setup₀ setup₁ setupE τ
      hacc hmatch hgood_fold
    have hex_fail : ∃ i : Fin N,
        ¬ Rel (xs i) (e₀ (xs i) (τ.steps i).comT₀.kzgCoeffs (τ.steps i).chalR
          (τ.steps i).comT₁.kzgCoeffs) := by
      by_contra hall
      push Not at hall
      apply hfail
      intro i
      have hi := hextr i
      refine ⟨e₀ (xs i) (τ.steps i).comT₀.kzgCoeffs (τ.steps i).chalR
        (τ.steps i).comT₁.kzgCoeffs, ?_, hall i⟩
      simp [foldExtractor, hi.1, hi.2.1]
    obtain ⟨i, hrel_fail⟩ := hex_fail
    have hi := hextr i
    have hR_notbad : (τ.steps i).chalR ∉ badCh₀ (τ.steps i).comT₀.kzgCoeffs := by
      have hnbi := hnobad ⟨Sum.inl (τ.steps i).comT₀, (τ.steps i).chalR⟩ (hlog i).1
      simpa [badChIP, hi.1] using hnbi
    exact ⟨i, hi.2.2, hR_notbad, hrel_fail⟩
  · exact Or.inl ⟨hacc, hmatch⟩

/-- **Main Theorem of Appendix A (`main.tex:663-696`, repaired general `q`-query SR-WEE knowledge
soundness bound)**:
Let `IP_0` have bad-challenge sets `badCh₀` with density `≤ ε`, let every constraint gate have
degree `d_j ≤ ε * |F|` (with `1 ≤ ε * |F|`), let `p_fail` bound each step's `IP_0` extraction
failure probability on accepted non-bad transcripts, and let `p_dlog` bound the probability that
the prover produces a final commitment mismatch (yielding a nontrivial linear relation via
`exists_nontrivialLinearRelation_of_not_finalReprMatches`).
Then for any `q`-query state-restoration AGM prover `P`, the probability of outputting an accepted
oracle-consistent transcript whose extracted tuple fails `R^{cml}` is at most
`q * ε + N * p_fail + p_dlog`. -/
theorem appendixA_sr_wee_knowledge_soundness
    (S : GateCGVISystem F t₀ t₁ tE l ιR) (embedR : Ch₀ → ιR → F)
    (setup₀ : KZGSetup F G t₀ Aux) (setup₁ : KZGSetup F G t₁ Aux)
    (setupE : KZGSetup F G tE Aux)
    (Rel : Stmt → Wit → Prop)
    (badCh₀ : (Fin (t₀ + 1) → F) → Finset Ch₀)
    (e₀ : Stmt → (Fin (t₀ + 1) → F) → Ch₀ → (Fin (t₁ + 1) → F) → Wit)
    {N q : ℕ} (xs : Fin N → Stmt)
    (P : ProbOracleComp (IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux)
      (FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N))
    (hq : P.IsQueryBounded q)
    {ε p_fail p_dlog : ℝ≥0∞}
    (hbad₀ : ∀ t₀, ((badCh₀ t₀).card : ℝ≥0∞) ≤ ε * Fintype.card Ch₀)
    (hdeg_eps : ∀ j, (S.gateDeg j : ℝ≥0∞) ≤ ε * Fintype.card F)
    (hone_eps : (1 : ℝ≥0∞) ≤ ε * Fintype.card F)
    (hpfail : ∀ i : Fin N,
      (ProbOracleComp.runWith
        (srHandler (Chal := IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux)) P []).toOuterMeasure
        {x | StepIP0ExtractFails S embedR badCh₀ Rel e₀ xs i x.1} ≤ p_fail)
    (hdlog :
      (ProbOracleComp.runWith
        (srHandler (Chal := IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux)) P []).toOuterMeasure
        {x | IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
          ¬ FinalReprMatches S.gateDeg embedR x.1} ≤ p_dlog) :
    (ProbOracleComp.runWith
      (srHandler (Chal := IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux)) P []).toOuterMeasure
      {x | IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
        TranscriptMatchesOracleLog S.gateDeg embedR x.1 x.2 ∧
        ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs x.1)} ≤
      (q : ℝ≥0∞) * ε + (N : ℝ≥0∞) * p_fail + p_dlog := by
  let μ := ProbOracleComp.runWith (srHandler (Chal := IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux)) P []
  have hgt := gt_theorem1_sr_soundness (badChIP S badCh₀)
    (badChIP_density_le S badCh₀ hbad₀ hdeg_eps hone_eps) P hq
    (fun x => IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
      TranscriptMatchesOracleLog S.gateDeg embedR x.1 x.2 ∧
      ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs x.1))
  let Ω := FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N ×
    List (Sigma (IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux))
  have hsub :
      {x : Ω | (IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
            TranscriptMatchesOracleLog S.gateDeg embedR x.1 x.2 ∧
            ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs x.1)) ∧
          NoBadOnLog (badChIP S badCh₀) x.2} ⊆
      {x : Ω | IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
          ¬ FinalReprMatches S.gateDeg embedR x.1} ∪
      ⋃ i : Fin N, {x : Ω | StepIP0ExtractFails S embedR badCh₀ Rel e₀ xs i x.1} := by
    rintro ⟨τ, log⟩ ⟨⟨hacc, hlog, hfail⟩, hnobad⟩
    rcases goodLog_extractFail_imp S embedR setup₀ setup₁ setupE Rel badCh₀ e₀ xs
      hacc hlog hfail hnobad with hdl | ⟨i, hi⟩
    · exact Or.inl hdl
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hunion :
      μ.toOuterMeasure
        (⋃ i : Fin N, {x : Ω | StepIP0ExtractFails S embedR badCh₀ Rel e₀ xs i x.1}) ≤
        (N : ℝ≥0∞) * p_fail := by
    calc
      μ.toOuterMeasure
          (⋃ i : Fin N, {x : Ω | StepIP0ExtractFails S embedR badCh₀ Rel e₀ xs i x.1})
          ≤ ∑' i : Fin N,
              μ.toOuterMeasure {x : Ω | StepIP0ExtractFails S embedR badCh₀ Rel e₀ xs i x.1} :=
        MeasureTheory.measure_iUnion_le _
      _ = ∑ i : Fin N,
            μ.toOuterMeasure {x : Ω | StepIP0ExtractFails S embedR badCh₀ Rel e₀ xs i x.1} :=
        tsum_fintype _
      _ ≤ ∑ _ : Fin N, p_fail := Finset.sum_le_sum fun i _ => hpfail i
      _ = (N : ℝ≥0∞) * p_fail := by simp
  have hgood_le :
      μ.toOuterMeasure
        {x : Ω | (IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
              TranscriptMatchesOracleLog S.gateDeg embedR x.1 x.2 ∧
              ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs x.1)) ∧
            NoBadOnLog (badChIP S badCh₀) x.2} ≤
        p_dlog + (N : ℝ≥0∞) * p_fail :=
    ((MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub).trans
      (MeasureTheory.measure_union_le _ _)).trans (add_le_add hdlog hunion)
  calc
    μ.toOuterMeasure
        {x : Ω | IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
          TranscriptMatchesOracleLog S.gateDeg embedR x.1 x.2 ∧
          ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs x.1)}
        ≤ (q : ℝ≥0∞) * ε + (p_dlog + (N : ℝ≥0∞) * p_fail) := hgt.trans (add_le_add le_rfl hgood_le)
    _ = (q : ℝ≥0∞) * ε + (N : ℝ≥0∞) * p_fail + p_dlog := by ring

/-- **Paper-bound specialization (`main.tex:695`)**: when `q ≤ 2 * N + 1` (covering every
non-rewinding `2 * N`-query prover) and the joint `IP_0` extraction failure event across all `N`
steps has probability at most `p_fail`, we recover the exact bound `(2N + 1) * ε + p_fail + p_dlog`.
-/
theorem appendixA_sr_wee_knowledge_soundness_paper_bound
    (S : GateCGVISystem F t₀ t₁ tE l ιR) (embedR : Ch₀ → ιR → F)
    (setup₀ : KZGSetup F G t₀ Aux) (setup₁ : KZGSetup F G t₁ Aux)
    (setupE : KZGSetup F G tE Aux)
    (Rel : Stmt → Wit → Prop)
    (badCh₀ : (Fin (t₀ + 1) → F) → Finset Ch₀)
    (e₀ : Stmt → (Fin (t₀ + 1) → F) → Ch₀ → (Fin (t₁ + 1) → F) → Wit)
    {N q : ℕ} (hq_le : q ≤ 2 * N + 1) (xs : Fin N → Stmt)
    (P : ProbOracleComp (IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux)
      (FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N))
    (hq : P.IsQueryBounded q)
    {ε p_fail p_dlog : ℝ≥0∞}
    (hbad₀ : ∀ t₀, ((badCh₀ t₀).card : ℝ≥0∞) ≤ ε * Fintype.card Ch₀)
    (hdeg_eps : ∀ j, (S.gateDeg j : ℝ≥0∞) ≤ ε * Fintype.card F)
    (hone_eps : (1 : ℝ≥0∞) ≤ ε * Fintype.card F)
    (hpfail_joint :
      (ProbOracleComp.runWith
        (srHandler (Chal := IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux)) P []).toOuterMeasure
        {x | ∃ i : Fin N, StepIP0ExtractFails S embedR badCh₀ Rel e₀ xs i x.1} ≤ p_fail)
    (hdlog :
      (ProbOracleComp.runWith
        (srHandler (Chal := IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux)) P []).toOuterMeasure
        {x | IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
          ¬ FinalReprMatches S.gateDeg embedR x.1} ≤ p_dlog) :
    (ProbOracleComp.runWith
      (srHandler (Chal := IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux)) P []).toOuterMeasure
      {x | IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
        TranscriptMatchesOracleLog S.gateDeg embedR x.1 x.2 ∧
        ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs x.1)} ≤
      ((2 * N + 1 : ℕ) : ℝ≥0∞) * ε + p_fail + p_dlog := by
  let μ := ProbOracleComp.runWith (srHandler (Chal := IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux)) P []
  have hgt := gt_theorem1_sr_soundness (badChIP S badCh₀)
    (badChIP_density_le S badCh₀ hbad₀ hdeg_eps hone_eps) P hq
    (fun x => IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
      TranscriptMatchesOracleLog S.gateDeg embedR x.1 x.2 ∧
      ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs x.1))
  let Ω := FoldingTranscript F Ch₀ t₀ t₁ tE l Aux N ×
    List (Sigma (IPChalSpec F Ch₀ t₀ t₁ tE l ιR Aux))
  have hsub :
      {x : Ω | (IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
            TranscriptMatchesOracleLog S.gateDeg embedR x.1 x.2 ∧
            ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs x.1)) ∧
          NoBadOnLog (badChIP S badCh₀) x.2} ⊆
      {x : Ω | IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
          ¬ FinalReprMatches S.gateDeg embedR x.1} ∪
      {x : Ω | ∃ i : Fin N, StepIP0ExtractFails S embedR badCh₀ Rel e₀ xs i x.1} := by
    rintro ⟨τ, log⟩ ⟨⟨hacc, hlog, hfail⟩, hnobad⟩
    exact goodLog_extractFail_imp S embedR setup₀ setup₁ setupE Rel badCh₀ e₀ xs
      hacc hlog hfail hnobad
  have hgood_le :
      μ.toOuterMeasure
        {x : Ω | (IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
              TranscriptMatchesOracleLog S.gateDeg embedR x.1 x.2 ∧
              ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs x.1)) ∧
            NoBadOnLog (badChIP S badCh₀) x.2} ≤ p_dlog + p_fail :=
    ((MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub).trans
      (MeasureTheory.measure_union_le _ _)).trans (add_le_add hdlog hpfail_joint)
  have hq_mul : (q : ℝ≥0∞) * ε ≤ ((2 * N + 1 : ℕ) : ℝ≥0∞) * ε :=
    mul_le_mul' (Nat.cast_le.mpr hq_le) le_rfl
  calc
    μ.toOuterMeasure
        {x : Ω | IPAccepts S embedR setup₀ setup₁ setupE x.1 ∧
          TranscriptMatchesOracleLog S.gateDeg embedR x.1 x.2 ∧
          ¬ CumRelSatisfied Rel xs (foldExtractor e₀ xs x.1)}
        ≤ (q : ℝ≥0∞) * ε + (p_dlog + p_fail) := hgt.trans (add_le_add le_rfl hgood_le)
    _ ≤ ((2 * N + 1 : ℕ) : ℝ≥0∞) * ε + (p_dlog + p_fail) := add_le_add hq_mul le_rfl
    _ = ((2 * N + 1 : ℕ) : ℝ≥0∞) * ε + p_fail + p_dlog := by ring

end MainTheorem

/-! ### Part 4: Asymptotic `Negligible` Form (`main.tex:695`) -/

/-- **Asymptotic sr-wee soundness error (`main.tex:695`)**: for any security-parameter family of
KZG/AGM folding protocols whose discrete-log / linear-relation break probability is bounded by a
`Cslib.Crypto.Negligible` function `negl : ℕ → NNReal`, there exists a negligible function `ν`
bounding the state-restoration extraction failure probability at every security parameter `lam` by
`q lam * ε lam + N lam * p_fail lam + ν lam`. -/
theorem appendixA_sr_wee_knowledge_soundness_asymptotic
    (F G Ch₀ ιR Aux Stmt Wit : ℕ → Type)
    [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    [∀ k, AddCommGroup (G k)] [∀ k, Module (F k) (G k)]
    [∀ k, Fintype (Ch₀ k)] [∀ k, Nonempty (Ch₀ k)]
    (t₀ t₁ tE l N q : ℕ → ℕ)
    (S : ∀ k, GateCGVISystem (F k) (t₀ k) (t₁ k) (tE k) (l k) (ιR k))
    (embedR : ∀ k, Ch₀ k → ιR k → F k)
    (setup₀ : ∀ k, KZGSetup (F k) (G k) (t₀ k) (Aux k))
    (setup₁ : ∀ k, KZGSetup (F k) (G k) (t₁ k) (Aux k))
    (setupE : ∀ k, KZGSetup (F k) (G k) (tE k) (Aux k))
    (Rel : ∀ k, Stmt k → Wit k → Prop)
    (badCh₀ : ∀ k, (Fin (t₀ k + 1) → F k) → Finset (Ch₀ k))
    (e₀ : ∀ k, Stmt k → (Fin (t₀ k + 1) → F k) → Ch₀ k → (Fin (t₁ k + 1) → F k) → Wit k)
    (xs : ∀ k, Fin (N k) → Stmt k)
    (P : ∀ k, ProbOracleComp (IPChalSpec (F k) (Ch₀ k) (t₀ k) (t₁ k) (tE k) (l k) (ιR k) (Aux k))
      (FoldingTranscript (F k) (Ch₀ k) (t₀ k) (t₁ k) (tE k) (l k) (Aux k) (N k)))
    (hq : ∀ k, (P k).IsQueryBounded (q k))
    (ε p_fail : ℕ → ℝ≥0∞) (negl : ℕ → NNReal) (hnegl : Cslib.Crypto.Negligible negl)
    (hbad₀ : ∀ k t, ((badCh₀ k t).card : ℝ≥0∞) ≤ ε k * Fintype.card (Ch₀ k))
    (hdeg_eps : ∀ k j, ((S k).gateDeg j : ℝ≥0∞) ≤ ε k * Fintype.card (F k))
    (hone_eps : ∀ k, (1 : ℝ≥0∞) ≤ ε k * Fintype.card (F k))
    (hpfail : ∀ k (i : Fin (N k)),
      (ProbOracleComp.runWith
        (srHandler (Chal := IPChalSpec (F k) (Ch₀ k) (t₀ k) (t₁ k) (tE k) (l k) (ιR k) (Aux k)))
        (P k) []).toOuterMeasure
        {x | StepIP0ExtractFails (S k) (embedR k) (badCh₀ k) (Rel k) (e₀ k) (xs k) i x.1} ≤
        p_fail k)
    (hdlog : ∀ k,
      (ProbOracleComp.runWith
        (srHandler (Chal := IPChalSpec (F k) (Ch₀ k) (t₀ k) (t₁ k) (tE k) (l k) (ιR k) (Aux k)))
        (P k) []).toOuterMeasure
        {x | IPAccepts (S k) (embedR k) (setup₀ k) (setup₁ k) (setupE k) x.1 ∧
          ¬ FinalReprMatches (S k).gateDeg (embedR k) x.1} ≤ (negl k : ℝ≥0∞)) :
    ∃ ν : ℕ → NNReal, Cslib.Crypto.Negligible ν ∧ ∀ k,
      (ProbOracleComp.runWith
        (srHandler (Chal := IPChalSpec (F k) (Ch₀ k) (t₀ k) (t₁ k) (tE k) (l k) (ιR k) (Aux k)))
        (P k) []).toOuterMeasure
        {x | IPAccepts (S k) (embedR k) (setup₀ k) (setup₁ k) (setupE k) x.1 ∧
          TranscriptMatchesOracleLog (S k).gateDeg (embedR k) x.1 x.2 ∧
          ¬ CumRelSatisfied (Rel k) (xs k) (foldExtractor (e₀ k) (xs k) x.1)} ≤
        (q k : ℝ≥0∞) * ε k + (N k : ℝ≥0∞) * p_fail k + (ν k : ℝ≥0∞) :=
  ⟨negl, hnegl, fun k =>
    appendixA_sr_wee_knowledge_soundness (S k) (embedR k) (setup₀ k) (setup₁ k) (setupE k)
      (Rel k) (badCh₀ k) (e₀ k) (xs k) (P k) (hq k) (hbad₀ k) (hdeg_eps k) (hone_eps k)
      (hpfail k) (hdlog k)⟩

/-! ### Part 4: Joint Non-Vacuity Witness -/

/-- **Intended-domain joint non-vacuity witness for `appendixA_sr_wee_knowledge_soundness`**:
constructs a concrete non-degenerate quadratic (`d = 2`) `GateCGVISystem` over a prime field of
order `7` (`ZMod 7`) with `N = 2` folded instances, `t₀ = t₁ = tE = 1`, auxiliary group element
`Aux = Unit`, `KZGSetup` (`gen = 1`, `secret = 3`), nontrivial challenge space, `ε = 2 / 7`,
and a concrete transcript satisfying `IPAccepts`, `FinalReprMatches`, and zero bad folding
challenges simultaneously. -/
theorem knowledgeSoundness_nonvacuous_witness :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (S : GateCGVISystem F 1 1 1 1 (Fin 1))
      (setup : KZGSetup F F 1 Unit)
      (badCh₀ : (Fin 2 → F) → Finset F)
      (ε : ℝ≥0∞),
      Fintype.card F = 7 ∧
      (∀ j, S.gateDeg j = 2) ∧
      (∀ t₀, ((badCh₀ t₀).card : ℝ≥0∞) ≤ ε * Fintype.card F) ∧
      (∀ j, (S.gateDeg j : ℝ≥0∞) ≤ ε * Fintype.card F) ∧
      ((1 : ℝ≥0∞) ≤ ε * Fintype.card F) ∧
      (ε < 1) ∧
      ∃ (τ : FoldingTranscript F F 1 1 1 1 Unit 2),
        IPAccepts S (fun c (_ : Fin 1) => c) setup setup setup τ ∧
        FinalReprMatches S.gateDeg (fun c (_ : Fin 1) => c) τ ∧
        (∀ i : Fin 2, (τ.steps i).foldChal ∉
          badChFold S (foldPrefixAt S.gateDeg (fun c (_ : Fin 1) => c) τ i)) ∧
        (τ.steps 0).comT₀.kzgCoeffs 0 ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let poly : MvPolynomial (Fin 2 ⊕ Fin 2 ⊕ Fin 1) (ZMod 7) :=
    X (Sum.inr (Sum.inl 0)) - X (Sum.inl 0) * X (Sum.inr (Sum.inr 0))
  have hdeg_poly : poly.totalDegree ≤ 2 := by
    have hX (v : Fin 2 ⊕ Fin 2 ⊕ Fin 1) :
        (X v : MvPolynomial (Fin 2 ⊕ Fin 2 ⊕ Fin 1) (ZMod 7)).totalDegree ≤ 1 := by
      rw [X]
      exact (totalDegree_monomial_le (Finsupp.single v 1) (1 : ZMod 7)).trans (by simp)
    have hmul : (X (Sum.inl 0) * X (Sum.inr (Sum.inr 0)) :
        MvPolynomial (Fin 2 ⊕ Fin 2 ⊕ Fin 1) (ZMod 7)).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans
        (by have h1 := hX (Sum.inl 0); have h2 := hX (Sum.inr (Sum.inr 0)); omega)
    have hneg : (-(X (Sum.inl 0) * X (Sum.inr (Sum.inr 0)) :
        MvPolynomial (Fin 2 ⊕ Fin 2 ⊕ Fin 1) (ZMod 7))).totalDegree ≤ 2 := by
      have heq : -(X (Sum.inl 0) * X (Sum.inr (Sum.inr 0)) :
          MvPolynomial (Fin 2 ⊕ Fin 2 ⊕ Fin 1) (ZMod 7)) =
          C (-1 : ZMod 7) * (X (Sum.inl 0) * X (Sum.inr (Sum.inr 0))) := by simp
      rw [heq]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hmul)
    rw [show poly = X (Sum.inr (Sum.inl 0)) +
        (-(X (Sum.inl 0) * X (Sum.inr (Sum.inr 0)))) from sub_eq_add_neg _ _]
    exact (totalDegree_add _ _).trans (max_le ((hX _).trans (by decide)) hneg)
  let S : GateCGVISystem (ZMod 7) 1 1 1 1 (Fin 1) := {
    polys := fun _ => poly
    gateDeg := fun _ => 2
    gateDeg_pos := fun _ => by decide
    totalDegree_le := fun _ _ => hdeg_poly
  }
  let setup : KZGSetup (ZMod 7) (ZMod 7) 1 Unit := ⟨1, 3, fun _ => 5⟩
  let badCh₀ : (Fin 2 → ZMod 7) → Finset (ZMod 7) := fun _ => {0}
  let ε : ℝ≥0∞ := (2 : ℝ≥0∞) / 7
  have hcard7 : (Fintype.card (ZMod 7) : ℝ≥0∞) = 7 := by simp [ZMod.card]
  have heps_mul : ε * Fintype.card (ZMod 7) = 2 := by
    rw [hcard7]
    simp only [ε, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (7 : ℝ≥0∞) ≠ 0)
      (by norm_num : (7 : ℝ≥0∞) ≠ ⊤), mul_one]
  let t₀0 : Fin 2 → ZMod 7 := ![2, 0]
  let t₁0 : Fin 2 → ZMod 7 := ![6, 0]
  let R0 : ZMod 7 := 3
  let t₀1 : Fin 2 → ZMod 7 := ![1, 0]
  let t₁1 : Fin 2 → ZMod 7 := ![2, 0]
  let R1 : ZMod 7 := 2
  have hval0 : S.toCGVISystem.IsValid t₀0 t₁0 (fun _ => R0) := by
    intro jm
    simp only [S, GateCGVISystem.toCGVISystem, poly, map_sub, map_mul, eval_X,
      cgviAssign_inl, cgviAssign_inr_inl, cgviAssign_inr_inr, t₀0, t₁0, R0]
    change (6 : ZMod 7) - 2 * 3 = 0
    ring
  have hval1 : S.toCGVISystem.IsValid t₀1 t₁1 (fun _ => R1) := by
    intro jm
    simp only [S, GateCGVISystem.toCGVISystem, poly, map_sub, map_mul, eval_X,
      cgviAssign_inl, cgviAssign_inr_inl, cgviAssign_inr_inr, t₀1, t₁1, R1]
    change (2 : ZMod 7) - 1 * 2 = 0
    ring
  let I0 : CGVIRelaxedPair (ZMod 7) (Fin 2) (Fin 2) (Fin 1) (Fin 1 × Fin 2) :=
    S.toCGVISystem.singleFoldProver CGVISystem.zeroPair
      (CGVISystem.promote t₀0 t₁0 (fun _ => R0)) 1
  let B0vec : Fin 1 → ℕ → Fin 2 → ZMod 7 := fun j k m =>
    S.toCGVISystem.crossTermEval CGVISystem.zeroPair
      (CGVISystem.promote t₀0 t₁0 (fun _ => R0)) (j, m) k
  let B1vec : Fin 1 → ℕ → Fin 2 → ZMod 7 := fun j k m =>
    S.toCGVISystem.crossTermEval I0 (CGVISystem.promote t₀1 t₁1 (fun _ => R1)) (j, m) k
  let Ifinal := S.toCGVISystem.singleFoldProver I0 (CGVISystem.promote t₀1 t₁1 (fun _ => R1)) 2
  let step0 : FoldStepMsg (ZMod 7) (ZMod 7) 1 1 1 1 Unit :=
    ⟨kzgRepr t₀0, R0, kzgRepr t₁0, fun j k => kzgRepr (B0vec j k), 1⟩
  let step1 : FoldStepMsg (ZMod 7) (ZMod 7) 1 1 1 1 Unit :=
    ⟨kzgRepr t₀1, R1, kzgRepr t₁1, fun j k => kzgRepr (B1vec j k), 2⟩
  let τ : FoldingTranscript (ZMod 7) (ZMod 7) 1 1 1 1 Unit 2 :=
    ⟨![step0, step1], Ifinal.t₀, Ifinal.t₁, fun j m => Ifinal.slack (j, m)⟩
  have hcum0 : cumStateAt S.gateDeg (fun c (_ : Fin 1) => c) τ 1 (by decide) =
      ⟨I0.u, I0.verifIn, kzgRepr I0.t₀, kzgRepr I0.t₁,
        fun j => kzgRepr (fun m => I0.slack (j, m))⟩ := by
    ext i
    · simp [cumStateAt, foldCumState, zeroCumState, τ, step0, I0]
    · simp [cumStateAt, foldCumState, zeroCumState, τ, step0, I0]
    · simp [cumStateAt, foldCumState, zeroCumState, τ, step0, I0]
    · simp [cumStateAt, foldCumState, zeroCumState, τ, step0]
    · simp [cumStateAt, foldCumState, zeroCumState, τ, step0, I0]
    · simp [cumStateAt, foldCumState, zeroCumState, τ, step0]
    · simp [cumStateAt, foldCumState, zeroCumState, foldRepr_kzgCoeffs, τ, step0, I0,
        B0vec, S, GateCGVISystem.toCGVISystem]
    · simp [cumStateAt, foldCumState, zeroCumState, foldRepr_auxCoeffs, τ, step0, S]
  have hcum1 : cumStateAt S.gateDeg (fun c (_ : Fin 1) => c) τ 2 le_rfl =
      ⟨Ifinal.u, Ifinal.verifIn, kzgRepr Ifinal.t₀, kzgRepr Ifinal.t₁,
        fun j => kzgRepr (fun m => Ifinal.slack (j, m))⟩ := by
    change foldCumState S.gateDeg
      ⟨cumStateAt S.gateDeg (fun c (_ : Fin 1) => c) τ 1 (by decide),
        (fun c (_ : Fin 1) => c) (τ.steps 1).chalR, (τ.steps 1).comT₀, (τ.steps 1).comT₁,
        (τ.steps 1).comB⟩
      (τ.steps 1).foldChal = _
    rw [hcum0]
    ext i
    · simp [foldCumState, τ, step1, Ifinal]
    · simp [foldCumState, τ, step1, Ifinal]
    · simp [foldCumState, τ, step1, Ifinal]
    · simp [foldCumState, τ, step1]
    · simp [foldCumState, τ, step1, Ifinal]
    · simp [foldCumState, τ, step1]
    · simp [foldCumState, foldRepr_kzgCoeffs, τ, step1, Ifinal, B1vec, S,
        GateCGVISystem.toCGVISystem]
    · simp [foldCumState, foldRepr_auxCoeffs, τ, step1, S]
  have hsat0 : S.toCGVISystem.SatisfiesRelaxed I0 :=
    S.toCGVISystem.singleFold_satisfiesRelaxed S.toCGVISystem.satisfiesRelaxed_zero
      ((S.toCGVISystem.satisfiesRelaxed_promote_iff _ _ _).mpr hval0) 1
  have hsatFinal : S.toCGVISystem.SatisfiesRelaxed Ifinal :=
    S.toCGVISystem.singleFold_satisfiesRelaxed hsat0
      ((S.toCGVISystem.satisfiesRelaxed_promote_iff _ _ _).mpr hval1) 2
  refine ⟨ZMod 7, inferInstance, inferInstance, S, setup, badCh₀, ε, ZMod.card 7,
    fun _ => rfl, ?_, ?_, ?_, ?_, τ, ?_, ?_, ?_, ?_⟩
  · intro t₀; rw [heps_mul]; simp [badCh₀]
  · intro j; rw [heps_mul]; simp [S]
  · rw [heps_mul]; norm_num
  · rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcum1]; exact evalAGM_kzgRepr setup _
    · rw [hcum1]; exact evalAGM_kzgRepr setup _
    · intro j; rw [hcum1]; exact evalAGM_kzgRepr setup _
    · rw [hcum1]; exact hsatFinal
  · refine ⟨by rw [hcum1], by rw [hcum1], fun j => by rw [hcum1]⟩
  · intro i
    let emb : ZMod 7 → Fin 1 → ZMod 7 := fun c _ => c
    fin_cases i
    · have hbad_empty : badChFold S (foldPrefixAt S.gateDeg emb τ 0) = ∅ := by
        unfold badChFold
        have hT0 : IsKZGRepr (foldPrefixAt S.gateDeg emb τ 0).cum.comT₀ ∧
            IsKZGRepr (foldPrefixAt S.gateDeg emb τ 0).stepT₀ :=
          ⟨rfl, rfl⟩
        have hT1 : IsKZGRepr (foldPrefixAt S.gateDeg emb τ 0).cum.comT₁ ∧
            IsKZGRepr (foldPrefixAt S.gateDeg emb τ 0).stepT₁ :=
          ⟨rfl, rfl⟩
        have hE : ¬ ∃ j : Fin 1,
            ¬ (IsKZGRepr ((foldPrefixAt S.gateDeg emb τ 0).cum.comE j) ∧
              ∀ k ∈ Finset.Icc 1 (S.gateDeg j - 1),
                IsKZGRepr ((foldPrefixAt S.gateDeg emb τ 0).stepB j k)) := by
          rintro ⟨j, hj⟩
          exact hj ⟨rfl, fun _ _ => rfl⟩
        have hPoly : ¬ ∃ jm : Fin 1 × Fin 2,
            foldLhsPoly S.toCGVISystem
              (foldPrefixAt S.gateDeg emb τ 0).cum.toRelaxedPair
              (foldPrefixAt S.gateDeg emb τ 0).stepRelaxedPair jm ≠
            foldRhsPoly S.toCGVISystem
              (foldPrefixAt S.gateDeg emb τ 0).cum.toRelaxedPair
              (foldPrefixAt S.gateDeg emb τ 0).stepRelaxedPair
              (foldPrefixAt S.gateDeg emb τ 0).crossCoeffs jm := by
          rintro ⟨jm, hne⟩
          apply hne
          rw [eqA1_iff_satisfied_and_crossTerms]
          refine ⟨S.toCGVISystem.satisfiesRelaxed_zero jm,
            (S.toCGVISystem.satisfiesRelaxed_promote_iff _ _ _).mpr hval0 jm,
            fun _ _ => rfl⟩
        simp only [not_not.mpr hT0, not_not.mpr hT1, ↓reduceIte, hE, ↓reduceDIte, hPoly]
      dsimp only
      change (τ.steps 0).foldChal ∉ badChFold S (foldPrefixAt S.gateDeg emb τ 0)
      rw [hbad_empty]
      simp
    · have hbad_empty : badChFold S (foldPrefixAt S.gateDeg emb τ 1) = ∅ := by
        unfold badChFold
        have hpref_cum : (foldPrefixAt S.gateDeg emb τ 1).cum =
            ⟨I0.u, I0.verifIn, kzgRepr I0.t₀, kzgRepr I0.t₁,
              fun j => kzgRepr (fun m => I0.slack (j, m))⟩ := hcum0
        have hT0 : IsKZGRepr (foldPrefixAt S.gateDeg emb τ 1).cum.comT₀ ∧
            IsKZGRepr (foldPrefixAt S.gateDeg emb τ 1).stepT₀ := by
          rw [hpref_cum]; exact ⟨rfl, rfl⟩
        have hT1 : IsKZGRepr (foldPrefixAt S.gateDeg emb τ 1).cum.comT₁ ∧
            IsKZGRepr (foldPrefixAt S.gateDeg emb τ 1).stepT₁ := by
          rw [hpref_cum]; exact ⟨rfl, rfl⟩
        have hE : ¬ ∃ j : Fin 1,
            ¬ (IsKZGRepr ((foldPrefixAt S.gateDeg emb τ 1).cum.comE j) ∧
              ∀ k ∈ Finset.Icc 1 (S.gateDeg j - 1),
                IsKZGRepr ((foldPrefixAt S.gateDeg emb τ 1).stepB j k)) := by
          rintro ⟨j, hj⟩
          rw [hpref_cum] at hj
          exact hj ⟨rfl, fun _ _ => rfl⟩
        have hPoly : ¬ ∃ jm : Fin 1 × Fin 2,
            foldLhsPoly S.toCGVISystem
              (foldPrefixAt S.gateDeg emb τ 1).cum.toRelaxedPair
              (foldPrefixAt S.gateDeg emb τ 1).stepRelaxedPair jm ≠
            foldRhsPoly S.toCGVISystem
              (foldPrefixAt S.gateDeg emb τ 1).cum.toRelaxedPair
              (foldPrefixAt S.gateDeg emb τ 1).stepRelaxedPair
              (foldPrefixAt S.gateDeg emb τ 1).crossCoeffs jm := by
          rintro ⟨jm, hne⟩
          apply hne
          rw [eqA1_iff_satisfied_and_crossTerms]
          have hrel_eq : (foldPrefixAt S.gateDeg emb τ 1).cum.toRelaxedPair = I0 := by
            rw [hpref_cum]; rfl
          rw [hrel_eq]
          exact ⟨hsat0 jm, (S.toCGVISystem.satisfiesRelaxed_promote_iff _ _ _).mpr hval1 jm,
            fun _ _ => rfl⟩
        simp only [not_not.mpr hT0, not_not.mpr hT1, ↓reduceIte, hE, ↓reduceDIte, hPoly]
      dsimp only
      change (τ.steps 1).foldChal ∉ badChFold S (foldPrefixAt S.gateDeg emb τ 1)
      rw [hbad_empty]
      simp
  · intro h
    have hv := congrArg ZMod.val h
    have h2 : ((τ.steps 0).comT₀.kzgCoeffs 0).val = 2 := rfl
    rw [h2, ZMod.val_zero] at hv
    exact Nat.succ_ne_zero 1 hv

end Papers.arxiv_2401_11364
