module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02543.JuggleHashEscape

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMAProtocol

/-!
# Original Juggle and Generalized Juggle Subroutines

Formalizes Lemma `lemma:original-juggle` (`main.tex:569–573`) and Lemma `lemma:generalized-juggle`
(`main.tex:608–615`), together with the universal support-preserving visit-all checkpoint theorem
(`sum_checkpointProb_visit_all_ge`) and repeated-circuit helpers (`repeatCircuit`).

## Main definitions

* `Papers.arxiv_2403_02543.repeatCircuit`: `R`-fold repetition of a self-inverse `DQP` circuit.

## Main results

* `Papers.arxiv_2403_02543.checkpointProb_pos_mem_supp`: positive-probability checkpoint paths
  stay strictly inside the quantum support at every checkpoint.
* `Papers.arxiv_2403_02543.sum_checkpointProb_visit_all_ge`: universal visit-all probability
  lower bound across repeated mixing checkpoints.
* `Papers.arxiv_2403_02543.lemma_original_juggle`: Lemma `lemma:original-juggle` achieving exact
  recovery of `{a, b}` with probability `≥ 1 - exp (-ℓ)`.
* `Papers.arxiv_2403_02543.lemma_generalized_juggle`: Lemma `lemma:generalized-juggle` achieving
  exact recovery of any `M(ℓ)`-bounded support `S` with probability `≥ 1 - exp (-ℓ)`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime Matrix Finset Real
open scoped BigOperators

/-! ### Part 1: Support Preservation and Universal Visit-All Checkpoint Bounds -/

/-- Any checkpoint trajectory with strictly positive `checkpointProb` lies inside the quantum
support (`0 < ‖ψ_{ts r}(v r)‖²`) at every checkpoint `r`. -/
theorem checkpointProb_pos_mem_supp {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {R : ℕ} (ts : Fin (R + 1) → ℕ) (hts_mono : Monotone ts) (hts_le : ts (Fin.last R) ≤ gs.length)
    (v : Fin (R + 1) → Fin (2 ^ m)) (hpos : 0 < checkpointProb T m gs ψ₀ ts v)
    (r : Fin (R + 1)) :
    0 < ‖(stateAt m gs ψ₀ (ts r)).ofLp ((BitString.equivFin m).symm (v r))‖ ^ 2 := by
  have hstep : ∀ k (hk : k ≤ R),
      0 < ‖(stateAt m gs ψ₀ (ts ⟨k, by omega⟩)).ofLp
        ((BitString.equivFin m).symm (v ⟨k, by omega⟩))‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [checkpointProb_eq] at hpos
      have hprod_nn : 0 ≤ ∏ r' : Fin R,
          hvTrans T m gs ψ₀ (ts r'.castSucc) (ts r'.succ - ts r'.castSucc)
            (v r'.castSucc) (v r'.succ) :=
        Finset.prod_nonneg fun r' _ => (isRowStochastic_hvTrans T m gs hψ₀ _ _).1 _ _
      exact pos_of_mul_pos_left hpos hprod_nn
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let r₀ : Fin R := ⟨k, by omega⟩
      have htr_pos : 0 < hvTrans T m gs ψ₀ (ts r₀.castSucc) (ts r₀.succ - ts r₀.castSucc)
          (v r₀.castSucc) (v r₀.succ) := by
        have hnn := (isRowStochastic_hvTrans T m gs hψ₀ (ts r₀.castSucc)
          (ts r₀.succ - ts r₀.castSucc)).1 (v r₀.castSucc) (v r₀.succ)
        refine lt_of_le_of_ne hnn fun h0 => ?_
        have hp0 : checkpointProb T m gs ψ₀ ts v = 0 := by
          rw [checkpointProb_eq]
          rw [Finset.prod_eq_zero (Finset.mem_univ r₀) h0.symm, mul_zero]
        linarith
      have hmono_step : ts r₀.castSucc ≤ ts r₀.succ :=
        hts_mono (show r₀.castSucc ≤
          r₀.succ by exact Fin.le_iff_val_le_val.mpr (by dsimp [r₀]; omega))
      have hlast_step : ts r₀.succ ≤ ts (Fin.last R) := hts_mono (Fin.le_last _)
      have hadd : ts r₀.castSucc + (ts r₀.succ - ts r₀.castSucc) = ts r₀.succ := by omega
      have hmarg := hvTrans_marginal hM m gs hψ₀ (a := ts r₀.castSucc)
        (k := ts r₀.succ - ts r₀.castSucc) (by omega) (v r₀.succ)
      rw [hadd] at hmarg
      have hst := isRowStochastic_hvTrans T m gs hψ₀ (ts r₀.castSucc)
        (ts r₀.succ - ts r₀.castSucc)
      have hle := Finset.single_le_sum
        (f := fun i => hvTrans T m gs ψ₀ (ts r₀.castSucc) (ts r₀.succ - ts r₀.castSucc)
          i (v r₀.succ) *
          ‖(stateAt m gs ψ₀ (ts r₀.castSucc)).ofLp ((BitString.equivFin m).symm i)‖ ^ 2)
        (fun i _ => mul_nonneg (hst.1 i _) (sq_nonneg _)) (Finset.mem_univ (v r₀.castSucc))
      rw [hmarg] at hle
      exact lt_of_lt_of_le (mul_pos htr_pos hprev) hle
  exact hstep r.val (Nat.lt_succ_iff.mp r.isLt)

/-- Total `checkpointProb` over all trajectories starting inside `Inv` equals the initial Born
probability mass of `Inv` at `ts 0`. -/
theorem sum_checkpointProb_start_in (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) :
    ∀ (R : ℕ) (ts : Fin (R + 1) → ℕ) (Inv : Finset (Fin (2 ^ m))),
      (∑ v ∈ (Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) => v 0 ∈ Inv),
          checkpointProb T m gs ψ₀ ts v) =
        ∑ u ∈ Inv, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2 := by
  intro R
  induction R with
  | zero =>
    intro ts Inv
    refine Finset.sum_nbij' (fun v => v 0) (fun u _ => u) ?_ ?_ ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    · intro v _; funext r; rw [Fin.eq_zero r]
    · intro _ _; rfl
    · intro v _; simp [checkpointProb_eq]
  | succ R ih =>
    intro ts Inv
    let ts' : Fin (R + 1) → ℕ := fun r => ts r.castSucc
    let Mlast := hvTrans T m gs ψ₀ (ts (Fin.last R).castSucc)
      (ts (Fin.last (R + 1)) - ts (Fin.last R).castSucc)
    have hMlast_st := isRowStochastic_hvTrans T m gs hψ₀ (ts (Fin.last R).castSucc)
      (ts (Fin.last (R + 1)) - ts (Fin.last R).castSucc)
    let e : (Fin (R + 2) → Fin (2 ^ m)) ≃ (Fin (R + 1) → Fin (2 ^ m)) × Fin (2 ^ m) :=
      { toFun := fun v => (fun r => v r.castSucc, v (Fin.last (R + 1)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => funext fun r => by
          cases r using Fin.lastCases with
          | last => simp
          | cast j => simp
        right_inv := fun ⟨v', w⟩ => Prod.ext (funext fun j => by simp) (by simp) }
    rw [Finset.sum_filter, Fintype.sum_equiv e _ (fun p =>
        if p.1 0 ∈ Inv then checkpointProb T m gs ψ₀ ts' p.1 * Mlast (p.1 (Fin.last R)) p.2 else 0)]
    · rw [Fintype.sum_prod_type]
      have hinner (v' : Fin (R + 1) → Fin (2 ^ m)) :
          (∑ w : Fin (2 ^ m),
            if v' 0 ∈ Inv then checkpointProb T m gs ψ₀ ts' v' * Mlast (v' (Fin.last R)) w
            else 0) =
          if v' 0 ∈ Inv then checkpointProb T m gs ψ₀ ts' v' else 0 := by
        by_cases hv : v' 0 ∈ Inv
        · simp only [hv, ↓reduceIte]
          rw [← Finset.mul_sum, hMlast_st.2, mul_one]
        · simp [hv]
      simp_rw [hinner, ← Finset.sum_filter]
      exact ih ts' Inv
    · intro v
      dsimp only [e]
      have hcp : checkpointProb T m gs ψ₀ ts v =
          checkpointProb T m gs ψ₀ ts' (fun r => v r.castSucc) *
            Mlast (v (Fin.last R).castSucc) (v (Fin.last (R + 1))) := by
        rw [checkpointProb_eq, checkpointProb_eq, Fin.prod_univ_castSucc, ← mul_assoc]; rfl
      rw [hcp]; rfl

/-- Support-aware geometric avoidance bound: identical to `sum_checkpointProb_avoid_le`, except
`hHit` only needs to hold on basis states `u ∈ Inv \ Target` that lie in the quantum support
`0 < ‖ψ_{ts r}(u)‖²`. -/
theorem sum_checkpointProb_avoid_supp_le {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) :
    ∀ (R : ℕ) (ts : Fin (R + 1) → ℕ),
      Monotone ts → ts (Fin.last R) ≤ gs.length →
      ∀ (Inv Target : Finset (Fin (2 ^ m))) (δ : ℝ),
        0 ≤ δ → δ ≤ 1 →
        (∀ r : Fin R, IsMatrixBlock
          (hvTrans T m gs ψ₀ (ts r.castSucc) (ts r.succ - ts r.castSucc))
          (Inv : Set (Fin (2 ^ m)))) →
        (∀ (r : Fin R) (u : Fin (2 ^ m)), u ∈ Inv → u ∉ Target →
          0 < ‖(stateAt m gs ψ₀ (ts r.castSucc)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2 →
          δ ≤ ∑ w ∈ Target,
            hvTrans T m gs ψ₀ (ts r.castSucc) (ts r.succ - ts r.castSucc) u w) →
        (∑ v ∈ (Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) =>
            v 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v r ∉ Target),
            checkpointProb T m gs ψ₀ ts v) ≤
          (∑ u ∈ Inv, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) *
            (1 - δ) ^ R := by
  intro R
  induction R with
  | zero =>
    intro ts _ _ Inv Target δ _ _ _ _
    rw [pow_zero, mul_one]
    have hsum :
        (∑ v ∈ (Finset.univ.filter fun v : Fin 1 → Fin (2 ^ m) =>
            v 0 ∈ Inv ∧ ∀ r : Fin 1, v r ∉ Target), checkpointProb T m gs ψ₀ ts v) =
        ∑ u ∈ (Inv.filter fun u => u ∉ Target),
          ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2 := by
      refine Finset.sum_nbij' (fun v => v 0) (fun u _ => u) ?_ ?_ ?_ ?_ ?_
      · intro v hv
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨h1, h2 0⟩
      · intro u hu
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun _ => h2⟩
      · intro v _; funext r; rw [Fin.eq_zero r]
      · intro _ _; rfl
      · intro v _; simp [checkpointProb_eq]
    rw [hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  | succ R ih =>
    intro ts hts_mono hts_le Inv Target δ hδ0 hδ1 hInv hHit
    let ts' : Fin (R + 1) → ℕ := fun r => ts r.castSucc
    have hts'_mono : Monotone ts' := fun a b hab =>
      hts_mono (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hab))
    have hts'_le : ts' (Fin.last R) ≤ gs.length :=
      (hts_mono (Fin.le_last (Fin.last R).castSucc)).trans hts_le
    let Mlast := hvTrans T m gs ψ₀ (ts (Fin.last R).castSucc)
      (ts (Fin.last (R + 1)) - ts (Fin.last R).castSucc)
    have hMlast_st := isRowStochastic_hvTrans T m gs hψ₀ (ts (Fin.last R).castSucc)
      (ts (Fin.last (R + 1)) - ts (Fin.last R).castSucc)
    let e : (Fin (R + 2) → Fin (2 ^ m)) ≃ (Fin (R + 1) → Fin (2 ^ m)) × Fin (2 ^ m) :=
      { toFun := fun v => (fun r => v r.castSucc, v (Fin.last (R + 1)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => funext fun r => by
          cases r using Fin.lastCases with
          | last => simp
          | cast j => simp
        right_inv := fun ⟨v', w⟩ => Prod.ext (funext fun j => by simp) (by simp) }
    have hsplit :
        (∑ v ∈ (Finset.univ.filter fun v : Fin (R + 2) → Fin (2 ^ m) =>
            v 0 ∈ Inv ∧ ∀ r : Fin (R + 2), v r ∉ Target), checkpointProb T m gs ψ₀ ts v) =
        ∑ v' ∈ (Finset.univ.filter fun v' : Fin (R + 1) → Fin (2 ^ m) =>
            v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target),
          checkpointProb T m gs ψ₀ ts' v' *
            ∑ w ∈ (Finset.univ.filter fun w : Fin (2 ^ m) => w ∉ Target),
              Mlast (v' (Fin.last R)) w := by
      rw [Finset.sum_filter, Fintype.sum_equiv e _ (fun p =>
          if (p.1 0 ∈ Inv ∧ ∀ r : Fin (R + 1), p.1 r ∉ Target) ∧ p.2 ∉ Target then
            checkpointProb T m gs ψ₀ ts' p.1 * Mlast (p.1 (Fin.last R)) p.2
          else 0)]
      · rw [Fintype.sum_prod_type, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v' _ => ?_
        by_cases hv' : v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target
        · have htr : (v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target) = True :=
            propext ⟨fun _ => trivial, fun _ => hv'⟩
          simp only [htr, true_and, ↓reduceIte, Finset.mul_sum]
          rw [Finset.sum_filter]
        · simp [hv']
      · intro v
        dsimp only [e]
        have hiff : (v 0 ∈ Inv ∧ ∀ r : Fin (R + 2), v r ∉ Target) ↔
            ((v 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v r.castSucc ∉ Target) ∧
              v (Fin.last (R + 1)) ∉ Target) := by
          constructor
          · rintro ⟨h0, hall⟩
            exact ⟨⟨h0, fun j => hall j.castSucc⟩, hall (Fin.last (R + 1))⟩
          · rintro ⟨⟨h0, hall⟩, hlast⟩
            refine ⟨h0, fun r => ?_⟩
            cases r using Fin.lastCases with
            | last => exact hlast
            | cast j => exact hall j
        have hcp : checkpointProb T m gs ψ₀ ts v =
            checkpointProb T m gs ψ₀ ts' (fun r => v r.castSucc) *
              Mlast (v (Fin.last R).castSucc) (v (Fin.last (R + 1))) := by
          rw [checkpointProb_eq, checkpointProb_eq, Fin.prod_univ_castSucc, ← mul_assoc]; rfl
        simp only [hiff, hcp]; rfl
    have hstay_inv : ∀ v' : Fin (R + 1) → Fin (2 ^ m),
        v' 0 ∈ Inv → v' (Fin.last R) ∉ Inv → checkpointProb T m gs ψ₀ ts' v' = 0 := by
      intro v' hv0 hvlast
      have hex : ∃ r : Fin R, v' r.castSucc ∈ Inv ∧ v' r.succ ∉ Inv := by
        by_contra hno
        have hall : ∀ k : ℕ, (hk : k ≤ R) → v' ⟨k, by omega⟩ ∈ Inv := by
          intro k; induction k with
          | zero => intro _; exact hv0
          | succ k ihk =>
            intro hk; by_contra hnot
            exact hno ⟨⟨k, by omega⟩, ihk (by omega), hnot⟩
        exact hvlast (hall R le_rfl)
      obtain ⟨r, hr1, hr2⟩ := hex
      rw [checkpointProb_eq]
      have h0 : hvTrans T m gs ψ₀ (ts' r.castSucc) (ts' r.succ - ts' r.castSucc)
          (v' r.castSucc) (v' r.succ) = 0 :=
        hInv r.castSucc _ _ (Or.inl ⟨hr1, hr2⟩)
      rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, mul_zero]
    rw [hsplit]
    calc (∑ v' ∈ (Finset.univ.filter fun v' : Fin (R + 1) → Fin (2 ^ m) =>
            v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target),
          checkpointProb T m gs ψ₀ ts' v' *
            ∑ w ∈ (Finset.univ.filter fun w : Fin (2 ^ m) => w ∉ Target),
              Mlast (v' (Fin.last R)) w)
        ≤ ∑ v' ∈ (Finset.univ.filter fun v' : Fin (R + 1) → Fin (2 ^ m) =>
            v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target),
          checkpointProb T m gs ψ₀ ts' v' * (1 - δ) := by
          refine Finset.sum_le_sum fun v' hv' => ?_
          obtain ⟨hv0, hv_avoid⟩ := (Finset.mem_filter.mp hv').2
          by_cases hcp0 : checkpointProb T m gs ψ₀ ts' v' = 0
          · rw [hcp0, zero_mul, zero_mul]
          · have hcp_pos : 0 < checkpointProb T m gs ψ₀ ts' v' :=
              lt_of_le_of_ne (checkpointProb_nonneg T m gs hψ₀ ts' v') (Ne.symm hcp0)
            have hsupp_last := checkpointProb_pos_mem_supp hM m gs hψ₀ ts' hts'_mono hts'_le v'
              hcp_pos (Fin.last R)
            by_cases hlast : v' (Fin.last R) ∈ Inv
            · refine mul_le_mul_of_nonneg_left ?_ hcp_pos.le
              have htot := hMlast_st.2 (v' (Fin.last R))
              have hcomp :
                  (∑ w ∈ (Finset.univ.filter fun w : Fin (2 ^ m) => w ∉ Target),
                    Mlast (v' (Fin.last R)) w) +
                  (∑ w ∈ Target, Mlast (v' (Fin.last R)) w) = 1 := by
                rw [← htot]
                have hdisj : Disjoint
                    (Finset.univ.filter fun w : Fin (2 ^ m) => w ∉ Target) Target :=
                  Finset.disjoint_left.mpr fun w hw => (Finset.mem_filter.mp hw).2
                rw [← Finset.sum_union hdisj]
                congr 1; ext w
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                exact (em (w ∈ Target)).symm
              have hhit := hHit (Fin.last R) (v' (Fin.last R)) hlast (hv_avoid (Fin.last R))
                hsupp_last
              rw [Fin.succ_last] at hhit
              change δ ≤ ∑ w ∈ Target, Mlast (v' (Fin.last R)) w at hhit
              linarith
            · exact absurd (hstay_inv v' hv0 hlast) hcp0
      _ = (∑ v' ∈ (Finset.univ.filter fun v' : Fin (R + 1) → Fin (2 ^ m) =>
            v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target),
          checkpointProb T m gs ψ₀ ts' v') * (1 - δ) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((∑ u ∈ Inv, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) *
            (1 - δ) ^ R) * (1 - δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact ih ts' hts'_mono hts'_le Inv Target δ hδ0 hδ1 (fun r => hInv r.castSucc)
            (fun r => hHit r.castSucc)
      _ = (∑ u ∈ Inv, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) *
            (1 - δ) ^ (R + 1) := by rw [pow_succ, mul_assoc]

/-- **Universal Visit-All Lower Bound**: if `Inv` is block-invariant across every checkpoint
interval `[ts r, ts (r + 1))` and every supported state `u ∈ Inv` transitions to every other
target `t ∈ Targets` with probability `≥ δ` in round `r`, then the probability of starting in
`Inv` and visiting ALL states in `Targets` at checkpoints `0, …, R` is at least
`(∑ u ∈ Inv, p_{ts 0}(u)) * (1 - |Targets| * (1 - δ)^R)`. -/
theorem sum_checkpointProb_visit_all_ge {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {R : ℕ} (ts : Fin (R + 1) → ℕ) (hts_mono : Monotone ts) (hts_le : ts (Fin.last R) ≤ gs.length)
    (Inv Targets : Finset (Fin (2 ^ m))) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hInv : ∀ r : Fin R, IsMatrixBlock
      (hvTrans T m gs ψ₀ (ts r.castSucc) (ts r.succ - ts r.castSucc))
      (Inv : Set (Fin (2 ^ m))))
    (hPair : ∀ (r : Fin R) (u : Fin (2 ^ m)), u ∈ Inv →
      0 < ‖(stateAt m gs ψ₀ (ts r.castSucc)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2 →
      ∀ t ∈ Targets, u ≠ t →
        δ ≤ hvTrans T m gs ψ₀ (ts r.castSucc) (ts r.succ - ts r.castSucc) u t) :
    (∑ u ∈ Inv, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) *
        (1 - (Targets.card : ℝ) * (1 - δ) ^ R) ≤
      ∑ v ∈ (Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) =>
          v 0 ∈ Inv ∧ ∀ t ∈ Targets, ∃ r : Fin (R + 1), v r = t),
        checkpointProb T m gs ψ₀ ts v := by
  let SAll := Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) => v 0 ∈ Inv
  let SGood := Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) =>
    v 0 ∈ Inv ∧ ∀ t ∈ Targets, ∃ r : Fin (R + 1), v r = t
  let SBad := Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) =>
    v 0 ∈ Inv ∧ ∃ t ∈ Targets, ∀ r : Fin (R + 1), v r ≠ t
  have hpart : (∑ v ∈ SGood, checkpointProb T m gs ψ₀ ts v) +
      (∑ v ∈ SBad, checkpointProb T m gs ψ₀ ts v) =
      ∑ v ∈ SAll, checkpointProb T m gs ψ₀ ts v := by
    have hdisj : Disjoint SGood SBad := Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨_, hall⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨_, t, ht, hno⟩ := (Finset.mem_filter.mp h2).2
      obtain ⟨r, hr⟩ := hall t ht
      exact hno r hr
    rw [← Finset.sum_union hdisj]
    congr 1; ext v
    simp only [Finset.mem_union, SGood, SBad, SAll, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v 0 ∈ Inv
    · simp only [hv, true_and, iff_true]
      by_cases hall : ∀ t ∈ Targets, ∃ r : Fin (R + 1), v r = t
      · exact Or.inl hall
      · push Not at hall; exact Or.inr hall
    · simp [hv]
  have hbad_le : (∑ v ∈ SBad, checkpointProb T m gs ψ₀ ts v) ≤
      (Targets.card : ℝ) *
        ((∑ u ∈ Inv, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) *
          (1 - δ) ^ R) := by
    have hsub : SBad ⊆ Targets.biUnion fun t =>
        Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) =>
          v 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v r ∉ ({t} : Finset (Fin (2 ^ m))) := by
      intro v hv
      obtain ⟨hv0, t, ht, hno⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv0, fun r => by simpa using hno r⟩⟩
    calc (∑ v ∈ SBad, checkpointProb T m gs ψ₀ ts v)
        ≤ ∑ v ∈ (Targets.biUnion fun t => Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) =>
            v 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v r ∉ ({t} : Finset (Fin (2 ^ m)))),
            checkpointProb T m gs ψ₀ ts v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
            checkpointProb_nonneg T m gs hψ₀ ts v
      _ ≤ ∑ t ∈ Targets,
            ∑ v ∈ (Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) =>
              v 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v r ∉ ({t} : Finset (Fin (2 ^ m)))),
              checkpointProb T m gs ψ₀ ts v := by
          have hbu : ∀ (A : Finset (Fin (2 ^ m))) (F : Fin (2 ^ m) → Finset (Fin (R + 1) →
            Fin (2 ^ m))),
              (∑ v ∈ A.biUnion F, checkpointProb T m gs ψ₀ ts v) ≤
                ∑ t ∈ A, ∑ v ∈ F t, checkpointProb T m gs ψ₀ ts v := by
            intro A F
            induction A using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu : (∑ v ∈ F a ∪ s.biUnion F, checkpointProb T m gs ψ₀ ts v) ≤
                  (∑ v ∈ F a, checkpointProb T m gs ψ₀ ts v) +
                    ∑ v ∈ s.biUnion F, checkpointProb T m gs ψ₀ ts v := by
                have := Finset.sum_union_inter (s₁ := F a) (s₂ := s.biUnion F)
                  (f := checkpointProb T m gs ψ₀ ts)
                have hnn : 0 ≤ ∑ v ∈ F a ∩ s.biUnion F, checkpointProb T m gs ψ₀ ts v :=
                  Finset.sum_nonneg fun v _ => checkpointProb_nonneg T m gs hψ₀ ts v
                linarith
              linarith
          exact hbu Targets _
      _ ≤ ∑ _t ∈ Targets,
            (∑ u ∈ Inv, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) *
              (1 - δ) ^ R := by
          refine Finset.sum_le_sum fun t ht => ?_
          refine sum_checkpointProb_avoid_supp_le hM m gs hψ₀ R ts hts_mono hts_le Inv {t} δ
            hδ0 hδ1 hInv fun r u hu hnt hsupp => ?_
          rw [Finset.sum_singleton]
          exact hPair r u hu hsupp t ht (by simpa using hnt)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hall_eq := sum_checkpointProb_start_in T m gs hψ₀ R ts Inv
  dsimp only [SAll, SGood] at hpart
  rw [hall_eq] at hpart
  linarith

/-! ### Part 2: Repeated Circuits and `List.flatten` Helpers -/

/-- `R`-fold repetition `(List.replicate R step).flatten` of a circuit `step`. -/
@[expose] def repeatCircuit (R : ℕ) (step : List DQPGate) : List DQPGate :=
  (List.replicate R step).flatten

theorem repeatCircuit_eq (R : ℕ) (step : List DQPGate) :
    repeatCircuit R step = (List.replicate R step).flatten := rfl

theorem length_repeatCircuit (R : ℕ) (step : List DQPGate) :
    (repeatCircuit R step).length = R * step.length := by
  simp [repeatCircuit, List.length_flatten, List.map_replicate, List.sum_replicate]

theorem wellFormed_repeatCircuit {m R : ℕ} {step : List DQPGate}
    (hstep : ∀ g ∈ step, g.WellFormed m) :
    ∀ g ∈ repeatCircuit R step, g.WellFormed m := by
  intro g hg
  simp only [repeatCircuit, List.mem_flatten, List.mem_replicate] at hg
  obtain ⟨_, ⟨_, rfl⟩, hgm⟩ := hg
  exact hstep g hgm

theorem stateAt_repeatCircuit_checkpoint {m R : ℕ} {step : List DQPGate}
    (hself : ∀ φ : Qubits m, stateAt m step φ step.length = φ) (ψ₀ : Qubits m)
    {r : ℕ} (hr : r ≤ R) :
    stateAt m (repeatCircuit R step) ψ₀ (r * step.length) = ψ₀ := by
  induction r generalizing R with
  | zero => simp [stateAt_zero]
  | succ r ih =>
    cases R with
    | zero => omega
    | succ R =>
      have hrep : repeatCircuit (R + 1) step = step ++ repeatCircuit R step := by
        simp [repeatCircuit, List.replicate_succ]
      rw [hrep, show (r + 1) * step.length = step.length + r * step.length by ring,
        stateAt_append_right, hself]
      exact ih (by omega)

theorem getElem_repeatCircuit {R r s : ℕ} {step : List DQPGate} (hr : r < R) (hs : s < step.length)
    :
    (repeatCircuit R step)[r * step.length + s]'(by
      rw [length_repeatCircuit]
      calc r * step.length + s < r * step.length + step.length := by omega
        _ = (r + 1) * step.length := by ring
        _ ≤ R * step.length := Nat.mul_le_mul_right _ hr) = step[s]'hs := by
  induction R generalizing r with
  | zero => omega
  | succ R ih =>
    have hrep : repeatCircuit (R + 1) step = step ++ repeatCircuit R step := by
      simp [repeatCircuit, List.replicate_succ]
    cases r with
    | zero =>
      have h1 : (step ++ repeatCircuit R step)[0 * step.length + s]'(by
          simp only [List.length_append, length_repeatCircuit]; omega) = step[s]'hs := by
        rw [List.getElem_append_left (by omega)]
        congr 1; omega
      simpa only [hrep] using h1
    | succ r =>
      have h1 : (step ++ repeatCircuit R step)[(r + 1) * step.length + s]'(by
          simp only [List.length_append, length_repeatCircuit]
          have : (r + 1) * step.length ≤ R * step.length := Nat.mul_le_mul_right _ (by omega)
          nlinarith) = (repeatCircuit R step)[r * step.length + s]'(by
          rw [length_repeatCircuit]
          have : (r + 1) * step.length ≤ R * step.length := Nat.mul_le_mul_right _ (by omega)
          nlinarith) := by
        rw [List.getElem_append_right (by nlinarith)]
        congr 1; rw [Nat.succ_mul]; omega
      have h2 := ih (r := r) (by omega)
      simpa only [hrep] using h1.trans h2

theorem computableInPolyTime_repeatCircuit {α : Type} {enc : α ↪ List Bool}
    {fR : α → ℕ} {fStep : α → List DQPGate}
    (hR : ComputableInPolyTime fR enc encUnary)
    (hStep : ComputableInPolyTime fStep enc (encList encDQPGate)) :
    ComputableInPolyTime (fun a => repeatCircuit (fR a) (fStep a)) enc (encList encDQPGate) :=
  ((ComputableInPolyTime.flatten encDQPGate).comp
    (ComputableInPolyTime.replicate hR hStep)).of_enc_eq fun _ => rfl

/-- Elementary exponential decay inequality:
`M * (1 - 1 / (16 * M)) ^ (16 * M * (ℓ + M)) ≤ exp (-ℓ)`. -/
private theorem mul_one_sub_inv_pow_le_exp {M : ℕ} (hM : 1 ≤ M) (ℓ : ℕ) :
    (M : ℝ) * (1 - 1 / (16 * (M : ℝ))) ^ (16 * M * (ℓ + M)) ≤ Real.exp (-(ℓ : ℝ)) := by
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1 : 1 - 1 / (16 * (M : ℝ)) ≤ Real.exp (-(1 / (16 * (M : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (16 * (M : ℝ))))]
  have hnn : 0 ≤ 1 - 1 / (16 * (M : ℝ)) := by
    have : 1 / (16 * (M : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hpow : (1 - 1 / (16 * (M : ℝ))) ^ (16 * M * (ℓ + M)) ≤ Real.exp (-((ℓ : ℝ) + (M : ℝ))) := by
    calc (1 - 1 / (16 * (M : ℝ))) ^ (16 * M * (ℓ + M))
        ≤ (Real.exp (-(1 / (16 * (M : ℝ))))) ^ (16 * M * (ℓ + M)) := pow_le_pow_left₀ hnn h1 _
      _ = Real.exp (((16 * M * (ℓ + M) : ℕ) : ℝ) * -(1 / (16 * (M : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((ℓ : ℝ) + (M : ℝ))) := by
          congr 1; push_cast
          have hMne : (M : ℝ) ≠ 0 := by positivity
          field_simp [hMne]
  have hMe : (M : ℝ) * Real.exp (-(M : ℝ)) ≤ 1 := by
    have h2 : (M : ℝ) ≤ Real.exp (M : ℝ) := by linarith [Real.add_one_le_exp (M : ℝ)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h2
  calc (M : ℝ) * (1 - 1 / (16 * (M : ℝ))) ^ (16 * M * (ℓ + M))
      ≤ (M : ℝ) * Real.exp (-((ℓ : ℝ) + (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((M : ℝ) * Real.exp (-(M : ℝ))) * Real.exp (-(ℓ : ℝ)) := by
        rw [neg_add, Real.exp_add]; ring
    _ ≤ 1 * Real.exp (-(ℓ : ℝ)) := mul_le_mul_of_nonneg_right hMe (Real.exp_pos _).le
    _ = Real.exp (-(ℓ : ℝ)) := one_mul _

/-! ### Part 3: Lemma `lemma:original-juggle` and Lemma `lemma:generalized-juggle` -/

/-- **Lemma `lemma:original-juggle`** (`main.tex:569–573`, Aaronson 2005 §VII):
there exists a polynomial-time uniform `DQP` circuit family (using `0` ancillas) and polynomial-time
classical extractor that, given a single copy of any `ℓ`-qubit superposition
`(|a⟩ ± |b⟩) / √2` (`a ≠ b`), recovers the exact set `{a, b}` with probability at least `1 - e^{-ℓ}`
under every valid hidden-variable theory `T`. -/
theorem lemma_original_juggle :
    ∃ (gs : ℕ → List DQPGate) (extract : ℕ × List (List Bool) → List (List Bool)),
      ComputableInPolyTime gs encUnary (encList encDQPGate) ∧
      ComputableInPolyTime extract (encPair encUnary (encList encBits)) (encList encBits) ∧
      (∀ ℓ, ∀ g ∈ gs ℓ, g.WellFormed ℓ) ∧
      ∀ (T : HiddenVariableTheory), IsValidHiddenVariableTheory T →
        ∀ (ℓ : ℕ) (a b : Fin ℓ → Bool), a ≠ b →
          ∀ σ : ℂ, (σ = 1 ∨ σ = -1) →
            let ψ : Qubits ℓ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket a + σ • ket b)
            1 - Real.exp (-(ℓ : ℝ)) ≤
              ∑ h ∈ (@Finset.filter _ (fun h : Fin ((gs ℓ).length + 1) → Fin (2 ^ ℓ) =>
                  ∀ s : List Bool,
                    s ∈ extract (ℓ, DQPVerifier.decodeHistory ℓ ((gs ℓ).length + 1) h) ↔
                      s = List.ofFn a ∨ s = List.ofFn b)
                  (fun _ => Classical.propDecidable _) Finset.univ),
                hiddenVariableHistoryProb T ℓ (gs ℓ) ψ h := by
  let R (ℓ : ℕ) : ℕ := 2 * ℓ + 2
  let gs (ℓ : ℕ) : List DQPGate := repeatCircuit (R ℓ) (hadamardRound 0 ℓ)
  let extract (q : ℕ × List (List Bool)) : List (List Bool) :=
    (List.range (R q.1 + 1)).map fun r => q.2.getD (r * (2 * q.1)) []
  have hR_pt : ComputableInPolyTime R encUnary encUnary :=
    unary_add' (unary_mul' (const 2) id') (const 2)
  have hgs_pt : ComputableInPolyTime gs encUnary (encList encDQPGate) :=
    computableInPolyTime_repeatCircuit hR_pt
      (computableInPolyTime_hadamardRound.comp ((const 0).prod id'))
  have hext_pt : ComputableInPolyTime extract (encPair encUnary (encList encBits))
      (encList encBits) := by
    let encIn := encPair encUnary (encList encBits)
    have hℓ := fst encUnary (encList encBits)
    have hhist := snd encUnary (encList encBits)
    have hlen := unary_add' (hR_pt.comp hℓ) (const 1)
    refine mapWithInput (f := fun (q : ℕ × List (List Bool)) (r : ℕ) =>
        q.2.getD (r * (2 * q.1)) []) (range.comp hlen) ?_
    have hq := fst encIn encUnary
    have hr := snd encIn encUnary
    exact listGetDWithInput (hhist.comp hq) (unary_mul' hr (unary_mul' (const 2) (hℓ.comp hq))) []
  refine ⟨gs, extract, hgs_pt, hext_pt, fun ℓ =>
    wellFormed_repeatCircuit (wellFormed_hadamardRound (by omega)), ?_⟩
  intro T ⟨hM, hI, _⟩ ℓ a b hab σ hσ ψ
  classical
  have hψ_apply (z : Fin ℓ → Bool) :
      ψ.ofLp z = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((if z = a then (1 : ℂ) else 0) + σ * (if z = b then (1 : ℂ) else 0)) := by
    simp only [ψ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  have hψ_a : ψ.ofLp a = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [hψ_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_right_of_eq_false _ _ (eq_false hab)]; ring
  have hψ_b : ψ.ofLp b = σ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [hψ_apply, ite_eq_right_of_eq_false _ _ (eq_false hab.symm),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]; ring
  have hψ_other (z : Fin ℓ → Bool) (hza : z ≠ a) (hzb : z ≠ b) : ψ.ofLp z = 0 := by
    rw [hψ_apply, ite_eq_right_of_eq_false _ _ (eq_false hza),
      ite_eq_right_of_eq_false _ _ (eq_false hzb)]; ring
  have hσ_norm : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hψ_unit : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq,
        ← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _) fun z _ hnot => by
          have hz1 : z ≠ a := fun h => hnot (by simp [h])
          have hz2 : z ≠ b := fun h => hnot (by simp [h])
          rw [hψ_other z hz1 hz2, norm_zero, zero_pow two_ne_zero],
        Finset.sum_pair hab, hψ_a, hψ_b, norm_mul, hσ_norm, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg ψ]
  have hstep_len : (hadamardRound 0 ℓ).length = 2 * ℓ := length_hadamardRound 0 ℓ
  have hgs_len : (gs ℓ).length = R ℓ * (2 * ℓ) := by
    dsimp only [gs]; rw [length_repeatCircuit, hstep_len]
  let ts : Fin (R ℓ + 1) → ℕ := fun r => r.val * (2 * ℓ)
  have hts_mono : Monotone ts := fun r₁ r₂ h => Nat.mul_le_mul_right _ h
  have hts_le : ts (Fin.last (R ℓ)) ≤ (gs ℓ).length := by simp [ts, hgs_len]
  have hst_chk (r : Fin (R ℓ + 1)) : stateAt ℓ (gs ℓ) ψ (ts r) = ψ := by
    dsimp only [ts, gs]; rw [← hstep_len]
    exact stateAt_repeatCircuit_checkpoint (fun φ => by
      rw [hstep_len]; exact stateAt_hadamardRound_self (by omega) φ) ψ (Nat.lt_succ_iff.mp r.isLt)
  let ia := BitString.equivFin ℓ a
  let ib := BitString.equivFin ℓ b
  have hiab : ia ≠ ib := fun h => hab ((BitString.equivFin ℓ).injective h)
  -- Checkpoint event: all checkpoints lie in `{ia, ib}` and both `ia` and `ib` are visited.
  let P (v : Fin (R ℓ + 1) → Fin (2 ^ ℓ)) : Prop :=
    (∀ r, v r = ia ∨ v r = ib) ∧ (∃ r, v r = ia) ∧ (∃ r, v r = ib)
  have hP_imp (h : Fin ((gs ℓ).length + 1) → Fin (2 ^ ℓ))
      (hP : P fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩) :
      ∀ s : List Bool,
        s ∈ extract (ℓ, DQPVerifier.decodeHistory ℓ ((gs ℓ).length + 1) h) ↔
          s = List.ofFn a ∨ s = List.ofFn b := by
    intro s
    rcases hP with ⟨hall, ⟨ra, hra⟩, ⟨rb, hrb⟩⟩
    constructor
    · intro hs
      obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hs
      have hr : r < R ℓ + 1 := List.mem_range.mp hr_mem
      have hts_lt : ts ⟨r, hr⟩ < (gs ℓ).length + 1 := by
        have := hts_mono (Fin.le_last ⟨r, hr⟩); omega
      rw [DQPVerifier.decodeHistory_eq]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hts_lt), List.getElem_ofFn]
      rcases hall ⟨r, hr⟩ with h1 | h2
      · left; dsimp only [ts] at h1; exact congrArg List.ofFn (by rw [h1]; simp [ia])
      · right; dsimp only [ts] at h2; exact congrArg List.ofFn (by rw [h2]; simp [ib])
    · rintro (rfl | rfl)
      · refine List.mem_map.mpr ⟨ra.val, List.mem_range.mpr ra.isLt, ?_⟩
        have hts_lt : ts ra < (gs ℓ).length + 1 := by
          have := hts_mono (Fin.le_last ra); omega
        rw [DQPVerifier.decodeHistory_eq]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hts_lt), List.getElem_ofFn]
        exact congrArg List.ofFn (by simpa [ia] using congrArg (BitString.equivFin ℓ).symm hra)
      · refine List.mem_map.mpr ⟨rb.val, List.mem_range.mpr rb.isLt, ?_⟩
        have hts_lt : ts rb < (gs ℓ).length + 1 := by
          have := hts_mono (Fin.le_last rb); omega
        rw [DQPVerifier.decodeHistory_eq]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hts_lt), List.getElem_ofFn]
        exact congrArg List.ofFn (by simpa [ib] using congrArg (BitString.equivFin ℓ).symm hrb)
  have hsub_hist :
      (∑ h ∈ (Finset.univ.filter fun h : Fin ((gs ℓ).length + 1) → Fin (2 ^ ℓ) =>
          P fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩),
          hiddenVariableHistoryProb T ℓ (gs ℓ) ψ h) ≤
      ∑ h ∈ (Finset.univ.filter fun h : Fin ((gs ℓ).length + 1) → Fin (2 ^ ℓ) =>
          ∀ s : List Bool,
            s ∈ extract (ℓ, DQPVerifier.decodeHistory ℓ ((gs ℓ).length + 1) h) ↔
              s = List.ofFn a ∨ s = List.ofFn b),
          hiddenVariableHistoryProb T ℓ (gs ℓ) ψ h :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_imp h (Finset.mem_filter.mp hh).2⟩)
      fun h _ _ => hiddenVariableHistoryProb_nonneg T ℓ (gs ℓ) hψ_unit h
  refine le_trans ?_ hsub_hist
  rw [sum_hiddenVariableHistoryProb_checkpoint_event hM ℓ (gs ℓ) hψ_unit ts hts_mono hts_le P]
  -- Drop the automatic support condition `∀ r, v r = ia ∨ v r = ib` via
  -- `checkpointProb_pos_mem_supp`.
  have hdrop_supp :
      (∑ v ∈ (Finset.univ.filter fun v : Fin (R ℓ + 1) → Fin (2 ^ ℓ) =>
          v 0 ∈ (Finset.univ : Finset (Fin (2 ^ ℓ))) ∧
          ∀ t ∈ ({ia, ib} : Finset (Fin (2 ^ ℓ))), ∃ r : Fin (R ℓ + 1), v r = t),
          checkpointProb T ℓ (gs ℓ) ψ ts v) =
      ∑ v ∈ Finset.univ.filter P, checkpointProb T ℓ (gs ℓ) ψ ts v := by
    symm
    refine Finset.sum_subset ?_ fun v hv hnot => ?_
    · intro v hv
      obtain ⟨_, ha, hb⟩ := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact ha
      · rw [Finset.mem_singleton.mp ht']; exact hb
    · by_contra hne
      have hpos : 0 < checkpointProb T ℓ (gs ℓ) ψ ts v :=
        lt_of_le_of_ne (checkpointProb_nonneg T ℓ (gs ℓ) hψ_unit ts v) (Ne.symm hne)
      obtain ⟨_, hall⟩ := (Finset.mem_filter.mp hv).2
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_,
        hall ia (by simp), hall ib (by simp)⟩
      have hsr := checkpointProb_pos_mem_supp hM ℓ (gs ℓ) hψ_unit ts hts_mono hts_le v hpos r
      rw [hst_chk r] at hsr
      by_contra hor; push Not at hor
      have hz1 : (BitString.equivFin ℓ).symm (v r) ≠ a :=
        fun h => hor.1 ((BitString.equivFin ℓ).symm.injective (by simpa [ia]))
      have hz2 : (BitString.equivFin ℓ).symm (v r) ≠ b :=
        fun h => hor.2 ((BitString.equivFin ℓ).symm.injective (by simpa [ib]))
      rw [hψ_other _ hz1 hz2, norm_zero, zero_pow two_ne_zero] at hsr
      exact lt_irrefl 0 hsr
  rw [← hdrop_supp]
  have hvis := sum_checkpointProb_visit_all_ge hM ℓ (gs ℓ) hψ_unit ts hts_mono hts_le
    Finset.univ {ia, ib} (1 / 2) (by norm_num) (by norm_num)
    (fun _ i j hij => by
      exfalso; rcases hij with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h (Finset.mem_univ _)) ?_
  · have hmass : (∑ u : Fin (2 ^ ℓ),
        ‖(stateAt ℓ (gs ℓ) ψ (ts 0)).ofLp ((BitString.equivFin ℓ).symm u)‖ ^ 2) = 1 := by
      rw [hst_chk 0, Fintype.sum_equiv (BitString.equivFin ℓ).symm _ (fun x => ‖ψ.ofLp x‖ ^ 2)
        fun _ => rfl, ← EuclideanSpace.norm_sq_eq, hψ_unit, one_pow]
    rw [hmass, one_mul, Finset.card_pair hiab] at hvis
    refine le_trans ?_ hvis
    have hexp_bound : (2 : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 * ℓ + 2) ≤ Real.exp (-(ℓ : ℝ)) := by
      have h14 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (le_trans Real.exp_one_lt_three.le (by norm_num))
      have hpow : (1 / 4 : ℝ) ^ ℓ ≤ Real.exp (-(ℓ : ℝ)) := by
        calc (1 / 4 : ℝ) ^ ℓ ≤ (Real.exp (-1)) ^ ℓ := pow_le_pow_left₀ (by norm_num) h14 ℓ
          _ = Real.exp ((ℓ : ℝ) * -1) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-(ℓ : ℝ)) := by ring_nf
      have hlhs : (2 : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 * ℓ + 2) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ ℓ := by
        rw [pow_add, pow_mul]; norm_num; ring
      rw [hlhs]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) ℓ]
    dsimp only [R] at hvis ⊢
    linarith
  · intro r u _ hsupp t ht hut
    rw [hst_chk r.castSucc] at hsupp
    set xu := (BitString.equivFin ℓ).symm u
    set xt := (BitString.equivFin ℓ).symm t
    have hxu_ab : xu = a ∨ xu = b := by
      by_contra h; push Not at h
      rw [hψ_other xu h.1 h.2, norm_zero, zero_pow two_ne_zero] at hsupp; exact lt_irrefl 0 hsupp
    have hxt_ab : xt = a ∨ xt = b := by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · left; simp [xt, ia]
      · right; dsimp only [xt]; rw [Finset.mem_singleton.mp ht']; simp [ib]
    have hxut : xu ≠ xt := fun h => hut ((BitString.equivFin ℓ).symm.injective h)
    have hlen_diff : ts r.succ - ts r.castSucc = 2 * ℓ := by
      dsimp only [ts]; change (r.val + 1) * (2 * ℓ) - r.val * (2 * ℓ) = 2 * ℓ
      rw [Nat.succ_mul]; omega
    rw [hlen_diff]
    have hslice : ∀ s : ℕ, (hs : s < 2 * ℓ) →
        ∃ hlt : ts r.castSucc + s < (gs ℓ).length,
          (gs ℓ)[ts r.castSucc + s]'hlt = (hadamardRound 0 ℓ)[s]'(by
            rw [length_hadamardRound]; exact hs) := by
      intro s hs
      have h1 := getElem_repeatCircuit (R := R ℓ) (r := r.val) (s := s) (step := hadamardRound 0 ℓ)
        r.isLt (by rw [hstep_len]; exact hs)
      refine ⟨by dsimp only [ts]; simp only [Fin.val_castSucc]; rw [hgs_len]
                 have : (r.val + 1) * (2 * ℓ) ≤ R ℓ * (2 * ℓ) := Nat.mul_le_mul_right _ r.isLt
                 rw [Nat.succ_mul] at this; omega, ?_⟩
      have hidx_eq : ts r.castSucc + s = r.val * (hadamardRound 0 ℓ).length + s := by
        dsimp only [ts]; rw [hstep_len, Fin.val_castSucc]
      simp only [hidx_eq]; exact h1
    have hsign : (stateAt ℓ (gs ℓ) ψ (ts r.castSucc)).ofLp xt =
        (stateAt ℓ (gs ℓ) ψ (ts r.castSucc)).ofLp xu ∨
        (stateAt ℓ (gs ℓ) ψ (ts r.castSucc)).ofLp xt =
        -(stateAt ℓ (gs ℓ) ψ (ts r.castSucc)).ofLp xu := by
      rw [hst_chk r.castSucc]
      rcases hxu_ab with h1 | h1 <;> rcases hxt_ab with h2 | h2
      · exact absurd (h1.trans h2.symm) hxut
      · rw [h1, h2, hψ_a, hψ_b]; rcases hσ with rfl | rfl
        · left; ring
        · right; ring
      · rw [h1, h2, hψ_a, hψ_b]; rcases hσ with rfl | rfl
        · left; ring
        · right; ring
      · exact absurd (h1.trans h2.symm) hxut
    have heq := hvTrans_hadamardRound_pair_eq_half hM hI ℓ 0 ℓ (by omega) (gs ℓ) hψ_unit hslice
      Set.univ (fun _ _ i j hij => by exfalso; rcases hij with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h trivial)
      xu xt hxut trivial trivial (fun i hi => by omega)
      (fun z _ h1 h2 => by
        rw [hst_chk r.castSucc]
        rcases hxu_ab with ha1 | hb1 <;> rcases hxt_ab with ha2 | hb2
        · exact absurd (ha1.trans ha2.symm) hxut
        · exact hψ_other z (ha1 ▸ h1) (hb2 ▸ h2)
        · exact hψ_other z (ha2 ▸ h2) (hb1 ▸ h1)
        · exact absurd (hb1.trans hb2.symm) hxut)
      (by rw [hst_chk r.castSucc]; exact hsupp) hsign
    have hu_eq : BitString.equivFin ℓ xu = u := Equiv.apply_symm_apply _ u
    have ht_eq : BitString.equivFin ℓ xt = t := Equiv.apply_symm_apply _ t
    rw [hu_eq, ht_eq] at heq
    exact heq.ge

private def genJuggleK (M : ℕ → ℕ) (ℓ : ℕ) : ℕ := (2 * M ℓ).size

private def genJuggleAnc (M hashOutStart : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  hashOutStart (ℓ + genJuggleK M ℓ) + (ℓ + genJuggleK M ℓ)

private def genJuggleStep (M : ℕ → ℕ) (hashGen : List Bool → List GateCode) (ℓ : ℕ) :
    List DQPGate :=
  hashJuggleStep hashGen 0 ℓ (genJuggleK M ℓ) ℓ

private def genJuggleR (M : ℕ → ℕ) (ℓ : ℕ) : ℕ := 16 * M ℓ * (ℓ + M ℓ)

private def genJuggleCircuit (M : ℕ → ℕ) (hashGen : List Bool → List GateCode) (ℓ : ℕ) :
    List DQPGate :=
  repeatCircuit (genJuggleR M ℓ) (genJuggleStep M hashGen ℓ)

private def genJuggleExtract (M : ℕ → ℕ) (hashGen : List Bool → List GateCode)
    (q : ℕ × List (List Bool)) : List (List Bool) :=
  (List.range (genJuggleR M q.1 + 1)).map fun r =>
    (q.2.getD (r * (genJuggleStep M hashGen q.1).length) []).take q.1

private theorem lemma_generalized_juggle_prob (M : ℕ → ℕ) (hM_pos : ∀ ℓ, 1 ≤ M ℓ)
    {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (htgt : ∀ x c, c ∈ hashGen x → hashInLen x.length ≤ target c)
    (hsem : ∀ (xLen k W : ℕ),
      let n := xLen + k
      hashOutStart n + n ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, hashInLen n ≤ p → p < hashOutStart n → readBit X p = false) →
      (∀ p, xLen ≤ p → p < n → readBit X p = false) →
      let xBits := (List.range xLen).map (readBit X)
      let seedBits := (List.range (6 * gfHalfDeg n)).map fun j => readBit X (n + j)
      ∀ p, readBit (classicalRun (hashGen (hashParamBits xLen k)) X) p =
        if hashOutStart n ≤ p ∧ p < hashOutStart n + k then
          readBit X p ^^
            (gfHash3Bits (gfHalfDeg n) k seedBits xBits).getD (p - hashOutStart n) false
        else readBit X p)
    (T : HiddenVariableTheory) (hT : IsValidHiddenVariableTheory T)
    (ℓ : ℕ) (S : Finset (Fin ℓ → Bool)) (hS_ne : S.Nonempty) (hS_le : S.card ≤ M ℓ) :
    let anc := genJuggleAnc M hashOutStart
    let gs := genJuggleCircuit M hashGen
    let extract := genJuggleExtract M hashGen
    let ψS : Qubits ℓ := (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x ∈ S, ket x
    1 - Real.exp (-(ℓ : ℝ)) ≤
      ∑ h ∈ (@Finset.filter _ (fun h : Fin ((gs ℓ).length + 1) → Fin (2 ^ (ℓ + anc ℓ)) =>
          ∀ s : List Bool,
            s ∈ extract (ℓ, DQPVerifier.decodeHistory (ℓ + anc ℓ) ((gs ℓ).length + 1) h) ↔
              ∃ x ∈ S, s = List.ofFn x)
          (fun _ => Classical.propDecidable _) Finset.univ),
        hiddenVariableHistoryProb T (ℓ + anc ℓ) (gs ℓ)
          (witnessInitState (anc := anc ℓ) ψS) h := by
  intro anc gs extract ψS
  classical
  obtain ⟨hM, hI, _⟩ := hT
  set m := ℓ + anc ℓ
  set k := genJuggleK M ℓ
  set R := genJuggleR M ℓ
  set step := genJuggleStep M hashGen ℓ
  set ψ₀ := witnessInitState (anc := anc ℓ) ψS
  have hS_pos : 0 < S.card := hS_ne.card_pos
  have hψS_apply (x : Fin ℓ → Bool) :
      ψS.ofLp x = if x ∈ S then (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
    simp only [ψS, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply]
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single x (fun y _ hyx =>
          ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hyx)))
        (fun h => absurd hx h)]
      simp only [↓reduceIte, hx, mul_one]
    · rw [Finset.sum_eq_zero (fun y hy =>
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hx (by rw [h]; exact hy)))]
      simp only [hx, ↓reduceIte, mul_zero]
  have hψS_unit : ‖ψS‖ = 1 := by
    have hsq : ‖ψS‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [hψS_apply]
      have hite : ∀ x : Fin ℓ → Bool,
          ‖if x ∈ S then (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 =
            if x ∈ S then (1 / (S.card : ℝ)) else 0 := fun x => by
        split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
            Real.sq_sqrt (by positivity), one_div]
        · simp
      simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (by positivity : (S.card : ℝ) ≠ 0)]
    nlinarith [norm_nonneg ψS]
  have hψ₀_unit : ‖ψ₀‖ = 1 := by rw [norm_witnessInitState, hψS_unit]
  let pad0 (x : Fin ℓ → Bool) : Fin m → Bool := fun j =>
    if hj : j.val < ℓ then x ⟨j.val, hj⟩ else false
  have hψ₀_apply (z : Fin m → Bool) :
      ψ₀.ofLp z =
        if (∀ j : Fin m, ℓ ≤ j.val → z j = false) ∧ sliceBits 0 ℓ (by omega) z ∈ S then
          (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ)
        else 0 := by
    dsimp only [ψ₀]; rw [witnessInitState_eq]
    rw [embedState_apply]
    have hiff : AgreeOff (Fin.castLEEmb (Nat.le_add_right ℓ (anc ℓ))) z (fun _ => false) ↔
        (∀ j : Fin m, ℓ ≤ j.val → z j = false) := by
      constructor
      · intro h j hj
        refine h j fun i => ?_
        have hi := i.isLt
        intro heq
        have : i.val = j.val := congrArg Fin.val heq
        omega
      · intro h j hj
        refine h j ?_
        by_contra hlt
        exact hj ⟨j.val, by omega⟩ (Fin.ext rfl)
    have hslice_eq : (z ∘ Fin.castLEEmb (Nat.le_add_right ℓ (anc ℓ))) =
        sliceBits 0 ℓ (by omega) z := by
      funext i; exact congrArg z (Fin.ext (by simp))
    rw [hslice_eq, hψS_apply]
    by_cases h1 : ∀ j : Fin m, ℓ ≤ j.val → z j = false
    · have h1' := hiff.mpr h1
      by_cases h2 : sliceBits 0 ℓ (by omega) z ∈ S
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1'), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1'), ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 h.2)]
    · have h1' : ¬ AgreeOff (Fin.castLEEmb (Nat.le_add_right ℓ (anc ℓ))) z (fun _ => false) :=
        mt hiff.mp h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1'),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 h.1)]
  have hzero_anc : ∀ z : Fin m → Bool, ψ₀.ofLp z ≠ 0 → ∀ j : Fin m, ℓ ≤ j.val → z j = false := by
    intro z hz
    rw [hψ₀_apply] at hz
    split_ifs at hz with hc
    · exact hc.1
    · exact absurd rfl hz
  have hpad0_slice (x : Fin ℓ → Bool) : sliceBits 0 ℓ (by omega) (pad0 x) = x := by
    funext i; simp [sliceBits_apply, pad0, i.isLt]
  have hpad0_zero (x : Fin ℓ → Bool) : ∀ j : Fin m, ℓ ≤ j.val → pad0 x j = false := by
    intro j hj; simp [pad0, show ¬ j.val < ℓ by omega]
  have hpad0_amp (x : Fin ℓ → Bool) (hx : x ∈ S) :
      ψ₀.ofLp (pad0 x) = (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [hψ₀_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨hpad0_zero x, by rwa [hpad0_slice]⟩)]
  have hpad0_inj : Function.Injective pad0 := fun x₁ x₂ h => funext fun i => by
    have := congrFun h ⟨i.val, by omega⟩; simpa [pad0, i.isLt] using this
  have hpad0_eq (z : Fin m → Bool) (hz0 : ∀ j : Fin m, ℓ ≤ j.val → z j = false) :
      z = pad0 (sliceBits 0 ℓ (by omega) z) := by
    funext j; dsimp only [pad0]; simp only [sliceBits_apply]
    split_ifs with hj
    · exact congrArg z (Fin.ext (by simp))
    · exact hz0 j (by omega)
  have hpad0_take (x : Fin ℓ → Bool) : (List.ofFn (pad0 x)).take ℓ = List.ofFn x := by
    apply List.ext_getElem (by simp [m])
    intro i hi _
    simp only [List.length_take, List.length_ofFn] at hi
    have hilt : i < ℓ := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    simp [pad0, hilt]
  have hgs_len : (gs ℓ).length = R * step.length := length_repeatCircuit R step
  let ts : Fin (R + 1) → ℕ := fun r => r.val * step.length
  have hts_mono : Monotone ts := fun r₁ r₂ h => Nat.mul_le_mul_right _ h
  have hts_le : ts (Fin.last R) ≤ (gs ℓ).length := by simp [ts, hgs_len]
  have hst_chk (r : Fin (R + 1)) : stateAt m (gs ℓ) ψ₀ (ts r) = ψ₀ := by
    exact stateAt_repeatCircuit_checkpoint
      (stateAt_hashJuggleStep_self hOS_ge hcls (by omega) le_rfl) ψ₀ (Nat.lt_succ_iff.mp r.isLt)
  let Targets : Finset (Fin (2 ^ m)) := S.image fun x => BitString.equivFin m (pad0 x)
  have hTargets_card : Targets.card = S.card :=
    Finset.card_image_of_injective S ((BitString.equivFin m).injective.comp hpad0_inj)
  let P (v : Fin (R + 1) → Fin (2 ^ m)) : Prop :=
    (∀ r, v r ∈ Targets) ∧ (∀ t ∈ Targets, ∃ r : Fin (R + 1), v r = t)
  have hP_imp (h : Fin ((gs ℓ).length + 1) → Fin (2 ^ m))
      (hP : P fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩) :
      ∀ s : List Bool,
        s ∈ extract (ℓ, DQPVerifier.decodeHistory m ((gs ℓ).length + 1) h) ↔
          ∃ x ∈ S, s = List.ofFn x := by
    intro s
    rcases hP with ⟨hall, hvis⟩
    constructor
    · intro hs
      obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hs
      have hr : r < R + 1 := List.mem_range.mp hr_mem
      have hts_lt : ts ⟨r, hr⟩ < (gs ℓ).length + 1 := by
        have := hts_mono (Fin.le_last ⟨r, hr⟩); omega
      obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.mp (hall ⟨r, hr⟩)
      dsimp only [ts] at hxeq
      refine ⟨x, hxS, ?_⟩
      rw [DQPVerifier.decodeHistory_eq]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hts_lt),
        List.getElem_ofFn, ← hxeq]
      simpa only [Equiv.symm_apply_apply] using hpad0_take x
    · rintro ⟨x, hxS, rfl⟩
      obtain ⟨r, hr⟩ := hvis (BitString.equivFin m (pad0 x)) (Finset.mem_image.mpr ⟨x, hxS, rfl⟩)
      dsimp only [ts] at hr
      refine List.mem_map.mpr ⟨r.val, List.mem_range.mpr r.isLt, ?_⟩
      have hts_lt : ts r < (gs ℓ).length + 1 := by
        have := hts_mono (Fin.le_last r); omega
      rw [DQPVerifier.decodeHistory_eq]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hts_lt),
        List.getElem_ofFn, hr]
      simpa only [Equiv.symm_apply_apply] using hpad0_take x
  have hsub_hist :
      (∑ h ∈ (Finset.univ.filter fun h : Fin ((gs ℓ).length + 1) → Fin (2 ^ m) =>
          P fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩),
          hiddenVariableHistoryProb T m (gs ℓ) ψ₀ h) ≤
      ∑ h ∈ (Finset.univ.filter fun h : Fin ((gs ℓ).length + 1) → Fin (2 ^ m) =>
          ∀ s : List Bool,
            s ∈ extract (ℓ, DQPVerifier.decodeHistory m ((gs ℓ).length + 1) h) ↔
              ∃ x ∈ S, s = List.ofFn x),
          hiddenVariableHistoryProb T m (gs ℓ) ψ₀ h :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_imp h (Finset.mem_filter.mp hh).2⟩)
      fun h _ _ => hiddenVariableHistoryProb_nonneg T m (gs ℓ) hψ₀_unit h
  refine le_trans ?_ hsub_hist
  rw [sum_hiddenVariableHistoryProb_checkpoint_event hM m (gs ℓ) hψ₀_unit ts hts_mono hts_le P]
  have hdrop_supp :
      (∑ v ∈ (Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) =>
          v 0 ∈ (Finset.univ : Finset (Fin (2 ^ m))) ∧
          ∀ t ∈ Targets, ∃ r : Fin (R + 1), v r = t),
          checkpointProb T m (gs ℓ) ψ₀ ts v) =
      ∑ v ∈ Finset.univ.filter P, checkpointProb T m (gs ℓ) ψ₀ ts v := by
    symm
    refine Finset.sum_subset (fun v hv => by
        obtain ⟨_, hvis⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hvis⟩)
      fun v hv hnot => ?_
    by_contra hne
    have hpos : 0 < checkpointProb T m (gs ℓ) ψ₀ ts v :=
      lt_of_le_of_ne (checkpointProb_nonneg T m (gs ℓ) hψ₀_unit ts v) (Ne.symm hne)
    obtain ⟨_, hvis⟩ := (Finset.mem_filter.mp hv).2
    apply hnot
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_, hvis⟩
    have hsr := checkpointProb_pos_mem_supp hM m (gs ℓ) hψ₀_unit ts hts_mono hts_le v hpos r
    rw [hst_chk r] at hsr
    set z := (BitString.equivFin m).symm (v r)
    have hzne : ψ₀.ofLp z ≠ 0 := fun h0 => by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsr; exact lt_irrefl 0 hsr
    rw [hψ₀_apply] at hzne
    split_ifs at hzne with hc
    · refine Finset.mem_image.mpr ⟨sliceBits 0 ℓ (by omega) z, hc.2, ?_⟩
      rw [← hpad0_eq z hc.1]; exact Equiv.apply_symm_apply _ (v r)
    · exact absurd rfl hzne
  rw [← hdrop_supp]
  have hk_lo : 2 * M ℓ ≤ 2 ^ k := le_of_lt (Nat.lt_size_self (2 * M ℓ))
  have hk_hi : 2 ^ k ≤ 4 * M ℓ := by
    have hpos2M : 0 < 2 * M ℓ := by have := hM_pos ℓ; omega
    have hsz_pos : 0 < k := by
      by_contra h0; have hz : k = 0 := by omega
      have hlt := Nat.lt_size_self (2 * M ℓ)
      dsimp only [k, genJuggleK] at hz; rw [hz] at hlt; omega
    have h1 : 2 ^ (k - 1) ≤ 2 * M ℓ := by
      by_contra hlt
      have hle : k ≤ k - 1 := Nat.size_le.mpr (by omega)
      omega
    calc 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      _ ≤ 2 * (2 * M ℓ) := Nat.mul_le_mul_left 2 h1
      _ = 4 * M ℓ := by ring
  have hsupp_card : (Finset.univ.filter fun z : Fin m → Bool =>
      BitString.equivFin m z ∈ (Set.univ : Set (Fin (2 ^ m))) ∧ ψ₀.ofLp z ≠ 0).card ≤ M ℓ := by
    have hsub : (Finset.univ.filter fun z : Fin m → Bool =>
        BitString.equivFin m z ∈ (Set.univ : Set (Fin (2 ^ m))) ∧ ψ₀.ofLp z ≠ 0) ⊆
        S.image pad0 := by
      intro z hz
      have hne := (Finset.mem_filter.mp hz).2.2
      rw [hψ₀_apply] at hne
      split_ifs at hne with hc
      · exact Finset.mem_image.mpr ⟨sliceBits 0 ℓ (by omega) z, hc.2, (hpad0_eq z hc.1).symm⟩
      · exact absurd rfl hne
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hS_le)
  have hδ0 : (0 : ℝ) ≤ 1 / (16 * (M ℓ : ℝ)) := by positivity
  have hδ1 : (1 / (16 * (M ℓ : ℝ))) ≤ 1 := by
    have : (1 : ℝ) ≤ (M ℓ : ℝ) := by exact_mod_cast hM_pos ℓ
    rw [div_le_one (by positivity)]; linarith
  have hvis := sum_checkpointProb_visit_all_ge hM m (gs ℓ) hψ₀_unit ts hts_mono hts_le
    Finset.univ Targets (1 / (16 * (M ℓ : ℝ))) hδ0 hδ1
    (fun _ i j hij => by
      exfalso; rcases hij with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h (Finset.mem_univ _)) ?_
  · have hmass : (∑ u : Fin (2 ^ m),
        ‖(stateAt m (gs ℓ) ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) = 1 := by
      rw [hst_chk 0, Fintype.sum_equiv (BitString.equivFin m).symm _ (fun x => ‖ψ₀.ofLp x‖ ^ 2)
        fun _ => rfl, ← EuclideanSpace.norm_sq_eq, hψ₀_unit, one_pow]
    rw [hmass, one_mul, hTargets_card] at hvis
    refine le_trans ?_ hvis
    have hS_leR : (S.card : ℝ) ≤ (M ℓ : ℝ) := by exact_mod_cast hS_le
    have hdec := mul_one_sub_inv_pow_le_exp (hM_pos ℓ) ℓ
    have h1 : (S.card : ℝ) * (1 - 1 / (16 * (M ℓ : ℝ))) ^ R ≤
        (M ℓ : ℝ) * (1 - 1 / (16 * (M ℓ : ℝ))) ^ R :=
      mul_le_mul_of_nonneg_right hS_leR (pow_nonneg (by linarith) R)
    dsimp only [R, genJuggleR] at h1 hvis ⊢
    linarith
  · intro r u _ hsupp t ht hut
    rw [hst_chk r.castSucc] at hsupp
    set zu := (BitString.equivFin m).symm u
    set zt := (BitString.equivFin m).symm t
    have hzu_ne : ψ₀.ofLp zu ≠ 0 := fun h0 => by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsupp; exact lt_irrefl 0 hsupp
    have hzu_val : ψ₀.ofLp zu = (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [hψ₀_apply] at hzu_ne ⊢
      split_ifs at hzu_ne ⊢
      · rfl
      · exact absurd rfl hzu_ne
    obtain ⟨xt, hxtS, hxt_eq⟩ := Finset.mem_image.mp ht
    have hzt_eq : zt = pad0 xt := by
      dsimp only [zt]; rw [← hxt_eq]; exact Equiv.symm_apply_apply _ _
    have hzt_val : ψ₀.ofLp zt = (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [hzt_eq]; exact hpad0_amp xt hxtS
    have hlen_diff : ts r.succ - ts r.castSucc = step.length := by
      dsimp only [ts]; change (r.val + 1) * step.length - r.val * step.length = step.length
      rw [Nat.succ_mul]; omega
    rw [hlen_diff]
    have hslice : ∀ s : ℕ, (hs : s < step.length) →
        ∃ hlt : ts r.castSucc + s < (gs ℓ).length, (gs ℓ)[ts r.castSucc + s]'hlt = step[s]'hs := by
      intro s hs
      have h1 := getElem_repeatCircuit (R := R) (r := r.val) (s := s) (step := step) r.isLt hs
      refine ⟨by dsimp only [ts]; simp only [Fin.val_castSucc]; rw [hgs_len]
                 have : (r.val + 1) * step.length ≤ R * step.length :=
                   Nat.mul_le_mul_right _ r.isLt
                 rw [Nat.succ_mul] at this; omega, ?_⟩
      have hidx_eq : ts r.castSucc + s = r.val * step.length + s := by
        dsimp only [ts]; simp only [Fin.val_castSucc]
      simp only [hidx_eq]; exact h1
    have hres := hvTrans_hashJuggleStep_pair_ge hM hI hOS_ge hcls htgt hsem
      m 0 ℓ k ℓ (M ℓ) (by omega)
      (by dsimp only [m, anc, genJuggleAnc, k]; omega)
      (hM_pos ℓ) hk_lo hk_hi (gs ℓ) hψ₀_unit
      hslice Set.univ (fun _ _ _ => Iff.rfl)
      (by rw [hst_chk r.castSucc]; exact hzero_anc)
      (by rw [hst_chk r.castSucc]; convert hsupp_card)
      zu zt (fun h => hut ((BitString.equivFin m).symm.injective h)) trivial trivial
      (fun i hi => by
        have h1 : ℓ ≤ i.val := by omega
        rw [hzero_anc zu hzu_ne i h1, hzt_eq, hpad0_zero xt i h1])
      (by rw [hst_chk r.castSucc]; exact hsupp)
      (Or.inl (by rw [hst_chk r.castSucc, hzt_val, hzu_val]))
    have hu_eq : BitString.equivFin m zu = u := Equiv.apply_symm_apply _ u
    have ht_eq : BitString.equivFin m zt = t := Equiv.apply_symm_apply _ t
    rw [hu_eq, ht_eq] at hres
    exact hres

/-- **Lemma `lemma:generalized-juggle`** (`main.tex:608–615`):
for any polynomial-time computable support-size bound `M : ℕ → ℕ` (`1 ≤ M ℓ`), there exist a
polynomial-time uniform `DQP` circuit family `(anc, gs)` and polynomial-time classical extractor
`extract` that, given a single copy of `|S|^{-1/2} ∑_{x ∈ S} |x⟩` (`∅ ≠ S ⊆ {0, 1}^ℓ`,
`|S| ≤ M ℓ`), recovers the exact support `S` with probability at least `1 - e^{-ℓ}` under every
valid hidden-variable theory `T`. -/
theorem lemma_generalized_juggle (M : ℕ → ℕ)
    (hM_pt : ComputableInPolyTime M encUnary encUnary) (hM_pos : ∀ ℓ, 1 ≤ M ℓ) :
    ∃ (anc : ℕ → ℕ) (gs : ℕ → List DQPGate) (extract : ℕ × List (List Bool) → List (List Bool)),
      ComputableInPolyTime anc encUnary encUnary ∧
      ComputableInPolyTime gs encUnary (encList encDQPGate) ∧
      ComputableInPolyTime extract (encPair encUnary (encList encBits)) (encList encBits) ∧
      (∀ ℓ, ∀ g ∈ gs ℓ, g.WellFormed (ℓ + anc ℓ)) ∧
      ∀ (T : HiddenVariableTheory), IsValidHiddenVariableTheory T →
        ∀ (ℓ : ℕ) (S : Finset (Fin ℓ → Bool)), S.Nonempty → S.card ≤ M ℓ →
          let ψS : Qubits ℓ := (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x ∈ S, ket x
          1 - Real.exp (-(ℓ : ℝ)) ≤
            ∑ h ∈ (@Finset.filter _ (fun h : Fin ((gs ℓ).length + 1) → Fin (2 ^ (ℓ + anc ℓ)) =>
                ∀ s : List Bool,
                  s ∈ extract (ℓ, DQPVerifier.decodeHistory (ℓ + anc ℓ) ((gs ℓ).length + 1) h) ↔
                    ∃ x ∈ S, s = List.ofFn x)
                (fun _ => Classical.propDecidable _) Finset.univ),
              hiddenVariableHistoryProb T (ℓ + anc ℓ) (gs ℓ)
                (witnessInitState (anc := anc ℓ) ψS) h := by
  obtain ⟨hashOutStart, hashGen, hOS_pt, hgen_pt, hOS_ge, hcls, htgt, hsem⟩ :=
    exists_cleanHashCircuitFamily
  have hk_pt : ComputableInPolyTime (genJuggleK M) encUnary encUnary :=
    (computableInPolyTime_natSize.comp (unary_mul' (const 2) hM_pt)).of_enc_eq fun _ => rfl
  have hanc_pt : ComputableInPolyTime (genJuggleAnc M hashOutStart) encUnary encUnary :=
    (unary_add' (hOS_pt.comp (unary_add' id' hk_pt)) (unary_add' id' hk_pt)).of_enc_eq fun _ => rfl
  have hstep_pt : ComputableInPolyTime (genJuggleStep M hashGen) encUnary (encList encDQPGate) :=
    ((computableInPolyTime_hashJuggleStep hgen_pt).comp
      (((const 0).prod id').prod (hk_pt.prod id'))).of_enc_eq fun _ => rfl
  have hR_pt : ComputableInPolyTime (genJuggleR M) encUnary encUnary :=
    (unary_mul' (unary_mul' (const 16) hM_pt) (unary_add' id' hM_pt)).of_enc_eq fun _ => rfl
  have hgs_pt : ComputableInPolyTime (genJuggleCircuit M hashGen) encUnary (encList encDQPGate) :=
    (computableInPolyTime_repeatCircuit hR_pt hstep_pt).of_enc_eq fun _ => rfl
  have hext_pt : ComputableInPolyTime (genJuggleExtract M hashGen)
      (encPair encUnary (encList encBits)) (encList encBits) := by
    let encIn := encPair encUnary (encList encBits)
    have hℓ := fst encUnary (encList encBits)
    have hhist := snd encUnary (encList encBits)
    have hlen : ComputableInPolyTime (fun q : ℕ × List (List Bool) => genJuggleR M q.1 + 1)
        encIn encUnary :=
      (unary_add' (hR_pt.comp hℓ) (const 1)).of_enc_eq fun _ => rfl
    have hq := fst encIn encUnary
    have hr := snd encIn encUnary
    have hstepLen := (length_list encDQPGate).comp (hstep_pt.comp (hℓ.comp hq))
    have hstr := listGetDWithInput (hhist.comp hq) (unary_mul' hr hstepLen) []
    have hbody : ComputableInPolyTime
        (fun qr : (ℕ × List (List Bool)) × ℕ =>
          (qr.1.2.getD (qr.2 * (genJuggleStep M hashGen qr.1.1).length) []).take qr.1.1)
        (encPair encIn encUnary) encBits :=
      (bitsTakeWithInput hstr (hℓ.comp hq)).of_enc_eq fun _ => rfl
    exact (mapWithInput (f := fun (q : ℕ × List (List Bool)) (r : ℕ) =>
        (q.2.getD (r * (genJuggleStep M hashGen q.1).length) []).take q.1)
      (range.comp hlen) hbody).of_enc_eq fun _ => rfl
  exact ⟨genJuggleAnc M hashOutStart, genJuggleCircuit M hashGen, genJuggleExtract M hashGen,
    hanc_pt, hgs_pt, hext_pt,
    fun ℓ => wellFormed_repeatCircuit (wellFormed_hashJuggleStep hOS_ge hcls (by omega) le_rfl),
    fun T hT ℓ S hS_ne hS_le =>
      lemma_generalized_juggle_prob M hM_pos hOS_ge hcls htgt hsem T hT ℓ S hS_ne hS_le⟩

end Papers.arxiv_2403_02543
