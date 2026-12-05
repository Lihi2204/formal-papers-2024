module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Fuidio, Eduardo Canale, Rafael
   Sotelo, "QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems",
   arXiv:2409.04476, https://arxiv.org/abs/2409.04476v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Optimization.Qubo.Basic
public import Papers.arxiv_2409_04476.CoilInTheBox
public import Papers.arxiv_2409_04476.SnakeInTheBox

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Witnesses and Repairs for `arXiv:2409.04476v1`

Formal counterexamples on genuine carriers under all stated hypotheses witnessing mathematical
discrepancies in `arXiv:2409.04476v1`:

1. Omission of `n ≥ 2` in the CITB QUBO theorem (`\label{theorem_CITB}`, lines 401–405 and
   864–867) and the vertex-count identity `|V_1| = 2^{n+1} - 4` (line 354): at `n = 1`, `(0, 0, 0)`
   minimizes `quboCitbCube 1 10 10 1 3 3` with `domSet 0 = ∅`, `hcCitb 0 = 1`, `|V_1| = 1`, and
   `Q_1` has no cycles.
2. False single-coordinate flip bound `H_R(x̂, p̂, ŝ) ≤ H_R(x, p, s) + 1` in the Appendix proof
   of CITB correctness (lines 890 and 906): single flips can increase `hrCitb` by `+4` (or `+2`
   from a valid cycle), and on an explicit `n = 3` non-injective binary assignment the single-flip
   construction strictly increases `quboCitbCube 3 20 20 1 9 9` by `+17`.
3. False zero-energy evaluation `Q(0, 0, 0) = 0` in Appendix Case 4 (lines 916 and 923):
   `quboCitbCube n α β γ δ ε 0 0 0 = δ ≠ 0` whenever `δ > 0`.
4. Literal edge definition `E_cycles = {{i, v} | i ∈ {1, n}, v ∈ V_cycles}` (line 240) versus
   Figure 1 (`{1, k}` and `{k, (1, k)}`): at `n = 3`, the literal definition disconnects vertex `4`
   from `(1, 4)` and prevents `{1, 2, 3, 4, (1, 4)}` from inducing `C_5`.
5. SITB `H_C = 1` characterization and `n ≥ 2` non-Hamiltonian claim (lines 220, 846, 848):
   `hcSitb hN 0 = 1` with `domSet 0 = ∅` and disconnected induced subgraph, while `Q_0` and `Q_1`
   admit `2^n`-vertex induced paths.
6. General longest-induced-cycle claim and SITB/CITB swap (lines 362–364): `citbGadgetGraph N`
   is `C_3`-free for all `N`, and on `K_3 = ⊤ : SimpleGraph (Fin 3)` (`N = 3`,
   `(20, 20, 1, 4, 7)`), `(0, 0, 0)` minimizes `quboCitb` with `domSet 0 = ∅`, missing `C_3`.

## Main declarations

- `erratum_theorem_citb_dim_one`
- `erratum_appendix_citb_case2_hr_and_qubo_increase`
- `erratum_appendix_citb_case4_zero_energy`
- `litCitbEcycGraph`, `erratum_literal_ecyc_breaks_five_cycle`
- `erratum_hcSitb_empty_set_and_zero_vec`
- `erratum_citbGadgetGraph_triangle_free`, `erratum_citb_triangle_graph_fails`

## Source correspondence

- Lines 220, 240, 354, 362–364, 401–405, 846–857, and 864–927 of
  `main.tex`.
-/

public section

namespace Papers.arxiv_2409_04476

open PaperLib

/-! ### Section 1: Dimension `n = 1` Counterexample to the Unqualified CITB Claim -/

section DimOneErratum

/-- Dimension `n = 1` counterexample under valid CITB parameters `(α, β, γ, δ, ε) = (10, 10, 1, 3,
3)`: `(0, 0, 0)` is a global binary minimizer `IsCitbCubeMin 1 10 10 1 3 3 0 0 0` with empty
domain, `hcCitb 0 = 1`, `|CitbVertex 1| = 1 ≠ 2^(1+1) - 4`, and no cycle in `Q_1`. -/
theorem erratum_theorem_citb_dim_one :
    (0 : ℝ) < 1 ∧ (2 ^ 1 : ℝ) * 1 < 3 ∧ (1 : ℝ) + 3 + 3 < 10 ∧
      IsCitbCubeMin 1 10 10 1 3 3 0 0 0 ∧
      domSet (0 : CitbVertex (2 ^ 1 - 1) → (Fin 1 → Bool) → ℝ) = ∅ ∧
      hcCitb (0 : CitbVertex (2 ^ 1 - 1) → ℝ) = 1 ∧
      Fintype.card (CitbVertex (2 ^ 1 - 1)) = 1 ∧ 2 ^ (1 + 1) - 4 = 0 ∧
      ∀ L : ℕ, 3 ≤ L → ¬(SimpleGraph.hypercubeGraph 1).HasInducedCycle L := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, hcCitb_zero, ?_, by norm_num, ?_⟩
  · rw [isCitbCubeMin_iff, isCitbMin_iff]
    refine ⟨UnitCommitment.IsBinaryMatrix.zero, UnitCommitment.isBinaryVec_zero,
      UnitCommitment.isBinaryVec_zero, fun x' p' s' hx' hp' hs' ↦ ?_⟩
    rw [quboCitb_zero]
    have hha : 0 ≤ 10 * haMcis x' p' s' := mul_nonneg (by norm_num) (haMcis_nonneg x' p' s')
    have hhb : 0 ≤ 10 * hbTerm (citbGadgetGraph (2 ^ 1 - 1)) (SimpleGraph.hypercubeGraph 1) x' :=
      mul_nonneg (by norm_num) (hbTerm_nonneg _ _ hx')
    have hhc : hcCitb p' = 1 := hcCitb_eq_one_of_lt_three (by norm_num) p'
    have hsum_path : ∀ f : Fin (2 ^ 1 - 1) → ℝ,
        ∑ u : Fin (2 ^ 1 - 1), f u = f ⟨0, by norm_num⟩ := fun f ↦
      Finset.sum_eq_single ⟨0, by norm_num⟩
        (fun u _ hne ↦ absurd (Fin.ext (by omega)) hne)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
    have hsum_p : ∑ v : CitbVertex (2 ^ 1 - 1), p' v = p' (.path ⟨0, by norm_num⟩) := by
      rw [sum_citbVertex]
      have h0 : ∑ k : Fin ((2 ^ 1 - 1) - 2), p' (.cycle k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ absurd k.2 (by norm_num)
      rw [h0, add_zero, hsum_path]
    rw [quboCitb_apply, quboMcis_apply, hoTerm_apply, hsum_p, hhc]
    rcases (UnitCommitment.isBinaryVec_iff p').mp hp' (.path ⟨0, by norm_num⟩) with hp0 | hp1
    · have hhr : 0 ≤ 3 * hrCitb p' := mul_nonneg (by norm_num) (hrCitb_nonneg p')
      rw [hp0]
      linarith
    · have hhr_val : hrCitb p' = 1 := by
        rw [hrCitb_apply, hsum_path]
        rw [hp1, hrOutSum_eq_zero p' ⟨0, by norm_num⟩ (by norm_num) (by norm_num)]
        norm_num
      rw [hp1, hhr_val]
      linarith
  · ext u
    simp [mem_domSet]
  · rw [card_citbVertex]
    norm_num
  · intro L hL hcyc
    have hle := hcyc.card_le
    have hcard : Fintype.card (Fin 1 → Bool) = 2 := by simp [Fintype.card_pi]
    omega

end DimOneErratum

/-! ### Section 2: CITB Appendix Flip-Bound and Case 4 Zero-Energy Discrepancies -/

section AppendixCitbErrata

private def bool3E (a b c : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private lemma bool3E_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : Bool} :
    bool3E a₁ b₁ c₁ = bool3E a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  rfl

private def fin8ToBool3 : Fin 8 → Fin 3 → Bool
  | ⟨0, _⟩ => bool3E false false false
  | ⟨1, _⟩ => bool3E false false true
  | ⟨2, _⟩ => bool3E false true false
  | ⟨3, _⟩ => bool3E false true true
  | ⟨4, _⟩ => bool3E true false false
  | ⟨5, _⟩ => bool3E true false true
  | ⟨6, _⟩ => bool3E true true false
  | ⟨7, _⟩ => bool3E true true true

private def bool3ToFin8 (v : Fin 3 → Bool) : Fin 8 :=
  ⟨(if v ⟨0, by norm_num⟩ then 4 else 0) + (if v ⟨1, by norm_num⟩ then 2 else 0) +
    (if v ⟨2, by norm_num⟩ then 1 else 0), by
      cases v ⟨0, by norm_num⟩ <;> cases v ⟨1, by norm_num⟩ <;> cases v ⟨2, by norm_num⟩ <;>
        norm_num⟩

private def fin8EquivBool3 : Fin 8 ≃ (Fin 3 → Bool) where
  toFun := fin8ToBool3
  invFun := bool3ToFin8
  left_inv := by decide
  right_inv := by decide

private lemma sum_bool3 (f : (Fin 3 → Bool) → ℝ) :
    (∑ i : Fin 3 → Bool, f i) =
      f (bool3E false false false) + f (bool3E false false true) +
      f (bool3E false true false) + f (bool3E false true true) +
      f (bool3E true false false) + f (bool3E true false true) +
      f (bool3E true true false) + f (bool3E true true true) := by
  rw [← Fintype.sum_equiv fin8EquivBool3 (fun k ↦ f (fin8EquivBool3 k)) f (fun _ ↦ rfl)]
  rw [Fin.sum_univ_eight]
  dsimp [fin8EquivBool3, fin8ToBool3]

private def case2Pts : CitbVertex 7 → Option (Fin 3 → Bool)
  | .path j =>
      if j.1 = 1 then some (bool3E false false false)
      else if j.1 = 4 then some (bool3E true false false)
      else if j.1 = 5 then some (bool3E false false false)
      else if j.1 = 6 then some (bool3E false false true)
      else none
  | .cycle k => if k.1 = 3 then some (bool3E false true false) else none

private def case2X (u : CitbVertex 7) (i : Fin 3 → Bool) : ℝ :=
  if case2Pts u = some i then 1 else 0

private def case2P : CitbVertex 7 → ℝ
  | .path j => if j.1 = 1 ∨ j.1 = 4 ∨ j.1 = 5 ∨ j.1 = 6 then 1 else 0
  | .cycle k => if k.1 = 3 then 1 else 0

private def case2S (i : Fin 3 → Bool) : ℝ :=
  if i = bool3E false false false ∨ i = bool3E true false false ∨
      i = bool3E false false true ∨ i = bool3E false true false then 1 else 0

private lemma sum_citb7 (f : CitbVertex 7 → ℝ) :
    (∑ u : CitbVertex 7, f u) =
      f (.path 0) + f (.path 1) + f (.path 2) + f (.path 3) +
      f (.path 4) + f (.path 5) + f (.path 6) +
      (f (.cycle 0) + f (.cycle 1) + f (.cycle 2) + f (.cycle 3) + f (.cycle 4)) := by
  rw [sum_citbVertex]
  change (∑ i : Fin 7, f (.path i)) + (∑ k : Fin 5, f (.cycle k)) = _
  rw [Fin.sum_univ_seven, Fin.sum_univ_five]

private lemma case2X_update_eq_update (u : CitbVertex 7) (i : Fin 3 → Bool) :
    Function.update case2X (.path ⟨5, by norm_num⟩)
        (Function.update (case2X (.path ⟨5, by norm_num⟩)) (bool3E false false false) 0) u i =
      if u = .path ⟨5, by norm_num⟩ ∧ i = bool3E false false false then 0 else case2X u i := by
  by_cases hu : u = .path ⟨5, by norm_num⟩
  · subst hu
    by_cases hi : i = bool3E false false false
    · subst hi; simp
    · simp [hi]
  · simp only [Function.update_of_ne hu]
    split_ifs with h
    · exact absurd h.1 hu
    · rfl

private lemma hbTerm_case2_flip_eq :
    hbTerm (citbGadgetGraph 7) (SimpleGraph.hypercubeGraph 3)
        (Function.update case2X (.path ⟨5, by norm_num⟩)
          (Function.update (case2X (.path ⟨5, by norm_num⟩)) (bool3E false false false) 0)) =
      hbTerm (citbGadgetGraph 7) (SimpleGraph.hypercubeGraph 3) case2X := by
  let x' := Function.update case2X (.path ⟨5, by norm_num⟩)
    (Function.update (case2X (.path ⟨5, by norm_num⟩)) (bool3E false false false) 0)
  have h2 : 2 * hbTerm (citbGadgetGraph 7) (SimpleGraph.hypercubeGraph 3) x' =
      2 * hbTerm (citbGadgetGraph 7) (SimpleGraph.hypercubeGraph 3) case2X := by
    rw [hbTerm_mul_two_eq_ordered_sum, hbTerm_mul_two_eq_ordered_sum, hbOrderedTerm_def,
      hbOrderedTerm_def]
    have hx' : ∀ w k, x' w k =
        if w = .path ⟨5, by norm_num⟩ ∧ k = bool3E false false false then 0 else case2X w k :=
      case2X_update_eq_update
    have hcase2X_eq_one : ∀ (w : CitbVertex 7) (k : Fin 3 → Bool), case2X w k ≠ 0 →
        (w = .path ⟨1, by norm_num⟩ ∧ k = bool3E false false false) ∨
        (w = .path ⟨4, by norm_num⟩ ∧ k = bool3E true false false) ∨
        (w = .path ⟨5, by norm_num⟩ ∧ k = bool3E false false false) ∨
        (w = .path ⟨6, by norm_num⟩ ∧ k = bool3E false false true) ∨
        (w = .cycle ⟨3, by norm_num⟩ ∧ k = bool3E false true false) := by
      intro w k hne
      have hpts : case2Pts w = some k := by
        dsimp [case2X] at hne
        split_ifs at hne with h
        · exact h
        · exact absurd rfl hne
      cases w with
      | path j =>
        fin_cases j <;> simp [case2Pts] at hpts
        · exact Or.inl ⟨rfl, hpts.symm⟩
        · exact Or.inr (Or.inl ⟨rfl, hpts.symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hpts.symm⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hpts.symm⟩)))
      | cycle l =>
        fin_cases l <;> simp [case2Pts] at hpts
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hpts.symm⟩)))
    have hdiff_adj : ∀ u v i j,
        ((citbGadgetGraph 7).Adj u v ∧ ((SimpleGraph.hypercubeGraph 3)ᶜ).Adj i j) →
        x' u i * x' v j = case2X u i * case2X v j := by
      intro u v i j ⟨huv, hij⟩
      have hvanish : ∀ (w : CitbVertex 7) (k : Fin 3 → Bool),
          (citbGadgetGraph 7).Adj (.path ⟨5, by norm_num⟩) w →
          ((SimpleGraph.hypercubeGraph 3)ᶜ).Adj (bool3E false false false) k →
          case2X w k = 0 := by
        intro w k hadj hnad
        by_contra hne
        rcases hcase2X_eq_one w k hne with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [SimpleGraph.pathGraph_adj] at hadj
        · revert hnad; decide
        · simp at hadj
        · revert hnad; decide
        · revert hnad; decide
      have hsymm : ∀ (w : CitbVertex 7) (k : Fin 3 → Bool),
          (citbGadgetGraph 7).Adj w (.path ⟨5, by norm_num⟩) →
          ((SimpleGraph.hypercubeGraph 3)ᶜ).Adj k (bool3E false false false) →
          case2X w k = 0 := fun w k hadj hnad ↦ hvanish w k hadj.symm hnad.symm
      rw [hx' u i, hx' v j]
      by_cases h1 : u = .path ⟨5, by norm_num⟩ ∧ i = bool3E false false false
      · rcases h1 with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩, zero_mul, hvanish v j huv hij, mul_zero]
      · by_cases h2 : v = .path ⟨5, by norm_num⟩ ∧ j = bool3E false false false
        · rcases h2 with ⟨rfl, rfl⟩
          rw [ite_eq_right h1, ite_eq_left ⟨rfl, rfl⟩, mul_zero, hsymm u i huv hij, zero_mul]
        · rw [ite_eq_right h1, ite_eq_right h2]
    have hdiff_compl : ∀ u v i j,
        (((citbGadgetGraph 7)ᶜ).Adj u v ∧ (SimpleGraph.hypercubeGraph 3).Adj i j) →
        x' u i * x' v j = case2X u i * case2X v j := by
      intro u v i j ⟨huv, hij⟩
      have hvanish : ∀ (w : CitbVertex 7) (k : Fin 3 → Bool),
          ((citbGadgetGraph 7)ᶜ).Adj (.path ⟨5, by norm_num⟩) w →
          (SimpleGraph.hypercubeGraph 3).Adj (bool3E false false false) k →
          case2X w k = 0 := by
        intro w k hadj hnd
        by_contra hne
        rcases hcase2X_eq_one w k hne with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · revert hnd; decide
        · exact absurd (by simp [SimpleGraph.pathGraph_adj]) hadj.2
        · revert hnd; decide
        · exact absurd (by simp [SimpleGraph.pathGraph_adj]) hadj.2
        · exact absurd (by simp) hadj.2
      have hsymm : ∀ (w : CitbVertex 7) (k : Fin 3 → Bool),
          ((citbGadgetGraph 7)ᶜ).Adj w (.path ⟨5, by norm_num⟩) →
          (SimpleGraph.hypercubeGraph 3).Adj k (bool3E false false false) →
          case2X w k = 0 := fun w k hadj hnd ↦ hvanish w k hadj.symm hnd.symm
      rw [hx' u i, hx' v j]
      by_cases h1 : u = .path ⟨5, by norm_num⟩ ∧ i = bool3E false false false
      · rcases h1 with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩, zero_mul, hvanish v j huv hij, mul_zero]
      · by_cases h2 : v = .path ⟨5, by norm_num⟩ ∧ j = bool3E false false false
        · rcases h2 with ⟨rfl, rfl⟩
          rw [ite_eq_right h1, ite_eq_left ⟨rfl, rfl⟩, mul_zero, hsymm u i huv hij, zero_mul]
        · rw [ite_eq_right h1, ite_eq_right h2]
    congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    · split_ifs with h
      · exact hdiff_adj u v i j h
      · rfl
    · split_ifs with h
      · exact hdiff_compl u v i j h
      · rfl
  linarith

private lemma case2_ha_eq : haMcis case2X case2P case2S = 1 := by
  have hrow : ∑ u : CitbVertex 7, (case2P u - ∑ i : Fin 3 → Bool, case2X u i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    cases u with
    | path j =>
      fin_cases j <;> simp [case2P, case2X, case2Pts]
    | cycle l =>
      fin_cases l <;> simp [case2P, case2X, case2Pts]
  have hcol : ∑ i : Fin 3 → Bool, (case2S i - ∑ u : CitbVertex 7, case2X u i) ^ 2 = 1 := by
    rw [sum_bool3]
    simp [sum_citb7, case2S, case2X, case2Pts, bool3E_eq_iff]
  rw [haMcis_apply, hrow, hcol, zero_add]

private lemma case2_ha_flip_eq :
    haMcis (Function.update case2X (.path ⟨5, by norm_num⟩)
        (Function.update (case2X (.path ⟨5, by norm_num⟩)) (bool3E false false false) 0))
      (Function.update case2P (.path ⟨5, by norm_num⟩) 0) case2S = 0 := by
  let x' := Function.update case2X (.path ⟨5, by norm_num⟩)
    (Function.update (case2X (.path ⟨5, by norm_num⟩)) (bool3E false false false) 0)
  let p' := Function.update case2P (.path ⟨5, by norm_num⟩) 0
  have hx' : ∀ w k, x' w k =
      if w = .path ⟨5, by norm_num⟩ ∧ k = bool3E false false false then 0 else case2X w k :=
    case2X_update_eq_update
  have hrow : ∑ u : CitbVertex 7, (p' u - ∑ i : Fin 3 → Bool, x' u i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    cases u with
    | path j =>
      fin_cases j <;>
        simp [sum_bool3, hx', p', case2P, case2X, case2Pts, bool3E_eq_iff]
    | cycle l =>
      fin_cases l <;>
        simp [hx', p', case2P, case2X, case2Pts]
  have hcol : ∑ i : Fin 3 → Bool, (case2S i - ∑ u : CitbVertex 7, x' u i) ^ 2 = 0 := by
    rw [sum_bool3]
    simp [sum_citb7, hx', case2S, case2X, case2Pts, bool3E_eq_iff]
  rw [haMcis_apply, hrow, hcol, zero_add]

/-- **CITB Appendix single-flip counterexamples**:
1. Single-coordinate flips can increase `hrCitb` by `+4` (or `+2` from a valid cycle).
2. At `n = 3` (`N = 7`) under valid parameters `(20, 20, 1, 9, 9)`, there exist binary triples
   `(x, p, s)` and `(x', p', s)` violating injectivity at a shared image `i₀` and differing only
   by zeroing `(x_{5, i₀}, p_5)`, where `hrCitb` increases by `+4` and `quboCitbCube` strictly
   increases by `+17`. -/
theorem erratum_appendix_citb_case2_hr_and_qubo_increase :
    (∃ p : CitbVertex 7 → ℝ, UnitCommitment.IsBinaryVec p ∧ p (.path ⟨5, by omega⟩) = 1 ∧
      hrCitb p = 3 ∧ hrCitb (Function.update p (.path ⟨5, by omega⟩) 0) = 7) ∧
    (∃ p : CitbVertex 7 → ℝ, UnitCommitment.IsBinaryVec p ∧
      hcCitb p = 0 ∧ hrCitb p = 0 ∧ p (.path ⟨3, by omega⟩) = 1 ∧
      hrCitb (Function.update p (.path ⟨3, by omega⟩) 0) = 2) ∧
    (∃ (x x' : CitbVertex (2 ^ 3 - 1) → (Fin 3 → Bool) → ℝ)
      (p p' : CitbVertex (2 ^ 3 - 1) → ℝ) (s : (Fin 3 → Bool) → ℝ) (i₀ : Fin 3 → Bool),
      UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
      UnitCommitment.IsBinaryVec s ∧
      x (.path ⟨1, by norm_num⟩) i₀ = 1 ∧
      x (.path ⟨5, by norm_num⟩) i₀ = 1 ∧
      x' = Function.update x (.path ⟨5, by norm_num⟩)
        (Function.update (x (.path ⟨5, by norm_num⟩)) i₀ 0) ∧
      p' = Function.update p (.path ⟨5, by norm_num⟩) 0 ∧
      hrCitb p + 4 = hrCitb p' ∧
      quboCitbCube 3 20 20 1 9 9 x p s + 17 = quboCitbCube 3 20 20 1 9 9 x' p' s) := by
  refine ⟨exists_hrCitb_flip_diff_eq_four, ?_, ?_⟩
  · obtain ⟨p, hp, _, hhc, hhr, hp3, hflip⟩ := exists_hrCitb_flip_valid_cycle_diff_eq_two
    exact ⟨p, hp, hhc, hhr, hp3, hflip⟩
  · let i₀ : Fin 3 → Bool := bool3E false false false
    let x' : CitbVertex 7 → (Fin 3 → Bool) → ℝ :=
      Function.update case2X (.path ⟨5, by norm_num⟩)
        (Function.update (case2X (.path ⟨5, by norm_num⟩)) i₀ 0)
    let p' : CitbVertex 7 → ℝ := Function.update case2P (.path ⟨5, by norm_num⟩) 0
    have hx : UnitCommitment.IsBinaryMatrix (Matrix.of case2X) :=
      (UnitCommitment.isBinaryMatrix_iff (Matrix.of case2X)).mpr fun u i ↦ by
        dsimp [case2X]; split_ifs <;> simp
    have hp : UnitCommitment.IsBinaryVec case2P := (UnitCommitment.isBinaryVec_iff case2P).mpr
      fun v ↦ by
        cases v with
        | path j => dsimp [case2P]; split_ifs <;> simp
        | cycle l => dsimp [case2P]; split_ifs <;> simp
    have hs : UnitCommitment.IsBinaryVec case2S := (UnitCommitment.isBinaryVec_iff case2S).mpr
      fun i ↦ by dsimp [case2S]; split_ifs <;> simp
    have hho : hoTerm case2P = -5 := by
      rw [hoTerm_apply, sum_citb7]
      dsimp [case2P]
      norm_num
    have hho' : hoTerm p' = -4 := by
      rw [hoTerm_apply, sum_citb7]
      simp only [p', Function.update_apply, case2P]
      norm_num
    have hhc : hcCitb case2P = 0 := by
      rw [hcCitb_apply]
      change (1 - ∑ k : Fin 5, case2P (.cycle k)) ^ 2 = 0
      rw [Fin.sum_univ_five]
      dsimp [case2P]
      norm_num
    have hhc' : hcCitb p' = 0 := by
      rw [hcCitb_apply]
      change (1 - ∑ k : Fin 5, p' (.cycle k)) ^ 2 = 0
      rw [Fin.sum_univ_five]
      simp only [p', Function.update_apply, case2P]
      norm_num
    have hhr : hrCitb case2P = 5 := by
      rw [hrCitb_apply, Fin.sum_univ_seven]
      simp only [hrOutSum_eq, Fin.val_zero, Nat.reduceLeDiff, case2P]
      norm_num
    have hhr' : hrCitb p' = 9 := by
      rw [hrCitb_apply, Fin.sum_univ_seven]
      simp only [hrOutSum_eq, Fin.val_zero, Nat.reduceLeDiff,
        Function.update_apply, p', case2P]
      norm_num
    refine ⟨case2X, x', case2P, p', case2S, i₀, hx, hp, hs, ?_, ?_, rfl, rfl, ?_, ?_⟩
    · simp [case2X, case2Pts, i₀]
    · simp [case2X, case2Pts, i₀]
    · change hrCitb case2P + 4 = hrCitb p'
      linarith
    · rw [quboCitbCube_apply, quboCitbCube_apply, quboCitb_apply, quboCitb_apply,
        quboMcis_apply, quboMcis_apply]
      change 20 * haMcis case2X case2P case2S +
          20 * hbTerm (citbGadgetGraph 7) (SimpleGraph.hypercubeGraph 3) case2X +
          1 * hoTerm case2P + 9 * hcCitb case2P + 9 * hrCitb case2P + 17 =
        20 * haMcis x' p' case2S +
          20 * hbTerm (citbGadgetGraph 7) (SimpleGraph.hypercubeGraph 3) x' +
          1 * hoTerm p' + 9 * hcCitb p' + 9 * hrCitb p'
      rw [case2_ha_eq, case2_ha_flip_eq, hbTerm_case2_flip_eq,
        hho, hho', hhc, hhc', hhr, hhr']
      ring

/-- **CITB Appendix Case 4 zero-energy discrepancy**: `quboCitbCube n α β γ δ ε 0 0 0 = δ`, so
whenever `0 < δ` (`2^n γ < δ`), `(0, 0, 0)` has strictly positive energy `δ ≠ 0` and cannot
strictly improve upon itself even though `hcCitb 0 = 1 > 0`. -/
theorem erratum_appendix_citb_case4_zero_energy (n : ℕ) (α β γ δ ε : ℝ) (hδ : 0 < δ) :
    quboCitbCube n α β γ δ ε 0 0 0 = δ ∧
      quboCitbCube n α β γ δ ε 0 0 0 ≠ 0 ∧
      0 < hcCitb (0 : CitbVertex (2 ^ n - 1) → ℝ) ∧
      ¬(quboCitbCube n α β γ δ ε 0 0 0 < quboCitbCube n α β γ δ ε 0 0 0) :=
  ⟨quboCitbCube_zero_eq_delta n α β γ δ ε,
    by rw [quboCitbCube_zero_eq_delta]; exact hδ.ne',
    by rw [hcCitb_zero]; norm_num,
    lt_irrefl _⟩

end AppendixCitbErrata

/-! ### Section 3: Literal `E_cycles`, SITB `H_C = 1`, and General-Graph `K_3` Discrepancies -/

section StructuralErrata

private def litCitbEcycAdj (n : ℕ) :
    CitbVertex (2 ^ n - 1) → CitbVertex (2 ^ n - 1) → Prop
  | .path i, .path j => (SimpleGraph.pathGraph (2 ^ n - 1)).Adj i j
  | .path i, .cycle _ => i.1 = 0 ∨ i.1 + 1 = n
  | .cycle _, .path i => i.1 = 0 ∨ i.1 + 1 = n
  | .cycle _, .cycle _ => False

/-- Literal gadget graph formed using `E_cycles = {{i, v} | i ∈ {1, n}, v ∈ V_cycles}` rather
than `{1, k}` and `{k, (1, k)}`. -/
def litCitbEcycGraph (n : ℕ) : SimpleGraph (CitbVertex (2 ^ n - 1)) where
  Adj := litCitbEcycAdj n
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [litCitbEcycAdj, SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | path i => exact (SimpleGraph.pathGraph (2 ^ n - 1)).loopless.irrefl i h
    | cycle k => exact h⟩

/-- At `n = 3`, the literal `{1, n}` (`{1, 3}`) definition disconnects vertex `4` (`path 3`) from
`(1, 4)` (`cycle 1`) and prevents `{1, 2, 3, 4, (1, 4)}` from inducing `C_5`. -/
theorem erratum_literal_ecyc_breaks_five_cycle :
    let k₁ : Fin (2 ^ 3 - 1 - 2) := ⟨1, by norm_num⟩
    ¬(litCitbEcycGraph 3).Adj (.path ⟨3, by norm_num⟩) (.cycle k₁) ∧
      (litCitbEcycGraph 3).Adj (.path ⟨2, by norm_num⟩) (.cycle k₁) ∧
      ¬Nonempty (SimpleGraph.cycleGraph 5 ≃g
        (litCitbEcycGraph 3).induce (citbCycleSet k₁)) := by
  intro k₁
  refine ⟨by simp [litCitbEcycGraph, litCitbEcycAdj],
    by simp [litCitbEcycGraph, litCitbEcycAdj], ?_⟩
  rintro ⟨e⟩
  let p3 : citbCycleSet k₁ := ⟨.path ⟨3, by norm_num⟩, by simp [k₁]⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 5, e j = p3 := ⟨e.symm p3, e.apply_symm_apply p3⟩
  have h1 : (SimpleGraph.cycleGraph 5).Adj j (j - 1) := by fin_cases j <;> decide
  have h2 : (SimpleGraph.cycleGraph 5).Adj j (j + 1) := by fin_cases j <;> decide
  have hne_j : j - 1 ≠ j + 1 := by fin_cases j <;> decide
  have hadj1 : (litCitbEcycGraph 3).Adj p3.1 (e (j - 1)).1 := by
    have := e.map_rel_iff.mpr h1
    simpa [hj, SimpleGraph.induce_adj] using this
  have hadj2 : (litCitbEcycGraph 3).Adj p3.1 (e (j + 1)).1 := by
    have := e.map_rel_iff.mpr h2
    simpa [hj, SimpleGraph.induce_adj] using this
  have honly : ∀ w : citbCycleSet k₁, (litCitbEcycGraph 3).Adj p3.1 w.1 →
      w.1 = .path ⟨2, by norm_num⟩ := by
    rintro ⟨w, hw⟩ hw_adj
    cases w with
    | path i =>
      simp only [p3, litCitbEcycGraph, litCitbEcycAdj, SimpleGraph.pathGraph_adj] at hw_adj
      have hi : i.1 ≤ k₁.1 + 2 := (mem_citbCycleSet_path k₁ i).mp hw
      have hi2 : i.1 = 2 := by dsimp [k₁] at hi; omega
      exact congrArg CitbVertex.path (Fin.ext hi2)
    | cycle l =>
      simp [p3, litCitbEcycGraph, litCitbEcycAdj] at hw_adj
  have heq : e (j - 1) = e (j + 1) :=
    Subtype.ext ((honly _ hadj1).trans (honly _ hadj2).symm)
  exact hne_j (e.injective heq)

/-- At the zero vector `0`, `hcSitb hN 0 = 1` even though `domSet 0 = ∅` does not contain `0` and
induces a disconnected (empty) subgraph; moreover `Q_0` and `Q_1` both admit `2^n`-vertex induced
paths. -/
theorem erratum_hcSitb_empty_set_and_zero_vec {N : ℕ} (hN : 0 < N) :
    hcSitb hN (0 : Fin N → ℝ) = 1 ∧
      domSet (0 : Fin N → (Fin 1 → Bool) → ℝ) = ∅ ∧
      ¬((SimpleGraph.pathGraph N).induce
          (domSet (0 : Fin N → (Fin 1 → Bool) → ℝ))).Connected ∧
      Nonempty (SimpleGraph.pathGraph (2 ^ 0) ↪g SimpleGraph.hypercubeGraph 0) ∧
      Nonempty (SimpleGraph.pathGraph (2 ^ 1) ↪g SimpleGraph.hypercubeGraph 1) := by
  have hdom : domSet (0 : Fin N → (Fin 1 → Bool) → ℝ) = ∅ := by
    ext u; simp [mem_domSet]
  refine ⟨hcSitb_zero hN, hdom, ?_, ?_, ⟨optimalSnake1⟩⟩
  · intro hconn
    obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    rw [hdom] at hv
    exact hv
  · refine ⟨⟨⟨fun _ _ ↦ false, fun a b _ ↦ Fin.ext (by omega)⟩, ?_⟩⟩
    intro a b
    have hab : a = b := Fin.ext (by omega)
    subst hab
    simp

/-- `citbGadgetGraph N` contains no triangle (`HasInducedCycle 3`) for any `N : ℕ`. -/
theorem erratum_citbGadgetGraph_triangle_free (N : ℕ) :
    ¬(citbGadgetGraph N).HasInducedCycle 3 := by
  rw [SimpleGraph.hasInducedCycle_three_iff]
  rintro ⟨a, b, c, hab, hbc, hca⟩
  cases a with
  | path i₁ =>
    cases b with
    | path i₂ =>
      cases c with
      | path i₃ =>
        simp only [citbGadgetGraph_adj_path_path, SimpleGraph.pathGraph_adj] at hab hbc hca
        omega
      | cycle k =>
        simp only [citbGadgetGraph_adj_path_path, SimpleGraph.pathGraph_adj,
          citbGadgetGraph_adj_path_cycle, citbGadgetGraph_adj_cycle_path] at hab hbc hca
        omega
    | cycle k =>
      cases c with
      | path i₃ =>
        simp only [citbGadgetGraph_adj_path_path, SimpleGraph.pathGraph_adj,
          citbGadgetGraph_adj_path_cycle, citbGadgetGraph_adj_cycle_path] at hab hbc hca
        omega
      | cycle l =>
        simp at hbc
  | cycle k =>
    cases b with
    | path i₂ =>
      cases c with
      | path i₃ =>
        simp only [citbGadgetGraph_adj_path_path, SimpleGraph.pathGraph_adj,
          citbGadgetGraph_adj_path_cycle, citbGadgetGraph_adj_cycle_path] at hab hbc hca
        omega
      | cycle l =>
        simp at hca
    | cycle l =>
      simp at hab

/-- Counterexample to applying the CITB formulation to general longest induced cycles: `K_3`
(`⊤ : SimpleGraph (Fin 3)`) has an induced `3`-cycle, yet at `N = 3` and `(20, 20, 1, 4, 7)`
(`3 * 1 < 4, 7`, `1 + 4 + 7 < 20`), `(0, 0, 0)` minimizes `quboCitb 3 K_3` with empty domain. -/
theorem erratum_citb_triangle_graph_fails :
    (⊤ : SimpleGraph (Fin 3)).HasInducedCycle 3 ∧
      (0 : ℝ) < 1 ∧ (3 : ℝ) * 1 < 4 ∧ (3 : ℝ) * 1 < 7 ∧ (1 : ℝ) + 4 + 7 < 20 ∧
      IsCitbMin 3 (⊤ : SimpleGraph (Fin 3)) 20 20 1 4 7 0 0 0 ∧
      domSet (0 : CitbVertex 3 → Fin 3 → ℝ) = ∅ := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [SimpleGraph.hasInducedCycle_three_iff]
    exact ⟨0, 1, 2, by decide, by decide, by decide⟩
  · rw [isCitbMin_iff]
    refine ⟨UnitCommitment.IsBinaryMatrix.zero, UnitCommitment.isBinaryVec_zero,
      UnitCommitment.isBinaryVec_zero, fun x' p' s' hx' hp' hs' ↦ ?_⟩
    rw [quboCitb_zero]
    have hcard_c3 : (Fintype.card (CitbVertex 3) : ℝ) = 4 := by
      rw [card_citbVertex]
      norm_num
    have hho_lb : -4 ≤ hoTerm p' := by
      rw [hoTerm_apply]
      have hle : ∑ v : CitbVertex 3, p' v ≤ (Fintype.card (CitbVertex 3) : ℝ) := by
        calc
          ∑ v : CitbVertex 3, p' v ≤ ∑ _v : CitbVertex 3, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ hp'.le_one v
          _ = (Fintype.card (CitbVertex 3) : ℝ) := by simp
      rw [hcard_c3] at hle
      linarith
    by_cases hA : 1 ≤ haMcis x' p' s'
    · have hB := mul_nonneg (by norm_num : (0 : ℝ) ≤ 20)
        (hbTerm_nonneg (citbGadgetGraph 3) (⊤ : SimpleGraph (Fin 3)) hx')
      have hC := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hcCitb_nonneg p')
      have hR := mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (hrCitb_nonneg p')
      rw [quboCitb_apply, quboMcis_apply]
      linarith
    · obtain ⟨ka, hka⟩ := exists_nat_haMcis hx' hp' hs'
      have hka0 : ka = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ (ka : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        exact hA (hka ▸ h1)
      have ha0 : haMcis x' p' s' = 0 := by rw [hka, hka0, Nat.cast_zero]
      by_cases hB : 1 ≤ hbTerm (citbGadgetGraph 3) (⊤ : SimpleGraph (Fin 3)) x'
      · have hA_nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (haMcis_nonneg x' p' s')
        have hC := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hcCitb_nonneg p')
        have hR := mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (hrCitb_nonneg p')
        rw [quboCitb_apply, quboMcis_apply]
        linarith
      · obtain ⟨kb, hkb⟩ := exists_nat_hbTerm (citbGadgetGraph 3) (⊤ : SimpleGraph (Fin 3)) hx'
        have hkb0 : kb = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ (kb : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          exact hB (hkb ▸ h1)
        have hb0 : hbTerm (citbGadgetGraph 3) (⊤ : SimpleGraph (Fin 3)) x' = 0 := by
          rw [hkb, hkb0, Nat.cast_zero]
        obtain ⟨hiso, hpind, _⟩ :=
          (haMcis_eq_zero_and_hbTerm_eq_zero_iff (citbGadgetGraph 3)
            (⊤ : SimpleGraph (Fin 3)) hx' hp' hs').mp ⟨ha0, hb0⟩
        have hdom_le2 : (domFinset x').card ≤ 2 := by
          by_contra hgt2
          have hge3 : 3 ≤ (domFinset x').card := by omega
          have hle3 : (domFinset x').card ≤ 3 := by
            rw [hiso.card_domFinset_eq_card_ranFinset]
            simpa using Finset.card_le_univ (ranFinset x')
          have hcard3 : (domFinset x').card = 3 := by omega
          have hno3 : ¬(citbGadgetGraph 3).HasInducedCycle 3 :=
            erratum_citbGadgetGraph_triangle_free 3
          have hc_ind : ((citbGadgetGraph 3).induce (domSet x')).HasInducedCycle 3 := by
            have hc : ((⊤ : SimpleGraph (Fin 3)).induce (ranSet x')).HasInducedCycle 3 := by
              have hran : (ranFinset x').card = 3 := by
                rw [← hiso.card_domFinset_eq_card_ranFinset, hcard3]
              have hfull : ranFinset x' = Finset.univ :=
                Finset.eq_univ_of_card (ranFinset x') (by simpa using hran)
              have hran_set : ranSet x' = Set.univ := by
                ext i
                rw [← coe_ranFinset, Finset.mem_coe, hfull]
                simp
              rw [hran_set]
              have e0 : SimpleGraph.cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
                { toEquiv := Equiv.refl _
                  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide }
              exact ⟨(SimpleGraph.induceUnivIso _).symm.toEmbedding.comp e0.toEmbedding⟩
            obtain ⟨ψ⟩ := hiso.nonempty_iso
            exact (ψ.hasInducedCycle_iff (k := 3)).mpr hc
          exact hno3 (SimpleGraph.HasInducedCycle.of_induce hc_ind)
        have hho_tight : -2 ≤ hoTerm p' := by
          rw [hoTerm_eq_neg_card_domFinset hpind]
          have hcast : ((domFinset x').card : ℝ) ≤ 2 := by exact_mod_cast hdom_le2
          linarith
        by_cases hR : 1 ≤ hrCitb p'
        · have hC := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hcCitb_nonneg p')
          rw [quboCitb_apply, quboMcis_apply, ha0, hb0]
          linarith
        · obtain ⟨kr, hkr⟩ := exists_nat_hrCitb hp'
          have hkr0 : kr = 0 := by
            by_contra hne
            have h1 : (1 : ℝ) ≤ (kr : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
            exact hR (hkr ▸ h1)
          have hr0 : hrCitb p' = 0 := by rw [hkr, hkr0, Nat.cast_zero]
          by_cases hC : 1 ≤ hcCitb p'
          · rw [quboCitb_apply, quboMcis_apply, ha0, hb0, hr0]
            have hp_c0 : p' (.cycle ⟨0, by norm_num⟩) = 0 := by
              rcases (UnitCommitment.isBinaryVec_iff p').mp hp' (.cycle ⟨0, by norm_num⟩) with
                h0 | h1
              · exact h0
              · exfalso
                have hhc0 : hcCitb p' = 0 := by
                  rw [hcCitb_apply, Fin.sum_univ_one]
                  change (1 - p' (.cycle ⟨0, by norm_num⟩)) ^ 2 = 0
                  rw [h1]; norm_num
                linarith
            have hr_eq := (hrCitb_eq_zero_iff p').mp hr0
            have hp_p2 : p' (.path ⟨2, by norm_num⟩) = 0 := by
              have h := hr_eq ⟨2, by norm_num⟩
              rw [hrOutSum_eq_cycle p' ⟨2, by norm_num⟩ rfl (by norm_num)] at h
              exact h.trans hp_c0
            have hp_p1 : p' (.path ⟨1, by norm_num⟩) = 0 := by
              have h := hr_eq ⟨1, by norm_num⟩
              rw [hrOutSum_eq_path p' ⟨1, by norm_num⟩ (by norm_num) (by norm_num)] at h
              exact h.trans hp_p2
            have hp_p0 : p' (.path ⟨0, by norm_num⟩) = 0 := by
              have h := hr_eq ⟨0, by norm_num⟩
              rw [hrOutSum_eq_path p' ⟨0, by norm_num⟩ (by norm_num) (by norm_num)] at h
              exact h.trans hp_p1
            have hho0 : hoTerm p' = 0 := by
              rw [hoTerm_apply, sum_citbVertex, Fin.sum_univ_three, Fin.sum_univ_one]
              change -((p' (.path ⟨0, by norm_num⟩) + p' (.path ⟨1, by norm_num⟩) +
                p' (.path ⟨2, by norm_num⟩)) + p' (.cycle ⟨0, by norm_num⟩)) = 0
              rw [hp_p0, hp_p1, hp_p2, hp_c0]; norm_num
            rw [hho0]
            linarith
          · obtain ⟨kc, hkc⟩ := exists_nat_hcCitb hp'
            have hkc0 : kc = 0 := by
              by_contra hne
              have h1 : (1 : ℝ) ≤ (kc : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
              exact hC (hkc ▸ h1)
            have hc0 : hcCitb p' = 0 := by rw [hkc, hkc0, Nat.cast_zero]
            obtain ⟨k, hk_iff⟩ := (hcCitb_eq_zero_and_hrCitb_eq_zero_iff (by norm_num) hp').mp
              ⟨hc0, hr0⟩
            have hdom_eq : domSet x' = citbCycleSet k := by
              ext v
              have hp1 : p' v = 1 ↔ v ∈ domSet x' := by
                rw [hpind v, ← coe_domFinset, Finset.mem_coe]
                split_ifs with hv <;> simp [hv]
              exact hp1.symm.trans (hk_iff v)
            have hcard4 : (domFinset x').card = k.1 + 4 := by
              rw [← ncard_domSet_eq_card_domFinset, hdom_eq, ncard_citbCycleSet]
            omega
  · ext u; simp [mem_domSet]

end StructuralErrata

end Papers.arxiv_2409_04476
