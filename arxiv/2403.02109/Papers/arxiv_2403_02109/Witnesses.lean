module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Tułowiecki, Łukasz Czerwiński, Konrad
   Deka, Jan Gwinner, Witold Jarnicki, Adam Szady, "Diagonal operator decomposition on
   restricted topologies via enumeration of quantum state subsets", arXiv:2403.02109v1,
   https://arxiv.org/abs/2403.02109v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02109.CircularTopology

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Non-Vacuity Witnesses

This module proves unconditional, non-degenerate, intended-domain non-vacuity witnesses for the
main predicates and theorems of arXiv:2403.02109:

- `witness_primitive_trinomial_3`: `x³ + x² + 1` is primitive over `𝔽₂`, instantiating
  `circle_topo_thm`, `exists_circular_wpa_of_primitive_trinomial`, `spa_circle_optimal`, and
  `circular_wpa_of_irreducible_trinomial` on `n = 3` qubits (`minSPA (circularGraph 3) = 4`).
- `witness_grayCircuit_optimal_3`: `GRAY_3` satisfies all hypotheses of `grayCircuit_optimal`
  on `n = 3` wires and achieves length `3`.
- `witness_generic_diagonal_2`: explicit 2-`CX`, 3-phase generic diagonal circuit on `n = 2`
  qubits realizing every `2`-qubit diagonal unitary up to global phase (`IsGenericDiagonalCircuit`).
-/

public section

namespace Papers.arxiv_2403_02109

open Matrix Polynomial

private theorem irreducible_of_deg3_no_roots {f : (ZMod 2)[X]} (hmon : f.Monic)
    (hdeg : f.natDegree = 3) (h0 : f.eval 0 ≠ 0) (h1 : f.eval 1 ≠ 0) :
    Irreducible f := by
  have hnotUnit : ¬IsUnit f := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnotUnit, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmon.ne_zero hab
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmon.ne_zero hab
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hhasRoot : ∀ p : (ZMod 2)[X], p.natDegree = 1 → p.eval 0 = 0 ∨ p.eval 1 = 0 := by
    intro p hp
    have hp0 : p ≠ 0 := fun h => by rw [h, natDegree_zero] at hp; omega
    have hcoeff1 : p.coeff 1 ≠ 0 := by
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hp0
      rwa [Polynomial.leadingCoeff, hp] at hlc
    have hp1 : p.coeff 1 = 1 := by
      rcases zmod2_eq_zero_or_one (p.coeff 1) with h | h
      · exact absurd h hcoeff1
      · exact h
    have heval : ∀ x : ZMod 2, p.eval x = p.coeff 0 + p.coeff 1 * x := by
      intro x
      rw [Polynomial.eval_eq_sum_range, hp]
      simp [Finset.sum_range_succ]
    rcases zmod2_eq_zero_or_one (p.coeff 0) with hc0 | hc0
    · left; rw [heval, hc0]; simp
    · right; rw [heval, hc0, hp1]; decide
  by_cases ha : a.natDegree = 0
  · left
    have h1' : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha
    have hc : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [h1', h, map_zero])
    rw [h1']; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  · by_cases hb : b.natDegree = 0
    · right
      have h1' : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb
      have hc : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [h1', h, map_zero])
      rw [h1']; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    · exfalso
      have hdeg1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
      rcases hdeg1 with ha1 | hb1
      · rcases hhasRoot a ha1 with hr | hr
        · apply h0; rw [hab, Polynomial.eval_mul, hr, zero_mul]
        · apply h1; rw [hab, Polynomial.eval_mul, hr, zero_mul]
      · rcases hhasRoot b hb1 with hr | hr
        · apply h0; rw [hab, Polynomial.eval_mul, hr, mul_zero]
        · apply h1; rw [hab, Polynomial.eval_mul, hr, mul_zero]

/-- Concrete non-vacuity witness for `circle_topo_thm`, `spa_circle_optimal`,
`exists_circular_wpa_of_primitive_trinomial`, and `circular_wpa_of_irreducible_trinomial`:
`x³ + x² + 1` is primitive over `𝔽₂`, giving a 7-gate circular WPA solution and optimal 4-gate
circular SPA solution on `n = 3` qubits. -/
theorem witness_primitive_trinomial_3 :
    IsPrimitiveOverF2 (f2Trinomial 3 2) ∧
    IsWPASolution (circularGraph 3) (circularCircuit 3 (by decide) 1 7) ∧
    IsSPASolution (circularGraph 3) (circularCircuit 3 (by decide) 1 4) ∧
    minSPA (circularGraph 3) = 4 := by
  have hirr : Irreducible (f2Trinomial 3 2) := by
    apply irreducible_of_deg3_no_roots (f2Trinomial_monic (by decide) (by decide))
      (f2Trinomial_natDegree (by decide) (by decide))
    · rw [f2Trinomial_eval]; decide
    · rw [f2Trinomial_eval]; decide
  let f := f2Trinomial 3 2
  let : Field (AdjoinRoot f) := (AdjoinRoot.isField_iff_irreducible.mpr hirr).toField
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  let e : (Fin f.natDegree → ZMod 2) ≃ AdjoinRoot f := pb.basis.equivFun.toEquiv.symm
  let : Fintype (AdjoinRoot f) := Fintype.ofEquiv (Fin f.natDegree → ZMod 2) e
  have hdeg : f.natDegree = 3 := f2Trinomial_natDegree (by decide) (by decide)
  have hcard : Fintype.card (AdjoinRoot f) = 8 := by
    rw [Fintype.card_congr e.symm]; simp [hdeg, ZMod.card]
  have hprim : IsPrimitiveOverF2 f := by
    rw [isPrimitiveOverF2_iff_adjoinRoot hirr, hdeg]
    let α := AdjoinRoot.root f
    have haev : α ^ 3 + α ^ 2 + 1 = 0 := by
      rw [← f2Trinomial_aeval]
      change Polynomial.aeval (AdjoinRoot.root f) f = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hαNe0 : α ≠ 0 := by
      intro h0
      have haev' := haev
      simp only [h0, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_add] at haev'
      exact one_ne_zero haev'
    have hαNe1 : α ≠ 1 := by
      intro h1
      have haev' := haev
      simp only [h1, one_pow] at haev'
      have h2 : (1 : AdjoinRoot f) + 1 = 0 := by
        have := map_add (algebraMap (ZMod 2) (AdjoinRoot f)) 1 1
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11, map_zero, map_one] at this
        exact this.symm
      rw [h2, zero_add] at haev'
      exact one_ne_zero haev'
    have hpow7 : α ^ 7 = 1 := by
      have := FiniteField.pow_card_sub_one_eq_one α hαNe0
      rwa [hcard] at this
    have hdvd : orderOf α ∣ 7 := orderOf_dvd_of_pow_eq_one hpow7
    have hprime : Nat.Prime 7 := by decide
    rcases (Nat.dvd_prime hprime).mp hdvd with h1 | h7
    · exact absurd (orderOf_eq_one_iff.mp h1) hαNe1
    · exact h7
  have hwpa := circle_topo_thm (n := 3) (k := 1) (l := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hprim
  have hspa := spa_circle_optimal (n := 3) (k := 1) (l := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hprim
  exact ⟨hprim, hwpa, hspa.1, hspa.2⟩

/-- Concrete non-vacuity witness for `grayCircuit_optimal` on `n = 3` wires: `GRAY_3` satisfies
all hypotheses and attains the optimal length `3`. -/
theorem witness_grayCircuit_optimal_3 :
    RespectsTopology (linearGraph 3) (grayCircuit 3 (by decide)) ∧
    (∀ g ∈ grayCircuit 3 (by decide), g.ctrl ≠ ⟨3 / 2, by decide⟩) ∧
    (∀ v : Fin 3 → ZMod 2, v ⟨3 / 2, by decide⟩ = 1 →
      ∃ t ≤ (grayCircuit 3 (by decide)).length,
        wireSignature (grayCircuit 3 (by decide)) t ⟨3 / 2, by decide⟩ = v) ∧
    (grayCircuit 3 (by decide)).length = 3 := by
  refine ⟨grayCircuit_respects_linear 3 (by decide),
    grayCircuit_middle_not_ctrl 3 (by decide),
    (grayCircuit_spec 3 (by decide)).1, ?_⟩
  have h := grayCircuit_length_int 3 (by decide)
  norm_num at h
  omega

/-- Concrete non-vacuity witness for `IsGenericDiagonalCircuit` on `n = 2` qubits:
a 2-`CX`, 3-phase generic circuit skeleton realizes every `2`-qubit diagonal unitary up to global
phase. -/
theorem witness_generic_diagonal_2 :
    ∃ Q : GenericCircuit 2,
      IsGenericDiagonalCircuit Q ∧ genericCXCount Q = 2 ∧ genericPhaseCount Q = 3 := by
  let g01 : CXGate 2 := ⟨0, 1, by decide⟩
  let C : CXCircuit 2 := [g01, g01]
  have hNPA : IsNPASolution (⊤ : SimpleGraph (Fin 2)) C := by
    rw [isNPASolution_iff, isSPASolution_iff, enumeratesNonzero_iff]
    refine ⟨⟨?_, fun v hv => ?_⟩, fun k => ?_⟩
    · rw [respectsTopology_iff]
      intro g hg
      simp only [C, List.mem_cons, List.not_mem_nil, or_false, or_self] at hg
      subst hg
      exact g01.ne
    · rcases zmod2_eq_zero_or_one (v 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (v 1) with h1 | h1
      · exfalso; apply hv; funext i; fin_cases i <;> assumption
      · refine mem_achievedSignatures_iff.mpr ⟨0, Nat.zero_le _, 1, ?_⟩
        rw [wireSignature_zero]
        funext i; fin_cases i <;> simp [stdBasis_apply, h0, h1]
      · refine mem_achievedSignatures_iff.mpr ⟨0, Nat.zero_le _, 0, ?_⟩
        rw [wireSignature_zero]
        funext i; fin_cases i <;> simp [stdBasis_apply, h0, h1]
      · refine mem_achievedSignatures_iff.mpr ⟨1, by decide, 1, ?_⟩
        have hstep := wireSignature_succ C 0 1
        simp only [C, List.length_cons, List.length_nil, Nat.zero_lt_succ, ↓reduceDIte,
          List.getElem_cons_zero, wireSignature_zero] at hstep
        have htg : (1 : Fin 2) = g01.targ := rfl
        simp only [htg, ↓reduceIte] at hstep
        rw [hstep]
        funext i; fin_cases i <;> simp [g01, stdBasis_apply, h0, h1]
    · rw [wireSignature_eq_applyCXCircuit, applyCXCircuit_length]
      simp [C, applyCXCircuitFinal_cons, applyCXCircuitFinal_nil, applyCXGate_involutive]
  rcases genericOfCX_isGenericDiagonal hNPA with ⟨hdiag0, hcx0, _⟩
  rcases simplifyGeneric_isGenericDiagonal_and_phaseCount hdiag0 with ⟨hdiag, hcx, hph⟩
  refine ⟨simplifyGeneric (genericOfCX C), hdiag, ?_, by simpa using hph⟩
  rw [← genericToCX_length, hcx, hcx0]
  rfl

end Papers.arxiv_2403_02109
