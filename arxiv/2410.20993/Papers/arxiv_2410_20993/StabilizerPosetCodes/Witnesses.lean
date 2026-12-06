module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, "MDS Stabilizer Poset
   Codes", arXiv:2410.20993 (v1), https://arxiv.org/abs/2410.20993v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20993.StabilizerPosetCodes.Existence

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples and MDS Stabilizer Poset Code Witnesses

Explicit counterexamples and positive witnesses for Mahir Bilen Can, *"MDS Stabilizer Poset
Codes"* (`arXiv:2410.20993v1`), under standard Lean axioms:

- **Qudit error group order (`quditErrorGroup_card_discrepancy`)**: on `Fin 2` over `ZMod 2`
  (`p = 2`, `m = 1`, `n = 2`), `Nat.card (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 2)) =
  2 ^ (2 * 1 * 2 + 1) = 32`, differing from `2 * 2 ^ (2 * 1 + 1) = 16` in Section 2.2.
- **Theorem 1.4 counterexamples (`intro_T4_counterexample`)**: exhibits on `Fin 4` over
  `ZMod 2` the dimension-sign obstruction (`n - 2k = -2 < 0`), poset-purity obstruction under
  chain order, and characteristic-2 central `-I` obstruction (`D₁^{⊥_a} < D₁` admitting no
  nontrivial stabilizer lift).
- **Concrete `[[3, 2, 2]]_2` witness (`witness_mdsStabilizerPosetCode_three_two_two`)**: constructs
  an explicit `[[3, 2, 2]]_2` `P`-pure MDS stabilizer `P`-code on `Fin 3`.

## Source correspondence

* `smds.tex` (`arXiv:2410.20993v1`):
  * Section 2.2 (lines 381–383, Eq. (2.4)): `quditErrorGroup_card_discrepancy`.
  * Section 7 (lines 236–239 and 1162–1184, Theorem 1.4):
    `intro_T4_counterexample` and `witness_mdsStabilizerPosetCode_three_two_two`.

## Formalization Notes

* Following Eq. (2.4) in Section 2.2 (line 382), `quditErrorGroup_card_discrepancy`
  verifies on `Fin 2` over `ZMod 2` (`p = 2, m = 1, n = 2`) that `|G_2| = 32 ≠ 16`.
* In Theorem 1.4 (lines 236–239 and 1162–1184), `intro_T4_counterexample` exhibits on
  `Fin 4` over `ZMod 2` the dimension-sign, poset-purity, and characteristic-`2` central `-I`
  obstructions, while `witness_mdsStabilizerPosetCode_three_two_two` constructs a concrete
  `[[3, 2, 2]]_2` `P`-pure MDS stabilizer `P`-code satisfying all hypotheses in characteristic `2`.
-/

public section

namespace Papers.arxiv_2410_20993

open PaperLib

section GroupOrderWitness

/-- **Qudit error group order witness**: for `n = 2` qubits over `ZMod 2` (`p = 2`, `m = 1`),
the qudit error group `G_2 = Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 2)` has cardinality
`2 ^ (2 * 1 * 2 + 1) = 32`, whereas `2 * 2 ^ (2 * 1 + 1) = 16`. -/
theorem quditErrorGroup_card_discrepancy :
    Nat.card (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 2)) =
        2 ^ (2 * Module.finrank (ZMod 2) (ZMod 2) * Fintype.card (Fin 2) + 1) ∧
      Nat.card (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 2)) = 32 ∧
      Nat.card (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 2)) ≠
        2 * 2 ^ (2 * Module.finrank (ZMod 2) (ZMod 2) + 1) := by
  have hpow := natCard_quditErrorGroup_eq_pow (J := Fin 2) isTraceDualBasis_binaryBasis
  have hfin : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  rw [hfin, Fintype.card_fin] at hpow
  refine ⟨?_, ?_, ?_⟩
  · simpa [hfin] using hpow
  · norm_num at hpow; exact hpow
  · norm_num at hpow ⊢; omega

end GroupOrderWitness

section T4CounterexamplesAndWitness

private lemma intro_T4_part1
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hEF : Module.finrank (ZMod 2) E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap (ZMod 2) E)) :
    let σ := (FiniteField.quadraticFrobenius (ZMod 2) E).toRingEquiv
    let ψ := QuantumInformation.symplecticToQuadraticEquiv (ZMod 2) E hEF hγ (Fin 4)
    let D : Submodule E (Fin 4 → E) :=
      Submodule.span E {![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]}
    let P_chain : PartialOrder (Fin 4) := inferInstance
    let S : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4)) :=
      Subgroup.closure
        {mkBinaryPauli ![1, 1, 0, 0] 0, mkBinaryPauli 0 ![1, 1, 0, 0]}
    let D_herm : Submodule E (Fin 4 → E) := Submodule.span E {![1, 1, 0, 0]}
    σ.galoisDual D = D_herm ∧
      AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup < D.toAddSubgroup ∧
      Module.finrank E D = 3 ∧
      ¬ (D ≤ σ.galoisDual D) ∧
      PosetCode.IsMDSPosetCode (Fin 4) P_chain E (D : Set (Fin 4 → E)) ∧
      PosetCode.posetMinDist P_chain (D : Set (Fin 4 → E)) = 2 ∧
      (Matrix.symplecticCode isTraceDualBasis_binaryBasis S).map
          ψ.toAddEquiv.toAddMonoidHom =
        AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup ∧
      ∀ x : Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4),
        x ∈ S ↔ x = 1 ∨
          x = mkBinaryPauli ![1, 1, 0, 0] 0 ∨
          x = mkBinaryPauli 0 ![1, 1, 0, 0] ∨
          x = mkBinaryPauli ![1, 1, 0, 0] 0 * mkBinaryPauli 0 ![1, 1, 0, 0] := by
  intro σ ψ D P_chain S D_herm
  let _ := Fintype.ofFinite E
  have hσ : Function.Involutive σ := FiniteField.quadraticFrobenius_involutive (ZMod 2) E hEF
  have hchar2 : ∀ x : E, x + x = 0 := fun x ↦ by
    have h2 : (2 : E) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [← two_mul, h2, zero_mul]
  have hdual_eq : σ.galoisDual D = D_herm := by
    ext u
    rw [RingEquiv.mem_galoisDual, Submodule.mem_span_singleton]
    constructor
    · intro hu
      have h1 := hu ![1, 1, 0, 0] (Submodule.subset_span (by simp))
      have h2 := hu ![0, 0, 1, 0] (Submodule.subset_span (by simp))
      have h3 := hu ![0, 0, 0, 1] (Submodule.subset_span (by simp))
      rw [Fin.sum_univ_four] at h1 h2 h3
      have h1' : σ (u 0) + σ (u 1) = 0 := by simpa using h1
      have h2' : σ (u 2) = 0 := by simpa using h2
      have h3' : σ (u 3) = 0 := by simpa using h3
      have hu2 : u 2 = 0 := σ.injective (by simpa using h2')
      have hu3 : u 3 = 0 := σ.injective (by simpa using h3')
      have hu01 : u 0 = u 1 := by
        apply σ.injective
        calc σ (u 0) = σ (u 0) + (σ (u 1) + σ (u 1)) := by rw [hchar2, add_zero]
          _ = (σ (u 0) + σ (u 1)) + σ (u 1) := (add_assoc _ _ _).symm
          _ = σ (u 1) := by rw [h1', zero_add]
      refine ⟨u 0, ?_⟩
      ext i; fin_cases i <;> simp [hu01, hu2, hu3]
    · rintro ⟨c, rfl⟩ v hv
      have hv_span : v ∈ Submodule.span E
          ({![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]} : Set (Fin 4 → E)) := hv
      rw [Submodule.mem_span_insert] at hv_span
      obtain ⟨a₀, v', hv', rfl⟩ := hv_span
      rw [Submodule.mem_span_pair] at hv'
      obtain ⟨a₂, a₃, rfl⟩ := hv'
      simp only [Fin.sum_univ_four]
      simp [hchar2]
  have hD_herm_le_D : D_herm ≤ D :=
    Submodule.span_le.mpr (fun _ h ↦ Submodule.subset_span (by simp_all))
  have hnot_mem : (![0, 0, 1, 0] : Fin 4 → E) ∉ D_herm := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h0 : c = 0 := by simpa using congrFun hc 0
    have h2 : (0 : E) = 1 := by simpa [h0] using congrFun hc 2
    exact zero_ne_one h2
  have hD_herm_lt : D_herm < D :=
    lt_of_le_of_ne hD_herm_le_D (fun heq ↦ hnot_mem (heq ▸ Submodule.subset_span (by simp)))
  have hdual_lt : AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup <
      D.toAddSubgroup := by
    rw [← SetLike.coe_ssubset_coe]
    change (AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup :
        Set (Fin 4 → E)) ⊂
      (D : Set (Fin 4 → E))
    rw [← FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual, hdual_eq]
    exact hD_herm_lt
  have hfin_herm : Module.finrank E D_herm = 1 := by
    refine finrank_span_singleton (fun h ↦ ?_)
    exact one_ne_zero (congrFun h 0)
  have hfin_add : Module.finrank E D + Module.finrank E (σ.galoisDual D) = 4 := by
    have h := RingEquiv.finrank_add_finrank_galoisDual σ D
    simpa [Fintype.card_fin] using h
  have hfin_D : Module.finrank E D = 3 := by
    rw [hdual_eq, hfin_herm] at hfin_add
    omega
  have hnot_iso : ¬ (D ≤ σ.galoisDual D) := by
    intro hle
    have hle' := Submodule.finrank_mono hle
    rw [hdual_eq, hfin_herm, hfin_D] at hle'
    omega
  have hwt_D_ge : ∀ v ∈ D, v ≠ 0 → 2 ≤ PosetCode.posetWeight P_chain v := by
    intro v hv hv0
    have hv_span : v ∈ Submodule.span E
        ({![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]} : Set (Fin 4 → E)) := hv
    rw [Submodule.mem_span_insert] at hv_span
    obtain ⟨c₀, v', hv', rfl⟩ := hv_span
    rw [Submodule.mem_span_pair] at hv'
    obtain ⟨c₂, c₃, rfl⟩ := hv'
    let _ : Preorder (Fin 4) := P_chain.toPreorder
    rw [PosetCode.posetWeight_def, PosetCode.posetSupport_def]
    by_cases hc₃ : c₃ = 0
    · by_cases hc₂ : c₂ = 0
      · have hc₀ : c₀ ≠ 0 := by rintro rfl; apply hv0; simp [hc₂, hc₃]
        have heq : (_root_.lowerClosure (Function.support
            (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
              c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) =
            ↑({0, 1} : Finset (Fin 4)) := by
          ext i
          simp only [SetLike.mem_coe, mem_lowerClosure, Function.mem_support, hc₂, hc₃,
            Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨j, hj, hij⟩
            fin_cases j <;> fin_cases i <;> simp_all
          · rintro (rfl | rfl)
            · exact ⟨1, by simp [hc₀], by decide⟩
            · exact ⟨1, by simp [hc₀], le_rfl⟩
        change 2 ≤ Nat.card (_root_.lowerClosure (Function.support
          (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
            c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4))
        rw [heq]; simp
      · have hmem0 : (0 : Fin 4) ∈ (_root_.lowerClosure (Function.support
            (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
              c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) :=
          ⟨2, by simp [hc₂, hc₃], by decide⟩
        have hmem1 : (1 : Fin 4) ∈ (_root_.lowerClosure (Function.support
            (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
              c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) :=
          ⟨2, by simp [hc₂, hc₃], by decide⟩
        have hmem2 : (2 : Fin 4) ∈ (_root_.lowerClosure (Function.support
            (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
              c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) :=
          ⟨2, by simp [hc₂, hc₃], le_rfl⟩
        have hsub : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ⊆
            (_root_.lowerClosure (Function.support
              (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
                c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) := by
          intro i hi
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hi
          rcases hi with rfl | rfl | rfl <;> assumption
        have hcard :=
          Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
        have h3 : Nat.card (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 3 := by simp
        exact le_trans (by omega) hcard
    · have hmem0 : (0 : Fin 4) ∈ (_root_.lowerClosure (Function.support
          (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
            c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) :=
        ⟨3, by simp [hc₃], by decide⟩
      have hmem1 : (1 : Fin 4) ∈ (_root_.lowerClosure (Function.support
          (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
            c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) :=
        ⟨3, by simp [hc₃], by decide⟩
      have hsub : (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ⊆
          (_root_.lowerClosure (Function.support
            (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
              c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) := by
        intro i hi
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hi
        rcases hi with rfl | rfl <;> assumption
      have hcard :=
        Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
      have h2 : Nat.card (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) = 2 := by simp
      exact le_trans (by omega) hcard
  have hwt_v1 : PosetCode.posetWeight P_chain (![1, 1, 0, 0] : Fin 4 → E) = 2 := by
    let _ : Preorder (Fin 4) := P_chain.toPreorder
    rw [PosetCode.posetWeight_def, PosetCode.posetSupport_def]
    have heq : (_root_.lowerClosure (Function.support (![1, 1, 0, 0] : Fin 4 → E)) :
        Set (Fin 4)) = ↑({0, 1} : Finset (Fin 4)) := by
      ext i
      simp only [SetLike.mem_coe, mem_lowerClosure, Function.mem_support,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, hij⟩
        fin_cases j <;> fin_cases i <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨1, by simp, by decide⟩
        · exact ⟨1, by simp, le_rfl⟩
    change Nat.card (_root_.lowerClosure (Function.support (![1, 1, 0, 0] : Fin 4 → E)) :
      Set (Fin 4)) = 2
    rw [heq]; simp
  have hD_nt : (D : Set (Fin 4 → E)).Nontrivial :=
    ⟨![1, 1, 0, 0], Submodule.subset_span (by simp), 0, D.zero_mem, fun h ↦
      one_ne_zero (congrFun h 0)⟩
  have hD_sub : D.toAddSubgroup ≠ ⊥ := fun h ↦ by
    have hm : (![1, 1, 0, 0] : Fin 4 → E) ∈ D.toAddSubgroup := Submodule.subset_span (by simp)
    rw [h, AddSubgroup.mem_bot] at hm
    exact one_ne_zero (congrFun hm 0)
  have hd_D : PosetCode.posetMinDist P_chain (D : Set (Fin 4 → E)) = 2 := by
    apply le_antisymm
    · have hdist : PosetCode.posetDist P_chain (![1, 1, 0, 0] : Fin 4 → E) 0 = 2 := by
        rw [PosetCode.posetDist_def, sub_zero, hwt_v1]
      rw [← hdist]
      exact PosetCode.posetMinDist_le P_chain (Submodule.subset_span (by simp)) D.zero_mem
        (fun h ↦ one_ne_zero (congrFun h 0))
    · change 2 ≤ PosetCode.posetMinDist P_chain (D.toAddSubgroup : Set (Fin 4 → E))
      rw [PosetCode.posetMinDist_addSubgroup_eq_sInf P_chain D.toAddSubgroup hD_sub]
      exact le_csInf ⟨2, ⟨![1, 1, 0, 0], Submodule.subset_span (by simp),
        fun h ↦ one_ne_zero (congrFun h 0), hwt_v1⟩⟩ fun d ⟨v, hvD, hv0, hd⟩ ↦
        hd ▸ hwt_D_ge v hvD hv0
  have hMDS_D : PosetCode.IsMDSPosetCode (Fin 4) P_chain E (D : Set (Fin 4 → E)) := by
    let _ := Fintype.ofFinite D
    rw [PosetCode.isMDSPosetCode_iff_of_nontrivial P_chain hD_nt, hd_D]
    have hcard_D : Nat.card (D : Set (Fin 4 → E)) = (Nat.card E) ^ 3 := by
      change Nat.card D = (Nat.card E) ^ 3
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := E) (V := D), hfin_D]
    rw [hcard_D, Fintype.card_fin]
  let g₁ : Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4) :=
    mkBinaryPauli ![1, 1, 0, 0] 0
  let g₂ : Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4) :=
    mkBinaryPauli 0 ![1, 1, 0, 0]
  have hg₁_sq : g₁ * g₁ = 1 := mkBinaryPauli_mul_self (by simp)
  have hg₂_sq : g₂ * g₂ = 1 := mkBinaryPauli_mul_self (by simp)
  have hg_comm : g₁ * g₂ = g₂ * g₁ := by
    rw [Matrix.quditErrorGroup.mul_comm_iff isTraceDualBasis_binaryBasis,
      toSymplecticFun_mkBinaryPauli, toSymplecticFun_mkBinaryPauli]
    simp [Matrix.traceSymplecticForm_def, Matrix.quditSymplecticTrace_def, Fin.sum_univ_four,
      CharTwo.add_self_eq_zero]
  have hg21 : g₂ * g₁ = g₁ * g₂ := hg_comm.symm
  have hg121 : g₁ * g₂ * g₁ = g₂ := by rw [hg_comm, mul_assoc, hg₁_sq, mul_one]
  have hg212 : g₂ * (g₁ * g₂) = g₁ := by rw [← mul_assoc, hg21, mul_assoc, hg₂_sq, mul_one]
  have hg12_sq : (g₁ * g₂) * (g₁ * g₂) = 1 := by rw [mul_assoc, hg212, hg₁_sq]
  have hmem_S : ∀ x : Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4),
      x ∈ S ↔ x = 1 ∨ x = g₁ ∨ x = g₂ ∨ x = g₁ * g₂ := by
    have hg₁₂ : g₁ * (g₁ * g₂) = g₂ := by rw [← mul_assoc, hg₁_sq, one_mul]
    have hg₂₁₂ : (g₁ * g₂) * g₂ = g₁ := by rw [mul_assoc, hg₂_sq, mul_one]
    let H : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4)) :=
      { carrier := {x | x = 1 ∨ x = g₁ ∨ x = g₂ ∨ x = g₁ * g₂}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
            simp [hg₁_sq, hg₂_sq, hg21, hg121, hg212, hg12_sq, hg₁₂, hg₂₁₂]
        inv_mem' := by
          rintro a (rfl | rfl | rfl | rfl)
          · exact Or.inl inv_one
          · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hg₁_sq))
          · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hg₂_sq)))
          · exact Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_right hg12_sq))) }
    have hle : S ≤ H := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    refine fun x ↦ ⟨fun hx ↦ hle hx, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact S.one_mem
    · exact Subgroup.subset_closure (by simp [g₁])
    · exact Subgroup.subset_closure (by simp [g₂])
    · exact S.mul_mem (Subgroup.subset_closure (by simp [g₁]))
        (Subgroup.subset_closure (by simp [g₂]))
  have hcode_map : (Matrix.symplecticCode isTraceDualBasis_binaryBasis S).map
      ψ.toAddEquiv.toAddMonoidHom =
      AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup := by
    rw [← FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual,
      congrArg Submodule.toAddSubgroup hdual_eq]
    ext u
    simp only [AddSubgroup.mem_map, LinearEquiv.coe_toAddEquiv, AddEquiv.coe_toAddMonoidHom,
      Matrix.mem_symplecticCode_iff, Submodule.mem_toAddSubgroup]
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      rcases (hmem_S x).mp hx with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · refine ⟨1, ?_⟩
        rw [toSymplecticFun_mkBinaryPauli]
        ext i; fin_cases i <;> simp [ψ, QuantumInformation.symplecticToQuadraticEquiv_apply]
      · refine ⟨γ, ?_⟩
        rw [toSymplecticFun_mkBinaryPauli]
        ext i; fin_cases i <;> simp [ψ, QuantumInformation.symplecticToQuadraticEquiv_apply]
      · refine ⟨1 + γ, ?_⟩
        rw [Matrix.quditErrorGroup.toSymplecticFun_mul isTraceDualBasis_binaryBasis,
          toSymplecticFun_mkBinaryPauli, toSymplecticFun_mkBinaryPauli]
        ext i; fin_cases i <;> simp [ψ, QuantumInformation.symplecticToQuadraticEquiv_apply]
    · rintro ⟨c, rfl⟩
      obtain ⟨a₀, b₀, habc⟩ : ∃ a₀ b₀ : ZMod 2, algebraMap (ZMod 2) E a₀ + b₀ • γ = c :=
        ⟨(FiniteField.quadraticCoordEquiv (ZMod 2) E hEF hγ c).1,
         (FiniteField.quadraticCoordEquiv (ZMod 2) E hEF hγ c).2,
         (FiniteField.quadraticCoordEquiv (ZMod 2) E hEF hγ).symm_apply_apply c⟩
      have hex : ∃ x ∈ S, Matrix.quditErrorGroup.toSymplecticFun isTraceDualBasis_binaryBasis x =
          (a₀ • ![1, 1, 0, 0], b₀ • ![1, 1, 0, 0]) := by
        fin_cases a₀ <;> fin_cases b₀
        · refine ⟨1, S.one_mem, ?_⟩
          rw [Matrix.quditErrorGroup.toSymplecticFun_one]
          decide
        · refine ⟨g₂, Subgroup.subset_closure (by simp [g₂]), ?_⟩
          rw [toSymplecticFun_mkBinaryPauli]
          decide
        · refine ⟨g₁, Subgroup.subset_closure (by simp [g₁]), ?_⟩
          rw [toSymplecticFun_mkBinaryPauli]
          decide
        · refine ⟨g₁ * g₂, S.mul_mem (Subgroup.subset_closure (by simp [g₁]))
            (Subgroup.subset_closure (by simp [g₂])), ?_⟩
          rw [Matrix.quditErrorGroup.toSymplecticFun_mul isTraceDualBasis_binaryBasis,
            toSymplecticFun_mkBinaryPauli, toSymplecticFun_mkBinaryPauli]
          decide
      refine ⟨(a₀ • ![1, 1, 0, 0], b₀ • ![1, 1, 0, 0]), hex, ?_⟩
      ext i; fin_cases i <;> simp [ψ, QuantumInformation.symplecticToQuadraticEquiv_apply, habc]
  exact ⟨hdual_eq, hdual_lt, hfin_D, hnot_iso, hMDS_D, hd_D, hcode_map, hmem_S⟩

private lemma intro_T4_part2
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hEF : Module.finrank (ZMod 2) E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap (ZMod 2) E))
    (hdual_eq : (FiniteField.quadraticFrobenius (ZMod 2) E).toRingEquiv.galoisDual
        (Submodule.span E {![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]}) =
      Submodule.span E {![1, 1, 0, 0]})
    (hcode_map : (Matrix.symplecticCode isTraceDualBasis_binaryBasis
        (Subgroup.closure
          {mkBinaryPauli ![1, 1, 0, 0] 0, mkBinaryPauli 0 ![1, 1, 0, 0]})).map
        (QuantumInformation.symplecticToQuadraticEquiv
          (ZMod 2) E hEF hγ (Fin 4)).toAddEquiv.toAddMonoidHom =
      AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ
        (Submodule.span E {![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]}).toAddSubgroup)
    (hmem_S : ∀ x : Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4),
      x ∈ Subgroup.closure {mkBinaryPauli ![1, 1, 0, 0] 0, mkBinaryPauli 0 ![1, 1, 0, 0]} ↔
        x = 1 ∨
        x = mkBinaryPauli ![1, 1, 0, 0] 0 ∨
        x = mkBinaryPauli 0 ![1, 1, 0, 0] ∨
        x = mkBinaryPauli ![1, 1, 0, 0] 0 * mkBinaryPauli 0 ![1, 1, 0, 0]) :
    let P_chain : PartialOrder (Fin 4) := inferInstance
    let S : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4)) :=
      Subgroup.closure {mkBinaryPauli ![1, 1, 0, 0] 0, mkBinaryPauli 0 ![1, 1, 0, 0]}
    Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 4 ∧
      quantumPosetMinDist isTraceDualBasis_binaryBasis P_chain
        (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 3 ∧
      ¬ IsPosetPure isTraceDualBasis_binaryBasis P_chain S ∧
      ¬ IsMDSStabilizerPosetCode isTraceDualBasis_binaryBasis P_chain S := by
  intro P_chain S
  let σ := (FiniteField.quadraticFrobenius (ZMod 2) E).toRingEquiv
  let ψ := QuantumInformation.symplecticToQuadraticEquiv (ZMod 2) E hEF hγ (Fin 4)
  let D : Submodule E (Fin 4 → E) :=
    Submodule.span E {![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]}
  let D_herm : Submodule E (Fin 4 → E) := Submodule.span E {![1, 1, 0, 0]}
  have hσ : Function.Involutive σ := FiniteField.quadraticFrobenius_involutive (ZMod 2) E hEF
  have hfin_herm : Module.finrank E D_herm = 1 :=
    finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 0))
  have hnot_mem : (![0, 0, 1, 0] : Fin 4 → E) ∉ D_herm := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h0 : c = 0 := by simpa using congrFun hc 0
    have h2 : (0 : E) = 1 := by simpa [h0] using congrFun hc 2
    exact zero_ne_one h2
  let g₁ : Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4) :=
    mkBinaryPauli ![1, 1, 0, 0] 0
  let g₂ : Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4) :=
    mkBinaryPauli 0 ![1, 1, 0, 0]
  let v₀_vec : EuclideanSpace ℂ (Fin 4 → Unit → ZMod 2) :=
    WithLp.toLp 2 (fun y : Fin 4 → Unit → ZMod 2 ↦ if y 0 () = y 1 () then (1 : ℂ) else 0)
  have hv₀_mem : v₀_vec ∈ QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S := by
    rw [QuantumInformation.mem_stabilizerSubmodule_iff]
    intro x hx
    have hg₁_fix : (g₁.1 : Matrix (Fin 4 → Unit → ZMod 2) (Fin 4 → Unit → ZMod 2) ℂ).toEuclideanLin
        v₀_vec = v₀_vec := by
      change WithLp.toLp 2 (Matrix.mulVec (g₁.1 : Matrix _ _ ℂ)
          fun y : Fin 4 → Unit → ZMod 2 ↦ if y 0 () = y 1 () then (1 : ℂ) else 0) = v₀_vec
      congr 1; ext y
      dsimp only [g₁]
      rw [coe_mkBinaryPauli]
      change (∑ x' : Fin 4 → Unit → ZMod 2,
          Matrix.quditPauli binaryBasis binaryBasis ![1, 1, 0, 0] 0 y x' *
            (if x' 0 () = x' 1 () then (1 : ℂ) else 0)) =
        if y 0 () = y 1 () then (1 : ℂ) else 0
      rw [← Equiv.sum_comp (binaryCoordEquiv (Fin 4)) (fun x' ↦
        Matrix.quditPauli binaryBasis binaryBasis ![1, 1, 0, 0] 0 y x' *
          (if x' 0 () = x' 1 () then (1 : ℂ) else 0))]
      have hrep : ∀ x' : Fin 4 → ZMod 2,
          Matrix.quditPauli binaryBasis binaryBasis ![1, 1, 0, 0] 0 y
              (binaryCoordEquiv (Fin 4) x') =
            if (binaryCoordEquiv (Fin 4)).symm y = x' + ![1, 1, 0, 0] then 1 else 0 := fun x' ↦ by
        conv_lhs => rw [← (binaryCoordEquiv (Fin 4)).apply_symm_apply y]
        rw [binaryCoordEquiv_apply_eq_repr, binaryCoordEquiv_apply_eq_repr,
          Matrix.quditPauli_repr_apply isTraceDualBasis_binaryBasis]
        simp
      simp only [hrep]
      rw [Finset.sum_eq_single ((binaryCoordEquiv (Fin 4)).symm y - ![1, 1, 0, 0])]
      · have hcond :
            ((binaryCoordEquiv (Fin 4)) ((binaryCoordEquiv (Fin 4)).symm y - ![1, 1, 0, 0]) 0 () =
              (binaryCoordEquiv (Fin 4)) ((binaryCoordEquiv (Fin 4)).symm y - ![1, 1, 0, 0]) 1 ()) ↔
            (y 0 () = y 1 ()) := by
          simp only [binaryCoordEquiv_apply, Pi.sub_apply]
          have h0 : ((![1, 1, 0, 0] : Fin 4 → ZMod 2) 0) = 1 := rfl
          have h1 : ((![1, 1, 0, 0] : Fin 4 → ZMod 2) 1) = 1 := rfl
          rw [h0, h1, sub_left_inj]
          rfl
        simp only [sub_add_cancel, ↓reduceIte, one_mul, hcond]
      · intro x' _ hx'
        by_cases h : (binaryCoordEquiv (Fin 4)).symm y = x' + ![1, 1, 0, 0]
        · exact (hx' (eq_sub_of_add_eq h.symm)).elim
        · simp only [h, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hg₂_fix : (g₂.1 : Matrix (Fin 4 → Unit → ZMod 2) (Fin 4 → Unit → ZMod 2) ℂ).toEuclideanLin
        v₀_vec = v₀_vec := by
      change WithLp.toLp 2 (Matrix.mulVec (g₂.1 : Matrix _ _ ℂ)
          fun y : Fin 4 → Unit → ZMod 2 ↦ if y 0 () = y 1 () then (1 : ℂ) else 0) = v₀_vec
      congr 1; ext y
      dsimp only [g₂]
      rw [coe_mkBinaryPauli]
      change (∑ x' : Fin 4 → Unit → ZMod 2,
          Matrix.quditPauli binaryBasis binaryBasis 0 ![1, 1, 0, 0] y x' *
            (if x' 0 () = x' 1 () then (1 : ℂ) else 0)) =
        if y 0 () = y 1 () then (1 : ℂ) else 0
      rw [← Equiv.sum_comp (binaryCoordEquiv (Fin 4)) (fun x' ↦
        Matrix.quditPauli binaryBasis binaryBasis 0 ![1, 1, 0, 0] y x' *
          (if x' 0 () = x' 1 () then (1 : ℂ) else 0))]
      have hrep : ∀ x' : Fin 4 → ZMod 2,
          Matrix.quditPauli binaryBasis binaryBasis 0 ![1, 1, 0, 0] y
              (binaryCoordEquiv (Fin 4) x') =
            if (binaryCoordEquiv (Fin 4)).symm y = x' then
              WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace 2 ![1, 1, 0, 0] x')
            else 0 := fun x' ↦ by
        conv_lhs => rw [← (binaryCoordEquiv (Fin 4)).apply_symm_apply y]
        rw [binaryCoordEquiv_apply_eq_repr, binaryCoordEquiv_apply_eq_repr,
          Matrix.quditPauli_repr_apply isTraceDualBasis_binaryBasis]
        simp
      simp only [hrep]
      rw [Finset.sum_eq_single ((binaryCoordEquiv (Fin 4)).symm y)]
      · simp only [↓reduceIte, binaryCoordEquiv_apply]
        by_cases hy : y 0 () = y 1 ()
        · have htr : Matrix.quditSymplecticTrace 2 ![1, 1, 0, 0]
              ((binaryCoordEquiv (Fin 4)).symm y) = 0 := by
            rw [Matrix.quditSymplecticTrace_def, Fin.sum_univ_four]
            simp [hy, CharTwo.add_self_eq_zero]
          rw [htr, WeylHeisenberg.rootOfUnity_zero]
          simp [hy]
        · simp [hy]
      · intro x' _ hx'
        by_cases h : (binaryCoordEquiv (Fin 4)).symm y = x'
        · exact (hx' h.symm).elim
        · simp only [h, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rcases (hmem_S x).mp hx with rfl | rfl | rfl | rfl
    · simp
    · exact hg₁_fix
    · exact hg₂_fix
    · change Matrix.toEuclideanLin
          ((g₁.1 : Matrix (Fin 4 → Unit → ZMod 2) (Fin 4 → Unit → ZMod 2) ℂ) *
            (g₂.1 : Matrix (Fin 4 → Unit → ZMod 2) (Fin 4 → Unit → ZMod 2) ℂ))
          v₀_vec = v₀_vec
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hg₂_fix, hg₁_fix]
  have hv₀_ne : v₀_vec ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4 → Unit → ZMod 2) ↦ v 0) h
    simp [v₀_vec] at h0
  have hS_ne : QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨v₀_vec, hv₀_mem, hv₀_ne⟩
  have hcard_C : Nat.card (Matrix.symplecticCode isTraceDualBasis_binaryBasis S) = 4 := by
    let _ := Fintype.ofFinite E
    let _ := Fintype.ofFinite D_herm
    have h1 : Nat.card (Matrix.symplecticCode isTraceDualBasis_binaryBasis S) =
        Nat.card ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S).map
          ψ.toAddEquiv.toAddMonoidHom) :=
      (natCard_map_symplecticToQuadraticEquiv hEF hγ _).symm
    have h1_dual : AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup =
        (σ.galoisDual D).toAddSubgroup :=
      (FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual 2 (ZMod 2) E hEF hγ D).symm
    have hcard_eq : Nat.card D_herm.toAddSubgroup = Nat.card D_herm :=
      Nat.card_congr (Equiv.refl _)
    have hcard_E : Nat.card E = 4 := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := E),
        hEF, ZMod.card 2]
      norm_num
    rw [h1, hcode_map, h1_dual, congrArg Submodule.toAddSubgroup hdual_eq, hcard_eq,
      Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := E) (V := D_herm),
      hfin_herm, ← Nat.card_eq_fintype_card, hcard_E, pow_one]
  have hK :
      Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 4 := by
    have hmul := QuantumInformation.finrank_stabilizerSubmodule_mul_natCard_eq hS_ne
    rw [← QuantumInformation.natCard_symplecticCode_eq isTraceDualBasis_binaryBasis hS_ne, hcard_C,
      ZMod.card 2, Fintype.card_fin] at hmul
    omega
  have hD_double : AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ
      (AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup) = D.toAddSubgroup := by
    have h1 : AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup =
        (σ.galoisDual D).toAddSubgroup :=
      (FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual 2 (ZMod 2) E hEF hγ D).symm
    have h2 : AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ
        (σ.galoisDual D).toAddSubgroup = (σ.galoisDual (σ.galoisDual D)).toAddSubgroup :=
      (FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual 2 (ZMod 2) E
        hEF hγ (σ.galoisDual D)).symm
    rw [h1, h2, RingEquiv.galoisDual_galoisDual σ hσ D]
  have hmem_sdiff : ∀ u : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2),
      u ∈ ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S).symplecticDual 2 :
          Set ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))) \
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S :
          Set ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))) ↔
      ψ u ∈ (D : Set (Fin 4 → E)) \ (D_herm : Set (Fin 4 → E)) := by
    intro u
    have hdual_mem : u ∈ (Matrix.symplecticCode isTraceDualBasis_binaryBasis S).symplecticDual 2 ↔
        ψ u ∈ D := by
      rw [AddSubgroup.symplecticDual_eq_comap_traceAlternatingDual 2 (ZMod 2) E hEF hγ
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S)]
      change ψ u ∈ AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ
        ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S).map
          ψ.toAddEquiv.toAddMonoidHom) ↔ ψ u ∈ D
      rw [hcode_map, hD_double]
      rfl
    have hC_mem : u ∈ Matrix.symplecticCode isTraceDualBasis_binaryBasis S ↔
        ψ u ∈ D_herm := by
      have hm : u ∈ Matrix.symplecticCode isTraceDualBasis_binaryBasis S ↔
          ψ u ∈ (Matrix.symplecticCode isTraceDualBasis_binaryBasis S).map
            ψ.toAddEquiv.toAddMonoidHom := by
        simp only [AddSubgroup.mem_map, LinearEquiv.coe_toAddEquiv, AddEquiv.coe_toAddMonoidHom]
        exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨w, hw, hwu⟩ ↦ ψ.injective hwu ▸ hw⟩
      have h1_dual : AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup =
          (σ.galoisDual D).toAddSubgroup :=
        (FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual 2 (ZMod 2) E hEF hγ D).symm
      rw [hm, hcode_map, h1_dual, congrArg Submodule.toAddSubgroup hdual_eq]
      rfl
    have h1 : (u ∈ ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S).symplecticDual 2 :
        Set ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))) \
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S :
        Set ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)))) =
        (u ∈ (Matrix.symplecticCode isTraceDualBasis_binaryBasis S).symplecticDual 2 ∧
        u ∉ Matrix.symplecticCode isTraceDualBasis_binaryBasis S) := rfl
    have h2 : (ψ u ∈ (D : Set (Fin 4 → E)) \ (D_herm : Set (Fin 4 → E))) =
        (ψ u ∈ D ∧ ψ u ∉ D_herm) := rfl
    rw [h1, h2, hdual_mem, hC_mem]
  have hw_witness : ψ (![0, 0, 1, 0], 0) = (![0, 0, 1, 0] : Fin 4 → E) := by
    ext i; fin_cases i <;> simp [ψ, QuantumInformation.symplecticToQuadraticEquiv_apply]
  have hu₀_mem : ((![0, 0, 1, 0], 0) : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ∈
      ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S).symplecticDual 2 :
          Set ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))) \
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S :
          Set ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))) := by
    rw [hmem_sdiff, hw_witness]; exact ⟨Submodule.subset_span (by simp), hnot_mem⟩
  have hu₀_wt : QuantumInformation.symplecticPosetWeight P_chain
      ((![0, 0, 1, 0], 0) : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) = 3 := by
    rw [← QuantumInformation.posetWeight_symplecticToQuadraticEquiv
      (ZMod 2) E hEF hγ P_chain, hw_witness]
    let _ : Preorder (Fin 4) := P_chain.toPreorder
    rw [PosetCode.posetWeight_def, PosetCode.posetSupport_def]
    have heq : (_root_.lowerClosure (Function.support (![0, 0, 1, 0] : Fin 4 → E)) :
        Set (Fin 4)) = ↑({0, 1, 2} : Finset (Fin 4)) := by
      ext i
      simp only [SetLike.mem_coe, mem_lowerClosure, Function.mem_support,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, hij⟩
        fin_cases j
        · simp at hj
        · simp at hj
        · have hi : i ≤ 2 := hij; omega
        · simp at hj
      · rintro (rfl | rfl | rfl) <;> exact ⟨2, by simp, by decide⟩
    change Nat.card (_root_.lowerClosure (Function.support (![0, 0, 1, 0] : Fin 4 → E)) :
      Set (Fin 4)) = 3
    rw [heq]; simp
  have hwt_sdiff_ge : ∀ u : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2),
      u ∈ ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S).symplecticDual 2 :
          Set ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))) \
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S :
          Set ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))) →
      3 ≤ QuantumInformation.symplecticPosetWeight P_chain u := by
    intro u hu
    rw [hmem_sdiff] at hu
    rcases hu with ⟨huD, hu_not_herm⟩
    rw [← QuantumInformation.posetWeight_symplecticToQuadraticEquiv (ZMod 2) E hEF hγ P_chain u]
    have hv_span : ψ u ∈ Submodule.span E
        ({![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]} : Set (Fin 4 → E)) := huD
    rw [Submodule.mem_span_insert] at hv_span
    obtain ⟨c₀, v', hv', hvu⟩ := hv_span
    rw [Submodule.mem_span_pair] at hv'
    obtain ⟨c₂, c₃, rfl⟩ := hv'
    have hc₂₃ : c₂ ≠ 0 ∨ c₃ ≠ 0 := by
      by_contra! hzero; apply hu_not_herm
      rw [hvu, hzero.1, hzero.2, zero_smul, zero_smul, add_zero, add_zero]
      exact Submodule.smul_mem D_herm c₀ (Submodule.subset_span rfl)
    let _ : Preorder (Fin 4) := P_chain.toPreorder
    rw [PosetCode.posetWeight_def, PosetCode.posetSupport_def, hvu]
    rcases hc₂₃ with hc₂ | hc₃
    · by_cases hc₃ : c₃ = 0
      · have hmem2 : (2 : Fin 4) ∈ (_root_.lowerClosure (Function.support
            (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
              c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) :=
          ⟨2, by simp [hc₂, hc₃], le_rfl⟩
        have hmem0 : (0 : Fin 4) ∈ (_root_.lowerClosure (Function.support
            (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
              c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) :=
          ⟨2, by simp [hc₂, hc₃], by decide⟩
        have hmem1 : (1 : Fin 4) ∈ (_root_.lowerClosure (Function.support
            (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
              c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) :=
          ⟨2, by simp [hc₂, hc₃], by decide⟩
        have hsub : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ⊆
            (_root_.lowerClosure (Function.support
              (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
                c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) := by
          intro i hi
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hi
          rcases hi with rfl | rfl | rfl <;> assumption
        have hcard :=
          Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
        have h3 : Nat.card (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 3 := by simp
        exact le_trans (by omega) hcard
      · have heq : (_root_.lowerClosure (Function.support
            (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
              c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) = Set.univ := by
          ext i
          simp only [Set.mem_univ, iff_true, SetLike.mem_coe, mem_lowerClosure,
            Function.mem_support]
          refine ⟨3, by simp [hc₃], ?_⟩; fin_cases i <;> decide
        change 3 ≤ Nat.card (_root_.lowerClosure (Function.support
          (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
            c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4))
        rw [heq]; simp
    · have heq : (_root_.lowerClosure (Function.support
          (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
            c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4)) = Set.univ := by
        ext i
        simp only [Set.mem_univ, iff_true, SetLike.mem_coe, mem_lowerClosure, Function.mem_support]
        refine ⟨3, by simp [hc₃], ?_⟩; fin_cases i <;> decide
      change 3 ≤ Nat.card (_root_.lowerClosure (Function.support
        (c₀ • (![1, 1, 0, 0] : Fin 4 → E) + (c₂ • (![0, 0, 1, 0] : Fin 4 → E) +
          c₃ • (![0, 0, 0, 1] : Fin 4 → E)))) : Set (Fin 4))
      rw [heq]; simp
  have hdQ : quantumPosetMinDist isTraceDualBasis_binaryBasis P_chain
      (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 3 := by
    apply quantumPosetMinDist_eq_of_hasQuantumPosetMinDist
    rw [hasQuantumPosetMinDist_transfer isTraceDualBasis_binaryBasis hS_ne]
    exact ⟨hwt_sdiff_ge, (![0, 0, 1, 0], 0), hu₀_mem, hu₀_wt⟩
  have hwt_v1 : PosetCode.posetWeight P_chain (![1, 1, 0, 0] : Fin 4 → E) = 2 := by
    let _ : Preorder (Fin 4) := P_chain.toPreorder
    rw [PosetCode.posetWeight_def, PosetCode.posetSupport_def]
    have heq : (_root_.lowerClosure (Function.support (![1, 1, 0, 0] : Fin 4 → E)) :
        Set (Fin 4)) = ↑({0, 1} : Finset (Fin 4)) := by
      ext i
      simp only [SetLike.mem_coe, mem_lowerClosure, Function.mem_support,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, hij⟩
        fin_cases j
        · have hi : i ≤ 0 := hij; omega
        · have hi : i ≤ 1 := hij; omega
        · simp at hj
        · simp at hj
      · rintro (rfl | rfl) <;> exact ⟨1, by simp, by decide⟩
    change Nat.card (_root_.lowerClosure (Function.support (![1, 1, 0, 0] : Fin 4 → E)) :
      Set (Fin 4)) = 2
    rw [heq]; simp
  have hnot_pure : ¬ IsPosetPure isTraceDualBasis_binaryBasis P_chain S := by
    rw [isPosetPure_stabilizer_iff_dual isTraceDualBasis_binaryBasis hEF hγ S P_chain,
      hcode_map, ← FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual,
      congrArg Submodule.toAddSubgroup hdual_eq]
    have hd_herm : PosetCode.posetMinDist P_chain (D_herm : Set (Fin 4 → E)) ≤ 2 := by
      have hdist : PosetCode.posetDist P_chain (![1, 1, 0, 0] : Fin 4 → E) 0 = 2 := by
        rw [PosetCode.posetDist_def, sub_zero, hwt_v1]
      rw [← hdist]
      exact PosetCode.posetMinDist_le P_chain (Submodule.subset_span rfl) D_herm.zero_mem
        (fun h ↦ one_ne_zero (congrFun h 0))
    rw [hdQ]
    change ¬ (3 ≤ PosetCode.posetMinDist P_chain (D_herm : Set (Fin 4 → E)))
    omega
  have hnot_mds : ¬ IsMDSStabilizerPosetCode isTraceDualBasis_binaryBasis P_chain S := by
    rw [isMDSStabilizerPosetCode_def, hK, hdQ, ZMod.card 2, Fintype.card_fin]; decide
  exact ⟨hK, hdQ, hnot_pure, hnot_mds⟩

private lemma intro_T4_part3
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hEF : Module.finrank (ZMod 2) E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap (ZMod 2) E)) :
    let σ := (FiniteField.quadraticFrobenius (ZMod 2) E).toRingEquiv
    let ψ := QuantumInformation.symplecticToQuadraticEquiv (ZMod 2) E hEF hγ (Fin 4)
    let D₁ : Submodule E (Fin 4 → E) :=
      σ.galoisDual (Submodule.span E {![1, γ, 1 + γ, 1]})
    AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D₁.toAddSubgroup <
        D₁.toAddSubgroup ∧
      ∀ S₁ : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4)),
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).map
            ψ.toAddEquiv.toAddMonoidHom =
          AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D₁.toAddSubgroup →
        QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₁ = ⊥ := by
  intro σ ψ D₁
  have hσ : Function.Involutive σ := FiniteField.quadraticFrobenius_involutive (ZMod 2) E hEF
  have hchar2 : ∀ x : E, x + x = 0 := fun x ↦ by
    have h2 : (2 : E) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [← two_mul, h2, zero_mul]
  have hinv : σ (σ γ) = γ := hσ γ
  have htr_range : γ + σ γ ∈ Set.range (algebraMap (ZMod 2) E) := by
    rw [← FiniteField.quadraticFrobenius_eq_self_iff (ZMod 2) E]
    change σ (γ + σ γ) = γ + σ γ; rw [map_add, hinv, add_comm]
  have htr_one : γ + σ γ = 1 := by
    rcases htr_range with ⟨c, hc⟩
    fin_cases c
    · exfalso
      have h0 : γ + σ γ = 0 := hc.symm.trans (map_zero _)
      apply hγ; rw [← FiniteField.quadraticFrobenius_eq_self_iff (ZMod 2) E]; change σ γ = γ
      calc σ γ = 0 + σ γ := (zero_add _).symm
        _ = (γ + γ) + σ γ := by rw [hchar2 γ]
        _ = γ + (γ + σ γ) := add_assoc _ _ _
        _ = γ := by rw [h0, add_zero]
    · exact hc.symm.trans (map_one _)
  have hnorm_range : γ * σ γ ∈ Set.range (algebraMap (ZMod 2) E) := by
    rw [← FiniteField.quadraticFrobenius_eq_self_iff (ZMod 2) E]
    change σ (γ * σ γ) = γ * σ γ; rw [map_mul, hinv, mul_comm]
  have hnorm_one : γ * σ γ = 1 := by
    rcases hnorm_range with ⟨c, hc⟩
    fin_cases c
    · exfalso
      have h0 : γ * σ γ = 0 := hc.symm.trans (map_zero _)
      rcases mul_eq_zero.mp h0 with rfl | hsg
      · exact hγ ⟨0, map_zero _⟩
      · have h0' : γ = 0 := σ.injective (by simpa using hsg); exact hγ ⟨0, by simp [h0']⟩
    · exact hc.symm.trans (map_one _)
  have hself : (1 : E) * σ 1 + γ * σ γ + (1 + γ) * σ (1 + γ) + 1 * σ 1 = 0 := by
    have h2 : (2 : E) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    have hexp : (1 : E) * σ 1 + γ * σ γ + (1 + γ) * σ (1 + γ) + 1 * σ 1 =
        2 + (1 + (γ + σ γ)) + 2 * (γ * σ γ) := by
      rw [map_one, map_add, map_one]; ring
    rw [hexp, h2, htr_one, zero_mul, zero_add, add_zero]
    exact hchar2 1
  let L₁ : Submodule E (Fin 4 → E) := Submodule.span E {![1, γ, 1 + γ, 1]}
  have hD₁_dual : σ.galoisDual D₁ = L₁ := RingEquiv.galoisDual_galoisDual σ hσ L₁
  have hL₁_le : L₁ ≤ D₁ := by
    rw [Submodule.span_le]
    intro w hw
    rcases hw with rfl
    change (![1, γ, 1 + γ, 1] : Fin 4 → E) ∈ σ.galoisDual (Submodule.span E {![1, γ, 1 + γ, 1]})
    rw [RingEquiv.mem_galoisDual]
    intro v hv; rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    have h2v : ((![1, γ, 1 + γ, 1] : Fin 4 → E) 2) = 1 + γ := rfl
    have h3v : ((![1, γ, 1 + γ, 1] : Fin 4 → E) 3) = 1 := rfl
    have h1 : (∑ i : Fin 4, (c • (![1, γ, 1 + γ, 1] : Fin 4 → E)) i *
        σ ((![1, γ, 1 + γ, 1] : Fin 4 → E) i)) =
        c * ((1 : E) * σ 1 + γ * σ γ + (1 + γ) * σ (1 + γ) + 1 * σ 1) := by
      rw [Fin.sum_univ_four]
      simp only [Pi.smul_apply, smul_eq_mul, h2v, h3v]
      change c * 1 * σ 1 + c * γ * σ γ + c * (1 + γ) * σ (1 + γ) + c * 1 * σ 1 =
        c * ((1 : E) * σ 1 + γ * σ γ + (1 + γ) * σ (1 + γ) + 1 * σ 1)
      ring
    rw [h1, hself, mul_zero]
  have hnot_mem₁ : (![1, 0, 0, 1] : Fin 4 → E) ∉ L₁ := by
    rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
    have h0 : c = 1 := by simpa using congrFun hc 0
    have h1 : γ = 0 := by simpa [h0] using congrFun hc 1
    exact hγ ⟨0, by simp [h1]⟩
  have hmem₁ : (![1, 0, 0, 1] : Fin 4 → E) ∈ D₁ := by
    change (![1, 0, 0, 1] : Fin 4 → E) ∈ σ.galoisDual (Submodule.span E {![1, γ, 1 + γ, 1]})
    rw [RingEquiv.mem_galoisDual]
    intro v hv
    rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    simp [Fin.sum_univ_four, hchar2]
  have hdual₁_lt : AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D₁.toAddSubgroup <
      D₁.toAddSubgroup := by
    rw [← SetLike.coe_ssubset_coe]
    change (AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D₁.toAddSubgroup :
        Set (Fin 4 → E)) ⊂ (D₁ : Set (Fin 4 → E))
    rw [← FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual,
      congrArg Submodule.toAddSubgroup hD₁_dual]
    refine lt_of_le_of_ne hL₁_le fun heq ↦ hnot_mem₁ ?_
    change (![1, 0, 0, 1] : Fin 4 → E) ∈ L₁.toAddSubgroup
    rw [← SetLike.mem_coe, heq]; exact hmem₁
  have hno_lift : ∀ S₁ : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4)),
      (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).map
          ψ.toAddEquiv.toAddMonoidHom =
        AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D₁.toAddSubgroup →
      QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₁ = ⊥ := by
    intro S₁ hmap₁
    let w₁ : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) := (![1, 0, 1, 1], ![0, 1, 1, 0])
    have hw₁_eq : ψ w₁ = (![1, γ, 1 + γ, 1] : Fin 4 → E) := by
      ext i; fin_cases i <;> simp [w₁, ψ, QuantumInformation.symplecticToQuadraticEquiv_apply]
    have hw₁_map : ψ w₁ ∈ (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).map
        ψ.toAddEquiv.toAddMonoidHom := by
      rw [hmap₁, ← FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual,
        congrArg Submodule.toAddSubgroup hD₁_dual]
      change ψ w₁ ∈ L₁; rw [hw₁_eq]; exact Submodule.subset_span rfl
    have hw₁_code : w₁ ∈ Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁ := by
      rw [AddSubgroup.mem_map] at hw₁_map; rcases hw₁_map with ⟨u, hu, huw⟩
      exact ψ.injective huw ▸ hu
    rw [Matrix.mem_symplecticCode_iff] at hw₁_code
    obtain ⟨g, hgS, hgsymp⟩ := hw₁_code
    rw [Matrix.quditErrorGroup.toSymplecticFun_eq_iff] at hgsymp
    obtain ⟨c, hgmat⟩ := hgsymp
    have htr1 : Matrix.quditSymplecticTrace 2
        (![1, 0, 1, 1] : Fin 4 → ZMod 2) ![0, 1, 1, 0] = 1 := by
      simp [Matrix.quditSymplecticTrace_def, Fin.sum_univ_four]
    have hroot1 : WeylHeisenberg.rootOfUnity (1 : ZMod 2) = (-1 : ℂ) := by
      rw [WeylHeisenberg.rootOfUnity_def]
      have hval : ((1 : ZMod 2).val : ℂ) = 1 := by simp [ZMod.val_one]
      have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 : ZMod 2).val : ℂ) / (2 : ℕ) =
          Real.pi * Complex.I := by
        rw [hval]; norm_num; ring
      rw [harg, Complex.exp_pi_mul_I]
    have hgg_mat : ((g * g).1 : Matrix (Fin 4 → Unit → ZMod 2) (Fin 4 → Unit → ZMod 2) ℂ) =
        -1 := by
      change (g.1 : Matrix (Fin 4 → Unit → ZMod 2) (Fin 4 → Unit → ZMod 2) ℂ) *
        (g.1 : Matrix (Fin 4 → Unit → ZMod 2) (Fin 4 → Unit → ZMod 2) ℂ) = -1
      rw [hgmat, smul_mul_smul_comm, ← WeylHeisenberg.rootOfUnity_add, CharTwo.add_self_eq_zero c,
        WeylHeisenberg.rootOfUnity_zero, one_smul,
        Matrix.quditPauli_mul isTraceDualBasis_binaryBasis,
        htr1, hroot1]
      have ha0 : (![1, 0, 1, 1] : Fin 4 → ZMod 2) + ![1, 0, 1, 1] = 0 :=
        funext fun j ↦ CharTwo.add_self_eq_zero _
      have hb0 : (![0, 1, 1, 0] : Fin 4 → ZMod 2) + ![0, 1, 1, 0] = 0 :=
        funext fun j ↦ CharTwo.add_self_eq_zero _
      rw [ha0, hb0, Matrix.quditPauli_zero_zero, neg_smul, one_smul]
    rw [Submodule.eq_bot_iff]; intro v hv
    rw [QuantumInformation.mem_stabilizerSubmodule_iff] at hv
    have hfix := hv (g * g) (S₁.mul_mem hgS hgS)
    change (Matrix.toLpLin 2 2) ((g * g).1 :
        Matrix (Fin 4 → Unit → ZMod 2) (Fin 4 → Unit → ZMod 2) ℂ) v = v at hfix
    rw [hgg_mat, map_neg (Matrix.toLpLin 2 2) 1, Matrix.toLpLin_one, LinearMap.neg_apply,
      LinearMap.id_apply] at hfix
    have h2v : (2 : ℂ) • v = 0 := by
      calc (2 : ℂ) • v = v + v := two_smul ℂ v
        _ = -v + v := by rw [hfix]
        _ = 0 := neg_add_cancel v
    exact (smul_eq_zero.mp h2v).resolve_left (by norm_num)
  exact ⟨hdual₁_lt, hno_lift⟩

/-- **Counterexamples to un-repaired stabilizer MDS existence on `Fin 4` over `ZMod 2`**:
for any quadratic extension `E / ZMod 2` and `γ ∈ E \ ZMod 2`:
(a) `D = span_E {![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]}` satisfies `D^{⊥_a} < D` and
    `finrank E D = 3`, so `n - 2 * k = -2 < 0` and `¬ (D ≤ D^{⊥_h})`.
(b) Under chain order `0 < 1 < 2 < 3`, `D` is an MDS `P`-code of minimum `P`-distance `2`, while
    the lifted stabilizer code `Q(S)` from `D^{⊥_a}` has `finrank ℂ Q(S) = 4` and `d_P(Q(S)) = 3`,
    and is neither `P`-pure nor an MDS stabilizer `P`-code.
(c) `D₁ = (span_E {![1, γ, 1 + γ, 1]})^{⊥_h}` satisfies `D₁^{⊥_a} < D₁`, yet no subgroup
    `S ≤ G_4` lifting `ψ⁻¹(D₁^{⊥_a})` satisfies `Q(S) ≠ ⊥`. -/
theorem intro_T4_counterexample
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hEF : Module.finrank (ZMod 2) E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap (ZMod 2) E)) :
    let σ := (FiniteField.quadraticFrobenius (ZMod 2) E).toRingEquiv
    let ψ := QuantumInformation.symplecticToQuadraticEquiv (ZMod 2) E hEF hγ (Fin 4)
    let D : Submodule E (Fin 4 → E) :=
      Submodule.span E {![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]}
    let P_chain : PartialOrder (Fin 4) := inferInstance
    let S : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4)) :=
      Subgroup.closure
        {mkBinaryPauli ![1, 1, 0, 0] 0, mkBinaryPauli 0 ![1, 1, 0, 0]}
    let D₁ : Submodule E (Fin 4 → E) :=
      σ.galoisDual (Submodule.span E {![1, γ, 1 + γ, 1]})
    AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup < D.toAddSubgroup ∧
      Module.finrank E D = 3 ∧
      (4 : ℤ) - 2 * (Module.finrank E D : ℤ) = -2 ∧
      ¬ (D ≤ σ.galoisDual D) ∧
      PosetCode.IsMDSPosetCode (Fin 4) P_chain E (D : Set (Fin 4 → E)) ∧
      PosetCode.posetMinDist P_chain (D : Set (Fin 4 → E)) = 2 ∧
      (Matrix.symplecticCode isTraceDualBasis_binaryBasis S).map
          ψ.toAddEquiv.toAddMonoidHom =
        AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D.toAddSubgroup ∧
      Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 4 ∧
      quantumPosetMinDist isTraceDualBasis_binaryBasis P_chain
        (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 3 ∧
      ¬ IsPosetPure isTraceDualBasis_binaryBasis P_chain S ∧
      ¬ IsMDSStabilizerPosetCode isTraceDualBasis_binaryBasis P_chain S ∧
      AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D₁.toAddSubgroup <
        D₁.toAddSubgroup ∧
      ∀ S₁ : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 4)),
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).map
            ψ.toAddEquiv.toAddMonoidHom =
          AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D₁.toAddSubgroup →
        QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₁ = ⊥ := by
  obtain ⟨hdual_eq, hdual_lt, hfin_D, hnot_iso, hMDS_D, hd_D, hcode_map, hmem_S⟩ :=
    intro_T4_part1 hEF hγ
  obtain ⟨hK, hdQ, hnot_pure, hnot_mds⟩ :=
    intro_T4_part2 hEF hγ hdual_eq hcode_map hmem_S
  obtain ⟨hdual₁_lt, hno_lift⟩ := intro_T4_part3 hEF hγ
  exact ⟨hdual_lt, hfin_D, by omega, hnot_iso, hMDS_D, hd_D, hcode_map, hK, hdQ,
    hnot_pure, hnot_mds, hdual₁_lt, hno_lift⟩

/-- **Concrete `[[3, 2, 2]]_2` MDS stabilizer poset code witness on `Fin 3` over `ZMod 2`**:
for `D = (span_E {![1, 1, 0]})^{⊥_h} ≤ (Fin 3 → E)` (`k = 2`), `D^{⊥_a} = span_E {![1, 1, 0]} < D`
lifts to `S = ⟨X ⊗ X ⊗ I, Z ⊗ Z ⊗ I⟩ ≤ G_3`, giving a `P`-pure MDS stabilizer `P`-code
of dimension `K = 2 ^ (2 * 2 - 3) = 2` and minimum `P`-weight `d_P(Q) = 3 - 2 + 1 = 2`. -/
theorem witness_mdsStabilizerPosetCode_three_two_two :
    ∃ (P : PartialOrder (Fin 3))
      (S : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 3))),
      IsPosetPure isTraceDualBasis_binaryBasis P S ∧
        IsMDSStabilizerPosetCode isTraceDualBasis_binaryBasis P S ∧
        Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 2 ∧
        quantumPosetMinDist isTraceDualBasis_binaryBasis P
          (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 2 := by
  obtain ⟨E, _, _, _, hEF, γ, hγ⟩ := FiniteField.exists_quadraticExtension (ZMod 2)
  let σ := (FiniteField.quadraticFrobenius (ZMod 2) E).toRingEquiv
  have hσ : Function.Involutive σ := FiniteField.quadraticFrobenius_involutive (ZMod 2) E hEF
  let L : Submodule E (Fin 3 → E) := Submodule.span E {![1, 1, 0]}
  let D : Submodule E (Fin 3 → E) := σ.galoisDual L
  have hchar2 : ∀ x : E, x + x = 0 := fun x ↦ by
    have h2 : (2 : E) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [← two_mul, h2, zero_mul]
  have hdual_eq : σ.galoisDual D = L := RingEquiv.galoisDual_galoisDual σ hσ L
  have hL_le_D : L ≤ D := by
    rw [Submodule.span_le]
    intro w hw
    rcases hw with rfl
    change (![1, 1, 0] : Fin 3 → E) ∈ σ.galoisDual L
    rw [RingEquiv.mem_galoisDual]
    intro v hv; rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    simp [Fin.sum_univ_three, hchar2]
  have hnot_mem : (![0, 0, 1] : Fin 3 → E) ∉ L := by
    rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
    have h0 : c = 0 := by simpa using congrFun hc 0
    have h2 : (0 : E) = 1 := by simpa [h0] using congrFun hc 2
    exact zero_ne_one h2
  have hmem_D : (![0, 0, 1] : Fin 3 → E) ∈ D := by
    change (![0, 0, 1] : Fin 3 → E) ∈ σ.galoisDual L
    rw [RingEquiv.mem_galoisDual]
    intro v hv
    rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    simp [Fin.sum_univ_three]
  have hL_lt_D : L < D := lt_of_le_of_ne hL_le_D (fun heq ↦ hnot_mem (heq ▸ hmem_D))
  have hdual_lt : σ.galoisDual D < D := hdual_eq ▸ hL_lt_D
  have hfin_L : Module.finrank E L = 1 := by
    refine finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 0))
  have hfin_D : Module.finrank E D = 2 := by
    have h := RingEquiv.finrank_add_finrank_galoisDual σ D
    rw [hdual_eq, hfin_L] at h; simp only [Fintype.card_fin] at h; omega
  have hp : (2 : ℕ) ≠ 2 ∨ ∀ v ∈ σ.galoisDual D,
      Matrix.quditSymplecticTrace 2
        ((QuantumInformation.symplecticToQuadraticEquiv (ZMod 2) E hEF hγ (Fin 3)).symm v).1
        ((QuantumInformation.symplecticToQuadraticEquiv
          (ZMod 2) E hEF hγ (Fin 3)).symm v).2 = 0 := by
    right; intro v hv
    rw [hdual_eq, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    let ψ := QuantumInformation.symplecticToQuadraticEquiv (ZMod 2) E hEF hγ (Fin 3)
    obtain ⟨a₀, b₀, habc⟩ : ∃ a₀ b₀ : ZMod 2, algebraMap (ZMod 2) E a₀ + b₀ • γ = c :=
      ⟨(FiniteField.quadraticCoordEquiv (ZMod 2) E hEF hγ c).1,
       (FiniteField.quadraticCoordEquiv (ZMod 2) E hEF hγ c).2,
       (FiniteField.quadraticCoordEquiv (ZMod 2) E hEF hγ).symm_apply_apply c⟩
    have hpsi : ψ (a₀ • ![1, 1, 0], b₀ • ![1, 1, 0]) = c • (![1, 1, 0] : Fin 3 → E) := by
      ext i; fin_cases i <;> simp [ψ, QuantumInformation.symplecticToQuadraticEquiv_apply, habc]
    rw [← hpsi, ψ.symm_apply_apply, Matrix.quditSymplecticTrace_def, Fin.sum_univ_three]
    have h01 : (a₀ • (![1, 1, 0] : Fin 3 → ZMod 2)) 0 *
        (b₀ • (![1, 1, 0] : Fin 3 → ZMod 2)) 0 = a₀ * b₀ := by simp
    have h11 : (a₀ • (![1, 1, 0] : Fin 3 → ZMod 2)) 1 *
        (b₀ • (![1, 1, 0] : Fin 3 → ZMod 2)) 1 = a₀ * b₀ := by simp
    have h22 : (a₀ • (![1, 1, 0] : Fin 3 → ZMod 2)) 2 *
        (b₀ • (![1, 1, 0] : Fin 3 → ZMod 2)) 2 = 0 := by simp
    rw [h01, h11, h22, map_zero, add_zero, CharTwo.add_self_eq_zero]
  obtain ⟨P, S, hpure, hmds, _, hfin_Q, hdQ⟩ :=
    exists_mdsStabilizerPosetCode_of_galoisDual_lt isTraceDualBasis_binaryBasis hEF hγ D hdual_lt hp
  rw [hfin_D, ZMod.card 2, Fintype.card_fin] at hfin_Q
  rw [hfin_D, Fintype.card_fin] at hdQ
  norm_num at hfin_Q hdQ
  exact ⟨P, S, hpure, hmds, hfin_Q, hdQ⟩

end T4CounterexamplesAndWitness

end Papers.arxiv_2410_20993

