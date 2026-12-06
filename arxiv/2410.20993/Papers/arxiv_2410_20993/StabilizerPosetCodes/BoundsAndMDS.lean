module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, "MDS Stabilizer Poset
   Codes", arXiv:2410.20993 (v1), https://arxiv.org/abs/2410.20993v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20993.StabilizerPosetCodes.DefsAndTransfer

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Poset Singleton Bound, Purity, and MDS Stabilizer Characterizations

Formalization of Sections 3, 5, and 6 of Mahir Bilen Can, *"MDS Stabilizer Poset Codes"*
(`arXiv:2410.20993v1`), under standard Lean axioms:

- **Quadratic-extension image transfer** (`coe_map_symplecticToQuadraticEquiv`,
  `coe_traceAlternatingDual_map_eq`, `posetMinDist_map_symplecticToQuadraticEquiv`,
  `posetMinDist_traceAlternatingDual_map_eq`).
- **Purity and Quantum Poset Singleton Bound**: unconditional dual Singleton bound
  `quantum_poset_singleton_bound_unconditional`, repaired `P`-pure Quantum Poset Singleton Bound
  `quantum_poset_singleton_bound` (and real power form `quantum_poset_singleton_bound_zpow`),
  purity equivalences `isPosetPure_stabilizer_iff_dual` and `isPosetPure_stabilizer_iff_eq_dual`,
  and the explicit `Fin 2` over `ZMod 2` counterexample `remark_pure_and_intro_T1_counterexample`.
- **MDS Stabilizer Characterizations**: equivalence with MDS trace-alternating dual codes
  `isMDSStabilizerPosetCode_iff_dual_isMDSPosetCode`, sufficient condition for the primal
  additive code `isMDSPosetCode_of_isMDSStabilizerPosetCode`, base-`q^2` logarithmic and
  `I`-ideal-perfect characterization `isMDSStabilizerPosetCode_iff_idealPerfect` (with parity
  equivalence `isMDSStabilizerPosetCode_logb_parity_iff`), and the explicit `Fin 2` over `ZMod 2`
  counterexample `intro_T5_log_q_counterexample`.

## Source correspondence

* `smds.tex` (`arXiv:2410.20993v1`):
  * Section 3 (lines 813–820, Remark 3.4, part 2): stabilizer `P`-purity equivalences
    (`isPosetPure_stabilizer_iff_dual`, `isPosetPure_stabilizer_iff_eq_dual`,
    `posetMinDist_dual_le_posetMinDist_add`) and counterexample
    (`remark_pure_and_intro_T1_counterexample`).
  * Section 5 (lines 158–162 and 919–962, Theorem 1.1): unconditional dual Singleton
    bound (`quantum_poset_singleton_bound_unconditional`) and `P`-pure Quantum Poset Singleton Bound
    (`quantum_poset_singleton_bound`, `quantum_poset_singleton_bound_zpow`).
  * Section 6 (lines 218–227, 259–263, 983–1072, Theorems 1.3 and 1.5): dual MDS characterization
    (`isMDSStabilizerPosetCode_iff_dual_isMDSPosetCode`), primal MDS sufficiency
    (`isMDSPosetCode_of_isMDSStabilizerPosetCode`), and ideal-perfect characterization
    (`isMDSStabilizerPosetCode_iff_idealPerfect`, `isMDSStabilizerPosetCode_logb_parity_iff`,
    `intro_T5_log_q_counterexample`).

## Formalization Notes

* In Remark 3.4 (part 2, lines 817–820) and Theorem 1.1 (lines 158–162, 956–961), `D ⊆ D^{⊥_a}`
  forces `d_P(D^{⊥_a}) ≤ d_P(D)` whenever `Q(S) ≠ ⊥`, whereas stabilizer `P`-purity is equivalent to
  `d_P(Q) ≤ d_P(D)` (i.e. `d_P(Q) = d_P(D^{⊥_a})` for `K > 1`), and Theorem 1.1 requires
  `IsPosetPure` (`remark_pure_and_intro_T1_counterexample`).
* In Theorem 1.5 (lines 259–263, 1054–1071), `D^{⊥_a}` is an additive `P`-code over
  `F_{q^2}` (alphabet size `q^2`), so the logarithmic integrality and ideal-size conditions require
  base `q^2` (`Real.logb (q^2) |D^{⊥_a}|`, equivalently `log_q K + n ∈ 2ℤ`) rather than base `q`
  (`intro_T5_log_q_counterexample`).
-/

public section

namespace Papers.arxiv_2410_20993

open scoped Matrix
open PaperLib

/-! ### 3. Quantum Poset Singleton Bound, Purity, and `Fin 2` Counterexamples -/

section QuadraticMapHelpers
variable {F E J : Type*} [Field F] [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
  {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))

/-- Carrier set of the additive-subgroup image of `C` under `symplecticToQuadraticEquiv`. -/
theorem coe_map_symplecticToQuadraticEquiv (C : AddSubgroup ((J → F) × (J → F))) :
    ((C.map (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom :
        AddSubgroup (J → E)) : Set (J → E)) =
      QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J ''
        (C : Set ((J → F) × (J → F))) := by
  ext y
  simp

/-- `symplecticToQuadraticEquiv` preserves `Nat.card` on additive subgroups. -/
theorem natCard_map_symplecticToQuadraticEquiv (C : AddSubgroup ((J → F) × (J → F))) :
    Nat.card (C.map
        (QuantumInformation.symplecticToQuadraticEquiv
          F E hEF hγ J).toAddEquiv.toAddMonoidHom) =
      Nat.card C := by
  let ψ := QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J
  change Nat.card (C.map ψ.toAddEquiv.toAddMonoidHom : Set (J → E)) =
    Nat.card (C : Set ((J → F) × (J → F)))
  rw [coe_map_symplecticToQuadraticEquiv]
  exact Nat.card_image_of_injective ψ.injective _

/-- `symplecticToQuadraticEquiv` preserves minimum `P`-distance on additive subgroups. -/
theorem posetMinDist_map_symplecticToQuadraticEquiv [Fintype J] (P : PartialOrder J)
    (C : AddSubgroup ((J → F) × (J → F))) :
    PosetCode.posetMinDist P
        ((C.map
          (QuantumInformation.symplecticToQuadraticEquiv
            F E hEF hγ J).toAddEquiv.toAddMonoidHom :
          AddSubgroup (J → E)) : Set (J → E)) =
      QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) := by
  rw [coe_map_symplecticToQuadraticEquiv]
  exact QuantumInformation.posetMinDist_image_symplecticToQuadraticEquiv F E hEF hγ P _

end QuadraticMapHelpers

section QuadraticDualHelpers
variable {p : ℕ} [Fact p.Prime] {F E J : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2)
  {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) [Fintype J]

/-- Carrier set of the trace-alternating dual of the image of `C` equals the image of
`C.symplecticDual p` under `symplecticToQuadraticEquiv`. -/
theorem coe_traceAlternatingDual_map_eq (C : AddSubgroup ((J → F) × (J → F))) :
    ((AddSubgroup.traceAlternatingDual p F E hEF hγ
        (C.map (QuantumInformation.symplecticToQuadraticEquiv
          F E hEF hγ J).toAddEquiv.toAddMonoidHom) :
        AddSubgroup (J → E)) : Set (J → E)) =
      QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J ''
        ((C.symplecticDual p : AddSubgroup ((J → F) × (J → F))) : Set ((J → F) × (J → F))) := by
  let ψ := QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J
  have hmem : ∀ u, u ∈ C.symplecticDual p ↔
      ψ u ∈ AddSubgroup.traceAlternatingDual p F E hEF hγ (C.map ψ.toAddEquiv.toAddMonoidHom) :=
    fun u ↦ by
      rw [AddSubgroup.symplecticDual_eq_comap_traceAlternatingDual p F E hEF hγ C]
      rfl
  ext y
  constructor
  · intro hy
    refine ⟨ψ.symm y, (hmem (ψ.symm y)).mpr ?_, ψ.apply_symm_apply y⟩
    rwa [ψ.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mp hx

/-- Cardinality of the trace-alternating dual of the image of `C` equals
`Nat.card (C.symplecticDual p)`. -/
theorem natCard_traceAlternatingDual_map_eq (C : AddSubgroup ((J → F) × (J → F))) :
    Nat.card (AddSubgroup.traceAlternatingDual p F E hEF hγ
        (C.map (QuantumInformation.symplecticToQuadraticEquiv
          F E hEF hγ J).toAddEquiv.toAddMonoidHom)) =
      Nat.card (C.symplecticDual p) := by
  let ψ := QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J
  change Nat.card ((AddSubgroup.traceAlternatingDual p F E hEF hγ
      (C.map ψ.toAddEquiv.toAddMonoidHom) : AddSubgroup (J → E)) : Set (J → E)) =
    Nat.card ((C.symplecticDual p : AddSubgroup ((J → F) × (J → F))) : Set ((J → F) × (J → F)))
  rw [coe_traceAlternatingDual_map_eq]
  exact Nat.card_image_of_injective ψ.injective _

/-- Minimum `P`-distance of the trace-alternating dual of the image of `C` equals the symplectic
minimum `P`-distance of `C.symplecticDual p`. -/
theorem posetMinDist_traceAlternatingDual_map_eq (P : PartialOrder J)
    (C : AddSubgroup ((J → F) × (J → F))) :
    PosetCode.posetMinDist P
        ((AddSubgroup.traceAlternatingDual p F E hEF hγ
          (C.map (QuantumInformation.symplecticToQuadraticEquiv
          F E hEF hγ J).toAddEquiv.toAddMonoidHom) :
          AddSubgroup (J → E)) : Set (J → E)) =
      QuantumInformation.symplecticPosetMinDist P
        ((C.symplecticDual p : AddSubgroup ((J → F) × (J → F))) : Set ((J → F) × (J → F))) := by
  rw [coe_traceAlternatingDual_map_eq]
  exact QuantumInformation.posetMinDist_image_symplecticToQuadraticEquiv F E hEF hγ P _

end QuadraticDualHelpers

section PurityFinite
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}

/-- **Stabilizer `P`-purity via quadratic-extension image**: `S` is `P`-pure iff
`quantumPosetMinDist hαβ P Q(S) ≤ PosetCode.posetMinDist P (D_add : Set (J → E))`, where `D_add`
is the image of `Matrix.symplecticCode hαβ S` under
`QuantumInformation.symplecticToQuadraticEquiv`. -/
theorem isPosetPure_stabilizer_iff_dual (hαβ : FiniteField.IsTraceDualBasis p α β)
    {E : Type*} [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (S : Subgroup (Matrix.quditErrorGroup α β J))
    (P : PartialOrder J) :
    IsPosetPure hαβ P S ↔
      quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) ≤
        PosetCode.posetMinDist P
          (((Matrix.symplecticCode hαβ S).map
            (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom :
            AddSubgroup (J → E)) : Set (J → E)) := by
  rw [posetMinDist_map_symplecticToQuadraticEquiv]
  exact isPosetPure_iff_quantumPosetMinDist_le_symplectic hαβ S P

end PurityFinite

section PurityAndSingletonBound
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}

/-- For any nontrivial stabilizer code `Q(S) ≠ ⊥`, the trace-alternating dual `D^{⊥_a}` has
poset minimum distance at most that of `D` (since `D ≤ D^{⊥_a}`). -/
theorem posetMinDist_dual_le_posetMinDist_add (hαβ : FiniteField.IsTraceDualBasis p α β)
    {E : Type*} [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hS : QuantumInformation.stabilizerSubmodule α β S ≠ ⊥) (P : PartialOrder J) :
    PosetCode.posetMinDist P
        ((AddSubgroup.traceAlternatingDual p F E hEF hγ
          ((Matrix.symplecticCode hαβ S).map
            (QuantumInformation.symplecticToQuadraticEquiv
              F E hEF hγ J).toAddEquiv.toAddMonoidHom) :
          AddSubgroup (J → E)) : Set (J → E)) ≤
      PosetCode.posetMinDist P
        (((Matrix.symplecticCode hαβ S).map
          (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom :
          AddSubgroup (J → E)) : Set (J → E)) := by
  rw [posetMinDist_map_symplecticToQuadraticEquiv, posetMinDist_traceAlternatingDual_map_eq]
  let C := Matrix.symplecticCode hαβ S
  have hCD := stabilizer_transfer_self_orthogonal hαβ hS
  by_cases hC : C = ⊥
  · have hCset : (C : Set ((J → F) × (J → F))) = {0} := by rw [hC]; ext x; simp
    rw [hCset, QuantumInformation.symplecticPosetMinDist_singleton]
    exact QuantumInformation.symplecticPosetMinDist_le_card_add_one P _
  · obtain ⟨w, hwC, hw0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
    exact QuantumInformation.symplecticPosetMinDist_le_of_subset P ⟨w, hwC, 0, C.zero_mem, hw0⟩ hCD

/-- For `1 < finrank ℂ Q(S)`, `S` is `P`-pure iff `quantumPosetMinDist hαβ P Q(S)` equals
`PosetCode.posetMinDist P (D_dual : Set (J → E))`. -/
theorem isPosetPure_stabilizer_iff_eq_dual (hαβ : FiniteField.IsTraceDualBasis p α β)
    {E : Type*} [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) :
    IsPosetPure hαβ P S ↔
      quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) =
        PosetCode.posetMinDist P
          ((AddSubgroup.traceAlternatingDual p F E hEF hγ
            ((Matrix.symplecticCode hαβ S).map
              (QuantumInformation.symplecticToQuadraticEquiv
              F E hEF hγ J).toAddEquiv.toAddMonoidHom) :
            AddSubgroup (J → E)) : Set (J → E)) := by
  rw [posetMinDist_traceAlternatingDual_map_eq]
  exact isPosetPure_iff_symplecticPosetMinDist hαβ hK P

/-- Unconditional symplectic-dual Singleton bound: for any stabilizer code with
`1 < finrank ℂ Q(S)`, `K * |F| ^ (2 * d_P(C^{⊥_s})) ≤ |F| ^ (|J| + 2)`. -/
theorem quantum_poset_singleton_bound_unconditional
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) :
    Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) *
        (Fintype.card F) ^
          (2 * QuantumInformation.symplecticPosetMinDist P
            ((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F)))) ≤
      (Fintype.card F) ^ (Fintype.card J + 2) := by
  have hS := stabilizerSubmodule_ne_bot_of_one_lt_finrank hK
  obtain ⟨E, _, _, _, hEF, γ, hγ⟩ := FiniteField.exists_quadraticExtension F
  let _ := Fintype.ofFinite E
  let Q := QuantumInformation.stabilizerSubmodule α β S
  let C := Matrix.symplecticCode hαβ S
  let D := C.symplecticDual p
  let ψ := QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J
  let D_img : Set (J → E) := ψ '' (D : Set ((J → F) × (J → F)))
  have hD_ne : D_img.Nonempty := ⟨ψ 0, 0, D.zero_mem, rfl⟩
  have hHKS := PosetCode.natCard_le_pow_add_one_sub_posetMinDist P hD_ne
  have hcard_img : Nat.card D_img = Nat.card D :=
    Nat.card_image_of_injective ψ.injective _
  have hcard_D : Nat.card D = Module.finrank ℂ Q * (Fintype.card F) ^ (Fintype.card J) :=
    QuantumInformation.natCard_symplecticDual_eq hαβ hS
  have hcard_E : Nat.card E = (Fintype.card F) ^ 2 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := E), hEF]
  have hmin : PosetCode.posetMinDist P D_img =
      QuantumInformation.symplecticPosetMinDist P (D : Set ((J → F) × (J → F))) :=
    QuantumInformation.posetMinDist_image_symplecticToQuadraticEquiv F E hEF hγ P _
  let d_dual : ℕ := QuantumInformation.symplecticPosetMinDist P (D : Set ((J → F) × (J → F)))
  have hd_le : d_dual ≤ Fintype.card J + 1 :=
    QuantumInformation.symplecticPosetMinDist_le_card_add_one P _
  rw [hcard_img, hcard_D, hcard_E, hmin] at hHKS
  change Module.finrank ℂ Q * (Fintype.card F) ^ (Fintype.card J) ≤
    ((Fintype.card F) ^ 2) ^ (Fintype.card J + 1 - d_dual) at hHKS
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hexp : 2 * (Fintype.card J + 1 - d_dual) + 2 * d_dual =
      Fintype.card J + (Fintype.card J + 2) := by omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq_pos (Fintype.card J))
  calc (Module.finrank ℂ Q * (Fintype.card F) ^ (2 * d_dual)) *
        (Fintype.card F) ^ (Fintype.card J)
      = (Module.finrank ℂ Q * (Fintype.card F) ^ (Fintype.card J)) *
          (Fintype.card F) ^ (2 * d_dual) := by ring
    _ ≤ ((Fintype.card F) ^ 2) ^ (Fintype.card J + 1 - d_dual) *
          (Fintype.card F) ^ (2 * d_dual) := Nat.mul_le_mul_right _ hHKS
    _ = (Fintype.card F) ^ (2 * (Fintype.card J + 1 - d_dual) + 2 * d_dual) := by
          rw [← pow_mul, ← pow_add]
    _ = (Fintype.card F) ^ (Fintype.card J + (Fintype.card J + 2)) := by rw [hexp]
    _ = (Fintype.card F) ^ (Fintype.card J + 2) * (Fintype.card F) ^ (Fintype.card J) := by
          rw [pow_add, mul_comm]

/-- **Quantum Poset Singleton Bound**: for a `P`-pure stabilizer code with `1 < finrank ℂ Q(S)`,
`2 * d_P(Q) ≤ n + 1` and `K ≤ q ^ (n + 2 - 2 * d_P(Q))`. -/
theorem quantum_poset_singleton_bound (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) (hpure : IsPosetPure hαβ P S) :
    2 * quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) ≤
        Fintype.card J + 1 ∧
      Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) ≤
        (Fintype.card F) ^
          (Fintype.card J + 2 -
            2 * quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S)) := by
  let Q := QuantumInformation.stabilizerSubmodule α β S
  let d := quantumPosetMinDist hαβ P Q
  let q := Fintype.card F
  let n := Fintype.card J
  have hmul : Module.finrank ℂ Q * q ^ (2 * d) ≤ q ^ (n + 2) := by
    have h := quantum_poset_singleton_bound_unconditional hαβ hK P
    rwa [← (isPosetPure_iff_symplecticPosetMinDist hαβ hK P).mp hpure] at h
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hq_pos : 0 < q := Fintype.card_pos
  have hlt_pow : q ^ (2 * d) < q ^ (n + 2) := by
    calc q ^ (2 * d) = 1 * q ^ (2 * d) := (one_mul _).symm
      _ < Module.finrank ℂ Q * q ^ (2 * d) :=
          Nat.mul_lt_mul_of_pos_right hK (pow_pos hq_pos (2 * d))
      _ ≤ q ^ (n + 2) := hmul
  have hlt_exp : 2 * d < n + 2 := (Nat.pow_lt_pow_iff_right hq_gt).mp hlt_pow
  have hle_exp : 2 * d ≤ n + 1 := Nat.lt_succ_iff.mp hlt_exp
  refine ⟨hle_exp, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq_pos (2 * d))
  calc Module.finrank ℂ Q * q ^ (2 * d) ≤ q ^ (n + 2) := hmul
    _ = q ^ (n + 2 - 2 * d + 2 * d) := by rw [Nat.sub_add_cancel (by omega)]
    _ = q ^ (n + 2 - 2 * d) * q ^ (2 * d) := pow_add q _ _

/-- Real integer-exponent Quantum Poset Singleton Bound for a `P`-pure stabilizer code with
`1 < finrank ℂ Q(S)`. -/
theorem quantum_poset_singleton_bound_zpow (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) (hpure : IsPosetPure hαβ P S) :
    (Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) : ℝ) ≤
      (Fintype.card F : ℝ) ^
        ((Fintype.card J : ℤ) -
          2 * (quantumPosetMinDist hαβ P
            (QuantumInformation.stabilizerSubmodule α β S) : ℤ) + 2) := by
  obtain ⟨hle, hbound⟩ := quantum_poset_singleton_bound hαβ hK P hpure
  have hR : (Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) : ℝ) ≤
      (Fintype.card F : ℝ) ^
        ((Fintype.card J + 2 -
          2 * quantumPosetMinDist hαβ P
            (QuantumInformation.stabilizerSubmodule α β S) : ℕ) : ℤ) := by
    exact_mod_cast hbound
  convert hR using 2
  omega

end PurityAndSingletonBound

section BinaryPauliHelpers

/-- Standard `1`-element `ZMod 2`-basis of `ZMod 2` indexed by `Unit`. -/
@[nolint defsWithUnderscore]
noncomputable def binaryBasis : Module.Basis Unit (ZMod 2) (ZMod 2) :=
  (Pi.basisFun (ZMod 2) Unit).map (LinearEquiv.funUnique Unit (ZMod 2) (ZMod 2))

/-- `binaryBasis` is self-trace-dual over `ZMod 2`. -/
theorem isTraceDualBasis_binaryBasis :
    FiniteField.IsTraceDualBasis 2 binaryBasis binaryBasis := by
  rw [FiniteField.isTraceDualBasis_def]
  intro i j; cases i; cases j; simp [binaryBasis]

/-- Binary multi-qubit Pauli operator `X(a) Z(b)` in
`Matrix.quditErrorGroup binaryBasis binaryBasis J`. -/
@[nolint defsWithUnderscore]
noncomputable def mkBinaryPauli {J : Type*} [Fintype J] [DecidableEq J]
    (a b : J → ZMod 2) : Matrix.quditErrorGroup binaryBasis binaryBasis J :=
  ⟨⟨Matrix.quditPauli binaryBasis binaryBasis a b,
      Matrix.quditPauli_mem_unitaryGroup binaryBasis binaryBasis a b⟩,
    Matrix.quditPauli_unitary_mem_quditErrorGroup binaryBasis binaryBasis a b⟩

/-- Underlying matrix of `mkBinaryPauli a b`. -/
@[simp]
theorem coe_mkBinaryPauli {J : Type*} [Fintype J] [DecidableEq J] (a b : J → ZMod 2) :
    ((mkBinaryPauli a b).1 : Matrix (J → Unit → ZMod 2) (J → Unit → ZMod 2) ℂ) =
      Matrix.quditPauli binaryBasis binaryBasis a b := by rfl

/-- Symplectic coordinates of `mkBinaryPauli a b` equal `(a, b)`. -/
theorem toSymplecticFun_mkBinaryPauli {J : Type*} [Fintype J] [DecidableEq J]
    (a b : J → ZMod 2) :
    Matrix.quditErrorGroup.toSymplecticFun isTraceDualBasis_binaryBasis (mkBinaryPauli a b) =
      (a, b) := by
  rw [Matrix.quditErrorGroup.toSymplecticFun_eq_iff]
  exact ⟨0, by simp [mkBinaryPauli]⟩

/-- When `Matrix.quditSymplecticTrace 2 a b = 0`, `mkBinaryPauli a b` has order at most `2`. -/
theorem mkBinaryPauli_mul_self {J : Type*} [Fintype J] [DecidableEq J]
    {a b : J → ZMod 2} (hab : Matrix.quditSymplecticTrace 2 a b = 0) :
    mkBinaryPauli a b * mkBinaryPauli a b = 1 := by
  apply Subtype.ext; apply Subtype.ext
  change Matrix.quditPauli binaryBasis binaryBasis a b *
      Matrix.quditPauli binaryBasis binaryBasis a b = 1
  rw [Matrix.quditPauli_mul isTraceDualBasis_binaryBasis, hab, WeylHeisenberg.rootOfUnity_zero,
    one_smul]
  have ha : a + a = 0 := funext fun j ↦ CharTwo.add_self_eq_zero (a j)
  have hb : b + b = 0 := funext fun j ↦ CharTwo.add_self_eq_zero (b j)
  rw [ha, hb, Matrix.quditPauli_zero_zero]

/-- Elements of the cyclic subgroup generated by an element `g` with `g * g = 1`. -/
theorem mem_closure_singleton_involution {G : Type*} [Group G] {g : G}
    (hg2 : g * g = 1) (x : G) :
    x ∈ Subgroup.closure ({g} : Set G) ↔ x = 1 ∨ x = g := by
  let H : Subgroup G :=
    { carrier := {y | y = 1 ∨ y = g}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | ha) (rfl | hb)
        · exact Or.inl (one_mul 1)
        · exact Or.inr (by rw [hb, one_mul])
        · exact Or.inr (by rw [ha, mul_one])
        · exact Or.inl (by rw [ha, hb, hg2])
      inv_mem' := by
        rintro a (rfl | ha)
        · exact Or.inl inv_one
        · exact Or.inr (by rw [ha]; exact inv_eq_of_mul_eq_one_right hg2) }
  have hle : Subgroup.closure ({g} : Set G) ≤ H := by
    rw [Subgroup.closure_le]
    intro y hy
    exact Or.inr (Set.mem_singleton_iff.mp hy)
  refine ⟨fun hx ↦ hle hx, ?_⟩
  rintro (rfl | ha)
  · exact (Subgroup.closure _).one_mem
  · rw [ha]; exact Subgroup.subset_closure (Set.mem_singleton g)

/-- Order of the cyclic subgroup generated by a nontrivial involution `g`. -/
theorem natCard_closure_singleton_involution {G : Type*} [Group G] {g : G}
    (hg2 : g * g = 1) (hg1 : g ≠ 1) :
    Nat.card (Subgroup.closure ({g} : Set G)) = 2 := by
  classical
  have e : Bool ≃ Subgroup.closure ({g} : Set G) :=
    { toFun := fun b ↦ if b then ⟨g, Subgroup.subset_closure (Set.mem_singleton g)⟩ else 1
      invFun := fun x ↦ decide (x.1 = g)
      left_inv := fun b ↦ by cases b <;> simp [hg1.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases (mem_closure_singleton_involution hg2 x).mp hx with rfl | hxg
        · have hdec : decide ((1 : G) = g) = false := decide_eq_false hg1.symm
          dsimp only
          rw [hdec]
          rfl
        · subst hxg; simp }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Coordinate equivalence identifying `J → ZMod 2` with `J → Unit → ZMod 2`. -/
@[expose, nolint defsWithUnderscore]
def binaryCoordEquiv (J : Type*) : (J → ZMod 2) ≃ (J → Unit → ZMod 2) where
  toFun x j _ := x j
  invFun y j := y j ()
  left_inv _ := rfl
  right_inv y := by ext j u; cases u; rfl

/-- Forward evaluation of `binaryCoordEquiv`. -/
@[simp]
theorem binaryCoordEquiv_apply {J : Type*} (x : J → ZMod 2) (j : J) (u : Unit) :
    binaryCoordEquiv J x j u = x j := rfl

/-- Inverse evaluation of `binaryCoordEquiv`. -/
@[simp]
theorem binaryCoordEquiv_symm_apply {J : Type*} (y : J → Unit → ZMod 2) (j : J) :
    (binaryCoordEquiv J).symm y j = y j () := rfl

/-- Compatibility between `binaryCoordEquiv` and `binaryBasis.repr`. -/
theorem binaryCoordEquiv_apply_eq_repr {J : Type*} (x : J → ZMod 2) :
    binaryCoordEquiv J x = fun j ↦ (binaryBasis.repr (x j) : Unit → ZMod 2) := by
  ext j u; cases u; simp [binaryCoordEquiv, binaryBasis]

private lemma binaryPauli_zero_right_fixes_const_one {J : Type*} [Fintype J] [DecidableEq J]
    (a : J → ZMod 2) :
    (Matrix.quditPauli binaryBasis binaryBasis a 0).toEuclideanLin
        (WithLp.toLp 2 (fun _ : J → Unit → ZMod 2 ↦ (1 : ℂ))) =
      WithLp.toLp 2 (fun _ : J → Unit → ZMod 2 ↦ (1 : ℂ)) := by
  change WithLp.toLp 2 (Matrix.quditPauli binaryBasis binaryBasis a 0 *ᵥ
      fun _ : J → Unit → ZMod 2 ↦ (1 : ℂ)) =
    WithLp.toLp 2 (fun _ : J → Unit → ZMod 2 ↦ (1 : ℂ))
  congr 1; ext y
  change (∑ x' : J → Unit → ZMod 2,
      Matrix.quditPauli binaryBasis binaryBasis a 0 y x' * (1 : ℂ)) = 1
  rw [← Equiv.sum_comp (binaryCoordEquiv J)
    (fun x' ↦ Matrix.quditPauli binaryBasis binaryBasis a 0 y x' * (1 : ℂ))]
  have hrep : ∀ x : J → ZMod 2,
      Matrix.quditPauli binaryBasis binaryBasis a 0 y (binaryCoordEquiv J x) =
        if (binaryCoordEquiv J).symm y = x + a then 1 else 0 := fun x ↦ by
    conv_lhs => rw [← (binaryCoordEquiv J).apply_symm_apply y]
    rw [binaryCoordEquiv_apply_eq_repr, binaryCoordEquiv_apply_eq_repr,
      Matrix.quditPauli_repr_apply isTraceDualBasis_binaryBasis]
    simp
  simp only [mul_one, hrep]
  rw [Finset.sum_eq_single ((binaryCoordEquiv J).symm y - a)]
  · simp
  · intro x _ hx
    split_ifs with h
    · exact (hx (eq_sub_of_add_eq h.symm)).elim
    · rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma binaryPauli_zero_left_fixes_basis_zero {J : Type*} [Fintype J] [DecidableEq J]
    (b : J → ZMod 2) :
    (Matrix.quditPauli binaryBasis binaryBasis 0 b).toEuclideanLin
        (WithLp.toLp 2 (fun z : J → Unit → ZMod 2 ↦ if z = 0 then (1 : ℂ) else 0)) =
      WithLp.toLp 2 (fun z : J → Unit → ZMod 2 ↦ if z = 0 then (1 : ℂ) else 0) := by
  change WithLp.toLp 2 (Matrix.quditPauli binaryBasis binaryBasis 0 b *ᵥ
      fun z : J → Unit → ZMod 2 ↦ if z = 0 then (1 : ℂ) else 0) =
    WithLp.toLp 2 (fun z : J → Unit → ZMod 2 ↦ if z = 0 then (1 : ℂ) else 0)
  congr 1; ext y
  change (∑ x' : J → Unit → ZMod 2,
      Matrix.quditPauli binaryBasis binaryBasis 0 b y x' *
        (if x' = 0 then (1 : ℂ) else 0)) =
    if y = 0 then (1 : ℂ) else 0
  rw [← Equiv.sum_comp (binaryCoordEquiv J) (fun x' ↦
    Matrix.quditPauli binaryBasis binaryBasis 0 b y x' * (if x' = 0 then (1 : ℂ) else 0))]
  have hrep : ∀ x : J → ZMod 2,
      Matrix.quditPauli binaryBasis binaryBasis 0 b y (binaryCoordEquiv J x) =
        if (binaryCoordEquiv J).symm y = x then
          WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace 2 b x) else 0 := fun x ↦ by
    conv_lhs => rw [← (binaryCoordEquiv J).apply_symm_apply y]
    rw [binaryCoordEquiv_apply_eq_repr, binaryCoordEquiv_apply_eq_repr,
      Matrix.quditPauli_repr_apply isTraceDualBasis_binaryBasis]
    simp
  simp only [hrep]
  rw [Finset.sum_eq_single (0 : J → ZMod 2)]
  · have h0 : binaryCoordEquiv J (0 : J → ZMod 2) = 0 := rfl
    rw [h0]
    simp only [↓reduceIte, mul_one]
    by_cases hy : y = 0
    · subst hy
      have hsym0 : (binaryCoordEquiv J).symm (0 : J → Unit → ZMod 2) = 0 := rfl
      simp [hsym0]
    · have hne : (binaryCoordEquiv J).symm y ≠ 0 := fun h ↦ hy (by
        calc y = binaryCoordEquiv J ((binaryCoordEquiv J).symm y) :=
              ((binaryCoordEquiv J).apply_symm_apply y).symm
          _ = binaryCoordEquiv J 0 := by rw [h]
          _ = 0 := rfl)
      simp [hy, hne]
  · intro x _ hx
    have hne : binaryCoordEquiv J x ≠ (0 : J → Unit → ZMod 2) := fun h ↦ hx (by
      calc x = (binaryCoordEquiv J).symm (binaryCoordEquiv J x) :=
            ((binaryCoordEquiv J).symm_apply_apply x).symm
        _ = (binaryCoordEquiv J).symm 0 := by rw [h]
        _ = 0 := rfl)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Stabilizer code of a single nonzero `X`-type binary Pauli operator `mkBinaryPauli a 0` is
nonzero and has complex dimension `2 ^ (Fintype.card J - 1)`. -/
theorem stabilizerSubmodule_closure_binaryPauli_zero_right
    {J : Type*} [Fintype J] [DecidableEq J] {a : J → ZMod 2} (ha : a ≠ 0) :
    QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis
          (Subgroup.closure {mkBinaryPauli a 0}) ≠ ⊥ ∧
      Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis
        (Subgroup.closure {mkBinaryPauli a 0})) = 2 ^ (Fintype.card J - 1) := by
  let g := mkBinaryPauli a 0
  let S := Subgroup.closure ({g} : Set (Matrix.quditErrorGroup binaryBasis binaryBasis J))
  have hg2 : g * g = 1 := mkBinaryPauli_mul_self (by simp)
  have hg1 : g ≠ 1 := fun h ↦ by
    have hs := congrArg (Matrix.quditErrorGroup.toSymplecticFun isTraceDualBasis_binaryBasis) h
    rw [toSymplecticFun_mkBinaryPauli, Matrix.quditErrorGroup.toSymplecticFun_one] at hs
    exact ha (congrArg Prod.fst hs)
  let ψ : EuclideanSpace ℂ (J → Unit → ZMod 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  have hψ_mem : ψ ∈ QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S := by
    rw [QuantumInformation.mem_stabilizerSubmodule_iff]
    intro x hx
    rcases (mem_closure_singleton_involution hg2 x).mp hx with rfl | rfl
    · simp [ψ]
    · exact binaryPauli_zero_right_fixes_const_one a
  have hψ_ne : ψ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (J → Unit → ZMod 2) ↦ v (fun _ _ ↦ 0)) h
    simp [ψ] at h0
  have hS_ne : QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨ψ, hψ_mem, hψ_ne⟩
  have hmul := QuantumInformation.finrank_stabilizerSubmodule_mul_natCard_eq hS_ne
  rw [natCard_closure_singleton_involution hg2 hg1, ZMod.card 2] at hmul
  have hex : ∃ j : J, a j ≠ 0 := Function.ne_iff.mp ha
  have hJ_pos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨hex.choose⟩
  have hpow : 2 ^ Fintype.card J = 2 ^ (Fintype.card J - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hJ_pos]
  refine ⟨hS_ne, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (hmul.trans hpow)⟩

/-- Stabilizer code of a single nonzero `Z`-type binary Pauli operator `mkBinaryPauli 0 b` is
nonzero and has complex dimension `2 ^ (Fintype.card J - 1)`. -/
theorem stabilizerSubmodule_closure_binaryPauli_zero_left
    {J : Type*} [Fintype J] [DecidableEq J] {b : J → ZMod 2} (hb : b ≠ 0) :
    QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis
          (Subgroup.closure {mkBinaryPauli 0 b}) ≠ ⊥ ∧
      Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis
        (Subgroup.closure {mkBinaryPauli 0 b})) = 2 ^ (Fintype.card J - 1) := by
  let g := mkBinaryPauli 0 b
  let S := Subgroup.closure ({g} : Set (Matrix.quditErrorGroup binaryBasis binaryBasis J))
  have hg2 : g * g = 1 := mkBinaryPauli_mul_self (by simp)
  have hg1 : g ≠ 1 := fun h ↦ by
    have hs := congrArg (Matrix.quditErrorGroup.toSymplecticFun isTraceDualBasis_binaryBasis) h
    rw [toSymplecticFun_mkBinaryPauli, Matrix.quditErrorGroup.toSymplecticFun_one] at hs
    exact hb (congrArg Prod.snd hs)
  let ψ : EuclideanSpace ℂ (J → Unit → ZMod 2) :=
    WithLp.toLp 2 (fun z : J → Unit → ZMod 2 ↦ if z = 0 then (1 : ℂ) else 0)
  have hψ_mem : ψ ∈ QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S := by
    rw [QuantumInformation.mem_stabilizerSubmodule_iff]
    intro x hx
    rcases (mem_closure_singleton_involution hg2 x).mp hx with rfl | rfl
    · simp [ψ]
    · exact binaryPauli_zero_left_fixes_basis_zero b
  have hψ_ne : ψ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (J → Unit → ZMod 2) ↦ v 0) h
    simp [ψ] at h0
  have hS_ne : QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨ψ, hψ_mem, hψ_ne⟩
  have hmul := QuantumInformation.finrank_stabilizerSubmodule_mul_natCard_eq hS_ne
  rw [natCard_closure_singleton_involution hg2 hg1, ZMod.card 2] at hmul
  have hex : ∃ j : J, b j ≠ 0 := Function.ne_iff.mp hb
  have hJ_pos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨hex.choose⟩
  have hpow : 2 ^ Fintype.card J = 2 ^ (Fintype.card J - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hJ_pos]
  refine ⟨hS_ne, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (hmul.trans hpow)⟩

/-- Elements of the symplectic code of a cyclic subgroup generated by `mkBinaryPauli a b` with
`Matrix.quditSymplecticTrace 2 a b = 0`. -/
theorem mem_symplecticCode_closure_singleton {J : Type*} [Fintype J] [DecidableEq J]
    {a b : J → ZMod 2} (hab : Matrix.quditSymplecticTrace 2 a b = 0)
    (w : (J → ZMod 2) × (J → ZMod 2)) :
    w ∈ Matrix.symplecticCode isTraceDualBasis_binaryBasis
        (Subgroup.closure {mkBinaryPauli a b}) ↔
      w = 0 ∨ w = (a, b) := by
  rw [Matrix.mem_symplecticCode_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_closure_singleton_involution (mkBinaryPauli_mul_self hab) x).mp hx with rfl | rfl
    · exact Or.inl (Matrix.quditErrorGroup.toSymplecticFun_one _)
    · exact Or.inr (toSymplecticFun_mkBinaryPauli a b)
  · rintro (rfl | rfl)
    · exact ⟨1, (Subgroup.closure _).one_mem, Matrix.quditErrorGroup.toSymplecticFun_one _⟩
    · exact ⟨mkBinaryPauli a b, Subgroup.subset_closure (Set.mem_singleton _),
        toSymplecticFun_mkBinaryPauli a b⟩

private lemma symplecticPosetWeight_fin2_chain_eq_two
    {w : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)} (h1 : w.1 1 ≠ 0 ∨ w.2 1 ≠ 0) :
    QuantumInformation.symplecticPosetWeight (inferInstance : PartialOrder (Fin 2)) w = 2 := by
  let P : PartialOrder (Fin 2) := inferInstance
  let _ : Preorder (Fin 2) := P.toPreorder
  rw [QuantumInformation.symplecticPosetWeight_def]
  have huniv : (_root_.lowerClosure (Function.support w.1 ∪ Function.support w.2) : Set (Fin 2)) =
      Set.univ := by
    ext i
    simp only [Set.mem_univ, iff_true, SetLike.mem_coe, mem_lowerClosure, Set.mem_union,
      Function.mem_support]
    refine ⟨1, h1, ?_⟩
    fin_cases i <;> decide
  change Nat.card (_root_.lowerClosure (Function.support w.1 ∪ Function.support w.2) :
    Set (Fin 2)) = 2
  rw [huniv]
  simp

private lemma symplecticPosetWeight_fin2_chain_eq_one
    {w : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)} (h0 : w.1 0 ≠ 0 ∨ w.2 0 ≠ 0)
    (h1a : w.1 1 = 0) (h1b : w.2 1 = 0) :
    QuantumInformation.symplecticPosetWeight (inferInstance : PartialOrder (Fin 2)) w = 1 := by
  let P : PartialOrder (Fin 2) := inferInstance
  let _ : Preorder (Fin 2) := P.toPreorder
  rw [QuantumInformation.symplecticPosetWeight_def]
  have hsing : (_root_.lowerClosure (Function.support w.1 ∪ Function.support w.2) : Set (Fin 2)) =
      {0} := by
    ext i
    simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_union, Function.mem_support,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, hij⟩
      fin_cases j
      · exact Fin.le_zero_iff.mp hij
      · exfalso; rcases hj with h | h <;> simp_all
    · rintro rfl; exact ⟨0, h0, le_rfl⟩
  change Nat.card (_root_.lowerClosure (Function.support w.1 ∪ Function.support w.2) :
    Set (Fin 2)) = 1
  rw [hsing]
  simp

end BinaryPauliHelpers

section Counterexamples

/-- **Counterexamples to un-repaired purity equivalence and un-conditioned Singleton bound**:
on `Fin 2` over `ZMod 2` (`p = 2`):
1. Under the chain order `0 < 1`, `S₁ = ⟨X ⊗ I⟩` has `K = 2 > 1` and `d_P(Q₁) = 2`; `D₁` satisfies
   `d_P(D₁) = 1 ≤ 1 = d_P(D₁^{⊥_a})`, while `Q₁` is not `P`-pure (`opPosetWeight(X ⊗ I) = 1 < 2`),
   `symplecticPosetMinDist P (C₁^{⊥_s} \ C₁) = 1 ≠ 2`, and
   `(2 : ℝ) > (2 : ℝ) ^ ((2 : ℤ) - 2 * 2 + 2)`, violating the un-conditioned Singleton bound.
2. Under the discrete order, `S₂ = ⟨X ⊗ X⟩` has `K = 2 > 1` and `d_P(Q₂) = 1`; `Q₂` is `P`-pure
   (`1 ≤ 2`), while `d_P(D₂) = 2 > 1 = d_P(D₂^{⊥_a})`. -/
theorem remark_pure_and_intro_T1_counterexample
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] (hEF : Module.finrank (ZMod 2) E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap (ZMod 2) E)) :
    let P_chain : PartialOrder (Fin 2) := inferInstance
    let P_disc : PartialOrder (Fin 2) := PosetCode.discreteOrder (Fin 2)
    let ψ := QuantumInformation.symplecticToQuadraticEquiv (ZMod 2) E hEF hγ (Fin 2)
    let S₁ : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 2)) :=
      Subgroup.closure {mkBinaryPauli (![1, 0] : Fin 2 → ZMod 2) 0}
    let D₁_add := (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).map
      ψ.toAddEquiv.toAddMonoidHom
    let D₁_dual := AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D₁_add
    let S₂ : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 2)) :=
      Subgroup.closure {mkBinaryPauli (![1, 1] : Fin 2 → ZMod 2) 0}
    let D₂_add := (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₂).map
      ψ.toAddEquiv.toAddMonoidHom
    let D₂_dual := AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D₂_add
    Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₁) = 2 ∧
      quantumPosetMinDist isTraceDualBasis_binaryBasis P_chain
        (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₁) = 2 ∧
      PosetCode.posetMinDist P_chain (D₁_add : Set (Fin 2 → E)) = 1 ∧
      PosetCode.posetMinDist P_chain (D₁_dual : Set (Fin 2 → E)) = 1 ∧
      ¬ IsPosetPure isTraceDualBasis_binaryBasis P_chain S₁ ∧
      QuantumInformation.symplecticPosetMinDist P_chain
        (((Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).symplecticDual 2 :
            Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) \
          (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁ :
            Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)))) = 1 ∧
      (2 : ℝ) > (2 : ℝ) ^ ((2 : ℤ) - 2 * 2 + 2) ∧
      Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₂) = 2 ∧
      quantumPosetMinDist isTraceDualBasis_binaryBasis P_disc
        (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₂) = 1 ∧
      IsPosetPure isTraceDualBasis_binaryBasis P_disc S₂ ∧
      PosetCode.posetMinDist P_disc (D₂_add : Set (Fin 2 → E)) = 2 ∧
      PosetCode.posetMinDist P_disc (D₂_dual : Set (Fin 2 → E)) = 1 ∧
      ¬ (PosetCode.posetMinDist P_disc (D₂_add : Set (Fin 2 → E)) ≤
          PosetCode.posetMinDist P_disc (D₂_dual : Set (Fin 2 → E))) := by
  intro P_chain P_disc ψ S₁ D₁_add D₁_dual S₂ D₂_add D₂_dual
  have ha₁ : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; revert h0; decide
  have ha₂ : (![1, 1] : Fin 2 → ZMod 2) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; revert h0; decide
  obtain ⟨hS₁_ne, hK₁⟩ := stabilizerSubmodule_closure_binaryPauli_zero_right ha₁
  obtain ⟨hS₂_ne, hK₂⟩ := stabilizerSubmodule_closure_binaryPauli_zero_right ha₂
  have hK₁_eq : Module.finrank ℂ
      (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₁) = 2 := by
    simpa [S₁] using hK₁
  have hK₂_eq : Module.finrank ℂ
      (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₂) = 2 := by
    simpa [S₂] using hK₂
  have hK₁_gt : 1 < Module.finrank ℂ
      (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₁) := by omega
  have hK₂_gt : 1 < Module.finrank ℂ
      (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₂) := by omega
  have hsdiff₁ : ∀ w : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
      w ∈ ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).symplecticDual 2 :
          Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) \
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁ :
          Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) →
      QuantumInformation.symplecticPosetWeight P_chain w = 2 := by
    rintro ⟨a, b⟩ ⟨hwD, hwC⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_symplecticDual_iff] at hwD
    have horth := hwD (![1, 0], 0)
      ((mem_symplecticCode_closure_singleton (by simp) _).mpr (Or.inr rfl))
    have hb0 : b 0 = 0 := by
      simp only [Matrix.traceSymplecticForm_def, Matrix.quditSymplecticTrace_def,
        Fin.sum_univ_two] at horth
      simpa using horth
    have h1 : a 1 ≠ 0 ∨ b 1 ≠ 0 := by
      by_contra! hzero
      apply hwC
      rw [SetLike.mem_coe, mem_symplecticCode_closure_singleton (by simp)]
      rcases eq_or_ne (a 0) 0 with ha0 | ha0
      · left; ext i <;> fin_cases i <;> simp [ha0, hb0, hzero.1, hzero.2]
      · right
        have ha01 : a 0 = 1 :=
          match h0 : a 0 with
          | ⟨0, _⟩ => (ha0 h0).elim
          | ⟨1, _⟩ => rfl
        ext i <;> fin_cases i <;> simp [ha01, hb0, hzero.1, hzero.2]
    exact symplecticPosetWeight_fin2_chain_eq_two h1
  have hw₀₁ : ((![0, 1], 0) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) ∈
      ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).symplecticDual 2 :
          Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) \
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁ :
          Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) := by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, AddSubgroup.mem_symplecticDual_iff]
      intro u hu
      rcases (mem_symplecticCode_closure_singleton (by simp) u).mp hu with rfl | rfl
      · simp
      · simp [Matrix.traceSymplecticForm_def, Matrix.quditSymplecticTrace_def]
    · rw [SetLike.mem_coe, mem_symplecticCode_closure_singleton (by simp)]
      rintro (h | h) <;> have h1 := congrArg (fun p ↦ p.1 1) h <;> revert h1 <;> decide
  have hdQ₁ : quantumPosetMinDist isTraceDualBasis_binaryBasis P_chain
      (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₁) = 2 := by
    apply quantumPosetMinDist_eq_of_hasQuantumPosetMinDist
    rw [hasQuantumPosetMinDist_transfer isTraceDualBasis_binaryBasis hS₁_ne]
    exact ⟨fun w hw ↦ (hsdiff₁ w hw).ge, (![0, 1], 0), hw₀₁,
      symplecticPosetWeight_fin2_chain_eq_two (Or.inl one_ne_zero)⟩
  have hdC₁ : QuantumInformation.symplecticPosetMinDist P_chain
      (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁ :
        Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) = 1 := by
    apply le_antisymm
    · calc QuantumInformation.symplecticPosetMinDist P_chain
            (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁ :
              Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)))
          ≤ QuantumInformation.symplecticPosetDist P_chain (![1, 0], 0) 0 :=
            QuantumInformation.symplecticPosetMinDist_le P_chain
              ((mem_symplecticCode_closure_singleton (by simp) _).mpr (Or.inr rfl))
              (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).zero_mem
              (fun h ↦ ha₁ (congrArg Prod.fst h))
        _ = QuantumInformation.symplecticPosetWeight P_chain (![1, 0], 0) :=
            QuantumInformation.symplecticPosetDist_zero_right P_chain _
        _ = 1 := symplecticPosetWeight_fin2_chain_eq_one (Or.inl one_ne_zero) rfl rfl
    · exact QuantumInformation.symplecticPosetMinDist_pos_of_nonempty P_chain
        ⟨0, (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).zero_mem⟩
  have hdD₁_add : PosetCode.posetMinDist P_chain (D₁_add : Set (Fin 2 → E)) = 1 := by
    rw [posetMinDist_map_symplecticToQuadraticEquiv, hdC₁]
  have hdD₁_dual : PosetCode.posetMinDist P_chain (D₁_dual : Set (Fin 2 → E)) = 1 := by
    apply le_antisymm
    · exact (posetMinDist_dual_le_posetMinDist_add isTraceDualBasis_binaryBasis hEF hγ hS₁_ne
        P_chain).trans hdD₁_add.le
    · exact PosetCode.posetMinDist_pos_of_nonempty P_chain ⟨0, D₁_dual.zero_mem⟩
  have hnot_pure₁ : ¬ IsPosetPure isTraceDualBasis_binaryBasis P_chain S₁ := by
    rw [isPosetPure_iff_quantumPosetMinDist_le_symplectic isTraceDualBasis_binaryBasis S₁,
      hdQ₁, hdC₁]
    decide
  have hsdiff_dist₁ : QuantumInformation.symplecticPosetMinDist P_chain
      (((Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).symplecticDual 2 :
          Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) \
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁ :
          Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)))) = 1 := by
    have hCD := stabilizer_transfer_self_orthogonal isTraceDualBasis_binaryBasis hS₁_ne
    have hquot : 2 < Nat.card
        ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).symplecticDual 2 ⧸
          (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).addSubgroupOf
            ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S₁).symplecticDual 2)) := by
      rw [natCard_quotient_symplecticDual_eq isTraceDualBasis_binaryBasis hS₁_ne, hK₁_eq]; decide
    rw [QuantumInformation.symplecticPosetMinDist_sdiff_eq_of_two_lt_natCard_quotient
        P_chain hCD hquot,
      ← posetMinDist_traceAlternatingDual_map_eq (E := E) hEF hγ P_chain, hdD₁_dual]
  have hw₀₂ : ((![1, 0], 0) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) ∈
      ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S₂).symplecticDual 2 :
          Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) \
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₂ :
          Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) := by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, AddSubgroup.mem_symplecticDual_iff]
      intro u hu
      rcases (mem_symplecticCode_closure_singleton (by simp) u).mp hu with rfl | rfl
      · simp
      · simp [Matrix.traceSymplecticForm_def, Matrix.quditSymplecticTrace_def]
    · rw [SetLike.mem_coe, mem_symplecticCode_closure_singleton (by simp)]
      rintro (h | h) <;> have h1 := congrArg (fun p ↦ p.1 0) h <;>
        have h2 := congrArg (fun p ↦ p.1 1) h <;> revert h1 h2 <;> decide
  have hwt_disc : ∀ w : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
      QuantumInformation.symplecticPosetWeight P_disc w =
        (Finset.univ.filter fun j : Fin 2 ↦ w.1 j ≠ 0 ∨ w.2 j ≠ 0).card := fun w ↦ by
    let _ : Preorder (Fin 2) := P_disc.toPreorder
    rw [QuantumInformation.symplecticPosetWeight_def]
    have heq : (_root_.lowerClosure (Function.support w.1 ∪ Function.support w.2) : Set (Fin 2)) =
        ↑(Finset.univ.filter fun j : Fin 2 ↦ w.1 j ≠ 0 ∨ w.2 j ≠ 0 : Finset (Fin 2)) := by
      ext j
      simp [SetLike.mem_coe, mem_lowerClosure, P_disc, PosetCode.discreteOrder_le_iff]
    change Nat.card (_root_.lowerClosure (Function.support w.1 ∪ Function.support w.2) :
      Set (Fin 2)) = _
    rw [heq]
    simp
  have hdQ₂ : quantumPosetMinDist isTraceDualBasis_binaryBasis P_disc
      (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S₂) = 1 := by
    apply quantumPosetMinDist_eq_of_hasQuantumPosetMinDist
    rw [hasQuantumPosetMinDist_transfer isTraceDualBasis_binaryBasis hS₂_ne]
    refine ⟨fun w hw ↦ ?_, (![1, 0], 0), hw₀₂, ?_⟩
    · have hw0 : w ≠ 0 := fun h ↦ hw.2 (h ▸ (Matrix.symplecticCode _ _).zero_mem)
      exact (QuantumInformation.symplecticPosetWeight_pos_iff P_disc w).mpr hw0
    · rw [hwt_disc]; decide
  have hdC₂ : QuantumInformation.symplecticPosetMinDist P_disc
      (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₂ :
        Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) = 2 := by
    apply le_antisymm
    · calc QuantumInformation.symplecticPosetMinDist P_disc
            (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₂ :
              Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)))
          ≤ QuantumInformation.symplecticPosetDist P_disc (![1, 1], 0) 0 :=
            QuantumInformation.symplecticPosetMinDist_le P_disc
              ((mem_symplecticCode_closure_singleton (by simp) _).mpr (Or.inr rfl))
              (Matrix.symplecticCode isTraceDualBasis_binaryBasis S₂).zero_mem
              (fun h ↦ ha₂ (congrArg Prod.fst h))
        _ = QuantumInformation.symplecticPosetWeight P_disc (![1, 1], 0) :=
            QuantumInformation.symplecticPosetDist_zero_right P_disc _
        _ = 2 := by rw [hwt_disc]; decide
    · rw [QuantumInformation.le_symplecticPosetMinDist_addSubgroup_iff P_disc (fun h ↦ by
        have hm := (mem_symplecticCode_closure_singleton (by simp) (![1, 1], 0)).mpr (Or.inr rfl)
        rw [h, AddSubgroup.mem_bot] at hm
        exact ha₂ (congrArg Prod.fst hm))]
      intro w hw hw0
      rcases (mem_symplecticCode_closure_singleton (by simp) w).mp hw with rfl | rfl
      · exact (hw0 rfl).elim
      · rw [hwt_disc]; decide
  have hpure₂ : IsPosetPure isTraceDualBasis_binaryBasis P_disc S₂ := by
    rw [isPosetPure_iff_quantumPosetMinDist_le_symplectic isTraceDualBasis_binaryBasis S₂,
      hdQ₂, hdC₂]
    decide
  have hdD₂_add : PosetCode.posetMinDist P_disc (D₂_add : Set (Fin 2 → E)) = 2 := by
    rw [posetMinDist_map_symplecticToQuadraticEquiv, hdC₂]
  have hdD₂_dual : PosetCode.posetMinDist P_disc (D₂_dual : Set (Fin 2 → E)) = 1 := by
    rw [← (isPosetPure_stabilizer_iff_eq_dual isTraceDualBasis_binaryBasis hEF hγ hK₂_gt
      P_disc).mp hpure₂, hdQ₂]
  refine ⟨hK₁_eq, hdQ₁, hdD₁_add, hdD₁_dual, hnot_pure₁, hsdiff_dist₁, by norm_num,
    hK₂_eq, hdQ₂, hpure₂, hdD₂_add, hdD₂_dual, ?_⟩
  omega

end Counterexamples

/-! ### 4. MDS Stabilizer Poset Code Characterizations -/

section MDSCharacterizations
variable {p : ℕ} [Fact p.Prime] {F E I J : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2)
  {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}

/-- **MDS stabilizer characterization via trace-alternating dual**: for a `P`-pure stabilizer
code with `1 < finrank ℂ Q(S)`, `Q(S)` is an MDS stabilizer `P`-code iff its trace-alternating
dual `D^{⊥_a}` is an MDS `P`-code in `J → E`. -/
theorem isMDSStabilizerPosetCode_iff_dual_isMDSPosetCode
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) (hpure : IsPosetPure hαβ P S) :
    IsMDSStabilizerPosetCode hαβ P S ↔
      PosetCode.IsMDSPosetCode J P E
        ((AddSubgroup.traceAlternatingDual p F E hEF hγ
          ((Matrix.symplecticCode hαβ S).map
            (QuantumInformation.symplecticToQuadraticEquiv
              F E hEF hγ J).toAddEquiv.toAddMonoidHom) :
          AddSubgroup (J → E)) : Set (J → E)) := by
  let _ := Fintype.ofFinite E
  have hS := stabilizerSubmodule_ne_bot_of_one_lt_finrank hK
  let Q := QuantumInformation.stabilizerSubmodule α β S
  let D_add : AddSubgroup (J → E) := (Matrix.symplecticCode hαβ S).map
    (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom
  let D_dual : AddSubgroup (J → E) := AddSubgroup.traceAlternatingDual p F E hEF hγ D_add
  let d := quantumPosetMinDist hαβ P Q
  have hd_eq : d = PosetCode.posetMinDist P (D_dual : Set (J → E)) :=
    (isPosetPure_stabilizer_iff_eq_dual hαβ hEF hγ hK P).mp hpure
  have hcard_dual : Nat.card (D_dual : Set (J → E)) =
      Module.finrank ℂ Q * (Fintype.card F) ^ (Fintype.card J) := by
    change Nat.card D_dual = Module.finrank ℂ Q * (Fintype.card F) ^ (Fintype.card J)
    rw [natCard_traceAlternatingDual_map_eq hEF hγ (Matrix.symplecticCode hαβ S),
      QuantumInformation.natCard_symplecticDual_eq hαβ hS]
  have hcard_E : Nat.card E = (Fintype.card F) ^ 2 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := E), hEF]
  rw [isMDSStabilizerPosetCode_def, PosetCode.isMDSPosetCode_iff_mul P (D_dual : Set (J → E))]
  have hne : (D_dual : Set (J → E)).Nonempty := ⟨0, D_dual.zero_mem⟩
  rw [← hd_eq, hcard_dual, hcard_E]
  change Module.finrank ℂ Q * (Fintype.card F) ^ (2 * d) =
      (Fintype.card F) ^ (Fintype.card J + 2) ↔
    (D_dual : Set (J → E)).Nonempty ∧
      (Module.finrank ℂ Q * (Fintype.card F) ^ (Fintype.card J)) * ((Fintype.card F) ^ 2) ^ d =
        ((Fintype.card F) ^ 2) ^ (Fintype.card J + 1)
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hpow1 : (Module.finrank ℂ Q * (Fintype.card F) ^ (Fintype.card J)) *
      ((Fintype.card F) ^ 2) ^ d =
      (Module.finrank ℂ Q * (Fintype.card F) ^ (2 * d)) *
        (Fintype.card F) ^ (Fintype.card J) := by
    rw [← pow_mul]; ring
  have hpow2 : ((Fintype.card F) ^ 2) ^ (Fintype.card J + 1) =
      (Fintype.card F) ^ (Fintype.card J + 2) * (Fintype.card F) ^ (Fintype.card J) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow1, hpow2]
  exact ⟨fun h ↦ ⟨hne, h ▸ rfl⟩,
    fun ⟨_, h⟩ ↦ Nat.eq_of_mul_eq_mul_right (pow_pos hq_pos (Fintype.card J)) h⟩

/-- **Primal MDS poset code sufficiency**: if `Q(S)` is a `P`-pure MDS stabilizer `P`-code with
`1 < finrank ℂ Q(S)` and `n - d_P(Q) + 2 ≤ d_P(D)`, then `D` is an MDS `P`-code in `J → E`. -/
theorem isMDSPosetCode_of_isMDSStabilizerPosetCode
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) (hpure : IsPosetPure hαβ P S)
    (hmds : IsMDSStabilizerPosetCode hαβ P S)
    (hd_le : (Fintype.card J : ℤ) -
        (quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) : ℤ) + 2 ≤
      PosetCode.posetMinDist P
        (((Matrix.symplecticCode hαβ S).map
          (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom :
          AddSubgroup (J → E)) : Set (J → E))) :
    PosetCode.IsMDSPosetCode J P E
      (((Matrix.symplecticCode hαβ S).map
        (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom :
        AddSubgroup (J → E)) : Set (J → E)) := by
  let _ := Fintype.ofFinite E
  have hS := stabilizerSubmodule_ne_bot_of_one_lt_finrank hK
  let Q := QuantumInformation.stabilizerSubmodule α β S
  let D_add : AddSubgroup (J → E) := (Matrix.symplecticCode hαβ S).map
    (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom
  let dQ : ℕ := quantumPosetMinDist hαβ P Q
  let dD : ℕ := PosetCode.posetMinDist P (D_add : Set (J → E))
  let q : ℕ := Fintype.card F
  let n : ℕ := Fintype.card J
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hq_pos : 0 < q := Fintype.card_pos
  obtain ⟨hdQ_le, _⟩ := quantum_poset_singleton_bound hαβ hK P hpure
  change 2 * dQ ≤ n + 1 at hdQ_le
  change (n : ℤ) - (dQ : ℤ) + 2 ≤ (dD : ℤ) at hd_le
  have hd_ge : n + 2 - dQ ≤ dD := by omega
  have hmds_eq : Module.finrank ℂ Q * q ^ (2 * dQ) = q ^ (n + 2) :=
    (isMDSStabilizerPosetCode_def hαβ P S).mp hmds
  have hfin : Module.finrank ℂ Q * Nat.card (D_add : Set (J → E)) = q ^ n := by
    change Module.finrank ℂ Q * Nat.card D_add = q ^ n
    rw [natCard_map_symplecticToQuadraticEquiv hEF hγ (Matrix.symplecticCode hαβ S),
      QuantumInformation.natCard_symplecticCode_eq hαβ hS]
    exact QuantumInformation.finrank_stabilizerSubmodule_mul_natCard_eq hS
  have hD_ne : (D_add : Set (J → E)).Nonempty := ⟨0, D_add.zero_mem⟩
  have hHKS := PosetCode.natCard_le_pow_add_one_sub_posetMinDist P hD_ne
  have hcard_E : Nat.card E = q ^ 2 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := E), hEF]
  rw [hcard_E] at hHKS
  change Nat.card (D_add : Set (J → E)) ≤ (q ^ 2) ^ (n + 1 - dD) at hHKS
  have hdD_le : dD ≤ n + 1 := PosetCode.posetMinDist_le_card_add_one P (D_add : Set (J → E))
  have hpow_le : q ^ (2 * dQ) ≤ q ^ (2 * (n + 2 - dD)) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hq_pos n)
    calc q ^ n * q ^ (2 * dQ)
        = (Module.finrank ℂ Q * Nat.card (D_add : Set (J → E))) * q ^ (2 * dQ) := by rw [hfin]
      _ = Nat.card (D_add : Set (J → E)) * (Module.finrank ℂ Q * q ^ (2 * dQ)) := by ring
      _ = Nat.card (D_add : Set (J → E)) * q ^ (n + 2) := by rw [hmds_eq]
      _ ≤ (q ^ 2) ^ (n + 1 - dD) * q ^ (n + 2) := Nat.mul_le_mul_right _ hHKS
      _ = q ^ (n + 2 * (n + 2 - dD)) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
      _ = q ^ n * q ^ (2 * (n + 2 - dD)) := pow_add q n _
  have hexp_le : 2 * dQ ≤ 2 * (n + 2 - dD) := (Nat.pow_le_pow_iff_right hq_gt).mp hpow_le
  have hdD_eq : dD = n + 2 - dQ := by omega
  have hsub_eq : n + 2 - dD = dQ := by omega
  rw [PosetCode.isMDSPosetCode_iff_mul P (D_add : Set (J → E)), hcard_E]
  refine ⟨hD_ne, ?_⟩
  change Nat.card (D_add : Set (J → E)) * (q ^ 2) ^ dD = (q ^ 2) ^ (n + 1)
  have hcancel_pos : 0 < Module.finrank ℂ Q * q ^ (2 * (n + 2 - dD)) := by
    rw [hsub_eq, hmds_eq]; exact pow_pos hq_pos (n + 2)
  apply Nat.eq_of_mul_eq_mul_right hcancel_pos
  calc (Nat.card (D_add : Set (J → E)) * (q ^ 2) ^ dD) *
        (Module.finrank ℂ Q * q ^ (2 * (n + 2 - dD)))
      = (Module.finrank ℂ Q * Nat.card (D_add : Set (J → E))) *
          q ^ (2 * dD + 2 * (n + 2 - dD)) := by
          rw [← pow_mul, pow_add]; ring
    _ = q ^ n * q ^ (2 * (n + 2)) := by
          rw [hfin]; congr 2; omega
    _ = q ^ (n + 2) * (q ^ 2) ^ (n + 1) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    _ = (q ^ 2) ^ (n + 1) * (Module.finrank ℂ Q * q ^ (2 * (n + 2 - dD))) := by
          rw [hsub_eq, hmds_eq, mul_comm]

/-- Parity equivalence between `log_{q^2} |D^{⊥_a}| ∈ ℤ` and `log_q K + n ∈ 2ℤ`. -/
theorem isMDSStabilizerPosetCode_logb_parity_iff
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hS : QuantumInformation.stabilizerSubmodule α β S ≠ ⊥) :
    (∃ m : ℤ,
        Real.logb ((Fintype.card F : ℝ) ^ 2)
          (Nat.card (AddSubgroup.traceAlternatingDual p F E hEF hγ
            ((Matrix.symplecticCode hαβ S).map
              (QuantumInformation.symplecticToQuadraticEquiv
                F E hEF hγ J).toAddEquiv.toAddMonoidHom))) =
          m) ↔
      (∃ m : ℤ,
        Real.logb (Fintype.card F)
            (Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S)) +
          Fintype.card J = 2 * m) := by
  let D_add : AddSubgroup (J → E) := (Matrix.symplecticCode hαβ S).map
    (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom
  let D_dual : AddSubgroup (J → E) := AddSubgroup.traceAlternatingDual p F E hEF hγ D_add
  have hcard : Nat.card D_dual =
      Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) *
        (Fintype.card F) ^ (Fintype.card J) := by
    rw [natCard_traceAlternatingDual_map_eq hEF hγ (Matrix.symplecticCode hαβ S),
      QuantumInformation.natCard_symplecticDual_eq hαβ hS]
  have hK_pos : (0 : ℝ) < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hS (Submodule.finrank_eq_zero.mp h0))
  have hq_gt : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < Fintype.card F := by linarith
  have hlog_ne : Real.log (Fintype.card F) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hq_pos hq_gt.ne'
  have hlog_eq : Real.logb ((Fintype.card F : ℝ) ^ 2) (Nat.card D_dual) =
      (Real.logb (Fintype.card F)
          (Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S)) +
        Fintype.card J) / 2 := by
    rw [hcard]
    push_cast
    change Real.log _ / Real.log _ = (Real.log _ / Real.log _ + Fintype.card J) / 2
    rw [Real.log_mul hK_pos.ne' (pow_ne_zero _ hq_pos.ne'), Real.log_pow, Real.log_pow]
    push_cast
    field_simp [hlog_ne]
  change (∃ m : ℤ, Real.logb ((Fintype.card F : ℝ) ^ 2) (Nat.card D_dual) = m) ↔ _
  rw [hlog_eq]
  refine exists_congr fun m ↦ ?_
  constructor <;> intro h <;> linarith

end MDSCharacterizations

section IdealPerfectChar
variable {p : ℕ} [Fact p.Prime] {F E I J : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Field E] [Fintype E] [Algebra F E] (hEF : Module.finrank F E = 2)
  {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}

/-- **Ideal-Perfect Characterization**: for a `P`-pure stabilizer code with `1 < finrank ℂ Q(S)`,
`Q(S)` is an MDS stabilizer `P`-code iff `log_{q^2} |D^{⊥_a}|` is an integer and `Q(S)` is
`L`-ideal-perfect for every lower order ideal `L` of cardinality `|J| - log_{q^2} |D^{⊥_a}|`. -/
theorem isMDSStabilizerPosetCode_iff_idealPerfect
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) (hpure : IsPosetPure hαβ P S) :
    let D_dual : AddSubgroup (J → E) := AddSubgroup.traceAlternatingDual p F E hEF hγ
      ((Matrix.symplecticCode hαβ S).map
        (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom)
    IsMDSStabilizerPosetCode hαβ P S ↔
      (∃ m : ℤ, Real.logb ((Fintype.card F : ℝ) ^ 2) (Nat.card D_dual) = m) ∧
        ∀ L : @LowerSet J P.toLE,
          (Nat.card L : ℝ) =
            Fintype.card J - Real.logb ((Fintype.card F : ℝ) ^ 2) (Nat.card D_dual) →
          IsIdealPerfectStabilizerPosetCode hαβ hEF hγ P L S := by
  intro D_dual
  have hcard_E : (Nat.card E : ℝ) = (Fintype.card F : ℝ) ^ 2 := by
    have h : Nat.card E = (Fintype.card F) ^ 2 := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := E), hEF]
    exact_mod_cast h
  rw [isMDSStabilizerPosetCode_iff_dual_isMDSPosetCode hEF hγ hαβ hK P hpure,
    PosetCode.isMDSPosetCode_addSubgroup_iff_logb P D_dual, hcard_E]
  simp only [isIdealPerfectStabilizerPosetCode_def]
  rfl

end IdealPerfectChar

section T5Counterexample

/-- **Counterexample to base-`q` ideal-perfect criterion**:
on `Fin 2` (`n = 2`) over `ZMod 2` (`q = 2`) with chain order `0 < 1`,
`S = ⟨Z ⊗ Z⟩` is `P`-pure with `K = 2 > 1`, `log_2 K = 1 ∈ ℤ`, and `2 - log_2 |D^{⊥_a}| = -1 < 0`
(making the base-`q` ideal condition vacuous), yet `Q(S)` is not an MDS stabilizer `P`-code
(`log_2 K + n = 3 ∉ 2ℤ`). -/
theorem intro_T5_log_q_counterexample
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] (hEF : Module.finrank (ZMod 2) E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap (ZMod 2) E)) :
    let P_chain : PartialOrder (Fin 2) := inferInstance
    let ψ := QuantumInformation.symplecticToQuadraticEquiv (ZMod 2) E hEF hγ (Fin 2)
    let S : Subgroup (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 2)) :=
      Subgroup.closure {mkBinaryPauli 0 (![1, 1] : Fin 2 → ZMod 2)}
    let D_add := (Matrix.symplecticCode isTraceDualBasis_binaryBasis S).map
      ψ.toAddEquiv.toAddMonoidHom
    let D_dual := AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ D_add
    Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 2 ∧
      IsPosetPure isTraceDualBasis_binaryBasis P_chain S ∧
      (∃ m : ℤ, Real.logb 2
        (Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S)) =
        m) ∧
      (Fintype.card (Fin 2) : ℝ) - Real.logb 2 (Nat.card D_dual) = -1 ∧
      ¬ IsMDSStabilizerPosetCode isTraceDualBasis_binaryBasis P_chain S := by
  intro P_chain ψ S D_add D_dual
  have hb : (![1, 1] : Fin 2 → ZMod 2) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; revert h0; decide
  obtain ⟨hS_ne, hK⟩ := stabilizerSubmodule_closure_binaryPauli_zero_left hb
  have hK_eq : Module.finrank ℂ
      (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 2 := by
    simpa [S] using hK
  have hw₀ : ((0, ![1, 0]) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) ∈
      ((Matrix.symplecticCode isTraceDualBasis_binaryBasis S).symplecticDual 2 :
          Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) \
        (Matrix.symplecticCode isTraceDualBasis_binaryBasis S :
          Set ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) := by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, AddSubgroup.mem_symplecticDual_iff]
      intro u hu
      rcases (mem_symplecticCode_closure_singleton (by simp) u).mp hu with rfl | rfl
      · simp
      · simp [Matrix.traceSymplecticForm_def, Matrix.quditSymplecticTrace_def]
    · rw [SetLike.mem_coe, mem_symplecticCode_closure_singleton (by simp)]
      rintro (h | h)
      · have h1 := congrArg (fun p ↦ p.2 0) h; revert h1; decide
      · have h1 := congrArg (fun p ↦ p.2 1) h; revert h1; decide
  have hdQ : quantumPosetMinDist isTraceDualBasis_binaryBasis P_chain
      (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S) = 1 := by
    apply quantumPosetMinDist_eq_of_hasQuantumPosetMinDist
    rw [hasQuantumPosetMinDist_transfer isTraceDualBasis_binaryBasis hS_ne]
    refine ⟨fun w hw ↦ ?_, (0, ![1, 0]), hw₀,
      symplecticPosetWeight_fin2_chain_eq_one (Or.inr one_ne_zero) rfl rfl⟩
    have hw0 : w ≠ 0 := fun h ↦ hw.2 (h ▸ (Matrix.symplecticCode _ _).zero_mem)
    exact (QuantumInformation.symplecticPosetWeight_pos_iff P_chain w).mpr hw0
  have hpure : IsPosetPure isTraceDualBasis_binaryBasis P_chain S := by
    rw [isPosetPure_iff]
    intro g _ hns
    rw [hdQ, opPosetWeight_eq_symplecticPosetWeight]
    exact (QuantumInformation.symplecticPosetWeight_pos_iff P_chain _).mpr
      ((isNonScalarError_quditErrorGroup_iff_toSymplecticFun_ne_zero
        isTraceDualBasis_binaryBasis g).mp hns)
  have hlogK : Real.logb 2
      (Module.finrank ℂ (QuantumInformation.stabilizerSubmodule binaryBasis binaryBasis S)) =
      (1 : ℤ) := by
    rw [hK_eq]; simp
  have hcard_dual : Nat.card D_dual = 8 := by
    rw [natCard_traceAlternatingDual_map_eq hEF hγ (Matrix.symplecticCode _ S),
      QuantumInformation.natCard_symplecticDual_eq isTraceDualBasis_binaryBasis hS_ne, hK_eq]
    simp
  have hlog_dual : (Fintype.card (Fin 2) : ℝ) - Real.logb 2 (Nat.card D_dual) = -1 := by
    rw [hcard_dual, Fintype.card_fin]
    have h8 : ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.logb_pow]
    norm_num
  have hnot_mds : ¬ IsMDSStabilizerPosetCode isTraceDualBasis_binaryBasis P_chain S := by
    rw [isMDSStabilizerPosetCode_def, hK_eq, hdQ, ZMod.card 2, Fintype.card_fin]
    decide
  exact ⟨hK_eq, hpure, ⟨1, hlogK⟩, hlog_dual, hnot_mds⟩

end T5Counterexample

end Papers.arxiv_2410_20993
