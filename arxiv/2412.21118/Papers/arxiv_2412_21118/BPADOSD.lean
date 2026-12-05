module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi
   Lai, "Efficient Approximate Degenerate Ordered Statistics Decoding for Quantum Codes via
   Reliable Subset Reduction", arXiv:2412.21118 (v4), https://arxiv.org/abs/2412.21118v4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.Stabilizer
public import PaperLib.InformationTheory.QuantumCode.SymplecticBinary
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2412_21118.ADOSD
public import Papers.arxiv_2412_21118.ApproximateDegenerate
public import Papers.arxiv_2412_21118.HRSR
public import Papers.arxiv_2412_21118.OSD
public import Papers.arxiv_2412_21118.ReliabilityBP

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Basic
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Basic

/-!
# End-to-End Pauli Bridge, Concrete OSD/ADOSD Pipelines, and Low-Error-Rate Scaling

This module connects the quaternary Pauli symbol carrier of quaternary belief propagation to the
unitary multi-qubit Pauli group, instantiates parameter-free $\mathrm{OSD}_4$-$w$,
$\mathrm{mOSD}_4$-$w$, $\mathrm{ADOSD}_4$, $\mathrm{BP}_4 + \mathrm{OSD}_4$-$w$, and
$\mathrm{BP}_4 + \mathrm{ADOSD}_4$ decoding pipelines, and establishes the $O(\varepsilon^{t+1})$
low-error-rate logical error scaling of Kung, Kuo, and Lai (`arXiv:2412.21118v4`) under standard
Lean axioms.

## Main declarations

* `pauliSymbolBoolX`, `pauliSymbolBoolZ`, `pauliVecToGroup`, `pauliToBinary_pauliVecToGroup`,
  `pauliVecToGroup_injective`, `pauliGroupWeight_pauliVecToGroup`, `commute_pauliVecToGroup_iff`:
  embedding of `Fin n → PauliSymbol` into `QuantumInformation.pauliQubitGroup n` intertwining
  `pauliVecToBinary`, Pauli weight, and symplectic commutation.
* `reliabilitySort`, `marginalSort`, `reducedReliabilitySort`, `osd4Decomposition`,
  `osd4Candidates`, `osd4Decode`, `osd4Decomposition_reliable_order`,
  `osd4Decode_valid_and_optimal`, `mem_osd4Candidates_of_full_order`,
  `osd4Decode_full_corrects_half_minDist`, `mosd4Decomposition`, `mosd4Candidates`, `mosd4Decode`,
  `mosd4Decomposition_reliable_order`, `mosd4Decode_valid_and_optimal`: concrete reliability-sorted
  and marginal-sorted order-$w$ OSD decoders and half-distance error correction.
* `adosd4ReducedDecomposition`, `adosd4ReducedDecomposition_reliable_order`, `adosd4Decode`,
  `adosd4Decode_valid_and_optimal`, `adosd4Decode_budget_le_of_succeeds`,
  `adosd4Decode_pruned_degenerate_to_any_order`, `IsBP4LogicalError`, `bp4Osd4Decode`,
  `bp4Adosd4Decode`, `bp4Osd4Decode_valid`, `bp4Adosd4Decode_valid`,
  `mem_highlyReliableSet_of_bp4Run_failure_iff`: parameter-free $\mathrm{ADOSD}_4$ and two-stage
  $\mathrm{BP}_4 + \mathrm{OSD}_4$-$w$ / $\mathrm{BP}_4 + \mathrm{ADOSD}_4$ pipelines with
  unconditional syndrome soundness and online trajectory characterization.
* `depolarizingLER`, `depolarizingLER_nonneg`, `depolarizingLER_le_card_mul_pow`,
  `depolarizingLER_isBigO_pow`, `depolarizingProb_le_depolarizingLER_of_not_isValidEstimate`,
  `depolarizingLER_pos_of_exists_not_isValidEstimate`, `fiveQubitCode_zeroDecoder_not_corrects_one`,
  `fiveQubitCode_zeroDecoder_depolarizingLER_ge`, `osd4Decode_full_depolarizingLER_le`,
  `osd4Decode_full_depolarizingLER_isBigO`: logical error rate under the independent depolarizing
  channel, invalid-syndrome LER lower bounds and `[[5, 1, 3]]` constant-zero decoder refutation,
  and $O(\varepsilon^{t+1})$ scaling for $t$-error-correcting decoders and full-order
  $0$-ADD $\mathrm{OSD}_4$.

## Source correspondence

Corresponds to `BPOSD_TIT_v4.4.tex` (`arXiv:2412.21118v4`):
*  (Section 2.1, L430–531): `pauliSymbolBoolX`, `pauliSymbolBoolZ`,
  `pauliVecToGroup`, `pauliToBinary_pauliVecToGroup`, `pauliGroupWeight_pauliVecToGroup`,
  `commute_pauliVecToGroup_iff`, and `IsBP4LogicalError`.
* , , , and
   (Section 3, L815–995): `reliabilitySort`, `marginalSort`,
  `osd4Decomposition`, `osd4Candidates`, `osd4Decode`, `mosd4Decomposition`, `mosd4Candidates`,
  and `mosd4Decode`.
*  and  (Sections 3.1 and 5, L843–878 and L1257–1293):
  `reducedReliabilitySort`, `adosd4ReducedDecomposition`, `adosd4Decode`, `bp4Osd4Decode`,
  `bp4Adosd4Decode`, `bp4Osd4Decode_valid`, `bp4Adosd4Decode_valid`, and
  `mem_highlyReliableSet_of_bp4Run_failure_iff`.
*  (Section 7, L1341–1348): `depolarizingLER`,
  `depolarizingLER_le_card_mul_pow`, `depolarizingLER_isBigO_pow`,
  `osd4Decode_full_depolarizingLER_le`, and `osd4Decode_full_depolarizingLER_isBigO`.
-/

public section

namespace Papers.arxiv_2412_21118

open Matrix

/-! ### Section 1: Pauli-Group Bridge -/

section PauliGroupBridge

/-- Boolean $X$-component indicator of a single-qubit Pauli symbol (`I, Z ↦ false`;
`X, Y ↦ true`). -/
def pauliSymbolBoolX : PauliSymbol → Bool
  | .I => false | .X => true | .Y => true | .Z => false

/-- Boolean $Z$-component indicator of a single-qubit Pauli symbol (`I, X ↦ false`;
`Y, Z ↦ true`). -/
def pauliSymbolBoolZ : PauliSymbol → Bool
  | .I => false | .X => false | .Y => true | .Z => true

@[simp] theorem pauliSymbolBoolX_I : pauliSymbolBoolX .I = false := by rfl
@[simp] theorem pauliSymbolBoolX_X : pauliSymbolBoolX .X = true := by rfl
@[simp] theorem pauliSymbolBoolX_Y : pauliSymbolBoolX .Y = true := by rfl
@[simp] theorem pauliSymbolBoolX_Z : pauliSymbolBoolX .Z = false := by rfl
@[simp] theorem pauliSymbolBoolZ_I : pauliSymbolBoolZ .I = false := by rfl
@[simp] theorem pauliSymbolBoolZ_X : pauliSymbolBoolZ .X = false := by rfl
@[simp] theorem pauliSymbolBoolZ_Y : pauliSymbolBoolZ .Y = true := by rfl
@[simp] theorem pauliSymbolBoolZ_Z : pauliSymbolBoolZ .Z = true := by rfl

private theorem boolToZMod2_pauliSymbolBoolX (p : PauliSymbol) :
    QuantumCode.boolToZMod2 (pauliSymbolBoolX p) = pauliSymbolX p := by
  cases p <;> simp [QuantumCode.boolToZMod2_def]

private theorem boolToZMod2_pauliSymbolBoolZ (p : PauliSymbol) :
    QuantumCode.boolToZMod2 (pauliSymbolBoolZ p) = pauliSymbolZ p := by
  cases p <;> simp [QuantumCode.boolToZMod2_def]

/-- Canonical phase-free lift of an $n$-qubit `PauliSymbol` vector into
`QuantumInformation.pauliQubitGroup n`. -/
noncomputable def pauliVecToGroup {n : ℕ} (h : Fin n → PauliSymbol) :
    ↥(QuantumInformation.pauliQubitGroup n) :=
  ⟨QuantumInformation.pauliNUnitary 0 (fun i ↦ pauliSymbolBoolX (h i))
      (fun i ↦ pauliSymbolBoolZ (h i)),
    QuantumInformation.pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩

/-- Definitional formula for `pauliVecToGroup`. -/
theorem pauliVecToGroup_def {n : ℕ} (h : Fin n → PauliSymbol) :
    pauliVecToGroup h =
      ⟨QuantumInformation.pauliNUnitary 0 (fun i ↦ pauliSymbolBoolX (h i))
          (fun i ↦ pauliSymbolBoolZ (h i)),
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by rfl

/-- Applying `QuantumCode.pauliToBinary` to `pauliVecToGroup h` recovers `pauliVecToBinary h`. -/
@[simp] theorem pauliToBinary_pauliVecToGroup {n : ℕ} (h : Fin n → PauliSymbol) :
    QuantumCode.pauliToBinary (pauliVecToGroup h) = pauliVecToBinary h := by
  rw [pauliVecToGroup_def, QuantumCode.pauliToBinary_pauliNUnitary, pauliVecToBinary_def]
  ext (i | i) <;> simp [boolToZMod2_pauliSymbolBoolX, boolToZMod2_pauliSymbolBoolZ]

/-- The phase-free lift `pauliVecToGroup` into `QuantumInformation.pauliQubitGroup n` is
injective. -/
theorem pauliVecToGroup_injective {n : ℕ} : Function.Injective (pauliVecToGroup (n := n)) :=
  fun _ _ heq ↦ pauliVecToBinary_injective
    (by simpa only [pauliToBinary_pauliVecToGroup] using congrArg QuantumCode.pauliToBinary heq)

/-- The group-level Pauli weight of `pauliVecToGroup h` agrees with `symplecticWeight` of
`pauliVecToBinary h`. -/
@[simp] theorem pauliGroupWeight_pauliVecToGroup {n : ℕ} (h : Fin n → PauliSymbol) :
    QuantumCode.pauliGroupWeight (pauliVecToGroup h) =
      QuantumCode.symplecticWeight (pauliVecToBinary h) := by
  rw [QuantumCode.pauliGroupWeight_def, pauliToBinary_pauliVecToGroup]

/-- Lifted Pauli-symbol vectors commute iff their binary symplectic inner product vanishes. -/
theorem commute_pauliVecToGroup_iff {n : ℕ} (h₁ h₂ : Fin n → PauliSymbol) :
    pauliVecToGroup h₁ * pauliVecToGroup h₂ = pauliVecToGroup h₂ * pauliVecToGroup h₁ ↔
      QuantumCode.symplecticInner (pauliVecToBinary h₁) (pauliVecToBinary h₂) = 0 := by
  rw [QuantumCode.commute_pauliQubitGroup_iff_symplecticInner_eq_zero,
    pauliToBinary_pauliVecToGroup, pauliToBinary_pauliVecToGroup]

end PauliGroupBridge

/-! ### Section 2: Concrete Parameter-Free OSD$_4$-$w$ and mOSD$_4$-$w$ Decoders -/

section ConcreteOSD4

/-- Ascending binary coordinate permutation sorting `ι ⊕ ι` by `MoreReliable η q`. -/
noncomputable def reliabilitySort {ι : Type*} [Fintype ι] (η : ι → ℤ) (q : ι → QuatBelief) :
    Fin (Fintype.card (ι ⊕ ι)) ≃ ι ⊕ ι :=
  (exists_reliability_sort η q).choose

/-- Definitional equation for `reliabilitySort`. -/
theorem reliabilitySort_def {ι : Type*} [Fintype ι] (η : ι → ℤ) (q : ι → QuatBelief) :
    reliabilitySort η q = (exists_reliability_sort η q).choose := by rfl

/-- `reliabilitySort η q` orders coordinates in ascending `MoreReliable η q` order. -/
theorem reliabilitySort_spec {ι : Type*} [Fintype ι] (η : ι → ℤ) (q : ι → QuatBelief)
    (a b : Fin (Fintype.card (ι ⊕ ι))) (hab : a ≤ b) :
    MoreReliable η q (reliabilitySort η q b) (reliabilitySort η q a) :=
  (exists_reliability_sort η q).choose_spec a b hab

/-- Ascending binary coordinate permutation sorting `ι ⊕ ι` by `MoreReliableMarginal q`. -/
noncomputable def marginalSort {ι : Type*} [Fintype ι] (q : ι → QuatBelief) :
    Fin (Fintype.card (ι ⊕ ι)) ≃ ι ⊕ ι :=
  (exists_marginal_sort q).choose

/-- Definitional equation for `marginalSort`. -/
theorem marginalSort_def {ι : Type*} [Fintype ι] (q : ι → QuatBelief) :
    marginalSort q = (exists_marginal_sort q).choose := by rfl

/-- `marginalSort q` orders coordinates in ascending `MoreReliableMarginal q` order. -/
theorem marginalSort_spec {ι : Type*} [Fintype ι] (q : ι → QuatBelief)
    (a b : Fin (Fintype.card (ι ⊕ ι))) (hab : a ≤ b) :
    MoreReliableMarginal q (marginalSort q b) (marginalSort q a) :=
  (exists_marginal_sort q).choose_spec a b hab

/-- Existence of an ascending `MoreReliable η q` sorting bijection on `HRSRRem Hset`. -/
theorem exists_reducedReliability_sort {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hset : Finset (ι ⊕ ι)) (η : ι → ℤ) (q : ι → QuatBelief) :
    ∃ π : Fin (Fintype.card (HRSRRem Hset)) ≃ HRSRRem Hset,
      ∀ a b : Fin (Fintype.card (HRSRRem Hset)), a ≤ b →
        MoreReliable η q (π b).1 (π a).1 := by
  let e : Fin (Fintype.card (HRSRRem Hset)) ≃ HRSRRem Hset := (Fintype.equivFin (HRSRRem Hset)).symm
  let key : Fin (Fintype.card (HRSRRem Hset)) → ℤ ×ₗ ℝ :=
    fun k ↦ toLex (η (coordQubit (e k).1), softReliability q (e k).1)
  let σ : Equiv.Perm (Fin (Fintype.card (HRSRRem Hset))) := Tuple.sort key
  refine ⟨σ.trans e, fun a b hab ↦ ?_⟩
  have hmono : key (σ a) ≤ key (σ b) := Tuple.monotone_sort key hab
  rw [Prod.Lex.le_iff] at hmono
  rw [moreReliable_iff]
  exact hmono.imp id (fun ⟨heq, hle⟩ ↦ ⟨heq.symm, hle⟩)

/-- Ascending reliability sorting bijection on the remaining coordinates `HRSRRem Hset`. -/
noncomputable def reducedReliabilitySort {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hset : Finset (ι ⊕ ι)) (η : ι → ℤ) (q : ι → QuatBelief) :
    Fin (Fintype.card (HRSRRem Hset)) ≃ HRSRRem Hset :=
  (exists_reducedReliability_sort Hset η q).choose

/-- Definitional equation for `reducedReliabilitySort`. -/
theorem reducedReliabilitySort_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hset : Finset (ι ⊕ ι)) (η : ι → ℤ) (q : ι → QuatBelief) :
    reducedReliabilitySort Hset η q = (exists_reducedReliability_sort Hset η q).choose := by rfl

/-- `reducedReliabilitySort Hset η q` orders `HRSRRem Hset` in ascending `MoreReliable η q`
order. -/
theorem reducedReliabilitySort_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hset : Finset (ι ⊕ ι)) (η : ι → ℤ) (q : ι → QuatBelief)
    (a b : Fin (Fintype.card (HRSRRem Hset))) (hab : a ≤ b) :
    MoreReliable η q (reducedReliabilitySort Hset η q b).1
      (reducedReliabilitySort Hset η q a).1 :=
  (exists_reducedReliability_sort Hset η q).choose_spec a b hab

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

/-- Concrete greedy OSD decomposition of `Q.syndromeMatrix` along `reliabilitySort η q`. -/
noncomputable def osd4Decomposition (Q : QuantumCode.StabilizerCode ι ρ)
    (η : ι → ℤ) (q : ι → QuatBelief) : OSDDecomposition Q.syndromeMatrix Q.syndromeMatrix.rank :=
  greedyOSDDecomposition Q.syndromeMatrix (reliabilitySort η q)

/-- Definitional equation for `osd4Decomposition`. -/
theorem osd4Decomposition_def (Q : QuantumCode.StabilizerCode ι ρ)
    (η : ι → ℤ) (q : ι → QuatBelief) :
    osd4Decomposition Q η q = greedyOSDDecomposition Q.syndromeMatrix (reliabilitySort η q) := by
  rfl

/-- Concrete order-`w` candidate set produced by $\mathrm{OSD}_4$-$w$. -/
noncomputable def osd4Candidates (Q : QuantumCode.StabilizerCode ι ρ) (s : ρ → ZMod 2)
    (η : ι → ℤ) (q : ι → QuatBelief) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    Finset (ι ⊕ ι → ZMod 2) :=
  (osd4Decomposition Q η q).osdCandidates s eTilde w

/-- Definitional equation for `osd4Candidates`. -/
theorem osd4Candidates_def (Q : QuantumCode.StabilizerCode ι ρ) (s : ρ → ZMod 2)
    (η : ι → ℤ) (q : ι → QuatBelief) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    osd4Candidates Q s η q eTilde w = (osd4Decomposition Q η q).osdCandidates s eTilde w := by rfl

/-- Concrete parameter-free $\mathrm{OSD}_4$-$w$ decoder using `deltaADDPick`. -/
noncomputable def osd4Decode (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (η : ι → ℤ) (q : ι → QuatBelief)
    (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) : ι ⊕ ι → ZMod 2 :=
  deltaADDPick Q δ prob (osd4Candidates Q s η q eTilde w)

/-- Definitional equation for `osd4Decode`. -/
theorem osd4Decode_def (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (η : ι → ℤ) (q : ι → QuatBelief)
    (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    osd4Decode Q δ prob s η q eTilde w =
      deltaADDPick Q δ prob (osd4Candidates Q s η q eTilde w) := by rfl

/-- The reliable columns of `osd4Decomposition Q η q` respect `MoreReliable η q`. -/
theorem osd4Decomposition_reliable_order (Q : QuantumCode.StabilizerCode ι ρ)
    (η : ι → ℤ) (q : ι → QuatBelief)
    {j₁ j₂ : Fin (Fintype.card (ι ⊕ ι) - Q.syndromeMatrix.rank)} (hj : j₁ ≤ j₂) :
    MoreReliable η q ((osd4Decomposition Q η q).colEquiv (Sum.inr j₂))
      ((osd4Decomposition Q η q).colEquiv (Sum.inr j₁)) :=
  greedyOSDDecomposition_reliable_order Q.syndromeMatrix (reliabilitySort η q)
    (reliabilitySort_spec η q) hj

/-- For every valid syndrome `s`, `osd4Decode` outputs a valid and `δ`-ADD optimal estimate. -/
theorem osd4Decode_valid_and_optimal (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) {s : ρ → ZMod 2} (hs : ∃ e0, Q.syndrome e0 = s)
    (η : ι → ℤ) (q : ι → QuatBelief) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    IsValidEstimate Q s (osd4Decode Q δ prob s η q eTilde w) ∧
      IsDeltaADDOptimal Q δ prob (osd4Candidates Q s η q eTilde w)
        (osd4Decode Q δ prob s η q eTilde w) := by
  have hne : (osd4Candidates Q s η q eTilde w).Nonempty :=
    ⟨_, (osd4Decomposition Q η q).osd0Output_mem_osdCandidates s eTilde w⟩
  refine ⟨?_, deltaADDPick_isOptimal Q δ prob hne⟩
  rw [isValidEstimate_iff, Q.syndrome_def]
  exact (osd4Decomposition Q η q).osdCandidates_valid
    (by simpa only [Q.syndrome_def] using hs) eTilde w (deltaADDPick_mem Q δ prob hne)

/-- When `|ι| + Q.logicalQubits ≤ w`, every solution of `Q.syndrome e = s` lies in
`osd4Candidates Q s η q eTilde w`. -/
theorem mem_osd4Candidates_of_full_order (Q : QuantumCode.StabilizerCode ι ρ)
    {s : ρ → ZMod 2} (η : ι → ℤ) (q : ι → QuatBelief) (eTilde : ι ⊕ ι → ZMod 2)
    {w : ℕ} (hw : Fintype.card ι + Q.logicalQubits ≤ w)
    {e : ι ⊕ ι → ZMod 2} (he : Q.syndrome e = s) :
    e ∈ osd4Candidates Q s η q eTilde w := by
  rw [osd4Candidates_def, (osd4Decomposition Q η q).mem_osdCandidates_iff]
  have he' : Q.syndromeMatrix *ᵥ e = s := by rwa [← Q.syndrome_def]
  obtain ⟨flip, hflip, -⟩ :=
    (osd4Decomposition Q η q).osdCandidate_surjective_solutions eTilde he'
  refine ⟨flip, ?_, hflip⟩
  calc
    hammingNorm flip ≤ Fintype.card (Fin (Fintype.card (ι ⊕ ι) - Q.syndromeMatrix.rank)) :=
      hammingNorm_le_card_fintype
    _ = Fintype.card (ι ⊕ ι) - Q.syndromeMatrix.rank := Fintype.card_fin _
    _ = Fintype.card ι + Q.logicalQubits :=
      card_reliable_eq_card_add_logicalQubits Q (osd4Decomposition Q η q)
    _ ≤ w := hw

/-- Full-order $0$-ADD $\mathrm{OSD}_4$-$w$ (`|ι| + Q.logicalQubits ≤ w`) for `0 < ε < 3 / 4`
corrects every Pauli error of weight at most `(Q.minDist - 1) / 2` up to stabilizer degeneracy. -/
theorem osd4Decode_full_corrects_half_minDist [Fintype κ]
    {Q : QuantumCode.StabilizerCode ι ρ} {L : Matrix κ (ι ⊕ ι) (ZMod 2)}
    (hk : 0 < Q.logicalQubits) (hL : Q.IsLogicalMatrix L) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 3 / 4)
    (η : ι → ℤ) (q : ι → QuatBelief) (eTilde : ι ⊕ ι → ZMod 2)
    {w : ℕ} (hw : Fintype.card ι + Q.logicalQubits ≤ w)
    {e : ι ⊕ ι → ZMod 2} (he : QuantumCode.symplecticWeight e ≤ (Q.minDist - 1) / 2) :
    Q.IsDegenerate e (osd4Decode Q 0 (depolarizingProb ε) (Q.syndrome e) η q eTilde w) ∧
      ¬ IsLogicalError Q L e
        (osd4Decode Q 0 (depolarizingProb ε) (Q.syndrome e) η q eTilde w) := by
  refine isDeltaADDOptimal_zero_corrects_half_minDist hL hk h0 h1 he
    (mem_osd4Candidates_of_full_order Q η q eTilde hw rfl) (fun c hc ↦ ?_)
    (osd4Decode_valid_and_optimal Q 0 (depolarizingProb ε) ⟨e, rfl⟩ η q eTilde w).2
  rw [isValidEstimate_iff, Q.syndrome_def]
  exact (osd4Decomposition Q η q).osdCandidates_valid ⟨e, by rw [← Q.syndrome_def]⟩ eTilde w hc

/-- Concrete greedy OSD decomposition of `Q.syndromeMatrix` along `marginalSort q`. -/
noncomputable def mosd4Decomposition (Q : QuantumCode.StabilizerCode ι ρ) (q : ι → QuatBelief) :
    OSDDecomposition Q.syndromeMatrix Q.syndromeMatrix.rank :=
  greedyOSDDecomposition Q.syndromeMatrix (marginalSort q)

/-- Definitional equation for `mosd4Decomposition`. -/
theorem mosd4Decomposition_def (Q : QuantumCode.StabilizerCode ι ρ) (q : ι → QuatBelief) :
    mosd4Decomposition Q q = greedyOSDDecomposition Q.syndromeMatrix (marginalSort q) := by rfl

/-- Concrete order-`w` candidate set produced by marginal $\mathrm{mOSD}_4$-$w$. -/
noncomputable def mosd4Candidates (Q : QuantumCode.StabilizerCode ι ρ) (s : ρ → ZMod 2)
    (q : ι → QuatBelief) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) : Finset (ι ⊕ ι → ZMod 2) :=
  (mosd4Decomposition Q q).osdCandidates s eTilde w

/-- Definitional equation for `mosd4Candidates`. -/
theorem mosd4Candidates_def (Q : QuantumCode.StabilizerCode ι ρ) (s : ρ → ZMod 2)
    (q : ι → QuatBelief) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    mosd4Candidates Q s q eTilde w = (mosd4Decomposition Q q).osdCandidates s eTilde w := by rfl

/-- Concrete parameter-free marginal $\mathrm{mOSD}_4$-$w$ decoder using `deltaADDPick`. -/
noncomputable def mosd4Decode (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (q : ι → QuatBelief)
    (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) : ι ⊕ ι → ZMod 2 :=
  deltaADDPick Q δ prob (mosd4Candidates Q s q eTilde w)

/-- Definitional equation for `mosd4Decode`. -/
theorem mosd4Decode_def (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (q : ι → QuatBelief)
    (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    mosd4Decode Q δ prob s q eTilde w =
      deltaADDPick Q δ prob (mosd4Candidates Q s q eTilde w) := by rfl

/-- The reliable columns of `mosd4Decomposition Q q` respect `MoreReliableMarginal q`. -/
theorem mosd4Decomposition_reliable_order (Q : QuantumCode.StabilizerCode ι ρ) (q : ι → QuatBelief)
    {j₁ j₂ : Fin (Fintype.card (ι ⊕ ι) - Q.syndromeMatrix.rank)} (hj : j₁ ≤ j₂) :
    MoreReliableMarginal q ((mosd4Decomposition Q q).colEquiv (Sum.inr j₂))
      ((mosd4Decomposition Q q).colEquiv (Sum.inr j₁)) :=
  greedyOSDDecomposition_reliable_order Q.syndromeMatrix (marginalSort q) (marginalSort_spec q) hj

/-- For every valid syndrome `s`, `mosd4Decode` outputs a valid and `δ`-ADD optimal estimate. -/
theorem mosd4Decode_valid_and_optimal (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) {s : ρ → ZMod 2} (hs : ∃ e0, Q.syndrome e0 = s)
    (q : ι → QuatBelief) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    IsValidEstimate Q s (mosd4Decode Q δ prob s q eTilde w) ∧
      IsDeltaADDOptimal Q δ prob (mosd4Candidates Q s q eTilde w)
        (mosd4Decode Q δ prob s q eTilde w) := by
  have hne : (mosd4Candidates Q s q eTilde w).Nonempty :=
    ⟨_, (mosd4Decomposition Q q).osd0Output_mem_osdCandidates s eTilde w⟩
  refine ⟨?_, deltaADDPick_isOptimal Q δ prob hne⟩
  rw [isValidEstimate_iff, Q.syndrome_def]
  exact (mosd4Decomposition Q q).osdCandidates_valid
    (by simpa only [Q.syndrome_def] using hs) eTilde w (deltaADDPick_mem Q δ prob hne)

end ConcreteOSD4

/-! ### Section 3: Concrete ADOSD$_4$ and Two-Stage BP$_4$ + OSD$_4$-w / BP$_4$ + ADOSD$_4$ -/

section ConcreteBPADOSD

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

/-- Concrete greedy OSD decomposition of the HRSR-reduced matrix along `reducedReliabilitySort`. -/
noncomputable def adosd4ReducedDecomposition (Q : QuantumCode.StabilizerCode ι ρ)
    (T : ℕ) (θ : ℝ) (η : ι → ℤ) (q : ι → QuatBelief) :
    OSDDecomposition (hrsrReducedMatrix Q (highlyReliableSet T θ η q))
      (hrsrReducedMatrix Q (highlyReliableSet T θ η q)).rank :=
  greedyOSDDecomposition (hrsrReducedMatrix Q (highlyReliableSet T θ η q))
    (reducedReliabilitySort (highlyReliableSet T θ η q) η q)

/-- Definitional equation for `adosd4ReducedDecomposition`. -/
theorem adosd4ReducedDecomposition_def (Q : QuantumCode.StabilizerCode ι ρ)
    (T : ℕ) (θ : ℝ) (η : ι → ℤ) (q : ι → QuatBelief) :
    adosd4ReducedDecomposition Q T θ η q =
      greedyOSDDecomposition (hrsrReducedMatrix Q (highlyReliableSet T θ η q))
        (reducedReliabilitySort (highlyReliableSet T θ η q) η q) := by rfl

/-- The reliable columns of `adosd4ReducedDecomposition Q T θ η q` respect `MoreReliable η q`. -/
theorem adosd4ReducedDecomposition_reliable_order (Q : QuantumCode.StabilizerCode ι ρ)
    (T : ℕ) (θ : ℝ) (η : ι → ℤ) (q : ι → QuatBelief)
    {j₁ j₂ : Fin (Fintype.card (HRSRRem (highlyReliableSet T θ η q)) -
      (hrsrReducedMatrix Q (highlyReliableSet T θ η q)).rank)} (hj : j₁ ≤ j₂) :
    MoreReliable η q ((adosd4ReducedDecomposition Q T θ η q).colEquiv (Sum.inr j₂)).1
      ((adosd4ReducedDecomposition Q T θ η q).colEquiv (Sum.inr j₁)).1 :=
  greedyOSDDecomposition_reliable_order (hrsrReducedMatrix Q (highlyReliableSet T θ η q))
    (reducedReliabilitySort (highlyReliableSet T θ η q) η q)
    (R := fun c₁ c₂ ↦ MoreReliable η q c₁.1 c₂.1)
    (reducedReliabilitySort_spec (highlyReliableSet T θ η q) η q) hj

/-- Concrete parameter-free $\mathrm{ADOSD}_4$ decoder on `highlyReliableSet T θ η q`. -/
noncomputable def adosd4Decode (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ) (η : ι → ℤ)
    (q : ι → QuatBelief) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ) : ι ⊕ ι → ZMod 2 :=
  adosd4Run Q (highlyReliableSet T θ η q) s e Γ wBackup
    (osd4Decomposition Q η q) (adosd4ReducedDecomposition Q T θ η q) (deltaADDPick Q δ prob)

/-- Definitional equation for `adosd4Decode`. -/
theorem adosd4Decode_def (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ) (η : ι → ℤ)
    (q : ι → QuatBelief) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ) :
    adosd4Decode Q δ prob s T θ η q e Γ wBackup =
      adosd4Run Q (highlyReliableSet T θ η q) s e Γ wBackup
        (osd4Decomposition Q η q) (adosd4ReducedDecomposition Q T θ η q) (deltaADDPick Q δ prob) :=
  by rfl

/-- For every valid syndrome `s`, `adosd4Decode` outputs a valid and `δ`-ADD optimal estimate. -/
theorem adosd4Decode_valid_and_optimal (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) {s : ρ → ZMod 2} (hs : ∃ e0, Q.syndrome e0 = s)
    (T : ℕ) (θ : ℝ) (η : ι → ℤ) (q : ι → QuatBelief) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ) :
    IsValidEstimate Q s (adosd4Decode Q δ prob s T θ η q e Γ wBackup) ∧
      IsDeltaADDOptimal Q δ prob
        (adosd4CandidateSet Q (highlyReliableSet T θ η q) s e Γ wBackup
          (osd4Decomposition Q η q) (adosd4ReducedDecomposition Q T θ η q))
        (adosd4Decode Q δ prob s T θ η q e Γ wBackup) :=
  adosd4Run_deltaADDPick_spec Q δ prob (highlyReliableSet T θ η q) hs e Γ wBackup
    (osd4Decomposition Q η q) (adosd4ReducedDecomposition Q T θ η q)

/-- When HRSR succeeds and `1 ≤ Γ`, the candidate set of `adosd4Decode` has size at most `Γ`. -/
theorem adosd4Decode_budget_le_of_succeeds (Q : QuantumCode.StabilizerCode ι ρ)
    (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ) (η : ι → ℤ) (q : ι → QuatBelief)
    (e : ι ⊕ ι → ZMod 2) {Γ : ℕ} (hΓ : 1 ≤ Γ) (wBackup : ℕ)
    (hSucc : HRSRSucceeds Q (highlyReliableSet T θ η q) s e) :
    (adosd4CandidateSet Q (highlyReliableSet T θ η q) s e Γ wBackup
      (osd4Decomposition Q η q) (adosd4ReducedDecomposition Q T θ η q)).card ≤ Γ :=
  card_adosd4CandidateSet_le_of_succeeds Q (highlyReliableSet T θ η q) s e hΓ wBackup
    (osd4Decomposition Q η q) (adosd4ReducedDecomposition Q T θ η q) hSucc

/-- Under `ReducedColWeightCondition` on `adosd4ReducedDecomposition`, `adosd4Decode` collapses to
reduced order-0 OSD and is degenerate to every lifted reduced order-`w` candidate. -/
theorem adosd4Decode_pruned_degenerate_to_any_order (Q : QuantumCode.StabilizerCode ι ρ)
    (δ : ℕ) (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ)
    (η : ι → ℤ) (q : ι → QuatBelief) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ)
    (hSucc : HRSRSucceeds Q (highlyReliableSet T θ η q) s e)
    (hcond : ReducedColWeightCondition Q (highlyReliableSet T θ η q)
      (adosd4ReducedDecomposition Q T θ η q)) :
    adosd4EffectiveOrder Q (highlyReliableSet T θ η q)
        (adosd4ReducedDecomposition Q T θ η q) Γ = 0 ∧
      adosd4CandidateSet Q (highlyReliableSet T θ η q) s e Γ wBackup
        (osd4Decomposition Q η q) (adosd4ReducedDecomposition Q T θ η q) =
        {hrsrLift (highlyReliableSet T θ η q)
          ((adosd4ReducedDecomposition Q T θ η q).osd0Output
            (hrsrReducedSyndrome Q (highlyReliableSet T θ η q) s e)
            (hrsrRemVec (highlyReliableSet T θ η q) e))
          (hrsrHighVec (highlyReliableSet T θ η q) e)} ∧
      ∀ (w : ℕ) (c' : HRSRRem (highlyReliableSet T θ η q) → ZMod 2),
        c' ∈ (adosd4ReducedDecomposition Q T θ η q).osdCandidates
          (hrsrReducedSyndrome Q (highlyReliableSet T θ η q) s e)
          (hrsrRemVec (highlyReliableSet T θ η q) e) w →
        Q.IsDegenerate (adosd4Decode Q δ prob s T θ η q e Γ wBackup)
          (hrsrLift (highlyReliableSet T θ η q) c' (hrsrHighVec (highlyReliableSet T θ η q) e)) :=
  adosd4Run_pruned_degenerate_to_any_order Q (highlyReliableSet T θ η q) s e Γ wBackup
    (osd4Decomposition Q η q) (adosd4ReducedDecomposition Q T θ η q)
    (fun _ hC ↦ deltaADDPick_mem Q δ prob hC) hSucc hcond

omit [DecidableEq ρ] in
/-- Logical error predicate for standalone $\mathrm{BP}_4$: a `.failure` outcome always counts as a
logical error, while `.success eHat` delegates to `IsLogicalError Q L e eHat`, which checks both
syndrome validity (`Q.syndrome (e + eHat) ≠ 0`) and logical-operator commutation
(`(L * Matrix.J ι (ZMod 2)) *ᵥ (e + eHat) ≠ 0`). -/
def IsBP4LogicalError (Q : QuantumCode.StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) (e : ι ⊕ ι → ZMod 2) : BP4Result ι → Prop
  | .success eHat => IsLogicalError Q L e eHat
  | .failure _ _ _ => True

omit [DecidableEq ρ] in
@[simp] theorem isBP4LogicalError_success (Q : QuantumCode.StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) (e eHat : ι ⊕ ι → ZMod 2) :
    IsBP4LogicalError Q L e (.success eHat) ↔ IsLogicalError Q L e eHat := Iff.rfl

omit [DecidableEq ρ] in
@[simp] theorem isBP4LogicalError_failure (Q : QuantumCode.StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) (e : ι ⊕ ι → ZMod 2)
    (q : ι → QuatBelief) (η : ι → ℤ) (h : ι → PauliSymbol) :
    IsBP4LogicalError Q L e (.failure q η h) := trivial

/-- Two-stage $\mathrm{BP}_4 + \mathrm{OSD}_4$-$w$ decoder. -/
noncomputable def bp4Osd4Decode (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (w : ℕ) : ι ⊕ ι → ZMod 2 :=
  match bp4Run Q.syndrome s T update hardDec with
  | .success eHat => eHat
  | .failure q η h => osd4Decode Q δ prob s η q (pauliVecToBinary h) w

/-- Definitional equation for `bp4Osd4Decode`. -/
theorem bp4Osd4Decode_def (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol) (w : ℕ) :
    bp4Osd4Decode Q δ prob s T update hardDec w =
      match bp4Run Q.syndrome s T update hardDec with
      | .success eHat => eHat
      | .failure q η h => osd4Decode Q δ prob s η q (pauliVecToBinary h) w := by rfl

/-- Evaluation of `bp4Osd4Decode` when `bp4Run` succeeds. -/
theorem bp4Osd4Decode_of_success (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol) (w : ℕ)
    {eHat : ι ⊕ ι → ZMod 2} (hres : bp4Run Q.syndrome s T update hardDec = .success eHat) :
    bp4Osd4Decode Q δ prob s T update hardDec w = eHat := by simp [bp4Osd4Decode_def, hres]

/-- Evaluation of `bp4Osd4Decode` when `bp4Run` fails. -/
theorem bp4Osd4Decode_of_failure (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol) (w : ℕ)
    {q : ι → QuatBelief} {η : ι → ℤ} {h : ι → PauliSymbol}
    (hres : bp4Run Q.syndrome s T update hardDec = .failure q η h) :
    bp4Osd4Decode Q δ prob s T update hardDec w =
      osd4Decode Q δ prob s η q (pauliVecToBinary h) w := by simp [bp4Osd4Decode_def, hres]

/-- Unconditional syndrome soundness of two-stage $\mathrm{BP}_4 + \mathrm{OSD}_4$-$w$. -/
theorem bp4Osd4Decode_valid (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) {s : ρ → ZMod 2} (hs : ∃ e0, Q.syndrome e0 = s) (T : ℕ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol) (w : ℕ) :
    IsValidEstimate Q s (bp4Osd4Decode Q δ prob s T update hardDec w) := by
  rcases hres : bp4Run Q.syndrome s T update hardDec with eHat | ⟨q, η, h⟩
  · rw [bp4Osd4Decode_of_success Q δ prob s T update hardDec w hres, isValidEstimate_iff]
    exact bp4Run_success_syndrome Q.syndrome s T update hardDec hres
  · rw [bp4Osd4Decode_of_failure Q δ prob s T update hardDec w hres]
    exact (osd4Decode_valid_and_optimal Q δ prob hs η q (pauliVecToBinary h) w).1

/-- Two-stage $\mathrm{BP}_4 + \mathrm{ADOSD}_4$ decoder. -/
noncomputable def bp4Adosd4Decode (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (Γ wBackup : ℕ) : ι ⊕ ι → ZMod 2 :=
  match bp4Run Q.syndrome s T update hardDec with
  | .success eHat => eHat
  | .failure q η h => adosd4Decode Q δ prob s T θ η q (pauliVecToBinary h) Γ wBackup

/-- Definitional equation for `bp4Adosd4Decode`. -/
theorem bp4Adosd4Decode_def (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (Γ wBackup : ℕ) :
    bp4Adosd4Decode Q δ prob s T θ update hardDec Γ wBackup =
      match bp4Run Q.syndrome s T update hardDec with
      | .success eHat => eHat
      | .failure q η h => adosd4Decode Q δ prob s T θ η q (pauliVecToBinary h) Γ wBackup := by rfl

/-- Evaluation of `bp4Adosd4Decode` when `bp4Run` succeeds. -/
theorem bp4Adosd4Decode_of_success (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (Γ wBackup : ℕ) {eHat : ι ⊕ ι → ZMod 2}
    (hres : bp4Run Q.syndrome s T update hardDec = .success eHat) :
    bp4Adosd4Decode Q δ prob s T θ update hardDec Γ wBackup = eHat := by
  simp [bp4Adosd4Decode_def, hres]

/-- Evaluation of `bp4Adosd4Decode` when `bp4Run` fails. -/
theorem bp4Adosd4Decode_of_failure (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (Γ wBackup : ℕ) {q : ι → QuatBelief} {η : ι → ℤ} {h : ι → PauliSymbol}
    (hres : bp4Run Q.syndrome s T update hardDec = .failure q η h) :
    bp4Adosd4Decode Q δ prob s T θ update hardDec Γ wBackup =
      adosd4Decode Q δ prob s T θ η q (pauliVecToBinary h) Γ wBackup := by
  simp [bp4Adosd4Decode_def, hres]

/-- Unconditional syndrome soundness of two-stage $\mathrm{BP}_4 + \mathrm{ADOSD}_4$. -/
theorem bp4Adosd4Decode_valid (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) {s : ρ → ZMod 2} (hs : ∃ e0, Q.syndrome e0 = s) (T : ℕ) (θ : ℝ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (Γ wBackup : ℕ) :
    IsValidEstimate Q s (bp4Adosd4Decode Q δ prob s T θ update hardDec Γ wBackup) := by
  rcases hres : bp4Run Q.syndrome s T update hardDec with eHat | ⟨q, η, h⟩
  · rw [bp4Adosd4Decode_of_success Q δ prob s T θ update hardDec Γ wBackup hres,
      isValidEstimate_iff]
    exact bp4Run_success_syndrome Q.syndrome s T update hardDec hres
  · rw [bp4Adosd4Decode_of_failure Q δ prob s T θ update hardDec Γ wBackup hres]
    exact (adosd4Decode_valid_and_optimal Q δ prob hs T θ η q (pauliVecToBinary h) Γ wBackup).1

omit [DecidableEq ι] [DecidableEq ρ] in
/-- On `bp4Run` failure after `T ≥ 1` steps, `c ∈ highlyReliableSet T θ η q` iff the length-`T`
recorded hard-decision trajectory of `coordQubit c` is constant and `θ ≤ softReliability q c`. -/
theorem mem_highlyReliableSet_of_bp4Run_failure_iff
    {syn : (ι ⊕ ι → ZMod 2) → (ρ → ZMod 2)} {s : ρ → ZMod 2} {T : ℕ} (hT : 1 ≤ T) (θ : ℝ)
    {update : (ι → QuatBelief) → (ι → QuatBelief)} {hardDec : QuatBelief → PauliSymbol}
    {q : ι → QuatBelief} {η : ι → ℤ} {h : ι → PauliSymbol}
    (hres : bp4Run syn s T update hardDec = .failure q η h) (c : ι ⊕ ι) :
    c ∈ highlyReliableSet T θ η q ↔
      (∃ p, ∀ x ∈ bp4RecordedHistory update hardDec (fun _ _ ↦ 0) T (coordQubit c), x = p) ∧
        θ ≤ softReliability q c := by
  rw [mem_highlyReliableSet_iff]
  refine isHighlyReliable_of_bp4TrackHistory_iff hT θ
    (bp4RecordedHistory update hardDec (fun _ _ ↦ 0) T)
    (bp4RecordedHistory_length update hardDec (fun _ _ ↦ 0) T) η (fun i ↦ ?_) q c
  exact congrArg Prod.snd (bp4Run_failure_eta_eq_track syn s T update hardDec hres i)

end ConcreteBPADOSD

/-! ### Section 4: Low-Error-Rate Logical Error Scaling $O(\varepsilon^{t+1})$ -/

section LowErrorRateScaling

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- Logical error rate (LER) of a binary Pauli decoder `dec` under an independent depolarizing
channel of physical error rate `ε`. Because `IsLogicalError Q L e (dec e)` includes both
invalid-syndrome failures (`¬ IsValidEstimate Q (Q.syndrome e) (dec e)`) and valid-syndrome
nontrivial logical residuals (`(L * Matrix.J ι (ZMod 2)) *ᵥ (e + dec e) ≠ 0`), both failure modes
contribute to the LER. -/
noncomputable def depolarizingLER (Q : QuantumCode.StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) (dec : (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)) (ε : ℝ) : ℝ := by
  classical
  exact ∑ e ∈ Finset.univ.filter (fun e ↦ IsLogicalError Q L e (dec e)), depolarizingProb ε e

/-- Filter-sum description of `depolarizingLER` for any decidability instance. -/
theorem depolarizingLER_def (Q : QuantumCode.StabilizerCode ι ρ) (L : Matrix κ (ι ⊕ ι) (ZMod 2))
    (dec : (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)) (ε : ℝ)
    [DecidablePred fun e ↦ IsLogicalError Q L e (dec e)] :
    depolarizingLER Q L dec ε =
      ∑ e ∈ Finset.univ.filter (fun e ↦ IsLogicalError Q L e (dec e)), depolarizingProb ε e := by
  rw [depolarizingLER]; congr 1; ext e; simp

/-- For `0 ≤ ε ≤ 1`, the depolarizing logical error rate is nonnegative. -/
theorem depolarizingLER_nonneg (Q : QuantumCode.StabilizerCode ι ρ) (L : Matrix κ (ι ⊕ ι) (ZMod 2))
    (dec : (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    0 ≤ depolarizingLER Q L dec ε := by
  classical
  rw [depolarizingLER_def]
  exact Finset.sum_nonneg fun e _ ↦ depolarizingProb_nonneg h0 h1 e

omit [DecidableEq ι] in
private theorem depolarizingProb_le_pow_of_le_symplecticWeight {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {e : ι ⊕ ι → ZMod 2} {m : ℕ} (hm : m ≤ QuantumCode.symplecticWeight e) :
    depolarizingProb ε e ≤ ε ^ m := by
  rw [depolarizingProb_def]
  have h1e : (1 - ε) ^ (Fintype.card ι - QuantumCode.symplecticWeight e) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr h1) (by linarith)
  have hdiv : (ε / 3) ^ QuantumCode.symplecticWeight e ≤ ε ^ QuantumCode.symplecticWeight e :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  exact (mul_le_mul h1e hdiv (by positivity) zero_le_one).trans
    (by simpa only [one_mul] using pow_le_pow_of_le_one h0 h1 hm)

/-- Any decoder `dec` correcting all Pauli errors of weight at most `t` — where
`¬ IsLogicalError Q L e (dec e)` enforces both syndrome validity
`IsValidEstimate Q (Q.syndrome e) (dec e)` and zero logical residual — satisfies
`depolarizingLER Q L dec ε ≤ |ι ⊕ ι → ZMod 2| * ε ^ (t + 1)` for all `0 ≤ ε ≤ 1`. -/
theorem depolarizingLER_le_card_mul_pow (Q : QuantumCode.StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) (dec : (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)) {t : ℕ}
    (hcorr : ∀ e, QuantumCode.symplecticWeight e ≤ t → ¬ IsLogicalError Q L e (dec e))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    depolarizingLER Q L dec ε ≤ (Fintype.card (ι ⊕ ι → ZMod 2) : ℝ) * ε ^ (t + 1) := by
  classical
  let S := Finset.univ.filter fun e : ι ⊕ ι → ZMod 2 ↦ IsLogicalError Q L e (dec e)
  have hterm : ∀ e ∈ S, depolarizingProb ε e ≤ ε ^ (t + 1) := fun e he ↦
    depolarizingProb_le_pow_of_le_symplecticWeight h0 h1
      (Nat.lt_iff_add_one_le.mp (not_le.mp fun hle ↦ hcorr e hle (Finset.mem_filter.mp he).2))
  rw [depolarizingLER_def]
  calc
    ∑ e ∈ S, depolarizingProb ε e ≤ ∑ _e ∈ S, ε ^ (t + 1) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ε ^ (t + 1) := by simp
    _ ≤ (Fintype.card (ι ⊕ ι → ZMod 2) : ℝ) * ε ^ (t + 1) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ S)) (pow_nonneg h0 _)

/-- Any decoder `dec` correcting all Pauli errors of weight at most `t` — where
`¬ IsLogicalError Q L e (dec e)` enforces both `IsValidEstimate Q (Q.syndrome e) (dec e)` and
zero logical residual — achieves $O(\varepsilon^{t+1})$ logical error rate scaling as
$\varepsilon \to 0$ in $[0, 1]$. -/
theorem depolarizingLER_isBigO_pow (Q : QuantumCode.StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) (dec : (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)) {t : ℕ}
    (hcorr : ∀ e, QuantumCode.symplecticWeight e ≤ t → ¬ IsLogicalError Q L e (dec e)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Icc 0 1))
      (depolarizingLER Q L dec) (fun ε ↦ ε ^ (t + 1)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(Fintype.card (ι ⊕ ι → ZMod 2) : ℝ), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε ⟨h0, h1⟩
  rw [Real.norm_of_nonneg (depolarizingLER_nonneg Q L dec h0 h1),
    Real.norm_of_nonneg (pow_nonneg h0 _)]
  exact depolarizingLER_le_card_mul_pow Q L dec hcorr h0 h1

/-- Any Pauli error `e` on which `dec` outputs an invalid syndrome estimate contributes at least
`depolarizingProb ε e` to `depolarizingLER Q L dec ε` for all `0 ≤ ε ≤ 1`. -/
theorem depolarizingProb_le_depolarizingLER_of_not_isValidEstimate
    (Q : QuantumCode.StabilizerCode ι ρ) (L : Matrix κ (ι ⊕ ι) (ZMod 2))
    (dec : (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)) {e : ι ⊕ ι → ZMod 2}
    (hinv : ¬ IsValidEstimate Q (Q.syndrome e) (dec e)) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    depolarizingProb ε e ≤ depolarizingLER Q L dec ε := by
  classical
  rw [depolarizingLER_def]
  exact Finset.single_le_sum (fun x _ ↦ depolarizingProb_nonneg h0 h1 x)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ e, isLogicalError_of_not_isValidEstimate L hinv⟩)

/-- For `0 < ε < 1`, any decoder that outputs an invalid syndrome estimate on at least one Pauli
error incurs a strictly positive depolarizing logical error rate. -/
theorem depolarizingLER_pos_of_exists_not_isValidEstimate
    (Q : QuantumCode.StabilizerCode ι ρ) (L : Matrix κ (ι ⊕ ι) (ZMod 2))
    (dec : (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2))
    (hinv : ∃ e, ¬ IsValidEstimate Q (Q.syndrome e) (dec e)) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) :
    0 < depolarizingLER Q L dec ε := by
  obtain ⟨e, he⟩ := hinv
  exact (depolarizingProb_pos h0 h1 e).trans_le
    (depolarizingProb_le_depolarizingLER_of_not_isValidEstimate Q L dec he h0.le h1.le)

private theorem fiveQubitCode_syndrome_single_inl_zero_ne_zero :
    QuantumCode.fiveQubitCode.syndrome (Pi.single (Sum.inl (0 : Fin 5)) (1 : ZMod 2)) ≠ 0 := by
  intro h0
  have h3 : QuantumCode.fiveQubitCode.syndrome
      (Pi.single (Sum.inl (0 : Fin 5)) (1 : ZMod 2)) 3 = 0 := congrFun h0 3
  rw [QuantumCode.StabilizerCode.syndrome_apply, QuantumCode.fiveQubitCode_checkMatrix,
    QuantumCode.fiveQubitCheckMatrix_def, QuantumCode.symplecticInner_eq_sum] at h3
  exact absurd h3 (by decide)

private theorem fiveQubitCode_not_isValidEstimate_zero_single :
    ¬ IsValidEstimate QuantumCode.fiveQubitCode
      (QuantumCode.fiveQubitCode.syndrome (Pi.single (Sum.inl (0 : Fin 5)) (1 : ZMod 2))) 0 := by
  rw [isValidEstimate_iff, QuantumCode.StabilizerCode.syndrome_zero]
  exact fiveQubitCode_syndrome_single_inl_zero_ne_zero.symm

/-- The constant-zero decoder does not correct all weight-1 errors on the `[[5, 1, 3]]` five-qubit
code: the single-qubit $X$ error on qubit `0` has weight `1` and nonzero syndrome, hence causes a
logical error under `IsLogicalError`. -/
theorem fiveQubitCode_zeroDecoder_not_corrects_one :
    ¬ ∀ e, QuantumCode.symplecticWeight e ≤ 1 →
      ¬ IsLogicalError QuantumCode.fiveQubitCode QuantumCode.fiveQubitLogicalMatrix e 0 := by
  intro h
  exact h (Pi.single (Sum.inl (0 : Fin 5)) (1 : ZMod 2))
    (by rw [QuantumCode.symplecticWeight_single_inl])
    (isLogicalError_of_not_isValidEstimate _ fiveQubitCode_not_isValidEstimate_zero_single)

/-- Under the independent depolarizing channel (`0 ≤ ε ≤ 1`), the constant-zero decoder on the
`[[5, 1, 3]]` five-qubit code incurs logical error rate at least `(1 - ε) ^ 4 * (ε / 3)`,
establishing `Ω(ε)` failure scaling for the broken constant-zero decoder. -/
theorem fiveQubitCode_zeroDecoder_depolarizingLER_ge {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 - ε) ^ 4 * (ε / 3) ≤
      depolarizingLER QuantumCode.fiveQubitCode QuantumCode.fiveQubitLogicalMatrix
        (fun _ ↦ 0) ε := by
  have hle := depolarizingProb_le_depolarizingLER_of_not_isValidEstimate
    QuantumCode.fiveQubitCode QuantumCode.fiveQubitLogicalMatrix (fun _ ↦ 0)
    fiveQubitCode_not_isValidEstimate_zero_single h0 h1
  simpa only [depolarizingProb_def, QuantumCode.symplecticWeight_single_inl,
    Fintype.card_fin, Nat.reduceSub, pow_one] using hle

/-- Full-order $0$-ADD $\mathrm{OSD}_4$-$w$ satisfies
`depolarizingLER ≤ |ι ⊕ ι → ZMod 2| * ε ^ ((Q.minDist - 1) / 2 + 1)` for `0 < ε < 3 / 4`. -/
theorem osd4Decode_full_depolarizingLER_le [DecidableEq ρ] [Fintype κ]
    {Q : QuantumCode.StabilizerCode ι ρ} {L : Matrix κ (ι ⊕ ι) (ZMod 2)}
    (hk : 0 < Q.logicalQubits) (hL : Q.IsLogicalMatrix L) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 3 / 4)
    (η : ι → ℤ) (q : ι → QuatBelief) (eTilde : ι ⊕ ι → ZMod 2)
    {w : ℕ} (hw : Fintype.card ι + Q.logicalQubits ≤ w) :
    depolarizingLER Q L
        (fun e ↦ osd4Decode Q 0 (depolarizingProb ε) (Q.syndrome e) η q eTilde w) ε ≤
      (Fintype.card (ι ⊕ ι → ZMod 2) : ℝ) * ε ^ ((Q.minDist - 1) / 2 + 1) :=
  depolarizingLER_le_card_mul_pow Q L _
    (fun _ he ↦ (osd4Decode_full_corrects_half_minDist hk hL h0 h1 η q eTilde hw he).2)
    h0.le (by linarith)

/-- Full-order $0$-ADD $\mathrm{OSD}_4$-$w$ achieves $O(\varepsilon^{\lfloor(d-1)/2\rfloor + 1})$
logical error rate scaling as $\varepsilon \to 0$ in $[0, 1]$. -/
theorem osd4Decode_full_depolarizingLER_isBigO [DecidableEq ρ] [Fintype κ]
    {Q : QuantumCode.StabilizerCode ι ρ} {L : Matrix κ (ι ⊕ ι) (ZMod 2)}
    (hk : 0 < Q.logicalQubits) (hL : Q.IsLogicalMatrix L)
    (η : ι → ℤ) (q : ι → QuatBelief) (eTilde : ι ⊕ ι → ZMod 2)
    {w : ℕ} (hw : Fintype.card ι + Q.logicalQubits ≤ w) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Icc 0 1))
      (fun ε ↦ depolarizingLER Q L
        (fun e ↦ osd4Decode Q 0 (depolarizingProb ε) (Q.syndrome e) η q eTilde w) ε)
      (fun ε ↦ ε ^ ((Q.minDist - 1) / 2 + 1)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(Fintype.card (ι ⊕ ι → ZMod 2) : ℝ), ?_⟩
  have hlt : Set.Iio (3 / 4 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Icc 0 1) :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hlt] with ε ⟨h0, h1⟩ h34
  rw [Real.norm_of_nonneg (depolarizingLER_nonneg Q L _ h0 h1),
    Real.norm_of_nonneg (pow_nonneg h0 _)]
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · classical
    rw [depolarizingLER_def, Finset.sum_eq_zero fun e he ↦ ?_]
    · positivity
    by_cases he0 : e = 0
    · subst he0
      have hopt := (osd4Decode_valid_and_optimal Q 0 (depolarizingProb 0) ⟨0, rfl⟩ η q eTilde w).2
      have hscore := ((isDeltaADDOptimal_iff _ _ _ _ _).mp hopt).2 0
        (mem_osd4Candidates_of_full_order Q η q eTilde hw rfl)
      simp only [deltaADDScore_zero, depolarizingProb_zero, sub_zero, one_pow] at hscore
      have heq0 : osd4Decode Q 0 (depolarizingProb 0) (Q.syndrome 0) η q eTilde w = 0 := by
        by_contra hne
        have hwp := QuantumCode.symplecticWeight_pos_iff.mpr hne
        rw [depolarizingProb_def, zero_div, zero_pow hwp.ne', mul_zero] at hscore
        linarith
      have herr := (Finset.mem_filter.mp he).2
      rw [heq0] at herr
      exact absurd herr (not_isLogicalError_of_isDegenerate hL (Q.isDegenerate_equivalence.refl 0))
    · have hwp := QuantumCode.symplecticWeight_pos_iff.mpr he0
      rw [depolarizingProb_def, zero_div, zero_pow hwp.ne', mul_zero]
  · exact osd4Decode_full_depolarizingLER_le hk hL hpos h34 η q eTilde hw

end LowErrorRateScaling

end Papers.arxiv_2412_21118
