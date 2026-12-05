module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Mao, Guangxu Yang, Jiapeng Zhang,
   "Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing",
   arXiv:2411.10996, https://arxiv.org/abs/2411.10996. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Distributional
public import PaperLib.Computability.CommunicationComplexity.DensityRestoringPartition
public import PaperLib.Computability.CommunicationComplexity.PointerChasing

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Parameter Bounds for Gadgetless Pointer Chasing

Definitions and preliminary results from Sections 1–2 and Appendix A of Mao, Yang, and Zhang,
*Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing*
(`arXiv:2411.10996`), built on canonical carriers from `Cslib`, `CslibFrontier`, and `PaperLib`:

1. **Definition 1.1 (`pointerAt`, `pointerChase`)**: recursive `k`-step pointer chasing on
   `Func n := Fin n → Fin n` and uniform distributional accuracy `protocolAccuracy` bridged to
   `Cslib.Communication.Protocol.distributionalError`.
2. **Definitions 2.1–2.2, Lemma 2.3, and Appendix A**: min-entropy `minEntropy`, min-entropy
   deficiency `minEntropyDeficiency`, `γ`-density `IsGammaDense`, full density-restoring partitions
   `lemma_density_restoring_partition` and `greedy_density_restoring_partition` (keeping `J` fixed
   across iterations, plus `mutated_J_violates_density_restoring` witnessing why mutating
   `J := J \ I_i` in the `appendix.tex:30` loop body would violate density on `J \ I_i`).
3. **Fact 2.4 (`fact_internal_vertex_rectangle`) and communication/round complexity**:
   `commComplexity`, `StartsWithAlice`, `roundComplexity`, and exact-round normalization.
4. **Section 3 density parameter (`gammaParam`)**: numerical identities and bounds for
   `γ = 1 - 0.1 / log₂ n` on `n ≥ 2`, including `n ^ (1 - γ) = 2 ^ (1 / 10) < 27 / 25 = 1.08`,
   `n ^ (-γ) ≤ (27 / 25) / n`, and `((n + 1) / 2 : ℕ) < n ^ γ`.
-/

public section

namespace Papers.arxiv_2411_10996

open Cslib.Communication Finset PaperLib
open scoped BigOperators ENNReal

/-! ### 1. Input Space, Pointer Chasing (Definition 1.1), and Distributional Accuracy -/

/-- Pointer tables `[n]^n` represented on `0`-indexed `Fin n → Fin n`. -/
abbrev Func (n : ℕ) : Type := Fin n → Fin n

/-- Uniform product distribution on input pairs `(f_A, f_B) ∈ [n]^n × [n]^n`. -/
noncomputable def uniformPairPMF (n : ℕ) [NeZero n] : PMF (Func n × Func n) :=
  have : Nonempty (Func n × Func n) := ⟨(fun _ ↦ 0, fun _ ↦ 0)⟩
  Cslib.Probability.PMF.uniformOfFintype (Func n × Func n)

/-- **Definition 1.1** (`Introduction.tex:31-35`): `r`-step pointer trajectory `pt_r(f_A, f_B)`. -/
abbrev pointerAt {n : ℕ} [NeZero n] : ℕ → Func n → Func n → Fin n :=
  PaperLib.CommunicationComplexity.pointerAt

/-- Boolean parity `(z + 1) mod 2 = 1` matching `1`-indexed parity on `{1, ..., n}`. -/
abbrev pointerParity {n : ℕ} : Fin n → Bool :=
  PaperLib.CommunicationComplexity.pointerParity

/-- **Definition 1.1** (`Introduction.tex:31-35`): the Boolean `k`-step pointer chasing function
`PC_k(f_A, f_B) = pt_k(f_A, f_B) mod 2`. -/
abbrev pointerChase {n : ℕ} [NeZero n] (k : ℕ) : Func n → Func n → Bool :=
  PaperLib.CommunicationComplexity.pointerChase k

/-- Odd-step transition of `pointerAt` (`r % 2 = 0`). -/
theorem pointerAt_succ_of_even {n : ℕ} [NeZero n] {r : ℕ} (hr : r % 2 = 0) (fA fB : Func n) :
    pointerAt (r + 1) fA fB = fA (pointerAt r fA fB) :=
  PaperLib.CommunicationComplexity.pointerAt_succ_of_even hr fA fB

/-- Even-step transition of `pointerAt` (`r % 2 = 1`). -/
theorem pointerAt_succ_of_odd {n : ℕ} [NeZero n] {r : ℕ} (hr : r % 2 = 1) (fA fB : Func n) :
    pointerAt (r + 1) fA fB = fB (pointerAt r fA fB) :=
  PaperLib.CommunicationComplexity.pointerAt_succ_of_odd hr fA fB

/-- Evaluation of `pointerChase k` as the pointer parity of `pointerAt k`. -/
theorem pointerChase_eq_pointerParity {n : ℕ} [NeZero n] (k : ℕ) (fA fB : Func n) :
    pointerChase k fA fB = pointerParity (pointerAt k fA fB) :=
  PaperLib.CommunicationComplexity.pointerChase_apply k fA fB

/-- Cardinality of `Func n` is `n ^ n`. -/
theorem card_func (n : ℕ) : Fintype.card (Func n) = n ^ n := by
  simp [Func]

/-- Cardinality of `Func n × Func n` is `n ^ (2 * n)`. -/
theorem card_func_pair (n : ℕ) : Fintype.card (Func n × Func n) = n ^ (2 * n) := by
  rw [Fintype.card_prod, card_func, two_mul, pow_add]

/-- Uniform distributional accuracy `Pr_{f_A, f_B ← [n]^n}[Π(f_A, f_B) = PC_k(f_A, f_B)]` of a
deterministic protocol `prot`. -/
@[expose]
noncomputable def protocolAccuracy {n : ℕ} [NeZero n] (k : ℕ)
    (prot : Protocol (Func n) (Func n) Bool) : ℝ :=
  (#(Finset.univ.filter fun p : Func n × Func n ↦
      prot.run p.1 p.2 = pointerChase k p.1 p.2) : ℝ) / ((n : ℝ) ^ (2 * n))

/-- Relation `(f_A, f_B, z) ↦ PC_k(f_A, f_B) = z` for `Cslib.Communication` complexity APIs. -/
@[expose]
def pointerChaseRel {n : ℕ} [NeZero n] (k : ℕ) (fA fB : Func n) (z : Bool) : Prop :=
  pointerChase k fA fB = z

/-- Exact complementarity `Accuracy(Π) + distributionalError(Π) = 1` under the uniform input
distribution `uniformPairPMF n`. -/
theorem protocolAccuracy_add_distributionalError {n : ℕ} [NeZero n] (k : ℕ)
    (prot : Protocol (Func n) (Func n) Bool) :
    protocolAccuracy k prot +
      prot.distributionalError (uniformPairPMF n) (pointerChaseRel k) = 1 := by
  classical
  have : Nonempty (Func n × Func n) := ⟨(fun _ ↦ 0, fun _ ↦ 0)⟩
  have herr : prot.distributionalError (uniformPairPMF n) (pointerChaseRel k) =
      (#(Finset.univ.filter fun p : Func n × Func n ↦
          ¬ prot.run p.1 p.2 = pointerChase k p.1 p.2) : ℝ) / ((n : ℝ) ^ (2 * n)) := by
    dsimp only [Protocol.distributionalError, Cslib.Probability.PMF.errorProb,
      uniformPairPMF, pointerChaseRel]
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, card_func_pair]
    have hfilt : (Finset.univ.filter fun p : Func n × Func n ↦
          p ∈ {q : Func n × Func n | ¬ pointerChase k q.1 q.2 = prot.run q.1 q.2}) =
        (Finset.univ.filter fun p : Func n × Func n ↦
          ¬ prot.run p.1 p.2 = pointerChase k p.1 p.2) := by
      ext p
      simp [eq_comm]
    rw [hfilt, Nat.cast_pow]
  rw [herr, protocolAccuracy, ← add_div]
  have hsum : #(Finset.univ.filter fun p : Func n × Func n ↦
        prot.run p.1 p.2 = pointerChase k p.1 p.2) +
      #(Finset.univ.filter fun p : Func n × Func n ↦
        ¬ prot.run p.1 p.2 = pointerChase k p.1 p.2) = n ^ (2 * n) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, card_func_pair]
  have hcast : ((#(Finset.univ.filter fun p : Func n × Func n ↦
        prot.run p.1 p.2 = pointerChase k p.1 p.2) : ℝ) +
      #(Finset.univ.filter fun p : Func n × Func n ↦
        ¬ prot.run p.1 p.2 = pointerChase k p.1 p.2)) = (n : ℝ) ^ (2 * n) := by
    exact_mod_cast hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    positivity
  rw [hcast, div_self hn_pos.ne']

/-- Scaling `protocolAccuracy k prot` by `n ^ (2 * n)` recovers the exact count of input pairs on
which `prot` agrees with `pointerChase k`. -/
theorem protocolAccuracy_mul_pow {n : ℕ} [NeZero n] (k : ℕ)
    (prot : Protocol (Func n) (Func n) Bool) :
    protocolAccuracy k prot * (n : ℝ) ^ (2 * n) =
      (#(Finset.univ.filter fun p : Func n × Func n ↦
          prot.run p.1 p.2 = pointerChase k p.1 p.2) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    positivity
  exact div_mul_cancel₀ _ hn_pos.ne'

/-- Pointwise-equivalent protocols have identical uniform `protocolAccuracy`. -/
theorem protocolAccuracy_congr {n : ℕ} [NeZero n] (k : ℕ)
    {prot₁ prot₂ : Protocol (Func n) (Func n) Bool}
    (h : ∀ fA fB, prot₁.run fA fB = prot₂.run fA fB) :
    protocolAccuracy k prot₁ = protocolAccuracy k prot₂ := by
  dsimp only [protocolAccuracy]
  congr 3
  ext ⟨fA, fB⟩
  simp [h]

/-- A zero-error deterministic protocol achieves `protocolAccuracy = 1`. -/
theorem protocolAccuracy_eq_one_of_forall {n : ℕ} [NeZero n] (k : ℕ)
    {prot : Protocol (Func n) (Func n) Bool}
    (h : ∀ fA fB, prot.run fA fB = pointerChase k fA fB) :
    protocolAccuracy k prot = 1 := by
  dsimp only [protocolAccuracy]
  have hfilt : (Finset.univ.filter fun p : Func n × Func n ↦
      prot.run p.1 p.2 = pointerChase k p.1 p.2) = Finset.univ := by
    ext ⟨fA, fB⟩
    simp [h]
  rw [hfilt, Finset.card_univ, card_func_pair, Nat.cast_pow,
    div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n)))]

/-! ### 2. Min-Entropy Deficiency, Density, and Lemma 2.3 / Appendix A -/

/-- **Definition 2.1** (`Preliminaries.tex:29-34`): min-entropy `H_∞(X)` in bits. -/
noncomputable abbrev minEntropy {α : Type*} (p : PMF α) : ℝ :=
  Cslib.Probability.PMF.minEntropy p

/-- **Definition 2.1** (`Preliminaries.tex:33-34`): min-entropy deficiency
`D_∞(X) = |J| log₂ n - H_∞(X)`. -/
noncomputable abbrev minEntropyDeficiency {ι α : Type*} (n : ℕ) (J : Finset ι)
    (p : PMF (J → α)) : ℝ :=
  PaperLib.CommunicationComplexity.minEntropyDeficiency n J p

/-- **Definition 2.2** (`Preliminaries.tex:37-42`): blockwise `γ`-density on `J → α`. -/
abbrev IsGammaDense {ι α : Type*} (n : ℕ) (γ : ℝ) (J : Finset ι) (p : PMF (J → α)) : Prop :=
  PaperLib.CommunicationComplexity.IsGammaDense n γ J p

/-- **Lemma 2.3 / Appendix Lemma** (`Preliminaries.tex:45-58`, `appendix.tex:4-16`): existence of a
full density-restoring partition of `X ⊆ [n]^M` fixed outside `J`. -/
theorem lemma_density_restoring_partition {M n : ℕ} [NeZero n] (γ : ℝ)
    (J : Finset (Fin M)) (X : Finset (Fin M → Fin n))
    (hfix : ∀ x ∈ X, ∀ y ∈ X, ∀ i ∉ J, x i = y i) :
    ∃ pieces : List (PaperLib.CommunicationComplexity.DensityPiece (Fin M) (Fin n)),
      PaperLib.CommunicationComplexity.IsDensityRestoringPartition n γ J X pieces :=
  PaperLib.CommunicationComplexity.exists_densityRestoringPartition γ J X hfix

/-- Explicit greedy realization of Lemma 2.3 (`appendix.tex:21-63`, keeping `J` fixed across loop
iterations so every piece `X^i` is `γ`-dense on `J \ I_i`). -/
theorem greedy_density_restoring_partition {M n : ℕ} [NeZero n] (γ : ℝ)
    (J : Finset (Fin M)) (X : Finset (Fin M → Fin n))
    (hfix : ∀ x ∈ X, ∀ y ∈ X, ∀ i ∉ J, x i = y i) :
    PaperLib.CommunicationComplexity.IsDensityRestoringPartition n γ J X
      (PaperLib.CommunicationComplexity.greedyDensityPartition γ J X) :=
  PaperLib.CommunicationComplexity.isDensityRestoringPartition_greedyDensityPartition γ J X hfix

/-- Concrete `M = 1, n = 2, γ = 1/2` witness for the `appendix.tex:30` loop-variable note: if the
first iteration extracts `I_1 = {0}` (`X^1 = {fun _ ↦ 0}`) from `X = univ` on `J = {0}` and mutates
`J` to `J \ I_1 = ∅`, then the second iteration on `X^2 = {fun _ ↦ 1}` sees empty `J` and selects
`I_2 = ∅`, leaving `X^2` NOT `(1/2)`-dense on the original complement `J \ I_2 = {0}`. -/
theorem mutated_J_violates_density_restoring :
    let J : Finset (Fin 1) := Finset.univ
    let I₁ : Finset (Fin 1) := Finset.univ
    let X₂ : Finset (Fin 1 → Fin 2) := {fun _ ↦ 1}
    let J_mutated : Finset (Fin 1) := J \ I₁
    let step₂ := PaperLib.CommunicationComplexity.chooseGreedyStep (1 / 2 : ℝ) J_mutated X₂
    step₂.1 = ∅ ∧
      ¬ IsGammaDense 2 (1 / 2 : ℝ) (J \ step₂.1)
          (PaperLib.CommunicationComplexity.flatProjPMF X₂ (Finset.singleton_nonempty _)
            (J \ step₂.1)) := by
  intro J I₁ X₂ J_mutated step₂
  have hJmut : J_mutated = ∅ := by simp [J_mutated, J, I₁]
  have hstep : step₂.1 = ∅ := by
    have heq := PaperLib.CommunicationComplexity.chooseGreedyStep_eq_empty_of_not_violates
      (1 / 2 : ℝ) J_mutated X₂ fun I hI _ hv ↦ by
        rw [hJmut, Finset.subset_empty] at hI
        rw [hI] at hv
        simp [Cslib.Communication.Lifting.Violates, Cslib.Communication.Lifting.agreeOn] at hv
    simpa [step₂] using congrArg Prod.fst heq
  refine ⟨hstep, ?_⟩
  rw [hstep, sdiff_empty]
  dsimp only [IsGammaDense]
  rw [PaperLib.CommunicationComplexity.isGammaDense_flatProjPMF_iff_isDense
    (Finset.singleton_nonempty _)]
  intro hd
  have h1 := hd Finset.univ (Subset.refl _) Finset.univ_nonempty (fun _ ↦ 1)
  have hcard : #(X₂.filter fun x : Fin 1 → Fin 2 ↦ ∀ i ∈ (Finset.univ : Finset (Fin 1)),
      x i = 1) = 1 := by decide
  have hX2 : #X₂ = 1 := by decide
  have huniv : #(Finset.univ : Finset (Fin 1)) = 1 := by decide
  rw [hcard, hX2, huniv, Nat.cast_one, one_mul, pow_one] at h1
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-! ### 3. Communication Protocols, Fact 2.4, and Round Complexity -/

/-- Worst-case deterministic communication complexity `CC(Π) = depth(Π)`
(`Preliminaries.tex:75`). -/
abbrev commComplexity {X Y Z : Type*} (prot : Protocol X Y Z) : ℕ :=
  prot.depth

/-- Alice-speaks-first condition (`Preliminaries.tex:83`). -/
abbrev StartsWithAlice {X Y Z : Type*} (prot : Protocol X Y Z) : Prop :=
  PaperLib.CommunicationComplexity.StartsWithAlice prot

/-- Deterministic round complexity `roundsFrom true Π` when Alice speaks first
(`Preliminaries.tex:83-85`). -/
abbrev roundComplexity {X Y Z : Type*} (prot : Protocol X Y Z) : ℕ :=
  PaperLib.CommunicationComplexity.roundsFrom true prot

private theorem roundsFrom_comap {X' Y' X Y Z : Type*} (f : X' → X) (g : Y' → Y) :
    ∀ (turn : Bool) (P : Protocol X Y Z),
      PaperLib.CommunicationComplexity.roundsFrom turn (Protocol.comap f g P) =
        PaperLib.CommunicationComplexity.roundsFrom turn P
  | _, .output _ => rfl
  | true, .alice _ p₀ p₁ => by
    change max (max
        (PaperLib.CommunicationComplexity.roundsFrom true (Protocol.comap f g p₀))
        (PaperLib.CommunicationComplexity.roundsFrom true (Protocol.comap f g p₁))) 1 =
      max (max
        (PaperLib.CommunicationComplexity.roundsFrom true p₀)
        (PaperLib.CommunicationComplexity.roundsFrom true p₁)) 1
    rw [roundsFrom_comap f g true p₀, roundsFrom_comap f g true p₁]
  | true, .bob _ p₀ p₁ => by
    change max (max
        (PaperLib.CommunicationComplexity.roundsFrom false (Protocol.comap f g p₀))
        (PaperLib.CommunicationComplexity.roundsFrom false (Protocol.comap f g p₁))) 1 + 1 =
      max (max
        (PaperLib.CommunicationComplexity.roundsFrom false p₀)
        (PaperLib.CommunicationComplexity.roundsFrom false p₁)) 1 + 1
    rw [roundsFrom_comap f g false p₀, roundsFrom_comap f g false p₁]
  | false, .bob _ p₀ p₁ => by
    change max (max
        (PaperLib.CommunicationComplexity.roundsFrom false (Protocol.comap f g p₀))
        (PaperLib.CommunicationComplexity.roundsFrom false (Protocol.comap f g p₁))) 1 =
      max (max
        (PaperLib.CommunicationComplexity.roundsFrom false p₀)
        (PaperLib.CommunicationComplexity.roundsFrom false p₁)) 1
    rw [roundsFrom_comap f g false p₀, roundsFrom_comap f g false p₁]
  | false, .alice _ p₀ p₁ => by
    change max (max
        (PaperLib.CommunicationComplexity.roundsFrom true (Protocol.comap f g p₀))
        (PaperLib.CommunicationComplexity.roundsFrom true (Protocol.comap f g p₁))) 1 + 1 =
      max (max
        (PaperLib.CommunicationComplexity.roundsFrom true p₀)
        (PaperLib.CommunicationComplexity.roundsFrom true p₁)) 1 + 1
    rw [roundsFrom_comap f g true p₀, roundsFrom_comap f g true p₁]

/-- Precomposing inputs via `Protocol.comap` preserves `roundComplexity`. -/
theorem roundComplexity_comap {X' Y' X Y Z : Type*} (f : X' → X) (g : Y' → Y)
    (P : Protocol X Y Z) :
    roundComplexity (Protocol.comap f g P) = roundComplexity P :=
  roundsFrom_comap f g true P

/-- **Fact 2.4** (`Preliminaries.tex:78-81`): for every vertex `v` in protocol tree `Π`, the set
`Π_v` of input pairs reaching `v` is the combinatorial rectangle `X_v × Y_v`. -/
theorem fact_internal_vertex_rectangle {X Y Z : Type*} (prot : Protocol X Y Z) (v : List Bool) :
    {q : X × Y | PaperLib.CommunicationComplexity.reachesNode prot v q.1 q.2} =
      PaperLib.CommunicationComplexity.nodeAlice prot v ×ˢ
        PaperLib.CommunicationComplexity.nodeBob prot v :=
  PaperLib.CommunicationComplexity.setOf_reachesNode_eq_prod prot v

/-! ### 4. Section 3 Density Parameter `γ = 1 - 0.1 / log₂ n` and Numerical Bounds -/

/-- The density threshold exponent `γ = 1 - (1 / 10) / log₂ n` (`\gammavalue`, `macros.tex:46`,
`Proof.tex:63, 94`). -/
@[expose]
noncomputable def gammaParam (n : ℕ) : ℝ :=
  1 - (1 / 10 : ℝ) / Real.logb 2 n

/-- For `2 ≤ n`, `1 ≤ log₂ n`. -/
theorem one_le_logb_two_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

/-- For `2 ≤ n`, `0 < log₂ n`. -/
theorem logb_two_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.logb 2 n :=
  lt_of_lt_of_le zero_lt_one (one_le_logb_two_of_two_le hn)

/-- For `2 ≤ n`, `9 / 10 ≤ gammaParam n`. -/
theorem nine_tenths_le_gammaParam {n : ℕ} (hn : 2 ≤ n) : (9 / 10 : ℝ) ≤ gammaParam n := by
  have hlog := one_le_logb_two_of_two_le hn
  have hdiv : (1 / 10 : ℝ) / Real.logb 2 n ≤ 1 / 10 :=
    div_le_self (by norm_num) hlog
  dsimp only [gammaParam]
  linarith

/-- For `2 ≤ n`, `0 < gammaParam n`. -/
theorem gammaParam_pos {n : ℕ} (hn : 2 ≤ n) : 0 < gammaParam n :=
  lt_of_lt_of_le (by norm_num) (nine_tenths_le_gammaParam hn)

/-- For `2 ≤ n`, `gammaParam n < 1`. -/
theorem gammaParam_lt_one {n : ℕ} (hn : 2 ≤ n) : gammaParam n < 1 := by
  have hpos : 0 < (1 / 10 : ℝ) / Real.logb 2 n :=
    div_pos (by norm_num) (logb_two_pos_of_two_le hn)
  dsimp only [gammaParam]
  linarith

/-- Exact cancellation `(1 - gammaParam n) * log₂ n = 1 / 10` for `2 ≤ n`. -/
theorem one_sub_gammaParam_mul_logb {n : ℕ} (hn : 2 ≤ n) :
    (1 - gammaParam n) * Real.logb 2 n = 1 / 10 := by
  have hne := (logb_two_pos_of_two_le hn).ne'
  dsimp only [gammaParam]
  field_simp
  ring

/-- Exact identity `n ^ (1 - gammaParam n) = 2 ^ (1 / 10)` for `2 ≤ n`. -/
theorem rpow_one_sub_gammaParam {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 - gammaParam n) = (2 : ℝ) ^ (1 / 10 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog : (2 : ℝ) ^ Real.logb 2 n = n :=
    Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  calc (n : ℝ) ^ (1 - gammaParam n)
      = ((2 : ℝ) ^ Real.logb 2 n) ^ (1 - gammaParam n) := by rw [hlog]
    _ = (2 : ℝ) ^ (Real.logb 2 n * (1 - gammaParam n)) := by rw [← Real.rpow_mul (by norm_num)]
    _ = (2 : ℝ) ^ (1 / 10 : ℝ) := by
        rw [mul_comm, one_sub_gammaParam_mul_logb hn]

/-- Numerical bound `2 ^ (1 / 10) < 27 / 25 = 1.08` (`Proof.tex:339`), proved via
`2 < (27 / 25) ^ 10`. -/
theorem two_rpow_one_tenth_lt : (2 : ℝ) ^ (1 / 10 : ℝ) < 27 / 25 := by
  have hpow : (2 : ℝ) < (27 / 25 : ℝ) ^ (10 : ℕ) := by norm_num
  have h1 : ((2 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hnot
  have hge : 27 / 25 ≤ (2 : ℝ) ^ (1 / 10 : ℝ) := le_of_not_gt hnot
  have hle : (27 / 25 : ℝ) ^ (10 : ℕ) ≤ ((2 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hge 10
  linarith

/-- Numerical bound `n ^ (-gammaParam n) ≤ (27 / 25) / n` for `2 ≤ n` (`Proof.tex:339`). -/
theorem rpow_neg_gammaParam_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-gammaParam n) ≤ (27 / 25 : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdecomp : (n : ℝ) ^ (1 - gammaParam n) / n = (n : ℝ) ^ (-gammaParam n) := by
    rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
    field_simp
  rw [← hdecomp, rpow_one_sub_gammaParam hn]
  exact div_le_div_of_nonneg_right two_rpow_one_tenth_lt.le hn_pos.le

/-- Key concentration threshold for Lemma 3.2 (`Proof.tex:124`): for every `n ≥ 2`, the maximum
parity fiber size `⌊(n + 1) / 2⌋` is strictly smaller than `n ^ (gammaParam n)`. -/
theorem half_succ_lt_rpow_gammaParam {n : ℕ} (hn : 2 ≤ n) :
    (((n + 1) / 2 : ℕ) : ℝ) < (n : ℝ) ^ gammaParam n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hprod : (n : ℝ) ^ gammaParam n * (n : ℝ) ^ (1 - gammaParam n) = n := by
    rw [← Real.rpow_add hn_pos]
    ring_nf
    exact Real.rpow_one (n : ℝ)
  rw [rpow_one_sub_gammaParam hn] at hprod
  by_cases hn2 : n = 2
  · subst hn2
    have hcard : ((2 + 1) / 2 : ℕ) = 1 := by decide
    rw [hcard, Nat.cast_one]
    exact Real.one_lt_rpow (by norm_num) (gammaParam_pos (by decide))
  · have hn3 : 3 ≤ n := by omega
    have hnat : 3 * ((n + 1) / 2) ≤ 2 * n := by omega
    have hreal : (3 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnat
    have hbound1 : (((n + 1) / 2 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * n := by linarith
    have hbound2 : (25 / 27 : ℝ) * n < (n : ℝ) ^ gammaParam n := by
      have hm := mul_lt_mul_of_pos_left two_rpow_one_tenth_lt
        (Real.rpow_pos_of_pos hn_pos (gammaParam n))
      rw [hprod] at hm
      linarith
    linarith

end Papers.arxiv_2411_10996
