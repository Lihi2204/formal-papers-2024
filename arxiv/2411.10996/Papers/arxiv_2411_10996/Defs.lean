module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Mao, Guangxu Yang, Jiapeng Zhang,
   "Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing",
   arXiv:2411.10996 (v1), https://arxiv.org/abs/2411.10996. Original paper copyright (c) 2024 the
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
   across iterations, plus `mutated_J_violates_density_restoring` and
   `mutated_J_two_step_violates_density_restoring` witnessing why mutating `J := J \ I_i` in the
   `appendix.tex:30` loop body would violate density on `J \ I_i`).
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

/-- **Definition 1.1** (`Introduction.tex:8-19`): `r`-step pointer trajectory `pt_r(f_A, f_B)`. -/
abbrev pointerAt {n : ℕ} [NeZero n] : ℕ → Func n → Func n → Fin n :=
  PaperLib.CommunicationComplexity.pointerAt

/-- Boolean parity `(z + 1) mod 2 = 1` matching `1`-indexed parity on `{1, ..., n}`. -/
abbrev pointerParity {n : ℕ} : Fin n → Bool :=
  PaperLib.CommunicationComplexity.pointerParity

/-- **Definition 1.1** (`Introduction.tex:8-19`): the Boolean `k`-step pointer chasing function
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

/-- **Definition 2.1** (`Preliminaries.tex:15-25`): min-entropy `H_∞(X)` in bits. -/
noncomputable abbrev minEntropy {α : Type*} (p : PMF α) : ℝ :=
  Cslib.Probability.PMF.minEntropy p

/-- **Definition 2.1** (`Preliminaries.tex:21-24`): min-entropy deficiency
`D_∞(X) = |J| log₂ n - H_∞(X)`. -/
noncomputable abbrev minEntropyDeficiency {ι α : Type*} (n : ℕ) (J : Finset ι)
    (p : PMF (J → α)) : ℝ :=
  PaperLib.CommunicationComplexity.minEntropyDeficiency n J p

/-- **Definition 2.2** (`Preliminaries.tex:29-32`): blockwise `γ`-density on `J → α`. -/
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

/-- Concrete `M = 1, n = 2, γ = 1/2` witness illustrating the `appendix.tex:30` loop-variable note:
if iteration 1 has extracted `I_1 = {0}` and mutated `J` to `J_mutated = J \ I_1 = ∅`, then
running `chooseGreedyStep (1/2) J_mutated X_2` on `X_2 = {fun _ ↦ 1}` sees empty `J_mutated` and
selects `I_2 = ∅`, leaving `X_2` NOT `(1/2)`-dense on the original complement `J \ I_2 = {0}`. -/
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

/-- Genuine two-step greedy witness (`M = 2, n = 4, γ = 1/2`) for the `appendix.tex:30`
loop-variable note: starting from `X = {![0,0], ![0,1], ![0,2], ![1,0], ![1,1]}` on `J = {0, 1}`,
the first piece `p₁` of `greedyDensityPartition (1/2) J X` extracts `p₁.coords = {0}` and
`p₁.part = {![0,0], ![0,1], ![0,2]}`; if `J` is mutated to `J \ p₁.coords = {1}`, then running
`greedyDensityPartition (1/2) (J \ p₁.coords) (X \ p₁.part)` returns a single piece with
`coords = ∅` whose part `X \ p₁.part = {![1,0], ![1,1]}` is NOT `(1/2)`-dense on
`J \ ∅ = {0, 1}`. -/
theorem mutated_J_two_step_violates_density_restoring :
    let J : Finset (Fin 2) := Finset.univ
    let X : Finset (Fin 2 → Fin 4) := {![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1]}
    let L₁ := PaperLib.CommunicationComplexity.greedyDensityPartition (1 / 2 : ℝ) J X
    ∃ hL₁ : 0 < L₁.length,
      let p₁ := L₁[0]'hL₁
      let L₂ := PaperLib.CommunicationComplexity.greedyDensityPartition (1 / 2 : ℝ)
        (J \ p₁.coords) (X \ p₁.part)
      p₁.coords = {0} ∧
        p₁.part = {![0, 0], ![0, 1], ![0, 2]} ∧
        ∃ p₂, L₂ = [p₂] ∧ p₂.coords = ∅ ∧
          ∃ hp₂ : p₂.part.Nonempty,
            ¬ IsGammaDense 4 (1 / 2 : ℝ) (J \ p₂.coords)
              (PaperLib.CommunicationComplexity.flatProjPMF p₂.part hp₂ (J \ p₂.coords)) := by
  intro J X L₁
  have hX_ne : X.Nonempty := ⟨![0, 0], by simp [X]⟩
  have hX_card : #X = 5 := by decide
  have hp := PaperLib.CommunicationComplexity.isDensityRestoringPartition_greedyDensityPartition
    (1 / 2 : ℝ) J X fun _ _ _ _ i hi ↦ absurd (Finset.mem_univ i) hi
  have hL₁ : 0 < L₁.length := by
    by_contra h0
    have hlen : L₁.length = 0 := by omega
    have hsum := PaperLib.CommunicationComplexity.sum_card_part_eq hp
    simp only [L₁] at hlen
    rw [Finset.sum_eq_zero (fun i _ ↦ absurd i.isLt (by omega))] at hsum
    omega
  refine ⟨hL₁, ?_⟩
  dsimp only
  set p₁ := L₁[0]'hL₁
  have hp₁_ne : p₁.part.Nonempty := hp.part_nonempty ⟨0, hL₁⟩
  have hp₁_sub : p₁.part ⊆ X := hp.part_subset ⟨0, hL₁⟩
  have hp₁_coords : p₁.coords ⊆ J := hp.coords_subset ⟨0, hL₁⟩
  have hp₁_fix : ∀ x ∈ p₁.part, ∀ j ∈ p₁.coords, x j = p₁.assign j :=
    hp.fixed_on_coords ⟨0, hL₁⟩
  have hp₁_dense : IsGammaDense 4 (1 / 2 : ℝ) (J \ p₁.coords)
      (PaperLib.CommunicationComplexity.flatProjPMF p₁.part hp₁_ne (J \ p₁.coords)) :=
    hp.dense_sdiff ⟨0, hL₁⟩
  have hp₁_def : minEntropyDeficiency 4 (J \ p₁.coords)
        (PaperLib.CommunicationComplexity.flatProjPMF p₁.part hp₁_ne (J \ p₁.coords)) ≤
      minEntropyDeficiency 4 J (PaperLib.CommunicationComplexity.flatProjPMF X hX_ne J) -
        (1 - 1 / 2 : ℝ) * Real.logb 2 4 * #p₁.coords +
      Real.logb 2 ((#X : ℝ) / ∑ j : Fin L₁.length with ⟨0, hL₁⟩ ≤ j, #((L₁[j]).part)) :=
    hp.deficiency_le hX_ne ⟨0, hL₁⟩
  have : NeZero L₁.length := ⟨Nat.ne_of_gt hL₁⟩
  have htail : (∑ j : Fin L₁.length with ⟨0, hL₁⟩ ≤ j, #((L₁[j]).part)) = #X := by
    have hfilt : (Finset.univ.filter fun j : Fin L₁.length ↦ (⟨0, hL₁⟩ : Fin L₁.length) ≤ j) =
        Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Fin.zero_le j
    rw [hfilt]
    exact PaperLib.CommunicationComplexity.sum_card_part_eq hp
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have hfix_compl : ∀ x ∈ p₁.part, ∀ y ∈ p₁.part, ∀ i ∉ J \ p₁.coords, x i = y i := by
    intro x hx y hy i hi
    have hi' : i ∈ p₁.coords := by
      simpa [J, Finset.mem_sdiff] using hi
    exact (hp₁_fix x hx i hi').trans (hp₁_fix y hy i hi').symm
  dsimp only [minEntropyDeficiency] at hp₁_def
  have hJ_card : #J = 2 := by decide
  have hcard_sdiff : #(J \ p₁.coords) = 2 - #p₁.coords := by
    rw [Finset.card_sdiff_of_subset hp₁_coords, hJ_card]
  have hle_coords : #p₁.coords ≤ 2 := by
    calc #p₁.coords ≤ #J := Finset.card_le_card hp₁_coords
      _ = 2 := hJ_card
  rw [htail, hX_card, div_self (by norm_num), Real.logb_one, add_zero,
    PaperLib.CommunicationComplexity.minEntropyDeficiency_flatProjPMF_of_fixed_compl 4 hp₁_ne
      hfix_compl,
    PaperLib.CommunicationComplexity.minEntropyDeficiency_flatProjPMF_of_fixed_compl 4 hX_ne
      (fun _ _ _ _ i hi ↦ absurd (Finset.mem_univ i) hi),
    hX_card, hcard_sdiff, hJ_card, Nat.cast_sub hle_coords] at hp₁_def
  norm_num at hp₁_def
  rw [hlog4] at hp₁_def
  have hlog_le : Real.logb 2 (5 : ℝ) ≤ Real.logb 2 (#p₁.part) + (#p₁.coords : ℝ) := by
    linarith
  have hp₁_pos : (0 : ℝ) < #p₁.part := Nat.cast_pos.mpr (Finset.card_pos.mpr hp₁_ne)
  have hpow_eq : (#p₁.coords : ℝ) = Real.logb 2 ((2 : ℝ) ^ (#p₁.coords : ℕ)) := by
    rw [Real.logb_pow]
    norm_num
  rw [hpow_eq, ← Real.logb_mul hp₁_pos.ne' (by positivity)] at hlog_le
  have hnat_bound : 5 ≤ #p₁.part * 2 ^ #p₁.coords := by
    by_contra hlt
    have hlt_real : ((#p₁.part : ℝ) * (2 : ℝ) ^ #p₁.coords) < (5 : ℝ) := by
      exact_mod_cast (by omega : #p₁.part * 2 ^ #p₁.coords < 5)
    have hlog_lt := Real.logb_lt_logb (b := (2 : ℝ)) (by norm_num) (by positivity) hlt_real
    linarith
  have hcard_le_one : ∀ a : Fin 4, #(X.filter fun x : Fin 2 → Fin 4 ↦ x 1 = a) ≤ 2 := by
    intro a; fin_cases a <;> decide
  have hcard_le_zero : ∀ a : Fin 4, a ≠ 0 →
      #(X.filter fun x : Fin 2 → Fin 4 ↦ x 0 = a) ≤ 2 := by
    intro a ha
    fin_cases a
    · exact absurd rfl ha
    · decide
    · decide
    · decide
  have hp₁_sub_eq : ∀ i ∈ p₁.coords,
      p₁.part ⊆ X.filter fun x ↦ x i = p₁.assign i := by
    intro i hi x hx
    exact Finset.mem_filter.mpr ⟨hp₁_sub hx, hp₁_fix x hx i hi⟩
  have h4pow : ((4 : ℝ) ^ (1 / 2 : ℝ)) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hcoords_ne0 : #p₁.coords ≠ 0 := by
    intro hc0
    rw [Finset.card_eq_zero] at hc0
    have hp₁_ge5 : 5 ≤ #p₁.part := by simpa [hc0] using hnat_bound
    have hp₁_eq : p₁.part = X :=
      Finset.eq_of_subset_of_card_le hp₁_sub (by omega)
    rw [hc0, sdiff_empty] at hp₁_dense
    dsimp only [IsGammaDense] at hp₁_dense
    rw [PaperLib.CommunicationComplexity.isGammaDense_flatProjPMF_iff_isDense hp₁_ne] at hp₁_dense
    have hviol := hp₁_dense {0} (Finset.subset_univ _) (Finset.singleton_nonempty _) ![0, 0]
    simp only [Nat.cast_ofNat] at hviol
    rw [hp₁_eq, hX_card, Finset.card_singleton, pow_one, h4pow] at hviol
    have hfilt0 : #(X.filter fun x : Fin 2 → Fin 4 ↦ ∀ i ∈ ({0} : Finset (Fin 2)),
        x i = ![0, 0] i) = 3 := by decide
    rw [hfilt0] at hviol
    norm_num at hviol
  have hcoords_ne2 : #p₁.coords ≠ 2 := by
    intro hc2
    have hcoords_eq : p₁.coords = J :=
      Finset.eq_of_subset_of_card_le hp₁_coords (by omega)
    have hp₁_le1 : #p₁.part ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      funext i
      have hi : i ∈ p₁.coords := hcoords_eq ▸ Finset.mem_univ i
      exact (hp₁_fix x hx i hi).trans (hp₁_fix y hy i hi).symm
    rw [hc2] at hnat_bound
    omega
  have hcoords_card1 : #p₁.coords = 1 := by omega
  have hp₁_ge3 : 3 ≤ #p₁.part := by
    rw [hcoords_card1, pow_one] at hnat_bound
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcoords_card1
  have hc0 : c = 0 := by
    fin_cases c
    · rfl
    · have hsub := hp₁_sub_eq 1 (by simp [hc])
      have hle := Finset.card_le_card hsub
      have h2 := hcard_le_one (p₁.assign 1)
      omega
  have hcoords_eq0 : p₁.coords = {0} := hc.trans (by rw [hc0])
  have hass0 : p₁.assign 0 = 0 := by
    by_contra hne
    have hsub := hp₁_sub_eq 0 (by simp [hcoords_eq0])
    have hle := Finset.card_le_card hsub
    have h2 := hcard_le_zero (p₁.assign 0) hne
    omega
  have hX0_card : #(X.filter fun x : Fin 2 → Fin 4 ↦ x 0 = 0) = 3 := by decide
  have hX0_eq : X.filter (fun x : Fin 2 → Fin 4 ↦ x 0 = 0) = {![0, 0], ![0, 1], ![0, 2]} := by
    decide
  have hsub0 : p₁.part ⊆ X.filter fun x ↦ x 0 = 0 := by
    have h1 := hp₁_sub_eq 0 (by simp [hcoords_eq0])
    simpa [hass0] using h1
  have hp₁_eq_set : p₁.part = {![0, 0], ![0, 1], ![0, 2]} := by
    rw [← hX0_eq]
    exact Finset.eq_of_subset_of_card_le hsub0 (by omega)
  have hJdiff : J \ p₁.coords = {1} := by
    rw [hcoords_eq0]
    decide
  have hXdiff : X \ p₁.part = {![1, 0], ![1, 1]} := by
    rw [hp₁_eq_set]
    decide
  have hXdiff_ne : (X \ p₁.part).Nonempty := by rw [hXdiff]; simp
  have hno : ∀ I ⊆ J \ p₁.coords, ∀ α : Fin 2 → Fin 4,
      ¬ Cslib.Communication.Lifting.Violates ((4 : ℝ) ^ (1 / 2 : ℝ)) (X \ p₁.part) I α := by
    intro I hI α hv
    rw [hJdiff, Finset.subset_singleton_iff] at hI
    rw [hXdiff] at hv
    dsimp only [Cslib.Communication.Lifting.Violates, Cslib.Communication.Lifting.agreeOn] at hv
    rw [h4pow] at hv
    have hcard2 : #({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 4)) = 2 := by decide
    rcases hI with rfl | rfl
    · simp only [Finset.card_empty, pow_zero, mul_one, Nat.cast_lt] at hv
      have hle : #(({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 4)).filter
          fun x ↦ ∀ i ∈ (∅ : Finset (Fin 2)), x i = α i) ≤
          #({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 4)) :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [hcard2] at hle
      omega
    · have hle1 : #(({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 4)).filter
          fun x ↦ ∀ i ∈ ({1} : Finset (Fin 2)), x i = α i) ≤ 1 := by
        have ha : ∀ a : Fin 4, #(({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 4)).filter
            fun x ↦ x 1 = a) ≤ 1 := by
          intro a; fin_cases a <;> decide
        simpa using ha (α 1)
      rw [Finset.card_singleton, pow_one, hcard2] at hv
      have hnat : 2 < #(({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 4)).filter
          fun x ↦ ∀ i ∈ ({1} : Finset (Fin 2)), x i = α i) * 2 := by
        exact_mod_cast hv
      omega
  have hL₂ : PaperLib.CommunicationComplexity.greedyDensityPartition (1 / 2 : ℝ)
      (J \ p₁.coords) (X \ p₁.part) = [⟨∅, fun _ ↦ 0, X \ p₁.part⟩] :=
    PaperLib.CommunicationComplexity.greedyDensityPartition_eq_singleton_of_not_violates
      (1 / 2 : ℝ) (J \ p₁.coords) hXdiff_ne hno
  refine ⟨hcoords_eq0, hp₁_eq_set, ⟨∅, fun _ ↦ 0, X \ p₁.part⟩, hL₂, rfl, hXdiff_ne, ?_⟩
  rw [sdiff_empty]
  dsimp only [IsGammaDense]
  rw [PaperLib.CommunicationComplexity.isGammaDense_flatProjPMF_iff_isDense hXdiff_ne]
  intro hd
  have h1 := hd {0} (Finset.subset_univ _) (Finset.singleton_nonempty _) ![1, 0]
  simp only [Nat.cast_ofNat] at h1
  rw [hXdiff, Finset.card_singleton, pow_one, h4pow] at h1
  have hfilt : #(({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 4)).filter
      fun x ↦ ∀ i ∈ ({0} : Finset (Fin 2)), x i = ![1, 0] i) = 2 := by decide
  have hcard2 : #({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 4)) = 2 := by decide
  rw [hfilt, hcard2] at h1
  norm_num at h1

/-! ### 3. Communication Protocols, Fact 2.4, and Round Complexity -/

/-- Worst-case deterministic communication complexity `CC(Π) = depth(Π)`
(`Preliminaries.tex:82`). -/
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

/-- **Fact 2.4** (`Preliminaries.tex:78-80`): for every vertex `v` in protocol tree `Π`, the set
`Π_v` of input pairs reaching `v` is the combinatorial rectangle `X_v × Y_v`. -/
theorem fact_internal_vertex_rectangle {X Y Z : Type*} (prot : Protocol X Y Z) (v : List Bool) :
    {q : X × Y | PaperLib.CommunicationComplexity.reachesNode prot v q.1 q.2} =
      PaperLib.CommunicationComplexity.nodeAlice prot v ×ˢ
        PaperLib.CommunicationComplexity.nodeBob prot v :=
  PaperLib.CommunicationComplexity.setOf_reachesNode_eq_prod prot v

/-! ### 4. Section 3 Density Parameter `γ = 1 - 0.1 / log₂ n` and Numerical Bounds -/

/-- The density threshold exponent `γ = 1 - (1 / 10) / log₂ n` (`\gammavalue`, `macros.tex:23`,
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
