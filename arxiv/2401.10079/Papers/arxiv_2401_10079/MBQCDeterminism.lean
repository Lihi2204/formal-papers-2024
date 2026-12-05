module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac D. Smith, Hendrik Poulsen Nautrup,
   Hans J. Briegel, "Parity Quantum Computing as YZ-Plane Measurement-Based Quantum Computing",
   arXiv:2401.10079, https://arxiv.org/abs/2401.10079, DOI:
   https://doi.org/10.1103/PhysRevLett.132.220602. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10079.ParityCodes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# MBQC Determinism, Theorem 2, and Concrete 6-Qubit LHZ Witness

This module establishes the full Hilbert-space equivalence between uniformly and strongly
deterministic Pauli-corrected MBQC and generalized flow (Browne et al. 2007, Theorems 2 and 3;
`main.tex:273-288`), proves **Theorem 2 (`thm:MBQC_YZ_I_O`, `main.tex:238-239`)** of Isaac D. Smith,
Hendrik Poulsen Nautrup, and Hans J. Briegel, *Parity Quantum Computing as YZ-Plane
Measurement-Based Quantum Computing* (`arXiv:2401.10079`), transfers the Case-1 counterexamples from
gflow to Hilbert-space determinism, and provides an unconditional non-degenerate 6-qubit LHZ
triangle witness satisfying all main theorems jointly.

## Main definitions

* `Papers.«arxiv-2401.10079».PauliDeterministicStrategy` and
  `Papers.«arxiv-2401.10079».IsPauliDeterministicMBQC`: causal Pauli-correction strategies making
  MBQC on `(G, I, O, ω)` uniformly and strongly deterministic across all angles `α : ℝ` and all
  input states `ψ : QubitHilbert {q // q ∈ I}` (`main.tex:273-288`).
* `Papers.«arxiv-2401.10079».lhzThreeData` and `Papers.«arxiv-2401.10079».lhzThreeSpec`: the
  6-qubit LHZ triangle parity code (3 data qubits `{0, 1, 2}` and 3 pairwise parity qubits
  `{3, 4, 5}`).

## Main results

* `Papers.«arxiv-2401.10079».isPauliDeterministicMBQC_iff_hasGFlow`: Hilbert-space proof of
  Browne et al. (2007) Theorems 2 and 3 (`IsPauliDeterministicMBQC G I O ω ↔ HasGFlow G I O ω`)
  under standard Lean axioms.
* `Papers.«arxiv-2401.10079».theorem_MBQC_YZ_I_O_withoutInputEdges`,
  `Papers.«arxiv-2401.10079».theorem_MBQC_YZ_I_O_fixed_output`, and
  `Papers.«arxiv-2401.10079».theorem_MBQC_YZ_I_O_exists_output` (`thm:MBQC_YZ_I_O`,
  `main.tex:238-239`): sharp characterizations of deterministic `YZ`-plane MBQC in terms of
  bipartiteness with partition `I`.
* `Papers.«arxiv-2401.10079».counterexample_MBQC_YZ_distinct_IO` and
  `Papers.«arxiv-2401.10079».counterexample_MBQC_YZ_input_edge`: Hilbert-space counterexamples to
  the unqualified literal reading of `thm:MBQC_YZ_I_O` when `I ≠ O` or edges inside `I` are kept.
* `Papers.«arxiv-2401.10079».lhzThree_joint_witness`: unconditional non-degenerate 6-qubit LHZ
  triangle witness verifying connectedness, bipartiteness, local Clifford equivalence, gflow,
  deterministic MBQC, `2^3 = 8`-dimensional codespace, and single-layer parity/MBQC equality.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_10079

open Complex Finset Matrix InformationTheory.Coding
open scoped BigOperators

/-! ### 1. Arithmetic and single-qubit Pauli-projection helpers -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod2_sum (f : ZMod 2 → ℂ) : ∑ b : ZMod 2, f b = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma pauliOp_toLin_apply {V : Type*} [Fintype V] [DecidableEq V] (P : PauliOp V)
    (φ : QubitHilbert V) (u : V → ZMod 2) :
    (P.toLin φ).ofLp u =
      Complex.I ^ P.phase.val *
        (∏ q : V, (-1 : ℂ) ^ (P.zVec q * (u q + P.xVec q)).val) *
        φ.ofLp (u + P.xVec) := by
  rw [PauliOp.toLin_def, toEuclideanLin_apply]
  have hux : u = (u + P.xVec) + P.xVec := by
    ext q; simp [add_assoc, zmod2_add_self]
  rw [Finset.sum_eq_single (u + P.xVec)]
  · rw [PauliOp.toMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h hux).elim)]
    rfl
  · intro w _ hw
    have hne : u ≠ w + P.xVec := by
      intro h
      apply hw
      rw [h]
      ext q; simp [add_assoc, zmod2_add_self]
    rw [PauliOp.toMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliOp_toLin_injective {V : Type*} [Fintype V] [DecidableEq V] (P : PauliOp V) :
    Function.Injective P.toLin := by
  intro ψ φ h
  have h1 : (P⁻¹ * P).toLin ψ = (P⁻¹ * P).toLin φ := by
    rw [PauliOp.toLin_mul, LinearMap.comp_apply, LinearMap.comp_apply, h]
  simpa using h1

private lemma extendSingle_self_all {V : Type*} [DecidableEq V] (v : V) (u : V → ZMod 2) :
    extendSingle v (fun w : {q : V // q ≠ v} ↦ u w.1) (u v) = u := by
  ext q
  by_cases hq : q = v
  · subst hq; simp
  · simp [hq]

private lemma projectSingle_eq_smul_add_smul {V : Type*} [DecidableEq V] (v : V)
    (bra : ZMod 2 → ℂ) (φ : QubitHilbert V) :
    projectSingle v bra φ =
      bra 0 • projectSingle v ketZero φ + bra 1 • projectSingle v ketOne φ := by
  ext y
  simp only [projectSingle_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, zmod2_sum, ketZero_zero, ketZero_one, ketOne_zero, ketOne_one, one_mul, zero_mul,
    add_zero, zero_add]

private lemma projectSingle_ketZero_apply {V : Type*} [DecidableEq V] (v : V)
    (φ : QubitHilbert V) (y : {w : V // w ≠ v} → ZMod 2) :
    (projectSingle v ketZero φ).ofLp y = φ.ofLp (extendSingle v y 0) := by
  simp [projectSingle_apply, zmod2_sum]

private lemma projectSingle_ketOne_apply {V : Type*} [DecidableEq V] (v : V)
    (φ : QubitHilbert V) (y : {w : V // w ≠ v} → ZMod 2) :
    (projectSingle v ketOne φ).ofLp y = φ.ofLp (extendSingle v y 1) := by
  simp [projectSingle_apply, zmod2_sum]

private lemma projectSingle_singleSitePauli {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (x₀ z₀ : ZMod 2) (bra : ZMod 2 → ℂ) (φ : QubitHilbert V) :
    projectSingle v bra ((PauliOp.mk 0 (Pi.single v x₀) (Pi.single v z₀)).toLin φ) =
      projectSingle v (bra ᵥ* singlePauliMat x₀ z₀) φ := by
  ext y
  simp only [projectSingle_apply, pauliOp_toLin_apply, Matrix.vecMul, dotProduct]
  have hterm : ∀ b : ZMod 2,
      Complex.I ^ (0 : ZMod 4).val *
        (∏ q : V, (-1 : ℂ) ^
          ((Pi.single v z₀ : V → ZMod 2) q *
            (extendSingle v y b q + (Pi.single v x₀ : V → ZMod 2) q)).val) *
        φ.ofLp (extendSingle v y b + Pi.single v x₀) =
        ∑ b' : ZMod 2, singlePauliMat x₀ z₀ b b' * φ.ofLp (extendSingle v y b') := by
    intro b
    have hprod :
        (∏ q : V, (-1 : ℂ) ^
            ((Pi.single v z₀ : V → ZMod 2) q *
              (extendSingle v y b q + (Pi.single v x₀ : V → ZMod 2) q)).val) =
          (-1 : ℂ) ^ (z₀ * (b + x₀)).val := by
      rw [Finset.prod_eq_single v]
      · simp
      · intro q _ hqv; simp [Pi.single_eq_of_ne hqv]
      · intro h; exact (h (Finset.mem_univ v)).elim
    have hext : extendSingle v y b + Pi.single v x₀ = extendSingle v y (b + x₀) := by
      ext q
      by_cases hq : q = v
      · subst hq; simp
      · simp [hq]
    rw [ZMod.val_zero, pow_zero, one_mul, hprod, hext]
    rw [Finset.sum_eq_single (b + x₀)]
    · have hbb : b = (b + x₀) + x₀ := by simp [add_assoc, zmod2_add_self]
      rw [singlePauliMat_apply, ite_eq_left_iff.mpr (fun h ↦ (h hbb).elim)]
    · intro b' _ hb'
      have hne : b ≠ b' + x₀ := by
        intro h
        apply hb'
        rw [h, add_assoc, zmod2_add_self, add_zero]
      rw [singlePauliMat_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  trans ∑ b : ZMod 2, bra b *
      ∑ b' : ZMod 2, singlePauliMat x₀ z₀ b b' * φ.ofLp (extendSingle v y b')
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hterm b]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring

/-- Projective contraction against `⟨-_{α, p}|` equals `planeFlipSign p` times contraction against
`⟨+_{α, p}|` after applying `planeFlipPauli p v` (`main.tex:273`). -/
theorem projectSingle_bra_planeFlip {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (p : MeasurementPlane) (α : ℝ) (φ : QubitHilbert V) :
    projectSingle v (star (blochPlaneKet p α 1)) φ =
      planeFlipSign p •
        projectSingle v (star (blochPlaneKet p α 0)) ((planeFlipPauli p v).toLin φ) := by
  have hsmul : ∀ (c : ℂ) (bra : ZMod 2 → ℂ),
      projectSingle v (c • bra) φ = c • projectSingle v bra φ := by
    intro c bra; ext y
    simp only [projectSingle_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul, Finset.mul_sum,
      mul_assoc]
  rw [bra_blochPlaneKet_one_eq, hsmul]
  congr 1
  cases p with
  | XY =>
    have hF : planeFlipPauli .XY v = PauliOp.mk 0 (Pi.single v 0) (Pi.single v 1) := by
      ext q <;> simp [PauliOp.pauliZ_def]
    rw [hF, projectSingle_singleSitePauli]
  | XZ =>
    rw [planeFlipPauli_xz, projectSingle_singleSitePauli]
  | YZ =>
    have hF : planeFlipPauli .YZ v = PauliOp.mk 0 (Pi.single v 1) (Pi.single v 0) := by
      ext q <;> simp [PauliOp.pauliX_def]
    rw [hF, projectSingle_singleSitePauli]

private def restrictPauli {V : Type*} (C : PauliOp V) (v : V) : PauliOp {w : V // w ≠ v} :=
  ⟨C.phase, fun w ↦ C.xVec w.1, fun w ↦ C.zVec w.1⟩

private lemma projectSingle_pauli_notMem_support {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (C : PauliOp V) (hv : v ∉ C.support) (bra : ZMod 2 → ℂ) (φ : QubitHilbert V) :
    projectSingle v bra (C.toLin φ) = (restrictPauli C v).toLin (projectSingle v bra φ) := by
  rw [PauliOp.mem_support_iff] at hv
  push Not at hv
  obtain ⟨hx0, hz0⟩ := hv
  ext y
  rw [projectSingle_apply, pauliOp_toLin_apply, projectSingle_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pauliOp_toLin_apply]
  have hprod :
      (∏ q : V, (-1 : ℂ) ^ (C.zVec q * (extendSingle v y b q + C.xVec q)).val) =
        ∏ w : {q : V // q ≠ v},
          (-1 : ℂ) ^
            ((restrictPauli C v).zVec w * (y w + (restrictPauli C v).xVec w)).val := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun q ↦ q = v)]
    rw [Finset.prod_eq_one (fun q _ ↦ by rw [q.2, hz0, zero_mul, zmod2_val_zero, pow_zero]),
      one_mul]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp [restrictPauli, extendSingle_of_ne v y b w.2]
  have hext :
      extendSingle v y b + C.xVec = extendSingle v (y + (restrictPauli C v).xVec) b := by
    ext q
    by_cases hq : q = v
    · subst hq; simp [hx0]
    · simp [hq, restrictPauli]
  rw [hprod, hext]
  have hph : (restrictPauli C v).phase = C.phase := rfl
  rw [hph]
  ring

/-! ### 2. Uniform strong Pauli-deterministic MBQC and equivalence with gflow -/

/-- A causal Pauli-correction strategy making MBQC on `(G, I, O, ω)` uniformly and strongly
deterministic across all measurement angles `α : ℝ` and all input states `ψ : H_I`
(Browne et al. 2007, Theorems 2 and 3; `main.tex:273-288`). For each non-output vertex
`v ∈ V \ O`, a Pauli correction `corr v` supported strictly in the causal future (`lt v.1 w`)
compensates the negative measurement outcome `⟨-_{α, ω(v)}|` up to a unit global phase `c`. -/
@[ext]
structure PauliDeterministicStrategy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I O : Finset V) (ω : {v : V // v ∉ O} → MeasurementPlane) where
  /-- Strict partial order `<` on `V` encoding measurement causality. -/
  lt : V → V → Prop
  /-- `lt` is a strict partial order (irreflexive and transitive). -/
  isStrictOrder : IsStrictOrder V lt
  /-- Pauli correction operator applied on the causal future of `v` upon a negative outcome. -/
  corr : {v : V // v ∉ O} → PauliOp V
  /-- Every qubit in the support of `corr v` lies strictly in the causal future of `v`. -/
  corr_causal : ∀ (v : {v : V // v ∉ O}), ∀ w ∈ (corr v).support, lt v.1 w
  /-- Uniform strong determinism: for every `v ∉ O` and measurement angle `α ∈ ℝ`, there is a
  unit global phase `c` such that applying `corr v` maps the positive-outcome branch onto the
  negative-outcome branch for every graph state with input `|G_ψ⟩`. -/
  corrects : ∀ (v : {v : V // v ∉ O}) (α : ℝ), ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ ψ : QubitHilbert {q : V // q ∈ I},
      projectSingle v.1 (star (blochPlaneKet (ω v) α 1)) (graphStateWithInput G I ψ) =
        c • projectSingle v.1 (star (blochPlaneKet (ω v) α 0))
          ((corr v).toLin (graphStateWithInput G I ψ))

/-- Predicate asserting that `(G, I, O, ω)` admits a uniformly and strongly deterministic
Pauli-corrected MBQC strategy (`thm:MBQC_YZ_I_O`, `main.tex:238, 288`). -/
def IsPauliDeterministicMBQC {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I O : Finset V) (ω : {v : V // v ∉ O} → MeasurementPlane) : Prop :=
  Nonempty (PauliDeterministicStrategy G I O ω)

/-- **Forward direction (Browne et al. 2007, Theorem 2; `main.tex:288`)**: every generalized flow
on `(G, I, O, ω)` induces a uniformly and strongly deterministic causal Pauli-correction strategy
on `(graphStateWithInput G I)`. -/
theorem hasGFlow_imp_isPauliDeterministicMBQC {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I O : Finset V) (ω : {v : V // v ∉ O} → MeasurementPlane)
    (hgf : HasGFlow G I O ω) : IsPauliDeterministicMBQC G I O ω := by
  classical
  obtain ⟨f⟩ := (hasGFlow_iff_nonempty G I O ω).mp hgf
  have hstab : ∀ v : {q : V // q ∉ O}, ∃ S ∈ (graphCode G I).stabilizer,
      (∀ q, S.xVec q = 1 ↔ q ∈ f.g v) ∧
      (∀ q, S.zVec q = 1 ↔ q ∈ oddNeighborhood G (f.g v)) := by
    intro v
    let w : V → ZMod 2 × ZMod 2 := fun q ↦
      (if q ∈ f.g v then 1 else 0, if q ∈ oddNeighborhood G (f.g v) then 1 else 0)
    have hw : w ∈ (graphCode G I).symplecticSubspace := by
      rw [mem_graphCode_symplecticSubspace_iff]
      refine ⟨f.g v, f.g_subset v, fun q ↦ ?_, fun q ↦ ?_⟩
      · simp [w]
      · simp [w]
    rw [StabilizerCode.mem_symplecticSubspace_iff] at hw
    obtain ⟨S, hS_mem, hSw⟩ := hw
    refine ⟨S, hS_mem, fun q ↦ ?_, fun q ↦ ?_⟩
    · have hq := congrArg (fun f ↦ (f q).1) hSw
      simp only [PauliOp.symplecticVec_apply, w] at hq
      rw [hq]; simp
    · have hq := congrArg (fun f ↦ (f q).2) hSw
      simp only [PauliOp.symplecticVec_apply, w] at hq
      rw [hq]; simp
  choose S hS_mem hSx hSz using hstab
  refine ⟨{
    lt := f.lt
    isStrictOrder := f.isStrictOrder
    corr := fun v ↦ planeFlipPauli (ω v) v.1 * S v
    corr_causal := fun v w hw ↦ by
      rw [PauliOp.mem_support_iff, PauliOp.xVec_mul, PauliOp.zVec_mul, Pi.add_apply,
        Pi.add_apply] at hw
      by_cases hweq : w = v.1
      · subst hweq
        exfalso
        cases hω : ω v with
        | XY =>
          obtain ⟨hng, hodd⟩ := f.cond_xy v hω
          have hSx0 : (S v).xVec v.1 = 0 :=
            (zmod2_cases _).resolve_right (fun h ↦ hng ((hSx v v.1).mp h))
          have hSz1 : (S v).zVec v.1 = 1 := (hSz v v.1).mpr hodd
          simp [hω, hSx0, hSz1, zmod2_one_add_one] at hw
        | XZ =>
          obtain ⟨hg, hodd⟩ := f.cond_xz v hω
          have hSx1 : (S v).xVec v.1 = 1 := (hSx v v.1).mpr hg
          have hSz1 : (S v).zVec v.1 = 1 := (hSz v v.1).mpr hodd
          simp [hω, hSx1, hSz1, zmod2_one_add_one] at hw
        | YZ =>
          obtain ⟨hg, hnodd⟩ := f.cond_yz v hω
          have hSx1 : (S v).xVec v.1 = 1 := (hSx v v.1).mpr hg
          have hSz0 : (S v).zVec v.1 = 0 :=
            (zmod2_cases _).resolve_right (fun h ↦ hnodd ((hSz v v.1).mp h))
          simp [hω, hSx1, hSz0, zmod2_one_add_one] at hw
      · have hFx0 : (planeFlipPauli (ω v) v.1).xVec w = 0 := by
          cases ω v <;> simp [Pi.single_eq_of_ne hweq]
        have hFz0 : (planeFlipPauli (ω v) v.1).zVec w = 0 := by
          cases ω v <;> simp [Pi.single_eq_of_ne hweq]
        rw [hFx0, hFz0, zero_add, zero_add] at hw
        rcases hw with hxne | hzne
        · have hx1 : (S v).xVec w = 1 := (zmod2_cases _).resolve_left hxne
          exact f.cond_g v w ((hSx v w).mp hx1) hweq
        · have hz1 : (S v).zVec w = 1 := (zmod2_cases _).resolve_left hzne
          exact f.cond_odd v w ((hSz v w).mp hz1) hweq
    corrects := fun v α ↦ by
      refine ⟨planeFlipSign (ω v), ?_, fun ψ ↦ ?_⟩
      · cases ω v <;> simp
      · rw [projectSingle_bra_planeFlip]
        have hSψ : (S v).toLin (graphStateWithInput G I ψ) = graphStateWithInput G I ψ :=
          (StabilizerCode.mem_codeSubspace_iff.mp (graphStateWithInput_mem_codeSubspace G I ψ))
            (S v) (hS_mem v)
        rw [PauliOp.toLin_mul, LinearMap.comp_apply, hSψ]
  }⟩

/-! ### 3. Backward direction (Browne et al. 2007, Theorem 3) -/

private lemma star_blochPlaneKet_xy_zero :
    star (blochPlaneKet .XY 0 0) = ((Real.sqrt 2 : ℂ)⁻¹) • (fun _ ↦ 1) ∧
    star (blochPlaneKet .XY 0 1) = ((Real.sqrt 2 : ℂ)⁻¹) • (fun b ↦ if b = 0 then 1 else -1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  constructor <;> (ext b; rcases zmod2_cases b with rfl | rfl <;>
    simp [blochPlaneKet_xy, h10, zmod2_val_one])

private lemma star_blochPlaneKet_xz_zero :
    star (blochPlaneKet .XZ 0 0) = ketZero ∧
    star (blochPlaneKet .XZ 0 1) = ketOne := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  constructor <;> (ext b; rcases zmod2_cases b with rfl | rfl <;>
    simp [blochPlaneKet_xz, h10])

private lemma star_blochPlaneKet_yz_zero :
    star (blochPlaneKet .YZ 0 0) = ketZero ∧
    star (blochPlaneKet .YZ 0 1) = ketOne := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  constructor <;> (ext b; rcases zmod2_cases b with rfl | rfl <;>
    simp [blochPlaneKet_yz, h10])

private lemma star_blochPlaneKet_xy_pi :
    star (blochPlaneKet .XY Real.pi 0) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (fun b ↦ if b = 0 then 1 else -1) ∧
    star (blochPlaneKet .XY Real.pi 1) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (fun _ ↦ 1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hexp_pi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  constructor <;> (ext b; rcases zmod2_cases b with rfl | rfl <;>
    simp [blochPlaneKet_xy, hexp_pi, h10, zmod2_val_one])

private lemma star_blochPlaneKet_xz_pi :
    star (blochPlaneKet .XZ Real.pi 0) = ketOne ∧
    star (blochPlaneKet .XZ Real.pi 1) = -ketZero := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  constructor <;> (ext b; rcases zmod2_cases b with rfl | rfl <;>
    simp [blochPlaneKet_xz, h10, Real.cos_pi_div_two, Real.sin_pi_div_two])

private lemma star_blochPlaneKet_yz_pi :
    star (blochPlaneKet .YZ Real.pi 0) = (-Complex.I) • ketOne ∧
    star (blochPlaneKet .YZ Real.pi 1) = (-Complex.I) • ketZero := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  constructor <;> (ext b; rcases zmod2_cases b with rfl | rfl <;>
    simp [blochPlaneKet_yz, h10, Real.cos_pi_div_two, Real.sin_pi_div_two])

private lemma star_blochPlaneKet_xy_pi_div_two :
    star (blochPlaneKet .XY (Real.pi / 2) 0) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (fun b ↦ if b = 0 then 1 else -Complex.I) ∧
    star (blochPlaneKet .XY (Real.pi / 2) 1) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (fun b ↦ if b = 0 then 1 else Complex.I) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  constructor <;> (ext b; rcases zmod2_cases b with rfl | rfl <;>
    simp [blochPlaneKet_xy, h10, zmod2_val_one])

private lemma star_blochPlaneKet_xz_pi_div_two :
    star (blochPlaneKet .XZ (Real.pi / 2) 0) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (fun _ ↦ 1) ∧
    star (blochPlaneKet .XZ (Real.pi / 2) 1) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (fun b ↦ if b = 0 then -1 else 1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hdiv4 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  constructor <;> (ext b; rcases zmod2_cases b with rfl | rfl <;>
    simp [blochPlaneKet_xz, h10, hdiv4, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Complex.conj_ofReal])

private lemma star_blochPlaneKet_yz_pi_div_two :
    star (blochPlaneKet .YZ (Real.pi / 2) 0) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (fun b ↦ if b = 0 then 1 else -Complex.I) ∧
    star (blochPlaneKet .YZ (Real.pi / 2) 1) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (fun b ↦ if b = 0 then -Complex.I else 1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hdiv4 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  constructor <;> (ext b; rcases zmod2_cases b with rfl | rfl <;>
    simp [blochPlaneKet_yz, h10, hdiv4, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Complex.conj_ofReal, mul_comm])

private lemma eq_zero_of_projectSingle_zero_pi {V : Type*} [DecidableEq V] (v : V)
    (p : MeasurementPlane) (η : QubitHilbert V)
    (h0 : projectSingle v (star (blochPlaneKet p 0 0)) η = 0)
    (hpi : projectSingle v (star (blochPlaneKet p Real.pi 0)) η = 0) : η = 0 := by
  have hinv_sqrt_ne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hy : ∀ (y : {w : V // w ≠ v} → ZMod 2),
      η.ofLp (extendSingle v y 0) = 0 ∧ η.ofLp (extendSingle v y 1) = 0 := by
    intro y
    have h0y : (projectSingle v (star (blochPlaneKet p 0 0)) η).ofLp y = 0 := by rw [h0]; rfl
    have hpiy : (projectSingle v (star (blochPlaneKet p Real.pi 0)) η).ofLp y = 0 := by
      rw [hpi]; rfl
    cases p with
    | XY =>
      rw [star_blochPlaneKet_xy_zero.1, projectSingle_apply, zmod2_sum] at h0y
      rw [star_blochPlaneKet_xy_pi.1, projectSingle_apply, zmod2_sum] at hpiy
      simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte, h10, mul_one, mul_neg_one] at h0y hpiy
      have ha : η.ofLp (extendSingle v y 0) + η.ofLp (extendSingle v y 1) = 0 := by
        apply mul_left_cancel₀ hinv_sqrt_ne
        linear_combination h0y
      have hb : η.ofLp (extendSingle v y 0) - η.ofLp (extendSingle v y 1) = 0 := by
        apply mul_left_cancel₀ hinv_sqrt_ne
        linear_combination hpiy
      constructor
      · have h2 : (2 : ℂ) * η.ofLp (extendSingle v y 0) = 0 := by linear_combination ha + hb
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      · have h2 : (2 : ℂ) * η.ofLp (extendSingle v y 1) = 0 := by linear_combination ha - hb
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    | XZ =>
      rw [star_blochPlaneKet_xz_zero.1, projectSingle_ketZero_apply] at h0y
      rw [star_blochPlaneKet_xz_pi.1, projectSingle_ketOne_apply] at hpiy
      exact ⟨h0y, hpiy⟩
    | YZ =>
      rw [star_blochPlaneKet_yz_zero.1, projectSingle_ketZero_apply] at h0y
      rw [star_blochPlaneKet_yz_pi.1, projectSingle_apply, zmod2_sum] at hpiy
      simp only [Pi.smul_apply, smul_eq_mul, ketOne_zero, ketOne_one, mul_zero, zero_mul,
        zero_add, mul_one] at hpiy
      have h1 : η.ofLp (extendSingle v y 1) = 0 :=
        (mul_eq_zero.mp hpiy).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
      exact ⟨h0y, h1⟩
  ext u
  have hu := extendSingle_self_all v u
  rw [← hu]
  rcases zmod2_cases (u v) with hb | hb <;> rw [hb]
  · exact (hy _).1
  · exact (hy _).2

private lemma phase_eq_of_corrects {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I O : Finset V) (ω : {v : V // v ∉ O} → MeasurementPlane)
    (strat : PauliDeterministicStrategy G I O ω) (v : {v : V // v ∉ O}) :
    ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧
      (∀ ψ : QubitHilbert {q : V // q ∈ I},
        projectSingle v.1 (star (blochPlaneKet (ω v) 0 1)) (graphStateWithInput G I ψ) =
          c₀ • projectSingle v.1 (star (blochPlaneKet (ω v) 0 0))
            ((strat.corr v).toLin (graphStateWithInput G I ψ))) ∧
      (∀ ψ : QubitHilbert {q : V // q ∈ I},
        projectSingle v.1 (star (blochPlaneKet (ω v) Real.pi 1)) (graphStateWithInput G I ψ) =
          c₀ • projectSingle v.1 (star (blochPlaneKet (ω v) Real.pi 0))
            ((strat.corr v).toLin (graphStateWithInput G I ψ))) := by
  classical
  obtain ⟨c0, hc0_norm, hc0⟩ := strat.corrects v 0
  obtain ⟨cpi, hcpi_norm, hcpi⟩ := strat.corrects v Real.pi
  obtain ⟨chalf, hchalf_norm, hchalf⟩ := strat.corrects v (Real.pi / 2)
  have hc0_ne : c0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hc0_norm; norm_num at hc0_norm
  have hchalf_ne : chalf ≠ 0 := by
    intro h; rw [h, norm_zero] at hchalf_norm; norm_num at hchalf_norm
  have hv_notSupp : v.1 ∉ (strat.corr v).support := fun h ↦
    strat.isStrictOrder.irrefl v.1 (strat.corr_causal v v.1 h)
  let C' : PauliOp {w : V // w ≠ v.1} := restrictPauli (strat.corr v) v.1
  have hC'_inj : Function.Injective C'.toLin := pauliOp_toLin_injective C'
  have hfac_ne : (((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {q : V // q ∉ I})) ≠ 0 :=
    pow_ne_zero _
      (inv_ne_zero (by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))))
  have hinv_sqrt_ne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  have hsqrt_half_ne : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
      (by norm_num : (2 : ℝ) ≠ 0)
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have heq_c : c0 = cpi := by
    have hrel : ∀ (ψ : QubitHilbert {q : V // q ∈ I}),
        let φ₀ := projectSingle v.1 ketZero (graphStateWithInput G I ψ)
        let φ₁ := projectSingle v.1 ketOne (graphStateWithInput G I ψ)
        let χ₀ := C'.toLin φ₀
        let χ₁ := C'.toLin φ₁
        match ω v with
        | .XY =>
            φ₀ - φ₁ = c0 • (χ₀ + χ₁) ∧
            φ₀ + φ₁ = cpi • (χ₀ - χ₁) ∧
            φ₀ + Complex.I • φ₁ = chalf • (χ₀ - Complex.I • χ₁)
        | .XZ =>
            φ₁ = c0 • χ₀ ∧
            -φ₀ = cpi • χ₁ ∧
            -φ₀ + φ₁ = chalf • (χ₀ + χ₁)
        | .YZ =>
            φ₁ = c0 • χ₀ ∧
            φ₀ = cpi • χ₁ ∧
            (-Complex.I) • φ₀ + φ₁ = chalf • (χ₀ - Complex.I • χ₁) := by
      intro ψ
      dsimp only
      have h0 := hc0 ψ
      have hpi := hcpi ψ
      have hhalf := hchalf ψ
      rw [projectSingle_pauli_notMem_support v.1 (strat.corr v) hv_notSupp] at h0 hpi hhalf
      cases hω : ω v with
      | XY =>
        rw [hω] at h0 hpi hhalf
        rw [projectSingle_eq_smul_add_smul v.1 (star (blochPlaneKet .XY 0 1)),
          projectSingle_eq_smul_add_smul v.1 (star (blochPlaneKet .XY 0 0))] at h0
        rw [projectSingle_eq_smul_add_smul v.1 (star (blochPlaneKet .XY Real.pi 1)),
          projectSingle_eq_smul_add_smul v.1 (star (blochPlaneKet .XY Real.pi 0))] at hpi
        rw [projectSingle_eq_smul_add_smul v.1 (star (blochPlaneKet .XY (Real.pi / 2) 1)),
          projectSingle_eq_smul_add_smul v.1 (star (blochPlaneKet .XY (Real.pi / 2) 0))] at hhalf
        obtain ⟨e00, e01⟩ := star_blochPlaneKet_xy_zero
        obtain ⟨ep0, ep1⟩ := star_blochPlaneKet_xy_pi
        obtain ⟨eh0, eh1⟩ := star_blochPlaneKet_xy_pi_div_two
        rw [e00, e01] at h0
        rw [ep0, ep1] at hpi
        rw [eh0, eh1] at hhalf
        simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte, h10, mul_one, mul_neg_one, neg_smul,
          map_add, map_smul, map_neg, smul_add, smul_neg] at h0 hpi hhalf
        refine ⟨?_, ?_, ?_⟩
        · apply smul_right_injective (QubitHilbert {w : V // w ≠ v.1}) hinv_sqrt_ne
          dsimp only
          rw [smul_sub, smul_comm, smul_add]
          simpa [sub_eq_add_neg, smul_add, smul_smul, mul_comm] using h0
        · apply smul_right_injective (QubitHilbert {w : V // w ≠ v.1}) hinv_sqrt_ne
          dsimp only
          rw [smul_add, smul_comm, smul_sub]
          simpa [sub_eq_add_neg, smul_add, smul_smul, mul_comm] using hpi
        · apply smul_right_injective (QubitHilbert {w : V // w ≠ v.1}) hinv_sqrt_ne
          dsimp only
          simpa [sub_eq_add_neg, smul_add, smul_neg, smul_smul, mul_assoc, mul_comm,
            mul_left_comm] using hhalf
      | XZ =>
        rw [hω] at h0 hpi hhalf
        obtain ⟨e00, e01⟩ := star_blochPlaneKet_xz_zero
        obtain ⟨ep0, ep1⟩ := star_blochPlaneKet_xz_pi
        obtain ⟨eh0, eh1⟩ := star_blochPlaneKet_xz_pi_div_two
        rw [e00, e01] at h0
        rw [ep0, ep1] at hpi
        have hpi' : -projectSingle v.1 ketZero (graphStateWithInput G I ψ) =
            cpi • C'.toLin (projectSingle v.1 ketOne (graphStateWithInput G I ψ)) := by
          have hneg : projectSingle v.1 (-ketZero) (graphStateWithInput G I ψ) =
              -projectSingle v.1 ketZero (graphStateWithInput G I ψ) := by
            ext y; simp [projectSingle_apply, Finset.sum_neg_distrib]
          rwa [hneg] at hpi
        rw [projectSingle_eq_smul_add_smul v.1 (star (blochPlaneKet .XZ (Real.pi / 2) 1)),
          projectSingle_eq_smul_add_smul v.1 (star (blochPlaneKet .XZ (Real.pi / 2) 0))] at hhalf
        rw [eh0, eh1] at hhalf
        simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte, h10, mul_one, mul_neg_one, neg_smul,
          map_add, map_smul, smul_add] at hhalf
        refine ⟨h0, hpi', ?_⟩
        apply smul_right_injective (QubitHilbert {w : V // w ≠ v.1}) hsqrt_half_ne
        dsimp only
        rw [smul_add, smul_neg, smul_comm, smul_add]
        simpa [smul_add, smul_smul, mul_comm] using hhalf
      | YZ =>
        rw [hω] at h0 hpi hhalf
        obtain ⟨e00, e01⟩ := star_blochPlaneKet_yz_zero
        obtain ⟨ep0, ep1⟩ := star_blochPlaneKet_yz_pi
        obtain ⟨eh0, eh1⟩ := star_blochPlaneKet_yz_pi_div_two
        rw [e00, e01] at h0
        rw [ep0, ep1] at hpi
        have hpi' : projectSingle v.1 ketZero (graphStateWithInput G I ψ) =
            cpi • C'.toLin (projectSingle v.1 ketOne (graphStateWithInput G I ψ)) := by
          have hsm : ∀ (bra : ZMod 2 → ℂ),
              projectSingle v.1 ((-Complex.I) • bra) (graphStateWithInput G I ψ) =
                (-Complex.I) • projectSingle v.1 bra (graphStateWithInput G I ψ) := by
            intro bra; ext y
            simp only [projectSingle_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul,
              Finset.mul_sum, mul_assoc]
          rw [hsm, hsm, map_smul, smul_comm] at hpi
          exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) hpi
        rw [projectSingle_eq_smul_add_smul v.1 (star (blochPlaneKet .YZ (Real.pi / 2) 1)),
          projectSingle_eq_smul_add_smul v.1 (star (blochPlaneKet .YZ (Real.pi / 2) 0))] at hhalf
        rw [eh0, eh1] at hhalf
        simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte, h10, mul_one, mul_neg, neg_smul,
          map_add, map_smul, map_neg, smul_add, smul_neg] at hhalf
        refine ⟨h0, hpi', ?_⟩
        apply smul_right_injective (QubitHilbert {w : V // w ≠ v.1}) hsqrt_half_ne
        dsimp only
        simpa [sub_eq_add_neg, smul_add, smul_neg, smul_smul, mul_assoc, mul_comm,
          mul_left_comm] using hhalf
    by_cases hvI : v.1 ∈ I
    · -- Case 1: `v ∈ I`. Test `ψ = |0⟩`: `φ₁ = 0` and `φ₀ ≠ 0`.
      let ψ0 : QubitHilbert {q : V // q ∈ I} := ket 0
      have hφ1 : projectSingle v.1 ketOne (graphStateWithInput G I ψ0) = 0 := by
        ext y
        rw [projectSingle_ketOne_apply, graphStateWithInput_apply]
        have hne : (fun i : {q : V // q ∈ I} ↦ extendSingle v.1 y 1 i.1) ≠ 0 := by
          intro h
          have hv1 := congrFun h ⟨v.1, hvI⟩
          simp at hv1
        simp [ψ0, hne]
      have hφ0_ne : projectSingle v.1 ketZero (graphStateWithInput G I ψ0) ≠ 0 := by
        intro h0
        have hval := congrArg (fun f : QubitHilbert {w : V // w ≠ v.1} ↦ f.ofLp 0) h0
        rw [projectSingle_ketZero_apply, graphStateWithInput_apply] at hval
        have hext0 : extendSingle v.1 (0 : {w : V // w ≠ v.1} → ZMod 2) 0 = 0 := by
          ext q; by_cases hq : q = v.1 <;> simp [hq]
        have hprod1 :
            (∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset, edgePhase (0 : V → ZMod 2) e) =
              1 := by
          refine Finset.prod_eq_one fun e _ ↦ ?_
          induction e using Sym2.ind with | _ a b => simp
        rw [hext0, hprod1, one_mul] at hval
        have hpsi : ψ0.ofLp (fun i : {q : V // q ∈ I} ↦ (0 : V → ZMod 2) i.1) = 1 := by
          change (ket 0).ofLp 0 = 1; simp
        rw [hpsi, mul_one] at hval
        exact hfac_ne hval
      have hχ0_ne : C'.toLin (projectSingle v.1 ketZero (graphStateWithInput G I ψ0)) ≠ 0 := by
        intro h
        exact hφ0_ne (hC'_inj (by rw [h, map_zero]))
      have hr := hrel ψ0
      cases hω : ω v with
      | XY =>
        rw [hω] at hr
        obtain ⟨h1, h2, _⟩ := hr
        rw [hφ1, map_zero, sub_zero, add_zero] at h1 h2
        have hdiff : (c0 - cpi) •
            C'.toLin (projectSingle v.1 ketZero (graphStateWithInput G I ψ0)) = 0 := by
          rw [sub_smul, ← h1, ← h2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hχ0_ne)
      | XZ =>
        rw [hω] at hr
        have h1 := hr.1
        rw [hφ1] at h1
        exact (((smul_eq_zero.mp h1.symm).resolve_left hc0_ne |> hχ0_ne)).elim
      | YZ =>
        rw [hω] at hr
        have h1 := hr.1
        rw [hφ1] at h1
        exact (((smul_eq_zero.mp h1.symm).resolve_left hc0_ne |> hχ0_ne)).elim
    · by_cases hadj : ∃ w₀ : V, G.Adj v.1 w₀
      · -- Case 3: `v ∉ I` and `v` has a neighbor `w₀`. Show `φ₀, φ₁` are linearly independent.
        obtain ⟨w₀, hw₀_adj⟩ := hadj
        have hw₀_ne : w₀ ≠ v.1 := (G.ne_of_adj hw₀_adj).symm
        let ψt : QubitHilbert {q : V // q ∈ I} :=
          if hw : w₀ ∈ I then ket 0 + ket (Pi.single ⟨w₀, hw⟩ 1) else ket 0
        let φ₀ := projectSingle v.1 ketZero (graphStateWithInput G I ψt)
        let φ₁ := projectSingle v.1 ketOne (graphStateWithInput G I ψt)
        have hψt_zero : ψt.ofLp 0 = 1 := by
          by_cases hw : w₀ ∈ I
          · simp only [ψt, hw, ↓reduceDIte, WithLp.ofLp_add, Pi.add_apply, ket_apply, ↓reduceIte]
            have hne : (0 : {q : V // q ∈ I} → ZMod 2) ≠ Pi.single ⟨w₀, hw⟩ 1 := by
              intro h
              have := congrFun h ⟨w₀, hw⟩
              simp at this
            simp [hne]
          · simp [ψt, hw]
        have hψt_single : ∀ (hw : w₀ ∈ I), ψt.ofLp (Pi.single ⟨w₀, hw⟩ 1) = 1 := by
          intro hw
          simp only [ψt, hw, ↓reduceDIte, WithLp.ofLp_add, Pi.add_apply, ket_apply, ↓reduceIte]
          have hne : (Pi.single ⟨w₀, hw⟩ 1 : {q : V // q ∈ I} → ZMod 2) ≠ 0 := by
            intro h
            have := congrFun h ⟨w₀, hw⟩
            simp at this
          simp [hne]
        have hprod_single : ∀ (q₀ : V),
            (∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset,
              edgePhase (Pi.single q₀ (1 : ZMod 2)) e) = 1 := by
          intro q₀
          refine Finset.prod_eq_one fun e he ↦ ?_
          induction e using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeFinset] at he
          have hab : a ≠ b := (withoutInputEdges G (I : Set V)).ne_of_adj he
          rw [edgePhase_mk]
          by_cases ha : a = q₀
          · subst ha
            have hb : b ≠ a := hab.symm
            simp [Pi.single_eq_of_ne hb]
          · simp [Pi.single_eq_of_ne ha]
        have hφ0_y0 : φ₀.ofLp 0 = ((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {q : V // q ∉ I}) := by
          rw [projectSingle_ketZero_apply, graphStateWithInput_apply]
          have hext0 : extendSingle v.1 (0 : {w : V // w ≠ v.1} → ZMod 2) 0 = 0 := by
            ext q; by_cases hq : q = v.1 <;> simp [hq]
          have hprod1 :
              (∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset,
                edgePhase (0 : V → ZMod 2) e) = 1 := by
            refine Finset.prod_eq_one fun e _ ↦ ?_
            induction e using Sym2.ind with | _ a b => simp
          rw [hext0, hprod1, one_mul]
          have hI0 : (fun i : {q : V // q ∈ I} ↦ (0 : V → ZMod 2) i.1) = 0 := rfl
          rw [hI0, hψt_zero, mul_one]
        have hφ1_y0 : φ₁.ofLp 0 = ((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {q : V // q ∉ I}) := by
          rw [projectSingle_ketOne_apply, graphStateWithInput_apply]
          have hext1 : extendSingle v.1 (0 : {w : V // w ≠ v.1} → ZMod 2) 1 = Pi.single v.1 1 := by
            ext q; by_cases hq : q = v.1
            · subst hq; simp
            · simp [hq]
          rw [hext1, hprod_single v.1, one_mul]
          have hI0 :
              (fun i : {q : V // q ∈ I} ↦ (Pi.single v.1 (1 : ZMod 2) : V → ZMod 2) i.1) = 0 := by
            ext i
            have hne : i.1 ≠ v.1 := fun h ↦ hvI (h ▸ i.2)
            simp [Pi.single_eq_of_ne hne]
          rw [hI0, hψt_zero, mul_one]
        let y₂ : {w : V // w ≠ v.1} → ZMod 2 := Pi.single ⟨w₀, hw₀_ne⟩ 1
        have hI_y2 : ∀ b : ZMod 2,
            ψt.ofLp (fun i : {q : V // q ∈ I} ↦ extendSingle v.1 y₂ b i.1) = 1 := by
          intro b
          by_cases hw : w₀ ∈ I
          · have hfun : (fun i : {q : V // q ∈ I} ↦ extendSingle v.1 y₂ b i.1) =
                Pi.single ⟨w₀, hw⟩ 1 := by
              ext i
              have hi_ne : i.1 ≠ v.1 := fun h ↦ hvI (h ▸ i.2)
              rw [extendSingle_of_ne v.1 y₂ b hi_ne]
              simp only [y₂, Pi.single_apply, Subtype.ext_iff]
            rw [hfun, hψt_single hw]
          · have hfun : (fun i : {q : V // q ∈ I} ↦ extendSingle v.1 y₂ b i.1) = 0 := by
              ext i
              have hi_ne : i.1 ≠ v.1 := fun h ↦ hvI (h ▸ i.2)
              have hiw : i.1 ≠ w₀ := fun h ↦ hw (h ▸ i.2)
              have hne2 : (⟨i.1, hi_ne⟩ : {w : V // w ≠ v.1}) ≠ ⟨w₀, hw₀_ne⟩ :=
                fun h ↦ hiw (congrArg Subtype.val h)
              simp [y₂, extendSingle_of_ne v.1 y₂ b hi_ne, Pi.single_eq_of_ne hne2]
            rw [hfun, hψt_zero]
        have hφ0_y2 : φ₀.ofLp y₂ = ((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {q : V // q ∉ I}) := by
          rw [projectSingle_ketZero_apply, graphStateWithInput_apply, hI_y2 0, mul_one]
          have hext : extendSingle v.1 y₂ 0 = Pi.single w₀ 1 := by
            ext q
            by_cases hqv : q = v.1
            · subst hqv; simp [Pi.single_eq_of_ne hw₀_ne.symm]
            · rw [extendSingle_of_ne v.1 y₂ 0 hqv]
              by_cases hqw : q = w₀
              · subst hqw; simp [y₂]
              · have hne : (⟨q, hqv⟩ : {w : V // w ≠ v.1}) ≠ ⟨w₀, hw₀_ne⟩ :=
                  fun h ↦ hqw (congrArg Subtype.val h)
                simp [y₂, Pi.single_eq_of_ne hqw, Pi.single_eq_of_ne hne]
          rw [hext, hprod_single w₀, one_mul]
        have hφ1_y2 :
            φ₁.ofLp y₂ = -(((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {q : V // q ∉ I})) := by
          rw [projectSingle_ketOne_apply, graphStateWithInput_apply, hI_y2 1, mul_one]
          have hedge_mem : s(v.1, w₀) ∈ (withoutInputEdges G (I : Set V)).edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, withoutInputEdges_adj]
            exact ⟨hw₀_adj, fun ⟨h, _⟩ ↦ hvI h⟩
          have hext_val : ∀ q : V,
              extendSingle v.1 y₂ 1 q = if q = v.1 ∨ q = w₀ then 1 else 0 := by
            intro q
            by_cases hqv : q = v.1
            · subst hqv; simp
            · rw [extendSingle_of_ne v.1 y₂ 1 hqv]
              by_cases hqw : q = w₀
              · subst hqw; simp [y₂]
              · simp [y₂, hqv, hqw, Subtype.ext_iff]
          have hprod_neg :
              (∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset,
                edgePhase (extendSingle v.1 y₂ 1) e) = -1 := by
            rw [Finset.prod_eq_single s(v.1, w₀)]
            · rw [edgePhase_mk, hext_val v.1, hext_val w₀]
              simp [zmod2_val_one]
            · intro e he hne
              induction e using Sym2.ind with | _ a b =>
              rw [SimpleGraph.mem_edgeFinset] at he
              have hab : a ≠ b := (withoutInputEdges G (I : Set V)).ne_of_adj he
              rw [edgePhase_mk, hext_val a, hext_val b]
              by_cases ha : a = v.1 ∨ a = w₀
              · by_cases hb : b = v.1 ∨ b = w₀
                · exfalso
                  apply hne
                  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                  · exact (hab rfl).elim
                  · rfl
                  · exact Sym2.eq_swap
                  · exact (hab rfl).elim
                · simp [ha, hb]
              · simp [ha]
            · intro h; exact (h hedge_mem).elim
          rw [hprod_neg, neg_one_mul]
        have hlin : ∀ a b : ℂ, a • C'.toLin φ₀ + b • C'.toLin φ₁ = 0 → a = 0 ∧ b = 0 := by
          intro a b hab
          have hab' : a • φ₀ + b • φ₁ = 0 := hC'_inj (by simpa [map_add, map_smul] using hab)
          have h0 := congrArg (fun f : QubitHilbert {w : V // w ≠ v.1} ↦ f.ofLp 0) hab'
          have h2 := congrArg (fun f : QubitHilbert {w : V // w ≠ v.1} ↦ f.ofLp y₂) hab'
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            WithLp.ofLp_zero, Pi.zero_apply, hφ0_y0, hφ1_y0, hφ0_y2, hφ1_y2] at h0 h2
          have hsum : a + b = 0 := by
            apply mul_right_cancel₀ hfac_ne; linear_combination h0
          have hdiff : a - b = 0 := by
            apply mul_right_cancel₀ hfac_ne; linear_combination h2
          constructor
          · have : (2 : ℂ) * a = 0 := by linear_combination hsum + hdiff
            exact (mul_eq_zero.mp this).resolve_left two_ne_zero
          · have : (2 : ℂ) * b = 0 := by linear_combination hsum - hdiff
            exact (mul_eq_zero.mp this).resolve_left two_ne_zero
        have hr := hrel ψt
        cases hω : ω v with
        | XY =>
          rw [hω] at hr
          obtain ⟨h1, h2, h3⟩ := hr
          have h2φ0 : (2 : ℂ) • φ₀ =
              (c0 + cpi) • C'.toLin φ₀ + (c0 - cpi) • C'.toLin φ₁ := by
            calc
              (2 : ℂ) • φ₀ = (φ₀ - φ₁) + (φ₀ + φ₁) := by rw [two_smul]; abel
              _ = c0 • (C'.toLin φ₀ + C'.toLin φ₁) + cpi • (C'.toLin φ₀ - C'.toLin φ₁) := by
                rw [h1, h2]
              _ = (c0 + cpi) • C'.toLin φ₀ + (c0 - cpi) • C'.toLin φ₁ := by
                rw [smul_add, smul_sub, add_smul, sub_smul]; abel
          have h2φ1 : (2 : ℂ) • φ₁ =
              (cpi - c0) • C'.toLin φ₀ - (c0 + cpi) • C'.toLin φ₁ := by
            calc
              (2 : ℂ) • φ₁ = (φ₀ + φ₁) - (φ₀ - φ₁) := by rw [two_smul]; abel
              _ = cpi • (C'.toLin φ₀ - C'.toLin φ₁) - c0 • (C'.toLin φ₀ + C'.toLin φ₁) := by
                rw [h1, h2]
              _ = (cpi - c0) • C'.toLin φ₀ - (c0 + cpi) • C'.toLin φ₁ := by
                rw [smul_add, smul_sub, add_smul, sub_smul]; abel
          have h3' : (2 : ℂ) • φ₀ + Complex.I • ((2 : ℂ) • φ₁) =
              (2 * chalf) • C'.toLin φ₀ - (2 * chalf * Complex.I) • C'.toLin φ₁ := by
            calc
              (2 : ℂ) • φ₀ + Complex.I • ((2 : ℂ) • φ₁)
                  = (2 : ℂ) • (φ₀ + Complex.I • φ₁) := by
                    rw [smul_add, smul_comm (2 : ℂ) Complex.I]
              _ = (2 : ℂ) • (chalf • (C'.toLin φ₀ - Complex.I • C'.toLin φ₁)) := by rw [h3]
              _ = (2 * chalf) • C'.toLin φ₀ - (2 * chalf * Complex.I) • C'.toLin φ₁ := by
                    rw [smul_smul, smul_sub, smul_smul]
          have hcomb : ((c0 + cpi) + Complex.I * (cpi - c0) - 2 * chalf) • C'.toLin φ₀ +
              ((c0 - cpi) - Complex.I * (c0 + cpi) + 2 * chalf * Complex.I) • C'.toLin φ₁ = 0 := by
            rw [h2φ0, h2φ1, smul_sub, smul_smul, smul_smul] at h3'
            have hsub := sub_eq_zero.mpr h3'
            convert hsub using 1
            simp only [add_smul, sub_smul]
            abel
          obtain ⟨heq1, heq2⟩ := hlin _ _ hcomb
          have h2c : (2 : ℂ) * (c0 - cpi) = 0 := by
            linear_combination heq2 + Complex.I * heq1 + (c0 - cpi) * Complex.I_sq
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2c).resolve_left two_ne_zero)
        | XZ =>
          rw [hω] at hr
          obtain ⟨h1, h2, h3⟩ := hr
          have h3' : cpi • C'.toLin φ₁ + c0 • C'.toLin φ₀ =
              chalf • C'.toLin φ₀ + chalf • C'.toLin φ₁ := by
            calc
              cpi • C'.toLin φ₁ + c0 • C'.toLin φ₀ = -φ₀ + φ₁ := by rw [← h1, ← h2]
              _ = chalf • (C'.toLin φ₀ + C'.toLin φ₁) := h3
              _ = chalf • C'.toLin φ₀ + chalf • C'.toLin φ₁ := smul_add _ _ _
          have hcomb : (c0 - chalf) • C'.toLin φ₀ + (cpi - chalf) • C'.toLin φ₁ = 0 := by
            have hsub := sub_eq_zero.mpr h3'
            convert hsub using 1
            simp only [sub_smul]
            abel
          obtain ⟨heq1, heq2⟩ := hlin _ _ hcomb
          linear_combination heq1 - heq2
        | YZ =>
          rw [hω] at hr
          obtain ⟨h1, h2, h3⟩ := hr
          have h3' : (-Complex.I * cpi) • C'.toLin φ₁ + c0 • C'.toLin φ₀ =
              chalf • C'.toLin φ₀ - (chalf * Complex.I) • C'.toLin φ₁ := by
            calc
              (-Complex.I * cpi) • C'.toLin φ₁ + c0 • C'.toLin φ₀
                  = (-Complex.I) • φ₀ + φ₁ := by rw [← smul_smul, ← h2, ← h1]
              _ = chalf • (C'.toLin φ₀ - Complex.I • C'.toLin φ₁) := h3
              _ = chalf • C'.toLin φ₀ - (chalf * Complex.I) • C'.toLin φ₁ := by
                    rw [smul_sub, smul_smul]
          have hcomb :
              (c0 - chalf) • C'.toLin φ₀ +
                ((-Complex.I) * cpi + chalf * Complex.I) • C'.toLin φ₁ = 0 := by
            have hsub := sub_eq_zero.mpr h3'
            convert hsub using 1
            simp only [add_smul, sub_smul]
            abel
          obtain ⟨heq1, heq2⟩ := hlin _ _ hcomb
          have hI_eq : Complex.I * (chalf - cpi) = 0 := by linear_combination heq2
          have hpi_half : chalf - cpi = 0 := (mul_eq_zero.mp hI_eq).resolve_left Complex.I_ne_zero
          linear_combination heq1 + hpi_half
      · -- Case 2: `v ∉ I` and `v` is isolated in `G`. Test `ψ = |0⟩`: `φ₁ = φ₀ ≠ 0`.
        push Not at hadj
        let ψ0 : QubitHilbert {q : V // q ∈ I} := ket 0
        have hφ_eq : projectSingle v.1 ketOne (graphStateWithInput G I ψ0) =
            projectSingle v.1 ketZero (graphStateWithInput G I ψ0) := by
          ext y
          rw [projectSingle_ketOne_apply, projectSingle_ketZero_apply,
            graphStateWithInput_apply, graphStateWithInput_apply]
          have hprod_eq :
              (∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset,
                  edgePhase (extendSingle v.1 y 1) e) =
                ∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset,
                  edgePhase (extendSingle v.1 y 0) e := by
            refine Finset.prod_congr rfl fun e he ↦ ?_
            induction e using Sym2.ind with | _ a b =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, withoutInputEdges_adj] at he
            have hav : a ≠ v.1 := fun h ↦ hadj b (h ▸ he.1)
            have hbv : b ≠ v.1 := fun h ↦ hadj a (h ▸ he.1.symm)
            simp [edgePhase_mk, extendSingle_of_ne v.1 y 1 hav, extendSingle_of_ne v.1 y 1 hbv,
              extendSingle_of_ne v.1 y 0 hav, extendSingle_of_ne v.1 y 0 hbv]
          have hI_eq :
              (fun i : {q : V // q ∈ I} ↦ extendSingle v.1 y 1 i.1) =
                fun i : {q : V // q ∈ I} ↦ extendSingle v.1 y 0 i.1 := by
            ext i
            have hi : i.1 ≠ v.1 := fun h ↦ hvI (h ▸ i.2)
            simp [extendSingle_of_ne v.1 y 1 hi, extendSingle_of_ne v.1 y 0 hi]
          rw [hprod_eq, hI_eq]
        have hφ0_ne : projectSingle v.1 ketZero (graphStateWithInput G I ψ0) ≠ 0 := by
          intro h0
          have hval := congrArg (fun f : QubitHilbert {w : V // w ≠ v.1} ↦ f.ofLp 0) h0
          rw [projectSingle_ketZero_apply, graphStateWithInput_apply] at hval
          have hext0 : extendSingle v.1 (0 : {w : V // w ≠ v.1} → ZMod 2) 0 = 0 := by
            ext q; by_cases hq : q = v.1 <;> simp [hq]
          have hprod1 :
              (∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset,
                edgePhase (0 : V → ZMod 2) e) = 1 := by
            refine Finset.prod_eq_one fun e _ ↦ ?_
            induction e using Sym2.ind with | _ a b => simp
          rw [hext0, hprod1, one_mul] at hval
          have hpsi : ψ0.ofLp (fun i : {q : V // q ∈ I} ↦ (0 : V → ZMod 2) i.1) = 1 := by
            change (ket 0).ofLp 0 = 1; simp
          rw [hpsi, mul_one] at hval
          exact hfac_ne hval
        have hχ0_ne : C'.toLin (projectSingle v.1 ketZero (graphStateWithInput G I ψ0)) ≠ 0 := by
          intro h; exact hφ0_ne (hC'_inj (by rw [h, map_zero]))
        have hr := hrel ψ0
        cases hω : ω v with
        | XY =>
          rw [hω] at hr
          have h1 := hr.1
          rw [hφ_eq, sub_self, ← two_smul ℂ, smul_smul] at h1
          have h2c0 : c0 * 2 = 0 := (smul_eq_zero.mp h1.symm).resolve_right hχ0_ne
          exact (hc0_ne ((mul_eq_zero.mp h2c0).resolve_right two_ne_zero)).elim
        | XZ =>
          rw [hω] at hr
          have h3 := hr.2.2
          rw [hφ_eq, neg_add_cancel, ← two_smul ℂ, smul_smul] at h3
          have h2ch : chalf * 2 = 0 := (smul_eq_zero.mp h3.symm).resolve_right hχ0_ne
          exact (hchalf_ne ((mul_eq_zero.mp h2ch).resolve_right two_ne_zero)).elim
        | YZ =>
          rw [hω] at hr
          obtain ⟨h1, h2, _⟩ := hr
          rw [hφ_eq] at h1 h2
          have hdiff : (c0 - cpi) •
              C'.toLin (projectSingle v.1 ketZero (graphStateWithInput G I ψ0)) = 0 := by
            rw [sub_smul, ← h1, ← h2, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hχ0_ne)
  exact ⟨c0, hc0_norm, hc0, heq_c ▸ hcpi⟩

/-- **Backward direction (Browne et al. 2007, Theorem 3; `main.tex:288`)**: every uniformly and
strongly deterministic causal Pauli-correction strategy on `(G, I, O, ω)` induces a generalized
flow `GFlow G I O ω` with the same causal partial order. -/
theorem isPauliDeterministicMBQC_imp_hasGFlow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I O : Finset V) (ω : {v : V // v ∉ O} → MeasurementPlane)
    (hdet : IsPauliDeterministicMBQC G I O ω) : HasGFlow G I O ω := by
  classical
  obtain ⟨strat⟩ := hdet
  have hex_g : ∀ v : {q : V // q ∉ O}, ∃ K : Finset V,
      (∀ u ∈ K, u ∉ I) ∧
      (∀ q, ((planeFlipPauli (ω v) v.1)⁻¹ * strat.corr v).xVec q = 1 ↔ q ∈ K) ∧
      (∀ q, ((planeFlipPauli (ω v) v.1)⁻¹ * strat.corr v).zVec q = 1 ↔
        q ∈ oddNeighborhood G K) := by
    intro v
    obtain ⟨c₀, hc₀_norm, h0, hpi⟩ := phase_eq_of_corrects G I O ω strat v
    have hc₀_ne : c₀ ≠ 0 := by
      intro h; rw [h, norm_zero] at hc₀_norm; norm_num at hc₀_norm
    have hsign_ne : planeFlipSign (ω v) ≠ 0 := by cases ω v <;> simp
    let F : PauliOp V := planeFlipPauli (ω v) v.1
    let C : PauliOp V := strat.corr v
    have hact : ∀ φ ∈ (graphCode G I).codeSubspace,
        (F⁻¹ * C).toLin φ = (c₀⁻¹ * planeFlipSign (ω v)) • φ := by
      intro φ hφ
      obtain ⟨ψ, rfl⟩ := exists_graphStateWithInput_of_mem_codeSubspace G I hφ
      let η : QubitHilbert V :=
        planeFlipSign (ω v) • F.toLin (graphStateWithInput G I ψ) -
          c₀ • C.toLin (graphStateWithInput G I ψ)
      have hη0 : projectSingle v.1 (star (blochPlaneKet (ω v) 0 0)) η = 0 := by
        dsimp only [η, F, C]
        rw [map_sub, map_smul, map_smul, ← projectSingle_bra_planeFlip, h0 ψ, sub_self]
      have hηpi : projectSingle v.1 (star (blochPlaneKet (ω v) Real.pi 0)) η = 0 := by
        dsimp only [η, F, C]
        rw [map_sub, map_smul, map_smul, ← projectSingle_bra_planeFlip, hpi ψ, sub_self]
      have hη : η = 0 := eq_zero_of_projectSingle_zero_pi v.1 (ω v) η hη0 hηpi
      have heq : c₀ • C.toLin (graphStateWithInput G I ψ) =
          planeFlipSign (ω v) • F.toLin (graphStateWithInput G I ψ) :=
        (sub_eq_zero.mp hη).symm
      have hC_eq : C.toLin (graphStateWithInput G I ψ) =
          (c₀⁻¹ * planeFlipSign (ω v)) • F.toLin (graphStateWithInput G I ψ) := by
        have h := congrArg (c₀⁻¹ • ·) heq
        simpa [smul_smul, inv_mul_cancel₀ hc₀_ne] using h
      calc
        (F⁻¹ * C).toLin (graphStateWithInput G I ψ)
            = F⁻¹.toLin (C.toLin (graphStateWithInput G I ψ)) := by
              rw [PauliOp.toLin_mul, LinearMap.comp_apply]
        _ = (c₀⁻¹ * planeFlipSign (ω v)) • (F⁻¹ * F).toLin (graphStateWithInput G I ψ) := by
              rw [hC_eq, map_smul, PauliOp.toLin_mul, LinearMap.comp_apply]
        _ = (c₀⁻¹ * planeFlipSign (ω v)) • graphStateWithInput G I ψ := by
              simp
    have hsymp : (F⁻¹ * C).symplecticVec ∈ (graphCode G I).symplecticSubspace :=
      symplecticVec_mem_of_acts_as_scalar_on_codeSubspace (graphCode G I) (F⁻¹ * C)
        (mul_ne_zero (inv_ne_zero hc₀_ne) hsign_ne) hact
    obtain ⟨K, hKI, hX, hZ⟩ := (mem_graphCode_symplecticSubspace_iff G I _).mp hsymp
    exact ⟨K, hKI, fun q ↦ by simpa [PauliOp.symplecticVec_apply] using hX q,
      fun q ↦ by simpa [PauliOp.symplecticVec_apply] using hZ q⟩
  choose g hg_sub hg_x hg_z using hex_g
  have hv_notSupp : ∀ v : {q : V // q ∉ O}, v.1 ∉ (strat.corr v).support := fun v h ↦
    strat.isStrictOrder.irrefl v.1 (strat.corr_causal v v.1 h)
  have hv_cx0 : ∀ v : {q : V // q ∉ O}, (strat.corr v).xVec v.1 = 0 := fun v ↦ by
    have h := hv_notSupp v; rw [PauliOp.mem_support_iff] at h; push Not at h; exact h.1
  have hv_cz0 : ∀ v : {q : V // q ∉ O}, (strat.corr v).zVec v.1 = 0 := fun v ↦ by
    have h := hv_notSupp v; rw [PauliOp.mem_support_iff] at h; push Not at h; exact h.2
  rw [hasGFlow_iff_nonempty]
  refine ⟨{
    g := g
    lt := strat.lt
    isStrictOrder := strat.isStrictOrder
    g_subset := hg_sub
    cond_g := fun v v' hv' hne ↦ by
      have hx1 : ((planeFlipPauli (ω v) v.1)⁻¹ * strat.corr v).xVec v' = 1 :=
        (hg_x v v').mpr hv'
      have hFx0 : (planeFlipPauli (ω v) v.1).xVec v' = 0 := by
        cases ω v <;> simp [Pi.single_eq_of_ne hne]
      rw [PauliOp.xVec_mul, Pi.add_apply, PauliOp.xVec_inv, hFx0, zero_add] at hx1
      have hmem : v' ∈ (strat.corr v).support := by
        rw [PauliOp.mem_support_iff, hx1]
        exact Or.inl (by decide)
      exact strat.corr_causal v v' hmem
    cond_odd := fun v v' hv' hne ↦ by
      have hz1 : ((planeFlipPauli (ω v) v.1)⁻¹ * strat.corr v).zVec v' = 1 :=
        (hg_z v v').mpr hv'
      have hFz0 : (planeFlipPauli (ω v) v.1).zVec v' = 0 := by
        cases ω v <;> simp [Pi.single_eq_of_ne hne]
      rw [PauliOp.zVec_mul, Pi.add_apply, PauliOp.zVec_inv, hFz0, zero_add] at hz1
      have hmem : v' ∈ (strat.corr v).support := by
        rw [PauliOp.mem_support_iff, hz1]
        exact Or.inr (by decide)
      exact strat.corr_causal v v' hmem
    cond_xy := fun v hω ↦ by
      constructor
      · intro hmem
        have hx1 := (hg_x v v.1).mpr hmem
        simp [hω, hv_cx0 v] at hx1
      · apply (hg_z v v.1).mp
        simp [hω, hv_cz0 v]
    cond_xz := fun v hω ↦ by
      constructor
      · apply (hg_x v v.1).mp
        simp [hω, hv_cx0 v]
      · apply (hg_z v v.1).mp
        simp [hω, hv_cz0 v]
    cond_yz := fun v hω ↦ by
      constructor
      · apply (hg_x v v.1).mp
        simp [hω, hv_cx0 v]
      · intro hmem
        have hz1 := (hg_z v v.1).mpr hmem
        simp [hω, hv_cz0 v] at hz1
  }⟩

/-- **Browne et al. (2007), Theorems 2 and 3 (`main.tex:288`)**: an open graph `(G, I, O, ω)`
admits a uniformly and strongly deterministic causal Pauli-correction MBQC strategy if and only if
it has generalized flow. -/
theorem isPauliDeterministicMBQC_iff_hasGFlow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I O : Finset V) (ω : {v : V // v ∉ O} → MeasurementPlane) :
    IsPauliDeterministicMBQC G I O ω ↔ HasGFlow G I O ω :=
  ⟨isPauliDeterministicMBQC_imp_hasGFlow G I O ω,
    hasGFlow_imp_isPauliDeterministicMBQC G I O ω⟩

/-! ### 4. Theorem 2 (`thm:MBQC_YZ_I_O`, `main.tex:238-239`) and Hilbert-space counterexamples -/

/-- **Theorem 2 (`thm:MBQC_YZ_I_O`, unconditional `withoutInputEdges` form, `main.tex:238-239`)**:
For any finite simple graph `G` and `I, O ⊆ V` with `|I| = |O|`, `YZ`-plane MBQC on `(G, I, O)` is
uniformly and strongly deterministic if and only if `I = O` and the effective graph
`withoutInputEdges G I` is bipartite with partition `(I, Iᶜ)`. -/
theorem theorem_MBQC_YZ_I_O_withoutInputEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I O : Finset V) (hcard : I.card = O.card) :
    IsPauliDeterministicMBQC G I O (fun _ ↦ .YZ) ↔
      I = O ∧ (withoutInputEdges G (I : Set V)).IsBipartiteWith (I : Set V) (I : Set V)ᶜ := by
  rw [isPauliDeterministicMBQC_iff_hasGFlow, theorem_rewrite_withoutInputEdges G I O hcard]

/-- **Theorem 2 (`thm:MBQC_YZ_I_O`, sharp fixed-output form under the `main.tex:182` edge
convention)**: when `G` has no edges entirely inside `I` (`G.IsIndepSet I`) and `|I| = |O|`,
`YZ`-plane MBQC on `(G, I, O)` is uniformly and strongly deterministic if and only if `I = O` and
`G` is bipartite with `I` forming one partition. -/
theorem theorem_MBQC_YZ_I_O_fixed_output {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I O : Finset V) (hI : G.IsIndepSet (I : Set V)) (hcard : I.card = O.card) :
    IsPauliDeterministicMBQC G I O (fun _ ↦ .YZ) ↔
      I = O ∧ G.IsBipartiteWith (I : Set V) (I : Set V)ᶜ := by
  rw [isPauliDeterministicMBQC_iff_hasGFlow, theorem_rewrite_fixed_output G I O hI hcard]

/-- **Theorem 2 (`thm:MBQC_YZ_I_O`, existential-output form matching `main.tex:327`)**:
When `G` has no edges entirely inside `I` (`G.IsIndepSet I`), there exists an output subset `O`
with `|I| = |O|` for which `YZ`-plane MBQC on `(G, I, O)` is uniformly and strongly deterministic
if and only if `G` is bipartite with `I` forming one partition. -/
theorem theorem_MBQC_YZ_I_O_exists_output {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    (∃ O : Finset V, I.card = O.card ∧ IsPauliDeterministicMBQC G I O (fun _ ↦ .YZ)) ↔
      G.IsBipartiteWith (I : Set V) (I : Set V)ᶜ := by
  simp_rw [isPauliDeterministicMBQC_iff_hasGFlow]
  exact theorem_rewrite_exists_output G I hI

/-- Hilbert-space counterexample 1 to the backward direction of literal `thm:MBQC_YZ_I_O` when `O`
is fixed and `I ≠ O`: on `K₂` (`Fin 2`) with `I = {0}` and `O = {1}`, `K₂` is simple, connected,
and bipartite with partition `I`, yet `YZ`-plane MBQC on `(K₂, {0}, {1})` is not deterministic. -/
theorem counterexample_MBQC_YZ_distinct_IO :
    let G : SimpleGraph (Fin 2) := ⊤
    let I : Finset (Fin 2) := {0}
    let O : Finset (Fin 2) := {1}
    G.Connected ∧ G.IsIndepSet (I : Set (Fin 2)) ∧
      G.IsBipartiteWith (I : Set (Fin 2)) (I : Set (Fin 2))ᶜ ∧
      I.card = O.card ∧ ¬ IsPauliDeterministicMBQC G I O (fun _ ↦ .YZ) := by
  obtain ⟨hconn, hind, hbip, hcard, hngf⟩ := counterexample_rewrite_distinct_IO
  refine ⟨hconn, hind, hbip, hcard, fun hdet ↦ ?_⟩
  exact hngf ((isPauliDeterministicMBQC_iff_hasGFlow ..).mp hdet)

/-- Hilbert-space counterexample 2 to the forward direction of literal `thm:MBQC_YZ_I_O` when edges
inside `I` are not excluded: on `K₃` (`Fin 3`) with `I = O = {0, 1}`, `K₃` is simple and connected
and `YZ`-plane MBQC on `(K₃, {0, 1}, {0, 1})` is deterministic, yet `K₃` is not bipartite. -/
theorem counterexample_MBQC_YZ_input_edge :
    let G : SimpleGraph (Fin 3) := ⊤
    let I : Finset (Fin 3) := {0, 1}
    G.Connected ∧ I.card = I.card ∧
      IsPauliDeterministicMBQC G I I (fun _ ↦ .YZ) ∧ ¬ G.IsBipartite := by
  obtain ⟨hconn, hcard, hgf, hnbip⟩ := counterexample_rewrite_input_edge
  exact ⟨hconn, hcard, (isPauliDeterministicMBQC_iff_hasGFlow ..).mpr hgf, hnbip⟩

/-! ### 5. Non-degenerate 6-qubit LHZ triangle witness -/

/-- Data-qubit subset `{0, 1, 2}` of the 6-qubit LHZ triangle code on `Fin 6`. -/
def lhzThreeData : Finset (Fin 6) := {0, 1, 2}

/-- The 6-qubit LHZ triangle parity code specification: 3 data qubits `{0, 1, 2}` and 3 pairwise
parity qubits `3 ↦ {0, 1}`, `4 ↦ {0, 2}`, `5 ↦ {1, 2}`. -/
def lhzThreeSpec : ParitySpec (Fin 6) lhzThreeData where
  targets p :=
    if p.1 = 3 then {0, 1}
    else if p.1 = 4 then {0, 2}
    else {1, 2}
  targets_subset p := by
    intro q hq
    rcases p with ⟨v, hv⟩
    fin_cases v <;> simp [lhzThreeData] at hv hq ⊢ <;> omega

/-- Unconditional non-degenerate joint witness on the 6-qubit LHZ triangle (`Fin 6`, 3 data qubits
+ 3 parity qubits, 8-dimensional logical codespace): simultaneously witnesses connectedness,
bipartiteness with partition `I`, local Clifford equivalence (`prop:parity_is_bipartite`),
single-layer parity-to-YZ-MBQC equality (`thm:parity_is_MBQC`), generalized flow (`thm:rewrite`),
and uniform strong deterministic `YZ`-plane MBQC (`thm:MBQC_YZ_I_O`). -/
theorem lhzThree_joint_witness :
    let G := parityGraph lhzThreeSpec
    let layer : ParityLayer (Fin 6) lhzThreeData :=
      ⟨fun _ ↦ Real.pi / 4, fun _ ↦ Real.pi / 3, fun _ ↦ Real.pi / 6⟩
    G.Connected ∧
      G.IsIndepSet (lhzThreeData : Set (Fin 6)) ∧
      G.IsBipartiteWith (lhzThreeData : Set (Fin 6)) (lhzThreeData : Set (Fin 6))ᶜ ∧
      IsLocalCliffordEquiv (parityCode lhzThreeSpec) (graphCode G lhzThreeData) ∧
      HasGFlow G lhzThreeData lhzThreeData (fun _ ↦ .YZ) ∧
      IsPauliDeterministicMBQC G lhzThreeData lhzThreeData (fun _ ↦ .YZ) ∧
      Module.finrank ℂ (graphCode G lhzThreeData).codeSubspace = 8 ∧
      parityComputationOp lhzThreeSpec [layer] = repeatedYZMBQCOp G lhzThreeData [layer] := by
  let G := parityGraph lhzThreeSpec
  let layer : ParityLayer (Fin 6) lhzThreeData :=
    ⟨fun _ ↦ Real.pi / 4, fun _ ↦ Real.pi / 3, fun _ ↦ Real.pi / 6⟩
  have h3 : (3 : Fin 6) ∉ lhzThreeData := by decide
  have h4 : (4 : Fin 6) ∉ lhzThreeData := by decide
  have h5 : (5 : Fin 6) ∉ lhzThreeData := by decide
  have hadj30 : G.Adj 3 0 :=
    (parityGraph_adj_of_notMem lhzThreeSpec ⟨3, h3⟩ 0).mpr (by simp [lhzThreeSpec])
  have hadj31 : G.Adj 3 1 :=
    (parityGraph_adj_of_notMem lhzThreeSpec ⟨3, h3⟩ 1).mpr (by simp [lhzThreeSpec])
  have hadj40 : G.Adj 4 0 :=
    (parityGraph_adj_of_notMem lhzThreeSpec ⟨4, h4⟩ 0).mpr (by simp [lhzThreeSpec])
  have hadj42 : G.Adj 4 2 :=
    (parityGraph_adj_of_notMem lhzThreeSpec ⟨4, h4⟩ 2).mpr (by simp [lhzThreeSpec])
  have hadj51 : G.Adj 5 1 :=
    (parityGraph_adj_of_notMem lhzThreeSpec ⟨5, h5⟩ 1).mpr (by simp [lhzThreeSpec])
  have hreach0 : ∀ v : Fin 6, G.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact (SimpleGraph.Adj.reachable hadj30.symm).trans (SimpleGraph.Adj.reachable hadj31)
    · exact (SimpleGraph.Adj.reachable hadj40.symm).trans (SimpleGraph.Adj.reachable hadj42)
    · exact SimpleGraph.Adj.reachable hadj30.symm
    · exact SimpleGraph.Adj.reachable hadj40.symm
    · exact ((SimpleGraph.Adj.reachable hadj30.symm).trans
        (SimpleGraph.Adj.reachable hadj31)).trans (SimpleGraph.Adj.reachable hadj51.symm)
  have hconn : G.Connected :=
    ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  have hind : G.IsIndepSet (lhzThreeData : Set (Fin 6)) := isIndepSet_parityGraph_data lhzThreeSpec
  have hbip : G.IsBipartiteWith (lhzThreeData : Set (Fin 6)) (lhzThreeData : Set (Fin 6))ᶜ :=
    isBipartiteWith_parityGraph lhzThreeSpec
  have hlc : IsLocalCliffordEquiv (parityCode lhzThreeSpec) (graphCode G lhzThreeData) :=
    (proposition_parity_is_bipartite lhzThreeSpec).2
  have hgf : HasGFlow G lhzThreeData lhzThreeData (fun _ ↦ .YZ) :=
    (theorem_rewrite_fixed_output G lhzThreeData lhzThreeData hind rfl).mpr ⟨rfl, hbip⟩
  have hdet : IsPauliDeterministicMBQC G lhzThreeData lhzThreeData (fun _ ↦ .YZ) :=
    (isPauliDeterministicMBQC_iff_hasGFlow ..).mpr hgf
  have hdim : Module.finrank ℂ (graphCode G lhzThreeData).codeSubspace = 8 := by
    rw [finrank_codeSubspace_graphCode]
    decide
  have hcomp : parityComputationOp lhzThreeSpec [layer] =
      repeatedYZMBQCOp G lhzThreeData [layer] :=
    (theorem_parity_is_MBQC lhzThreeSpec [layer]).1
  exact ⟨hconn, hind, hbip, hlc, hgf, hdet, hdim, hcomp⟩

end Papers.arxiv_2401_10079
