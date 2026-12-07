module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
   "Global minimization of a minimum of a finite collection of functions", arXiv:2412.04625,
   https://arxiv.org/abs/2412.04625v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04625.Problem

/-!
# Local Optimality, Subproblem Oracles, and Sufficient Conditions for `(MS)`

This module formalizes local optimality, global subproblem oracles (`SubproblemOracle` and
`FullSubproblemOracle`), Assumption 1(C) (`HasConvexContinuousPieces`), Weierstrass existence of
global subproblem oracles, the sufficient condition for local optimality and generating-piece
tightness, and a concrete non-degenerate `MSProblem 1 2 1` witness from Sections 1.3 and 2.4 of
Guillaume Van Dessel and François Glineur, *"Global minimization of a minimum of a finite collection
of functions"* (`arXiv:2412.04625v1`), proved under standard Lean axioms.

## Main declarations

- **Local optimality**: `MSProblem.IsLocalMin`, `MSProblem.isLocalMin_def`,
  `MSProblem.isLocalMin_iff`, `MSProblem.IsLocalMin.of_isGlobalMin`,
  `MSProblem.mem_fullFeasible_and_isMinOn_iff_subObj`.
- **Global subproblem oracles**: `SubproblemOracle`, `FullSubproblemOracle`,
  `FullSubproblemOracle.toSubproblemOracle`, `SubproblemOracle.pieceMin`,
  `SubproblemOracle.pieceOpt`, `SubproblemOracle.singleSubOpt`, `SubproblemOracle.subOpt`,
  `SubproblemOracle.optReal`, `SubproblemOracle.coe_subOpt`, `SubproblemOracle.coe_singleSubOpt`,
  `SubproblemOracle.coe_pieceOpt`, `SubproblemOracle.singleSubOpt_le_pieceOpt`,
  `SubproblemOracle.coe_optReal`, `SubproblemOracle.optVal_ne_bot_and_lt_top`,
  `FullSubproblemOracle.singleSubOpt`, `FullSubproblemOracle.coe_singleSubOpt`,
  `FullSubproblemOracle.singleSubOpt_le_pieceOpt`.
- **Assumption 1(C), existence, and Section 2.4 sufficient conditions**:
  `HasConvexContinuousPieces`, `HasConvexContinuousPieces.continuousOn_baseSet`,
  `HasConvexContinuousPieces.convexOn_baseSet`,
  `MSProblem.nonempty_fullSubproblemOracle_of_isCompact`,
  `MSProblem.isLocalMin_of_forall_activeSet_pieceVal_ge`,
  `MSProblem.mem_exactActiveSet_of_forall_activeSet_pieceVal_ge`,
  `SubproblemOracle.isLocalMin_pieceMin_of_forall_activeSet_pieceOpt_ge`.
- **Canonical witness**: `canonicalWitnessProblem`,
  `hasConvexContinuousPieces_canonicalWitnessProblem`, `canonicalWitnessFullOracle`,
  `canonicalWitnessOracle`.

## Source correspondence

- Section 1.3: `MSProblem.IsLocalMin`, `SubproblemOracle`,
  `FullSubproblemOracle`, `HasConvexContinuousPieces`.
- Section 2.4:
  `MSProblem.isLocalMin_of_forall_activeSet_pieceVal_ge`,
  `MSProblem.mem_exactActiveSet_of_forall_activeSet_pieceVal_ge`,
  `SubproblemOracle.isLocalMin_pieceMin_of_forall_activeSet_pieceOpt_ge`.

## Formalization Notes

None for this module; see `Papers.arxiv_2412_04625.Problem` for the Remark 1 note.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2412_04625

private lemma continuousOn_finset_inf' {d : ℕ} {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {φ : ι → EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hcont : ∀ i ∈ I, ContinuousOn (φ i) S) :
    ContinuousOn (fun x ↦ I.inf' hI fun i ↦ φ i x) S := by
  classical
  induction I using Finset.induction_on with
  | empty => exact absurd rfl hI.ne_empty
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hcont a (Finset.mem_singleton_self a)
    · have hfn : (fun x ↦ (insert a s).inf' (Finset.insert_nonempty a s) fun i ↦ φ i x) =
          fun x ↦ φ a x ⊓ s.inf' hs fun i ↦ φ i x := by
        ext x; exact Finset.inf'_insert hs (fun i ↦ φ i x)
      rw [hfn]
      exact (hcont a (Finset.mem_insert_self a s)).inf
        (ih hs fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))

namespace MSProblem

variable {d n m : ℕ} (P : MSProblem d n m)

/-- **Local optimality** for `(MS)`: $\hat{x} \in \mathcal{X}$, $F(\hat{x}) < \infty$, and there
exists $\alpha > 0$ such that $F(\hat{x}) \le F(x)$ for all
$x \in \mathcal{X} \cap \mathbb{B}_2(\hat{x}; \alpha)$. -/
def IsLocalMin (xHat : EuclideanSpace ℝ (Fin d)) : Prop :=
  xHat ∈ P.baseSet ∧ P.obj xHat < ⊤ ∧
    ∃ α > 0, ∀ x ∈ P.baseSet ∩ Metric.closedBall xHat α, P.obj xHat ≤ P.obj x

/-- Definitional unfolding of `MSProblem.IsLocalMin`. -/
theorem isLocalMin_def (xHat : EuclideanSpace ℝ (Fin d)) :
    P.IsLocalMin xHat ↔ xHat ∈ P.baseSet ∧ P.obj xHat < ⊤ ∧
      ∃ α > 0, ∀ x ∈ P.baseSet ∩ Metric.closedBall xHat α, P.obj xHat ≤ P.obj x := by rfl

/-- Real-valued characterization of `P.IsLocalMin xHat` when $n \ge 1$. -/
theorem isLocalMin_iff [NeZero n] {xHat : EuclideanSpace ℝ (Fin d)} :
    P.IsLocalMin xHat ↔ xHat ∈ P.fullFeasible ∧
      ∃ α > 0, ∀ x ∈ P.fullFeasible ∩ Metric.closedBall xHat α, P.minPiece xHat ≤ P.minPiece x := by
  rw [isLocalMin_def]
  constructor
  · rintro ⟨hxB, hlt, α, hα, hle⟩
    have hxDom : xHat ∈ P.fullDom := P.effDom_obj ▸ hlt
    refine ⟨⟨hxB, hxDom⟩, α, hα, fun x ⟨⟨hxB', hxDom'⟩, hxb⟩ ↦ ?_⟩
    have h := hle x ⟨hxB', hxb⟩
    rwa [P.obj_of_mem_fullDom hxDom, P.obj_of_mem_fullDom hxDom', EReal.coe_le_coe_iff] at h
  · rintro ⟨⟨hxB, hxDom⟩, α, hα, hle⟩
    refine ⟨hxB, P.obj_of_mem_fullDom hxDom ▸ EReal.coe_lt_top _, α, hα, fun x ⟨hxB', hxb⟩ ↦ ?_⟩
    by_cases hxDom' : x ∈ P.fullDom
    · rw [P.obj_of_mem_fullDom hxDom, P.obj_of_mem_fullDom hxDom', EReal.coe_le_coe_iff]
      exact hle x ⟨⟨hxB', hxDom'⟩, hxb⟩
    · simp [hxDom']

/-- Every global minimizer of `P.minPiece` on `P.fullFeasible` is a local minimum of `P`. -/
theorem IsLocalMin.of_isGlobalMin [NeZero n] {xHat : EuclideanSpace ℝ (Fin d)}
    (hxHat : xHat ∈ P.fullFeasible) (hmin : IsMinOn P.minPiece P.fullFeasible xHat) :
    P.IsLocalMin xHat :=
  P.isLocalMin_iff.mpr ⟨hxHat, 1, zero_lt_one, fun _ hx ↦ hmin hx.1⟩

end MSProblem

/-- Deterministic global subproblem oracle $x^*(H, S)$ returning a feasible global minimizer of
$\min_{i \in H} f^{(i)}$ over $\mathcal{X} \cap \mathcal{D}^{(S)}$ whenever $H \subseteq [n]$ is
nonempty and $S \subseteq [m]$ is nonempty (or $m = 0$). -/
structure SubproblemOracle {d n m : ℕ} (P : MSProblem d n m) where
  /-- Deterministic minimizer map $(H, S) \mapsto x^*(H, S) \in \mathbb{R}^d$. -/
  minimizer : Finset (Fin n) → Finset (Fin m) → EuclideanSpace ℝ (Fin d)
  /-- Feasibility $x^*(H, S) \in \mathcal{X} \cap \mathcal{D}^{(S)}$. -/
  minimizer_mem : ∀ {H : Finset (Fin n)} (_ : H.Nonempty) {S : Finset (Fin m)}
    (_ : m = 0 ∨ S.Nonempty), minimizer H S ∈ P.feasibleSet S
  /-- Global optimality of $x^*(H, S)$ for $\min_{i \in H} f^{(i)}$ on
  $\mathcal{X} \cap \mathcal{D}^{(S)}$. -/
  minimizer_le : ∀ {H : Finset (Fin n)} (hH : H.Nonempty) {S : Finset (Fin m)}
    (_ : m = 0 ∨ S.Nonempty), ∀ x ∈ P.feasibleSet S,
      (H.inf' hH fun i ↦ P.piece i (minimizer H S)) ≤ H.inf' hH fun i ↦ P.piece i x

/-- Strengthened deterministic global subproblem oracle returning a feasible global minimizer of
$\min_{i \in H} f^{(i)}$ over $\mathcal{X} \cap \mathcal{D}^{(S)}$ for **every** $S \subseteq [m]$
(including $S = \emptyset$). -/
structure FullSubproblemOracle {d n m : ℕ} (P : MSProblem d n m) where
  /-- Deterministic minimizer map $(H, S) \mapsto x^*(H, S) \in \mathbb{R}^d$. -/
  minimizer : Finset (Fin n) → Finset (Fin m) → EuclideanSpace ℝ (Fin d)
  /-- Feasibility $x^*(H, S) \in \mathcal{X} \cap \mathcal{D}^{(S)}$ for all $S \subseteq [m]$. -/
  minimizer_mem : ∀ {H : Finset (Fin n)} (_ : H.Nonempty) (S : Finset (Fin m)),
    minimizer H S ∈ P.feasibleSet S
  /-- Global optimality of $x^*(H, S)$ for $\min_{i \in H} f^{(i)}$ on
  $\mathcal{X} \cap \mathcal{D}^{(S)}$ for all $S \subseteq [m]$. -/
  minimizer_le : ∀ {H : Finset (Fin n)} (hH : H.Nonempty) (S : Finset (Fin m)),
    ∀ x ∈ P.feasibleSet S,
      (H.inf' hH fun i ↦ P.piece i (minimizer H S)) ≤ H.inf' hH fun i ↦ P.piece i x

/-- Underlying `SubproblemOracle` of a `FullSubproblemOracle`. -/
@[expose]
def FullSubproblemOracle.toSubproblemOracle {d n m : ℕ} {P : MSProblem d n m}
    (O : FullSubproblemOracle P) : SubproblemOracle P where
  minimizer := O.minimizer
  minimizer_mem := by intro H hH S _; exact O.minimizer_mem hH S
  minimizer_le := by intro H hH S _; exact O.minimizer_le hH S

namespace SubproblemOracle

variable {d n m : ℕ} {P : MSProblem d n m} (O : SubproblemOracle P)

private lemma univ_cond : m = 0 ∨ (Finset.univ : Finset (Fin m)).Nonempty := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- Full-constraint minimizer $x^*(i) := x^*(\{i\}, [m])$ of piece $i \in [n]$. -/
@[expose]
def pieceMin (i : Fin n) : EuclideanSpace ℝ (Fin d) := O.minimizer {i} Finset.univ

/-- Definitional unfolding of `SubproblemOracle.pieceMin`. -/
theorem pieceMin_def (i : Fin n) : O.pieceMin i = O.minimizer {i} Finset.univ := by rfl

/-- Real optimal value $\nu^{(i)} = f^{(i)}(x^*(i))$ of piece $i$ on $\mathcal{X} \cap
\mathcal{D}^{([m])}$. -/
@[expose]
def pieceOpt (i : Fin n) : ℝ := P.piece i (O.pieceMin i)

/-- Definitional unfolding of `SubproblemOracle.pieceOpt`. -/
theorem pieceOpt_def (i : Fin n) : O.pieceOpt i = P.piece i (O.pieceMin i) := by rfl

/-- Real optimal value $\nu(\{i\}, S) = f^{(i)}(x^*(\{i\}, S))$ of piece $i$ on
$\mathcal{X} \cap \mathcal{D}^{(S)}$. -/
@[expose]
def singleSubOpt (i : Fin n) (S : Finset (Fin m)) : ℝ := P.piece i (O.minimizer {i} S)

/-- Definitional unfolding of `SubproblemOracle.singleSubOpt`. -/
theorem singleSubOpt_def (i : Fin n) (S : Finset (Fin m)) :
    O.singleSubOpt i S = P.piece i (O.minimizer {i} S) := by rfl

/-- Real optimal value $\nu(H, S)$ of $\min_{i \in H} f^{(i)}$ at $x^*(H, S)$ for nonempty $H$. -/
@[expose]
noncomputable def subOpt {H : Finset (Fin n)} (hH : H.Nonempty) (S : Finset (Fin m)) : ℝ :=
  H.inf' hH fun i ↦ P.piece i (O.minimizer H S)

/-- Real global optimal value $F^* = \min_{i \in [n]} \nu^{(i)}$ when $n \ge 1$. -/
@[expose]
noncomputable def optReal [NeZero n] : ℝ := Finset.univ.inf' Finset.univ_nonempty O.pieceOpt

/-- Feasibility $x^*(i) \in \mathcal{X} \cap \mathcal{D}^{([m])}$. -/
theorem pieceMin_mem (i : Fin n) : O.pieceMin i ∈ P.fullFeasible :=
  O.minimizer_mem (Finset.singleton_nonempty i) univ_cond

/-- Global optimality of `O.pieceOpt i` for `P.piece i` over `P.fullFeasible`. -/
theorem pieceOpt_le (i : Fin n) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.fullFeasible) :
    O.pieceOpt i ≤ P.piece i x := by
  simpa [pieceOpt, pieceMin] using O.minimizer_le (Finset.singleton_nonempty i) univ_cond x hx

/-- `O.pieceMin i` minimizes `P.piece i` on `P.fullFeasible`. -/
theorem isMinOn_pieceMin (i : Fin n) : IsMinOn (P.piece i) P.fullFeasible (O.pieceMin i) :=
  fun _ hx ↦ O.pieceOpt_le i hx

/-- Extended-real bridge `(O.subOpt hH S : EReal) = P.oracleVal H S` when `m = 0 ∨ S.Nonempty`. -/
theorem coe_subOpt {H : Finset (Fin n)} (hH : H.Nonempty) {S : Finset (Fin m)}
    (hS : m = 0 ∨ S.Nonempty) :
    ((O.subOpt hH S : ℝ) : EReal) = P.oracleVal H S := by
  rw [P.oracleVal_eq_iInf_feasibleSet hH S]
  exact le_antisymm (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (O.minimizer_le hH hS x hx))
    (iInf₂_le (O.minimizer H S) (O.minimizer_mem hH hS))

/-- Extended-real bridge `(O.singleSubOpt i S : EReal) = P.oracleVal {i} S` when
`m = 0 ∨ S.Nonempty`. -/
@[simp]
theorem coe_singleSubOpt (i : Fin n) {S : Finset (Fin m)} (hS : m = 0 ∨ S.Nonempty) :
    ((O.singleSubOpt i S : ℝ) : EReal) = P.oracleVal {i} S := by
  simpa [singleSubOpt, subOpt] using O.coe_subOpt (Finset.singleton_nonempty i) hS

/-- Extended-real bridge `(O.pieceOpt i : EReal) = P.pieceVal i`. -/
@[simp]
theorem coe_pieceOpt (i : Fin n) : ((O.pieceOpt i : ℝ) : EReal) = P.pieceVal i :=
  O.coe_singleSubOpt i univ_cond

/-- Relaxation monotonicity $\nu(\{i\}, S) \le \nu^{(i)}$ when `m = 0 ∨ S.Nonempty`. -/
theorem singleSubOpt_le_pieceOpt (i : Fin n) {S : Finset (Fin m)} (hS : m = 0 ∨ S.Nonempty) :
    O.singleSubOpt i S ≤ O.pieceOpt i := by
  simpa [singleSubOpt, pieceOpt] using O.minimizer_le (Finset.singleton_nonempty i) hS
    (O.pieceMin i) (P.fullFeasible_subset_feasibleSet S (O.pieceMin_mem i))

/-- Extended-real bridge `(O.optReal : EReal) = P.optVal`, proving $-\infty < F^* < \infty$. -/
@[simp]
theorem coe_optReal [NeZero n] : ((O.optReal : ℝ) : EReal) = P.optVal := by
  rw [P.optVal_eq_iInf_pieceVal]
  refine le_antisymm (le_iInf fun i ↦ ?_) ?_
  · rw [← O.coe_pieceOpt i, EReal.coe_le_coe_iff]
    exact Finset.inf'_le O.pieceOpt (Finset.mem_univ i)
  · obtain ⟨i₀, _, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty O.pieceOpt
    rw [optReal, heq, O.coe_pieceOpt i₀]; exact iInf_le _ i₀

/-- Finiteness of $F^*$ under a `SubproblemOracle` when $n \ge 1$. -/
theorem optVal_ne_bot_and_lt_top [NeZero n] (O : SubproblemOracle P) :
    ⊥ < P.optVal ∧ P.optVal < ⊤ := by
  rw [← coe_optReal O]
  exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩

end SubproblemOracle

namespace FullSubproblemOracle

variable {d n m : ℕ} {P : MSProblem d n m} (O : FullSubproblemOracle P)

/-- Real optimal value $\nu(\{i\}, S)$ for any $S \subseteq [m]$ (including $S = \emptyset$). -/
@[expose]
def singleSubOpt (i : Fin n) (S : Finset (Fin m)) : ℝ := P.piece i (O.minimizer {i} S)

/-- Unconditional extended-real bridge `(O.singleSubOpt i S : EReal) = P.oracleVal {i} S` for all
$S \subseteq [m]$. -/
@[simp]
theorem coe_singleSubOpt (i : Fin n) (S : Finset (Fin m)) :
    ((O.singleSubOpt i S : ℝ) : EReal) = P.oracleVal {i} S := by
  rw [P.oracleVal_singleton_eq_iInf_feasibleSet]
  exact le_antisymm (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr
      (by simpa [singleSubOpt] using O.minimizer_le (Finset.singleton_nonempty i) S x hx))
    (iInf₂_le (O.minimizer {i} S) (O.minimizer_mem (Finset.singleton_nonempty i) S))

/-- Unconditional relaxation monotonicity $\nu(\{i\}, S) \le \nu^{(i)}$ for all $S \subseteq [m]$.
-/
theorem singleSubOpt_le_pieceOpt (i : Fin n) (S : Finset (Fin m)) :
    O.singleSubOpt i S ≤ O.toSubproblemOracle.pieceOpt i := by
  simpa [singleSubOpt, SubproblemOracle.pieceOpt] using
    O.minimizer_le (Finset.singleton_nonempty i) S (O.toSubproblemOracle.pieceMin i)
      (P.fullFeasible_subset_feasibleSet S (O.toSubproblemOracle.pieceMin_mem i))

end FullSubproblemOracle

/-- Convexity and continuity hypothesis on the objective pieces: every piece $f^{(i)}$ is
continuous and convex on a convex domain $D_i \supseteq \mathcal{X}$. -/
@[expose]
def HasConvexContinuousPieces {d n m : ℕ} (P : MSProblem d n m) : Prop :=
  ∀ i : Fin n, ∃ D : Set (EuclideanSpace ℝ (Fin d)),
    P.baseSet ⊆ D ∧ Convex ℝ D ∧ ContinuousOn (P.piece i) D ∧ ConvexOn ℝ D (P.piece i)

/-- Definitional unfolding of `HasConvexContinuousPieces`. -/
theorem hasConvexContinuousPieces_def {d n m : ℕ} (P : MSProblem d n m) :
    HasConvexContinuousPieces P ↔ ∀ i : Fin n, ∃ D : Set (EuclideanSpace ℝ (Fin d)),
      P.baseSet ⊆ D ∧ Convex ℝ D ∧ ContinuousOn (P.piece i) D ∧ ConvexOn ℝ D (P.piece i) :=
  by rfl

/-- Logical characterization of `HasConvexContinuousPieces`. -/
@[simp, grind =]
theorem hasConvexContinuousPieces_iff {d n m : ℕ} {P : MSProblem d n m} :
    HasConvexContinuousPieces P ↔ ∀ i : Fin n, ∃ D : Set (EuclideanSpace ℝ (Fin d)),
      P.baseSet ⊆ D ∧ Convex ℝ D ∧ ContinuousOn (P.piece i) D ∧ ConvexOn ℝ D (P.piece i) :=
  by rfl

/-- `HasConvexContinuousPieces P` implies every piece is continuous on `P.baseSet`. -/
theorem HasConvexContinuousPieces.continuousOn_baseSet {d n m : ℕ} {P : MSProblem d n m}
    (hP : HasConvexContinuousPieces P) (i : Fin n) :
    ContinuousOn (P.piece i) P.baseSet :=
  let ⟨_, hsub, _, hcont, _⟩ := hP i; hcont.mono hsub

/-- When `P.baseSet` is convex, `HasConvexContinuousPieces P` implies every piece is convex on
`P.baseSet`. -/
theorem HasConvexContinuousPieces.convexOn_baseSet {d n m : ℕ} {P : MSProblem d n m}
    (hP : HasConvexContinuousPieces P) (hX : Convex ℝ P.baseSet) (i : Fin n) :
    ConvexOn ℝ P.baseSet (P.piece i) :=
  let ⟨_, hsub, _, _, hcvx⟩ := hP i; hcvx.subset hsub hX

namespace MSProblem

variable {d n m : ℕ} (P : MSProblem d n m)

/-- **Weierstrass existence theorem for `FullSubproblemOracle`**: if $\mathcal{X}$ is compact,
$\mathcal{X} \cap \mathcal{D}^{([m])}$ is nonempty, and all pieces and constraints are continuous on
$\mathcal{X}$, then `FullSubproblemOracle P` is inhabited. -/
theorem nonempty_fullSubproblemOracle_of_isCompact (hK : IsCompact P.baseSet)
    (hfeas : P.fullFeasible.Nonempty) (hf : ∀ i, ContinuousOn (P.piece i) P.baseSet)
    (hc : ∀ j, ContinuousOn (P.constraint j) P.baseSet) :
    Nonempty (FullSubproblemOracle P) := by
  classical
  have hS_compact : ∀ S : Finset (Fin m), IsCompact (P.feasibleSet S) := fun S ↦ by
    have heq : P.feasibleSet S = P.baseSet ∩ ⋂ j ∈ S, (P.baseSet ∩ {x | P.constraint j x ≤ 0}) := by
      ext x; simp only [mem_feasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hxB, hxS⟩ ↦ ⟨hxB, fun j hj ↦ ⟨hxB, hxS j hj⟩⟩,
        fun ⟨hxB, hxS⟩ ↦ ⟨hxB, fun j hj ↦ (hxS j hj).2⟩⟩
    rw [heq]
    exact hK.inter_right (isClosed_biInter fun j _ ↦
      (hc j).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic)
  have hex : ∀ (H : Finset (Fin n)) (hH : H.Nonempty) (S : Finset (Fin m)),
      ∃ xStar ∈ P.feasibleSet S,
        IsMinOn (fun x ↦ H.inf' hH fun i ↦ P.piece i x) (P.feasibleSet S) xStar := fun H hH S ↦
    (hS_compact S).exists_isMinOn (hfeas.mono (P.fullFeasible_subset_feasibleSet S))
      ((continuousOn_finset_inf' hH fun i _ ↦ hf i).mono Set.inter_subset_left)
  let minMap : Finset (Fin n) → Finset (Fin m) → EuclideanSpace ℝ (Fin d) := fun H S ↦
    if hH : H.Nonempty then (hex H hH S).choose else hfeas.choose
  refine ⟨⟨minMap, fun {H} hH S ↦ ?_, fun {H} hH S x hx ↦ ?_⟩⟩
  · dsimp [minMap]; split_ifs; exact (hex H hH S).choose_spec.1
  · dsimp [minMap]; split_ifs; exact (hex H hH S).choose_spec.2 hx

/-- Equivalence between `xStar ∈ P.fullFeasible ∧ IsMinOn (P.piece iStar) P.fullFeasible xStar`
and minimizing $F^{(\{i^*\}, [m])}$ over $\mathcal{X}$. -/
theorem mem_fullFeasible_and_isMinOn_iff_subObj {iStar : Fin n}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    (xStar ∈ P.fullFeasible ∧ IsMinOn (P.piece iStar) P.fullFeasible xStar) ↔
      xStar ∈ P.baseSet ∧ P.subObj {iStar} Finset.univ xStar < ⊤ ∧
        ∀ x ∈ P.baseSet, P.subObj {iStar} Finset.univ xStar ≤ P.subObj {iStar} Finset.univ x := by
  constructor
  · rintro ⟨⟨hxB, hxDom⟩, hmin⟩
    refine ⟨hxB, P.subObj_singleton_of_mem_domSet iStar Finset.univ hxDom ▸ EReal.coe_lt_top _,
      fun x hxB' ↦ ?_⟩
    by_cases hxDom' : x ∈ P.fullDom
    · rw [P.subObj_singleton_of_mem_domSet iStar Finset.univ hxDom,
        P.subObj_singleton_of_mem_domSet iStar Finset.univ hxDom', EReal.coe_le_coe_iff]
      exact hmin ⟨hxB', hxDom'⟩
    · have hnot : x ∉ P.domSet Finset.univ := hxDom'
      simp [hnot]
  · rintro ⟨hxB, hlt, hle⟩
    have hxDom : xStar ∈ P.fullDom := by_contra fun hnot ↦
      hlt.ne (P.subObj_of_notMem_domSet {iStar} Finset.univ hnot)
    refine ⟨⟨hxB, hxDom⟩, fun x ⟨hxB', hxDom'⟩ ↦ ?_⟩
    have h := hle x hxB'
    rwa [P.subObj_singleton_of_mem_domSet iStar Finset.univ hxDom,
      P.subObj_singleton_of_mem_domSet iStar Finset.univ hxDom', EReal.coe_le_coe_iff] at h

/-- **Sufficient condition for local optimality**: if every piece is continuous on $\mathcal{X}$,
$x^* \in \mathcal{X} \cap \mathcal{D}^{([m])}$ minimizes $f^{(i^*)}$ on $\mathcal{X} \cap
\mathcal{D}^{([m])}$, $\rho \ge 0$, and $\nu^{(i^*)} \le \nu^{(i)}$ for all
$i \in \mathcal{A}_\rho(x^*)$, then $x^*$ is a local minimum of `(MS)`. -/
theorem isLocalMin_of_forall_activeSet_pieceVal_ge [NeZero n]
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet) {iStar : Fin n} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ P.fullFeasible)
    (hmin : IsMinOn (P.piece iStar) P.fullFeasible xStar)
    (hscan : ∀ i ∈ P.activeSet ρ xStar, P.pieceVal iStar ≤ P.pieceVal i) :
    P.IsLocalMin xStar := by
  obtain ⟨α, hα, hact⟩ := P.exists_ball_exactActiveSet_subset_activeSet hcont hxStar.1
  have hval_iStar : P.pieceVal iStar = (P.piece iStar xStar : EReal) := by
    rw [P.pieceVal_eq_iInf_fullFeasible]
    exact le_antisymm (iInf₂_le xStar hxStar)
      (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hmin hx))
  refine P.isLocalMin_iff.mpr ⟨hxStar, α, hα, fun x ⟨hxFeas, hxBall⟩ ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := P.exactActiveSet_nonempty x
  have hle_ereal : (P.piece iStar xStar : EReal) ≤ (P.piece i₀ x : EReal) :=
    calc (P.piece iStar xStar : EReal) = P.pieceVal iStar := hval_iStar.symm
      _ ≤ P.pieceVal i₀ := hscan i₀ (hact x ⟨hxFeas.1, hxBall⟩ ρ hρ hi₀)
      _ ≤ (P.piece i₀ x : EReal) := P.pieceVal_eq_iInf_fullFeasible i₀ ▸ iInf₂_le x hxFeas
  calc P.minPiece xStar ≤ P.piece iStar xStar := P.minPiece_le_piece iStar xStar
    _ ≤ P.piece i₀ x := EReal.coe_le_coe_iff.mp hle_ereal
    _ = P.minPiece x := P.mem_exactActiveSet_iff.mp hi₀

/-- **Generating-piece tightness**: under the hypotheses of
`isLocalMin_of_forall_activeSet_pieceVal_ge`, $i^* \in \mathcal{A}(x^*)$ and
$\min_{i \in [n]} f^{(i)}(x^*) = f^{(i^*)}(x^*)$. -/
theorem mem_exactActiveSet_of_forall_activeSet_pieceVal_ge [NeZero n]
    {iStar : Fin n} {ρ : ℝ} (hρ : 0 ≤ ρ) {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ P.fullFeasible) (hmin : IsMinOn (P.piece iStar) P.fullFeasible xStar)
    (hscan : ∀ i ∈ P.activeSet ρ xStar, P.pieceVal iStar ≤ P.pieceVal i) :
    iStar ∈ P.exactActiveSet xStar ∧ P.minPiece xStar = P.piece iStar xStar := by
  obtain ⟨i₀, hi₀⟩ := P.exactActiveSet_nonempty xStar
  have hval_iStar : (P.piece iStar xStar : EReal) ≤ P.pieceVal iStar :=
    P.pieceVal_eq_iInf_fullFeasible iStar ▸ le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hmin hx)
  have hval_i₀ : P.pieceVal i₀ ≤ (P.piece i₀ xStar : EReal) :=
    P.pieceVal_eq_iInf_fullFeasible i₀ ▸ iInf₂_le xStar hxStar
  have hle : P.piece iStar xStar ≤ P.minPiece xStar := by
    rw [← P.mem_exactActiveSet_iff.mp hi₀, ← EReal.coe_le_coe_iff]
    exact hval_iStar.trans ((hscan i₀ (P.exactActiveSet_subset_activeSet hρ xStar hi₀)).trans
      hval_i₀)
  have heq : P.piece iStar xStar = P.minPiece xStar :=
    le_antisymm hle (P.minPiece_le_piece iStar xStar)
  exact ⟨P.mem_exactActiveSet_iff.mpr heq, heq.symm⟩

end MSProblem

/-- Oracle specialization of `MSProblem.isLocalMin_of_forall_activeSet_pieceVal_ge`: if every piece
is continuous on $\mathcal{X}$, $\rho \ge 0$, and $\nu^{(i^*)} \le \nu^{(i)}$ for all
$i \in \mathcal{A}_\rho(x^*(i^*))$, then $x^*(i^*)$ is a local minimum of `P` and
$i^* \in \mathcal{A}(x^*(i^*))$. -/
theorem SubproblemOracle.isLocalMin_pieceMin_of_forall_activeSet_pieceOpt_ge
    {d n m : ℕ} [NeZero n] {P : MSProblem d n m} (O : SubproblemOracle P)
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet) {iStar : Fin n} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hscan : ∀ i ∈ P.activeSet ρ (O.pieceMin iStar), O.pieceOpt iStar ≤ O.pieceOpt i) :
    P.IsLocalMin (O.pieceMin iStar) ∧ iStar ∈ P.exactActiveSet (O.pieceMin iStar) := by
  have hscan_ereal : ∀ i ∈ P.activeSet ρ (O.pieceMin iStar), P.pieceVal iStar ≤ P.pieceVal i :=
    fun i hi ↦ by rw [← O.coe_pieceOpt, ← O.coe_pieceOpt, EReal.coe_le_coe_iff]; exact hscan i hi
  exact ⟨P.isLocalMin_of_forall_activeSet_pieceVal_ge hcont hρ (O.pieceMin_mem iStar)
      (O.isMinOn_pieceMin iStar) hscan_ereal,
    (P.mem_exactActiveSet_of_forall_activeSet_pieceVal_ge hρ (O.pieceMin_mem iStar)
      (O.isMinOn_pieceMin iStar) hscan_ereal).1⟩

/-! ### Canonical Non-Degenerate Witness ($d = 1, n = 2, m = 1$) -/

/-- Canonical non-degenerate `MSProblem 1 2 1` instance on $\mathcal{X} = [-2, 2] \subseteq
\mathbb{R}^1$ with smooth strictly convex pieces $f^{(0)}(x) = (x_0 - 1)^2$ and
$f^{(1)}(x) = (x_0 + 1)^2$ and affine constraint $c^{(0)}(x) = x_0 - 1/2 \le 0$. -/
@[expose]
noncomputable def canonicalWitnessProblem : MSProblem 1 2 1 where
  baseSet := Metric.closedBall 0 2
  piece i x := if i = 0 then (x 0 - 1) ^ 2 else (x 0 + 1) ^ 2
  constraint _ x := x 0 - (1 / 2 : ℝ)

/-- Base set of `canonicalWitnessProblem`. -/
@[simp]
theorem canonicalWitnessProblem_baseSet :
    canonicalWitnessProblem.baseSet = Metric.closedBall 0 2 := by rfl

/-- Piece evaluation of `canonicalWitnessProblem`. -/
@[simp]
theorem canonicalWitnessProblem_piece (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    canonicalWitnessProblem.piece i x = if i = 0 then (x 0 - 1) ^ 2 else (x 0 + 1) ^ 2 := by
  rfl

/-- Constraint evaluation of `canonicalWitnessProblem`. -/
@[simp]
theorem canonicalWitnessProblem_constraint (j : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    canonicalWitnessProblem.constraint j x = x 0 - (1 / 2 : ℝ) := by rfl

/-- `canonicalWitnessProblem` satisfies `HasConvexContinuousPieces`, has compact base set, and has
nonempty full feasible set. -/
theorem hasConvexContinuousPieces_canonicalWitnessProblem :
    HasConvexContinuousPieces canonicalWitnessProblem ∧
      IsCompact canonicalWitnessProblem.baseSet ∧
      canonicalWitnessProblem.fullFeasible.Nonempty := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hsq_cvx : ∀ c : ℝ,
      ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 + c) ^ 2) := fun c ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hid : a * x 0 + b * y 0 + c = a * (x 0 + c) + b * (y 0 + c) := by
      calc a * x 0 + b * y 0 + c = a * x 0 + b * y 0 + (a + b) * c := by rw [hab, one_mul]
        _ = a * (x 0 + c) + b * (y 0 + c) := by ring
    have hdiff : 0 ≤ a * b * ((x 0 + c) - (y 0 + c)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have h1 : (a * (x 0 + c) + b * (y 0 + c)) ^ 2 =
        (a + b) * (a * (x 0 + c) ^ 2 + b * (y 0 + c) ^ 2) -
          a * b * ((x 0 + c) - (y 0 + c)) ^ 2 := by ring
    rw [hid]; rw [hab, one_mul] at h1; linarith
  refine ⟨fun i ↦ ⟨Set.univ, Set.subset_univ _, convex_univ, ?_, ?_⟩,
    isCompact_closedBall 0 2, ⟨0, ?_⟩⟩
  · dsimp [canonicalWitnessProblem]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact ((proj0.continuous.sub continuous_const).pow 2).continuousOn
    · simp only [hi, ↓reduceIte]; exact ((proj0.continuous.add continuous_const).pow 2).continuousOn
  · dsimp [canonicalWitnessProblem]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, sub_eq_add_neg]; exact hsq_cvx (-1)
    · simp only [hi, ↓reduceIte]; exact hsq_cvx 1
  · simp [canonicalWitnessProblem, MSProblem.mem_fullFeasible_iff]

/-- Concrete `FullSubproblemOracle` for `canonicalWitnessProblem`, obtained via Weierstrass
compactness. -/
@[expose]
noncomputable def canonicalWitnessFullOracle : FullSubproblemOracle canonicalWitnessProblem :=
  (canonicalWitnessProblem.nonempty_fullSubproblemOracle_of_isCompact
    hasConvexContinuousPieces_canonicalWitnessProblem.2.1
    hasConvexContinuousPieces_canonicalWitnessProblem.2.2
    (fun i ↦ hasConvexContinuousPieces_canonicalWitnessProblem.1.continuousOn_baseSet i)
    (fun _ ↦ ((EuclideanSpace.proj (0 : Fin 1)).continuous.sub
      continuous_const).continuousOn)).some

/-- Concrete `SubproblemOracle` for `canonicalWitnessProblem`. -/
@[expose]
noncomputable def canonicalWitnessOracle : SubproblemOracle canonicalWitnessProblem :=
  canonicalWitnessFullOracle.toSubproblemOracle

end Papers.arxiv_2412_04625
