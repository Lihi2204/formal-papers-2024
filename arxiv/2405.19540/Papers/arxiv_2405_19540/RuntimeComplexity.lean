module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Sokota, Dylan Sam, Christian
   Schroeder de Witt, Spencer Compton, Jakob Foerster, J. Zico Kolter, "Computing Low-Entropy
   Couplings for Large-Support Distributions", arXiv:2405.19540 (v1),
   https://arxiv.org/abs/2405.19540v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19540.UnifiedIMEC
public import Papers.arxiv_2405_19540.AutoregressiveIMEC

/-!
# Constructive Greedy MEC, Multi-Step IMEC Instantiations, and Runtime Complexity

Formalization under standard Lean axioms of Section 3.1 (Proposition 3.3 `\label{prop:imec}`),
Section 3.2 (Corollary 3.4 `\label{prop:timec}`, Corollary 3.5 `\label{prop:fimec}`), Section
4.1, and Appendix B.1 of Sokota, Sam, Schroeder de Witt, Compton, Foerster,
and Kolter, *Computing Low-Entropy Couplings for Large-Support Distributions*
(`arXiv:2405.19540v1`):

1. **Multi-step TIMEC, FIMEC, and ARIMEC Instantiations**:
   `timecChainCoupling`, `fimecMaxEntropyCoord`, `fimecChainCoupling`,
   `isFactorablePMF_posteriorPMF_fimecChain`, and `arimecChainCoupling`.
2. **Constructive Greedy MEC (`greedyMEC`)**:
   explicit greedy maximum-probability coupling construction (`greedyMECTable`, `greedyMEC`)
   terminating in at most $|B| + |Y|$ steps, proving nonnegativity, exact marginal coupling
   correctness (`isPMFCoupling_greedyMEC`), and quadratic operation-count bound
   `greedyMECOps_le`.
3. **Counted Generic IMEC (`imecRunCounted`)**:
   explicit 4-phase counted trajectory execution (`imecRunCounted`, `imecRunChain`) matching
   `imecStepCoupling` and `condNext_imecStepCoupling_eq_blockCond`, with polynomial operation-count
   bound `prop_imec_runtime` and optimality-paired `prop_imec_runtime_of_isMaxEntropyPartitionIn`.
4. **Counted TIMEC (`timecRunCounted`)**:
   singleton-partition specialization with polynomial bound `cor_timec_runtime` in
   $\max_j |\mathbb{Y}_j|, |\mathbb{X}|, m$ and forward/inverse equivalence
   `timecRunCoupling_forward_eq_inverse`.
5. **Counted FIMEC (`fimecRunCounted`)**:
   factored $n$-marginal state runner updating only the selected coordinate $i^*$ via Bayes' rule,
   with exact semantic equivalence `fimecRunCounted_marginal_eq` and `fimecRunCounted_condNext_eq`
   to `fimecGreedyChain`, forward/inverse equivalence `fimecGreedyChain_forward_eq_inverse`, and
   polynomial bound `cor_fimec_runtime` in $\max_j |\mathbb{Y}_j|, \max_i |\mathbb{X}_i|, m, n$.
6. **Non-vacuity Witness**:
   concrete `Fin 2` / `Fin 3` witness `runtimeComplexity_nonvacuity_witness`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2405_19540

/-! ## Section 1: Multi-Step TIMEC, FIMEC, and ARIMEC Instantiations -/
section ChainInstantiations
/-- Multi-step Tabular IMEC (TIMEC) chain coupling specializing `imecChainCouplingWith` to the
singleton partition `singletonPartition X` at every step. -/
def timecChainCoupling {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
      {γB : PMF ((singletonPartition X).blocks × Y m) //
        IsPMFCoupling γB ((singletonPartition X).blockPMF p) (νCond m h)}) :
    ∀ m : ℕ, PMF (X × PrefixSpace Y m) :=
  imecChainCouplingWith μ νCond (fun _ _ ↦ singletonPartition X) mec

/-- Definitional unfolding of `timecChainCoupling`. -/
lemma timecChainCoupling_def {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
      {γB : PMF ((singletonPartition X).blocks × Y m) //
        IsPMFCoupling γB ((singletonPartition X).blockPMF p) (νCond m h)}) (m : ℕ) :
    timecChainCoupling μ νCond mec m =
      imecChainCouplingWith μ νCond (fun _ _ ↦ singletonPartition X) mec m := rfl

/-- Every step of `timecChainCoupling` yields a coupling of $\mu$ and
`autoregressiveMarginal νCond m`. -/
theorem isPMFCoupling_timecChainCoupling {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
      {γB : PMF ((singletonPartition X).blocks × Y m) //
        IsPMFCoupling γB ((singletonPartition X).blockPMF p) (νCond m h)}) (m : ℕ) :
    IsPMFCoupling (timecChainCoupling μ νCond mec m) μ (autoregressiveMarginal νCond m) :=
  isPMFCoupling_imecChainCouplingWith μ νCond (fun _ _ ↦ singletonPartition X) mec m

/-- At every step and history of `timecChainCoupling`, `singletonPartition X` is a maximum-entropy
partition in `timecPartitionSet X` under the posterior distribution. -/
theorem isMaxEntropyPartitionIn_timecChainCoupling {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
      {γB : PMF ((singletonPartition X).blocks × Y m) //
        IsPMFCoupling γB ((singletonPartition X).blockPMF p) (νCond m h)})
    (m : ℕ) (h : PrefixSpace Y m) :
    IsMaxEntropyPartitionIn (timecPartitionSet X)
      (posteriorPMF (timecChainCoupling μ νCond mec m) h) (singletonPartition X) :=
  isMaxEntropyPartitionIn_timecPartitionSet_singletonPartition _

section FIMECChain

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Selects a coordinate $i^* \in \iota$ maximizing Shannon entropy $\mathcal{H}(\mu_i)$ among a
family of coordinate marginals `μs : ∀ i, PMF (X i)`. -/
def maxEntropyCoordOfMarginals [Nonempty ι] (μs : ∀ i, PMF (X i)) : ι :=
  (Finset.univ.exists_max_image (fun i : ι ↦ pmfShannonEntropyReal (μs i))
    Finset.univ_nonempty).choose

/-- Definitional unfolding of `maxEntropyCoordOfMarginals`. -/
lemma maxEntropyCoordOfMarginals_def [Nonempty ι] (μs : ∀ i, PMF (X i)) :
    maxEntropyCoordOfMarginals μs =
      (Finset.univ.exists_max_image (fun i : ι ↦ pmfShannonEntropyReal (μs i))
        Finset.univ_nonempty).choose := rfl

/-- Optimality property of `maxEntropyCoordOfMarginals`: every coordinate has entropy at most that
of `maxEntropyCoordOfMarginals μs`. -/
theorem pmfShannonEntropyReal_le_maxEntropyCoordOfMarginals [Nonempty ι]
    (μs : ∀ i, PMF (X i)) (i : ι) :
    pmfShannonEntropyReal (μs i) ≤
      pmfShannonEntropyReal (μs (maxEntropyCoordOfMarginals μs)) :=
  (Finset.univ.exists_max_image (fun j : ι ↦ pmfShannonEntropyReal (μs j))
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- Selects a coordinate $i^* \in \iota$ maximizing the coordinate marginal entropy
$\mathcal{H}(p_i)$ of a multivariate distribution `p : PMF (∀ j, X j)`. -/
def fimecMaxEntropyCoord [Nonempty ι] (p : PMF (∀ j, X j)) : ι :=
  maxEntropyCoordOfMarginals (fun i ↦ coordMarginal p i)

/-- Definitional unfolding of `fimecMaxEntropyCoord`. -/
lemma fimecMaxEntropyCoord_def [Nonempty ι] (p : PMF (∀ j, X j)) :
    fimecMaxEntropyCoord p = maxEntropyCoordOfMarginals (fun i ↦ coordMarginal p i) := rfl

/-- Every coordinate marginal of `p` has entropy at most that of `fimecMaxEntropyCoord p`. -/
theorem pmfShannonEntropyReal_coordMarginal_le_fimecMaxEntropyCoord [Nonempty ι]
    (p : PMF (∀ j, X j)) (i : ι) :
    pmfShannonEntropyReal (coordMarginal p i) ≤
      pmfShannonEntropyReal (coordMarginal p (fimecMaxEntropyCoord p)) :=
  pmfShannonEntropyReal_le_maxEntropyCoordOfMarginals (fun j ↦ coordMarginal p j) i

variable [DecidableEq ι] [∀ i, DecidableEq (X i)]

/-- When all component spaces are nonempty, `fimecCoordPartition X (fimecMaxEntropyCoord p)` is a
maximum-entropy partition in `fimecPartitionSet X` under `p`. -/
theorem isMaxEntropyPartitionIn_fimecPartitionSet_fimecMaxEntropyCoord [Nonempty ι]
    [∀ j, Nonempty (X j)] (p : PMF (∀ j, X j)) :
    IsMaxEntropyPartitionIn (fimecPartitionSet X) p
      (fimecCoordPartition X (fimecMaxEntropyCoord p)) :=
  (isMaxEntropyPartitionIn_fimecPartitionSet_iff p (fimecMaxEntropyCoord p)).2
    (pmfShannonEntropyReal_coordMarginal_le_fimecMaxEntropyCoord p)

/-- Lifts a coordinate coupling `γi : PMF (X i × Y)` of `coordMarginal p i` and `q` to a block
coupling over `(fimecCoordPartition X i).blocks × Y`. -/
def liftCoordCouplingToBlocks {Y : Type*} (i : ι) (γi : PMF (X i × Y)) :
    PMF ((fimecCoordPartition X i).blocks × Y) :=
  γi.map (Prod.map (fimecSliceBlock X i) id)

/-- Definitional unfolding of `liftCoordCouplingToBlocks`. -/
lemma liftCoordCouplingToBlocks_def {Y : Type*} (i : ι) (γi : PMF (X i × Y)) :
    liftCoordCouplingToBlocks i γi = γi.map (Prod.map (fimecSliceBlock X i) id) := rfl

/-- Pointwise evaluation of `liftCoordCouplingToBlocks i γi` at `(fimecSliceBlock X i a, y)` when
all component spaces are nonempty. -/
@[simp, grind =]
lemma liftCoordCouplingToBlocks_apply [∀ j, Nonempty (X j)] {Y : Type*} (i : ι)
    (γi : PMF (X i × Y)) (a : X i) (y : Y) :
    liftCoordCouplingToBlocks (X := X) i γi (fimecSliceBlock X i a, y) = γi (a, y) := by
  classical
  rw [liftCoordCouplingToBlocks_def, PMF.map_apply, tsum_eq_single (a, y)]
  · simp
  · rintro ⟨a', y'⟩ hne
    have hne' : ¬(fimecSliceBlock X i a = fimecSliceBlock X i a' ∧ y = y') := by
      rintro ⟨ha, hy⟩
      exact hne (Prod.ext (injective_fimecSliceBlock X i ha).symm hy.symm)
    simp [hne']

/-- Lifting a coordinate coupling `γi` of `coordMarginal p i` and `q` produces a valid block
coupling of `(fimecCoordPartition X i).blockPMF p` and `q`. -/
theorem isPMFCoupling_liftCoordCouplingToBlocks {Y : Type*} {p : PMF (∀ j, X j)} {q : PMF Y}
    (i : ι) {γi : PMF (X i × Y)} (hγi : IsPMFCoupling γi (coordMarginal p i) q) :
    IsPMFCoupling (liftCoordCouplingToBlocks i γi) ((fimecCoordPartition X i).blockPMF p) q := by
  refine ⟨?_, ?_⟩
  · rw [liftCoordCouplingToBlocks_def, PMF.map_comp,
      show Prod.fst ∘ Prod.map (fimecSliceBlock X i) (id : Y → Y) =
        fimecSliceBlock X i ∘ Prod.fst from rfl,
      ← PMF.map_comp, hγi.map_fst, SetPartition.blockPMF_def, coordMarginal_def, PMF.map_comp]
    congr 1; exact funext fun x ↦ (blockFun_fimecCoordPartition X i x).symm
  · rw [liftCoordCouplingToBlocks_def, PMF.map_comp,
      show Prod.snd ∘ Prod.map (fimecSliceBlock X i) (id : Y → Y) = Prod.snd from rfl,
      hγi.map_snd]

variable [Nonempty ι]

/-- Multi-step Factored IMEC (FIMEC) chain coupling using `fimecCoordPartition X` at the
maximum-entropy coordinate `fimecMaxEntropyCoord` at every step. -/
def fimecChainCoupling {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF (∀ j, X j)) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (i : ι) (pi : PMF (X i)),
      {γi : PMF (X i × Y m) // IsPMFCoupling γi pi (νCond m h)}) :
    ∀ m : ℕ, PMF ((∀ j, X j) × PrefixSpace Y m)
  | 0 => indepCoupling μ (PMF.pure PUnit.unit)
  | m + 1 =>
      let prev := fimecChainCoupling μ νCond mec m
      let P := fun h ↦ fimecCoordPartition X (fimecMaxEntropyCoord (posteriorPMF prev h))
      let γB := fun h ↦
        let p := posteriorPMF prev h
        let iStar := fimecMaxEntropyCoord p
        liftCoordCouplingToBlocks iStar (mec m h iStar (coordMarginal p iStar)).1
      let hγB := fun h ↦
        let p := posteriorPMF prev h
        let iStar := fimecMaxEntropyCoord p
        isPMFCoupling_liftCoordCouplingToBlocks iStar (mec m h iStar (coordMarginal p iStar)).2
      imecStepCoupling prev (autoregressiveMarginal νCond m) P γB hγB

/-- Base case $m = 0$ of `fimecChainCoupling`. -/
@[simp, grind =]
lemma fimecChainCoupling_zero {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF (∀ j, X j)) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (i : ι) (pi : PMF (X i)),
      {γi : PMF (X i × Y m) // IsPMFCoupling γi pi (νCond m h)}) :
    fimecChainCoupling μ νCond mec 0 = indepCoupling μ (PMF.pure PUnit.unit) := rfl

/-- Step-wise partition selector used at iteration `m` and history `h` of `fimecChainCoupling`. -/
def fimecChainPartition {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF (∀ j, X j)) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (i : ι) (pi : PMF (X i)),
      {γi : PMF (X i × Y m) // IsPMFCoupling γi pi (νCond m h)})
    (m : ℕ) (h : PrefixSpace Y m) : SetPartition (∀ j, X j) :=
  fimecCoordPartition X
    (fimecMaxEntropyCoord (posteriorPMF (fimecChainCoupling μ νCond mec m) h))

/-- Inductive step of `fimecChainCoupling`. -/
@[simp, grind =]
lemma fimecChainCoupling_succ {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF (∀ j, X j)) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (i : ι) (pi : PMF (X i)),
      {γi : PMF (X i × Y m) // IsPMFCoupling γi pi (νCond m h)})
    (m : ℕ) :
    fimecChainCoupling μ νCond mec (m + 1) =
      imecStepCoupling (fimecChainCoupling μ νCond mec m) (autoregressiveMarginal νCond m)
        (fimecChainPartition μ νCond mec m)
        (fun h ↦ liftCoordCouplingToBlocks
          (fimecMaxEntropyCoord (posteriorPMF (fimecChainCoupling μ νCond mec m) h))
          (mec m h
            (fimecMaxEntropyCoord (posteriorPMF (fimecChainCoupling μ νCond mec m) h))
            (coordMarginal (posteriorPMF (fimecChainCoupling μ νCond mec m) h)
              (fimecMaxEntropyCoord
                (posteriorPMF (fimecChainCoupling μ νCond mec m) h)))).1)
        (fun h ↦ isPMFCoupling_liftCoordCouplingToBlocks _
          (mec m h _ _).2) := rfl

/-- `fimecChainCoupling` is a specialization of `imecChainCouplingWith` using
`fimecChainPartition`. -/
theorem fimecChainCoupling_eq_imecChainCouplingWith {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF (∀ j, X j)) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (i : ι) (pi : PMF (X i)),
      {γi : PMF (X i × Y m) // IsPMFCoupling γi pi (νCond m h)}) :
    ∀ m : ℕ,
      fimecChainCoupling μ νCond mec m =
        imecChainCouplingWith μ νCond (fimecChainPartition μ νCond mec)
          (fun m h p ↦
            ⟨liftCoordCouplingToBlocks
                (fimecMaxEntropyCoord
                  (posteriorPMF (fimecChainCoupling μ νCond mec m) h))
                (mec m h _
                  (coordMarginal p
                    (fimecMaxEntropyCoord
                      (posteriorPMF (fimecChainCoupling μ νCond mec m) h)))).1,
              isPMFCoupling_liftCoordCouplingToBlocks _ (mec m h _ _).2⟩) m
  | 0 => rfl
  | m + 1 => by
      have ih := fimecChainCoupling_eq_imecChainCouplingWith μ νCond mec m
      rw [fimecChainCoupling_succ, imecChainCouplingWith_succ]
      ext ⟨x, ⟨h, y⟩⟩
      erw [imecStepCoupling_apply, imecStepCoupling_apply, imecLocalCoupling_apply,
        imecLocalCoupling_apply]
      dsimp only
      set p1 := posteriorPMF (fimecChainCoupling μ νCond mec m) (x, h, y).2.1
      set p2 := posteriorPMF (imecChainCouplingWith μ νCond (fimecChainPartition μ νCond mec)
        (fun m h p ↦ ⟨liftCoordCouplingToBlocks (fimecMaxEntropyCoord
            (posteriorPMF (fimecChainCoupling μ νCond mec m) h))
          (mec m h _ (coordMarginal p (fimecMaxEntropyCoord
            (posteriorPMF (fimecChainCoupling μ νCond mec m) h)))).1,
          isPMFCoupling_liftCoordCouplingToBlocks _ (mec m h _ _).2⟩) m) (x, h, y).2.1
      have hp : p1 = p2 := congrArg (fun γ ↦ posteriorPMF γ (x, h, y).2.1) ih
      let iStar := fimecMaxEntropyCoord (posteriorPMF (fimecChainCoupling μ νCond mec m)
        (x, h, y).2.1)
      have hterm1 : p1 (x, h, y).1 * ((fimecCoordPartition X iStar).blockPMF p1
            ((fimecCoordPartition X iStar).blockFun (x, h, y).1))⁻¹ *
          liftCoordCouplingToBlocks iStar (mec m (x, h, y).2.1 iStar (coordMarginal p1 iStar)).1
            ((fimecCoordPartition X iStar).blockFun (x, h, y).1, (x, h, y).2.2) =
          p2 (x, h, y).1 * ((fimecCoordPartition X iStar).blockPMF p2
            ((fimecCoordPartition X iStar).blockFun (x, h, y).1))⁻¹ *
          liftCoordCouplingToBlocks iStar (mec m (x, h, y).2.1 iStar (coordMarginal p2 iStar)).1
            ((fimecCoordPartition X iStar).blockFun (x, h, y).1, (x, h, y).2.2) :=
        congrArg (fun p ↦ p (x, h, y).1 * ((fimecCoordPartition X iStar).blockPMF p
            ((fimecCoordPartition X iStar).blockFun (x, h, y).1))⁻¹ *
          liftCoordCouplingToBlocks iStar (mec m (x, h, y).2.1 iStar (coordMarginal p iStar)).1
            ((fimecCoordPartition X iStar).blockFun (x, h, y).1, (x, h, y).2.2)) hp
      exact congrArg (autoregressiveMarginal νCond m (x, h, y).2.1 * ·) hterm1

/-- Every step of `fimecChainCoupling` yields a valid coupling of $\mu$ and
`autoregressiveMarginal νCond m`. -/
theorem isPMFCoupling_fimecChainCoupling {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF (∀ j, X j)) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (i : ι) (pi : PMF (X i)),
      {γi : PMF (X i × Y m) // IsPMFCoupling γi pi (νCond m h)})
    (m : ℕ) :
    IsPMFCoupling (fimecChainCoupling μ νCond mec m) μ (autoregressiveMarginal νCond m) := by
  rw [fimecChainCoupling_eq_imecChainCouplingWith]
  exact isPMFCoupling_imecChainCouplingWith μ νCond _ _ m

/-- Posterior identity for one `imecStepCoupling`: when `γH ∈ Γ(μ, νH)` and `νH h * νCond h y ≠ 0`,
`posteriorPMF (imecStepCoupling γH νH P γB hγB) (h, y)` equals
`posteriorPMF (imecLocalCoupling γH P γB hγB h) y`. -/
theorem posteriorPMF_imecStepCoupling_eq {Z W H : Type*} [Fintype Z] [DecidableEq Z] [Fintype W]
    {γH : PMF (Z × H)} {μ : PMF Z} {νH : PMF H} {νCond : H → PMF W}
    (hγH : IsPMFCoupling γH μ νH) (P : H → SetPartition Z)
    (γB : ∀ h : H, PMF ((P h).blocks × W))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    {h : H} {y : W} (hh : νH h ≠ 0) (hy : νCond h y ≠ 0) :
    posteriorPMF (imecStepCoupling γH νH P γB hγB) (h, y) =
      posteriorPMF (imecLocalCoupling γH P γB hγB h) y := by
  have hstep := isPMFCoupling_imecStepCoupling hγH P γB hγB
  have hloc := isPMFCoupling_imecLocalCoupling γH P γB hγB h
  have hne : autoregressiveExtend νH νCond (h, y) ≠ 0 := by
    rw [autoregressiveExtend_apply]
    exact mul_ne_zero hh hy
  ext z
  rw [posteriorPMF_apply_of_isPMFCoupling hstep hne z,
    posteriorPMF_apply_of_isPMFCoupling hloc hy z,
    imecStepCoupling_apply, autoregressiveExtend_apply]
  dsimp only
  rw [ENNReal.mul_inv (Or.inl hh) (Or.inr hy)]
  calc
    νH h * imecLocalCoupling γH P γB hγB h (z, y) * ((νH h)⁻¹ * (νCond h y)⁻¹)
      = (νH h * (νH h)⁻¹) *
          (imecLocalCoupling γH P γB hγB h (z, y) * (νCond h y)⁻¹) := by ring
    _ = imecLocalCoupling γH P γB hγB h (z, y) * (νCond h y)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hh (νH.apply_ne_top h), one_mul]

/-- When `γH ∈ Γ(μ, νH)` and `νH h * νCond h y = 0`, `posteriorPMF (imecStepCoupling ...)` falls
back to `μ`. -/
theorem posteriorPMF_imecStepCoupling_eq_of_eq_zero {Z W H : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype W] {γH : PMF (Z × H)} {μ : PMF Z} {νH : PMF H} {νCond : H → PMF W}
    (hγH : IsPMFCoupling γH μ νH) (P : H → SetPartition Z)
    (γB : ∀ h : H, PMF ((P h).blocks × W))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    {h : H} {y : W} (h0 : νH h * νCond h y = 0) :
    posteriorPMF (imecStepCoupling γH νH P γB hγB) (h, y) = μ := by
  have hstep := isPMFCoupling_imecStepCoupling hγH P γB hγB
  have hsnd0 : ¬ (imecStepCoupling γH νH P γB hγB).map Prod.snd (h, y) ≠ 0 := by
    rw [hstep.map_snd, autoregressiveExtend_apply]
    exact not_not.2 h0
  rw [posteriorPMF_def, dite_eq_right hsnd0, hstep.map_fst]

/-- At step $m = 0$, the posterior of `indepCoupling μ (PMF.pure PUnit.unit)` is `μ`. -/
theorem posteriorPMF_indepCoupling_pure_unit {Z : Type*} [Fintype Z]
    (μ : PMF Z) (h : PUnit) :
    posteriorPMF (indepCoupling μ (PMF.pure PUnit.unit)) h = μ := by
  have hcoup := isPMFCoupling_indepCoupling μ (PMF.pure PUnit.unit)
  have h1 : PMF.pure PUnit.unit h ≠ 0 := by simp
  ext z
  rw [posteriorPMF_apply_of_isPMFCoupling hcoup h1 z, indepCoupling_apply]
  simp

/-- **Inductive Factorability Preservation for Multi-Step FIMEC**: under `IsFactorablePMF μ`,
every step's posterior `posteriorPMF (fimecChainCoupling μ νCond mec m) h` satisfies
`IsFactorablePMF`. -/
theorem isFactorablePMF_posteriorPMF_fimecChain [∀ j, Nonempty (X j)]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    {μ : PMF (∀ j, X j)} (hμ : IsFactorablePMF μ)
    (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (i : ι) (pi : PMF (X i)),
      {γi : PMF (X i × Y m) // IsPMFCoupling γi pi (νCond m h)}) :
    ∀ (m : ℕ) (h : PrefixSpace Y m),
      IsFactorablePMF (posteriorPMF (fimecChainCoupling μ νCond mec m) h)
  | 0, h => by
      dsimp only [PrefixSpace] at h
      rw [fimecChainCoupling_zero]
      exact (posteriorPMF_indepCoupling_pure_unit μ h).symm ▸ hμ
  | m + 1, (h, y) => by
      have ih := isFactorablePMF_posteriorPMF_fimecChain hμ νCond mec m h
      have hcoup := isPMFCoupling_fimecChainCoupling μ νCond mec m
      change IsFactorablePMF (posteriorPMF (imecStepCoupling (fimecChainCoupling μ νCond mec m)
        (autoregressiveMarginal νCond m) _ _ _) (h, y))
      by_cases h0 : autoregressiveMarginal νCond m h * νCond m h y = 0
      · exact (posteriorPMF_imecStepCoupling_eq_of_eq_zero hcoup _ _ _ h0).symm ▸ hμ
      · obtain ⟨hh, hy⟩ := mul_ne_zero_iff.1 h0
        rw [posteriorPMF_imecStepCoupling_eq hcoup _ _ _ hh hy, imecLocalCoupling_def]
        exact isFactorablePMF_posteriorPMF_fimec ih _ _ _ y

end FIMECChain

section ARIMECChain
/-- Multi-step Autoregressive IMEC (ARIMEC) chain coupling specializing `imecChainCouplingWith`
to prefix-tree partitions `prefixTreePartition Xset (v m h)`. -/
def arimecChainCoupling {A : Type*} [DecidableEq A] (Xset : Finset (List A))
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF Xset) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (v : ∀ m : ℕ, PrefixSpace Y m → List A)
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF Xset),
      {γB : PMF ((prefixTreePartition Xset (v m h)).blocks × Y m) //
        IsPMFCoupling γB ((prefixTreePartition Xset (v m h)).blockPMF p) (νCond m h)}) :
    ∀ m : ℕ, PMF (Xset × PrefixSpace Y m) :=
  imecChainCouplingWith μ νCond (fun m h ↦ prefixTreePartition Xset (v m h)) mec

/-- Every step of `arimecChainCoupling` yields a valid coupling of $\mu$ and
`autoregressiveMarginal νCond m`. -/
theorem isPMFCoupling_arimecChainCoupling {A : Type*} [DecidableEq A] (Xset : Finset (List A))
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF Xset) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (v : ∀ m : ℕ, PrefixSpace Y m → List A)
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF Xset),
      {γB : PMF ((prefixTreePartition Xset (v m h)).blocks × Y m) //
        IsPMFCoupling γB ((prefixTreePartition Xset (v m h)).blockPMF p) (νCond m h)}) (m : ℕ) :
    IsPMFCoupling (arimecChainCoupling Xset μ νCond v mec m) μ (autoregressiveMarginal νCond m) :=
  isPMFCoupling_imecChainCouplingWith μ νCond (fun m h ↦ prefixTreePartition Xset (v m h)) mec m

/-- When `v m h ∈ prefixTreeVertices Xset`, the partition selected by `arimecChainCoupling`
belongs to `prefixTreePartitionSet Xset`. -/
theorem prefixTreePartition_mem_prefixTreePartitionSet {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) {v : List A} (hv : v ∈ prefixTreeVertices Xset) :
    prefixTreePartition Xset v ∈ prefixTreePartitionSet Xset :=
  (mem_prefixTreePartitionSet_iff Xset _).2 ⟨v, hv, rfl⟩
end ARIMECChain
end ChainInstantiations

/-! ## Section 2: Constructive Greedy MEC Algorithm (`greedyMEC`) -/

section GreedyMEC

/-- Helper scanning `Fin k` indices `0..n` to find a maximizer of `f : Fin k → α`. -/
def argmaxFinAux {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k) (f : Fin k → α) :
    ℕ → Fin k
  | 0 => ⟨0, hk⟩
  | n + 1 =>
      let best := argmaxFinAux hk f n
      if h : n + 1 < k then
        let cur : Fin k := ⟨n + 1, h⟩
        if f best < f cur then cur else best
      else best

private lemma le_argmaxFinAux {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (f : Fin k → α) :
    ∀ (n : ℕ) (i : Fin k), i.1 ≤ n → f i ≤ f (argmaxFinAux hk f n)
  | 0, i, hi => by
      have hi0 : i = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.1 hi)
      rw [hi0]; rfl
  | n + 1, i, hi => by
      dsimp only [argmaxFinAux]
      split_ifs with hn hlt
      · rcases Nat.lt_or_eq_of_le hi with hlt_n | heq
        · exact (le_argmaxFinAux hk f n i (Nat.lt_succ_iff.1 hlt_n)).trans hlt.le
        · have hi_eq : i = ⟨n + 1, hn⟩ := Fin.ext heq
          rw [hi_eq]
      · rcases Nat.lt_or_eq_of_le hi with hlt_n | heq
        · exact le_argmaxFinAux hk f n i (Nat.lt_succ_iff.1 hlt_n)
        · have hi_eq : i = ⟨n + 1, hn⟩ := Fin.ext heq
          rw [hi_eq]; exact le_of_not_gt hlt
      · exact le_argmaxFinAux hk f n i (by have := i.2; omega)

/-- Constructive maximizer of `f : Fin k → α` on a nonempty finite prefix `Fin k`. -/
def argmaxFin {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k) (f : Fin k → α) : Fin k :=
  argmaxFinAux hk f (k - 1)

/-- Every index `i : Fin k` has value at most `f (argmaxFin hk f)`. -/
theorem le_argmaxFin {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k) (f : Fin k → α)
    (i : Fin k) : f i ≤ f (argmaxFin hk f) :=
  le_argmaxFinAux hk f (k - 1) i (Nat.le_pred_of_lt i.2)

/-- Constructive greedy minimum-entropy coupling loop (Kocaoglu et al. 2017): at each step,
picks `i = argmax pRem` and `j = argmax qRem`, assigns `δ = min (pRem i) (qRem j)` to `γ i j`,
subtracts `δ` from `pRem i` and `qRem j`, and accumulates the exact operation count. -/
def greedyMECLoop (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ℕ → (Fin k → ℝ) → (Fin l → ℝ) → (Fin k → Fin l → ℝ) → ℕ →
      (Fin k → Fin l → ℝ) × ℕ
  | 0, _, _, γ, ops => (γ, ops)
  | s + 1, pRem, qRem, γ, ops =>
      let i := argmaxFin hk pRem
      let j := argmaxFin hl qRem
      if pRem i ≤ 0 ∨ qRem j ≤ 0 then
        (γ, ops + (k + l))
      else
        let δ := min (pRem i) (qRem j)
        let γ' : Fin k → Fin l → ℝ := fun a b ↦ if a = i ∧ b = j then γ a b + δ else γ a b
        let p' : Fin k → ℝ := fun a ↦ if a = i then pRem a - δ else pRem a
        let q' : Fin l → ℝ := fun b ↦ if b = j then qRem b - δ else qRem b
        greedyMECLoop k l hk hl s p' q' γ' (ops + (k + l + 4))

private def nonzeroCount {k : ℕ} (v : Fin k → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ v i ≠ 0).card

private lemma nonzeroCount_le {k : ℕ} (v : Fin k → ℝ) : nonzeroCount v ≤ k := by
  simpa [nonzeroCount] using (Finset.card_filter_le (Finset.univ : Finset (Fin k)) _)

private lemma all_zero_of_nonzeroCount_eq_zero {k : ℕ} {v : Fin k → ℝ}
    (h0 : nonzeroCount v = 0) (i : Fin k) : v i = 0 := by
  by_contra hne
  have hmem : i ∈ Finset.univ.filter (fun a : Fin k ↦ v a ≠ 0) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩
  have hpos := Finset.card_pos.2 ⟨i, hmem⟩
  rw [nonzeroCount] at h0
  omega

private lemma sum_eq_zero_of_all_zero {k : ℕ} {u : Fin k → ℝ}
    (hu : ∀ i, 0 ≤ u i) (h0 : ∑ i, u i = 0) (i : Fin k) : u i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hu a).1 h0 i (Finset.mem_univ i)

private lemma greedyMECLoop_spec (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ∀ (s : ℕ) (pRem : Fin k → ℝ) (qRem : Fin l → ℝ) (γ : Fin k → Fin l → ℝ) (ops : ℕ),
      (∀ a, 0 ≤ pRem a) → (∀ b, 0 ≤ qRem b) →
      (∑ a, pRem a = ∑ b, qRem b) →
      (∀ a b, 0 ≤ γ a b) →
      nonzeroCount pRem + nonzeroCount qRem ≤ s →
      let res := greedyMECLoop k l hk hl s pRem qRem γ ops
      (∀ a b, 0 ≤ res.1 a b) ∧
        (∀ a, ∑ b, res.1 a b = (∑ b, γ a b) + pRem a) ∧
        (∀ b, ∑ a, res.1 a b = (∑ a, γ a b) + qRem b) ∧
        res.2 ≤ ops + s * (k + l + 4)
  | 0, pRem, qRem, γ, ops, _, _, _, hγ0, hs => by
      have hpc : nonzeroCount pRem = 0 := by omega
      have hqc : nonzeroCount qRem = 0 := by omega
      refine ⟨hγ0, fun a ↦ ?_, fun b ↦ ?_, by simp [greedyMECLoop]⟩
      · simp [greedyMECLoop, all_zero_of_nonzeroCount_eq_zero hpc a]
      · simp [greedyMECLoop, all_zero_of_nonzeroCount_eq_zero hqc b]
  | s + 1, pRem, qRem, γ, ops, hp0, hq0, hsum, hγ0, hs => by
      dsimp only [greedyMECLoop]
      set i := argmaxFin hk pRem
      set j := argmaxFin hl qRem
      split_ifs with hstop
      · have hpz : ∀ a, pRem a = 0 := by
          rcases hstop with hpi | hqj
          · exact fun a ↦ le_antisymm ((le_argmaxFin hk pRem a).trans hpi) (hp0 a)
          · have hqall : ∀ b, qRem b = 0 := fun b ↦
              le_antisymm ((le_argmaxFin hl qRem b).trans hqj) (hq0 b)
            exact sum_eq_zero_of_all_zero hp0 (hsum.trans (Finset.sum_eq_zero fun b _ ↦ hqall b))
        have hqz : ∀ b, qRem b = 0 :=
          sum_eq_zero_of_all_zero hq0 (hsum.symm.trans (Finset.sum_eq_zero fun a _ ↦ hpz a))
        refine ⟨hγ0, fun a ↦ by simp [hpz a], fun b ↦ by simp [hqz b], ?_⟩
        nlinarith
      · push Not at hstop
        rcases hstop with ⟨hpi_pos, hqj_pos⟩
        set δ := min (pRem i) (qRem j)
        have hδ_pos : 0 < δ := lt_min hpi_pos hqj_pos
        let γ' : Fin k → Fin l → ℝ := fun a b ↦ if a = i ∧ b = j then γ a b + δ else γ a b
        let p' : Fin k → ℝ := fun a ↦ if a = i then pRem a - δ else pRem a
        let q' : Fin l → ℝ := fun b ↦ if b = j then qRem b - δ else qRem b
        have hp'0 : ∀ a, 0 ≤ p' a := fun a ↦ by
          dsimp [p']; split_ifs with hai
          · subst hai; exact sub_nonneg.2 (min_le_left _ _)
          · exact hp0 a
        have hq'0 : ∀ b, 0 ≤ q' b := fun b ↦ by
          dsimp [q']; split_ifs with hbj
          · subst hbj; exact sub_nonneg.2 (min_le_right _ _)
          · exact hq0 b
        have hp'sum : ∑ a, p' a = (∑ a, pRem a) - δ := by
          rw [← Finset.add_sum_erase Finset.univ p' (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ pRem (Finset.mem_univ i)]
          have hrest : ∑ a ∈ Finset.univ.erase i, p' a = ∑ a ∈ Finset.univ.erase i, pRem a :=
            Finset.sum_congr rfl fun a ha ↦ ite_eq_right (Finset.ne_of_mem_erase ha)
          rw [hrest]; dsimp [p']; rw [ite_eq_left rfl]; ring
        have hq'sum : ∑ b, q' b = (∑ b, qRem b) - δ := by
          rw [← Finset.add_sum_erase Finset.univ q' (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ qRem (Finset.mem_univ j)]
          have hrest : ∑ b ∈ Finset.univ.erase j, q' b = ∑ b ∈ Finset.univ.erase j, qRem b :=
            Finset.sum_congr rfl fun b hb ↦ ite_eq_right (Finset.ne_of_mem_erase hb)
          rw [hrest]; dsimp [q']; rw [ite_eq_left rfl]; ring
        have hsum' : ∑ a, p' a = ∑ b, q' b := by rw [hp'sum, hq'sum, hsum]
        have hγ'0 : ∀ a b, 0 ≤ γ' a b := fun a b ↦ by
          dsimp [γ']; split_ifs
          · exact add_nonneg (hγ0 a b) hδ_pos.le
          · exact hγ0 a b
        have hp_le : nonzeroCount p' ≤ nonzeroCount pRem := by
          refine Finset.card_le_card fun a ha ↦ ?_
          rw [Finset.mem_filter] at ha ⊢
          refine ⟨Finset.mem_univ a, ?_⟩
          dsimp [p'] at ha
          split_ifs at ha with hai
          · subst hai; exact hpi_pos.ne'
          · exact ha.2
        have hq_le : nonzeroCount q' ≤ nonzeroCount qRem := by
          refine Finset.card_le_card fun b hb ↦ ?_
          rw [Finset.mem_filter] at hb ⊢
          refine ⟨Finset.mem_univ b, ?_⟩
          dsimp [q'] at hb
          split_ifs at hb with hbj
          · subst hbj; exact hqj_pos.ne'
          · exact hb.2
        have hdrop : nonzeroCount p' + nonzeroCount q' ≤ s := by
          by_cases hij : pRem i ≤ qRem j
          · have hp'i : p' i = 0 := by simp [p', δ, min_eq_left hij]
            have hsub : Finset.univ.filter (fun a ↦ p' a ≠ 0) ⊆
                (Finset.univ.filter fun a ↦ pRem a ≠ 0).erase i := by
              intro a ha
              rw [Finset.mem_filter] at ha
              have hne : a ≠ i := fun heq ↦ ha.2 (heq ▸ hp'i)
              refine Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ a, ?_⟩⟩
              dsimp only [p'] at ha; rw [ite_eq_right hne] at ha; exact ha.2
            have himem : i ∈ Finset.univ.filter (fun a ↦ pRem a ≠ 0) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ i, hpi_pos.ne'⟩
            have hp_lt : nonzeroCount p' + 1 ≤ nonzeroCount pRem := by
              have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem himem)
              have hpos := Finset.card_pos.2 ⟨i, himem⟩
              dsimp only [nonzeroCount] at hc hpos ⊢
              omega
            omega
          · have hji : qRem j ≤ pRem i := le_of_not_ge hij
            have hq'j : q' j = 0 := by simp [q', δ, min_eq_right hji]
            have hsub : Finset.univ.filter (fun b ↦ q' b ≠ 0) ⊆
                (Finset.univ.filter fun b ↦ qRem b ≠ 0).erase j := by
              intro b hb
              rw [Finset.mem_filter] at hb
              have hne : b ≠ j := fun heq ↦ hb.2 (heq ▸ hq'j)
              refine Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ b, ?_⟩⟩
              dsimp only [q'] at hb; rw [ite_eq_right hne] at hb; exact hb.2
            have hjmem : j ∈ Finset.univ.filter (fun b ↦ qRem b ≠ 0) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ j, hqj_pos.ne'⟩
            have hq_lt : nonzeroCount q' + 1 ≤ nonzeroCount qRem := by
              have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hjmem)
              have hpos := Finset.card_pos.2 ⟨j, hjmem⟩
              dsimp only [nonzeroCount] at hc hpos ⊢
              omega
            omega
        obtain ⟨hres0, hres_row, hres_col, hres_ops⟩ :=
          greedyMECLoop_spec k l hk hl s p' q' γ' (ops + (k + l + 4))
            hp'0 hq'0 hsum' hγ'0 hdrop
        refine ⟨hres0, fun a ↦ ?_, fun b ↦ ?_, ?_⟩
        · rw [hres_row a]
          by_cases ha : a = i
          · rw [ha]
            have hsum_row : ∑ b, γ' i b = (∑ b, γ i b) + δ := by
              rw [← Finset.add_sum_erase Finset.univ (γ' i) (Finset.mem_univ j),
                ← Finset.add_sum_erase Finset.univ (γ i) (Finset.mem_univ j)]
              have hrest : ∑ b ∈ Finset.univ.erase j, γ' i b =
                  ∑ b ∈ Finset.univ.erase j, γ i b :=
                Finset.sum_congr rfl fun b hb ↦ by
                  simp [γ', Finset.ne_of_mem_erase hb]
              rw [hrest]; simp only [γ', ite_eq_left (And.intro rfl rfl)]; ring
            rw [hsum_row]; dsimp [p']; rw [ite_eq_left rfl]; ring
          · have hsum_row : ∑ b, γ' a b = ∑ b, γ a b :=
              Finset.sum_congr rfl fun b _ ↦ by simp [γ', ha]
            rw [hsum_row]; dsimp [p']; rw [ite_eq_right ha]
        · rw [hres_col b]
          by_cases hb : b = j
          · rw [hb]
            have hsum_col : ∑ a, γ' a j = (∑ a, γ a j) + δ := by
              rw [← Finset.add_sum_erase Finset.univ (fun a ↦ γ' a j) (Finset.mem_univ i),
                ← Finset.add_sum_erase Finset.univ (fun a ↦ γ a j) (Finset.mem_univ i)]
              have hrest : ∑ a ∈ Finset.univ.erase i, γ' a j =
                  ∑ a ∈ Finset.univ.erase i, γ a j :=
                Finset.sum_congr rfl fun a ha ↦ by
                  simp [γ', Finset.ne_of_mem_erase ha]
              rw [hrest]; simp only [γ', ite_eq_left (And.intro rfl rfl)]; ring
            rw [hsum_col]; dsimp [q']; rw [ite_eq_left rfl]; ring
          · have hsum_col : ∑ a, γ' a b = ∑ a, γ a b :=
              Finset.sum_congr rfl fun a _ ↦ by simp [γ', hb]
            rw [hsum_col]; dsimp [q']; rw [ite_eq_right hb]
        · calc
            (greedyMECLoop k l hk hl s p' q' γ' (ops + (k + l + 4))).2
              ≤ ops + (k + l + 4) + s * (k + l + 4) := hres_ops
            _ = ops + (s + 1) * (k + l + 4) := by ring

/-- Constructive greedy MEC table and operation count on weight vectors `p : Fin k → ℝ` and
`q : Fin l → ℝ`. -/
def greedyMECTableWithOps {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (p : Fin k → ℝ) (q : Fin l → ℝ) : (Fin k → Fin l → ℝ) × ℕ :=
  greedyMECLoop k l hk hl (k + l) p q (fun _ _ ↦ 0) 0

/-- Constructive greedy MEC coupling table on `Fin k × Fin l`. -/
def greedyMECTable {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (p : Fin k → ℝ) (q : Fin l → ℝ) : Fin k → Fin l → ℝ :=
  (greedyMECTableWithOps hk hl p q).1

/-- Executed operation counter of `greedyMECTable`. -/
def greedyMECTableOps {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (p : Fin k → ℝ) (q : Fin l → ℝ) : ℕ :=
  (greedyMECTableWithOps hk hl p q).2

/-- Every entry of `greedyMECTable` is nonnegative. -/
theorem greedyMECTable_nonneg {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {p : Fin k → ℝ} {q : Fin l → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ a, p a = ∑ b, q b) (a : Fin k) (b : Fin l) :
    0 ≤ greedyMECTable hk hl p q a b :=
  (greedyMECLoop_spec k l hk hl (k + l) p q (fun _ _ ↦ 0) 0 hp hq hsum
    (fun _ _ ↦ le_rfl) (Nat.add_le_add (nonzeroCount_le p) (nonzeroCount_le q))).1 a b

/-- Row sums of `greedyMECTable` recover `p`. -/
theorem greedyMECTable_row_sum {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {p : Fin k → ℝ} {q : Fin l → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ a, p a = ∑ b, q b) (a : Fin k) :
    ∑ b, greedyMECTable hk hl p q a b = p a := by
  have h := (greedyMECLoop_spec k l hk hl (k + l) p q (fun _ _ ↦ 0) 0 hp hq hsum
    (fun _ _ ↦ le_rfl) (Nat.add_le_add (nonzeroCount_le p) (nonzeroCount_le q))).2.1 a
  dsimp only [greedyMECTable, greedyMECTableWithOps]
  simpa only [Finset.sum_const_zero, zero_add] using h

/-- Column sums of `greedyMECTable` recover `q`. -/
theorem greedyMECTable_col_sum {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {p : Fin k → ℝ} {q : Fin l → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ a, p a = ∑ b, q b) (b : Fin l) :
    ∑ a, greedyMECTable hk hl p q a b = q b := by
  have h := (greedyMECLoop_spec k l hk hl (k + l) p q (fun _ _ ↦ 0) 0 hp hq hsum
    (fun _ _ ↦ le_rfl) (Nat.add_le_add (nonzeroCount_le p) (nonzeroCount_le q))).2.2.1 b
  dsimp only [greedyMECTable, greedyMECTableWithOps]
  simpa only [Finset.sum_const_zero, zero_add] using h

/-- Quadratic operation-count bound for `greedyMECTableOps`. -/
theorem greedyMECTableOps_le {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {p : Fin k → ℝ} {q : Fin l → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ a, p a = ∑ b, q b) :
    greedyMECTableOps hk hl p q ≤ 4 * (k + l + 1) ^ 2 := by
  have h := (greedyMECLoop_spec k l hk hl (k + l) p q (fun _ _ ↦ 0) 0 hp hq hsum
    (fun _ _ ↦ le_rfl) (Nat.add_le_add (nonzeroCount_le p) (nonzeroCount_le q))).2.2.2
  rw [zero_add] at h
  exact h.trans (by nlinarith)

/-- Real-valued probability vector of `p : PMF B` indexed by `Fin (Fintype.card B)`. -/
def pmfFinVec {B : Type*} [Fintype B] (p : PMF B) : Fin (Fintype.card B) → ℝ :=
  fun i ↦ (p ((Fintype.equivFin B).symm i)).toReal
private lemma pmfFinVec_sum_eq_one {B : Type*} [Fintype B] (p : PMF B) :
    ∑ i, pmfFinVec p i = 1 :=
  (Fintype.sum_equiv (Fintype.equivFin B).symm (pmfFinVec p) (fun b ↦ (p b).toReal)
    fun _ ↦ rfl).trans p.sum_toReal_eq_one
private lemma greedyMEC_table_PMF_props {B Y : Type*} [Fintype B] [Fintype Y]
    (p : PMF B) (q : PMF Y) :
    (∀ i, 0 ≤ pmfFinVec p i) ∧ (∀ j, 0 ≤ pmfFinVec q j) ∧
      (∑ i, pmfFinVec p i = ∑ j, pmfFinVec q j) :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, fun _ ↦ ENNReal.toReal_nonneg,
    (pmfFinVec_sum_eq_one p).trans (pmfFinVec_sum_eq_one q).symm⟩
/-- Pointwise entry of `greedyMEC p q` at `z : B × Y` computed from `greedyMECTable`. -/
def greedyMECEntry {B Y : Type*} [Fintype B] [Fintype Y]
    (p : PMF B) (q : PMF Y) (z : B × Y) : ℝ≥0∞ :=
  ENNReal.ofReal (greedyMECTable (Fintype.card_pos_iff.2 ⟨p.support_nonempty.some⟩)
    (Fintype.card_pos_iff.2 ⟨q.support_nonempty.some⟩)
    (pmfFinVec p) (pmfFinVec q) (Fintype.equivFin B z.1) (Fintype.equivFin Y z.2))
private lemma greedyMEC_row_sum {B Y : Type*} [Fintype B] [Fintype Y]
    (p : PMF B) (q : PMF Y) (b : B) : ∑ y : Y, greedyMECEntry p q (b, y) = p b := by
  obtain ⟨hp0, hq0, hsum⟩ := greedyMEC_table_PMF_props p q
  rw [show (∑ y : Y, greedyMECEntry p q (b, y)) = ∑ y : Y, ENNReal.ofReal (greedyMECTable _ _
      (pmfFinVec p) (pmfFinVec q) (Fintype.equivFin B b) (Fintype.equivFin Y y)) from rfl,
    ← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ greedyMECTable_nonneg _ _ hp0 hq0 hsum _ _,
    Fintype.sum_equiv (Fintype.equivFin Y)
      (fun y ↦ greedyMECTable _ _ (pmfFinVec p) (pmfFinVec q)
        (Fintype.equivFin B b) (Fintype.equivFin Y y))
      (fun j ↦ greedyMECTable _ _ (pmfFinVec p) (pmfFinVec q) (Fintype.equivFin B b) j)
      (fun _ ↦ rfl),
    greedyMECTable_row_sum _ _ hp0 hq0 hsum]
  simp [pmfFinVec, ENNReal.ofReal_toReal (p.apply_ne_top b)]
/-- Normalization of `greedyMECEntry` over `B × Y`. -/
lemma greedyMEC_sum_eq_one {B Y : Type*} [Fintype B] [Fintype Y] (p : PMF B) (q : PMF Y) :
    ∑ z : B × Y, greedyMECEntry p q z = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [greedyMEC_row_sum p q]
  exact (tsum_fintype fun b ↦ p b).symm.trans p.tsum_coe
/-- Constructive greedy minimum-entropy coupling `greedyMEC p q : PMF (B × Y)` built from
`greedyMECTable`. -/
def greedyMEC {B Y : Type*} [Fintype B] [Fintype Y] (p : PMF B) (q : PMF Y) : PMF (B × Y) :=
  PMF.ofFintype (greedyMECEntry p q) (greedyMEC_sum_eq_one p q)
/-- Executed operation counter `greedyMECOps p q` of `greedyMEC p q`. -/
def greedyMECOps {B Y : Type*} [Fintype B] [Fintype Y] (p : PMF B) (q : PMF Y) : ℕ :=
  greedyMECTableOps (Fintype.card_pos_iff.2 ⟨p.support_nonempty.some⟩)
    (Fintype.card_pos_iff.2 ⟨q.support_nonempty.some⟩) (pmfFinVec p) (pmfFinVec q)
/-- **Correctness of `greedyMEC`**: `greedyMEC p q` is a valid coupling of `p` and `q`. -/
theorem isPMFCoupling_greedyMEC {B Y : Type*} [Fintype B] [Fintype Y] (p : PMF B) (q : PMF Y) :
    IsPMFCoupling (greedyMEC p q) p q := by
  obtain ⟨hp0, hq0, hsum⟩ := greedyMEC_table_PMF_props p q
  refine (isPMFCoupling_iff_sum_fintype _ p q).2 ⟨fun y ↦ ?_, fun b ↦ greedyMEC_row_sum p q b⟩
  change ∑ b : B, ENNReal.ofReal (greedyMECTable _ _ (pmfFinVec p) (pmfFinVec q)
    (Fintype.equivFin B b) (Fintype.equivFin Y y)) = q y
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ greedyMECTable_nonneg _ _ hp0 hq0 hsum _ _,
    Fintype.sum_equiv (Fintype.equivFin B)
      (fun b ↦ greedyMECTable _ _ (pmfFinVec p) (pmfFinVec q)
        (Fintype.equivFin B b) (Fintype.equivFin Y y))
      (fun i ↦ greedyMECTable _ _ (pmfFinVec p) (pmfFinVec q) i (Fintype.equivFin Y y))
      (fun _ ↦ rfl),
    greedyMECTable_col_sum _ _ hp0 hq0 hsum]
  simp [pmfFinVec, ENNReal.ofReal_toReal (q.apply_ne_top y)]
/-- **Polynomial complexity of `greedyMEC`**: `greedyMECOps p q ≤ 4 * (|B| + |Y| + 1)^2`. -/
theorem greedyMECOps_le {B Y : Type*} [Fintype B] [Fintype Y] (p : PMF B) (q : PMF Y) :
    greedyMECOps p q ≤ 4 * (Fintype.card B + Fintype.card Y + 1) ^ 2 := by
  obtain ⟨hp0, hq0, hsum⟩ := greedyMEC_table_PMF_props p q
  exact greedyMECTableOps_le _ _ hp0 hq0 hsum
end GreedyMEC
/-! ## Section 3: Counted Generic IMEC (Proposition 3.3) -/
section CountedGenericIMEC

/-- Multi-step IMEC chain driven by a partition-selection routine `partFinder` and `greedyMEC`. -/
def imecRunChain {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ) :
    ∀ m : ℕ, PMF (X × PrefixSpace Y m)
  | 0 => indepCoupling μ (PMF.pure PUnit.unit)
  | m + 1 =>
      let prev := imecRunChain μ νCond partFinder m
      imecStepCoupling prev (autoregressiveMarginal νCond m)
        (fun h ↦ (partFinder m h (posteriorPMF prev h)).1)
        (fun h ↦ greedyMEC
          ((partFinder m h (posteriorPMF prev h)).1.blockPMF (posteriorPMF prev h))
          (νCond m h))
        (fun _ ↦ isPMFCoupling_greedyMEC _ _)

/-- Base case $m = 0$ of `imecRunChain`. -/
@[simp, grind =]
lemma imecRunChain_zero {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ) :
    imecRunChain μ νCond partFinder 0 = indepCoupling μ (PMF.pure PUnit.unit) := rfl

/-- Inductive step of `imecRunChain`. -/
@[simp, grind =]
lemma imecRunChain_succ {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ) (m : ℕ) :
    imecRunChain μ νCond partFinder (m + 1) =
      imecStepCoupling (imecRunChain μ νCond partFinder m) (autoregressiveMarginal νCond m)
        (fun h ↦ (partFinder m h (posteriorPMF (imecRunChain μ νCond partFinder m) h)).1)
        (fun h ↦ greedyMEC
          ((partFinder m h (posteriorPMF (imecRunChain μ νCond partFinder m) h)).1.blockPMF
            (posteriorPMF (imecRunChain μ νCond partFinder m) h))
          (νCond m h))
        (fun _ ↦ isPMFCoupling_greedyMEC _ _) := rfl

/-- `imecRunChain` produces a valid coupling of `μ` and `autoregressiveMarginal νCond m`. -/
theorem isPMFCoupling_imecRunChain {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ) :
    ∀ m : ℕ,
      IsPMFCoupling (imecRunChain μ νCond partFinder m) μ (autoregressiveMarginal νCond m)
  | 0 => isPMFCoupling_indepCoupling μ (PMF.pure PUnit.unit)
  | m + 1 => isPMFCoupling_imecStepCoupling (isPMFCoupling_imecRunChain μ νCond partFinder m) _ _ _

/-- Output state of `imecRunCounted` along a trajectory `(x, y₁, ..., y_m)`:
the current posterior over `X`, the last step's conditional sampling weights over `Y (m - 1)`
(or unit weights at $m = 0$), and the total executed operation count. -/
structure IMECRunResult (X : Type*) (Y : ℕ → Type*) (m : ℕ) where
  /-- Current posterior distribution over `X`. -/
  posterior : PMF X
  /-- Conditional distribution $\gamma(Y_j \mid \mathcal{B}_P(x), Y_{1:j-1})$ evaluated at the
  last executed step (uniform/pure on `PUnit` at step 0). -/
  lastCond : (if m = 0 then PUnit else Y (m - 1)) → ℝ≥0∞
  /-- Total executed operations across all `m` steps. -/
  ops : ℕ

/-- Counted generic IMEC runner explicitly executing the four phases of Appendix B.1 along a
trajectory `(x, h)`:
1. calls `partFinder` and forms `pB := P.blockPMF p`,
2. calls `greedyMEC pB (νCond m hPrev)`,
3. updates the Bayes posterior (falling back to `μ` on zero-probability prefixes),
4. evaluates the conditional distribution over `Y m` at `P.blockFun x`. -/
def imecRunCounted {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ)
    (x : X) : ∀ m : ℕ, PrefixSpace Y m → IMECRunResult X Y m
  | 0, _ => ⟨μ, fun _ ↦ 1, 0⟩
  | m + 1, (hPrev, y) =>
      let prevRes := imecRunCounted μ νCond partFinder x m hPrev
      let p := prevRes.posterior
      let (P, findOps) := partFinder m hPrev p
      let pB := P.blockPMF p
      let γB := greedyMEC pB (νCond m hPrev)
      let mecOps := greedyMECOps pB (νCond m hPrev)
      let margOps := (P.blocks.card + 1) * (Fintype.card (Y m) + 1)
      let condOps := Fintype.card (Y m) + 1
      let pNext :=
        if autoregressiveMarginal νCond m hPrev * νCond m hPrev y = 0 then μ
        else posteriorPMF (liftBlockCoupling P p γB (isPMFCoupling_greedyMEC pB (νCond m hPrev))) y
      let condDist : Y m → ℝ≥0∞ := fun y' ↦ γB (P.blockFun x, y') * (pB (P.blockFun x))⁻¹
      ⟨pNext, condDist, prevRes.ops + findOps + mecOps + margOps + condOps⟩

/-- Executed operation count of `imecRunCounted`. -/
def imecRunCountedOps {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ)
    (x : X) {m : ℕ} (h : PrefixSpace Y m) : ℕ :=
  (imecRunCounted μ νCond partFinder x m h).ops

/-- **Posterior correctness of `imecRunCounted`**: the posterior maintained by `imecRunCounted`
equals `posteriorPMF (imecRunChain μ νCond partFinder m) h`. -/
theorem imecRunCounted_posterior_eq {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ)
    (x : X) :
    ∀ (m : ℕ) (h : PrefixSpace Y m),
      (imecRunCounted μ νCond partFinder x m h).posterior =
        posteriorPMF (imecRunChain μ νCond partFinder m) h
  | 0, h => by
      dsimp only [PrefixSpace] at h
      dsimp only [imecRunCounted]
      rw [imecRunChain_zero]
      exact (posteriorPMF_indepCoupling_pure_unit μ h).symm
  | m + 1, (hPrev, y) => by
      have ih := imecRunCounted_posterior_eq μ νCond partFinder x m hPrev
      have hcoup := isPMFCoupling_imecRunChain μ νCond partFinder m
      dsimp only [imecRunCounted]
      split_ifs with h0
      · exact (posteriorPMF_imecStepCoupling_eq_of_eq_zero hcoup _ _ _ h0).symm
      · obtain ⟨hh, hy⟩ := mul_ne_zero_iff.1 h0
        have heq := (posteriorPMF_imecStepCoupling_eq hcoup
          (fun h ↦ (partFinder m h (posteriorPMF (imecRunChain μ νCond partFinder m) h)).1)
          (fun h ↦ greedyMEC
            ((partFinder m h (posteriorPMF (imecRunChain μ νCond partFinder m) h)).1.blockPMF
              (posteriorPMF (imecRunChain μ νCond partFinder m) h))
            (νCond m h))
          (fun _ ↦ isPMFCoupling_greedyMEC _ _) hh hy).symm
        rw [imecLocalCoupling_def, ← imecRunChain_succ] at heq
        let stepPost : PMF X → PMF X := fun q ↦
          posteriorPMF (liftBlockCoupling (partFinder m hPrev q).1 q
            (greedyMEC ((partFinder m hPrev q).1.blockPMF q) (νCond m hPrev))
            (isPMFCoupling_greedyMEC _ _)) y
        exact (congrArg stepPost ih).trans heq
/-- **Conditional-sampling correctness of `imecRunCounted`**: when
`(imecRunChain ... m) (x, h) ≠ 0`, the conditional weights `lastCond` computed at step `m + 1`
equal the true conditional next-step probabilities of `imecRunChain ... (m + 1)`. -/
theorem imecRunCounted_condNext_eq {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ)
    (x : X) {m : ℕ} {hPrev : PrefixSpace Y m} (yObs : Y m)
    (hxh : imecRunChain μ νCond partFinder m (x, hPrev) ≠ 0) (y : Y m) :
    (imecRunCounted μ νCond partFinder x (m + 1) (hPrev, yObs)).lastCond y =
      imecRunChain μ νCond partFinder (m + 1) (x, (hPrev, y)) *
        (imecRunChain μ νCond partFinder m (x, hPrev))⁻¹ := by
  have ih := imecRunCounted_posterior_eq μ νCond partFinder x m hPrev
  have hcoup := isPMFCoupling_imecRunChain μ νCond partFinder m
  have hcond := condNext_imecStepCoupling_eq_blockCond hcoup
    (fun h ↦ (partFinder m h (posteriorPMF (imecRunChain μ νCond partFinder m) h)).1)
    (fun h ↦ greedyMEC ((partFinder m h (posteriorPMF (imecRunChain μ νCond partFinder m)
      h)).1.blockPMF (posteriorPMF (imecRunChain μ νCond partFinder m) h)) (νCond m h))
    (fun _ ↦ isPMFCoupling_greedyMEC _ _) hxh y
  rw [← imecRunChain_succ] at hcond
  dsimp only [imecRunCounted]
  set p := (imecRunCounted μ νCond partFinder x m hPrev).posterior
  clear_value p; subst ih; exact hcond.symm
/-- **Proposition 3.3 (`\label{prop:imec}`, IMEC Runtime)**: if at every step `j < m` the
partition selector returns a partition with at most `blockBound` blocks in at most `partCost`
operations and `|Y j| ≤ M`, then `imecRunCountedOps` over `m` steps is bounded by
`m * (partCost + 6 * (blockBound + M + 1)^2)`. -/
theorem prop_imec_runtime {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ)
    (partCost blockBound M : ℕ)
    (hpart : ∀ (j : ℕ) (h : PrefixSpace Y j) (p : PMF X),
      (partFinder j h p).1.blocks.card ≤ blockBound ∧ (partFinder j h p).2 ≤ partCost) :
    ∀ (m : ℕ) (x : X) (h : PrefixSpace Y m), (∀ j < m, Fintype.card (Y j) ≤ M) →
      imecRunCountedOps μ νCond partFinder x h ≤ m * (partCost + 6 * (blockBound + M + 1) ^ 2)
  | 0, _, _, _ => by simp [imecRunCountedOps, imecRunCounted]
  | m + 1, x, (hPrev, _), hY => by
      have ih : (imecRunCounted μ νCond partFinder x m hPrev).ops ≤
          m * (partCost + 6 * (blockBound + M + 1) ^ 2) :=
        prop_imec_runtime μ νCond partFinder partCost blockBound M hpart m x hPrev
          (fun j hj ↦ hY j (Nat.lt_succ_of_lt hj))
      set p := (imecRunCounted μ νCond partFinder x m hPrev).posterior
      obtain ⟨hblocks, hfind⟩ := hpart m hPrev p
      have hYm : Fintype.card (Y m) ≤ M := hY m (Nat.lt_succ_self m)
      have hmec := greedyMECOps_le ((partFinder m hPrev p).1.blockPMF p) (νCond m hPrev)
      rw [Fintype.card_coe] at hmec
      have hmec' : greedyMECOps ((partFinder m hPrev p).1.blockPMF p) (νCond m hPrev) ≤
          4 * (blockBound + M + 1) ^ 2 :=
        hmec.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2))
      have h1 : (partFinder m hPrev p).1.blocks.card + 1 ≤ blockBound + M + 1 := by omega
      have h2 : Fintype.card (Y m) + 1 ≤ blockBound + M + 1 := by omega
      have hmarg : ((partFinder m hPrev p).1.blocks.card + 1) * (Fintype.card (Y m) + 1) ≤
          (blockBound + M + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul h1 h2
      have hle : Fintype.card (Y m) + 1 ≤ (blockBound + M + 1) ^ 2 :=
        h2.trans (Nat.le_self_pow (by decide : 2 ≠ 0) (blockBound + M + 1))
      have hstep : (partFinder m hPrev p).2 +
          (greedyMECOps ((partFinder m hPrev p).1.blockPMF p) (νCond m hPrev) +
          (((partFinder m hPrev p).1.blocks.card + 1) * (Fintype.card (Y m) + 1) +
          (Fintype.card (Y m) + 1))) ≤ partCost + 6 * (blockBound + M + 1) ^ 2 := by
        omega
      have hrhs : (m + 1) * (partCost + 6 * (blockBound + M + 1) ^ 2) =
          m * (partCost + 6 * (blockBound + M + 1) ^ 2) +
            (partCost + 6 * (blockBound + M + 1) ^ 2) := by ring
      dsimp only [imecRunCountedOps, imecRunCounted]; rw [hrhs]
      simp only [add_assoc]
      exact Nat.add_le_add ih hstep

private lemma imecRunChain_eq_imecChainCouplingWith {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ) :
    ∀ m : ℕ, imecRunChain μ νCond partFinder m =
        imecChainCouplingWith μ νCond
          (fun j h ↦ (partFinder j h (posteriorPMF (imecRunChain μ νCond partFinder j) h)).1)
          (fun j h p ↦ ⟨greedyMEC ((partFinder j h
            (posteriorPMF (imecRunChain μ νCond partFinder j) h)).1.blockPMF p) (νCond j h),
            isPMFCoupling_greedyMEC _ _⟩) m
  | 0 => rfl
  | m + 1 => by
      have ih := imecRunChain_eq_imecChainCouplingWith μ νCond partFinder m
      rw [imecRunChain_succ, imecChainCouplingWith_succ]
      ext ⟨x, ⟨h, y⟩⟩
      erw [imecStepCoupling_apply, imecStepCoupling_apply, imecLocalCoupling_apply,
        imecLocalCoupling_apply, ih]
/-- **Optimality-paired Proposition 3.3**: when `partFinder` returns a
maximum-entropy partition in `𝔓` containing `singletonPartition X` with at most `blockBound`
blocks in at most `partCost` operations, `imecRunChain` is a valid coupling whose partitions are
zero-probability equivalent to singletons, `imecRunCountedOps` is polynomially bounded, and any
$\varepsilon$-approximate MEC guarantee on `greedyMEC` yields greedy step-wise joint-entropy
optimality. -/
theorem prop_imec_runtime_of_isMaxEntropyPartitionIn {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (partFinder : ∀ m : ℕ, PrefixSpace Y m → PMF X → SetPartition X × ℕ)
    {𝔓 : Set (SetPartition X)} (hs : singletonPartition X ∈ 𝔓)
    (hMax : ∀ (j : ℕ) (h : PrefixSpace Y j) (p : PMF X),
      IsMaxEntropyPartitionIn 𝔓 p (partFinder j h p).1)
    (partCost blockBound M : ℕ)
    (hpart : ∀ (j : ℕ) (h : PrefixSpace Y j) (p : PMF X),
      (partFinder j h p).1.blocks.card ≤ blockBound ∧ (partFinder j h p).2 ≤ partCost)
    (m : ℕ) (x : X) (h : PrefixSpace Y m) (hY : ∀ j < m, Fintype.card (Y j) ≤ M) :
    IsPMFCoupling (imecRunChain μ νCond partFinder m) μ (autoregressiveMarginal νCond m) ∧
    (∀ (j : ℕ) (hj : PrefixSpace Y j),
      (partFinder j hj (posteriorPMF (imecRunChain μ νCond partFinder j)
        hj)).1.IsZeroProbEquivSingleton
        (posteriorPMF (imecRunChain μ νCond partFinder j) hj)) ∧
    imecRunCountedOps μ νCond partFinder x h ≤ m * (partCost + 6 * (blockBound + M + 1) ^ 2) ∧
    (∀ {ε : ℝ},
      (∀ hm : PrefixSpace Y m, let pm := posteriorPMF (imecRunChain μ νCond partFinder m) hm
        IsApproxMEC ε (greedyMEC ((partFinder m hm pm).1.blockPMF pm) (νCond m hm))
          ((partFinder m hm pm).1.blockPMF pm) (νCond m hm)) →
      ∀ {γ_tilde : PMF (X × PrefixSpace Y (m + 1))},
        IsPMFCoupling γ_tilde μ (autoregressiveMarginal νCond (m + 1)) →
        γ_tilde.map (fun z ↦ (z.1, z.2.1)) = imecRunChain μ νCond partFinder m →
        jointEntropy (imecRunChain μ νCond partFinder (m + 1)) ≤ jointEntropy γ_tilde + ε) := by
  refine ⟨isPMFCoupling_imecRunChain μ νCond partFinder m,
    fun j hj ↦ IsMaxEntropyPartitionIn.isZeroProbEquivSingleton_of_singletonPartition_mem
      (hMax j hj _) hs,
    prop_imec_runtime μ νCond partFinder partCost blockBound M hpart m x h hY, ?_⟩
  intro ε hMEC γ_tilde hγ_tilde hpref
  let P_run : ∀ j : ℕ, PrefixSpace Y j → SetPartition X :=
    fun j hj ↦ (partFinder j hj (posteriorPMF (imecRunChain μ νCond partFinder j) hj)).1
  let mec_run : ∀ (j : ℕ) (hj : PrefixSpace Y j) (p : PMF X),
      {γB : PMF ((P_run j hj).blocks × Y j) //
        IsPMFCoupling γB ((P_run j hj).blockPMF p) (νCond j hj)} :=
    fun j hj p ↦ ⟨greedyMEC ((P_run j hj).blockPMF p) (νCond j hj), isPMFCoupling_greedyMEC _ _⟩
  have hm := imecRunChain_eq_imecChainCouplingWith μ νCond partFinder m
  have hm1 := imecRunChain_eq_imecChainCouplingWith μ νCond partFinder (m + 1)
  rw [hm1]
  refine jointEntropy_imecChainCouplingWith_succ_le_add_eps hs P_run mec_run m
    (fun hm' ↦ hm ▸ hMax m hm' _) (fun hm' ↦ hm ▸ hMEC hm') hγ_tilde (hm ▸ hpref)
end CountedGenericIMEC
/-! ## Section 4: Counted TIMEC (Corollary 3.4) -/
section CountedTIMEC
/-- Partition selector for Tabular IMEC: returns `singletonPartition X` with `|X|` mass-copy
operations and zero search comparisons. -/
def timecPartFinder (X : Type*) [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} (m : ℕ) (_ : PrefixSpace Y m) (_ : PMF X) : SetPartition X × ℕ :=
  (singletonPartition X, Fintype.card X)
/-- Counted TIMEC runner specializing `imecRunCounted` to `timecPartFinder`. -/
def timecRunCounted {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (x : X) (m : ℕ) (h : PrefixSpace Y m) : IMECRunResult X Y m :=
  imecRunCounted μ νCond (timecPartFinder X) x m h
/-- Executed operation count of `timecRunCounted`. -/
def timecRunCountedOps {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (x : X) {m : ℕ} (h : PrefixSpace Y m) : ℕ :=
  (timecRunCounted μ νCond x m h).ops
/-- Multi-step TIMEC chain driven by `greedyMEC`. -/
def timecRunCoupling {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (m : ℕ) : PMF (X × PrefixSpace Y m) :=
  timecChainCoupling μ νCond
    (fun j h p ↦ ⟨greedyMEC ((singletonPartition X).blockPMF p) (νCond j h),
      isPMFCoupling_greedyMEC _ _⟩) m
/-- **Correctness of `timecRunCoupling`**: `timecRunCoupling μ νCond m` is a valid coupling of `μ`
and `autoregressiveMarginal νCond m`, and agrees with `imecRunChain` and `timecRunCounted`. -/
theorem isPMFCoupling_timecRunCoupling {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) (m : ℕ) :
    IsPMFCoupling (timecRunCoupling μ νCond m) μ (autoregressiveMarginal νCond m) :=
  isPMFCoupling_timecChainCoupling μ νCond _ m
private lemma imecRunChain_timecPartFinder_eq {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) :
    ∀ m : ℕ, imecRunChain μ νCond (timecPartFinder X) m = timecRunCoupling μ νCond m
  | 0 => rfl
  | m + 1 => by
      have ih := imecRunChain_timecPartFinder_eq μ νCond m
      dsimp only [imecRunChain, timecRunCoupling, timecChainCoupling, timecPartFinder]
      rw [imecChainCouplingWith_succ]
      ext ⟨x, ⟨h, y⟩⟩
      erw [imecStepCoupling_apply, imecStepCoupling_apply, imecLocalCoupling_apply,
        imecLocalCoupling_apply, ih]; rfl
/-- Posterior agreement between `timecRunCounted` and `timecRunCoupling`. -/
theorem timecRunCounted_posterior_eq {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (x : X) (m : ℕ) (h : PrefixSpace Y m) :
    (timecRunCounted μ νCond x m h).posterior =
      posteriorPMF (timecRunCoupling μ νCond m) h := by
  rw [← imecRunChain_timecPartFinder_eq]
  exact imecRunCounted_posterior_eq μ νCond (timecPartFinder X) x m h
/-- **Corollary 3.4 (`\label{prop:timec}`, TIMEC Runtime)**: if `|Y j| ≤ M` for all `j < m`,
then `timecRunCountedOps` is bounded by `7 * m * (|X| + M + 1)^2`, polynomial in
$M = \max_j |\mathbb{Y}_j|, |\mathbb{X}|, m$. -/
theorem cor_timec_runtime {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (M m : ℕ) (x : X) (h : PrefixSpace Y m) (hY : ∀ j < m, Fintype.card (Y j) ≤ M) :
    timecRunCountedOps μ νCond x h ≤ 7 * m * (Fintype.card X + M + 1) ^ 2 := by
  have hpart : ∀ (j : ℕ) (hj : PrefixSpace Y j) (p : PMF X),
      (timecPartFinder X j hj p).1.blocks.card ≤ Fintype.card X ∧
        (timecPartFinder X j hj p).2 ≤ Fintype.card X := fun _ _ _ ↦ by simp [timecPartFinder]
  have hrun := prop_imec_runtime μ νCond (timecPartFinder X)
    (Fintype.card X) (Fintype.card X) M hpart m x h hY
  have hcard_le : Fintype.card X ≤ (Fintype.card X + M + 1) ^ 2 :=
    (by omega : Fintype.card X ≤ Fintype.card X + M + 1).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card X + M + 1))
  have hstep : Fintype.card X + 6 * (Fintype.card X + M + 1) ^ 2 ≤
      7 * (Fintype.card X + M + 1) ^ 2 := by omega
  calc
    timecRunCountedOps μ νCond x h
      ≤ m * (Fintype.card X + 6 * (Fintype.card X + M + 1) ^ 2) := hrun
    _ ≤ m * (7 * (Fintype.card X + M + 1) ^ 2) := Nat.mul_le_mul_left m hstep
    _ = 7 * m * (Fintype.card X + M + 1) ^ 2 := by ring
/-- **Forward/inverse generative equivalence for TIMEC (Algorithms 1 & 5)**: both
`imecForwardJoint` and `imecInverseJoint` specialized to `singletonPartition X` and `greedyMEC`
agree with `timecRunCoupling`. -/
theorem timecRunCoupling_forward_eq_inverse {X : Type*} [Fintype X] [DecidableEq X]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) (m : ℕ) :
    let P : ∀ j : ℕ, PrefixSpace Y j → SetPartition X := fun _ _ ↦ singletonPartition X
    let mec : ∀ (j : ℕ) (h : PrefixSpace Y j) (p : PMF X),
        {γB : PMF ((P j h).blocks × Y j) // IsPMFCoupling γB ((P j h).blockPMF p) (νCond j h)} :=
      fun j h p ↦ ⟨greedyMEC ((singletonPartition X).blockPMF p) (νCond j h),
        isPMFCoupling_greedyMEC _ _⟩
    imecForwardJoint μ νCond P mec m = timecRunCoupling μ νCond m ∧
    imecInverseJoint μ νCond P mec m = timecRunCoupling μ νCond m ∧
    imecForwardJoint μ νCond P mec m = imecInverseJoint μ νCond P mec m := by
  intro P mec
  exact ⟨imecForwardJoint_eq_imecChainCouplingWith μ νCond P mec m,
    imecInverseJoint_eq_imecChainCouplingWith μ νCond P mec m,
    imecForwardJoint_eq_imecInverseJoint μ νCond P mec m⟩
end CountedTIMEC
/-! ## Section 5: Counted FIMEC (Corollary 3.5) -/
section CountedFIMEC
/-- Output state of `fimecRunCounted` maintaining **only** the `n` coordinate marginals
`(μ_i : PMF (X i))` (avoiding the $|\mathbb{X}| = N^n$ tabular posterior). -/
structure FIMECRunResult (ι : Type*) (X : ι → Type*) (Y : ℕ → Type*) (m : ℕ) where
  /-- Current factored coordinate marginals `marginals i : PMF (X i)`. -/
  marginals : ∀ i : ι, PMF (X i)
  /-- Cumulative trajectory probability $\nu_m(h)$ (used to track zero-probability prefixes). -/
  prefixProb : ℝ≥0∞
  /-- Conditional distribution $\gamma(Y_j \mid x_{i^*}, Y_{1:j-1})$ at the last executed step. -/
  lastCond : (if m = 0 then PUnit else Y (m - 1)) → ℝ≥0∞
  /-- Total executed operations across all `m` steps. -/
  ops : ℕ
/-- Counted factored IMEC runner maintaining only the `n` coordinate marginals `∀ i, PMF (X i)`.
At each step `j`:
1. evaluates the `n` coordinate entropies and chooses `i* = argmax_i H(μ_i)` in
   `(∑ i, |X i|) + n` ops,
2. runs `greedyMEC` on `(μ_{i*}, νCond j hPrev)` in `greedyMECOps` ops,
3. updates **only** coordinate `i*` via Bayes' rule in `2 * |X i*| + 1` ops (falling back to
   `initMarginals` if the prefix probability becomes zero),
4. evaluates the conditional distribution over `Y j` in `|Y j| + 1` ops. -/
def fimecRunCounted {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (initMarginals : ∀ i, PMF (X i))
    (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (x : ∀ j, X j) : ∀ m : ℕ, PrefixSpace Y m → FIMECRunResult ι X Y m
  | 0, _ => ⟨initMarginals, 1, fun _ ↦ 1, 0⟩
  | m + 1, (hPrev, y) =>
      let prevRes := fimecRunCounted initMarginals νCond x m hPrev
      let μs := prevRes.marginals
      let iStar := maxEntropyCoordOfMarginals μs
      let entropyOps := (∑ i : ι, Fintype.card (X i)) + Fintype.card ι
      let γCoord := greedyMEC (μs iStar) (νCond m hPrev)
      let mecOps := greedyMECOps (μs iStar) (νCond m hPrev)
      let newProb := prevRes.prefixProb * νCond m hPrev y
      let updateOps := 2 * Fintype.card (X iStar) + 1
      let condOps := Fintype.card (Y m) + 1
      let nextMarginals : ∀ i : ι, PMF (X i) :=
        if newProb = 0 then initMarginals
        else Function.update μs iStar (posteriorPMF γCoord y)
      let condDist : Y m → ℝ≥0∞ := fun y' ↦ γCoord (x iStar, y') * (μs iStar (x iStar))⁻¹
      ⟨nextMarginals, newProb, condDist,
        prevRes.ops + entropyOps + mecOps + updateOps + condOps⟩
/-- Executed operation count of `fimecRunCounted`. -/
def fimecRunCountedOps {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (initMarginals : ∀ i, PMF (X i))
    (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (x : ∀ j, X j) {m : ℕ} (h : PrefixSpace Y m) : ℕ :=
  (fimecRunCounted initMarginals νCond x m h).ops
/-- Multi-step FIMEC chain driven by `greedyMEC` at the selected coordinate marginal. -/
def fimecGreedyChain {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF (∀ j, X j)) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (m : ℕ) : PMF ((∀ j, X j) × PrefixSpace Y m) :=
  fimecChainCoupling μ νCond
    (fun j h _ pi ↦ ⟨greedyMEC pi (νCond j h), isPMFCoupling_greedyMEC pi (νCond j h)⟩) m
/-- `fimecGreedyChain` produces a valid coupling of `μ` and `autoregressiveMarginal νCond m`. -/
theorem isPMFCoupling_fimecGreedyChain {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF (∀ j, X j)) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) (m : ℕ) :
    IsPMFCoupling (fimecGreedyChain μ νCond m) μ (autoregressiveMarginal νCond m) :=
  isPMFCoupling_fimecChainCoupling μ νCond _ m
private theorem fimecRunCounted_spec {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    {μ : PMF (∀ j, X j)} (hμ : IsFactorablePMF μ)
    (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) (x : ∀ j, X j) :
    ∀ (m : ℕ) (h : PrefixSpace Y m),
      (fimecRunCounted (fun i ↦ coordMarginal μ i) νCond x m h).prefixProb =
        autoregressiveMarginal νCond m h ∧
      ∀ i : ι,
        (fimecRunCounted (fun i ↦ coordMarginal μ i) νCond x m h).marginals i =
          coordMarginal (posteriorPMF (fimecGreedyChain μ νCond m) h) i
  | 0, h => by
      dsimp only [PrefixSpace] at h; rcases h with ⟨⟩
      refine ⟨?_, fun i ↦ ?_⟩
      · change (1 : ℝ≥0∞) = (PMF.pure PUnit.unit) PUnit.unit
        exact PMF.pure_apply_self (PUnit.unit : PUnit) |>.symm
      · dsimp only [fimecRunCounted]
        rw [fimecGreedyChain, fimecChainCoupling_zero]
        exact congrArg (fun p ↦ coordMarginal p i)
          (posteriorPMF_indepCoupling_pure_unit μ PUnit.unit).symm
  | m + 1, (hPrev, y) => by
      obtain ⟨hprob_ih, hmarg_ih⟩ := fimecRunCounted_spec hμ νCond x m hPrev
      have hmarg_fun : (fimecRunCounted (fun i ↦ coordMarginal μ i) νCond x m hPrev).marginals =
          fun i ↦ coordMarginal (posteriorPMF (fimecGreedyChain μ νCond m) hPrev) i :=
        funext hmarg_ih
      have hiStar_eq : maxEntropyCoordOfMarginals (fimecRunCounted (fun i ↦ coordMarginal μ i)
            νCond x m hPrev).marginals =
          fimecMaxEntropyCoord (posteriorPMF (fimecGreedyChain μ νCond m) hPrev) := by
        rw [hmarg_fun]; rfl
      have hprob : (fimecRunCounted (fun i ↦ coordMarginal μ i) νCond x (m + 1)
            (hPrev, y)).prefixProb = autoregressiveMarginal νCond (m + 1) (hPrev, y) := by
        dsimp only [fimecRunCounted]
        rw [hprob_ih, autoregressiveMarginal_succ]
        exact (autoregressiveExtend_apply _ _ (hPrev, y)).symm
      refine ⟨hprob, fun i ↦ ?_⟩
      dsimp only [fimecRunCounted]; rw [hprob_ih]
      have hcoup : IsPMFCoupling (fimecChainCoupling μ νCond
          (fun j h _ pi ↦ ⟨greedyMEC pi (νCond j h), isPMFCoupling_greedyMEC pi (νCond j h)⟩) m)
          μ (autoregressiveMarginal νCond m) := isPMFCoupling_fimecGreedyChain μ νCond m
      have hfact : IsFactorablePMF (posteriorPMF (fimecGreedyChain μ νCond m) hPrev) :=
        isFactorablePMF_posteriorPMF_fimecChain hμ νCond _ m hPrev
      split_ifs with h0
      · have hzero : posteriorPMF (fimecGreedyChain μ νCond (m + 1)) (hPrev, y) = μ :=
          posteriorPMF_imecStepCoupling_eq_of_eq_zero hcoup _ _ _ h0
        rw [hzero]
      · obtain ⟨hh, hy⟩ := mul_ne_zero_iff.1 h0
        have hpost_eq : posteriorPMF (fimecGreedyChain μ νCond (m + 1)) (hPrev, y) =
            posteriorPMF (liftBlockCoupling (fimecCoordPartition X (fimecMaxEntropyCoord
                (posteriorPMF (fimecGreedyChain μ νCond m) hPrev)))
              (posteriorPMF (fimecGreedyChain μ νCond m) hPrev)
              (liftCoordCouplingToBlocks (fimecMaxEntropyCoord (posteriorPMF
                  (fimecGreedyChain μ νCond m) hPrev))
                (greedyMEC (coordMarginal (posteriorPMF (fimecGreedyChain μ νCond m) hPrev)
                  (fimecMaxEntropyCoord (posteriorPMF (fimecGreedyChain μ νCond m) hPrev)))
                  (νCond m hPrev)))
              (isPMFCoupling_liftCoordCouplingToBlocks _ (isPMFCoupling_greedyMEC _ _))) y :=
          (posteriorPMF_imecStepCoupling_eq hcoup _ _ _ hh hy).trans rfl
        rw [hpost_eq]
        set p := posteriorPMF (fimecGreedyChain μ νCond m) hPrev
        set iStar := fimecMaxEntropyCoord p
        by_cases hi : i = iStar
        · rw [hi, hiStar_eq, Function.update_self]; ext a
          rw [coordMarginal_posteriorPMF_fimec_self hfact iStar _ _ hy a]
          have hγ_eq : greedyMEC ((fimecRunCounted (fun i ↦ coordMarginal μ i) νCond x m
                hPrev).marginals iStar) (νCond m hPrev) =
              greedyMEC (coordMarginal p iStar) (νCond m hPrev) := by rw [hmarg_fun]
          have hcoupg := isPMFCoupling_greedyMEC (coordMarginal p iStar) (νCond m hPrev)
          rw [hγ_eq, posteriorPMF_apply_of_isPMFCoupling hcoupg hy a,
            liftCoordCouplingToBlocks_apply]
        · have hi' : i ≠ maxEntropyCoordOfMarginals
              (fimecRunCounted (fun i ↦ coordMarginal μ i) νCond x m hPrev).marginals :=
            hiStar_eq ▸ hi
          rw [Function.update_of_ne hi', hmarg_ih i,
            coordMarginal_posteriorPMF_fimec_of_ne hfact iStar _ _ hy hi]
/-- **Exact Semantic Equivalence of `fimecRunCounted`**: under `IsFactorablePMF μ` (`ass:fact`),
the factored $n$-marginal state maintained by `fimecRunCounted` equals the coordinate marginals of
the full posterior `posteriorPMF (fimecGreedyChain μ νCond m) h` at every step and coordinate. -/
theorem fimecRunCounted_marginal_eq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    {μ : PMF (∀ j, X j)} (hμ : IsFactorablePMF μ)
    (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) (x : ∀ j, X j)
    (m : ℕ) (h : PrefixSpace Y m) (i : ι) :
    (fimecRunCounted (fun k ↦ coordMarginal μ k) νCond x m h).marginals i =
      coordMarginal (posteriorPMF (fimecGreedyChain μ νCond m) h) i :=
  (fimecRunCounted_spec hμ νCond x m h).2 i
/-- **Conditional-sampling correctness of `fimecRunCounted`**: under `IsFactorablePMF μ`, when
`fimecGreedyChain μ νCond m (x, hPrev) ≠ 0`, the conditional weights `lastCond` computed at step
`m + 1` equal the true conditional next-step probabilities of `fimecGreedyChain μ νCond (m + 1)`.
-/
theorem fimecRunCounted_condNext_eq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    {μ : PMF (∀ j, X j)} (hμ : IsFactorablePMF μ)
    (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) (x : ∀ j, X j)
    {m : ℕ} {hPrev : PrefixSpace Y m} (yObs : Y m)
    (hxh : fimecGreedyChain μ νCond m (x, hPrev) ≠ 0) (y : Y m) :
    (fimecRunCounted (fun k ↦ coordMarginal μ k) νCond x (m + 1) (hPrev, yObs)).lastCond y =
      fimecGreedyChain μ νCond (m + 1) (x, (hPrev, y)) *
        (fimecGreedyChain μ νCond m (x, hPrev))⁻¹ := by
  have hcoup := isPMFCoupling_fimecGreedyChain μ νCond m
  set p := posteriorPMF (fimecGreedyChain μ νCond m) hPrev
  set iStar := fimecMaxEntropyCoord p
  have hcond := condNext_imecStepCoupling_eq_blockCond hcoup
    (fun h ↦ fimecCoordPartition X
      (fimecMaxEntropyCoord (posteriorPMF (fimecGreedyChain μ νCond m) h)))
    (fun h ↦ liftCoordCouplingToBlocks
      (fimecMaxEntropyCoord (posteriorPMF (fimecGreedyChain μ νCond m) h))
      (greedyMEC (coordMarginal (posteriorPMF (fimecGreedyChain μ νCond m) h)
        (fimecMaxEntropyCoord (posteriorPMF (fimecGreedyChain μ νCond m) h))) (νCond m h)))
    (fun h ↦ isPMFCoupling_liftCoordCouplingToBlocks _ (isPMFCoupling_greedyMEC _ _)) hxh y
  have hmarg : (fimecRunCounted (fun k ↦ coordMarginal μ k) νCond x m hPrev).marginals =
      fun k ↦ coordMarginal p k := funext fun k ↦ fimecRunCounted_marginal_eq hμ νCond x m hPrev k
  dsimp only [fimecRunCounted]; rw [hmarg]
  change greedyMEC (coordMarginal p iStar) (νCond m hPrev) (x iStar, y) *
      (coordMarginal p iStar (x iStar))⁻¹ = _
  rw [← blockPMF_fimecCoordPartition_slice p iStar (x iStar),
    ← liftCoordCouplingToBlocks_apply (X := X) iStar _ (x iStar) y,
    ← blockFun_fimecCoordPartition X iStar x]
  dsimp only [fimecGreedyChain, fimecChainCoupling]
  exact hcond.symm
/-- **Corollary 3.5 (`\label{prop:fimec}`, FIMEC Runtime)**: if `|X i| ≤ N` for all `i : ι` and
`|Y j| ≤ M` for all `j < m`, then `fimecRunCountedOps` over `m` steps is bounded by
`6 * m * (|ι| * N + (N + M + 1)^2)`, strictly polynomial in
$M = \max_j |\mathbb{Y}_j|, N = \max_i |\mathbb{X}_i|, m, n$. -/
theorem cor_fimec_runtime {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (initMarginals : ∀ i, PMF (X i)) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (N M : ℕ) (hX : ∀ i : ι, Fintype.card (X i) ≤ N) (x : ∀ j, X j) :
    ∀ (m : ℕ) (h : PrefixSpace Y m), (∀ j < m, Fintype.card (Y j) ≤ M) →
      fimecRunCountedOps initMarginals νCond x h ≤
        6 * m * (Fintype.card ι * N + (N + M + 1) ^ 2)
  | 0, _, _ => by simp [fimecRunCountedOps, fimecRunCounted]
  | m + 1, (hPrev, _), hY => by
      have ih := cor_fimec_runtime initMarginals νCond N M hX x m hPrev
        (fun j hj ↦ hY j (Nat.lt_succ_of_lt hj))
      set prevRes := fimecRunCounted initMarginals νCond x m hPrev
      set iStar := maxEntropyCoordOfMarginals prevRes.marginals
      have hXi : Fintype.card (X iStar) ≤ N := hX iStar
      have hYm : Fintype.card (Y m) ≤ M := hY m (Nat.lt_succ_self m)
      have hmec' : greedyMECOps (prevRes.marginals iStar) (νCond m hPrev) ≤ 4 * (N + M + 1) ^ 2 :=
        (greedyMECOps_le _ _).trans (by gcongr)
      have hent : (∑ i : ι, Fintype.card (X i)) + Fintype.card ι ≤
          Fintype.card ι * N + Fintype.card ι := by
        have hsum : ∑ i : ι, Fintype.card (X i) ≤ Fintype.card ι * N :=
          (Finset.sum_le_sum fun i _ ↦ hX i).trans (by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ])
        omega
      have hi₀ : ι := Classical.arbitrary ι
      have hN1 : 1 ≤ N :=
        (Nat.succ_le_of_lt
          (Fintype.card_pos_iff.2 ⟨(initMarginals hi₀).support_nonempty.some⟩)).trans (hX hi₀)
      have hιN : Fintype.card ι ≤ Fintype.card ι * N := Nat.le_mul_of_pos_right _ hN1
      have hNM : N + M + 1 ≤ (N + M + 1) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      have hlin : (∑ i : ι, Fintype.card (X i)) + Fintype.card ι +
          (2 * Fintype.card (X iStar) + 1) + (Fintype.card (Y m) + 1) ≤
          2 * (Fintype.card ι * N + (N + M + 1) ^ 2) := by omega
      have ih' : prevRes.ops ≤ 6 * m * (Fintype.card ι * N + (N + M + 1) ^ 2) := ih
      dsimp only [fimecRunCountedOps, fimecRunCounted]
      have hrhs : 6 * (m + 1) * (Fintype.card ι * N + (N + M + 1) ^ 2) =
          6 * m * (Fintype.card ι * N + (N + M + 1) ^ 2) +
            6 * (Fintype.card ι * N + (N + M + 1) ^ 2) := by ring
      rw [hrhs]; linarith

/-- **Forward/inverse generative equivalence for FIMEC (Algorithms 2 & 6)**: both
`imecForwardJoint` and `imecInverseJoint` specialized to the FIMEC coordinate partitions and
`greedyMEC` agree with `fimecGreedyChain`. -/
theorem fimecGreedyChain_forward_eq_inverse {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF (∀ j, X j)) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) (m : ℕ) :
    let mec0 : ∀ (j : ℕ) (h : PrefixSpace Y j) (i : ι) (pi : PMF (X i)),
        {γi : PMF (X i × Y j) // IsPMFCoupling γi pi (νCond j h)} :=
      fun j h _ pi ↦ ⟨greedyMEC pi (νCond j h), isPMFCoupling_greedyMEC pi (νCond j h)⟩
    let P := fimecChainPartition μ νCond mec0
    let mec : ∀ (j : ℕ) (h : PrefixSpace Y j) (p : PMF (∀ k, X k)),
        {γB : PMF ((P j h).blocks × Y j) // IsPMFCoupling γB ((P j h).blockPMF p) (νCond j h)} :=
      fun j h p ↦
        ⟨liftCoordCouplingToBlocks (fimecMaxEntropyCoord (posteriorPMF (fimecGreedyChain μ νCond j)
              h)) (greedyMEC (coordMarginal p (fimecMaxEntropyCoord
              (posteriorPMF (fimecGreedyChain μ νCond j) h))) (νCond j h)),
          isPMFCoupling_liftCoordCouplingToBlocks _ (isPMFCoupling_greedyMEC _ _)⟩
    imecForwardJoint μ νCond P mec m = fimecGreedyChain μ νCond m ∧
    imecInverseJoint μ νCond P mec m = fimecGreedyChain μ νCond m ∧
    imecForwardJoint μ νCond P mec m = imecInverseJoint μ νCond P mec m := by
  intro mec0 P mec
  have hchain : fimecGreedyChain μ νCond m = imecChainCouplingWith μ νCond P mec m :=
    fimecChainCoupling_eq_imecChainCouplingWith μ νCond mec0 m
  exact ⟨(imecForwardJoint_eq_imecChainCouplingWith μ νCond P mec m).trans hchain.symm,
    (imecInverseJoint_eq_imecChainCouplingWith μ νCond P mec m).trans hchain.symm,
    imecForwardJoint_eq_imecInverseJoint μ νCond P mec m⟩
end CountedFIMEC
/-! ## Section 6: Non-Vacuity Witness -/
section NonVacuity
/-- Concrete non-vacuity witness on `Fin 2` / `Fin 3` exercising `greedyMEC`, `timecRunCounted`,
and `fimecRunCounted` simultaneously with all invariants and runtime bounds satisfied. -/
theorem runtimeComplexity_nonvacuity_witness :
    let pTab : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
    let q : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
    let νCond : ∀ m : ℕ, PrefixSpace (fun _ ↦ Fin 2) m → PMF (Fin 2) := fun _ _ ↦ q
    let μFact : PMF (Fin 2 → Fin 2) := productPMF fun _ ↦ PMF.uniformFintype (Fin 2)
    let h2 : PrefixSpace (fun _ ↦ Fin 2) 2 := ((PUnit.unit, 0), 1)
    let xFact : Fin 2 → Fin 2 := fun _ ↦ 0
    IsPMFCoupling (greedyMEC pTab q) pTab q ∧ greedyMECOps pTab q ≤ 4 * (3 + 2 + 1) ^ 2 ∧
    IsPMFCoupling (timecRunCoupling pTab νCond 2) pTab (autoregressiveMarginal νCond 2) ∧
    timecRunCountedOps pTab νCond 0 h2 ≤ 7 * 2 * (3 + 2 + 1) ^ 2 ∧ IsFactorablePMF μFact ∧
    IsPMFCoupling (fimecGreedyChain μFact νCond 2) μFact (autoregressiveMarginal νCond 2) ∧
    (∀ i : Fin 2, (fimecRunCounted (fun k ↦ coordMarginal μFact k) νCond xFact 2 h2).marginals i =
      coordMarginal (posteriorPMF (fimecGreedyChain μFact νCond 2) h2) i) ∧
    fimecRunCountedOps (fun k ↦ coordMarginal μFact k) νCond xFact h2 ≤
      6 * 2 * (2 * 2 + (2 + 2 + 1) ^ 2) := by
  intro pTab q νCond μFact h2 xFact
  have hfact : IsFactorablePMF μFact := isFactorablePMF_productPMF _
  refine ⟨isPMFCoupling_greedyMEC pTab q, (by simpa using greedyMECOps_le pTab q),
    isPMFCoupling_timecRunCoupling pTab νCond 2,
    (by simpa using cor_timec_runtime pTab νCond 2 2 0 h2 (fun _ _ ↦ by simp)), hfact,
    isPMFCoupling_fimecGreedyChain μFact νCond 2,
    fun i ↦ fimecRunCounted_marginal_eq hfact νCond xFact 2 h2 i, ?_⟩
  simpa using cor_fimec_runtime (fun k ↦ coordMarginal μFact k) νCond 2 2
    (fun _ ↦ by simp) xFact 2 h2 (fun _ _ ↦ by simp)
end NonVacuity
end Papers.arxiv_2405_19540
end
