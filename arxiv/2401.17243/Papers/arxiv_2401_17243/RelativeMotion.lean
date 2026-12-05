module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ting Chen, "Stochastic motions of the
   two-dimensional many-body delta-Bose gas, IV: Transformations of relative motions",
   arXiv:2401.17243v2, https://arxiv.org/abs/2401.17243v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Indistinguishable
public import Papers.arxiv_2401_17243.Algebra
public import Papers.arxiv_2401_17243.BrownianTransform
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic

/-!
# Bijective Transformation Between Particle and Relative-Motion Langevin SDEs (`arXiv:2401.17243`)

Main stochastic-differential-equation transformation of Yu-Ting Chen, *Stochastic motions of the
two-dimensional many-body delta-Bose gas, IV: Transformations of relative motions*
(`SDBG4_arXiv_v2.tex`), formalized under standard Lean axioms over
`Mathlib`,
`TauCeti`, `Papers.«arxiv-2401.17243».Algebra`, and
`Papers.«arxiv-2401.17243».BrownianTransform`:

1. **Off-diagonal symmetric coefficient equivalence (`Remark 2.4 (1°)`)**: `particleToRelCoeff`,
   `relToParticleCoeff`, progressiveness transfer (`IsProgressive`), quotient equivalence
   `symmOffDiagEquiv`, and the sharp characterization `relToParticleCoeff_particleToRelCoeff_iff`
   showing symmetry $a_{ij} = a_{ji}$ is necessary and sufficient.
2. **SDE classes `[N]` and `[ℰ_N]` (`Proposition 2.2 (2°)`)**: `IsParticleLangevinSDE`
   (`class [N]`, equation `\eqref{def:Zi}`) and `IsRelMotionLangevinSDE` (`class [ℰ_N]`, equation
   `\eqref{def:tZ}`), together with full indistinguishability congruence and the stochastic
   center-of-mass identity `stochasticCenterOfMass_eq` (`Remark 2.4 (2°)`, equation
   `\eqref{eq:com}`). Note that `IsRelMotionLangevinSDE` takes a center-of-mass process
   `ZSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)` satisfying
   `∀ᵐ ω ∂P, ∀ t, ZSigma t ω = ZSigma 0 ω + WSigma t ω`, strictly generalizing deterministic
   `fun t ω ↦ zSigma0 + WSigma t ω` so that random initial particle configurations `Z^i_0` in `[N]`
   map cleanly into `[ℰ_N]` without domain narrowing; deterministic specializations are also
   provided.
3. **Bijective pathwise transformation (`Problem 1.1 (2°)-(3°)` and `Proposition 2.2 (2°)`)**:
   * Forward theorem `isRelMotionLangevinSDE_of_isParticleLangevinSDE`.
   * Step 2 pathwise difference-consistency `ae_isDiffConsistent_of_isRelMotionLangevinSDE`.
   * Backward reconstruction `isParticleLangevinSDE_of_isRelMotionLangevinSDE` (Steps 1-3).
   * Inverse laws (`relToParticle_particleToRel_eq`, `particleToRel_relToParticle_indist`) and
     quotient bijection `relMotionLangevinEquiv`.

## Main declarations

* `particleToRelCoeff`, `relToParticleCoeff`, `symmOffDiagSetoid`, `symmOffDiagEquiv`,
  `relToParticleCoeff_particleToRelCoeff`, `relToParticleCoeff_particleToRelCoeff_iff`.
* `IsParticleLangevinSDE`, `IsRelMotionLangevinSDE`, `stochasticCenterOfMass_eq`.
* `isRelMotionLangevinSDE_of_isParticleLangevinSDE`,
  `ae_isDiffConsistent_of_isRelMotionLangevinSDE`,
  `isParticleLangevinSDE_of_isRelMotionLangevinSDE`.
* `relToParticle_particleToRel_eq`, `particleToRel_relToParticle_indist`,
  `particleLangevinSetoid`, `relMotionLangevinSetoid`, `relMotionLangevinEquiv`.
* `isParticleLangevinSDE_of_isRelMotionLangevinSDE_const`,
  `isRelMotionLangevinSDE_const_of_isParticleLangevinSDE`.

## Source correspondence

* `SDBG4_arXiv_v2.tex`: `\label{prob:RM}` `(2°)-(3°)`,
  `\label{prop:RM}` `(2°)` (`[N]` `\eqref{def:Zi}`, `[\mathcal{E}_N]` `\eqref{def:tZ}`,
  `\eqref{def:bijective}`, `\eqref{def:dc-invZ}`, `\eqref{def:dc-invB}`, Steps 1-3,
  `\eqref{dcfamilies}`, `\eqref{eq:dc0}`), `\label{rmk:motivation}`, `\label{rmk:com}` `(1°)-(2°)`
  (`\eqref{eq:com}`).

-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2401_17243

section Coefficients

/-- Pair-indexed coefficient extraction $a_{\mathbf{i}} = a_{i',i}$ for $\mathbf{i}=(i',i)$. -/
def particleToRelCoeff {N : ℕ} {α : Type*} (a : Fin N → Fin N → α) (p : PairIdx N) : α :=
  a p.hi p.lo

/-- Defining formula for `particleToRelCoeff`. -/
theorem particleToRelCoeff_def {N : ℕ} {α : Type*} (a : Fin N → Fin N → α) :
    particleToRelCoeff a = fun p ↦ a p.hi p.lo := rfl

@[simp, grind =]
theorem particleToRelCoeff_apply {N : ℕ} {α : Type*} (a : Fin N → Fin N → α) (p : PairIdx N) :
    particleToRelCoeff a p = a p.hi p.lo := rfl

/-- Symmetric off-diagonal particle coefficients $a_{ij} = a_{i \vee\!\wedge j}$ recovered from
pair-indexed coefficients (with diagonal defaulted to `0`). -/
def relToParticleCoeff {N : ℕ} {α : Type*} [Zero α] (aRel : PairIdx N → α)
    (i j : Fin N) : α :=
  if h : i ≠ j then aRel (PairIdx.ofNe h) else 0

/-- Defining formula for `relToParticleCoeff`. -/
theorem relToParticleCoeff_def {N : ℕ} {α : Type*} [Zero α] (aRel : PairIdx N → α)
    (i j : Fin N) :
    relToParticleCoeff aRel i j = if h : i ≠ j then aRel (PairIdx.ofNe h) else 0 := rfl

@[simp, grind =]
theorem relToParticleCoeff_apply_ne {N : ℕ} {α : Type*} [Zero α] (aRel : PairIdx N → α)
    {i j : Fin N} (hij : i ≠ j) :
    relToParticleCoeff aRel i j = aRel (PairIdx.ofNe hij) := by
  simp [relToParticleCoeff, hij]

@[simp]
theorem relToParticleCoeff_apply_self {N : ℕ} {α : Type*} [Zero α] (aRel : PairIdx N → α)
    (i : Fin N) : relToParticleCoeff aRel i i = 0 := by
  simp [relToParticleCoeff]

/-- Off-diagonal symmetry $a_{ij} = a_{ji}$ of `relToParticleCoeff aRel`. -/
theorem relToParticleCoeff_symm {N : ℕ} {α : Type*} [Zero α] (aRel : PairIdx N → α)
    {i j : Fin N} (hij : i ≠ j) :
    relToParticleCoeff aRel i j = relToParticleCoeff aRel j i := by
  rw [relToParticleCoeff_apply_ne _ hij, relToParticleCoeff_apply_ne _ hij.symm,
    PairIdx.ofNe_symm]

/-- Extracting pair coefficients from `relToParticleCoeff aRel` recovers `aRel`. -/
theorem particleToRelCoeff_relToParticleCoeff {N : ℕ} {α : Type*} [Zero α]
    (aRel : PairIdx N → α) (p : PairIdx N) :
    particleToRelCoeff (relToParticleCoeff aRel) p = aRel p := by
  simp only [particleToRelCoeff_apply, relToParticleCoeff_apply_ne _ p.lo_lt_hi.ne',
    PairIdx.ofNe_pair]

/-- Under off-diagonal symmetry `a i j = a j i`, `relToParticleCoeff (particleToRelCoeff a)`
recovers `a i j` for every `i ≠ j`. -/
theorem relToParticleCoeff_particleToRelCoeff {N : ℕ} {α : Type*} [Zero α]
    {a : Fin N → Fin N → α} (ha : ∀ i j, i ≠ j → a i j = a j i) {i j : Fin N} (hij : i ≠ j) :
    relToParticleCoeff (particleToRelCoeff a) i j = a i j := by
  rw [relToParticleCoeff_apply_ne _ hij, particleToRelCoeff_apply, PairIdx.ofNe_hi,
    PairIdx.ofNe_lo]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [max_eq_right h.le, min_eq_left h.le, ha j i hij.symm]
  · rw [max_eq_left h.le, min_eq_right h.le]

/-- Off-diagonal recovery of every entry `a i j` (`i ≠ j`) from `particleToRelCoeff a` holds iff
`a` satisfies off-diagonal symmetry `a i j = a j i`. -/
theorem relToParticleCoeff_particleToRelCoeff_iff {N : ℕ} {α : Type*} [Zero α]
    (a : Fin N → Fin N → α) :
    (∀ i j, i ≠ j → relToParticleCoeff (particleToRelCoeff a) i j = a i j) ↔
      (∀ i j, i ≠ j → a i j = a j i) := by
  refine ⟨fun hrec i j hij ↦ ?_, fun ha i j hij ↦ relToParticleCoeff_particleToRelCoeff ha hij⟩
  rw [← hrec i j hij, ← hrec j i hij.symm, relToParticleCoeff_symm _ hij]

/-- Off-diagonal equivalence relation on symmetric `N × N` coefficient matrices. -/
def symmOffDiagSetoid (N : ℕ) (α : Type*) :
    Setoid {a : Fin N → Fin N → α // ∀ i j, i ≠ j → a i j = a j i} where
  r a b := ∀ i j, i ≠ j → a.1 i j = b.1 i j
  iseqv :=
    ⟨fun _ _ _ _ ↦ rfl, fun h i j hij ↦ (h i j hij).symm,
      fun h₁ h₂ i j hij ↦ (h₁ i j hij).trans (h₂ i j hij)⟩

/-- Bijection between symmetric off-diagonal `N × N` coefficients (modulo diagonal values) and
pair-indexed coefficients `PairIdx N → α`. -/
def symmOffDiagEquiv (N : ℕ) (α : Type*) [Zero α] :
    Quotient (symmOffDiagSetoid N α) ≃ (PairIdx N → α) where
  toFun := Quotient.lift (fun a ↦ particleToRelCoeff a.1) fun _ _ hab ↦
    funext fun p ↦ hab p.hi p.lo p.lo_lt_hi.ne'
  invFun aRel := Quotient.mk _ ⟨relToParticleCoeff aRel, fun _ _ ↦ relToParticleCoeff_symm aRel⟩
  left_inv q := Quotient.inductionOn q fun a ↦ Quotient.sound fun _ _ hij ↦
    relToParticleCoeff_particleToRelCoeff a.2 hij
  right_inv aRel := funext (particleToRelCoeff_relToParticleCoeff aRel)

@[simp]
theorem symmOffDiagEquiv_mk {N : ℕ} {α : Type*} [Zero α]
    (a : {a : Fin N → Fin N → α // ∀ i j, i ≠ j → a i j = a j i}) :
    symmOffDiagEquiv N α (Quotient.mk _ a) = particleToRelCoeff a.1 := rfl

@[simp]
theorem symmOffDiagEquiv_symm_apply {N : ℕ} {α : Type*} [Zero α] (aRel : PairIdx N → α) :
    (symmOffDiagEquiv N α).symm aRel =
      Quotient.mk _ ⟨relToParticleCoeff aRel, fun _ _ ↦ relToParticleCoeff_symm aRel⟩ := rfl

/-- Progressive measurability transfers from off-diagonal `a` to `particleToRelCoeff a`. -/
theorem isProgressive_particleToRelCoeff {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {a : Fin N → Fin N → ℝ≥0 → Ω → ℝ}
    (ha : ∀ i j, i ≠ j → IsProgressive ℱ (a i j)) (p : PairIdx N) :
    IsProgressive ℱ (particleToRelCoeff a p) :=
  ha p.hi p.lo p.lo_lt_hi.ne'

/-- Progressive measurability transfers from `aRel` to off-diagonal entries of
`relToParticleCoeff aRel`. -/
theorem isProgressive_relToParticleCoeff {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {aRel : PairIdx N → ℝ≥0 → Ω → ℝ}
    (haRel : ∀ p : PairIdx N, IsProgressive ℱ (aRel p)) {i j : Fin N} (hij : i ≠ j) :
    IsProgressive ℱ (relToParticleCoeff aRel i j) := by
  rw [relToParticleCoeff_apply_ne aRel hij]
  exact haRel (PairIdx.ofNe hij)

end Coefficients

section SDEClasses

/-- **Class `[N]`**: $N$ interacting $d$-dimensional particle Langevin SDEs
$\mathcal Z^i_t = \mathcal Z^i_0 - \sum_{j \neq i} \int_0^t a_{ij}(s)(\mathcal Z^i_s -
\mathcal Z^j_s)\,\mathrm{d}s + W^i_t$, with progressively measurable symmetric off-diagonal
coefficients $a_{ij}=a_{ji}$, pathwise Lebesgue integrability, and independent standard Brownian
motions $\{W^i_t\}_{1 \le i \le N}$. -/
def IsParticleLangevinSDE {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Z : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (a : Fin N → Fin N → ℝ≥0 → Ω → ℝ)
    (W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsIndepBrownian (fun (p : Fin N × Fin d) t ω ↦ W p.1 t ω p.2) P ∧
  (∀ i j, i ≠ j → IsProgressive ℱ (a i j)) ∧
  (∀ i j, i ≠ j → a i j = a j i) ∧
  (∀ᵐ ω ∂P, ∀ i j, i ≠ j → ∀ t : ℝ≥0,
    IntegrableOn (fun s ↦ a i j s ω • (Z i s ω - Z j s ω)) (Ioc 0 t) nnvolume) ∧
  (∀ᵐ ω ∂P, ∀ (i : Fin N) (t : ℝ≥0),
    Z i t ω = Z i 0 ω -
      ∑ j ∈ Finset.univ.erase i, (∫ s in Ioc 0 t, a i j s ω • (Z i s ω - Z j s ω) ∂nnvolume) +
      W i t ω)

/-- Definitional characterization of `IsParticleLangevinSDE`. -/
theorem isParticleLangevinSDE_iff {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a : Fin N → Fin N → ℝ≥0 → Ω → ℝ}
    {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsParticleLangevinSDE ℱ P Z a W ↔
      IsIndepBrownian (fun (p : Fin N × Fin d) t ω ↦ W p.1 t ω p.2) P ∧
      (∀ i j, i ≠ j → IsProgressive ℱ (a i j)) ∧
      (∀ i j, i ≠ j → a i j = a j i) ∧
      (∀ᵐ ω ∂P, ∀ i j, i ≠ j → ∀ t : ℝ≥0,
        IntegrableOn (fun s ↦ a i j s ω • (Z i s ω - Z j s ω)) (Ioc 0 t) nnvolume) ∧
      (∀ᵐ ω ∂P, ∀ (i : Fin N) (t : ℝ≥0),
        Z i t ω = Z i 0 ω -
          ∑ j ∈ Finset.univ.erase i,
            (∫ s in Ioc 0 t, a i j s ω • (Z i s ω - Z j s ω) ∂nnvolume) +
          W i t ω) := Iff.rfl

/-- Initial vanishing of driving particle Brownian motions under `IsParticleLangevinSDE`. -/
theorem IsParticleLangevinSDE.ae_W_zero {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a : Fin N → Fin N → ℝ≥0 → Ω → ℝ}
    {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hS : IsParticleLangevinSDE ℱ P Z a W) :
    ∀ᵐ ω ∂P, ∀ i : Fin N, W i 0 ω = 0 := by
  have hae : ∀ᵐ ω ∂P, ∀ p : Fin N × Fin d, W p.1 0 ω p.2 = 0 :=
    ae_all_iff.mpr fun p ↦ (hS.1.toIsIndepPreBrownian.coord p).eval_zero_ae_eq_zero
  filter_upwards [hae] with ω hω i
  ext k; exact hω (i, k)

/-- Pair-indexed relative-motion Langevin SDE system
$\mathcal Z^{\mathbf{i}}_t = \mathcal Z^{\mathbf{i}}_0 - \sum_{\mathbf{j} \in \mathcal E_N}
\sigma(\mathbf{i}) \cdot \sigma(\mathbf{j}) \int_0^t a_{\mathbf{j}}(s) \mathcal Z^{\mathbf{j}}_s
\,\mathrm{d}s + W^{\mathbf{i}}_t$ together with an independent center-of-mass diffusion
$\mathcal Z^\Sigma_t = \mathcal Z^\Sigma_0 + W^\Sigma_t$ where $\sqrt{N} W^\Sigma_t$ is a
$d$-dimensional standard Brownian motion, $\{\mathcal Z^{\mathbf{i}}_0\}$ is difference-consistent
a.s., and $\{W^{\mathbf{i}}_t\}$ has the linear-transform Brownian law, standard Brownian
marginals, and exact cross-covariations $\sigma(\mathbf{i})\cdot\sigma(\mathbf{j})t/2$ within
each spatial coordinate and $0$ across distinct coordinates. -/
def IsRelMotionLangevinSDE {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (ZRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ZSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (aRel : PairIdx N → ℝ≥0 → Ω → ℝ)
    (WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsIndepBrownian (fun (k : Fin d) t ω ↦ Real.sqrt N * WSigma t ω k) P ∧
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ZSigma t ω = ZSigma 0 ω + WSigma t ω) ∧
  (∀ᵐ ω ∂P, IsDiffConsistent (fun i ↦ ZRel i 0 ω)) ∧
  (∀ i : PairIdx N, IsProgressive ℱ (aRel i)) ∧
  (∀ᵐ ω ∂P, ∀ (i : PairIdx N) (t : ℝ≥0),
    IntegrableOn (fun s ↦ aRel i s ω • ZRel i s ω) (Ioc 0 t) nnvolume) ∧
  (∀ᵐ ω ∂P, ∀ (i : PairIdx N) (t : ℝ≥0),
    ZRel i t ω = ZRel i 0 ω -
      ∑ j : PairIdx N, (dotProduct (pairVec i) (pairVec j)) •
        (∫ s in Ioc 0 t, aRel j s ω • ZRel j s ω ∂nnvolume) +
      WRel i t ω) ∧
  IndepFun (fun ω i t ↦ WRel i t ω) (fun ω t ↦ WSigma t ω) P ∧
  HasLawOfLinearTransformBM WRel P ∧
  (∀ i : PairIdx N, IsIndepBrownian (fun k t ω ↦ WRel i t ω k) P) ∧
  (∀ (i j : PairIdx N) (k : Fin d), HasQuadCovariationEq
    (fun t ω ↦ WRel i t ω k) (fun t ω ↦ WRel j t ω k) (dotProduct (pairVec i) (pairVec j) / 2) P) ∧
  (∀ (i j : PairIdx N) (k l : Fin d), k ≠ l → HasQuadCovariationEq
    (fun t ω ↦ WRel i t ω k) (fun t ω ↦ WRel j t ω l) 0 P)

/-- Definitional characterization of `IsRelMotionLangevinSDE`. -/
theorem isRelMotionLangevinSDE_iff {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {ZRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ZSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {aRel : PairIdx N → ℝ≥0 → Ω → ℝ}
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsRelMotionLangevinSDE ℱ P ZRel ZSigma aRel WRel WSigma ↔
      IsIndepBrownian (fun (k : Fin d) t ω ↦ Real.sqrt N * WSigma t ω k) P ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ZSigma t ω = ZSigma 0 ω + WSigma t ω) ∧
      (∀ᵐ ω ∂P, IsDiffConsistent (fun i ↦ ZRel i 0 ω)) ∧
      (∀ i : PairIdx N, IsProgressive ℱ (aRel i)) ∧
      (∀ᵐ ω ∂P, ∀ (i : PairIdx N) (t : ℝ≥0),
        IntegrableOn (fun s ↦ aRel i s ω • ZRel i s ω) (Ioc 0 t) nnvolume) ∧
      (∀ᵐ ω ∂P, ∀ (i : PairIdx N) (t : ℝ≥0),
        ZRel i t ω = ZRel i 0 ω -
          ∑ j : PairIdx N, (dotProduct (pairVec i) (pairVec j)) •
            (∫ s in Ioc 0 t, aRel j s ω • ZRel j s ω ∂nnvolume) +
          WRel i t ω) ∧
      IndepFun (fun ω i t ↦ WRel i t ω) (fun ω t ↦ WSigma t ω) P ∧
      HasLawOfLinearTransformBM WRel P ∧
      (∀ i : PairIdx N, IsIndepBrownian (fun k t ω ↦ WRel i t ω k) P) ∧
      (∀ (i j : PairIdx N) (k : Fin d), HasQuadCovariationEq
        (fun t ω ↦ WRel i t ω k) (fun t ω ↦ WRel j t ω k)
        (dotProduct (pairVec i) (pairVec j) / 2) P) ∧
      (∀ (i j : PairIdx N) (k l : Fin d), k ≠ l → HasQuadCovariationEq
        (fun t ω ↦ WRel i t ω k) (fun t ω ↦ WRel j t ω l) 0 P) := Iff.rfl

/-- Initial vanishing of `WSigma` under `IsRelMotionLangevinSDE` whenever `1 ≤ N`. -/
theorem IsRelMotionLangevinSDE.ae_WSigma_zero {N d : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {ZRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ZSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {aRel : PairIdx N → ℝ≥0 → Ω → ℝ}
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hE : IsRelMotionLangevinSDE ℱ P ZRel ZSigma aRel WRel WSigma) :
    ∀ᵐ ω ∂P, WSigma 0 ω = 0 := by
  have hsr : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hae : ∀ᵐ ω ∂P, ∀ k : Fin d, Real.sqrt N * WSigma 0 ω k = 0 :=
    ae_all_iff.mpr fun k ↦ (hE.1.toIsIndepPreBrownian.coord k).eval_zero_ae_eq_zero
  filter_upwards [hae] with ω hω
  ext k
  exact (mul_eq_zero.mp (hω k)).resolve_left hsr

private lemma isIndepBrownian_congr {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W W' : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) (heq : ∀ i, W i ≡ᵐ[P] W' i) :
    IsIndepBrownian W' P := by
  refine isIndepBrownian_iff.mpr ⟨isIndepPreBrownian_iff.mpr ⟨hW.1.isProbabilityMeasure,
    fun i ↦ (hW.1.coord i).congr (fun t ↦ (heq i).ae_eq_eval t), ?_⟩, fun i ↦ ?_⟩
  · exact hW.1.iIndepFun.congr fun i ↦ (heq i).ae_eq
  · filter_upwards [hW.ae_continuous i, heq i] with ω hc hω
    have hfun : (fun t ↦ W' i t ω) = fun t ↦ W i t ω := funext fun t ↦ (hω t).symm
    simpa only [hfun] using hc

/-- Congruence of `IsParticleLangevinSDE` under indistinguishability of `(Z, W)` and off-diagonal
equality of `a`. -/
theorem IsParticleLangevinSDE.congr {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z Z' : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a a' : Fin N → Fin N → ℝ≥0 → Ω → ℝ}
    {W W' : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hS : IsParticleLangevinSDE ℱ P Z a W)
    (hZ : ∀ i, Z i ≡ᵐ[P] Z' i) (ha : ∀ i j, i ≠ j → a i j = a' i j)
    (hW : ∀ i, W i ≡ᵐ[P] W' i) :
    IsParticleLangevinSDE ℱ P Z' a' W' := by
  refine ⟨isIndepBrownian_congr hS.1 fun p ↦ ?_, fun i j hij ↦ ha i j hij ▸ hS.2.1 i j hij,
    fun i j hij ↦ by rw [← ha i j hij, ← ha j i hij.symm]; exact hS.2.2.1 i j hij, ?_, ?_⟩
  · filter_upwards [hW p.1] with ω hω t
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v p.2) (hω t)
  · filter_upwards [hS.2.2.2.1, ae_all_iff.mpr hZ] with ω hInt hZω i j hij t
    have heq : (fun s ↦ a' i j s ω • (Z' i s ω - Z' j s ω)) =
        fun s ↦ a i j s ω • (Z i s ω - Z j s ω) := by
      funext s; simp only [ha i j hij, hZω i s, hZω j s]
    simpa only [heq] using hInt i j hij t
  · filter_upwards [hS.2.2.2.2, ae_all_iff.mpr hZ, ae_all_iff.mpr hW] with ω hEq hZω hWω i t
    have hid : Z' i t ω = Z i t ω := (hZω i t).symm
    have h0 : Z' i 0 ω = Z i 0 ω := (hZω i 0).symm
    have hW0 : W' i t ω = W i t ω := (hWω i t).symm
    rw [hid, h0, hW0, hEq i t]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have heq : (fun s ↦ a' i j s ω • (Z' i s ω - Z' j s ω)) =
        fun s ↦ a i j s ω • (Z i s ω - Z j s ω) := by
      funext s; simp only [ha i j hij, hZω i s, hZω j s]
    rw [heq]

/-- Congruence of `IsRelMotionLangevinSDE` under indistinguishability of `(ZRel, ZSigma, WRel,
WSigma)` and equality `aRel = aRel'`. -/
theorem IsRelMotionLangevinSDE.congr {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {ZRel ZRel' : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ZSigma ZSigma' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {aRel aRel' : PairIdx N → ℝ≥0 → Ω → ℝ}
    {WRel WRel' : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {WSigma WSigma' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hE : IsRelMotionLangevinSDE ℱ P ZRel ZSigma aRel WRel WSigma)
    (hZ : ∀ i, ZRel i ≡ᵐ[P] ZRel' i) (hZSig : ZSigma ≡ᵐ[P] ZSigma')
    (ha : aRel = aRel') (hW : ∀ i, WRel i ≡ᵐ[P] WRel' i) (hS : WSigma ≡ᵐ[P] WSigma') :
    IsRelMotionLangevinSDE ℱ P ZRel' ZSigma' aRel' WRel' WSigma' := by
  subst ha
  obtain ⟨hSig, hCom, hZ0, haProg, hInt, hSDE, hInd, hLin, hBM, hSame, hNe⟩ := hE
  refine ⟨isIndepBrownian_congr hSig fun k ↦ ?_, ?_, ?_, haProg, ?_, ?_, ?_, hLin.congr hW,
    fun i ↦ isIndepBrownian_congr (hBM i) fun k ↦ ?_, fun i j k ↦ ?_, fun i j k l hkl ↦ ?_⟩
  · filter_upwards [hS] with ω hω t
    exact congrArg (Real.sqrt N * · k) (hω t)
  · filter_upwards [hCom, hZSig, hS] with ω hc hz hs t
    rw [← hz t, ← hz 0, ← hs t, hc t]
  · filter_upwards [hZ0, ae_all_iff.mpr hZ] with ω h0 hZω
    simpa only [show (fun i ↦ ZRel' i 0 ω) = fun i ↦ ZRel i 0 ω from
      funext fun i ↦ (hZω i 0).symm] using h0
  · filter_upwards [hInt, ae_all_iff.mpr hZ] with ω hIntω hZω i t
    have heq : (fun s ↦ aRel i s ω • ZRel' i s ω) = fun s ↦ aRel i s ω • ZRel i s ω := by
      funext s; simp only [hZω i s]
    simpa only [heq] using hIntω i t
  · filter_upwards [hSDE, ae_all_iff.mpr hZ, ae_all_iff.mpr hW] with ω hSDEω hZω hWω i t
    rw [← hZω i t, ← hZω i 0, ← hWω i t, hSDEω i t]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun s ↦ aRel j s ω • ZRel' j s ω) = fun s ↦ aRel j s ω • ZRel j s ω := by
      funext s; simp only [hZω j s]
    rw [heq]
  · refine hInd.congr ?_ hS.ae_eq
    filter_upwards [ae_all_iff.mpr hW] with ω hω
    funext i t; exact hω i t
  · filter_upwards [hW i] with ω hω t
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) (hω t)
  · exact (hSame i j k).congr
      (fun t ↦ (hW i).ae_eq_eval t |>.mono fun ω hω ↦ congrArg (fun v ↦ v k) hω)
      (fun t ↦ (hW j).ae_eq_eval t |>.mono fun ω hω ↦ congrArg (fun v ↦ v k) hω)
  · exact (hNe i j k l hkl).congr
      (fun t ↦ (hW i).ae_eq_eval t |>.mono fun ω hω ↦ congrArg (fun v ↦ v k) hω)
      (fun t ↦ (hW j).ae_eq_eval t |>.mono fun ω hω ↦ congrArg (fun v ↦ v l) hω)

/-- Stochastic center-of-mass identity: under `1 ≤ N` and off-diagonal symmetry $a_{ij} = a_{ji}$,
the center of mass $N^{-1} \sum_{i=1}^N \mathcal Z^i_t$ eliminates all interaction drifts and
evolves purely as $N^{-1} \sum_{i=1}^N \mathcal Z^i_0 + N^{-1} \sum_{i=1}^N W^i_t$. -/
theorem stochasticCenterOfMass_eq {N d : ℕ} (hN : 1 ≤ N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a : Fin N → Fin N → ℝ≥0 → Ω → ℝ}
    {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hS : IsParticleLangevinSDE ℱ P Z a W) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (N : ℝ)⁻¹ • ∑ i : Fin N, Z i t ω =
        (N : ℝ)⁻¹ • ∑ i : Fin N, Z i 0 ω + (N : ℝ)⁻¹ • ∑ i : Fin N, W i t ω := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [hS.2.2.2.2] with ω hSDE t
  let J : Fin N → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i j ↦ ∫ s in Ioc 0 t, a i j s ω • (Z i s ω - Z j s ω) ∂nnvolume
  have hJ : ∀ u v, u ≠ v → J v u = -J u v := fun u v huv ↦ by
    dsimp only [J]
    have heq : (fun s ↦ a v u s ω • (Z v s ω - Z u s ω)) =
        fun s ↦ -(a u v s ω • (Z u s ω - Z v s ω)) := by
      ext s
      rw [hS.2.2.1 v u huv.symm, ← smul_neg, neg_sub]
    rw [heq, integral_neg]
  have hsum_eq : ∑ i : Fin N, Z i t ω =
      ∑ i : Fin N, Z i 0 ω -
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, J i j) +
        ∑ i : Fin N, W i t ω := by
    calc ∑ i : Fin N, Z i t ω
        = ∑ i : Fin N, ((Z i 0 ω - ∑ j ∈ Finset.univ.erase i, J i j) + W i t ω) :=
          Finset.sum_congr rfl fun i _ ↦ hSDE i t
      _ = (∑ i : Fin N, (Z i 0 ω - ∑ j ∈ Finset.univ.erase i, J i j)) + ∑ i : Fin N, W i t ω :=
          Finset.sum_add_distrib
      _ = ∑ i : Fin N, Z i 0 ω - (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, J i j) +
            ∑ i : Fin N, W i t ω := by
          rw [Finset.sum_sub_distrib]
  rw [hsum_eq, sum_skew_erase_eq_zero J hJ, sub_zero, ← smul_add, inv_smul_eq_iff₀ hN0,
    smul_inv_smul₀ hN0]

end SDEClasses

section MainTransformation

/-- Forward transformation theorem: for `2 ≤ N`, any particle-system family `(Z, a, W)` satisfying
`IsParticleLangevinSDE` maps via normalized pairwise differences and center of mass to
`(relMotionBM Z, centerOfMassBM Z, particleToRelCoeff a, relMotionBM W, centerOfMassBM W)`
satisfying `IsRelMotionLangevinSDE`. -/
theorem isRelMotionLangevinSDE_of_isParticleLangevinSDE {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a : Fin N → Fin N → ℝ≥0 → Ω → ℝ}
    {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hS : IsParticleLangevinSDE ℱ P Z a W) :
    IsRelMotionLangevinSDE ℱ P (relMotionBM Z) (centerOfMassBM Z)
      (particleToRelCoeff a) (relMotionBM W) (centerOfMassBM W) := by
  refine ⟨isIndepBrownian_centerOfMassBM_scaled (by omega : 1 ≤ N) hS.1,
    stochasticCenterOfMass_eq (by omega : 1 ≤ N) hS,
    Eventually.of_forall fun ω ↦ isDiffConsistent_relDiff (fun r ↦ Z r 0 ω),
    isProgressive_particleToRelCoeff hS.2.1, ?_, ?_,
    indepFun_relMotionBM_centerOfMassBM hS.1,
    hasLawOfLinearTransformBM_relMotionBM hS.1,
    isIndepBrownian_relMotionBM hS.1,
    hasQuadCovariationEq_relMotionBM_same hS.1.toIsIndepPreBrownian,
    hasQuadCovariationEq_relMotionBM_ne hS.1.toIsIndepPreBrownian⟩
  · filter_upwards [hS.2.2.2.1] with ω hInt i t
    have heq : (fun s ↦ particleToRelCoeff a i s ω • relMotionBM Z i s ω) =
        fun s ↦ (Real.sqrt 2)⁻¹ • (a i.hi i.lo s ω • (Z i.hi s ω - Z i.lo s ω)) := by
      funext s
      rw [particleToRelCoeff_apply, relMotionBM_apply, smul_comm]
    rw [heq]
    exact (hInt i.hi i.lo i.lo_lt_hi.ne' t).smul ((Real.sqrt 2)⁻¹ : ℝ)
  · filter_upwards [hS.2.2.2.2] with ω hSDE i t
    let J : Fin N → Fin N → EuclideanSpace ℝ (Fin d) :=
      fun u v ↦ ∫ s in Ioc 0 t, a u v s ω • (Z u s ω - Z v s ω) ∂nnvolume
    have hJ : ∀ u v, u ≠ v → J v u = -J u v := fun u v huv ↦ by
      dsimp only [J]
      have heq : (fun s ↦ a v u s ω • (Z v s ω - Z u s ω)) =
          fun s ↦ -(a u v s ω • (Z u s ω - Z v s ω)) := by
        funext s
        rw [hS.2.2.1 v u huv.symm, ← smul_neg, neg_sub]
      rw [heq, integral_neg]
    have hdrift : (Real.sqrt 2)⁻¹ • ((- ∑ j₁ ∈ Finset.univ.erase i.hi, J i.hi j₁) -
          (- ∑ j₂ ∈ Finset.univ.erase i.lo, J i.lo j₂)) =
        - ∑ j : PairIdx N, (dotProduct (pairVec i) (pairVec j)) •
          (∫ s in Ioc 0 t, particleToRelCoeff a j s ω • relMotionBM Z j s ω ∂nnvolume) := by
      rw [sub_div_sqrtTwo_particleDriftSum J hJ i]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      dsimp only [J]
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [particleToRelCoeff_apply, relMotionBM_apply, smul_comm]
    have hdiff : Z i.hi t ω - Z i.lo t ω =
        (Z i.hi 0 ω - Z i.lo 0 ω) +
          ((- ∑ j₁ ∈ Finset.univ.erase i.hi, J i.hi j₁) -
            (- ∑ j₂ ∈ Finset.univ.erase i.lo, J i.lo j₂)) +
          (W i.hi t ω - W i.lo t ω) := by
      rw [hSDE i.hi t, hSDE i.lo t]
      simp only [J, sub_eq_add_neg]
      abel
    calc relMotionBM Z i t ω
        = (Real.sqrt 2)⁻¹ • (Z i.hi t ω - Z i.lo t ω) := rfl
      _ = (Real.sqrt 2)⁻¹ • (Z i.hi 0 ω - Z i.lo 0 ω) +
            (Real.sqrt 2)⁻¹ • ((- ∑ j₁ ∈ Finset.univ.erase i.hi, J i.hi j₁) -
              (- ∑ j₂ ∈ Finset.univ.erase i.lo, J i.lo j₂)) +
            (Real.sqrt 2)⁻¹ • (W i.hi t ω - W i.lo t ω) := by
          rw [hdiff, smul_add, smul_add]
      _ = relMotionBM Z i 0 ω -
            ∑ j : PairIdx N, (dotProduct (pairVec i) (pairVec j)) •
              (∫ s in Ioc 0 t, particleToRelCoeff a j s ω • relMotionBM Z j s ω ∂nnvolume) +
            relMotionBM W i t ω := by
          rw [hdrift]; rfl

/-- Pathwise difference-consistency of relative-motion solutions: if
`(ZRel, ZSigma, aRel, WRel, WSigma)` satisfies `IsRelMotionLangevinSDE`, then `P`-almost surely,
`i ↦ ZRel i t ω` is difference-consistent simultaneously at every `t : ℝ≥0`. -/
theorem ae_isDiffConsistent_of_isRelMotionLangevinSDE {N d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {ZRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ZSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {aRel : PairIdx N → ℝ≥0 → Ω → ℝ}
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hE : IsRelMotionLangevinSDE ℱ P ZRel ZSigma aRel WRel WSigma) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IsDiffConsistent (fun i ↦ ZRel i t ω) := by
  have := hE.1.toIsIndepPreBrownian.isProbabilityMeasure
  have hW_dc := ae_isDiffConsistent_of_hasQuadCovariationEq hE.2.2.2.2.2.2.2.2.1
    hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.2.2
  filter_upwards [hE.2.2.1, hE.2.2.2.2.2.1, hW_dc] with ω hZ0 hSDE hWω t
  have hEq_fun : (fun i ↦ ZRel i t ω) =
      (fun i ↦ ZRel i 0 ω) +
        (fun i ↦ - ∑ j : PairIdx N, (dotProduct (pairVec i) (pairVec j)) •
          (∫ s in Ioc 0 t, aRel j s ω • ZRel j s ω ∂nnvolume)) +
        (fun i ↦ WRel i t ω) := by
    ext i
    simp only [Pi.add_apply, hSDE i t, sub_eq_add_neg]
  rw [hEq_fun]
  exact (hZ0.add (lemma_dc _)).add (hWω t)

/-- Backward particle process reconstruction:
$[\mathcal Z^1_t, \dots, \mathcal Z^N_t]^\top =
\mathsf R^{-1} [\mathcal Z^{(2,1)}_t, \dots, \mathcal Z^{(N,N-1)}_t, \mathcal Z^\Sigma_t]^\top$. -/
def relToParticleProcess {N d : ℕ} {Ω : Type*}
    (ZRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ZSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  invVec (fun k : Fin (N - 1) ↦ ZRel (PairIdx.adj k) t ω) (ZSigma t ω) i

/-- Defining formula for `relToParticleProcess`. -/
theorem relToParticleProcess_def {N d : ℕ} {Ω : Type*}
    (ZRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ZSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    relToParticleProcess ZRel ZSigma = fun i t ω ↦
      invVec (fun k : Fin (N - 1) ↦ ZRel (PairIdx.adj k) t ω) (ZSigma t ω) i := rfl

@[simp, grind =]
theorem relToParticleProcess_apply {N d : ℕ} {Ω : Type*}
    (ZRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ZSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ≥0) (ω : Ω) :
    relToParticleProcess ZRel ZSigma i t ω =
      invVec (fun k : Fin (N - 1) ↦ ZRel (PairIdx.adj k) t ω) (ZSigma t ω) i := rfl

/-- Backward Brownian reconstruction:
$[W^1_t, \dots, W^N_t]^\top =
\mathsf R^{-1} [W^{(2,1)}_t, \dots, W^{(N,N-1)}_t, W^\Sigma_t]^\top$. -/
def relToParticleBM {N d : ℕ} {Ω : Type*}
    (WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  invVec (fun k : Fin (N - 1) ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω) i

/-- Defining formula for `relToParticleBM`. -/
theorem relToParticleBM_def {N d : ℕ} {Ω : Type*}
    (WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    relToParticleBM WRel WSigma = fun i t ω ↦
      invVec (fun k : Fin (N - 1) ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω) i := rfl

@[simp, grind =]
theorem relToParticleBM_apply {N d : ℕ} {Ω : Type*}
    (WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ≥0) (ω : Ω) :
    relToParticleBM WRel WSigma i t ω =
      invVec (fun k : Fin (N - 1) ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω) i := rfl

private lemma invVec_sub_eq_relDiff_of_isDiffConsistent {N : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] {zRel : PairIdx N → V} (hz : IsDiffConsistent zRel) (s : V)
    {u v : Fin N} (huv : u ≠ v) :
    invVec (fun k : Fin (N - 1) ↦ zRel (PairIdx.adj k)) s u -
      invVec (fun k : Fin (N - 1) ↦ zRel (PairIdx.adj k)) s v =
        (if v < u then Real.sqrt 2 else -Real.sqrt 2) • zRel (PairIdx.ofNe huv) := by
  have hsp : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · simp only [hlt.not_gt, ↓reduceIte, neg_smul]
    have hhi : (PairIdx.ofNe huv).hi = v := by simp [max_eq_right hlt.le]
    have hlo : (PairIdx.ofNe huv).lo = u := by simp [min_eq_left hlt.le]
    have heq := congrArg (Real.sqrt 2 • ·)
      (relDiff_invVec_of_isDiffConsistent hz s (PairIdx.ofNe huv))
    rw [hhi, hlo, smul_smul, mul_inv_cancel₀ hsp.ne', one_smul] at heq
    rw [← heq, neg_sub]
  · simp only [hgt, ↓reduceIte]
    have hhi : (PairIdx.ofNe huv).hi = u := by simp [max_eq_left hgt.le]
    have hlo : (PairIdx.ofNe huv).lo = v := by simp [min_eq_right hgt.le]
    have heq := congrArg (Real.sqrt 2 • ·)
      (relDiff_invVec_of_isDiffConsistent hz s (PairIdx.ofNe huv))
    rw [hhi, hlo, smul_smul, mul_inv_cancel₀ hsp.ne', one_smul] at heq
    exact heq

/-- Backward reconstruction theorem: given `(ZRel, ZSigma, aRel, WRel, WSigma)` satisfying
`IsRelMotionLangevinSDE` (`2 ≤ N`), the $\mathsf R^{-1}$ reconstruction
`(relToParticleProcess ZRel ZSigma, relToParticleCoeff aRel, relToParticleBM WRel WSigma)`
satisfies `IsParticleLangevinSDE`. -/
theorem isParticleLangevinSDE_of_isRelMotionLangevinSDE {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {ZRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ZSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {aRel : PairIdx N → ℝ≥0 → Ω → ℝ}
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hE : IsRelMotionLangevinSDE ℱ P ZRel ZSigma aRel WRel WSigma) :
    IsParticleLangevinSDE ℱ P (relToParticleProcess ZRel ZSigma)
      (relToParticleCoeff aRel) (relToParticleBM WRel WSigma) := by
  have := hE.1.toIsIndepPreBrownian.isProbabilityMeasure
  let Z := relToParticleProcess ZRel ZSigma
  let a := relToParticleCoeff aRel
  let W := relToParticleBM WRel WSigma
  have hBM : IsIndepBrownian (fun (p : Fin N × Fin d) t ω ↦ W p.1 t ω p.2) P :=
    isIndepBrownian_invVec_of_hasQuadCovariationEq hN hE.2.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
      hE.2.2.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.2.2 hE.1 hE.2.2.2.2.2.2.1
  have hZ_dc := ae_isDiffConsistent_of_isRelMotionLangevinSDE hE
  refine ⟨hBM, fun _ _ hij ↦ isProgressive_relToParticleCoeff hE.2.2.2.1 hij,
    fun _ _ hij ↦ relToParticleCoeff_symm aRel hij, ?_, ?_⟩
  · filter_upwards [hE.2.2.2.2.1, hZ_dc] with ω hInt hdc i j hij t
    have heq : (fun s ↦ a i j s ω • (Z i s ω - Z j s ω)) =
        fun s ↦ (if j < i then Real.sqrt 2 else -Real.sqrt 2) •
          (aRel (PairIdx.ofNe hij) s ω • ZRel (PairIdx.ofNe hij) s ω) := by
      funext s
      dsimp only [a, Z, relToParticleProcess_apply]
      rw [relToParticleCoeff_apply_ne _ hij,
        invVec_sub_eq_relDiff_of_isDiffConsistent (hdc s) (ZSigma s ω) hij, smul_comm]
    rw [heq]
    exact (hInt (PairIdx.ofNe hij) t).smul (if j < i then Real.sqrt 2 else -Real.sqrt 2)
  · filter_upwards [hZ_dc, hE.2.2.2.2.2.1, hE.2.1] with ω hdc hSDE hCom i t
    let lhs : Fin N → EuclideanSpace ℝ (Fin d) := fun r ↦ Z r t ω
    let J : Fin N → Fin N → EuclideanSpace ℝ (Fin d) :=
      fun u v ↦ ∫ s in Ioc 0 t, a u v s ω • (Z u s ω - Z v s ω) ∂nnvolume
    have hJ : ∀ u v, u ≠ v → J v u = -J u v := fun u v huv ↦ by
      dsimp only [J]
      have heq : (fun s ↦ a v u s ω • (Z v s ω - Z u s ω)) =
          fun s ↦ -(a u v s ω • (Z u s ω - Z v s ω)) := by
        funext s
        dsimp only [a]
        rw [relToParticleCoeff_symm aRel huv.symm, ← smul_neg, neg_sub]
      rw [heq, integral_neg]
    let rhs : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun r ↦ Z r 0 ω - ∑ j ∈ Finset.univ.erase r, J r j + W r t ω
    have hZ_eq_lhs_rhs : lhs = rhs := by
      rw [show lhs = invVec (fun k ↦ ZRel (PairIdx.adj k) t ω) (ZSigma t ω) from rfl,
        (eq_invVec_iff (by omega : 1 ≤ N) rhs (fun k ↦ ZRel (PairIdx.adj k) t ω)
          (ZSigma t ω)).mpr ?_]
      refine ⟨fun k ↦ ?_, ?_⟩
      · let p : PairIdx N := PairIdx.adj k
        have hdrift : (Real.sqrt 2)⁻¹ • ((- ∑ j₁ ∈ Finset.univ.erase p.hi, J p.hi j₁) -
              (- ∑ j₂ ∈ Finset.univ.erase p.lo, J p.lo j₂)) =
            - ∑ j : PairIdx N, (dotProduct (pairVec p) (pairVec j)) •
              (∫ s in Ioc 0 t, aRel j s ω • ZRel j s ω ∂nnvolume) := by
          rw [sub_div_sqrtTwo_particleDriftSum J hJ p]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          dsimp only [J]
          rw [← integral_smul]
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          have heq_j : (Real.sqrt 2)⁻¹ • (a j.hi j.lo s ω • (Z j.hi s ω - Z j.lo s ω)) =
              aRel j s ω • ZRel j s ω := by
            rw [smul_comm]
            dsimp only [a, Z, relToParticleProcess_apply]
            rw [relToParticleCoeff_apply_ne _ j.lo_lt_hi.ne', PairIdx.ofNe_pair,
              relDiff_invVec_of_isDiffConsistent (hdc s) (ZSigma s ω) j]
          exact heq_j
        have hp_rhs : rhs p.hi - rhs p.lo =
            (Z p.hi 0 ω - Z p.lo 0 ω) +
              ((- ∑ j₁ ∈ Finset.univ.erase p.hi, J p.hi j₁) -
                (- ∑ j₂ ∈ Finset.univ.erase p.lo, J p.lo j₂)) +
              (W p.hi t ω - W p.lo t ω) := by
          simp only [rhs, sub_eq_add_neg]; abel
        change (Real.sqrt 2)⁻¹ • (rhs p.hi - rhs p.lo) = ZRel p t ω
        rw [hp_rhs, smul_add, smul_add, hdrift]
        have hZ0 : (Real.sqrt 2)⁻¹ • (Z p.hi 0 ω - Z p.lo 0 ω) = ZRel p 0 ω := by
          dsimp only [Z, relToParticleProcess_apply, p]
          exact relDiff_invVec _ _ k
        have hWt : (Real.sqrt 2)⁻¹ • (W p.hi t ω - W p.lo t ω) = WRel p t ω := by
          dsimp only [W, relToParticleBM_apply, p]
          exact relDiff_invVec _ _ k
        rw [hZ0, hWt, hSDE p t, sub_eq_add_neg]
      · have hsum_rhs : ∑ r : Fin N, rhs r =
            ∑ r : Fin N, Z r 0 ω -
              (∑ r : Fin N, ∑ j ∈ Finset.univ.erase r, J r j) +
              ∑ r : Fin N, W r t ω := by
          calc ∑ r : Fin N, rhs r
              = ∑ r : Fin N, ((Z r 0 ω - ∑ j ∈ Finset.univ.erase r, J r j) + W r t ω) := rfl
            _ = (∑ r : Fin N, (Z r 0 ω - ∑ j ∈ Finset.univ.erase r, J r j)) +
                  ∑ r : Fin N, W r t ω := Finset.sum_add_distrib
            _ = ∑ r : Fin N, Z r 0 ω - (∑ r : Fin N, ∑ j ∈ Finset.univ.erase r, J r j) +
                  ∑ r : Fin N, W r t ω := by rw [Finset.sum_sub_distrib]
        rw [hsum_rhs, sum_skew_erase_eq_zero J hJ, sub_zero, smul_add]
        have hmZ0 : (N : ℝ)⁻¹ • ∑ r : Fin N, Z r 0 ω = ZSigma 0 ω := by
          dsimp only [Z, relToParticleProcess_apply]
          exact mean_invVec (by omega : 1 ≤ N) _ _
        have hmWt : (N : ℝ)⁻¹ • ∑ r : Fin N, W r t ω = WSigma t ω := by
          dsimp only [W, relToParticleBM_apply]
          exact mean_invVec (by omega : 1 ≤ N) _ _
        rw [hmZ0, hmWt, ← hCom t]
    exact congrFun hZ_eq_lhs_rhs i

/-- **Left-inverse law (on class `[N]`)**: applying backward reconstruction to the forward image
of `(Z, a, W)` recovers `Z` identically, off-diagonal `a` identically, and `W` identically. -/
theorem relToParticle_particleToRel_eq {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a : Fin N → Fin N → ℝ≥0 → Ω → ℝ}
    {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hS : IsParticleLangevinSDE ℱ P Z a W) :
    (relToParticleProcess (relMotionBM Z) (centerOfMassBM Z) = Z) ∧
    (∀ i j : Fin N, i ≠ j →
      relToParticleCoeff (particleToRelCoeff a) i j = a i j) ∧
    (relToParticleBM (relMotionBM W) (centerOfMassBM W) = W) := by
  refine ⟨?_, fun i j hij ↦ ?_, ?_⟩
  · funext i t ω
    exact congrFun (invVec_relDiff_mean (by omega : 1 ≤ N) (fun r ↦ Z r t ω)) i
  · exact relToParticleCoeff_particleToRelCoeff hS.2.2.1 hij
  · funext i t ω
    exact congrFun (invVec_relDiff_mean (by omega : 1 ≤ N) (fun r ↦ W r t ω)) i

/-- **Right-inverse law (on class `[ℰ_N]`)**: applying the forward transform to the backward
reconstruction of `(ZRel, ZSigma, aRel, WRel, WSigma)` recovers `ZRel` and `WRel` up to
indistinguishability (`≡ᵐ[P]`), `aRel` identically, and `ZSigma` and `WSigma` identically. -/
theorem particleToRel_relToParticle_indist {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {ZRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ZSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {aRel : PairIdx N → ℝ≥0 → Ω → ℝ}
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hE : IsRelMotionLangevinSDE ℱ P ZRel ZSigma aRel WRel WSigma) :
    (∀ i : PairIdx N, relMotionBM (relToParticleProcess ZRel ZSigma) i ≡ᵐ[P] ZRel i) ∧
    (centerOfMassBM (relToParticleProcess ZRel ZSigma) = ZSigma) ∧
    (particleToRelCoeff (relToParticleCoeff aRel) = aRel) ∧
    (∀ i : PairIdx N, relMotionBM (relToParticleBM WRel WSigma) i ≡ᵐ[P] WRel i) ∧
    (centerOfMassBM (relToParticleBM WRel WSigma) = WSigma) := by
  have := hE.1.toIsIndepPreBrownian.isProbabilityMeasure
  have hZ_dc := ae_isDiffConsistent_of_isRelMotionLangevinSDE hE
  have hW_dc := ae_isDiffConsistent_of_hasQuadCovariationEq hE.2.2.2.2.2.2.2.2.1
    hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun i ↦ ?_, ?_, ?_, fun i ↦ ?_, ?_⟩
  · filter_upwards [hZ_dc] with ω hdc t
    exact relDiff_invVec_of_isDiffConsistent (hdc t) (ZSigma t ω) i
  · funext t ω; exact mean_invVec (by omega : 1 ≤ N) _ (ZSigma t ω)
  · funext p; exact particleToRelCoeff_relToParticleCoeff aRel p
  · filter_upwards [hW_dc] with ω hdc t
    exact relDiff_invVec_of_isDiffConsistent (hdc t) (WSigma t ω) i
  · funext t ω; exact mean_invVec (by omega : 1 ≤ N) _ (WSigma t ω)

/-- Equivalence relation identifying class-`[N]` triples up to indistinguishability of `(Z, W)`
and off-diagonal equality of `a`. -/
def particleLangevinSetoid {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Setoid {p : (Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → Fin N → ℝ≥0 → Ω → ℝ) ×
        (Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) //
      IsParticleLangevinSDE ℱ P p.1 p.2.1 p.2.2} where
  r p q := (∀ i, p.1.1 i ≡ᵐ[P] q.1.1 i) ∧ (∀ i j, i ≠ j → p.1.2.1 i j = q.1.2.1 i j) ∧
    (∀ i, p.1.2.2 i ≡ᵐ[P] q.1.2.2 i)
  iseqv :=
    ⟨fun _ ↦ ⟨fun _ ↦ Indistinguishable.rfl, fun _ _ _ ↦ rfl, fun _ ↦ Indistinguishable.rfl⟩,
     fun h ↦ ⟨fun i ↦ (h.1 i).symm, fun i j hij ↦ (h.2.1 i j hij).symm, fun i ↦ (h.2.2 i).symm⟩,
     fun h₁ h₂ ↦ ⟨fun i ↦ (h₁.1 i).trans (h₂.1 i), fun i j hij ↦ (h₁.2.1 i j hij).trans
       (h₂.2.1 i j hij), fun i ↦ (h₁.2.2 i).trans (h₂.2.2 i)⟩⟩

/-- Equivalence relation identifying class-`[ℰ_N]` families up to indistinguishability of
`(ZRel, ZSigma, WRel, WSigma)` and equality of `aRel`. -/
def relMotionLangevinSetoid {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Setoid {q : (PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) ×
        (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) ×
        (PairIdx N → ℝ≥0 → Ω → ℝ) ×
        (PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) ×
        (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) //
      IsRelMotionLangevinSDE ℱ P q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2} where
  r p q := (∀ i, p.1.1 i ≡ᵐ[P] q.1.1 i) ∧ (p.1.2.1 ≡ᵐ[P] q.1.2.1) ∧
    (p.1.2.2.1 = q.1.2.2.1) ∧ (∀ i, p.1.2.2.2.1 i ≡ᵐ[P] q.1.2.2.2.1 i) ∧
    (p.1.2.2.2.2 ≡ᵐ[P] q.1.2.2.2.2)
  iseqv :=
    ⟨fun _ ↦ ⟨fun _ ↦ Indistinguishable.rfl, Indistinguishable.rfl, rfl,
      fun _ ↦ Indistinguishable.rfl, Indistinguishable.rfl⟩,
     fun h ↦ ⟨fun i ↦ (h.1 i).symm, h.2.1.symm, h.2.2.1.symm, fun i ↦ (h.2.2.2.1 i).symm,
       h.2.2.2.2.symm⟩,
     fun h₁ h₂ ↦ ⟨fun i ↦ (h₁.1 i).trans (h₂.1 i), h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
       fun i ↦ (h₁.2.2.2.1 i).trans (h₂.2.2.2.1 i), h₁.2.2.2.2.trans h₂.2.2.2.2⟩⟩

/-- Pathwise bijective correspondence: for `2 ≤ N`, the forward and backward SDE transformations
induce an equivalence between particle Langevin SDEs (`IsParticleLangevinSDE`) and relative-motion
Langevin SDEs (`IsRelMotionLangevinSDE`) modulo indistinguishability. -/
def relMotionLangevinEquiv {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Quotient (particleLangevinSetoid (N := N) (d := d) ℱ P) ≃
      Quotient (relMotionLangevinSetoid (N := N) (d := d) ℱ P) where
  toFun := Quotient.lift
    (fun p ↦ Quotient.mk _
      ⟨(relMotionBM p.1.1, centerOfMassBM p.1.1, particleToRelCoeff p.1.2.1,
          relMotionBM p.1.2.2, centerOfMassBM p.1.2.2),
        isRelMotionLangevinSDE_of_isParticleLangevinSDE hN p.2⟩)
    fun p q hpq ↦ Quotient.sound
      ⟨fun i ↦ by
        filter_upwards [hpq.1 i.hi, hpq.1 i.lo] with ω hhi hlo t
        simp only [relMotionBM_apply, hhi t, hlo t],
       by
        filter_upwards [ae_all_iff.mpr hpq.1] with ω hω t
        dsimp only [centerOfMassBM_apply]
        exact congrArg ((N : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ hω i t),
       funext fun j ↦ hpq.2.1 j.hi j.lo j.lo_lt_hi.ne',
       fun i ↦ by
        filter_upwards [hpq.2.2 i.hi, hpq.2.2 i.lo] with ω hhi hlo t
        simp only [relMotionBM_apply, hhi t, hlo t],
       by
        filter_upwards [ae_all_iff.mpr hpq.2.2] with ω hω t
        dsimp only [centerOfMassBM_apply]
        exact congrArg ((N : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ hω i t)⟩
  invFun := Quotient.lift
    (fun q ↦ Quotient.mk _
      ⟨(relToParticleProcess q.1.1 q.1.2.1, relToParticleCoeff q.1.2.2.1,
          relToParticleBM q.1.2.2.2.1 q.1.2.2.2.2),
        isParticleLangevinSDE_of_isRelMotionLangevinSDE hN q.2⟩)
    fun p q hpq ↦ Quotient.sound
      ⟨fun i ↦ by
        filter_upwards [ae_all_iff.mpr hpq.1, hpq.2.1] with ω hZω hSig t
        simp only [relToParticleProcess_apply, invVec_apply, hSig t]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hZω _ t],
       fun i j hij ↦ by
        funext s ω
        simp only [relToParticleCoeff_apply_ne _ hij, hpq.2.2.1],
       fun i ↦ by
        filter_upwards [ae_all_iff.mpr hpq.2.2.2.1, hpq.2.2.2.2] with ω hWω hSig t
        simp only [relToParticleBM_apply, invVec_apply, hSig t]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hWω _ t]⟩
  left_inv p := Quotient.inductionOn p fun p ↦ Quotient.sound (by
    have hind := relToParticle_particleToRel_eq hN p.2
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · change relToParticleProcess (relMotionBM p.1.1) (centerOfMassBM p.1.1) i ≡ᵐ[P] p.1.1 i
      rw [hind.1]
    · change relToParticleCoeff (particleToRelCoeff p.1.2.1) i j = p.1.2.1 i j
      exact hind.2.1 i j hij
    · change relToParticleBM (relMotionBM p.1.2.2) (centerOfMassBM p.1.2.2) i ≡ᵐ[P] p.1.2.2 i
      rw [hind.2.2])
  right_inv q := Quotient.inductionOn q fun q ↦ Quotient.sound (by
    have hind := particleToRel_relToParticle_indist hN q.2
    refine ⟨hind.1, ?_, hind.2.2.1, hind.2.2.2.1, ?_⟩
    · change centerOfMassBM (relToParticleProcess q.1.1 q.1.2.1) ≡ᵐ[P] q.1.2.1
      rw [hind.2.1]
    · change centerOfMassBM (relToParticleBM q.1.2.2.2.1 q.1.2.2.2.2) ≡ᵐ[P] q.1.2.2.2.2
      rw [hind.2.2.2.2])

@[simp]
theorem relMotionLangevinEquiv_mk {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (p : {p : (Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → Fin N → ℝ≥0 → Ω → ℝ) ×
        (Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) //
      IsParticleLangevinSDE ℱ P p.1 p.2.1 p.2.2}) :
    relMotionLangevinEquiv hN ℱ P (Quotient.mk _ p) = Quotient.mk _
      ⟨(relMotionBM p.1.1, centerOfMassBM p.1.1, particleToRelCoeff p.1.2.1,
          relMotionBM p.1.2.2, centerOfMassBM p.1.2.2),
        isRelMotionLangevinSDE_of_isParticleLangevinSDE hN p.2⟩ := rfl

@[simp]
theorem relMotionLangevinEquiv_symm_mk {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (q : {q : (PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) ×
        (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) ×
        (PairIdx N → ℝ≥0 → Ω → ℝ) ×
        (PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) ×
        (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) //
      IsRelMotionLangevinSDE ℱ P q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2}) :
    (relMotionLangevinEquiv hN ℱ P).symm (Quotient.mk _ q) = Quotient.mk _
      ⟨(relToParticleProcess q.1.1 q.1.2.1, relToParticleCoeff q.1.2.2.1,
          relToParticleBM q.1.2.2.2.1 q.1.2.2.2.2),
        isParticleLangevinSDE_of_isRelMotionLangevinSDE hN q.2⟩ := rfl

/-- Deterministic initial-center specialization (backward): when $\mathcal Z^\Sigma_t = z^\Sigma_0
+ W^\Sigma_t$ with deterministic $z^\Sigma_0 \in E$, the reconstructed particles satisfy class
`[N]` together with $N^{-1} \sum_{i=1}^N \mathcal Z^i_0 = z^\Sigma_0$ almost surely. -/
theorem isParticleLangevinSDE_of_isRelMotionLangevinSDE_const {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {ZRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (zSigma0 : EuclideanSpace ℝ (Fin d))
    {aRel : PairIdx N → ℝ≥0 → Ω → ℝ}
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hE : IsRelMotionLangevinSDE ℱ P ZRel (fun t ω ↦ zSigma0 + WSigma t ω) aRel WRel WSigma) :
    IsParticleLangevinSDE ℱ P (relToParticleProcess ZRel (fun t ω ↦ zSigma0 + WSigma t ω))
      (relToParticleCoeff aRel) (relToParticleBM WRel WSigma) ∧
    (∀ᵐ ω ∂P, (N : ℝ)⁻¹ • ∑ i : Fin N,
      relToParticleProcess ZRel (fun t ω ↦ zSigma0 + WSigma t ω) i 0 ω = zSigma0) := by
  refine ⟨isParticleLangevinSDE_of_isRelMotionLangevinSDE hN hE, ?_⟩
  filter_upwards [hE.ae_WSigma_zero (by omega : 1 ≤ N)] with ω hW0
  dsimp only [relToParticleProcess_apply]
  rw [mean_invVec (by omega : 1 ≤ N), hW0, add_zero]

/-- Deterministic initial-center specialization (forward): when $N^{-1} \sum_{i=1}^N \mathcal Z^i_0
= z^\Sigma_0$ almost surely for $z^\Sigma_0 \in E$, the forward image satisfies
`IsRelMotionLangevinSDE` with deterministic-offset center `fun t ω ↦ zSigma0 + centerOfMassBM W t ω`
and `centerOfMassBM Z ≡ᵐ[P] fun t ω ↦ zSigma0 + centerOfMassBM W t ω`. -/
theorem isRelMotionLangevinSDE_const_of_isParticleLangevinSDE {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a : Fin N → Fin N → ℝ≥0 → Ω → ℝ}
    {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hS : IsParticleLangevinSDE ℱ P Z a W)
    {zSigma0 : EuclideanSpace ℝ (Fin d)}
    (hz0 : ∀ᵐ ω ∂P, (N : ℝ)⁻¹ • ∑ i : Fin N, Z i 0 ω = zSigma0) :
    IsRelMotionLangevinSDE ℱ P (relMotionBM Z) (fun t ω ↦ zSigma0 + centerOfMassBM W t ω)
      (particleToRelCoeff a) (relMotionBM W) (centerOfMassBM W) ∧
    (centerOfMassBM Z ≡ᵐ[P] fun t ω ↦ zSigma0 + centerOfMassBM W t ω) := by
  have hE := isRelMotionLangevinSDE_of_isParticleLangevinSDE hN hS
  have hind : centerOfMassBM Z ≡ᵐ[P] fun t ω ↦ zSigma0 + centerOfMassBM W t ω := by
    filter_upwards [stochasticCenterOfMass_eq (by omega : 1 ≤ N) hS, hz0] with ω hcom h0 t
    dsimp only [centerOfMassBM_apply]
    rw [hcom t, h0]
  exact ⟨hE.congr (fun _ ↦ Indistinguishable.rfl) hind rfl (fun _ ↦ Indistinguishable.rfl)
    Indistinguishable.rfl, hind⟩

end MainTransformation

end Papers.arxiv_2401_17243
