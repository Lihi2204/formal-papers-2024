module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Constructions
public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.Analysis.Semigroups.ResolventPerturbation

import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Core Definitions for Quantitative Quantum Zeno and Strong Damping Limits

This module defines the Banach-space, discrete-simplex, generalised-binomial, quantum-Zeno, and
strong-damping objects and convergence-rate quantities studied in Robert Salzmann,
*Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology* (`arXiv:2409.06469v1`),
stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2409_06469.IsContraction`, `Papers.arxiv_2409_06469.fixedSubspace`,
  `Papers.arxiv_2409_06469.cesaroMean`: operator contractions, fixed-point subspaces, and
  Cesàro means on complex Banach spaces.
- `Papers.arxiv_2409_06469.IsStronglyPowerConvergentTo`,
  `Papers.arxiv_2409_06469.IsUniformlyPowerConvergentTo`,
  `Papers.arxiv_2409_06469.IsUniformlyStronglyPowerConvergentOn`,
  `Papers.arxiv_2409_06469.uniformPowerSpeed`, `Papers.arxiv_2409_06469.powerSpeed`:
  strong and uniform power convergence of contractions and their abstract tail convergence speeds.
- `Papers.arxiv_2409_06469.discreteSimplex`,
  `Papers.arxiv_2409_06469.discreteSimplexInterior`,
  `Papers.arxiv_2409_06469.binomTerm`, `Papers.arxiv_2409_06469.simplexOpSum`,
  `Papers.arxiv_2409_06469.genBinomProd`, `Papers.arxiv_2409_06469.effectiveBinomOp`,
  `Papers.arxiv_2409_06469.effectiveZenoOp`, `Papers.arxiv_2409_06469.zenoProd`:
  discrete simplices, non-commutative binomial operator products, effective Zeno dynamics, and
  quantum Zeno products.
- `Papers.arxiv_2409_06469.sMaxBino`, `Papers.arxiv_2409_06469.sSupBinoENNReal`,
  `Papers.arxiv_2409_06469.sSupBino`, `Papers.arxiv_2409_06469.sSupZenoENNReal`,
  `Papers.arxiv_2409_06469.sSupZeno`: quantitative error functionals for generalised binomial
  and quantum Zeno convergence.
- `Papers.arxiv_2409_06469.IsStronglyMixingTo`,
  `Papers.arxiv_2409_06469.IsUniformlyMixingTo`,
  `Papers.arxiv_2409_06469.mixingSpeed`, `Papers.arxiv_2409_06469.vSupDampENNReal`,
  `Papers.arxiv_2409_06469.vSupDamp`, `Papers.arxiv_2409_06469.perturbedSemigroup`,
  `Papers.arxiv_2409_06469.dampedSemigroup`, `Papers.arxiv_2409_06469.dampedEvolution`:
  mixing contraction semigroups, abstract mixing speeds, and bounded-perturbation damped
  evolution `exp(t (γ K + L))`.

## Source correspondence

- `Preliminaries.tex`:
  `IsContraction`, `fixedSubspace`, `cesaroMean`, `IsStronglyPowerConvergentTo`,
  `IsUniformlyPowerConvergentTo`, `IsStronglyMixingTo`, `IsUniformlyMixingTo`,
  `perturbedSemigroup`, `norm_perturbedSemigroup_realOperator_le`.
- `General_Bino_Formel_and_Application.tex`:
  `uniformPowerSpeed`, `genBinomProd`, `effectiveBinomOp`, `effectiveZenoOp`, `sSupBinoENNReal`,
  `sSupBino`, `powerSpeed`, `zenoProd`, `sSupZenoENNReal`, `sSupZeno`, `mixingSpeed`,
  `dampedSemigroup`, `dampedEvolution`, `vSupDampENNReal`, `vSupDamp`, `discreteSimplex`,
  `discreteSimplexInterior`, `binomTerm`, `simplexOpSum`, `sMaxBino`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set TauCeti.Semigroups
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2409_06469

/-! ### Section 1: Contractions, fixed points, and power-convergence speeds -/

section Contractions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A bounded linear operator `M` on a complex normed space `X` is a contraction if `‖M‖ ≤ 1`. -/
def IsContraction (M : X →L[ℂ] X) : Prop :=
  ‖M‖ ≤ 1

theorem isContraction_def (M : X →L[ℂ] X) : IsContraction M = (‖M‖ ≤ 1) := by rfl

@[simp, grind =]
theorem isContraction_iff {M : X →L[ℂ] X} : IsContraction M ↔ ‖M‖ ≤ 1 := by rfl

/-- The fixed-point subspace `{x ∈ X | M x = x} = ker(id - M)` of a bounded operator `M`. -/
def fixedSubspace (M : X →L[ℂ] X) : Submodule ℂ X :=
  LinearMap.ker ((ContinuousLinearMap.id ℂ X - M : X →L[ℂ] X) : X →ₗ[ℂ] X)

theorem fixedSubspace_def (M : X →L[ℂ] X) :
    fixedSubspace M = LinearMap.ker ((ContinuousLinearMap.id ℂ X - M : X →L[ℂ] X) : X →ₗ[ℂ] X) :=
  by rfl

@[simp, grind =]
theorem mem_fixedSubspace_iff {M : X →L[ℂ] X} {x : X} :
    x ∈ fixedSubspace M ↔ M x = x := by
  simpa [fixedSubspace, sub_eq_zero] using (@eq_comm _ x (M x))

/-- The `n`-th Cesàro mean `A_n = n⁻¹ • ∑_{k=1}^n M^k` of a bounded operator `M`. -/
def cesaroMean (M : X →L[ℂ] X) (n : ℕ) : X →L[ℂ] X :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, M ^ k

theorem cesaroMean_def (M : X →L[ℂ] X) (n : ℕ) :
    cesaroMean M n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, M ^ k := by rfl

@[simp]
theorem cesaroMean_apply (M : X →L[ℂ] X) (n : ℕ) (x : X) :
    cesaroMean M n x = (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (M ^ k) x := by
  simp [cesaroMean]

/-- Strong power convergence `lim_{n → ∞} M^n x = P x` for every `x : X`. -/
def IsStronglyPowerConvergentTo (M P : X →L[ℂ] X) : Prop :=
  ∀ x : X, Tendsto (fun n : ℕ ↦ (M ^ n) x) atTop (𝓝 (P x))

theorem isStronglyPowerConvergentTo_def (M P : X →L[ℂ] X) :
    IsStronglyPowerConvergentTo M P =
      ∀ x : X, Tendsto (fun n : ℕ ↦ (M ^ n) x) atTop (𝓝 (P x)) := by rfl

@[simp, grind =]
theorem isStronglyPowerConvergentTo_iff {M P : X →L[ℂ] X} :
    IsStronglyPowerConvergentTo M P ↔
      ∀ x : X, Tendsto (fun n : ℕ ↦ (M ^ n) x) atTop (𝓝 (P x)) := by rfl

/-- Uniform (operator-norm) power convergence `lim_{n → ∞} M^n = P` in `X →L[ℂ] X`. -/
def IsUniformlyPowerConvergentTo (M P : X →L[ℂ] X) : Prop :=
  Tendsto (fun n : ℕ ↦ M ^ n) atTop (𝓝 P)

theorem isUniformlyPowerConvergentTo_def (M P : X →L[ℂ] X) :
    IsUniformlyPowerConvergentTo M P = Tendsto (fun n : ℕ ↦ M ^ n) atTop (𝓝 P) := by rfl

@[simp, grind =]
theorem isUniformlyPowerConvergentTo_iff {M P : X →L[ℂ] X} :
    IsUniformlyPowerConvergentTo M P ↔ Tendsto (fun n : ℕ ↦ M ^ n) atTop (𝓝 P) := by rfl

/-- Strong power convergence `lim_{n → ∞} (M r)^n x = P x` uniformly in `r ∈ R'` for every
`x : X`. -/
def IsUniformlyStronglyPowerConvergentOn (M : ℝ → X →L[ℂ] X) (R' : Set ℝ)
    (P : X →L[ℂ] X) : Prop :=
  ∀ x : X, TendstoUniformlyOn (fun (n : ℕ) (r : ℝ) ↦ (M r ^ n) x) (fun _ ↦ P x) atTop R'

theorem isUniformlyStronglyPowerConvergentOn_def (M : ℝ → X →L[ℂ] X) (R' : Set ℝ)
    (P : X →L[ℂ] X) :
    IsUniformlyStronglyPowerConvergentOn M R' P =
      ∀ x : X, TendstoUniformlyOn (fun (n : ℕ) (r : ℝ) ↦ (M r ^ n) x) (fun _ ↦ P x) atTop R' := by
  rfl

@[simp, grind =]
theorem isUniformlyStronglyPowerConvergentOn_iff {M : ℝ → X →L[ℂ] X} {R' : Set ℝ}
    {P : X →L[ℂ] X} :
    IsUniformlyStronglyPowerConvergentOn M R' P ↔
      ∀ x : X, TendstoUniformlyOn (fun (n : ℕ) (r : ℝ) ↦ (M r ^ n) x) (fun _ ↦ P x) atTop R' := by
  rfl

/-- Abstract speed of uniform-in-`R'` strong power convergence:
`s_n(x) = sup_{n' ≥ n, r ∈ R'} ‖((M r)^{n'} - P) x‖` (equal to `0` when `R'` is empty). -/
def uniformPowerSpeed (M : ℝ → X →L[ℂ] X) (R' : Set ℝ) (P : X →L[ℂ] X) (n : ℕ) (x : X) : ℝ :=
  sSup (Set.range fun p : {m : ℕ // n ≤ m} × R' ↦ ‖(M p.2.1 ^ p.1.1 - P) x‖)

theorem uniformPowerSpeed_def (M : ℝ → X →L[ℂ] X) (R' : Set ℝ) (P : X →L[ℂ] X) (n : ℕ) (x : X) :
    uniformPowerSpeed M R' P n x =
      sSup (Set.range fun p : {m : ℕ // n ≤ m} × R' ↦ ‖(M p.2.1 ^ p.1.1 - P) x‖) := by rfl

/-- Abstract speed of strong power convergence for a single contraction `M`:
`s_n(x) = sup_{n' ≥ n} ‖(M^{n'} - P) x‖`. -/
def powerSpeed (M P : X →L[ℂ] X) (n : ℕ) (x : X) : ℝ :=
  sSup (Set.range fun n' : {m : ℕ // n ≤ m} ↦ ‖(M ^ n'.1 - P) x‖)

theorem powerSpeed_def (M P : X →L[ℂ] X) (n : ℕ) (x : X) :
    powerSpeed M P n x = sSup (Set.range fun n' : {m : ℕ // n ≤ m} ↦ ‖(M ^ n'.1 - P) x‖) := by rfl

end Contractions

/-! ### Section 2: Discrete simplices and non-commutative binomial operator products -/

section DiscreteSimplexAndBinomial

/-- The discrete `k`-simplex `Δ^k_disc(n) = {i ∈ ℕ₀^k | (∑_l i_l) + k ≤ n}`. Using
`(∑_l i_l) + k ≤ n` avoids natural-number subtraction truncation when `n < k`. -/
def discreteSimplex (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter fun i ↦ (∑ l, i l) + k ≤ n

theorem discreteSimplex_def (k n : ℕ) :
    discreteSimplex k n =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter fun i ↦
        (∑ l, i l) + k ≤ n := by rfl

@[simp, grind =]
theorem mem_discreteSimplex_iff {k n : ℕ} {i : Fin k → ℕ} :
    i ∈ discreteSimplex k n ↔ (∑ l, i l) + k ≤ n := by
  rw [discreteSimplex, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun l ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hl : i l ≤ ∑ m, i m := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  omega

/-- The interior discrete simplex
`I_{n,k}(N) = {i ∈ ℕ₀^k | (∀ l < k, N_l ≤ i_l) ∧ (∑_l i_l) + k + N_k ≤ n}`. -/
def discreteSimplexInterior (n k : ℕ) (N : Fin (k + 1) → ℕ) : Finset (Fin k → ℕ) :=
  (discreteSimplex k n).filter fun i ↦
    (∀ l : Fin k, N l.castSucc ≤ i l) ∧ (∑ l, i l) + k + N (Fin.last k) ≤ n

theorem discreteSimplexInterior_def (n k : ℕ) (N : Fin (k + 1) → ℕ) :
    discreteSimplexInterior n k N =
      (discreteSimplex k n).filter fun i ↦
        (∀ l : Fin k, N l.castSucc ≤ i l) ∧ (∑ l, i l) + k + N (Fin.last k) ≤ n := by rfl

@[simp, grind =]
theorem mem_discreteSimplexInterior_iff {n k : ℕ} {N : Fin (k + 1) → ℕ} {i : Fin k → ℕ} :
    i ∈ discreteSimplexInterior n k N ↔
      (∀ l : Fin k, N l.castSucc ≤ i l) ∧ (∑ l, i l) + k + N (Fin.last k) ≤ n := by
  rw [discreteSimplexInterior, Finset.mem_filter, mem_discreteSimplex_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- The complementary exponent `i_{k+1} = n - k - ∑_{l=1}^k i_l` associated with `i ∈ Δ^k_disc(n)`.
-/
def lastGap (n k : ℕ) (i : Fin k → ℕ) : ℕ :=
  n - k - ∑ l, i l

theorem lastGap_def (n k : ℕ) (i : Fin k → ℕ) : lastGap n k i = n - k - ∑ l, i l := by rfl

/-- The `(k + 1)`-tuple `(i_1, ..., i_k, n - k - ∑_l i_l)` of `M`-exponents. -/
def fullExponents (n k : ℕ) (i : Fin k → ℕ) : Fin (k + 1) → ℕ :=
  Fin.snoc i (lastGap n k i)

theorem fullExponents_def (n k : ℕ) (i : Fin k → ℕ) :
    fullExponents n k i = Fin.snoc i (lastGap n k i) := by rfl

@[simp]
theorem fullExponents_castSucc (n k : ℕ) (i : Fin k → ℕ) (l : Fin k) :
    fullExponents n k i l.castSucc = i l := by
  simp [fullExponents]

@[simp]
theorem fullExponents_last (n k : ℕ) (i : Fin k → ℕ) :
    fullExponents n k i (Fin.last k) = lastGap n k i := by
  simp [fullExponents]

@[simp]
theorem init_fullExponents (n k : ℕ) (i : Fin k → ℕ) :
    Fin.init (fullExponents n k i) = i := by
  simp [fullExponents]

section OperatorProducts

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Ordered operator word `M^{e_k} L M^{e_{k-1}} L ⋯ M^{e_1} L M^{e_0}` in `X →L[ℂ] X`. -/
def wordProd (M L : X →L[ℂ] X) : ∀ k : ℕ, (Fin (k + 1) → ℕ) → X →L[ℂ] X
  | 0, e => M ^ e 0
  | k + 1, e => (M ^ e (Fin.last (k + 1))).comp (L.comp (wordProd M L k (Fin.init e)))

@[simp]
theorem wordProd_zero (M L : X →L[ℂ] X) (e : Fin 1 → ℕ) :
    wordProd M L 0 e = M ^ e 0 := by rfl

@[simp]
theorem wordProd_succ (M L : X →L[ℂ] X) (k : ℕ) (e : Fin (k + 2) → ℕ) :
    wordProd M L (k + 1) e =
      (M ^ e (Fin.last (k + 1))).comp (L.comp (wordProd M L k (Fin.init e))) := by rfl

/-- Summand `(∏_{m=k+1}^2 M^{i_m} L) M^{i_1}` over `i ∈ Δ^k_disc(n)`. -/
def binomTerm (M L : X →L[ℂ] X) (n k : ℕ) (i : Fin k → ℕ) : X →L[ℂ] X :=
  wordProd M L k (fullExponents n k i)

theorem binomTerm_def (M L : X →L[ℂ] X) (n k : ℕ) (i : Fin k → ℕ) :
    binomTerm M L n k i = wordProd M L k (fullExponents n k i) := by rfl

/-- Scaled simplex operator sum `n^{-k} • ∑_{i ∈ Δ^k_disc(n)} (∏_{m=k+1}^2 M^{i_m} L) M^{i_1}`. -/
def simplexOpSum (M L : X →L[ℂ] X) (n k : ℕ) : X →L[ℂ] X :=
  ((n : ℝ) ^ k)⁻¹ • ∑ i ∈ discreteSimplex k n, binomTerm M L n k i

theorem simplexOpSum_def (M L : X →L[ℂ] X) (n k : ℕ) :
    simplexOpSum M L n k =
      ((n : ℝ) ^ k)⁻¹ • ∑ i ∈ discreteSimplex k n, binomTerm M L n k i := by rfl

@[simp]
theorem simplexOpSum_apply (M L : X →L[ℂ] X) (n k : ℕ) (x : X) :
    simplexOpSum M L n k x =
      ((n : ℝ) ^ k)⁻¹ • ∑ i ∈ discreteSimplex k n, binomTerm M L n k i x := by
  simp [simplexOpSum]

/-- Generalised binomial product `(M + n⁻¹ • L)^n`. -/
def genBinomProd (M L : X →L[ℂ] X) (n : ℕ) : X →L[ℂ] X :=
  (M + (n : ℝ)⁻¹ • L) ^ n

theorem genBinomProd_def (M L : X →L[ℂ] X) (n : ℕ) :
    genBinomProd M L n = (M + (n : ℝ)⁻¹ • L) ^ n := by rfl

/-- Effective Zeno evolution operator `exp(t • P L P) ∘ P` on `[CompleteSpace X]`. -/
def effectiveZenoOp (P L : X →L[ℂ] X) (t : ℝ) : X →L[ℂ] X :=
  (NormedSpace.exp (t • P.comp (L.comp P))).comp P

theorem effectiveZenoOp_def (P L : X →L[ℂ] X) (t : ℝ) :
    effectiveZenoOp P L t = (NormedSpace.exp (t • P.comp (L.comp P))).comp P := by rfl

@[simp]
theorem effectiveZenoOp_apply (P L : X →L[ℂ] X) (t : ℝ) (x : X) :
    effectiveZenoOp P L t x = NormedSpace.exp (t • P.comp (L.comp P)) (P x) := by rfl

/-- Effective unit-time binomial limit operator `exp(P L P) ∘ P`. -/
def effectiveBinomOp (P L : X →L[ℂ] X) : X →L[ℂ] X :=
  (NormedSpace.exp (P.comp (L.comp P))).comp P

theorem effectiveBinomOp_def (P L : X →L[ℂ] X) :
    effectiveBinomOp P L = (NormedSpace.exp (P.comp (L.comp P))).comp P := by rfl

@[simp]
theorem effectiveBinomOp_apply (P L : X →L[ℂ] X) (x : X) :
    effectiveBinomOp P L x = NormedSpace.exp (P.comp (L.comp P)) (P x) := by rfl

@[simp]
theorem effectiveZenoOp_one (P L : X →L[ℂ] X) :
    effectiveZenoOp P L 1 = effectiveBinomOp P L := by
  simp [effectiveZenoOp, effectiveBinomOp]

/-- Quantum Zeno product `(M * exp((t / n) • L))^n`. -/
def zenoProd (M L : X →L[ℂ] X) (t : ℝ) (n : ℕ) : X →L[ℂ] X :=
  (M * NormedSpace.exp ((t / (n : ℝ)) • L)) ^ n

theorem zenoProd_def (M L : X →L[ℂ] X) (t : ℝ) (n : ℕ) :
    zenoProd M L t n = (M * NormedSpace.exp ((t / (n : ℝ)) • L)) ^ n := by rfl

/-- Supremum norm `sup_{r̃ ∈ R} ‖L r̃‖` of an operator family `L` on `R`. -/
def supOpNormOn (L : ℝ → X →L[ℂ] X) (R : Set ℝ) : ℝ :=
  sSup ((fun r ↦ ‖L r‖) '' R)

theorem supOpNormOn_def (L : ℝ → X →L[ℂ] X) (R : Set ℝ) :
    supOpNormOn L R = sSup ((fun r ↦ ‖L r‖) '' R) := by rfl

/-- Individual `l`-th rate term `(sup_{r̃ ∈ R} ‖L r̃‖)^{-l} s_{N_l}((L_r P)^l x) + (N_l / n) ‖x‖`
(0-indexed `l : ℕ` corresponding to `l_paper - 1 ∈ ℕ₀`). -/
def binoRateTerm (M L : ℝ → X →L[ℂ] X) (R R' : Set ℝ) (P : X →L[ℂ] X)
    (n : ℕ) (x : X) (r : ℝ) (m l : ℕ) : ℝ :=
  (supOpNormOn L R) ^ (-(l : ℤ)) * uniformPowerSpeed M R' P m (((L r * P) ^ l) x) +
    (m : ℝ) / (n : ℝ) * ‖x‖

theorem binoRateTerm_def (M L : ℝ → X →L[ℂ] X) (R R' : Set ℝ) (P : X →L[ℂ] X)
    (n : ℕ) (x : X) (r : ℝ) (m l : ℕ) :
    binoRateTerm M L R R' P n x r m l =
      (supOpNormOn L R) ^ (-(l : ℤ)) * uniformPowerSpeed M R' P m (((L r * P) ^ l) x) +
        (m : ℝ) / (n : ℝ) * ‖x‖ := by rfl

/-- Finite maximum error functional `s^max_n(x, L_r, N)` over `l ∈ Fin (k + 1)`. -/
def sMaxBino (M L : ℝ → X →L[ℂ] X) (R R' : Set ℝ) (P : X →L[ℂ] X)
    (n k : ℕ) (x : X) (r : ℝ) (N : Fin (k + 1) → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun l : Fin (k + 1) ↦
    binoRateTerm M L R R' P n x r (N l) l.1

theorem sMaxBino_def (M L : ℝ → X →L[ℂ] X) (R R' : Set ℝ) (P : X →L[ℂ] X)
    (n k : ℕ) (x : X) (r : ℝ) (N : Fin (k + 1) → ℕ) :
    sMaxBino M L R R' P n k x r N =
      Finset.univ.sup' Finset.univ_nonempty fun l : Fin (k + 1) ↦
        binoRateTerm M L R R' P n x r (N l) l.1 := by rfl

/-- Extended-nonnegative-real supremum rate functional `s^sup_n(x, L_r, N) ∈ [0, ∞]` for arbitrary
sequences `N : ℕ → ℕ` (avoiding `sSup = 0` truncation when `N` is unbounded). -/
def sSupBinoENNReal (M L : ℝ → X →L[ℂ] X) (R R' : Set ℝ) (P : X →L[ℂ] X)
    (n : ℕ) (x : X) (r : ℝ) (N : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ l : ℕ, ENNReal.ofReal (binoRateTerm M L R R' P n x r (N l) l)

theorem sSupBinoENNReal_def (M L : ℝ → X →L[ℂ] X) (R R' : Set ℝ) (P : X →L[ℂ] X)
    (n : ℕ) (x : X) (r : ℝ) (N : ℕ → ℕ) :
    sSupBinoENNReal M L R R' P n x r N =
      ⨆ l : ℕ, ENNReal.ofReal (binoRateTerm M L R R' P n x r (N l) l) := by rfl

/-- Real-valued supremum rate functional `s^sup_n(x, L_r, N)` for bounded sequences `N : ℕ → ℕ`. -/
def sSupBino (M L : ℝ → X →L[ℂ] X) (R R' : Set ℝ) (P : X →L[ℂ] X)
    (n : ℕ) (x : X) (r : ℝ) (N : ℕ → ℕ) : ℝ :=
  sSup (Set.range fun l : ℕ ↦ binoRateTerm M L R R' P n x r (N l) l)

theorem sSupBino_def (M L : ℝ → X →L[ℂ] X) (R R' : Set ℝ) (P : X →L[ℂ] X)
    (n : ℕ) (x : X) (r : ℝ) (N : ℕ → ℕ) :
    sSupBino M L R R' P n x r N =
      sSup (Set.range fun l : ℕ ↦ binoRateTerm M L R R' P n x r (N l) l) := by rfl

/-- Individual `l`-th Zeno rate term `‖A‖^{-l} s_{N_l}((A P)^l x) + (N_l / n) ‖x‖` (with `A = t • L`
and 0-indexed `l : ℕ`). -/
def zenoRateTerm (M P A : X →L[ℂ] X) (n : ℕ) (x : X) (m l : ℕ) : ℝ :=
  ‖A‖ ^ (-(l : ℤ)) * powerSpeed M P m (((A * P) ^ l) x) + (m : ℝ) / (n : ℝ) * ‖x‖

theorem zenoRateTerm_def (M P A : X →L[ℂ] X) (n : ℕ) (x : X) (m l : ℕ) :
    zenoRateTerm M P A n x m l =
      ‖A‖ ^ (-(l : ℤ)) * powerSpeed M P m (((A * P) ^ l) x) + (m : ℝ) / (n : ℝ) * ‖x‖ := by rfl

/-- Extended-nonnegative-real Zeno rate functional `s^sup_n(x, A, N) ∈ [0, ∞]`. -/
def sSupZenoENNReal (M P A : X →L[ℂ] X) (n : ℕ) (x : X) (N : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ l : ℕ, ENNReal.ofReal (zenoRateTerm M P A n x (N l) l)

theorem sSupZenoENNReal_def (M P A : X →L[ℂ] X) (n : ℕ) (x : X) (N : ℕ → ℕ) :
    sSupZenoENNReal M P A n x N =
      ⨆ l : ℕ, ENNReal.ofReal (zenoRateTerm M P A n x (N l) l) := by rfl

/-- Real-valued Zeno rate functional `s^sup_n(x, A, N)` for bounded sequences `N : ℕ → ℕ`. -/
def sSupZeno (M P A : X →L[ℂ] X) (n : ℕ) (x : X) (N : ℕ → ℕ) : ℝ :=
  sSup (Set.range fun l : ℕ ↦ zenoRateTerm M P A n x (N l) l)

theorem sSupZeno_def (M P A : X →L[ℂ] X) (n : ℕ) (x : X) (N : ℕ → ℕ) :
    sSupZeno M P A n x N = sSup (Set.range fun l : ℕ ↦ zenoRateTerm M P A n x (N l) l) := by rfl

end OperatorProducts

end DiscreteSimplexAndBinomial

/-! ### Section 3: Mixing contraction semigroups and bounded-perturbation damped evolution -/

section SemigroupsAndDamping

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A contraction `C₀`-semigroup `S` is strongly mixing towards `P : X →L[ℂ] X` if
`lim_{γ → ∞} S(γ) x = P x` for every `x : X`. -/
def IsStronglyMixingTo (S : ContractionSemigroup X) (P : X →L[ℂ] X) : Prop :=
  ∀ x : X, Tendsto (fun γ : ℝ ↦ S.realOperator γ x) atTop (𝓝 (P x))

theorem isStronglyMixingTo_def (S : ContractionSemigroup X) (P : X →L[ℂ] X) :
    IsStronglyMixingTo S P =
      ∀ x : X, Tendsto (fun γ : ℝ ↦ S.realOperator γ x) atTop (𝓝 (P x)) := by rfl

@[simp, grind =]
theorem isStronglyMixingTo_iff {S : ContractionSemigroup X} {P : X →L[ℂ] X} :
    IsStronglyMixingTo S P ↔
      ∀ x : X, Tendsto (fun γ : ℝ ↦ S.realOperator γ x) atTop (𝓝 (P x)) := by rfl

/-- A complex-linear contraction `C₀`-semigroup `S` is uniformly mixing towards `P : X →L[ℂ] X` if
`lim_{γ → ∞} ‖S(γ) - P‖ = 0` in operator norm. -/
def IsUniformlyMixingTo (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (P : X →L[ℂ] X) : Prop :=
  Tendsto (fun γ : ℝ≥0 ↦ S.complexLinearOperator hS γ) atTop (𝓝 P)

theorem isUniformlyMixingTo_def (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (P : X →L[ℂ] X) :
    IsUniformlyMixingTo S hS P =
      Tendsto (fun γ : ℝ≥0 ↦ S.complexLinearOperator hS γ) atTop (𝓝 P) := by rfl

@[simp, grind =]
theorem isUniformlyMixingTo_iff {S : ContractionSemigroup X} {hS : S.IsComplexLinear}
    {P : X →L[ℂ] X} :
    IsUniformlyMixingTo S hS P ↔
      Tendsto (fun γ : ℝ≥0 ↦ S.complexLinearOperator hS γ) atTop (𝓝 P) := by rfl

/-- Abstract strong-mixing convergence speed
`v_γ(x) = sup_{γ' ≥ γ} ‖(S(γ') - P) x‖` of a contraction semigroup `S`. -/
def mixingSpeed (S : ContractionSemigroup X) (P : X →L[ℂ] X) (γ : ℝ) (x : X) : ℝ :=
  sSup (Set.range fun γ' : {τ : ℝ // γ ≤ τ} ↦ ‖S.realOperator γ'.1 x - P x‖)

theorem mixingSpeed_def (S : ContractionSemigroup X) (P : X →L[ℂ] X) (γ : ℝ) (x : X) :
    mixingSpeed S P γ x =
      sSup (Set.range fun γ' : {τ : ℝ // γ ≤ τ} ↦ ‖S.realOperator γ'.1 x - P x‖) := by rfl

/-- Individual `l`-th strong-damping rate term
`‖A‖^{-l} v_{N_l}((A P)^l x) + (N_l / ⌊γ⌋₊) ‖x‖` (with `A = t • L` and 0-indexed `l : ℕ`). -/
def dampRateTerm (S : ContractionSemigroup X) (P A : X →L[ℂ] X)
    (γ : ℝ) (x : X) (m l : ℕ) : ℝ :=
  ‖A‖ ^ (-(l : ℤ)) * mixingSpeed S P (m : ℝ) (((A * P) ^ l) x) +
    (m : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖

theorem dampRateTerm_def (S : ContractionSemigroup X) (P A : X →L[ℂ] X)
    (γ : ℝ) (x : X) (m l : ℕ) :
    dampRateTerm S P A γ x m l =
      ‖A‖ ^ (-(l : ℤ)) * mixingSpeed S P (m : ℝ) (((A * P) ^ l) x) +
        (m : ℝ) / (⌊γ⌋₊ : ℝ) * ‖x‖ := by rfl

/-- Extended-nonnegative-real strong-damping rate functional `v^sup_γ(x, A, N) ∈ [0, ∞]`. -/
def vSupDampENNReal (S : ContractionSemigroup X) (P A : X →L[ℂ] X)
    (γ : ℝ) (x : X) (N : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ l : ℕ, ENNReal.ofReal (dampRateTerm S P A γ x (N l) l)

theorem vSupDampENNReal_def (S : ContractionSemigroup X) (P A : X →L[ℂ] X)
    (γ : ℝ) (x : X) (N : ℕ → ℕ) :
    vSupDampENNReal S P A γ x N =
      ⨆ l : ℕ, ENNReal.ofReal (dampRateTerm S P A γ x (N l) l) := by rfl

/-- Real-valued strong-damping rate functional `v^sup_γ(x, A, N)` for bounded `N : ℕ → ℕ`. -/
def vSupDamp (S : ContractionSemigroup X) (P A : X →L[ℂ] X)
    (γ : ℝ) (x : X) (N : ℕ → ℕ) : ℝ :=
  sSup (Set.range fun l : ℕ ↦ dampRateTerm S P A γ x (N l) l)

theorem vSupDamp_def (S : ContractionSemigroup X) (P A : X →L[ℂ] X)
    (γ : ℝ) (x : X) (N : ℕ → ℕ) :
    vSupDamp S P A γ x N = sSup (Set.range fun l : ℕ ↦ dampRateTerm S P A γ x (N l) l) := by rfl

/-- Complex-linearity is preserved under non-negative time rescaling `t ↦ S (c * t)`. -/
theorem isComplexLinear_rescale {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (c : ℝ≥0) : (S.rescale c).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  rw [S.rescale_apply_apply, hS.map_smul, S.rescale_apply_apply]

/-- Complex-linearity is preserved under non-negative time rescaling of a contraction semigroup. -/
theorem isComplexLinear_contractionRescale {S : ContractionSemigroup X} (hS : S.IsComplexLinear)
    (c : ℝ≥0) : (S.rescale c).toStronglyContinuousSemigroup.IsComplexLinear := by
  rw [S.rescale_toStronglyContinuousSemigroup]
  exact isComplexLinear_rescale hS c

section Complete

variable [CompleteSpace X]

private theorem existsUnique_perturbedSemigroup (S : ContractionSemigroup X)
    (hS : S.IsComplexLinear) (L : X →L[ℂ] X) :
    ∃! T : StronglyContinuousSemigroup X,
      (∃ hT : T.IsComplexLinear,
        T.complexGenerator hT = S.complexGenerator hS + (L : X →ₗ[ℂ] X).toPMap ⊤) ∧
        T.HasGrowthBound ‖L‖ 1 := by
  have hb : S.toStronglyContinuousSemigroup.HasGrowthBound 0 1 := S.hasGrowthBound
  have hdom : (S.complexGenerator hS).domain ≤ ((L : X →ₗ[ℂ] X).toPMap ⊤).domain := le_top
  have hbound : ∀ (μ : ℝ) (hμ : 0 < μ) (x : X),
      ‖((L : X →ₗ[ℂ] X).toPMap ⊤)
        ⟨LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x,
          hdom (LinearPMap.resolvent_mem_domain
            (S.toStronglyContinuousSemigroup.mem_resolventSet_complexGenerator hS hb
              (by simpa using hμ)) x)⟩‖ ≤
          ‖L‖ / (μ - 0) * ‖x‖ := by
    intro μ hμ x
    change ‖L (LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x)‖ ≤ ‖L‖ / (μ - 0) * ‖x‖
    have hres : ‖LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ)‖ ≤ 1 / (μ - 0) := by
      simpa using S.toStronglyContinuousSemigroup.norm_resolvent_complexGenerator_le hS hb
        (lambda := (μ : ℂ)) (by simpa using hμ)
    calc ‖L (LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x)‖
        ≤ ‖L‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((LinearPMap.resolvent _ _).le_opNorm x) (norm_nonneg L)
      _ ≤ ‖L‖ * ((1 / (μ - 0)) * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hres (norm_nonneg x)) (norm_nonneg L)
      _ = ‖L‖ / (μ - 0) * ‖x‖ := by ring
  simpa only [zero_add, one_mul] using
    existsUnique_complexGenerator_eq_add_of_norm_compResolvent_le hS hb hdom (norm_nonneg L) hbound

/-- The strongly continuous semigroup generated by `K + L` with domain `D(K + L) = D(K)`, where `K`
is the complex generator of a complex-linear contraction semigroup `S` and `L : X →L[ℂ] X` is a
bounded perturbation. -/
def perturbedSemigroup (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) : StronglyContinuousSemigroup X :=
  (existsUnique_perturbedSemigroup S hS L).choose

/-- Complex-linearity of `perturbedSemigroup S hS L`. -/
theorem perturbedSemigroup_isComplexLinear (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) : (perturbedSemigroup S hS L).IsComplexLinear :=
  (existsUnique_perturbedSemigroup S hS L).choose_spec.1.1.choose

/-- The complex generator of `perturbedSemigroup S hS L` is `K + L` on domain `D(K)`. -/
theorem perturbedSemigroup_complexGenerator (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) :
    (perturbedSemigroup S hS L).complexGenerator (perturbedSemigroup_isComplexLinear S hS L) =
      S.complexGenerator hS + (L : X →ₗ[ℂ] X).toPMap ⊤ :=
  (existsUnique_perturbedSemigroup S hS L).choose_spec.1.1.choose_spec

/-- The perturbed semigroup `(exp(t (K + L)))_{t ≥ 0}` has growth bound `(‖L‖, 1)`. -/
theorem perturbedSemigroup_hasGrowthBound (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) : (perturbedSemigroup S hS L).HasGrowthBound ‖L‖ 1 :=
  (existsUnique_perturbedSemigroup S hS L).choose_spec.1.2

/-- Norm bound `‖exp(t (K + L))‖ ≤ exp(t ‖L‖)` for all `t ≥ 0`. -/
theorem norm_perturbedSemigroup_realOperator_le (S : ContractionSemigroup X)
    (hS : S.IsComplexLinear) (L : X →L[ℂ] X) {t : ℝ} (ht : 0 ≤ t) :
    ‖(perturbedSemigroup S hS L).realOperator t‖ ≤ Real.exp (t * ‖L‖) := by
  simpa [mul_comm] using (perturbedSemigroup_hasGrowthBound S hS L).bound t ht

/-- Uniqueness of `perturbedSemigroup S hS L` from its complex generator `K + L`. -/
theorem eq_perturbedSemigroup_of_complexGenerator_eq {S : ContractionSemigroup X}
    {hS : S.IsComplexLinear} {L : X →L[ℂ] X} {T : StronglyContinuousSemigroup X}
    (hT : T.IsComplexLinear)
    (hgen : T.complexGenerator hT = S.complexGenerator hS + (L : X →ₗ[ℂ] X).toPMap ⊤) :
    T = perturbedSemigroup S hS L := by
  apply StronglyContinuousSemigroup.eq_of_generator_eq
  rw [← T.complexGenerator_restrictScalars hT, hgen,
    ← (perturbedSemigroup S hS L).complexGenerator_restrictScalars
      (perturbedSemigroup_isComplexLinear S hS L),
    perturbedSemigroup_complexGenerator]

/-- Real generator identity `(perturbedSemigroup S hS L).generator = L +ᵥ S.generator` connecting
`perturbedSemigroup` directly to Duhamel's variation-of-parameters formula. -/
theorem perturbedSemigroup_generator_eq_vadd (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) :
    (perturbedSemigroup S hS L).generator =
      ((L.restrictScalars ℝ : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ S.generator := by
  rw [← (perturbedSemigroup S hS L).complexGenerator_restrictScalars
      (perturbedSemigroup_isComplexLinear S hS L),
    perturbedSemigroup_complexGenerator, LinearPMap.restrictScalars_add,
    S.complexGenerator_restrictScalars hS]
  have hdomR : S.generator.domain ≤
      (LinearPMap.restrictScalars ℝ ((L : X →ₗ[ℂ] X).toPMap ⊤)).domain := by
    intro y _
    exact (LinearPMap.mem_restrictScalars_domain ℝ _).mpr trivial
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · rw [LinearPMap.add_domain_eq_left hdomR, LinearPMap.vadd_domain]
  · simp [LinearPMap.add_apply, add_comm]

/-- The damped `C₀`-semigroup `(exp(t (γ K + L)))_{t ≥ 0}` for coupling strength `γ ≥ 0`. -/
def dampedSemigroup (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) (γ : ℝ≥0) : StronglyContinuousSemigroup X :=
  perturbedSemigroup (S.rescale γ) (isComplexLinear_contractionRescale hS γ) L

theorem dampedSemigroup_def (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) (γ : ℝ≥0) :
    dampedSemigroup S hS L γ =
      perturbedSemigroup (S.rescale γ) (isComplexLinear_contractionRescale hS γ) L := by rfl

/-- Complex-linearity of `dampedSemigroup S hS L γ`. -/
theorem dampedSemigroup_isComplexLinear (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) (γ : ℝ≥0) : (dampedSemigroup S hS L γ).IsComplexLinear :=
  perturbedSemigroup_isComplexLinear (S.rescale γ) (isComplexLinear_contractionRescale hS γ) L

/-- Complex-linear damped evolution operator `exp(t (γ K + L)) : X →L[ℂ] X` for `γ, t : ℝ`
(via `toNNReal`, agreeing with the semigroup for `0 ≤ γ` and `0 ≤ t`). -/
def dampedEvolution (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) (γ t : ℝ) : X →L[ℂ] X :=
  (dampedSemigroup S hS L γ.toNNReal).complexLinearOperator
    (dampedSemigroup_isComplexLinear S hS L γ.toNNReal) t.toNNReal

theorem dampedEvolution_def (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) (γ t : ℝ) :
    dampedEvolution S hS L γ t =
      (dampedSemigroup S hS L γ.toNNReal).complexLinearOperator
        (dampedSemigroup_isComplexLinear S hS L γ.toNNReal) t.toNNReal := by rfl

@[simp]
theorem dampedEvolution_apply_eq_realOperator (S : ContractionSemigroup X)
    (hS : S.IsComplexLinear) (L : X →L[ℂ] X) (γ t : ℝ) (x : X) :
    dampedEvolution S hS L γ t x = (dampedSemigroup S hS L γ.toNNReal).realOperator t x := by
  rw [dampedEvolution, StronglyContinuousSemigroup.complexLinearOperator_apply,
    StronglyContinuousSemigroup.realOperator_def]

/-- Norm bound `‖exp(t (γ K + L))‖ ≤ exp(t ‖L‖)` for `0 ≤ t`. -/
theorem norm_dampedEvolution_le (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖dampedEvolution S hS L γ t‖ ≤ Real.exp (t * ‖L‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  rw [dampedEvolution_apply_eq_realOperator S hS L γ t x]
  exact ((dampedSemigroup S hS L γ.toNNReal).realOperator t).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right
      (norm_perturbedSemigroup_realOperator_le (S.rescale γ.toNNReal)
        (isComplexLinear_contractionRescale hS γ.toNNReal) L ht)
      (norm_nonneg x))

end Complete

end SemigroupsAndDamping

end Papers.arxiv_2409_06469
