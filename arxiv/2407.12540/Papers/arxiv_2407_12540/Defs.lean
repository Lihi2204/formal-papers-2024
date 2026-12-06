module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Izzo, Eleonora Messina, Mario
   Pezzella, Antonia Vecchio, "Modified Patankar Linear Multistep methods for
   production-destruction systems", arXiv:2407.12540 (v1), https://arxiv.org/abs/2407.12540,
   DOI: https://doi.org/10.1007/s10915-025-02804-5. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Modified Patankar Linear Multistep Methods: Core Definitions and Benchmarks

Core mathematical objects for continuous production–destruction ODE systems, Modified Patankar
Linear Multistep (MPLM) time integrators, local truncation errors, concrete benchmark schemes
(MPE, Zhu et al., and Table 1 methods up to order 6), the recursive $\sigma$-embedding PWD tree,
and the five numerical test systems from Section 4.

## Main declarations

* **Continuous production–destruction systems**:
  `Papers.arxiv_2407_12540.ProdDestruction`, `Papers.arxiv_2407_12540.ProdDestruction.prodVec`,
  `Papers.arxiv_2407_12540.ProdDestruction.destVec`,
  `Papers.arxiv_2407_12540.ProdDestruction.rhsVec`,
  `Papers.arxiv_2407_12540.ProdDestruction.prodMatrix`,
  `Papers.arxiv_2407_12540.ProdDestruction.destMatrix`,
  `Papers.arxiv_2407_12540.ProdDestruction.prodMatrix_sub_destMatrix_mulVec_ones`,
  `Papers.arxiv_2407_12540.IsNonnegPDS`, `Papers.arxiv_2407_12540.IsFullyConservative`,
  `Papers.arxiv_2407_12540.ProdDestruction.IsODETrajectory`,
  `Papers.arxiv_2407_12540.IsPositivePDS`,
  `Papers.arxiv_2407_12540.ProdDestruction.sum_rhsVec_eq_zero_of_pos`,
  `Papers.arxiv_2407_12540.continuous_mass_conservation`,
  `Papers.arxiv_2407_12540.continuous_mass_conservation_of_isPositivePDS`,
  `Papers.arxiv_2407_12540.omegaZero`, `Papers.arxiv_2407_12540.compactOmega`.
* **MPLM schemes and truncation defects**:
  `Papers.arxiv_2407_12540.MPLMMethod`, `Papers.arxiv_2407_12540.NonnegCoeffs`,
  `Papers.arxiv_2407_12540.MPLMMethod.LMPreConsistent`,
  `Papers.arxiv_2407_12540.MPLMMethod.toLinearMultistep`,
  `Papers.arxiv_2407_12540.stepCoeffMatrix`, `Papers.arxiv_2407_12540.MPLMMethod.stepMatrix`,
  `Papers.arxiv_2407_12540.MPLMMethod.mplmStep`,
  `Papers.arxiv_2407_12540.MPLMMethod.mplmIterate`,
  `Papers.arxiv_2407_12540.MPLMMethod.localTruncationError`,
  `Papers.arxiv_2407_12540.MPLMMethod.deltaLM`.
* **Concrete schemes and recursive $\sigma$-embedding**:
  `Papers.arxiv_2407_12540.mpeMethod`, `Papers.arxiv_2407_12540.zhu22Printed`,
  `Papers.arxiv_2407_12540.zhu22Repaired`, `Papers.arxiv_2407_12540.zhu33Method`,
  `Papers.arxiv_2407_12540.mplm22`, `Papers.arxiv_2407_12540.mplm43`,
  `Papers.arxiv_2407_12540.mplm54`, `Papers.arxiv_2407_12540.mplm75`,
  `Papers.arxiv_2407_12540.mplm106`,
  `Papers.arxiv_2407_12540.PWDTree`, `Papers.arxiv_2407_12540.PWDTree.HasOrder`,
  `Papers.arxiv_2407_12540.sliceHistory`, `Papers.arxiv_2407_12540.sigmaEmbedding`.
* **Section 4 benchmark models and spatial diffusion semi-discretization**:
  `Papers.arxiv_2407_12540.test1PDS`, `Papers.arxiv_2407_12540.test1Init`,
  `Papers.arxiv_2407_12540.test2PDS`, `Papers.arxiv_2407_12540.test2Init`,
  `Papers.arxiv_2407_12540.brusselatorPDS`, `Papers.arxiv_2407_12540.brusselatorInit`,
  `Papers.arxiv_2407_12540.SaceirqdParams`, `Papers.arxiv_2407_12540.saceirqdPDS`,
  `Papers.arxiv_2407_12540.saceirqdInit`, `Papers.arxiv_2407_12540.DiffusionGrid`,
  `Papers.arxiv_2407_12540.diffusionPDS`, `Papers.arxiv_2407_12540.diffusionMatrix`.

## Source correspondence

* `Izzo_Messina_Pezzella_Vecchio.tex`:
  - Section 1:
    `ProdDestruction`, `prodVec`, `destVec`, `rhsVec`, `prodMatrix`, `destMatrix`,
    `prodMatrix_sub_destMatrix_mulVec_ones`, `IsNonnegPDS`, `IsFullyConservative`,
    `IsODETrajectory`, `IsPositivePDS`, `sum_rhsVec_eq_zero_of_pos`,
    `continuous_mass_conservation`, `continuous_mass_conservation_of_isPositivePDS`.
  - Section 2 (pre-consistency relation, Zhu et al. coefficients):
    `MPLMMethod`, `NonnegCoeffs`, `LMPreConsistent`, `toLinearMultistep`, `stepCoeffMatrix`,
    `stepMatrix`, `mplmStep`, `mplmIterate`, `zhu22Printed`, `zhu22Repaired`, `zhu33Method`.
  - Section 3:
    `omegaZero`, `compactOmega`, `localTruncationError`, `deltaLM`, `mpeMethod`, `mplm22`,
    `mplm43`, `mplm54`, `mplm75`, `mplm106`, `PWDTree`, `PWDTree.HasOrder`, `sliceHistory`,
    `sigmaEmbedding`.
  - Section 4:
    `test1PDS`, `test1Init`, `test2PDS`, `test2Init`, `brusselatorPDS`, `brusselatorInit`,
    `SaceirqdParams`, `saceirqdPDS`, `saceirqdInit`, `DiffusionGrid`, `diffusionPDS`,
    `diffusionMatrix`.

## Formalization Notes

* At line 208 of `Izzo_Messina_Pezzella_Vecchio.tex`, the printed 3-step order-2 method of
  Zhu et al. gives $\bm{\beta} = (0, 3/2, 0)^{\mathsf{T}}$, which fails the second-order
  pre-consistency relation ($q = 2$ residual equals $-3 \ne 0$). We record the literal printed
  coefficients as `zhu22Printed` and the order-2 SSP coefficients
  $\bm{\beta} = (3/2, 0, 0)^{\mathsf{T}}$ as `zhu22Repaired`.
* At line 1166, the diagonal coefficient prints
  $-(\mathfrak{D}(x_{j+1/2}) - \mathfrak{D}(x_{j-1/2}))$ instead of
  $-(\mathfrak{D}(x_{j+1/2}) + \mathfrak{D}(x_{j-1/2}))$ as written in the Section 4.5 matrix ODE
  system (lines 1201–1203); `diffusionMatrix` follows lines 1201–1203.
* In the Section 4.5 PDS matrix (lines 1225–1230), 1-based state symbols $y_1, \dots, y_{N_x}$
  appear on $(N_x + 1) \times (N_x + 1)$ matrices for cell averages $v_0, \dots, v_{N_x}$;
  `diffusionPDS` uses consistent 0-based `Fin (g.nx + 1)` indexing.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_12540

/-! ### 1. Continuous Production–Destruction Systems -/

section ContinuousPDS

/-- An $N$-component production–destruction system specified by production rates $p_{ij}(y)$ and
destruction rates $d_{ij}(y)$. -/
@[ext] structure ProdDestruction (N : ℕ) where
  /-- Pairwise production rate $p_{ij}(y)$ into component $i$ from component $j$. -/
  prod : (Fin N → ℝ) → Fin N → Fin N → ℝ
  /-- Pairwise destruction rate $d_{ij}(y)$ out of component $i$ to component $j$. -/
  dest : (Fin N → ℝ) → Fin N → Fin N → ℝ

namespace ProdDestruction

variable {N : ℕ}

/-- Total production rate $P_i(y) = \sum_{j=1}^N p_{ij}(y)$ of component $i$. -/
@[expose] def prodVec (pds : ProdDestruction N) (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, pds.prod y i j

/-- Definitional unfolding of `prodVec`. -/
lemma prodVec_def (pds : ProdDestruction N) (y : Fin N → ℝ) :
    pds.prodVec y = fun i ↦ ∑ j : Fin N, pds.prod y i j := rfl

/-- Evaluation of `prodVec` at component `i`. -/
@[simp, grind =] lemma prodVec_apply (pds : ProdDestruction N) (y : Fin N → ℝ) (i : Fin N) :
    pds.prodVec y i = ∑ j : Fin N, pds.prod y i j := rfl

/-- Total destruction rate $D_i(y) = \sum_{j=1}^N d_{ij}(y)$ of component $i$. -/
@[expose] def destVec (pds : ProdDestruction N) (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, pds.dest y i j

/-- Definitional unfolding of `destVec`. -/
lemma destVec_def (pds : ProdDestruction N) (y : Fin N → ℝ) :
    pds.destVec y = fun i ↦ ∑ j : Fin N, pds.dest y i j := rfl

/-- Evaluation of `destVec` at component `i`. -/
@[simp, grind =] lemma destVec_apply (pds : ProdDestruction N) (y : Fin N → ℝ) (i : Fin N) :
    pds.destVec y i = ∑ j : Fin N, pds.dest y i j := rfl

/-- Right-hand side vector $P_i(y) - D_i(y)$ of the production–destruction ODE. -/
@[expose] def rhsVec (pds : ProdDestruction N) (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  pds.prodVec y i - pds.destVec y i

/-- Definitional unfolding of `rhsVec`. -/
lemma rhsVec_def (pds : ProdDestruction N) (y : Fin N → ℝ) :
    pds.rhsVec y = fun i ↦ pds.prodVec y i - pds.destVec y i := rfl

/-- Evaluation of `rhsVec` at component `i` in terms of `prodVec` and `destVec`. -/
lemma rhsVec_eq_sub (pds : ProdDestruction N) (y : Fin N → ℝ) (i : Fin N) :
    pds.rhsVec y i = pds.prodVec y i - pds.destVec y i := rfl

/-- Evaluation of `rhsVec` at component `i` in simp-normal form. -/
@[simp, grind =] lemma rhsVec_apply (pds : ProdDestruction N) (y : Fin N → ℝ) (i : Fin N) :
    pds.rhsVec y i = (∑ j : Fin N, pds.prod y i j) - ∑ j : Fin N, pds.dest y i j := rfl

/-- The $N \times N$ production matrix $P(y) = (p_{ij}(y))$. -/
@[expose] def prodMatrix (pds : ProdDestruction N) (y : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (pds.prod y)

/-- Definitional unfolding of `prodMatrix`. -/
lemma prodMatrix_def (pds : ProdDestruction N) (y : Fin N → ℝ) :
    pds.prodMatrix y = Matrix.of (pds.prod y) := rfl

/-- Entrywise evaluation of `prodMatrix`. -/
@[simp, grind =] lemma prodMatrix_apply (pds : ProdDestruction N) (y : Fin N → ℝ)
    (i j : Fin N) : pds.prodMatrix y i j = pds.prod y i j := rfl

/-- The $N \times N$ destruction matrix $D(y) = (d_{ij}(y))$. -/
@[expose] def destMatrix (pds : ProdDestruction N) (y : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (pds.dest y)

/-- Definitional unfolding of `destMatrix`. -/
lemma destMatrix_def (pds : ProdDestruction N) (y : Fin N → ℝ) :
    pds.destMatrix y = Matrix.of (pds.dest y) := rfl

/-- Entrywise evaluation of `destMatrix`. -/
@[simp, grind =] lemma destMatrix_apply (pds : ProdDestruction N) (y : Fin N → ℝ)
    (i j : Fin N) : pds.destMatrix y i j = pds.dest y i j := rfl

/-- Matrix-vector equivalence
$(P(y) - D(y)) \bm{e} = P(y)\bm{e} - D(y)\bm{e} = \mathrm{rhsVec}(y)$. -/
theorem prodMatrix_sub_destMatrix_mulVec_ones (pds : ProdDestruction N) (y : Fin N → ℝ) :
    (pds.prodMatrix y - pds.destMatrix y) *ᵥ (fun _ ↦ 1) = pds.rhsVec y := by
  rw [pds.rhsVec_def]
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]

end ProdDestruction

/-- A production–destruction system has non-negative production and destruction rates on the
non-negative orthant. -/
class IsNonnegPDS {N : ℕ} (pds : ProdDestruction N) : Prop where
  /-- Production and destruction entries are non-negative when all state components are $\ge 0$. -/
  nonneg : ∀ y : Fin N → ℝ, (∀ l, 0 ≤ y l) →
    ∀ i j : Fin N, 0 ≤ pds.prod y i j ∧ 0 ≤ pds.dest y i j

/-- A production–destruction system is fully conservative if on positive states
$p_{ij}(z) = d_{ji}(z)$ and all diagonal rates vanish ($p_{ii}(z) = d_{ii}(z) = 0$). -/
class IsFullyConservative {N : ℕ} (pds : ProdDestruction N) : Prop where
  /-- Skew-symmetry of production/destruction transfers and vanishing diagonal rates on positive
  states. -/
  conservative : ∀ z : Fin N → ℝ, (∀ l, 0 < z l) →
    ∀ i j : Fin N, pds.prod z i j = pds.dest z j i ∧ pds.prod z i i = 0 ∧ pds.dest z i i = 0

/-- A trajectory $y : \mathbb{R} \to \mathbb{R}^N$ solves the production–destruction IVP on $s$
with initial value $y_0$ if $y(0) = y_0$ and $y$ has derivative `pds.rhsVec (y t)` within $s$ at
every $t \in s$. -/
@[expose] def ProdDestruction.IsODETrajectory {N : ℕ} (pds : ProdDestruction N)
    (y : ℝ → Fin N → ℝ) (y₀ : Fin N → ℝ) (s : Set ℝ) : Prop :=
  y 0 = y₀ ∧ ∀ t ∈ s, HasDerivWithinAt y (pds.rhsVec (y t)) s t

/-- Definitional equality unfolding `IsODETrajectory`. -/
lemma isODETrajectory_def {N : ℕ} (pds : ProdDestruction N) (y : ℝ → Fin N → ℝ)
    (y₀ : Fin N → ℝ) (s : Set ℝ) :
    pds.IsODETrajectory y y₀ s =
      (y 0 = y₀ ∧ ∀ t ∈ s, HasDerivWithinAt y (pds.rhsVec (y t)) s t) := rfl

/-- Characterization of `IsODETrajectory` via initial value and within-set derivative. -/
@[simp, grind =] lemma isODETrajectory_iff {N : ℕ} {pds : ProdDestruction N}
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ} {s : Set ℝ} :
    pds.IsODETrajectory y y₀ s ↔
      y 0 = y₀ ∧ ∀ t ∈ s, HasDerivWithinAt y (pds.rhsVec (y t)) s t := Iff.rfl

/-- A production–destruction system is positive if every trajectory on $[0, T]$ starting from a
strictly positive initial state remains strictly positive on $[0, T]$. -/
class IsPositivePDS {N : ℕ} (pds : ProdDestruction N) : Prop where
  /-- Componentwise positivity of initial data propagates along every trajectory on $[0, T]$. -/
  pos_of_pos : ∀ {T : ℝ}, 0 ≤ T → ∀ {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ},
    pds.IsODETrajectory y y₀ (Set.Icc 0 T) → (∀ i, 0 < y₀ i) →
      ∀ t ∈ Set.Icc 0 T, ∀ i, 0 < y t i

/-- For a fully conservative system, the sum of all right-hand side components vanishes on every
strictly positive vector. -/
lemma ProdDestruction.sum_rhsVec_eq_zero_of_pos {N : ℕ} (pds : ProdDestruction N)
    [IsFullyConservative pds] {z : Fin N → ℝ} (hz : ∀ i, 0 < z i) :
    ∑ i : Fin N, pds.rhsVec z i = 0 := by
  simp only [rhsVec_apply, Finset.sum_sub_distrib]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, pds.prod z i j =
      ∑ i : Fin N, ∑ j : Fin N, pds.dest z i j := by
    calc ∑ i : Fin N, ∑ j : Fin N, pds.prod z i j
        = ∑ i : Fin N, ∑ j : Fin N, pds.dest z j i :=
          Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ (IsFullyConservative.conservative z hz i j).1
      _ = ∑ j : Fin N, ∑ i : Fin N, pds.dest z j i := Finset.sum_comm
  rw [hswap, sub_self]

/-- Continuous mass conservation: along any strictly positive trajectory $y$ on $[0, T]$
($T \ge 0$) of a fully conservative PDS, the total mass $\sum_i y_i(t)$ equals $\sum_i y_i^0$. -/
theorem continuous_mass_conservation {N : ℕ} (pds : ProdDestruction N)
    [IsFullyConservative pds] {T : ℝ} (hT : 0 ≤ T) {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T))
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 < y t i) :
    ∀ t ∈ Set.Icc 0 T, ∑ i : Fin N, y t i = ∑ i : Fin N, y₀ i := by
  have hy' := isODETrajectory_iff.mp hy
  let S : ℝ → ℝ := fun t ↦ ∑ i : Fin N, y t i
  have hS : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt S 0 (Set.Icc 0 T) t := by
    intro t ht
    have hcomp : ∀ i ∈ Finset.univ,
        HasDerivWithinAt (fun u ↦ y u i) (pds.rhsVec (y t) i) (Set.Icc 0 T) t :=
      fun i _ ↦ hasDerivWithinAt_pi.mp (hy'.2 t ht) i
    have hsum := HasDerivWithinAt.fun_sum hcomp
    rwa [pds.sum_rhsVec_eq_zero_of_pos (hpos t ht)] at hsum
  intro t ht
  have hle : ‖S t - S 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hS
      (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  simpa [S, hy'.1] using hle

/-- Corollary of continuous mass conservation assuming `[IsPositivePDS pds]` and strictly positive
initial data $y_0 > 0$. -/
theorem continuous_mass_conservation_of_isPositivePDS {N : ℕ} (pds : ProdDestruction N)
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 ≤ T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i, 0 < y₀ i) :
    ∀ t ∈ Set.Icc 0 T, ∑ i : Fin N, y t i = ∑ i : Fin N, y₀ i :=
  continuous_mass_conservation pds hT hy (IsPositivePDS.pos_of_pos hT hy hy₀)

/-- Invariant non-negative box $\Omega_0 = \{z \in \mathbb{R}^N : 0 \le z_i \le \sum_j y_j^0\}$. -/
@[expose] def omegaZero {N : ℕ} (y₀ : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {z | ∀ i, 0 ≤ z i ∧ z i ≤ ∑ j, y₀ j}

/-- Definitional unfolding of `omegaZero`. -/
lemma omegaZero_def {N : ℕ} (y₀ : Fin N → ℝ) :
    omegaZero y₀ = {z | ∀ i, 0 ≤ z i ∧ z i ≤ ∑ j, y₀ j} := rfl

/-- Membership characterization for `omegaZero`. -/
@[simp, grind =] lemma mem_omegaZero_iff {N : ℕ} (y₀ z : Fin N → ℝ) :
    z ∈ omegaZero y₀ ↔ ∀ i, 0 ≤ z i ∧ z i ≤ ∑ j, y₀ j := Iff.rfl

/-- Compact invariant box $\Omega = \{z \in \mathbb{R}^N : \mu \le z_i \le \eta\}$. -/
@[expose] def compactOmega (N : ℕ) (μ η : ℝ) : Set (Fin N → ℝ) :=
  {z | ∀ i, μ ≤ z i ∧ z i ≤ η}

/-- Definitional unfolding of `compactOmega`. -/
lemma compactOmega_def (N : ℕ) (μ η : ℝ) :
    compactOmega N μ η = {z | ∀ i, μ ≤ z i ∧ z i ≤ η} := rfl

/-- Membership characterization for `compactOmega`. -/
@[simp, grind =] lemma mem_compactOmega_iff (N : ℕ) (μ η : ℝ) (z : Fin N → ℝ) :
    z ∈ compactOmega N μ η ↔ ∀ i, μ ≤ z i ∧ z i ≤ η := Iff.rfl

end ContinuousPDS

/-! ### 2. MPLM Schemes and Truncation Errors -/

section MPLMSchemes

/-- Coefficients $(\alpha_1, \dots, \alpha_k)$ and $(\beta_1, \dots, \beta_k)$ of an explicit
$k$-step linear multistep method in backward-offset form. -/
@[ext] structure MPLMMethod (k : ℕ) where
  /-- State weights $(\alpha_1, \dots, \alpha_k)$ indexed on `Fin k` ($0 \mapsto r=1$). -/
  alpha : Fin k → ℝ
  /-- Rate weights $(\beta_1, \dots, \beta_k)$ indexed on `Fin k` ($0 \mapsto r=1$). -/
  beta : Fin k → ℝ

/-- Non-negativity of all coefficients $\alpha_r \ge 0$ and $\beta_r \ge 0$ of an `MPLMMethod`. -/
class NonnegCoeffs {k : ℕ} (M : MPLMMethod k) : Prop where
  /-- Non-negativity of all state weights $\alpha_r$. -/
  alpha_nonneg : ∀ r : Fin k, 0 ≤ M.alpha r
  /-- Non-negativity of all rate weights $\beta_r$. -/
  beta_nonneg : ∀ r : Fin k, 0 ≤ M.beta r

namespace MPLMMethod

variable {k N : ℕ}

/-- Algebraic pre-consistency and order-$p$ conditions:
$\sum_{r=1}^k \alpha_r = 1$ and $\sum_{r=1}^k (r^q \alpha_r - q r^{q-1} \beta_r) = 0$ for
$1 \le q \le p$. -/
@[expose] def LMPreConsistent (M : MPLMMethod k) (p : ℕ) : Prop :=
  (∑ r : Fin k, M.alpha r = 1) ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ p →
      ∑ r : Fin k,
        (((r : ℝ) + 1) ^ q * M.alpha r - (q : ℝ) * ((r : ℝ) + 1) ^ (q - 1) * M.beta r) = 0

/-- Definitional equality unfolding `LMPreConsistent`. -/
lemma lmPreConsistent_def (M : MPLMMethod k) (p : ℕ) :
    M.LMPreConsistent p =
      ((∑ r : Fin k, M.alpha r = 1) ∧
        ∀ q : ℕ, 1 ≤ q → q ≤ p →
          ∑ r : Fin k,
            (((r : ℝ) + 1) ^ q * M.alpha r -
              (q : ℝ) * ((r : ℝ) + 1) ^ (q - 1) * M.beta r) = 0) := rfl

/-- Characterization of `LMPreConsistent`. -/
@[simp, grind =] lemma lmPreConsistent_iff (M : MPLMMethod k) (p : ℕ) :
    M.LMPreConsistent p ↔
      (∑ r : Fin k, M.alpha r = 1) ∧
        ∀ q : ℕ, 1 ≤ q → q ≤ p →
          ∑ r : Fin k,
            (((r : ℝ) + 1) ^ q * M.alpha r -
              (q : ℝ) * ((r : ℝ) + 1) ^ (q - 1) * M.beta r) = 0 := Iff.rfl

/-- Embed an explicit backward-indexed `MPLMMethod k` into a normalized explicit
`LinearMultistep k` by reversing indices: $\alpha^{\mathrm{LM}}_j = -\alpha_{k-j}$ ($j < k$),
$\alpha^{\mathrm{LM}}_k = 1$, $\beta^{\mathrm{LM}}_j = \beta_{k-j}$ ($j < k$),
$\beta^{\mathrm{LM}}_k = 0$. -/
@[expose] def toLinearMultistep (M : MPLMMethod k) : LinearMultistep k where
  alpha j := if h : (j : ℕ) < k then -M.alpha ⟨k - 1 - j, by omega⟩ else 1
  beta j := if h : (j : ℕ) < k then M.beta ⟨k - 1 - j, by omega⟩ else 0

/-- Definitional unfolding of `toLinearMultistep`. -/
lemma toLinearMultistep_def (M : MPLMMethod k) :
    M.toLinearMultistep =
      ⟨fun j ↦ if h : (j : ℕ) < k then -M.alpha ⟨k - 1 - j, by omega⟩ else 1,
       fun j ↦ if h : (j : ℕ) < k then M.beta ⟨k - 1 - j, by omega⟩ else 0⟩ := rfl

/-- Evaluation of `toLinearMultistep.alpha`. -/
@[simp, grind =] lemma toLinearMultistep_alpha (M : MPLMMethod k) (j : Fin (k + 1)) :
    M.toLinearMultistep.alpha j =
      if h : (j : ℕ) < k then -M.alpha ⟨k - 1 - j, by omega⟩ else 1 := rfl

/-- Evaluation of `toLinearMultistep.beta`. -/
@[simp, grind =] lemma toLinearMultistep_beta (M : MPLMMethod k) (j : Fin (k + 1)) :
    M.toLinearMultistep.beta j =
      if h : (j : ℕ) < k then M.beta ⟨k - 1 - j, by omega⟩ else 0 := rfl

end MPLMMethod

/-- Modified Patankar coefficient matrix
$M(z, \sigma) = (P(z) - \mathrm{diag}(D(z)\bm{e})) \mathrm{diag}(\sigma^{-1})$. -/
@[expose] noncomputable def stepCoeffMatrix {N : ℕ} (pds : ProdDestruction N) (σ : Fin N → ℝ)
    (z : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (pds.prodMatrix z - Matrix.diagonal (pds.destVec z)) * Matrix.diagonal (fun i ↦ (σ i)⁻¹)

/-- Definitional unfolding of `stepCoeffMatrix`. -/
lemma stepCoeffMatrix_def {N : ℕ} (pds : ProdDestruction N) (σ z : Fin N → ℝ) :
    stepCoeffMatrix pds σ z =
      (pds.prodMatrix z - Matrix.diagonal (pds.destVec z)) *
        Matrix.diagonal (fun i ↦ (σ i)⁻¹) := rfl

/-- Entrywise evaluation of `stepCoeffMatrix`. -/
@[simp, grind =] lemma stepCoeffMatrix_apply {N : ℕ} (pds : ProdDestruction N)
    (σ z : Fin N → ℝ) (i j : Fin N) :
    stepCoeffMatrix pds σ z i j =
      (pds.prod z i j - if i = j then ∑ l : Fin N, pds.dest z i l else 0) * (σ j)⁻¹ := by
  rw [stepCoeffMatrix_def, Matrix.mul_diagonal, Matrix.sub_apply,
    ProdDestruction.prodMatrix_apply, Matrix.diagonal_apply, ProdDestruction.destVec_apply]

namespace MPLMMethod

variable {k N : ℕ}

/-- Linearly implicit MPLM step matrix
$M = I - h \sum_{r=1}^k \beta_r M(\bm{x}^r, \sigma)$. -/
@[expose] noncomputable def stepMatrix (M : MPLMMethod k) (pds : ProdDestruction N) (h : ℝ)
    (σ : Fin N → ℝ) (x : Fin k → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - h • ∑ r : Fin k, M.beta r • stepCoeffMatrix pds σ (x r)

/-- Definitional unfolding of `stepMatrix`. -/
lemma stepMatrix_def (M : MPLMMethod k) (pds : ProdDestruction N) (h : ℝ)
    (σ : Fin N → ℝ) (x : Fin k → Fin N → ℝ) :
    M.stepMatrix pds h σ x =
      1 - h • ∑ r : Fin k, M.beta r • stepCoeffMatrix pds σ (x r) := rfl

/-- Entrywise evaluation of `stepMatrix`. -/
@[simp, grind =] lemma stepMatrix_apply (M : MPLMMethod k) (pds : ProdDestruction N)
    (h : ℝ) (σ : Fin N → ℝ) (x : Fin k → Fin N → ℝ) (i j : Fin N) :
    M.stepMatrix pds h σ x i j =
      (if i = j then (1 : ℝ) else 0) - h * ∑ r : Fin k, M.beta r *
        ((pds.prod (x r) i j - if i = j then ∑ l : Fin N, pds.dest (x r) i l else 0) *
          (σ j)⁻¹) := by
  simp [stepMatrix_def, Matrix.one_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Single step of the MPLM scheme:
$\bm{y}^n = (I - h \sum_r \beta_r M(\bm{x}^r, \sigma))^{-1} \sum_r \alpha_r \bm{x}^r$. -/
@[expose] noncomputable def mplmStep (M : MPLMMethod k) (pds : ProdDestruction N) (h : ℝ)
    (σ : Fin N → ℝ) (x : Fin k → Fin N → ℝ) : Fin N → ℝ :=
  (M.stepMatrix pds h σ x)⁻¹ *ᵥ (∑ r : Fin k, M.alpha r • x r)

/-- Definitional unfolding of `mplmStep`. -/
lemma mplmStep_def (M : MPLMMethod k) (pds : ProdDestruction N) (h : ℝ)
    (σ : Fin N → ℝ) (x : Fin k → Fin N → ℝ) :
    M.mplmStep pds h σ x =
      (M.stepMatrix pds h σ x)⁻¹ *ᵥ (∑ r : Fin k, M.alpha r • x r) := rfl

/-- Coordinate evaluation of `mplmStep`. -/
@[simp, grind =] lemma mplmStep_apply (M : MPLMMethod k) (pds : ProdDestruction N)
    (h : ℝ) (σ : Fin N → ℝ) (x : Fin k → Fin N → ℝ) (i : Fin N) :
    M.mplmStep pds h σ x i =
      ((M.stepMatrix pds h σ x)⁻¹ *ᵥ (∑ r : Fin k, M.alpha r • x r)) i := rfl

/-- Recursive numerical trajectory generated by an MPLM scheme from $k$ starting vectors
`y_init 0, …, y_init (k - 1)` and step-dependent PWD maps `σ n`. -/
@[expose] noncomputable def mplmIterate (M : MPLMMethod k) (pds : ProdDestruction N) (h : ℝ)
    (σ : ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ) (y_init : Fin k → Fin N → ℝ) :
    ℕ → Fin N → ℝ
  | n =>
    if hn : n < k then y_init ⟨n, hn⟩
    else
      let prev : Fin k → Fin N → ℝ :=
        fun r ↦ M.mplmIterate pds h σ y_init (n - 1 - (r : ℕ))
      M.mplmStep pds h (σ n prev) prev
termination_by n => n
decreasing_by
  have hr := r.isLt
  omega

/-- Definitional unfolding of `mplmIterate`. -/
lemma mplmIterate_def (M : MPLMMethod k) (pds : ProdDestruction N) (h : ℝ)
    (σ : ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ) (y_init : Fin k → Fin N → ℝ) (n : ℕ) :
    M.mplmIterate pds h σ y_init n =
      if hn : n < k then y_init ⟨n, hn⟩
      else
        let prev : Fin k → Fin N → ℝ :=
          fun r ↦ M.mplmIterate pds h σ y_init (n - 1 - (r : ℕ))
        M.mplmStep pds h (σ n prev) prev := by
  rw [mplmIterate]

/-- Evaluation of `mplmIterate` on initial indices $n < k$. -/
@[simp, grind =] lemma mplmIterate_lt (M : MPLMMethod k) (pds : ProdDestruction N) (h : ℝ)
    (σ : ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ) (y_init : Fin k → Fin N → ℝ)
    {n : ℕ} (hn : n < k) :
    M.mplmIterate pds h σ y_init n = y_init ⟨n, hn⟩ := by
  rw [mplmIterate_def, dite_eq_left hn]

/-- Evaluation of `mplmIterate` at step indices $n \ge k$. -/
@[simp, grind =] lemma mplmIterate_ge (M : MPLMMethod k) (pds : ProdDestruction N) (h : ℝ)
    (σ : ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ) (y_init : Fin k → Fin N → ℝ)
    {n : ℕ} (hn : k ≤ n) :
    M.mplmIterate pds h σ y_init n =
      M.mplmStep pds h
        (σ n (fun r : Fin k ↦ M.mplmIterate pds h σ y_init (n - 1 - (r : ℕ))))
        (fun r : Fin k ↦ M.mplmIterate pds h σ y_init (n - 1 - (r : ℕ))) := by
  rw [mplmIterate_def, dite_eq_right (Nat.not_lt.mpr hn)]

/-- Local truncation error $\delta_i(h; t_n)$ of the MPLM scheme along a trajectory $y$. -/
@[expose] noncomputable def localTruncationError (M : MPLMMethod k) (pds : ProdDestruction N)
    (σ : (Fin k → Fin N → ℝ) → Fin N → ℝ) (y : ℝ → Fin N → ℝ) (h : ℝ) (n : ℕ)
    (i : Fin N) : ℝ :=
  let t : ℝ := (n : ℝ) * h
  let past : Fin k → Fin N → ℝ := fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)
  y t i - (∑ r : Fin k, M.alpha r * past r i) -
    h * ∑ r : Fin k, M.beta r * ∑ j : Fin N,
      (pds.prod (past r) i j * (y t j / σ past j) -
        pds.dest (past r) i j * (y t i / σ past i))

/-- Definitional unfolding of `localTruncationError`. -/
lemma localTruncationError_def (M : MPLMMethod k) (pds : ProdDestruction N)
    (σ : (Fin k → Fin N → ℝ) → Fin N → ℝ) (y : ℝ → Fin N → ℝ) (h : ℝ) (n : ℕ) :
    M.localTruncationError pds σ y h n = fun i ↦
      let t : ℝ := (n : ℝ) * h
      let past : Fin k → Fin N → ℝ := fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)
      y t i - (∑ r : Fin k, M.alpha r * past r i) -
        h * ∑ r : Fin k, M.beta r * ∑ j : Fin N,
          (pds.prod (past r) i j * (y t j / σ past j) -
            pds.dest (past r) i j * (y t i / σ past i)) := rfl

/-- Evaluation of `localTruncationError` at component `i`. -/
@[simp, grind =] lemma localTruncationError_apply (M : MPLMMethod k) (pds : ProdDestruction N)
    (σ : (Fin k → Fin N → ℝ) → Fin N → ℝ) (y : ℝ → Fin N → ℝ) (h : ℝ) (n : ℕ)
    (i : Fin N) :
    M.localTruncationError pds σ y h n i =
      y ((n : ℝ) * h) i -
        (∑ r : Fin k, M.alpha r * y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) i) -
        h * ∑ r : Fin k, M.beta r * ∑ j : Fin N,
          (pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
            (y ((n : ℝ) * h) j /
              σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) j) -
          pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
            (y ((n : ℝ) * h) i /
              σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) i)) := rfl

/-- Local truncation error $\delta_i^{\mathrm{LM}}(h; t_n)$ of the underlying explicit linear
multistep method. -/
@[expose] def deltaLM (M : MPLMMethod k) (pds : ProdDestruction N) (y : ℝ → Fin N → ℝ) (h : ℝ)
    (n : ℕ) (i : Fin N) : ℝ :=
  y ((n : ℝ) * h) i -
    (∑ r : Fin k, M.alpha r * y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) i) -
    h * ∑ r : Fin k, M.beta r * pds.rhsVec (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i

/-- Definitional unfolding of `deltaLM`. -/
lemma deltaLM_def (M : MPLMMethod k) (pds : ProdDestruction N) (y : ℝ → Fin N → ℝ)
    (h : ℝ) (n : ℕ) :
    M.deltaLM pds y h n = fun i ↦
      y ((n : ℝ) * h) i -
        (∑ r : Fin k, M.alpha r * y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) i) -
        h * ∑ r : Fin k, M.beta r * pds.rhsVec (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i := rfl

/-- Evaluation of `deltaLM` in terms of `rhsVec`. -/
lemma deltaLM_eq_rhsVec (M : MPLMMethod k) (pds : ProdDestruction N) (y : ℝ → Fin N → ℝ)
    (h : ℝ) (n : ℕ) (i : Fin N) :
    M.deltaLM pds y h n i =
      y ((n : ℝ) * h) i -
        (∑ r : Fin k, M.alpha r * y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) i) -
        h * ∑ r : Fin k, M.beta r *
          pds.rhsVec (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i := rfl

/-- Evaluation of `deltaLM` at component `i` in simp-normal form. -/
@[simp, grind =] lemma deltaLM_apply (M : MPLMMethod k) (pds : ProdDestruction N)
    (y : ℝ → Fin N → ℝ) (h : ℝ) (n : ℕ) (i : Fin N) :
    M.deltaLM pds y h n i =
      y ((n : ℝ) * h) i -
        (∑ r : Fin k, M.alpha r * y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) i) -
        h * ∑ r : Fin k, M.beta r *
          ((∑ j : Fin N, pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j) -
            ∑ j : Fin N, pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j) := rfl

end MPLMMethod

end MPLMSchemes

/-! ### 3. Concrete Methods and Recursive $\sigma$-Embedding -/

section ConcreteMethodsAndTree

/-- Modified Patankar Euler (MPE) coefficients: $k = 1$, $\alpha_1 = \beta_1 = 1$. -/
@[expose] def mpeMethod : MPLMMethod 1 := ⟨![1], ![1]⟩

/-- Definitional unfolding of `mpeMethod`. -/
lemma mpeMethod_def : mpeMethod = ⟨![1], ![1]⟩ := rfl

/-- Evaluation of `mpeMethod.alpha`. -/
@[simp, grind =] lemma mpeMethod_alpha (r : Fin 1) : mpeMethod.alpha r = 1 := by
  fin_cases r; rfl

/-- Evaluation of `mpeMethod.beta`. -/
@[simp, grind =] lemma mpeMethod_beta (r : Fin 1) : mpeMethod.beta r = 1 := by
  fin_cases r; rfl

/-- Literal printed 3-step method coefficients from line 208 of the source paper:
$\bm{\alpha} = (3/4, 0, 1/4)^{\mathsf{T}}$, $\bm{\beta} = (0, 3/2, 0)^{\mathsf{T}}$. -/
@[expose] noncomputable def zhu22Printed : MPLMMethod 3 := ⟨![3 / 4, 0, 1 / 4], ![0, 3 / 2, 0]⟩

/-- Definitional unfolding of `zhu22Printed`. -/
lemma zhu22Printed_def : zhu22Printed = ⟨![3 / 4, 0, 1 / 4], ![0, 3 / 2, 0]⟩ := rfl

/-- Evaluation of `zhu22Printed.alpha`. -/
@[simp, grind =] lemma zhu22Printed_alpha (r : Fin 3) :
    zhu22Printed.alpha r = ![3 / 4, 0, 1 / 4] r := rfl

/-- Evaluation of `zhu22Printed.beta`. -/
@[simp, grind =] lemma zhu22Printed_beta (r : Fin 3) :
    zhu22Printed.beta r = ![0, 3 / 2, 0] r := rfl

/-- Repaired 3-step order-2 SSP method of Zhu et al.:
$\bm{\alpha} = (3/4, 0, 1/4)^{\mathsf{T}}$, $\bm{\beta} = (3/2, 0, 0)^{\mathsf{T}}$. -/
@[expose] noncomputable def zhu22Repaired : MPLMMethod 3 := ⟨![3 / 4, 0, 1 / 4], ![3 / 2, 0, 0]⟩

/-- Definitional unfolding of `zhu22Repaired`. -/
lemma zhu22Repaired_def : zhu22Repaired = ⟨![3 / 4, 0, 1 / 4], ![3 / 2, 0, 0]⟩ := rfl

/-- Evaluation of `zhu22Repaired.alpha`. -/
@[simp, grind =] lemma zhu22Repaired_alpha (r : Fin 3) :
    zhu22Repaired.alpha r = ![3 / 4, 0, 1 / 4] r := rfl

/-- Evaluation of `zhu22Repaired.beta`. -/
@[simp, grind =] lemma zhu22Repaired_beta (r : Fin 3) :
    zhu22Repaired.beta r = ![3 / 2, 0, 0] r := rfl

/-- 4-step order-3 method of Zhu et al.:
$\bm{\alpha} = (16/27, 0, 0, 11/27)^{\mathsf{T}}$, $\bm{\beta} = (16/9, 0, 0, 4/9)^{\mathsf{T}}$. -/
@[expose] noncomputable def zhu33Method : MPLMMethod 4 :=
  ⟨![16 / 27, 0, 0, 11 / 27], ![16 / 9, 0, 0, 4 / 9]⟩

/-- Definitional unfolding of `zhu33Method`. -/
lemma zhu33Method_def :
    zhu33Method = ⟨![16 / 27, 0, 0, 11 / 27], ![16 / 9, 0, 0, 4 / 9]⟩ := rfl

/-- Evaluation of `zhu33Method.alpha`. -/
@[simp, grind =] lemma zhu33Method_alpha (r : Fin 4) :
    zhu33Method.alpha r = ![16 / 27, 0, 0, 11 / 27] r := rfl

/-- Evaluation of `zhu33Method.beta`. -/
@[simp, grind =] lemma zhu33Method_beta (r : Fin 4) :
    zhu33Method.beta r = ![16 / 9, 0, 0, 4 / 9] r := rfl

/-- Table 1 method $\mathrm{MPLM}\text{-}2(2)$:
$\bm{\alpha} = (0, 1)^{\mathsf{T}}$, $\bm{\beta} = (2, 0)^{\mathsf{T}}$. -/
@[expose] def mplm22 : MPLMMethod 2 := ⟨![0, 1], ![2, 0]⟩

/-- Definitional unfolding of `mplm22`. -/
lemma mplm22_def : mplm22 = ⟨![0, 1], ![2, 0]⟩ := rfl

/-- Evaluation of `mplm22.alpha`. -/
@[simp, grind =] lemma mplm22_alpha (r : Fin 2) : mplm22.alpha r = ![0, 1] r := rfl

/-- Evaluation of `mplm22.beta`. -/
@[simp, grind =] lemma mplm22_beta (r : Fin 2) : mplm22.beta r = ![2, 0] r := rfl

/-- Table 1 method $\mathrm{MPLM}\text{-}4(3)$:
$\bm{\alpha} = (1/4, 0, 3/4, 0)^{\mathsf{T}}$,
$\bm{\beta} = (35/18, 1/3, 0, 2/9)^{\mathsf{T}}$. -/
@[expose] noncomputable def mplm43 : MPLMMethod 4 :=
  ⟨![1 / 4, 0, 3 / 4, 0], ![35 / 18, 1 / 3, 0, 2 / 9]⟩

/-- Definitional unfolding of `mplm43`. -/
lemma mplm43_def : mplm43 = ⟨![1 / 4, 0, 3 / 4, 0], ![35 / 18, 1 / 3, 0, 2 / 9]⟩ := rfl

/-- Evaluation of `mplm43.alpha`. -/
@[simp, grind =] lemma mplm43_alpha (r : Fin 4) :
    mplm43.alpha r = ![1 / 4, 0, 3 / 4, 0] r := rfl

/-- Evaluation of `mplm43.beta`. -/
@[simp, grind =] lemma mplm43_beta (r : Fin 4) :
    mplm43.beta r = ![35 / 18, 1 / 3, 0, 2 / 9] r := rfl

/-- Table 1 method $\mathrm{MPLM}\text{-}5(4)$:
$\bm{\alpha} = (0, 0, 0, 0, 1)^{\mathsf{T}}$,
$\bm{\beta} = (75/32, 0, 25/48, 25/12, 5/96)^{\mathsf{T}}$. -/
@[expose] noncomputable def mplm54 : MPLMMethod 5 :=
  ⟨![0, 0, 0, 0, 1], ![75 / 32, 0, 25 / 48, 25 / 12, 5 / 96]⟩

/-- Definitional unfolding of `mplm54`. -/
lemma mplm54_def :
    mplm54 = ⟨![0, 0, 0, 0, 1], ![75 / 32, 0, 25 / 48, 25 / 12, 5 / 96]⟩ := rfl

/-- Evaluation of `mplm54.alpha`. -/
@[simp, grind =] lemma mplm54_alpha (r : Fin 5) :
    mplm54.alpha r = ![0, 0, 0, 0, 1] r := rfl

/-- Evaluation of `mplm54.beta`. -/
@[simp, grind =] lemma mplm54_beta (r : Fin 5) :
    mplm54.beta r = ![75 / 32, 0, 25 / 48, 25 / 12, 5 / 96] r := rfl

/-- Table 1 method $\mathrm{MPLM}\text{-}7(5)$:
$\bm{\alpha} = (0, 0, 0, 0, 0, 0, 1)^{\mathsf{T}}$,
$\bm{\beta} = (12/5, 0, 197/720, 701/360, 43/30, 107/360, 467/720)^{\mathsf{T}}$. -/
@[expose] noncomputable def mplm75 : MPLMMethod 7 :=
  ⟨![0, 0, 0, 0, 0, 0, 1],
   ![12 / 5, 0, 197 / 720, 701 / 360, 43 / 30, 107 / 360, 467 / 720]⟩

/-- Definitional unfolding of `mplm75`. -/
lemma mplm75_def :
    mplm75 = ⟨![0, 0, 0, 0, 0, 0, 1],
      ![12 / 5, 0, 197 / 720, 701 / 360, 43 / 30, 107 / 360, 467 / 720]⟩ := rfl

/-- Evaluation of `mplm75.alpha`. -/
@[simp, grind =] lemma mplm75_alpha (r : Fin 7) :
    mplm75.alpha r = ![0, 0, 0, 0, 0, 0, 1] r := rfl

/-- Evaluation of `mplm75.beta`. -/
@[simp, grind =] lemma mplm75_beta (r : Fin 7) :
    mplm75.beta r =
      ![12 / 5, 0, 197 / 720, 701 / 360, 43 / 30, 107 / 360, 467 / 720] r := rfl

/-- Table 1 method $\mathrm{MPLM}\text{-}10(6)$:
$\bm{\alpha} = (0, \dots, 0, 1)^{\mathsf{T}}$,
$\bm{\beta} = (11125/4536, 0, 0, 50/27, 85/36, 0, 0, 125/63, 25/24, 25/81)^{\mathsf{T}}$. -/
@[expose] noncomputable def mplm106 : MPLMMethod 10 :=
  ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   ![11125 / 4536, 0, 0, 50 / 27, 85 / 36, 0, 0, 125 / 63, 25 / 24, 25 / 81]⟩

/-- Definitional unfolding of `mplm106`. -/
lemma mplm106_def :
    mplm106 = ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![11125 / 4536, 0, 0, 50 / 27, 85 / 36, 0, 0, 125 / 63, 25 / 24, 25 / 81]⟩ := rfl

/-- Evaluation of `mplm106.alpha`. -/
@[simp, grind =] lemma mplm106_alpha (r : Fin 10) :
    mplm106.alpha r = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r := rfl

/-- Evaluation of `mplm106.beta`. -/
@[simp, grind =] lemma mplm106_beta (r : Fin 10) :
    mplm106.beta r =
      ![11125 / 4536, 0, 0, 50 / 27, 85 / 36, 0, 0, 125 / 63, 25 / 24, 25 / 81] r := rfl

/-- Recursive tree specifying a $\sigma$-embedding hierarchy of MPLM methods anchored at MPE. -/
inductive PWDTree : ℕ → Type
  /-- Base Modified Patankar Euler predictor $\sigma_i(\bm{x}^1) = x^1_i$. -/
  | mpe : PWDTree 1
  /-- Embedded $k$-step MPLM step using `sub` ($k_{\mathrm{sub}}$ steps) for its PWDs. -/
  | step {k : ℕ} (method : MPLMMethod k) {kSub : ℕ} (sub : PWDTree kSub) : PWDTree k

/-- Recursive accuracy order predicate for a `PWDTree`: `mpe` has order `1`, and `.step method sub`
has order `p + 2` when `1 ≤ k`, `kSub ≤ k`, `NonnegCoeffs method`,
`method.LMPreConsistent (p + 1)`, and `sub.HasOrder (p + 1)`. -/
@[expose] def PWDTree.HasOrder : ℕ → ∀ {k : ℕ}, PWDTree k → Prop
  | 1, _, .mpe => True
  | p + 2, k, .step (kSub := kSub) method sub =>
      1 ≤ k ∧ kSub ≤ k ∧ NonnegCoeffs method ∧
        method.LMPreConsistent (p + 1) ∧ sub.HasOrder (p + 1)
  | _, _, _ => False

/-- Definitional unfolding of `PWDTree.HasOrder`. -/
lemma hasOrder_def (p : ℕ) {k : ℕ} (t : PWDTree k) :
    t.HasOrder p = match p, k, t with
      | 1, _, .mpe => True
      | q + 2, m, .step (kSub := kSub) method sub =>
          1 ≤ m ∧ kSub ≤ m ∧ NonnegCoeffs method ∧
            method.LMPreConsistent (q + 1) ∧ sub.HasOrder (q + 1)
      | _, _, _ => False := by
  rcases p with _ | _ | p <;> cases t <;> rfl

/-- Characterization of `PWDTree.HasOrder` at the base `.mpe` node. -/
@[simp, grind =] lemma hasOrder_mpe_iff (p : ℕ) : PWDTree.mpe.HasOrder p ↔ p = 1 := by
  rcases p with _ | _ | p <;> simp [hasOrder_def]

/-- Vanishing of `PWDTree.HasOrder 0` on `.step` nodes. -/
@[simp, grind =] lemma hasOrder_step_zero {k kSub : ℕ} (method : MPLMMethod k)
    (sub : PWDTree kSub) : (PWDTree.step method sub).HasOrder 0 ↔ False := by
  rw [hasOrder_def]

/-- Vanishing of `PWDTree.HasOrder 1` on `.step` nodes. -/
@[simp, grind =] lemma hasOrder_step_one {k kSub : ℕ} (method : MPLMMethod k)
    (sub : PWDTree kSub) : (PWDTree.step method sub).HasOrder 1 ↔ False := by
  rw [hasOrder_def]

/-- Characterization of `PWDTree.HasOrder (p + 2)` on `.step` nodes. -/
@[simp, grind =] lemma hasOrder_step_iff {k kSub : ℕ} (method : MPLMMethod k)
    (sub : PWDTree kSub) (p : ℕ) :
    (PWDTree.step method sub).HasOrder (p + 2) ↔
      1 ≤ k ∧ kSub ≤ k ∧ NonnegCoeffs method ∧
        method.LMPreConsistent (p + 1) ∧ sub.HasOrder (p + 1) := by
  rw [hasOrder_def]

/-- Truncate (or zero-pad beyond `k`) a `k`-step history vector to `kSub` steps. -/
@[expose] def sliceHistory {k kSub N : ℕ} (x : Fin k → Fin N → ℝ) : Fin kSub → Fin N → ℝ :=
  fun r : Fin kSub ↦ if h : (r : ℕ) < k then x ⟨r.1, h⟩ else 0

/-- Definitional unfolding of `sliceHistory`. -/
lemma sliceHistory_def {k kSub N : ℕ} (x : Fin k → Fin N → ℝ) :
    sliceHistory (kSub := kSub) x =
      fun r : Fin kSub ↦ if h : (r : ℕ) < k then x ⟨r.1, h⟩ else 0 := rfl

/-- Evaluation of `sliceHistory` at step offset `r`. -/
@[simp, grind =] lemma sliceHistory_apply {k kSub N : ℕ} (x : Fin k → Fin N → ℝ)
    (r : Fin kSub) :
    sliceHistory x r = if h : (r : ℕ) < k then x ⟨r.1, h⟩ else 0 := rfl

/-- Recursive $\sigma$-embedding evaluation for a `PWDTree` on `pds` with step size `h`. -/
@[expose] noncomputable def sigmaEmbedding {N : ℕ} (pds : ProdDestruction N) :
    ∀ {k : ℕ}, PWDTree k → ℝ → (Fin k → Fin N → ℝ) → Fin N → ℝ
  | _, .mpe => fun _ x ↦ x 0
  | _, .step method sub =>
      fun h x ↦ method.mplmStep pds h (sigmaEmbedding pds sub h (sliceHistory x)) x

/-- Definitional unfolding of `sigmaEmbedding`. -/
lemma sigmaEmbedding_def {N : ℕ} (pds : ProdDestruction N) {k : ℕ} (t : PWDTree k) :
    sigmaEmbedding pds t = match k, t with
      | _, .mpe => fun _ x ↦ x 0
      | _, .step method sub =>
          fun h x ↦ method.mplmStep pds h (sigmaEmbedding pds sub h (sliceHistory x)) x := by
  cases t with
  | mpe => exact (rfl : sigmaEmbedding pds .mpe = _)
  | step method sub => exact (rfl : sigmaEmbedding pds (.step method sub) = _)

/-- Evaluation of `sigmaEmbedding` at `.mpe`: returns the most recent state `x 0`. -/
@[simp, grind =] lemma sigmaEmbedding_mpe {N : ℕ} (pds : ProdDestruction N) (h : ℝ)
    (x : Fin 1 → Fin N → ℝ) :
    sigmaEmbedding pds .mpe h x = x 0 := rfl

/-- Evaluation of `sigmaEmbedding` at `.step method sub`. -/
@[simp, grind =] lemma sigmaEmbedding_step {N k kSub : ℕ} (pds : ProdDestruction N)
    (method : MPLMMethod k) (sub : PWDTree kSub) (h : ℝ) (x : Fin k → Fin N → ℝ) :
    sigmaEmbedding pds (.step method sub) h x =
      method.mplmStep pds h (sigmaEmbedding pds sub h (sliceHistory x)) x := rfl

end ConcreteMethodsAndTree

/-! ### 4. Section 4 Benchmark Systems and Spatial Diffusion -/

section Benchmarks

/-- Test 1: 2-component linear exchange system with $p_{12}(y) = y_2$, $p_{21}(y) = a y_1$, and
$d_{ij}(y) = p_{ji}(y)$. -/
@[expose] def test1PDS (a : ℝ) : ProdDestruction 2 where
  prod y i j :=
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then y 1
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then a * y 0
    else 0
  dest y i j :=
    if (j : ℕ) = 0 ∧ (i : ℕ) = 1 then y 1
    else if (j : ℕ) = 1 ∧ (i : ℕ) = 0 then a * y 0
    else 0

/-- Definitional unfolding of `test1PDS`. -/
lemma test1PDS_def (a : ℝ) :
    test1PDS a =
      ⟨fun y i j ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then y 1
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then a * y 0
        else 0,
       fun y i j ↦
        if (j : ℕ) = 0 ∧ (i : ℕ) = 1 then y 1
        else if (j : ℕ) = 1 ∧ (i : ℕ) = 0 then a * y 0
        else 0⟩ := rfl

/-- Entrywise evaluation of `(test1PDS a).prod`. -/
@[simp, grind =] lemma test1PDS_prod (a : ℝ) (y : Fin 2 → ℝ) (i j : Fin 2) :
    (test1PDS a).prod y i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then y 1
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then a * y 0
      else 0 := rfl

/-- Entrywise evaluation of `(test1PDS a).dest`. -/
@[simp, grind =] lemma test1PDS_dest (a : ℝ) (y : Fin 2 → ℝ) (i j : Fin 2) :
    (test1PDS a).dest y i j =
      if (j : ℕ) = 0 ∧ (i : ℕ) = 1 then y 1
      else if (j : ℕ) = 1 ∧ (i : ℕ) = 0 then a * y 0
      else 0 := rfl

/-- Default initial condition $\bm{y}^0 = (0.9, 0.1)^{\mathsf{T}}$ for Test 1. -/
@[expose] noncomputable def test1Init : Fin 2 → ℝ := ![0.9, 0.1]

/-- Definitional unfolding of `test1Init`. -/
lemma test1Init_def : test1Init = ![0.9, 0.1] := rfl

/-- Coordinate evaluation of `test1Init`. -/
@[simp, grind =] lemma test1Init_apply (i : Fin 2) : test1Init i = ![0.9, 0.1] i := rfl

/-- Test 2: 3-component nonlinear Michaelis–Menten algal bloom system with
$p_{21}(y) = d_{12}(y) = \frac{y_1 y_2}{y_1 + 1}$ and $p_{32}(y) = d_{23}(y) = a y_2$. -/
@[expose] noncomputable def test2PDS (a : ℝ) : ProdDestruction 3 where
  prod y i j :=
    if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then y 0 * y 1 / (y 0 + 1)
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then a * y 1
    else 0
  dest y i j :=
    if (j : ℕ) = 1 ∧ (i : ℕ) = 0 then y 0 * y 1 / (y 0 + 1)
    else if (j : ℕ) = 2 ∧ (i : ℕ) = 1 then a * y 1
    else 0

/-- Definitional unfolding of `test2PDS`. -/
lemma test2PDS_def (a : ℝ) :
    test2PDS a =
      ⟨fun y i j ↦
        if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then y 0 * y 1 / (y 0 + 1)
        else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then a * y 1
        else 0,
       fun y i j ↦
        if (j : ℕ) = 1 ∧ (i : ℕ) = 0 then y 0 * y 1 / (y 0 + 1)
        else if (j : ℕ) = 2 ∧ (i : ℕ) = 1 then a * y 1
        else 0⟩ := rfl

/-- Entrywise evaluation of `(test2PDS a).prod`. -/
@[simp, grind =] lemma test2PDS_prod (a : ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) :
    (test2PDS a).prod y i j =
      if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then y 0 * y 1 / (y 0 + 1)
      else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then a * y 1
      else 0 := rfl

/-- Entrywise evaluation of `(test2PDS a).dest`. -/
@[simp, grind =] lemma test2PDS_dest (a : ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) :
    (test2PDS a).dest y i j =
      if (j : ℕ) = 1 ∧ (i : ℕ) = 0 then y 0 * y 1 / (y 0 + 1)
      else if (j : ℕ) = 2 ∧ (i : ℕ) = 1 then a * y 1
      else 0 := rfl

/-- Default initial condition $\bm{y}^0 = (9.98, 0.01, 0.01)^{\mathsf{T}}$ for Test 2. -/
@[expose] noncomputable def test2Init : Fin 3 → ℝ := ![9.98, 0.01, 0.01]

/-- Definitional unfolding of `test2Init`. -/
lemma test2Init_def : test2Init = ![9.98, 0.01, 0.01] := rfl

/-- Coordinate evaluation of `test2Init`. -/
@[simp, grind =] lemma test2Init_apply (i : Fin 3) :
    test2Init i = ![9.98, 0.01, 0.01] i := rfl

/-- Test 3: 6-component Brusselator chemical kinetics system. -/
@[expose] def brusselatorPDS (k1 k2 k3 k4 : ℝ) : ProdDestruction 6 where
  prod y i j :=
    if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then k2 * y 1 * y 4
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 4 then k4 * y 4
    else if (i : ℕ) = 4 ∧ (j : ℕ) = 0 then k1 * y 0
    else if (i : ℕ) = 4 ∧ (j : ℕ) = 5 then k3 * y 4 ^ 2 * y 5
    else if (i : ℕ) = 5 ∧ (j : ℕ) = 4 then k2 * y 1 * y 4
    else 0
  dest y i j :=
    if (j : ℕ) = 2 ∧ (i : ℕ) = 1 then k2 * y 1 * y 4
    else if (j : ℕ) = 3 ∧ (i : ℕ) = 4 then k4 * y 4
    else if (j : ℕ) = 4 ∧ (i : ℕ) = 0 then k1 * y 0
    else if (j : ℕ) = 4 ∧ (i : ℕ) = 5 then k3 * y 4 ^ 2 * y 5
    else if (j : ℕ) = 5 ∧ (i : ℕ) = 4 then k2 * y 1 * y 4
    else 0

/-- Definitional unfolding of `brusselatorPDS`. -/
lemma brusselatorPDS_def (k1 k2 k3 k4 : ℝ) :
    brusselatorPDS k1 k2 k3 k4 =
      ⟨fun y i j ↦
        if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then k2 * y 1 * y 4
        else if (i : ℕ) = 3 ∧ (j : ℕ) = 4 then k4 * y 4
        else if (i : ℕ) = 4 ∧ (j : ℕ) = 0 then k1 * y 0
        else if (i : ℕ) = 4 ∧ (j : ℕ) = 5 then k3 * y 4 ^ 2 * y 5
        else if (i : ℕ) = 5 ∧ (j : ℕ) = 4 then k2 * y 1 * y 4
        else 0,
       fun y i j ↦
        if (j : ℕ) = 2 ∧ (i : ℕ) = 1 then k2 * y 1 * y 4
        else if (j : ℕ) = 3 ∧ (i : ℕ) = 4 then k4 * y 4
        else if (j : ℕ) = 4 ∧ (i : ℕ) = 0 then k1 * y 0
        else if (j : ℕ) = 4 ∧ (i : ℕ) = 5 then k3 * y 4 ^ 2 * y 5
        else if (j : ℕ) = 5 ∧ (i : ℕ) = 4 then k2 * y 1 * y 4
        else 0⟩ := rfl

/-- Entrywise evaluation of `(brusselatorPDS k1 k2 k3 k4).prod`. -/
@[simp, grind =] lemma brusselatorPDS_prod (k1 k2 k3 k4 : ℝ) (y : Fin 6 → ℝ) (i j : Fin 6) :
    (brusselatorPDS k1 k2 k3 k4).prod y i j =
      if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then k2 * y 1 * y 4
      else if (i : ℕ) = 3 ∧ (j : ℕ) = 4 then k4 * y 4
      else if (i : ℕ) = 4 ∧ (j : ℕ) = 0 then k1 * y 0
      else if (i : ℕ) = 4 ∧ (j : ℕ) = 5 then k3 * y 4 ^ 2 * y 5
      else if (i : ℕ) = 5 ∧ (j : ℕ) = 4 then k2 * y 1 * y 4
      else 0 := rfl

/-- Entrywise evaluation of `(brusselatorPDS k1 k2 k3 k4).dest`. -/
@[simp, grind =] lemma brusselatorPDS_dest (k1 k2 k3 k4 : ℝ) (y : Fin 6 → ℝ) (i j : Fin 6) :
    (brusselatorPDS k1 k2 k3 k4).dest y i j =
      if (j : ℕ) = 2 ∧ (i : ℕ) = 1 then k2 * y 1 * y 4
      else if (j : ℕ) = 3 ∧ (i : ℕ) = 4 then k4 * y 4
      else if (j : ℕ) = 4 ∧ (i : ℕ) = 0 then k1 * y 0
      else if (j : ℕ) = 4 ∧ (i : ℕ) = 5 then k3 * y 4 ^ 2 * y 5
      else if (j : ℕ) = 5 ∧ (i : ℕ) = 4 then k2 * y 1 * y 4
      else 0 := rfl

/-- Perturbed initial condition $(10, 10, \varepsilon, \varepsilon, 0.1, 0.1)^{\mathsf{T}}$ for
the Brusselator Test 3. -/
@[expose] noncomputable def brusselatorInit (eps : ℝ) : Fin 6 → ℝ := ![10, 10, eps, eps, 0.1, 0.1]

/-- Definitional unfolding of `brusselatorInit`. -/
lemma brusselatorInit_def (eps : ℝ) :
    brusselatorInit eps = ![10, 10, eps, eps, 0.1, 0.1] := rfl

/-- Coordinate evaluation of `brusselatorInit`. -/
@[simp, grind =] lemma brusselatorInit_apply (eps : ℝ) (i : Fin 6) :
    brusselatorInit eps i = ![10, 10, eps, eps, 0.1, 0.1] i := rfl

/-- Scalar parameters of the 8-compartment SACEIRQD COVID-19 epidemic model. -/
@[ext] structure SaceirqdParams where
  /-- Total closed population size $N_P$. -/
  NP : ℝ
  /-- Containment rate $\alpha$ from susceptible to confined. -/
  alpha : ℝ
  /-- Symptomatic transmission rate $\beta$. -/
  beta : ℝ
  /-- Symptom onset transition rate $\gamma$ from exposed to infected. -/
  gamma : ℝ
  /-- Quarantine transition rate $\delta$ from infected to quarantined. -/
  delta : ℝ
  /-- Asymptomatic transmission rate $\sigma$. -/
  sigma : ℝ
  /-- Baseline exposure rate $\eta$. -/
  eta : ℝ
  /-- Progression rate $\tau$ from asymptomatic to infected. -/
  tau : ℝ
  /-- Asymptomatic transition rate $\xi$ from exposed to asymptomatic. -/
  xi : ℝ
  /-- De-confinement rate $\mu$ from confined to exposed. -/
  mu : ℝ
  /-- Recovery rate $\lambda$ from quarantined to recovered. -/
  lam : ℝ
  /-- Mortality rate $k_d$ from quarantined to dead. -/
  kd : ℝ

/-- Test 4: 8-compartment SACEIRQD COVID-19 epidemic model as a production–destruction system. -/
@[expose] noncomputable def saceirqdPDS (prm : SaceirqdParams) : ProdDestruction 8 where
  prod y i j :=
    if (i : ℕ) = 1 ∧ (j : ℕ) = 3 then prm.xi * y 3
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then prm.alpha * y 0
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 0 then
      y 0 * (prm.eta + (prm.beta * y 4 + prm.sigma * y 1) / prm.NP)
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 2 then prm.mu * y 2
    else if (i : ℕ) = 4 ∧ (j : ℕ) = 1 then prm.tau * y 1
    else if (i : ℕ) = 4 ∧ (j : ℕ) = 3 then prm.gamma * y 3
    else if (i : ℕ) = 5 ∧ (j : ℕ) = 6 then prm.lam * y 6
    else if (i : ℕ) = 6 ∧ (j : ℕ) = 4 then prm.delta * y 4
    else if (i : ℕ) = 7 ∧ (j : ℕ) = 6 then prm.kd * y 6
    else 0
  dest y i j :=
    if (j : ℕ) = 1 ∧ (i : ℕ) = 3 then prm.xi * y 3
    else if (j : ℕ) = 2 ∧ (i : ℕ) = 0 then prm.alpha * y 0
    else if (j : ℕ) = 3 ∧ (i : ℕ) = 0 then
      y 0 * (prm.eta + (prm.beta * y 4 + prm.sigma * y 1) / prm.NP)
    else if (j : ℕ) = 3 ∧ (i : ℕ) = 2 then prm.mu * y 2
    else if (j : ℕ) = 4 ∧ (i : ℕ) = 1 then prm.tau * y 1
    else if (j : ℕ) = 4 ∧ (i : ℕ) = 3 then prm.gamma * y 3
    else if (j : ℕ) = 5 ∧ (i : ℕ) = 6 then prm.lam * y 6
    else if (j : ℕ) = 6 ∧ (i : ℕ) = 4 then prm.delta * y 4
    else if (j : ℕ) = 7 ∧ (i : ℕ) = 6 then prm.kd * y 6
    else 0

/-- Definitional unfolding of `saceirqdPDS`. -/
lemma saceirqdPDS_def (prm : SaceirqdParams) :
    saceirqdPDS prm =
      ⟨fun y i j ↦
        if (i : ℕ) = 1 ∧ (j : ℕ) = 3 then prm.xi * y 3
        else if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then prm.alpha * y 0
        else if (i : ℕ) = 3 ∧ (j : ℕ) = 0 then
          y 0 * (prm.eta + (prm.beta * y 4 + prm.sigma * y 1) / prm.NP)
        else if (i : ℕ) = 3 ∧ (j : ℕ) = 2 then prm.mu * y 2
        else if (i : ℕ) = 4 ∧ (j : ℕ) = 1 then prm.tau * y 1
        else if (i : ℕ) = 4 ∧ (j : ℕ) = 3 then prm.gamma * y 3
        else if (i : ℕ) = 5 ∧ (j : ℕ) = 6 then prm.lam * y 6
        else if (i : ℕ) = 6 ∧ (j : ℕ) = 4 then prm.delta * y 4
        else if (i : ℕ) = 7 ∧ (j : ℕ) = 6 then prm.kd * y 6
        else 0,
       fun y i j ↦
        if (j : ℕ) = 1 ∧ (i : ℕ) = 3 then prm.xi * y 3
        else if (j : ℕ) = 2 ∧ (i : ℕ) = 0 then prm.alpha * y 0
        else if (j : ℕ) = 3 ∧ (i : ℕ) = 0 then
          y 0 * (prm.eta + (prm.beta * y 4 + prm.sigma * y 1) / prm.NP)
        else if (j : ℕ) = 3 ∧ (i : ℕ) = 2 then prm.mu * y 2
        else if (j : ℕ) = 4 ∧ (i : ℕ) = 1 then prm.tau * y 1
        else if (j : ℕ) = 4 ∧ (i : ℕ) = 3 then prm.gamma * y 3
        else if (j : ℕ) = 5 ∧ (i : ℕ) = 6 then prm.lam * y 6
        else if (j : ℕ) = 6 ∧ (i : ℕ) = 4 then prm.delta * y 4
        else if (j : ℕ) = 7 ∧ (i : ℕ) = 6 then prm.kd * y 6
        else 0⟩ := rfl

/-- Entrywise evaluation of `(saceirqdPDS prm).prod`. -/
@[simp, grind =] lemma saceirqdPDS_prod (prm : SaceirqdParams) (y : Fin 8 → ℝ) (i j : Fin 8) :
    (saceirqdPDS prm).prod y i j =
      if (i : ℕ) = 1 ∧ (j : ℕ) = 3 then prm.xi * y 3
      else if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then prm.alpha * y 0
      else if (i : ℕ) = 3 ∧ (j : ℕ) = 0 then
        y 0 * (prm.eta + (prm.beta * y 4 + prm.sigma * y 1) / prm.NP)
      else if (i : ℕ) = 3 ∧ (j : ℕ) = 2 then prm.mu * y 2
      else if (i : ℕ) = 4 ∧ (j : ℕ) = 1 then prm.tau * y 1
      else if (i : ℕ) = 4 ∧ (j : ℕ) = 3 then prm.gamma * y 3
      else if (i : ℕ) = 5 ∧ (j : ℕ) = 6 then prm.lam * y 6
      else if (i : ℕ) = 6 ∧ (j : ℕ) = 4 then prm.delta * y 4
      else if (i : ℕ) = 7 ∧ (j : ℕ) = 6 then prm.kd * y 6
      else 0 := rfl

/-- Entrywise evaluation of `(saceirqdPDS prm).dest`. -/
@[simp, grind =] lemma saceirqdPDS_dest (prm : SaceirqdParams) (y : Fin 8 → ℝ) (i j : Fin 8) :
    (saceirqdPDS prm).dest y i j =
      if (j : ℕ) = 1 ∧ (i : ℕ) = 3 then prm.xi * y 3
      else if (j : ℕ) = 2 ∧ (i : ℕ) = 0 then prm.alpha * y 0
      else if (j : ℕ) = 3 ∧ (i : ℕ) = 0 then
        y 0 * (prm.eta + (prm.beta * y 4 + prm.sigma * y 1) / prm.NP)
      else if (j : ℕ) = 3 ∧ (i : ℕ) = 2 then prm.mu * y 2
      else if (j : ℕ) = 4 ∧ (i : ℕ) = 1 then prm.tau * y 1
      else if (j : ℕ) = 4 ∧ (i : ℕ) = 3 then prm.gamma * y 3
      else if (j : ℕ) = 5 ∧ (i : ℕ) = 6 then prm.lam * y 6
      else if (j : ℕ) = 6 ∧ (i : ℕ) = 4 then prm.delta * y 4
      else if (j : ℕ) = 7 ∧ (i : ℕ) = 6 then prm.kd * y 6
      else 0 := rfl

/-- Perturbed initial condition $(60459997, \varepsilon, \varepsilon, 1, 1, \varepsilon, 1,
\varepsilon)^{\mathsf{T}}$ for the SACEIRQD Test 4. -/
@[expose] def saceirqdInit (eps : ℝ) : Fin 8 → ℝ := ![60459997, eps, eps, 1, 1, eps, 1, eps]

/-- Definitional unfolding of `saceirqdInit`. -/
lemma saceirqdInit_def (eps : ℝ) :
    saceirqdInit eps = ![60459997, eps, eps, 1, 1, eps, 1, eps] := rfl

/-- Coordinate evaluation of `saceirqdInit`. -/
@[simp, grind =] lemma saceirqdInit_apply (eps : ℝ) (i : Fin 8) :
    saceirqdInit eps i = ![60459997, eps, eps, 1, 1, eps, 1, eps] i := rfl

/-- Spatial finite-volume grid and diffusivity function for the 1D heterogeneous diffusion PDE. -/
@[ext] structure DiffusionGrid where
  /-- Highest cell index $N_x$ (the grid has `nx + 1` cells indexed `0, …, nx`). -/
  nx : ℕ
  /-- Domain length $L$. -/
  len : ℝ
  /-- Uniform mesh spacing $\Delta x$. -/
  dx : ℝ
  /-- Spatially heterogeneous diffusion coefficient $\mathfrak{D}(x)$. -/
  diffCoeff : ℝ → ℝ

/-- Test 5: finite-volume semi-discretization of the 1D heterogeneous diffusion equation as a
$(N_x + 1)$-component production–destruction system. -/
@[expose] noncomputable def diffusionPDS (g : DiffusionGrid) : ProdDestruction (g.nx + 1) where
  prod y i j :=
    if (i : ℕ) + 1 = (j : ℕ) then
      y j * g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
    else if (j : ℕ) + 1 = (i : ℕ) then
      y j * g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
    else 0
  dest y i j :=
    if (j : ℕ) + 1 = (i : ℕ) then
      y i * g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
    else if (i : ℕ) + 1 = (j : ℕ) then
      y i * g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
    else 0

/-- Definitional unfolding of `diffusionPDS`. -/
lemma diffusionPDS_def (g : DiffusionGrid) :
    diffusionPDS g =
      ⟨fun y i j ↦
        if (i : ℕ) + 1 = (j : ℕ) then
          y j * g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
        else if (j : ℕ) + 1 = (i : ℕ) then
          y j * g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
        else 0,
       fun y i j ↦
        if (j : ℕ) + 1 = (i : ℕ) then
          y i * g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
        else if (i : ℕ) + 1 = (j : ℕ) then
          y i * g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
        else 0⟩ := rfl

/-- Entrywise evaluation of `(diffusionPDS g).prod`. -/
@[simp, grind =] lemma diffusionPDS_prod (g : DiffusionGrid) (y : Fin (g.nx + 1) → ℝ)
    (i j : Fin (g.nx + 1)) :
    (diffusionPDS g).prod y i j =
      if (i : ℕ) + 1 = (j : ℕ) then
        y j * g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
      else if (j : ℕ) + 1 = (i : ℕ) then
        y j * g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
      else 0 := rfl

/-- Entrywise evaluation of `(diffusionPDS g).dest`. -/
@[simp, grind =] lemma diffusionPDS_dest (g : DiffusionGrid) (y : Fin (g.nx + 1) → ℝ)
    (i j : Fin (g.nx + 1)) :
    (diffusionPDS g).dest y i j =
      if (j : ℕ) + 1 = (i : ℕ) then
        y i * g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
      else if (i : ℕ) + 1 = (j : ℕ) then
        y i * g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
      else 0 := rfl

/-- Symmetric tridiagonal semi-discrete diffusion matrix $A(\Delta x)$ of size
$(N_x + 1) \times (N_x + 1)$ with zero-flux Neumann boundary conditions. -/
@[expose] noncomputable def diffusionMatrix (g : DiffusionGrid) :
    Matrix (Fin (g.nx + 1)) (Fin (g.nx + 1)) ℝ :=
  Matrix.of fun i j : Fin (g.nx + 1) ↦
    if (i : ℕ) + 1 = (j : ℕ) then
      g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
    else if (j : ℕ) + 1 = (i : ℕ) then
      g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
    else if i = j then
      -((if (i : ℕ) + 1 ≤ g.nx then g.diffCoeff (((i : ℝ) + 1) * g.dx) else 0) +
        (if 1 ≤ (i : ℕ) then g.diffCoeff ((i : ℝ) * g.dx) else 0)) / g.dx ^ 2
    else 0

/-- Definitional unfolding of `diffusionMatrix`. -/
lemma diffusionMatrix_def (g : DiffusionGrid) :
    diffusionMatrix g = Matrix.of fun i j : Fin (g.nx + 1) ↦
      if (i : ℕ) + 1 = (j : ℕ) then
        g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
      else if (j : ℕ) + 1 = (i : ℕ) then
        g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
      else if i = j then
        -((if (i : ℕ) + 1 ≤ g.nx then g.diffCoeff (((i : ℝ) + 1) * g.dx) else 0) +
          (if 1 ≤ (i : ℕ) then g.diffCoeff ((i : ℝ) * g.dx) else 0)) / g.dx ^ 2
      else 0 := rfl

/-- Entrywise evaluation of `diffusionMatrix`. -/
@[simp, grind =] lemma diffusionMatrix_apply (g : DiffusionGrid) (i j : Fin (g.nx + 1)) :
    diffusionMatrix g i j =
      if (i : ℕ) + 1 = (j : ℕ) then
        g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
      else if (j : ℕ) + 1 = (i : ℕ) then
        g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
      else if i = j then
        -((if (i : ℕ) + 1 ≤ g.nx then g.diffCoeff (((i : ℝ) + 1) * g.dx) else 0) +
          (if 1 ≤ (i : ℕ) then g.diffCoeff ((i : ℝ) * g.dx) else 0)) / g.dx ^ 2
      else 0 := rfl

end Benchmarks

attribute [nolint defsWithUnderscore]
  ProdDestruction.prod ProdDestruction.dest ProdDestruction.prodVec ProdDestruction.destVec
  ProdDestruction.rhsVec ProdDestruction.prodMatrix ProdDestruction.destMatrix
  ProdDestruction.IsODETrajectory omegaZero compactOmega
  MPLMMethod.alpha MPLMMethod.beta MPLMMethod.LMPreConsistent MPLMMethod.toLinearMultistep
  stepCoeffMatrix MPLMMethod.stepMatrix MPLMMethod.mplmStep MPLMMethod.mplmIterate
  MPLMMethod.localTruncationError MPLMMethod.deltaLM
  mpeMethod zhu22Printed zhu22Repaired zhu33Method mplm22 mplm43 mplm54 mplm75 mplm106
  PWDTree.HasOrder sliceHistory sigmaEmbedding
  test1PDS test1Init test2PDS test2Init brusselatorPDS brusselatorInit
  SaceirqdParams.NP SaceirqdParams.alpha SaceirqdParams.beta SaceirqdParams.gamma
  SaceirqdParams.delta SaceirqdParams.sigma SaceirqdParams.eta SaceirqdParams.tau
  SaceirqdParams.xi SaceirqdParams.mu SaceirqdParams.lam SaceirqdParams.kd
  saceirqdPDS saceirqdInit
  DiffusionGrid.nx DiffusionGrid.len DiffusionGrid.dx DiffusionGrid.diffCoeff
  diffusionPDS diffusionMatrix

end Papers.arxiv_2407_12540
