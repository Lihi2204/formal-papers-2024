module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel O. Ferreira, Chiara Ravazzi,
   Fabrizio Dabbene, Giuseppe C. Calafiore, "Power minimization and resource allocation in
   HetNets with uncertain channel-gains", arXiv:2411.05440, https://arxiv.org/abs/2411.05440.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05440.RobustMIGP
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Convexity of Fixed-Association Robust MIGP and Intended-Domain Non-Vacuity

This module formalizes Remark 1 (`\label{sec:RobustMIGP}`, `MainArXiv.tex:321-323`) of Ferreira,
Ravazzi, Dabbene, and Calafiore (`arXiv:2411.05440`) and provides an explicit non-degenerate
2-base-station, 2-user HetNet witness verifying joint satisfiability of `(Robust-MIGP)`,
`(CC-MIGP)`, and `(non-convex-OFDMA)`:

1. **Convexity for fixed association (Remark 1)**: when the binary user–base-station association
   variables $\bar{z}_{ij}$ are fixed, `(Robust-MIGP)` reduces to a convex Geometric Program in
   log-transformed coordinates $(q, u)$: the objective $\sum_{j=1}^N e^{q_j}$ is convex, and the
   feasible set cut out by $e^{u_{ij}} \leq 1$, $e^{q_j} \leq \hat{P}_j$, $\sum_{i=1}^n e^{u_{ij}}
   \leq 1$, and the log-sum-exp constraints $\log(\eta^2 e^{\beta_{ij\ell}} + \sum_{k \neq j}
   e^{\zeta_{ik\ell}}) \leq A_{ij\ell} + M \bar{z}_{ij}$ is convex.
2. **Concrete non-degenerate HetNet witness**: on a 2-base-station, 2-user network with positive
   interference, log-normal channel uncertainty, and product standard Gaussian probability space,
   we exhibit an explicit feasible point jointly satisfying `(Robust-MIGP)`, `(CC-MIGP)`, and
   `(non-convex-OFDMA)`.

## Main declarations

- `Papers.arxiv_2411_05440.convexOn_weightedLogSumExp`: convexity of weighted log-sum-exp
  $x \mapsto \log(\sum_{i \in s} w_i e^{x_i})$ for $w_i > 0$ on nonempty finite index sets.
- `Papers.arxiv_2411_05440.convexOn_robustConstraintVal`: convexity of `robustConstraintVal` in
  $(q, u)$.
- `Papers.arxiv_2411_05440.robustMIGPFixedAssocSet`,
  `Papers.arxiv_2411_05440.convex_robustMIGPFixedAssocSet`,
  `Papers.arxiv_2411_05440.convexOn_migpPowerObj_prod`: convexity of the feasible set and
  objective of `(Robust-MIGP)` when $\bar{z}$ is fixed (Remark 1).
- `Papers.arxiv_2411_05440.witness_isRobustMIGPFeasible`,
  `Papers.arxiv_2411_05440.witness_isCCMIGPFeasible`,
  `Papers.arxiv_2411_05440.witness_isNonconvexOFDMAFeasible`: joint intended-domain
  satisfiability certificates on a 2-BS, 2-user HetNet.

## Source correspondence

Compiled source `MainArXiv.tex` (`arXiv:2411.05440`, Section IV):
- Remark 1 (`\label{sec:RobustMIGP}`, `MainArXiv.tex:321-323`): `convexOn_weightedLogSumExp`,
  `convexOn_robustConstraintVal`, `robustMIGPFixedAssocSet`, `convex_robustMIGPFixedAssocSet`,
  `convexOn_migpPowerObj_prod`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace Papers.arxiv_2411_05440

section LogSumExpConvexity

/-- Convexity of the weighted log-sum-exp function
$$x \mapsto \log\left(\sum_{i \in s} w_i e^{x_i}\right)$$
on `ℝ^ι` for positive weights $w_i > 0$ and nonempty finite index set `s`. -/
theorem convexOn_weightedLogSumExp {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    ConvexOn ℝ Set.univ (fun x : ι → ℝ ↦ Real.log (∑ i ∈ s, w i * Real.exp (x i))) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set S1 : ℝ := ∑ i ∈ s, w i * Real.exp (x i)
  set S2 : ℝ := ∑ i ∈ s, w i * Real.exp (y i)
  have hS1 : 0 < S1 :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hw i hi) (Real.exp_pos _)) hs
  have hS2 : 0 < S2 :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hw i hi) (Real.exp_pos _)) hs
  have hS12 : 0 < S1 ^ a * S2 ^ b :=
    mul_pos (Real.rpow_pos_of_pos hS1 a) (Real.rpow_pos_of_pos hS2 b)
  have hterm : ∀ i ∈ s,
      w i * (Real.exp (a * x i + b * y i) / (S1 ^ a * S2 ^ b)) ≤
        a * (w i * Real.exp (x i) / S1) + b * (w i * Real.exp (y i) / S2) := by
    intro i hi
    have hgm := Real.geom_mean_le_arith_mean2_weighted ha hb
      (div_nonneg (Real.exp_nonneg (x i)) hS1.le)
      (div_nonneg (Real.exp_nonneg (y i)) hS2.le) hab
    have hgm_eq : (Real.exp (x i) / S1) ^ a * (Real.exp (y i) / S2) ^ b =
        Real.exp (a * x i + b * y i) / (S1 ^ a * S2 ^ b) := by
      rw [Real.div_rpow (Real.exp_nonneg _) hS1.le,
        Real.div_rpow (Real.exp_nonneg _) hS2.le,
        ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hgm_eq] at hgm
    have hmul := mul_le_mul_of_nonneg_left hgm (hw i hi).le
    linarith [show w i * (a * (Real.exp (x i) / S1) + b * (Real.exp (y i) / S2)) =
      a * (w i * Real.exp (x i) / S1) + b * (w i * Real.exp (y i) / S2) by ring]
  have hsum : ∑ i ∈ s, w i * (Real.exp (a * x i + b * y i) / (S1 ^ a * S2 ^ b)) ≤ 1 := by
    calc ∑ i ∈ s, w i * (Real.exp (a * x i + b * y i) / (S1 ^ a * S2 ^ b))
        ≤ ∑ i ∈ s, (a * (w i * Real.exp (x i) / S1) + b * (w i * Real.exp (y i) / S2)) :=
          Finset.sum_le_sum hterm
      _ = a * ((∑ i ∈ s, w i * rexp (x i)) / S1) +
            b * ((∑ i ∈ s, w i * rexp (y i)) / S2) := by
          simp only [div_eq_mul_inv]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_mul, Finset.sum_mul]
      _ = a * 1 + b * 1 := by
          rw [div_self hS1.ne', div_self hS2.ne']
      _ = 1 := by linarith
  have hsum_eq : ∑ i ∈ s, w i * (Real.exp (a * x i + b * y i) / (S1 ^ a * S2 ^ b)) =
      (∑ i ∈ s, w i * Real.exp (a * x i + b * y i)) / (S1 ^ a * S2 ^ b) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq, div_le_one hS12] at hsum
  have hpos_lhs : 0 < ∑ i ∈ s, w i * Real.exp ((a • x + b • y) i) :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hw i hi) (Real.exp_pos _)) hs
  have hsum' : ∑ i ∈ s, w i * Real.exp ((a • x + b • y) i) ≤ S1 ^ a * S2 ^ b := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsum
  calc Real.log (∑ i ∈ s, w i * Real.exp ((a • x + b • y) i))
      ≤ Real.log (S1 ^ a * S2 ^ b) := Real.log_le_log hpos_lhs hsum'
    _ = a * Real.log S1 + b * Real.log S2 := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hS1 a).ne' (Real.rpow_pos_of_pos hS2 b).ne',
          Real.log_rpow hS1, Real.log_rpow hS2]
    _ = a • Real.log S1 + b • Real.log S2 := by simp [smul_eq_mul]

end LogSumExpConvexity

section RobustMIGPConvexity

variable {n N m : ℕ}

/-- Affine combination identity for `robustBeta`. -/
theorem robustBeta_affine_comb (muTilde sigmaTilde rhoLo : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (q₁ q₂ : Fin N → ℝ) (u₁ u₂ : Fin n → Fin N → ℝ)
    {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) (i : Fin n) (j : Fin N) (l : Fin m) :
    robustBeta muTilde sigmaTilde rhoLo b (t₁ • q₁ + t₂ • q₂) (t₁ • u₁ + t₂ • u₂) i j l =
      t₁ * robustBeta muTilde sigmaTilde rhoLo b q₁ u₁ i j l +
        t₂ * robustBeta muTilde sigmaTilde rhoLo b q₂ u₂ i j l := by
  simp only [robustBeta_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  set c0 := -dbScale * (muTilde i j + rhoLo i j * sigmaTilde i j)
  have hc0 : c0 = (t₁ + t₂) * c0 := by rw [ht, one_mul]
  calc c0 - (t₁ * q₁ j + t₂ * q₂ j) - (t₁ * u₁ i j + t₂ * u₂ i j) / b l
      = (t₁ + t₂) * c0 - (t₁ * q₁ j + t₂ * q₂ j) -
          (t₁ * (u₁ i j / b l) + t₂ * (u₂ i j / b l)) := by
        rw [← hc0]
        ring
    _ = t₁ * (c0 - q₁ j - u₁ i j / b l) + t₂ * (c0 - q₂ j - u₂ i j / b l) := by ring

/-- Affine combination identity for `robustZeta`. -/
theorem robustZeta_affine_comb (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (q₁ q₂ : Fin N → ℝ) (u₁ u₂ : Fin n → Fin N → ℝ)
    {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) (i : Fin n) (j k : Fin N) (l : Fin m) :
    robustZeta muTilde sigmaTilde rhoLo rhoHi b
      (t₁ • q₁ + t₂ • q₂) (t₁ • u₁ + t₂ • u₂) i j k l =
      t₁ * robustZeta muTilde sigmaTilde rhoLo rhoHi b q₁ u₁ i j k l +
        t₂ * robustZeta muTilde sigmaTilde rhoLo rhoHi b q₂ u₂ i j k l := by
  simp only [robustZeta_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  set c0 := dbScale *
    (muTilde i k + rhoHi i k * sigmaTilde i k - muTilde i j - rhoLo i j * sigmaTilde i j)
  have hc0 : c0 = (t₁ + t₂) * c0 := by rw [ht, one_mul]
  calc c0 + (t₁ * q₁ k + t₂ * q₂ k) - (t₁ * q₁ j + t₂ * q₂ j) -
        (t₁ * u₁ i j + t₂ * u₂ i j) / b l
      = (t₁ + t₂) * c0 + (t₁ * q₁ k + t₂ * q₂ k) - (t₁ * q₁ j + t₂ * q₂ j) -
          (t₁ * (u₁ i j / b l) + t₂ * (u₂ i j / b l)) := by
        rw [← hc0]
        ring
    _ = t₁ * (c0 + q₁ k - q₁ j - u₁ i j / b l) +
          t₂ * (c0 + q₂ k - q₂ j - u₂ i j / b l) := by ring

/-- Convexity of the robust log-sum-exp constraint left-hand side `robustConstraintVal` with
respect to `(q, u)` when $\eta^2 > 0$. -/
theorem convexOn_robustConstraintVal {etaSq : ℝ} (heta : 0 < etaSq)
    (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (i : Fin n) (j : Fin N) (l : Fin m) :
    ConvexOn ℝ Set.univ
      (fun p : (Fin N → ℝ) × (Fin n → Fin N → ℝ) ↦
        robustConstraintVal etaSq muTilde sigmaTilde rhoLo rhoHi b p.1 p.2 i j l) := by
  classical
  let s : Finset (Option (Fin N)) := insert none ((Finset.univ.erase j).image some)
  let w : Option (Fin N) → ℝ := fun o ↦ match o with
    | none => etaSq
    | some _ => 1
  have hs : s.Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
  have hw : ∀ o ∈ s, 0 < w o := by
    intro o _
    cases o with
    | none => exact heta
    | some _ => exact zero_lt_one
  let embed : (Fin N → ℝ) × (Fin n → Fin N → ℝ) → Option (Fin N) → ℝ :=
    fun p o ↦ match o with
      | none => robustBeta muTilde sigmaTilde rhoLo b p.1 p.2 i j l
      | some k => robustZeta muTilde sigmaTilde rhoLo rhoHi b p.1 p.2 i j k l
  have hval : ∀ p,
      robustConstraintVal etaSq muTilde sigmaTilde rhoLo rhoHi b p.1 p.2 i j l =
      Real.log (∑ o ∈ s, w o * Real.exp (embed p o)) := by
    intro p
    rw [robustConstraintVal_def]
    congr 1
    have hnotmem : (none : Option (Fin N)) ∉ (Finset.univ.erase j).image some := by
      simp
    rw [Finset.sum_insert hnotmem,
      Finset.sum_image (fun k₁ _ k₂ _ h ↦ Option.some.inj h)]
    simp [w, embed]
  have hlse := convexOn_weightedLogSumExp s hs w hw
  refine ⟨convex_univ, fun p₁ _ p₂ _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  dsimp only
  rw [hval, hval, hval]
  have hembed_comb : embed (t₁ • p₁ + t₂ • p₂) = t₁ • embed p₁ + t₂ • embed p₂ := by
    ext o
    cases o with
    | none =>
      exact robustBeta_affine_comb muTilde sigmaTilde rhoLo b p₁.1 p₂.1 p₁.2 p₂.2 ht i j l
    | some k =>
      exact robustZeta_affine_comb muTilde sigmaTilde rhoLo rhoHi b p₁.1 p₂.1 p₁.2 p₂.2 ht i j k l
  rw [hembed_comb]
  exact hlse.2 (Set.mem_univ _) (Set.mem_univ _) ht₁ ht₂ ht

/-- Fixed-association feasible set of `(Robust-MIGP)` in continuous log-variables `(q, u)` for a
fixed binary association matrix $\bar{z}$. -/
def robustMIGPFixedAssocSet (etaSq bigM : ℝ) (pHat B : Fin N → ℝ)
    (r : Fin n → ℝ) (a b : Fin m → ℝ)
    (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (zBar : Fin n → Fin N → ℝ) :
    Set ((Fin N → ℝ) × (Fin n → Fin N → ℝ)) :=
  {p | IsRobustMIGPFeasible etaSq bigM pHat B r a b muTilde sigmaTilde rhoLo rhoHi p.1 p.2 zBar}

/-- **Remark 1 (Convexity of fixed-association `(Robust-MIGP)`)**: when the binary association
variables $\bar{z}_{ij}$ are fixed and $\eta^2 > 0$, the feasible set of `(Robust-MIGP)` in
`(q, u)` is convex. -/
theorem convex_robustMIGPFixedAssocSet {etaSq : ℝ} (heta : 0 < etaSq) (bigM : ℝ)
    (pHat B : Fin N → ℝ) (r : Fin n → ℝ) (a b : Fin m → ℝ)
    (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (zBar : Fin n → Fin N → ℝ) :
    Convex ℝ
      (robustMIGPFixedAssocSet etaSq bigM pHat B r a b muTilde sigmaTilde rhoLo rhoHi zBar) := by
  intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht
  rcases hp₁ with ⟨hu1_le, hz_bin, hq1_le, hz_sum, hu1_sum, hcon1⟩
  rcases hp₂ with ⟨hu2_le, _, hq2_le, _, hu2_sum, hcon2⟩
  refine ⟨?_, hz_bin, ?_, hz_sum, ?_, ?_⟩
  · intro i j
    have hconv := (convexOn_exp.comp_linearMap
      (LinearMap.proj j ∘ₗ LinearMap.proj i ∘ₗ
        LinearMap.snd ℝ (Fin N → ℝ) (Fin n → Fin N → ℝ))).2
      (Set.mem_univ p₁) (Set.mem_univ p₂) ht₁ ht₂ ht
    simp only [Function.comp_apply, LinearMap.coe_comp, LinearMap.coe_proj, Function.eval,
      LinearMap.snd_apply, smul_eq_mul] at hconv
    calc Real.exp ((t₁ • p₁ + t₂ • p₂).2 i j)
        ≤ t₁ * Real.exp (p₁.2 i j) + t₂ * Real.exp (p₂.2 i j) := hconv
      _ ≤ t₁ * 1 + t₂ * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hu1_le i j) ht₁)
          (mul_le_mul_of_nonneg_left (hu2_le i j) ht₂)
      _ = 1 := by linarith
  · intro j
    have hconv := (convexOn_exp.comp_linearMap
      (LinearMap.proj j ∘ₗ LinearMap.fst ℝ (Fin N → ℝ) (Fin n → Fin N → ℝ))).2
      (Set.mem_univ p₁) (Set.mem_univ p₂) ht₁ ht₂ ht
    simp only [Function.comp_apply, LinearMap.coe_comp, LinearMap.coe_proj, Function.eval,
      LinearMap.fst_apply, smul_eq_mul] at hconv
    calc Real.exp ((t₁ • p₁ + t₂ • p₂).1 j)
        ≤ t₁ * Real.exp (p₁.1 j) + t₂ * Real.exp (p₂.1 j) := hconv
      _ ≤ t₁ * pHat j + t₂ * pHat j := add_le_add
          (mul_le_mul_of_nonneg_left (hq1_le j) ht₁)
          (mul_le_mul_of_nonneg_left (hq2_le j) ht₂)
      _ = pHat j := by
          have : t₁ * pHat j + t₂ * pHat j = (t₁ + t₂) * pHat j := by ring
          rw [this, ht, one_mul]
  · intro j
    have hsum_le : ∑ i : Fin n, Real.exp ((t₁ • p₁ + t₂ • p₂).2 i j) ≤
        ∑ i : Fin n, (t₁ * Real.exp (p₁.2 i j) + t₂ * Real.exp (p₂.2 i j)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hconv := (convexOn_exp.comp_linearMap
        (LinearMap.proj j ∘ₗ LinearMap.proj i ∘ₗ
          LinearMap.snd ℝ (Fin N → ℝ) (Fin n → Fin N → ℝ))).2
        (Set.mem_univ p₁) (Set.mem_univ p₂) ht₁ ht₂ ht
      simpa [Function.comp_apply, LinearMap.coe_comp, LinearMap.coe_proj, Function.eval,
        LinearMap.snd_apply, smul_eq_mul] using hconv
    calc ∑ i : Fin n, Real.exp ((t₁ • p₁ + t₂ • p₂).2 i j)
        ≤ ∑ i : Fin n, (t₁ * Real.exp (p₁.2 i j) + t₂ * Real.exp (p₂.2 i j)) := hsum_le
      _ = t₁ * (∑ i : Fin n, Real.exp (p₁.2 i j)) +
            t₂ * (∑ i : Fin n, Real.exp (p₂.2 i j)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ t₁ * 1 + t₂ * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hu1_sum j) ht₁)
          (mul_le_mul_of_nonneg_left (hu2_sum j) ht₂)
      _ = 1 := by linarith
  · intro i j l
    have hconv := (convexOn_robustConstraintVal heta muTilde sigmaTilde rhoLo rhoHi b i j l).2
      (Set.mem_univ p₁) (Set.mem_univ p₂) ht₁ ht₂ ht
    simp only [smul_eq_mul] at hconv
    set rhs := migpRhs B r a b i j l + bigM * zBar i j
    calc robustConstraintVal etaSq muTilde sigmaTilde rhoLo rhoHi b
            (t₁ • p₁ + t₂ • p₂).1 (t₁ • p₁ + t₂ • p₂).2 i j l
        ≤ t₁ * robustConstraintVal etaSq muTilde sigmaTilde rhoLo rhoHi b p₁.1 p₁.2 i j l +
            t₂ * robustConstraintVal etaSq muTilde sigmaTilde rhoLo rhoHi b p₂.1 p₂.2 i j l :=
          hconv
      _ ≤ t₁ * rhs + t₂ * rhs := add_le_add
          (mul_le_mul_of_nonneg_left (hcon1 i j l) ht₁)
          (mul_le_mul_of_nonneg_left (hcon2 i j l) ht₂)
      _ = rhs := by
          have : t₁ * rhs + t₂ * rhs = (t₁ + t₂) * rhs := by ring
          rw [this, ht, one_mul]

/-- **Remark 1 (Convexity of the objective $\sum_{j=1}^N e^{q_j}$)** on `(q, u)`. -/
theorem convexOn_migpPowerObj_prod :
    ConvexOn ℝ Set.univ
      (fun p : (Fin N → ℝ) × (Fin n → Fin N → ℝ) ↦ migpPowerObj p.1) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  simp only [migpPowerObj_def, smul_eq_mul]
  calc ∑ j : Fin N, Real.exp ((t₁ • p₁ + t₂ • p₂).1 j)
      ≤ ∑ j : Fin N, (t₁ * Real.exp (p₁.1 j) + t₂ * Real.exp (p₂.1 j)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hconv := (convexOn_exp.comp_linearMap
          (LinearMap.proj j ∘ₗ LinearMap.fst ℝ (Fin N → ℝ) (Fin n → Fin N → ℝ))).2
          (Set.mem_univ p₁) (Set.mem_univ p₂) ht₁ ht₂ ht
        simpa [Function.comp_apply, LinearMap.coe_comp, LinearMap.coe_proj, Function.eval,
          LinearMap.fst_apply, smul_eq_mul] using hconv
    _ = t₁ * (∑ j : Fin N, Real.exp (p₁.1 j)) +
          t₂ * (∑ j : Fin N, Real.exp (p₂.1 j)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end RobustMIGPConvexity

section IntendedDomainWitness

/-- Concrete 2-BS maximum power limits $\hat{P}_j = 10$ for the HetNet witness. -/
noncomputable def witnessPHat : Fin 2 → ℝ := fun _ ↦ 10

/-- Concrete 2-BS bandwidths $B_j = 20000$ Hz for the HetNet witness. -/
noncomputable def witnessB : Fin 2 → ℝ := fun _ ↦ 20000

/-- Concrete 2-user throughput requirements $r_i = 1$ bit/s for the HetNet witness. -/
noncomputable def witnessR : Fin 2 → ℝ := fun _ ↦ 1

/-- Concrete 1-piece power approximation multiplier $a_0 = 1/20$ for the HetNet witness. -/
noncomputable def witnessA : Fin 1 → ℝ := fun _ ↦ 1 / 20

/-- Concrete 1-piece power approximation exponent $b_0 = 1/2$ for the HetNet witness. -/
noncomputable def witnessBExp : Fin 1 → ℝ := fun _ ↦ 1 / 2

/-- Concrete decibel channel gain means $\tilde{\mu}_{ij} = 0$ for the HetNet witness. -/
noncomputable def witnessMuTilde : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0

/-- Concrete decibel channel gain standard deviations $\tilde{\sigma}_{ij} = 1$ for the witness. -/
noncomputable def witnessSigmaTilde : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Concrete lower uncertainty box bounds $\underline{\rho}_{ij} = -2$ for the witness. -/
noncomputable def witnessRhoLo : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ -2

/-- Concrete upper uncertainty box bounds $\overline{\rho}_{ij} = 2$ for the witness. -/
noncomputable def witnessRhoHi : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2

/-- Concrete candidate log-power variables $q_j = 0$ ($P_j = 1$) for the 2-BS, 2-user witness. -/
noncomputable def witnessQ : Fin 2 → ℝ := fun _ ↦ 0

/-- Concrete candidate log-bandwidth shares $u_{ij} = -\log 2$ ($x_{ij} = 1/2$) for the witness. -/
noncomputable def witnessU : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ -Real.log 2

/-- Concrete candidate complement binary association matrix $\bar{z}_{ij} = 1 - \delta_{ij}$. -/
noncomputable def witnessZBar : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1

/-- Verification that `witnessA`, `witnessBExp` form a valid piecewise power lower bound on the
operating SINR interval $[1/4, 15]$. -/
theorem witness_isPiecewisePowerLowerBound :
    IsPiecewisePowerLowerBound (Set.Icc (1 / 4 : ℝ) 15) witnessA witnessBExp := by
  intro s hs
  refine ⟨0, ?_⟩
  simp only [witnessA, witnessBExp]
  have h1s_le : 1 + s ≤ 16 := by linarith [hs.2]
  have hsqrt16 : √16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : (1 + s) ^ ((1 : ℝ) / 2) ≤ 4 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt h1s_le).trans_eq hsqrt16
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_quarter : (1 : ℝ) / 4 ≤ Real.logb 2 (1 + s) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ≤ (1 + s) ^ (4 : ℕ) := by
      have hge : (5 / 4 : ℝ) ≤ 1 + s := by linarith [hs.1]
      calc (2 : ℝ) ≤ (5 / 4 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (1 + s) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hge 4
    have hlog_pow : Real.log 2 ≤ (4 : ℝ) * Real.log (1 + s) := by
      have h4 : Real.log ((1 + s) ^ (4 : ℕ)) = (4 : ℝ) * Real.log (1 + s) := by
        rw [Real.log_pow]
        norm_num
      rw [← h4]
      exact Real.log_le_log (by norm_num) hpow
    linarith
  linarith

private lemma witness_dbScale_lt_one : dbScale < 1 := by
  rw [dbScale_def, div_lt_one (by norm_num)]
  have h10 : (10 : ℝ) < Real.exp 10 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (10 : ℝ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h10

private lemma witness_robustConstraintVal_lt_nine (i j : Fin 2) :
    robustConstraintVal 1 witnessMuTilde witnessSigmaTilde witnessRhoLo witnessRhoHi
      witnessBExp witnessQ witnessU i j 0 < 9 := by
  have hc_pos : 0 < dbScale := dbScale_pos
  have hc_lt : dbScale < 1 := witness_dbScale_lt_one
  have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hbeta_le :
      Real.exp (robustBeta witnessMuTilde witnessSigmaTilde witnessRhoLo
        witnessBExp witnessQ witnessU i j 0) ≤ 36 := by
    have harg : robustBeta witnessMuTilde witnessSigmaTilde witnessRhoLo
        witnessBExp witnessQ witnessU i j 0 = 2 * dbScale + Real.log 4 := by
      simp only [robustBeta_def, witnessMuTilde, witnessSigmaTilde, witnessRhoLo,
        witnessBExp, witnessQ, witnessU]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        ring
      linarith
    rw [harg, Real.exp_add, Real.exp_log (by norm_num)]
    have hexp2c : Real.exp (2 * dbScale) ≤ 9 := by
      calc Real.exp (2 * dbScale) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ (2 : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp1.le 2
        _ = 9 := by norm_num
    linarith
  have hzeta_le : ∀ k : Fin 2,
      Real.exp (robustZeta witnessMuTilde witnessSigmaTilde witnessRhoLo witnessRhoHi
        witnessBExp witnessQ witnessU i j k 0) ≤ 324 := by
    intro k
    have harg : robustZeta witnessMuTilde witnessSigmaTilde witnessRhoLo witnessRhoHi
        witnessBExp witnessQ witnessU i j k 0 = 4 * dbScale + Real.log 4 := by
      simp only [robustZeta_def, witnessMuTilde, witnessSigmaTilde, witnessRhoLo, witnessRhoHi,
        witnessBExp, witnessQ, witnessU]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        ring
      linarith
    rw [harg, Real.exp_add, Real.exp_log (by norm_num)]
    have hexp4c : Real.exp (4 * dbScale) ≤ 81 := by
      calc Real.exp (4 * dbScale) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ (4 : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp1.le 4
        _ = 81 := by norm_num
    linarith
  have hsum_erase : ∑ k ∈ Finset.univ.erase j,
      Real.exp (robustZeta witnessMuTilde witnessSigmaTilde witnessRhoLo witnessRhoHi
        witnessBExp witnessQ witnessU i j k 0) ≤ 324 := by
    have hcard : (Finset.univ.erase j).card ≤ 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    calc ∑ k ∈ Finset.univ.erase j,
          Real.exp (robustZeta witnessMuTilde witnessSigmaTilde witnessRhoLo witnessRhoHi
            witnessBExp witnessQ witnessU i j k 0)
        ≤ ∑ _k ∈ Finset.univ.erase j, (324 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hzeta_le k
      _ = ((Finset.univ.erase j).card : ℝ) * 324 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * 324 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
      _ = 324 := one_mul 324
  have hinner_pos : 0 < 1 * Real.exp (robustBeta witnessMuTilde witnessSigmaTilde witnessRhoLo
      witnessBExp witnessQ witnessU i j 0) +
      ∑ k ∈ Finset.univ.erase j,
        Real.exp (robustZeta witnessMuTilde witnessSigmaTilde witnessRhoLo witnessRhoHi
          witnessBExp witnessQ witnessU i j k 0) := by
    have h1 : 0 < Real.exp (robustBeta witnessMuTilde witnessSigmaTilde witnessRhoLo
        witnessBExp witnessQ witnessU i j 0) := Real.exp_pos _
    have h2 : 0 ≤ ∑ k ∈ Finset.univ.erase j,
        Real.exp (robustZeta witnessMuTilde witnessSigmaTilde witnessRhoLo witnessRhoHi
          witnessBExp witnessQ witnessU i j k 0) :=
      Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    linarith
  have hinner_lt_exp9 : 1 * Real.exp (robustBeta witnessMuTilde witnessSigmaTilde witnessRhoLo
      witnessBExp witnessQ witnessU i j 0) +
      ∑ k ∈ Finset.univ.erase j,
        Real.exp (robustZeta witnessMuTilde witnessSigmaTilde witnessRhoLo witnessRhoHi
          witnessBExp witnessQ witnessU i j k 0) < Real.exp 9 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp9 : (512 : ℝ) ≤ Real.exp 9 := by
      calc (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 9
        _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  rw [robustConstraintVal_def]
  exact (Real.log_lt_iff_lt_exp hinner_pos).mpr hinner_lt_exp9

private lemma witness_ten_lt_migpRhs (i j : Fin 2) :
    (10 : ℝ) < migpRhs witnessB witnessR witnessA witnessBExp i j 0 := by
  rw [migpRhs_def]
  simp only [witnessB, witnessR, witnessA, witnessBExp]
  have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog1000 : (5 : ℝ) < Real.log (20000 * (1 / 20) / 1) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    calc Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ (5 : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp1.le 5
      _ < 20000 * (1 / 20) / 1 := by norm_num
  linarith

/-- **Joint intended-domain non-vacuity (`Robust-MIGP`)**: `(witnessQ, witnessU, witnessZBar)` is
feasible for `(Robust-MIGP)` on the 2-BS, 2-user HetNet. -/
theorem witness_isRobustMIGPFeasible :
    IsRobustMIGPFeasible 1 100 witnessPHat witnessB witnessR witnessA witnessBExp
      witnessMuTilde witnessSigmaTilde witnessRhoLo witnessRhoHi
      witnessQ witnessU witnessZBar := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [witnessU, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · intro i j
    simp only [witnessZBar]
    split_ifs <;> simp
  · intro j
    simp [witnessQ, witnessPHat]
  · intro i
    fin_cases i <;> simp [witnessZBar, Fin.sum_univ_two] <;> norm_num
  · intro j
    simp only [witnessU, Fin.sum_univ_two, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · intro i j l
    fin_cases l
    change robustConstraintVal 1 witnessMuTilde witnessSigmaTilde witnessRhoLo witnessRhoHi
      witnessBExp witnessQ witnessU i j 0 ≤
      migpRhs witnessB witnessR witnessA witnessBExp i j 0 + 100 * witnessZBar i j
    have h1 := witness_robustConstraintVal_lt_nine i j
    have h2 := witness_ten_lt_migpRhs i j
    have hz : 0 ≤ 100 * witnessZBar i j := by
      simp only [witnessZBar]
      split_ifs <;> norm_num
    linarith

/-- **Joint intended-domain non-vacuity (`CC-MIGP`)**: on the product Gaussian probability space
`Fin 2 → ℝ`, `(witnessQ, witnessU, witnessZBar)` is feasible for `(CC-MIGP)` via Theorem 1. -/
theorem witness_isCCMIGPFeasible :
    let P : Fin 2 → Measure (Fin 2 → ℝ) := fun _ ↦ Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
    let ρ : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ j ω ↦ ω j
    let α : Fin 2 → ℝ := fun _ ↦ 1 - ∏ _j : Fin 2, gaussianBoxProb (-2) 2
    IsCCMIGPFeasible P 1 100 witnessPHat witnessB witnessR α witnessA witnessBExp
      (fun ω i k ↦ channelGainOfNorm (witnessMuTilde i k) (witnessSigmaTilde i k) (ρ i k ω))
      witnessQ witnessU witnessZBar := by
  intro P ρ α
  have hindep : ∀ i, iIndepFun (ρ i) (P i) :=
    fun _ ↦ ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hρ : ∀ i j, HasLaw (ρ i j) (gaussianReal 0 1) (P i) :=
    fun _ j ↦ (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 ↦ gaussianReal 0 1) j).hasLaw
  exact isCCMIGPFeasible_of_isRobustMIGPFeasible
    zero_lt_one (fun _ _ ↦ zero_le_one) hindep hρ
    (fun _ _ ↦ by dsimp [witnessRhoLo, witnessRhoHi]; norm_num)
    (fun i ↦ by simp [α, witnessRhoLo, witnessRhoHi])
    witness_isRobustMIGPFeasible

/-- **Joint intended-domain non-vacuity (`non-convex-OFDMA`)**: under unit nominal channel gains
$g_{ik} = 1$, the transformed solution $x_{ij} = e^{u_{ij}}$, $z_{ij} = 1 - \bar{z}_{ij}$,
$P_j = e^{q_j}$ is feasible for `(non-convex-OFDMA)`. -/
theorem witness_isNonconvexOFDMAFeasible :
    IsNonconvexOFDMAFeasible 1 witnessPHat witnessB witnessR (fun _ _ ↦ 1)
      (fun i j ↦ Real.exp (witnessU i j))
      (fun i j ↦ 1 - witnessZBar i j)
      (fun j ↦ Real.exp (witnessQ j)) := by
  have hdet : IsDeterministicMIGPFeasible 1 100 witnessPHat witnessB witnessR witnessA witnessBExp
      (fun _ _ ↦ 1) witnessQ witnessU witnessZBar := by
    have hrob := witness_isRobustMIGPFeasible
    rcases hrob with ⟨hu_le, hz_bin, hq_le, hz_sum, hu_sum, hcon⟩
    refine ⟨hu_le, hz_bin, hq_le, hz_sum, hu_sum, fun i j l ↦ ?_⟩
    have hle := migpConstraintVal_channelGainOfNorm_le_robustConstraintVal
      (etaSq := 1) (muTilde := witnessMuTilde) (sigmaTilde := witnessSigmaTilde)
      (rho := fun _ _ ↦ 0) (rhoLo := witnessRhoLo) (rhoHi := witnessRhoHi)
      (b := witnessBExp) (q := witnessQ) (u := witnessU) (i := i) (j := j) l
      zero_lt_one (fun _ ↦ zero_le_one) (by dsimp [witnessRhoLo]; norm_num)
      (fun _ _ ↦ by dsimp [witnessRhoHi]; norm_num)
    have hg1 :
        (fun i' k' ↦ channelGainOfNorm (witnessMuTilde i' k') (witnessSigmaTilde i' k') 0) =
        (fun _ _ ↦ (1 : ℝ)) := by
      ext i' k'
      simp [channelGainOfNorm_def, witnessMuTilde, witnessSigmaTilde]
    rw [hg1] at hle
    exact hle.trans (hcon i j l)
  have hsinr : ∀ i j, witnessZBar i j = 0 →
      sinr 1 (fun _ _ ↦ 1) (fun k ↦ Real.exp (witnessQ k)) i j ∈ Set.Icc (1 / 4 : ℝ) 15 := by
    intro i j _
    have hval : sinr 1 (fun _ _ ↦ 1) (fun k ↦ Real.exp (witnessQ k)) i j = 1 / 2 := by
      fin_cases j <;> simp [sinr_def, witnessQ] <;> norm_num
    rw [hval]
    constructor <;> norm_num
  exact isNonconvexOFDMAFeasible_of_isDeterministicMIGPFeasible
    zero_lt_one (fun _ _ ↦ zero_lt_one) (fun _ ↦ by dsimp [witnessB]; norm_num)
    (fun _ ↦ by dsimp [witnessR]; norm_num) (fun _ ↦ by dsimp [witnessA]; norm_num)
    (fun _ ↦ by dsimp [witnessBExp]; norm_num)
    witness_isPiecewisePowerLowerBound hsinr hdet

end IntendedDomainWitness

end Papers.arxiv_2411_05440
