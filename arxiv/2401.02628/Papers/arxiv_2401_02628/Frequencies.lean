module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Diophantine

/-!
# Frequency Conditions and Small-Divisor Witnesses for Nonlocal Plate Models

This module formalizes the damping parameter interval, Euclidean frequency magnitude bound,
Diophantine condition, Brjuno condition, and exponential small-divisor non-resonance condition
from Section 2 of Bochao Chen, Yixian Gao, Zhaosheng Feng, and Huiying Liu, *Quasi-periodic
response solutions of nonlinear plate models with nonlocal energy damping* (`arXiv:2401.02628v3`,
`main.tex` lines 242–272), together with concrete non-degenerate planar ($\nu = 2$) Diophantine
and Liouvillean frequency witnesses.

## Main declarations

- `dampingInterval`: the positive damping interval $\Lambda_\delta = [\delta / 2, \delta]$.
- `HasUnitFreqBound`, `HasUnitFreqBound.smul`: the Euclidean frequency bound
  $\sum_{i=1}^\nu \omega_i^2 \le 1$, contraction scaling, and Cauchy--Schwarz / $\ell^1$--$\ell^2$
  pairing bound `abs_freqPairing_le_intL1Norm`.
- `IsExpNonresonant`: the exponential non-resonance bound
  $\langle k, \omega \rangle \ne 0$ and
  $|\langle k, \omega \rangle|^{-1} \le \gamma e^{(\rho/M)|k|_1}$
  for all $k \in \mathbb{Z}^\nu \setminus \{0\}$.
- `IsDiophantineFreq`, `IsDiophantineFreq.smul`, `brjunoShellSet`, `brjunoShellMax`,
  `IsBrjunoFreq`, `IsLiouvilleanFreq`: Diophantine, Brjuno, and Liouvillean frequency classes
  and the implications Diophantine $\implies$ exponentially non-resonant
  (`IsDiophantineFreq.exists_isExpNonresonant`) and Diophantine $\implies$ Brjuno
  (`IsDiophantineFreq.isBrjunoFreq`).
- `diophantineFreqWitness`, `exists_scaled_diophantineFreqWitness`: explicit planar Diophantine
  frequency witness $(\frac{1}{2}, \frac{1}{2\sqrt{2}}) \in \mathbb{R}^2$ and contraction
  rescalings with arbitrarily small positive first coordinate.
- `liouvilleanFreqWitness`: explicit planar Liouvillean (non-Brjuno) frequency witness
  satisfying the unit norm bound and exponential non-resonance at $\rho_0 = 3 \ln 2$, $M = 3$,
  $\gamma = 32$, while violating exponential non-resonance at every shrunk strip width
  $\rho_n = (\frac{2}{3})^n \rho_0$ ($n \ge 1$).

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, Section 2, lines
242–272):
- Lines 242–245 ($\Lambda_\delta = [\delta/2, \delta]$): `dampingInterval`,
  `pos_of_mem_dampingInterval`, `nonempty_dampingInterval`.
- Lines 247–251 (`\label{f:bound}`, $|\omega|^2 = \sum_{k=1}^\nu \omega_k^2 \le 1$):
  `HasUnitFreqBound`, `HasUnitFreqBound.smul`, `hasUnitFreqBound_iff_norm_le_one`,
  `abs_freqPairing_le_intL1Norm`.
- Lines 252–257 (`\label{non-resonance0}`, Diophantine condition):
  `IsDiophantineFreq`, `IsDiophantineFreq.tau_pos_of_ne_zero`, `IsDiophantineFreq.smul`,
  `IsDiophantineFreq.inv_abs_freqPairing_le_max_one_intL1Norm`, `diophantineFreqWitness`,
  `exists_scaled_diophantineFreqWitness`.
- Lines 260–272 (weaker Brjuno and exponential non-resonance conditions):
  `IsExpNonresonant`, `IsExpNonresonant.abs_freqPairing_ge`,
  `IsExpNonresonant.linearIndependent_int`, `IsDiophantineFreq.exists_isExpNonresonant`,
  `brjunoShellSet`, `brjunoShellMax`, `IsBrjunoFreq`, `IsLiouvilleanFreq`,
  `IsDiophantineFreq.isBrjunoFreq`, `liouvilleanFreqWitness`,
  `isLiouvilleanFreq_liouvilleanFreqWitness`, `isExpNonresonant_liouvilleanFreqWitness`,
  `not_isExpNonresonant_liouvilleanFreqWitness_shrunk`.
-/

@[expose] public section

namespace Papers.arxiv_2401_02628

open Dynamics

open Filter Set
open scoped Topology

/-! ### Damping parameter interval $\Lambda_\delta$ -/

section DampingInterval

/-- The damping parameter interval $\Lambda_\delta = [\delta / 2, \delta] \subseteq \mathbb{R}$. -/
noncomputable def dampingInterval (δ : ℝ) : Set ℝ :=
  Set.Icc (δ / 2) δ

/-- Definitional formula for `dampingInterval`. -/
lemma dampingInterval_def (δ : ℝ) : dampingInterval δ = Set.Icc (δ / 2) δ := rfl

/-- Membership characterization for `dampingInterval`. -/
@[simp, grind =]
lemma mem_dampingInterval_iff {δ ε : ℝ} :
    ε ∈ dampingInterval δ ↔ δ / 2 ≤ ε ∧ ε ≤ δ := Set.mem_Icc

/-- Lower endpoint bound $\delta / 2 \le \varepsilon$ for $\varepsilon \in \Lambda_\delta$. -/
lemma half_le_of_mem_dampingInterval {δ ε : ℝ} (hε : ε ∈ dampingInterval δ) : δ / 2 ≤ ε := hε.1

/-- Upper endpoint bound $\varepsilon \le \delta$ for $\varepsilon \in \Lambda_\delta$. -/
lemma le_of_mem_dampingInterval {δ ε : ℝ} (hε : ε ∈ dampingInterval δ) : ε ≤ δ := hε.2

/-- Every damping parameter $\varepsilon \in \Lambda_\delta$ is strictly positive when
$\delta > 0$. -/
theorem pos_of_mem_dampingInterval {δ ε : ℝ} (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ) :
    0 < ε :=
  (half_pos hδ).trans_le hε.1

/-- The damping interval $\Lambda_\delta$ is nonempty whenever $\delta \ge 0$. -/
theorem nonempty_dampingInterval {δ : ℝ} (hδ : 0 ≤ δ) : (dampingInterval δ).Nonempty :=
  ⟨δ, mem_dampingInterval_iff.mpr ⟨by linarith, le_rfl⟩⟩

end DampingInterval

/-! ### Euclidean frequency magnitude constraint -/

section UnitFreqBound

/-- The unit Euclidean norm constraint $\sum_{i=1}^\nu \omega_i^2 \le 1$ on a frequency vector
$\omega \in \mathbb{R}^\nu$. -/
def HasUnitFreqBound {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) : Prop :=
  ∑ i : Fin ν, (ω.ofLp i) ^ 2 ≤ 1

/-- Definitional formula for `HasUnitFreqBound`. -/
lemma hasUnitFreqBound_def {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) :
    HasUnitFreqBound ω = (∑ i : Fin ν, (ω.ofLp i) ^ 2 ≤ 1) := rfl

/-- Equivalence between `HasUnitFreqBound` and `‖ω‖ ≤ 1`. -/
@[simp, grind =]
lemma hasUnitFreqBound_iff_norm_le_one {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} :
    HasUnitFreqBound ω ↔ ‖ω‖ ≤ 1 := by
  rw [hasUnitFreqBound_def, ← EuclideanSpace.real_norm_sq_eq ω]
  exact ⟨(sq_le_one_iff₀ (norm_nonneg ω)).mp, (sq_le_one_iff₀ (norm_nonneg ω)).mpr⟩

/-- Every coordinate of a frequency vector with `HasUnitFreqBound` has absolute value
at most $1$. -/
lemma abs_coord_le_one_of_hasUnitFreqBound {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (i : Fin ν) : |ω.ofLp i| ≤ 1 := by
  have hsq : (ω.ofLp i) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j : Fin ν ↦ (ω.ofLp j) ^ 2)
      (fun j _ ↦ sq_nonneg (ω.ofLp j)) (Finset.mem_univ i)).trans hω
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)

/-- When $\sum_{i=1}^\nu \omega_i^2 \le 1$, the pairing $|\langle k, \omega \rangle|$ is bounded
above by the integer lattice $\ell^1$-norm $|k|_1$ for every $k \in \mathbb{Z}^\nu$. -/
theorem abs_freqPairing_le_intL1Norm {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (k : Fin ν → ℤ) :
    |freqPairing k ω.ofLp| ≤ (intL1Norm k : ℝ) := by
  rw [freqPairing_def, cast_intL1Norm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le_one_of_hasUnitFreqBound hω i)

/-- Under `HasUnitFreqBound`, $|\langle k, \omega \rangle| \le \max(1, |k|_1)$ for all
$k \in \mathbb{Z}^\nu$. -/
theorem abs_freqPairing_le_max_one_intL1Norm {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (k : Fin ν → ℤ) :
    |freqPairing k ω.ofLp| ≤ max 1 (intL1Norm k : ℝ) :=
  (abs_freqPairing_le_intL1Norm hω k).trans (le_max_right 1 _)

/-- Contraction scaling $c \cdot \omega$ ($0 \le c \le 1$) preserves `HasUnitFreqBound`. -/
theorem HasUnitFreqBound.smul {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : HasUnitFreqBound (c • ω) := by
  rw [hasUnitFreqBound_iff_norm_le_one] at hω ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  exact (mul_le_mul_of_nonneg_left hω hc0).trans (by linarith)

end UnitFreqBound

/-! ### Exponential small-divisor non-resonance condition -/

section ExpNonresonant

/-- Exponential small-divisor non-resonance condition: for every nonzero $k \in \mathbb{Z}^\nu$,
$\langle k, \omega \rangle \ne 0$ and
$|\langle k, \omega \rangle|^{-1} \le \gamma \exp((\rho / M) |k|_1)$. -/
def IsExpNonresonant {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) (γ ρ M : ℝ) : Prop :=
  ∀ k : Fin ν → ℤ, k ≠ 0 →
    freqPairing k ω.ofLp ≠ 0 ∧
      (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * Real.exp ((ρ / M) * (intL1Norm k : ℝ))

/-- Definitional formula for `IsExpNonresonant`. -/
lemma isExpNonresonant_def {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) (γ ρ M : ℝ) :
    IsExpNonresonant ω γ ρ M =
      (∀ k : Fin ν → ℤ, k ≠ 0 →
        freqPairing k ω.ofLp ≠ 0 ∧
          (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * Real.exp ((ρ / M) * (intL1Norm k : ℝ))) := rfl

/-- Characterization of `IsExpNonresonant` via its defining small-divisor bound. -/
@[simp, grind =]
lemma isExpNonresonant_iff {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ ρ M : ℝ} :
    IsExpNonresonant ω γ ρ M ↔
      ∀ k : Fin ν → ℤ, k ≠ 0 →
        freqPairing k ω.ofLp ≠ 0 ∧
          (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * Real.exp ((ρ / M) * (intL1Norm k : ℝ)) := Iff.rfl

/-- Absence of resonances: $\langle k, \omega \rangle \ne 0$ for every $k \ne 0$. -/
theorem IsExpNonresonant.freqPairing_ne_zero {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ ρ M : ℝ}
    (hω : IsExpNonresonant ω γ ρ M) {k : Fin ν → ℤ} (hk : k ≠ 0) :
    freqPairing k ω.ofLp ≠ 0 := (hω k hk).1

/-- Exponential small-divisor upper bound on $|\langle k, \omega \rangle|^{-1}$ for $k \ne 0$. -/
theorem IsExpNonresonant.inv_abs_freqPairing_le {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ ρ M : ℝ}
    (hω : IsExpNonresonant ω γ ρ M) {k : Fin ν → ℤ} (hk : k ≠ 0) :
    (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * Real.exp ((ρ / M) * (intL1Norm k : ℝ)) := (hω k hk).2

/-- Quantitative lower bound $|\langle k, \omega \rangle| \ge (\gamma e^{(\rho / M)|k|_1})^{-1}$
for $k \ne 0$ when $\gamma > 0$. -/
theorem IsExpNonresonant.abs_freqPairing_ge {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ ρ M : ℝ}
    (hω : IsExpNonresonant ω γ ρ M) (hγ : 0 < γ) {k : Fin ν → ℤ} (hk : k ≠ 0) :
    (γ * Real.exp ((ρ / M) * (intL1Norm k : ℝ)))⁻¹ ≤ |freqPairing k ω.ofLp| :=
  (inv_le_comm₀ (mul_pos hγ (Real.exp_pos _)) (abs_pos.mpr (hω.freqPairing_ne_zero hk))).mpr
    (hω.inv_abs_freqPairing_le hk)

/-- Every exponentially non-resonant frequency vector has $\mathbb{Z}$-linearly independent
coordinates. -/
theorem IsExpNonresonant.linearIndependent_int {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ ρ M : ℝ}
    (hω : IsExpNonresonant ω γ ρ M) : LinearIndependent ℤ ω.ofLp := by
  rw [Fintype.linearIndependent_iff]
  intro k hk i
  by_contra hki
  apply hω.freqPairing_ne_zero (fun hk0 ↦ hki (congrFun hk0 i))
  rw [freqPairing_def]
  simpa [zsmul_eq_mul] using hk

/-- Monotonicity of `IsExpNonresonant` in the prefactor $\gamma$ and exponential rate $\rho / M$. -/
theorem IsExpNonresonant.mono {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ γ' ρ ρ' M M' : ℝ}
    (hω : IsExpNonresonant ω γ ρ M) (hγ : γ ≤ γ') (hγ' : 0 ≤ γ') (hrate : ρ / M ≤ ρ' / M') :
    IsExpNonresonant ω γ' ρ' M' := fun k hk ↦
  ⟨(hω k hk).1, ((hω k hk).2).trans <|
    mul_le_mul hγ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)))
      (Real.exp_nonneg _) hγ'⟩

/-- Monotonicity of `IsExpNonresonant` in $\gamma$ alone. -/
theorem IsExpNonresonant.mono_gamma {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ γ' ρ M : ℝ}
    (hω : IsExpNonresonant ω γ ρ M) (hγ : γ ≤ γ') : IsExpNonresonant ω γ' ρ M :=
  fun k hk ↦ ⟨(hω k hk).1,
    ((hω k hk).2).trans (mul_le_mul_of_nonneg_right hγ (Real.exp_nonneg _))⟩

/-- Monotonicity of `IsExpNonresonant` in the exponential rate $\rho / M$ when $\gamma \ge 0$. -/
theorem IsExpNonresonant.mono_rate {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ ρ ρ' M M' : ℝ}
    (hω : IsExpNonresonant ω γ ρ M) (hγ : 0 ≤ γ) (hrate : ρ / M ≤ ρ' / M') :
    IsExpNonresonant ω γ ρ' M' :=
  hω.mono le_rfl hγ hrate

end ExpNonresonant

/-! ### Diophantine, Brjuno, and Liouvillean frequency vectors -/

section FrequencyHierarchy

/-- Diophantine frequency condition on $\mathbb{R}^\nu$: $\gamma > 1$, $\tau > \nu - 1$, and for
all $k \in \mathbb{Z}^\nu \setminus \{0\}$, $\langle k, \omega \rangle \ne 0$ and
$|\langle k, \omega \rangle|^{-1} \le \gamma |k|_1^\tau$. -/
def IsDiophantineFreq {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) (γ τ : ℝ) : Prop :=
  1 < γ ∧ (ν : ℝ) - 1 < τ ∧ ∀ k : Fin ν → ℤ, k ≠ 0 →
    freqPairing k ω.ofLp ≠ 0 ∧ (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * (intL1Norm k : ℝ) ^ τ

/-- Definitional formula for `IsDiophantineFreq`. -/
lemma isDiophantineFreq_def {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) (γ τ : ℝ) :
    IsDiophantineFreq ω γ τ =
      (1 < γ ∧ (ν : ℝ) - 1 < τ ∧ ∀ k : Fin ν → ℤ, k ≠ 0 →
        freqPairing k ω.ofLp ≠ 0 ∧ (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * (intL1Norm k : ℝ) ^ τ) := rfl

/-- Characterization of `IsDiophantineFreq` via its defining small-divisor bound. -/
@[simp, grind =]
lemma isDiophantineFreq_iff {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ τ : ℝ} :
    IsDiophantineFreq ω γ τ ↔
      1 < γ ∧ (ν : ℝ) - 1 < τ ∧ ∀ k : Fin ν → ℤ, k ≠ 0 →
        freqPairing k ω.ofLp ≠ 0 ∧ (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * (intL1Norm k : ℝ) ^ τ :=
  Iff.rfl

/-- Absence of resonances: $\langle k, \omega \rangle \ne 0$ for every $k \ne 0$ under
`IsDiophantineFreq`. -/
theorem IsDiophantineFreq.freqPairing_ne_zero {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ τ : ℝ}
    (hω : IsDiophantineFreq ω γ τ) {k : Fin ν → ℤ} (hk : k ≠ 0) :
    freqPairing k ω.ofLp ≠ 0 :=
  (hω.2.2 k hk).1

/-- Polynomial small-divisor upper bound $|\langle k, \omega \rangle|^{-1} \le \gamma |k|_1^\tau$
for $k \ne 0$ under `IsDiophantineFreq`. -/
theorem IsDiophantineFreq.inv_abs_freqPairing_le {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ τ : ℝ}
    (hω : IsDiophantineFreq ω γ τ) {k : Fin ν → ℤ} (hk : k ≠ 0) :
    (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * (intL1Norm k : ℝ) ^ τ :=
  (hω.2.2 k hk).2

/-- Polynomial small-divisor upper bound in terms of $\max(1, |k|_1)$:
$|\langle k, \omega \rangle|^{-1} \le \gamma \max(1, |k|_1)^\tau$ for $k \ne 0$. -/
theorem IsDiophantineFreq.inv_abs_freqPairing_le_max_one_intL1Norm {ν : ℕ}
    {ω : EuclideanSpace ℝ (Fin ν)} {γ τ : ℝ} (hω : IsDiophantineFreq ω γ τ) {k : Fin ν → ℤ}
    (hk : k ≠ 0) :
    (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * max (1 : ℝ) (intL1Norm k : ℝ) ^ τ := by
  have hk1 : (1 : ℝ) ≤ intL1Norm k := by exact_mod_cast one_le_intL1Norm_iff.mpr hk
  simpa [max_eq_right hk1] using (hω.2.2 k hk).2

/-- The Diophantine exponent $\tau > \nu - 1$ is strictly positive whenever there exists a
nonzero mode $k \in \mathbb{Z}^\nu \setminus \{0\}$ (forcing $\nu \ge 1$). -/
lemma IsDiophantineFreq.tau_pos_of_ne_zero {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ τ : ℝ}
    (hω : IsDiophantineFreq ω γ τ) {k : Fin ν → ℤ} (hk : k ≠ 0) : 0 < τ := by
  have hν : 1 ≤ ν := by
    by_contra h0
    have hν0 : ν = 0 := by omega
    subst hν0
    exact hk (Subsingleton.elim k 0)
  have hν_cast : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  linarith [hω.2.1]

/-- Contraction scaling $c \cdot \omega$ ($0 < c \le 1$) preserves `IsDiophantineFreq` with
rescaled constant $\gamma / c$ and unchanged exponent $\tau$. -/
theorem IsDiophantineFreq.smul {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ τ c : ℝ}
    (hω : IsDiophantineFreq ω γ τ) (hc : 0 < c) (hc1 : c ≤ 1) :
    IsDiophantineFreq (c • ω) (γ / c) τ := by
  refine ⟨(one_lt_div hc).mpr (hc1.trans_lt hω.1), hω.2.1, fun k hk ↦ ?_⟩
  obtain ⟨hne, hle⟩ := hω.2.2 k hk
  have hofLp : (c • ω).ofLp = c • ω.ofLp := rfl
  rw [hofLp, freqPairing_smul_right]
  refine ⟨mul_ne_zero hc.ne' hne, ?_⟩
  rw [abs_mul, abs_of_pos hc, mul_inv]
  calc
    c⁻¹ * (|freqPairing k ω.ofLp|)⁻¹ ≤ c⁻¹ * (γ * (intL1Norm k : ℝ) ^ τ) :=
      mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc).le
    _ = (γ / c) * (intL1Norm k : ℝ) ^ τ := by rw [div_eq_mul_inv]; ring

/-- Bridge from `IsDiophantineFreq` to `Dynamics.IsDiophantineVector` when $\tau \ge 0$
(in particular whenever $\nu \ge 1$). -/
theorem IsDiophantineFreq.isDiophantineVector {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ τ : ℝ}
    (hω : IsDiophantineFreq ω γ τ) (hτ : 0 ≤ τ) : IsDiophantineVector ω.ofLp γ⁻¹ τ := by
  refine ⟨inv_pos.mpr (zero_lt_one.trans hω.1), hτ, fun k hk ↦ ?_⟩
  obtain ⟨hne, hle⟩ := hω.2.2 k hk
  have hk_pos : (0 : ℝ) < intL1Norm k := by exact_mod_cast intL1Norm_pos_iff.mpr hk
  have hinv := inv_anti₀ (inv_pos.mpr (abs_pos.mpr hne)) hle
  rwa [inv_inv, mul_inv, ← Real.rpow_neg hk_pos.le] at hinv

/-- Bridge from `Dynamics.IsDiophantineVector` with small-divisor constant $\gamma_0 > 0$ to
`IsDiophantineFreq` with constant $\gamma > 1$ satisfying $\gamma_0^{-1} \le \gamma$
and exponent $\tau > \nu - 1$. -/
theorem IsDiophantineVector.isDiophantineFreq {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)}
    {γ₀ γ τ : ℝ} (hω : IsDiophantineVector ω.ofLp γ₀ τ) (hγ1 : 1 < γ) (hγ : γ₀⁻¹ ≤ γ)
    (hτ : (ν : ℝ) - 1 < τ) : IsDiophantineFreq ω γ τ := by
  refine ⟨hγ1, hτ, fun k hk ↦ ⟨hω.freqPairing_ne_zero hk, ?_⟩⟩
  have hk_pos : (0 : ℝ) < intL1Norm k := by exact_mod_cast intL1Norm_pos_iff.mpr hk
  exact (hω.inv_abs_freqPairing_le hk).trans
    (mul_le_mul_of_nonneg_right hγ (Real.rpow_nonneg hk_pos.le τ))

/-- Every Diophantine frequency vector satisfies the exponential small-divisor non-resonance
condition for any $\rho > 0$ and $M > 0$, for a suitable constant $\gamma' > 1$. -/
theorem IsDiophantineFreq.exists_isExpNonresonant {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {γ τ : ℝ}
    (hω : IsDiophantineFreq ω γ τ) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M) :
    ∃ γ' > 1, IsExpNonresonant ω γ' ρ M := by
  have hγ : 1 < γ := hω.1
  have hβ : 0 < ρ / M := div_pos hρ hM
  by_cases hτ : τ ≤ 0
  · refine ⟨γ, hγ, fun k hk ↦ ⟨(hω.2.2 k hk).1, ((hω.2.2 k hk).2).trans ?_⟩⟩
    have hk1 : (1 : ℝ) ≤ intL1Norm k := by exact_mod_cast one_le_intL1Norm_iff.mpr hk
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_one_of_one_le_of_nonpos hk1 hτ).trans
        (Real.one_le_exp (mul_nonneg hβ.le (Nat.cast_nonneg _))))
      (zero_le_one.trans hγ.le)
  · push Not at hτ
    let C : ℝ := max 1 ((τ / (Real.exp 1 * (ρ / M))) ^ τ)
    refine ⟨γ * C, one_lt_mul_of_lt_of_le hγ (le_max_left _ _), fun k hk ↦ ?_⟩
    obtain ⟨hne, hle⟩ := hω.2.2 k hk
    refine ⟨hne, hle.trans ?_⟩
    have hk_pos : (0 : ℝ) < intL1Norm k := by exact_mod_cast intL1Norm_pos_iff.mpr hk
    have hmul := mul_le_mul_of_nonneg_right
      ((rpow_mul_exp_neg_le hτ.le hβ hk_pos).trans (le_max_right 1 _))
      (Real.exp_nonneg ((ρ / M) * (intL1Norm k : ℝ)))
    rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    nlinarith [Real.exp_pos ((ρ / M) * (intL1Norm k : ℝ))]

/-- The dyadic shell $\{k \in \mathbb{Z}^\nu : 0 < |k|_1 \le 2^m\}$ used in the Brjuno condition,
constructed as a genuine finite set inside the box $[-2^m, 2^m]^\nu$. -/
def brjunoShellSet (ν : ℕ) (m : ℕ) : Finset (Fin ν → ℤ) :=
  (Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc (-(2 ^ m : ℤ)) (2 ^ m : ℤ)).filter
    fun k ↦ 0 < intL1Norm k ∧ intL1Norm k ≤ 2 ^ m

/-- Definitional formula for `brjunoShellSet`. -/
lemma brjunoShellSet_def (ν : ℕ) (m : ℕ) :
    brjunoShellSet ν m =
      (Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc (-(2 ^ m : ℤ)) (2 ^ m : ℤ)).filter
        (fun k ↦ 0 < intL1Norm k ∧ intL1Norm k ≤ 2 ^ m) := rfl

/-- Membership in `brjunoShellSet` holds if and only if $0 < |k|_1 \le 2^m$. -/
@[simp, grind =]
lemma mem_brjunoShellSet_iff {ν m : ℕ} {k : Fin ν → ℤ} :
    k ∈ brjunoShellSet ν m ↔ 0 < intL1Norm k ∧ intL1Norm k ≤ 2 ^ m := by
  rw [brjunoShellSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have hi_nat : (k i).natAbs ≤ 2 ^ m :=
    (Finset.single_le_sum (f := fun j : Fin ν ↦ (k j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h.2
  have hi_abs : |k i| ≤ (2 ^ m : ℤ) := by
    simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hi_nat
  exact Finset.mem_Icc.mpr (abs_le.mp hi_abs)

private lemma intL1Norm_single_zero_one {ν : ℕ} (hν : 1 ≤ ν) :
    intL1Norm (Pi.single (⟨0, hν⟩ : Fin ν) (1 : ℤ)) = 1 := by
  classical
  rw [intL1Norm_def, Fintype.sum_eq_single (⟨0, hν⟩ : Fin ν)]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

/-- For $\nu \ge 1$, the first standard basis vector $e_0 \in \mathbb{Z}^\nu$ belongs to every
Brjuno shell `brjunoShellSet ν m`. -/
lemma single_zero_mem_brjunoShellSet {ν : ℕ} (hν : 1 ≤ ν) (m : ℕ) :
    Pi.single (⟨0, hν⟩ : Fin ν) (1 : ℤ) ∈ brjunoShellSet ν m := by
  rw [mem_brjunoShellSet_iff, intL1Norm_single_zero_one hν]
  exact ⟨Nat.one_pos, Nat.one_le_two_pow⟩

/-- Every Brjuno shell `brjunoShellSet ν m` is nonempty when $\nu \ge 1$. -/
theorem nonempty_brjunoShellSet {ν : ℕ} (hν : 1 ≤ ν) (m : ℕ) :
    (brjunoShellSet ν m).Nonempty :=
  ⟨Pi.single ⟨0, hν⟩ 1, single_zero_mem_brjunoShellSet hν m⟩

/-- The $m$-th Brjuno shell maximum $\max_{0 < |k|_1 \le 2^m} \ln(|\langle k, \omega \rangle|^{-1})$
for $\omega \in \mathbb{R}^\nu$ (equal to $0$ when $\nu = 0$). -/
noncomputable def brjunoShellMax {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) (m : ℕ) : ℝ :=
  if h : (brjunoShellSet ν m).Nonempty then
    (brjunoShellSet ν m).sup' h (fun k ↦ Real.log ((|freqPairing k ω.ofLp|)⁻¹))
  else 0

/-- Definitional formula for `brjunoShellMax`. -/
lemma brjunoShellMax_def {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) (m : ℕ) :
    brjunoShellMax ω m =
      if h : (brjunoShellSet ν m).Nonempty then
        (brjunoShellSet ν m).sup' h (fun k ↦ Real.log ((|freqPairing k ω.ofLp|)⁻¹))
      else 0 := rfl

/-- Any mode $k$ in the $m$-th Brjuno shell satisfies
$\ln(|\langle k, \omega \rangle|^{-1}) \le \mathrm{brjunoShellMax}\,\omega\,m$. -/
lemma log_inv_abs_freqPairing_le_brjunoShellMax {ν m : ℕ} {ω : EuclideanSpace ℝ (Fin ν)}
    {k : Fin ν → ℤ} (hk : k ∈ brjunoShellSet ν m) :
    Real.log ((|freqPairing k ω.ofLp|)⁻¹) ≤ brjunoShellMax ω m := by
  have hne : (brjunoShellSet ν m).Nonempty := ⟨k, hk⟩
  simp only [brjunoShellMax_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun l ↦ Real.log ((|freqPairing l ω.ofLp|)⁻¹)) hk

/-- Upper bound criterion for `brjunoShellMax` when $\nu \ge 1$. -/
lemma brjunoShellMax_le_of_forall {ν m : ℕ} (hν : 1 ≤ ν) {ω : EuclideanSpace ℝ (Fin ν)} {B : ℝ}
    (hB : ∀ k ∈ brjunoShellSet ν m, Real.log ((|freqPairing k ω.ofLp|)⁻¹) ≤ B) :
    brjunoShellMax ω m ≤ B := by
  have hne := nonempty_brjunoShellSet hν m
  simp only [brjunoShellMax_def, hne, ↓reduceDIte]
  exact Finset.sup'_le hne _ hB

/-- Nonnegativity of `brjunoShellMax` when $\nu \ge 1$, $\omega$ satisfies the unit norm
bound, and $\omega$ is non-resonant. -/
theorem brjunoShellMax_nonneg_of_hasUnitFreqBound {ν : ℕ} (hν : 1 ≤ ν)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hnr : ∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0) (m : ℕ) :
    0 ≤ brjunoShellMax ω m := by
  let k₀ : Fin ν → ℤ := Pi.single ⟨0, hν⟩ 1
  have hk₀_mem : k₀ ∈ brjunoShellSet ν m := single_zero_mem_brjunoShellSet hν m
  have hk₀_ne : k₀ ≠ 0 := intL1Norm_pos_iff.mp (mem_brjunoShellSet_iff.mp hk₀_mem).1
  have hle1 : |freqPairing k₀ ω.ofLp| ≤ 1 := by
    simpa [k₀, intL1Norm_single_zero_one hν] using abs_freqPairing_le_intL1Norm hω k₀
  have hone_le : 1 ≤ (|freqPairing k₀ ω.ofLp|)⁻¹ :=
    (one_le_inv₀ (abs_pos.mpr (hnr k₀ hk₀_ne))).mpr hle1
  exact (Real.log_nonneg hone_le).trans (log_inv_abs_freqPairing_le_brjunoShellMax hk₀_mem)

/-- Brjuno frequency condition: $\omega$ is non-resonant ($\langle k, \omega \rangle \ne 0$ for
all $k \ne 0$) and
$\sum_{m=0}^\infty 2^{-m} \max_{0 < |k|_1 \le 2^m} \ln(|\langle k, \omega \rangle|^{-1})$
converges. -/
def IsBrjunoFreq {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) : Prop :=
  (∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0) ∧
    Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * brjunoShellMax ω m

/-- Definitional formula for `IsBrjunoFreq`. -/
lemma isBrjunoFreq_def {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) :
    IsBrjunoFreq ω =
      ((∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0) ∧
        Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * brjunoShellMax ω m) := rfl

/-- Characterization of `IsBrjunoFreq`. -/
@[simp, grind =]
lemma isBrjunoFreq_iff {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} :
    IsBrjunoFreq ω ↔
      (∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0) ∧
        Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * brjunoShellMax ω m := Iff.rfl

/-- Liouvillean frequency condition: $\omega$ is non-resonant ($\langle k, \omega \rangle \ne 0$
for all $k \ne 0$) and fails the Brjuno condition. -/
def IsLiouvilleanFreq {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) : Prop :=
  (∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0) ∧ ¬ IsBrjunoFreq ω

/-- Definitional formula for `IsLiouvilleanFreq`. -/
lemma isLiouvilleanFreq_def {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) :
    IsLiouvilleanFreq ω =
      ((∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0) ∧ ¬ IsBrjunoFreq ω) := rfl

/-- Characterization of `IsLiouvilleanFreq`. -/
@[simp, grind =]
lemma isLiouvilleanFreq_iff {ν : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} :
    IsLiouvilleanFreq ω ↔
      (∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0) ∧ ¬ IsBrjunoFreq ω := Iff.rfl

private lemma nat_cast_le_two_mul_three_halves_pow (m : ℕ) :
    (m : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ m := by
  suffices h : (m : ℝ) + 2 ≤ 2 * (3 / 2 : ℝ) ^ m by linarith
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc
      ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
      _ ≤ (3 / 2 : ℝ) * ((m : ℝ) + 2) := by linarith
      _ ≤ (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ m) := by linarith
      _ = 2 * (3 / 2 : ℝ) ^ (m + 1) := by ring

/-- Every Diophantine frequency vector in dimension $\nu \ge 1$ is Brjuno. -/
theorem IsDiophantineFreq.isBrjunoFreq {ν : ℕ} (hν : 1 ≤ ν) {ω : EuclideanSpace ℝ (Fin ν)}
    {γ τ : ℝ} (hω : IsDiophantineFreq ω γ τ) : IsBrjunoFreq ω := by
  refine ⟨fun k hk ↦ (hω.2.2 k hk).1, ?_⟩
  have hγ : 0 < γ := zero_lt_one.trans hω.1
  have hτ_pos : 0 < τ := by
    have hν_cast : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    linarith [hω.2.1]
  let k₀ : Fin ν → ℤ := Pi.single ⟨0, hν⟩ 1
  let c₀ : ℝ := |Real.log ((|freqPairing k₀ ω.ofLp|)⁻¹)|
  have hshell_abs :
      ∀ m : ℕ, |brjunoShellMax ω m| ≤ c₀ + Real.log γ + (m : ℝ) * (τ * Real.log 2) := by
    intro m
    have hlow : -c₀ ≤ brjunoShellMax ω m :=
      (neg_abs_le _).trans
        (log_inv_abs_freqPairing_le_brjunoShellMax (single_zero_mem_brjunoShellSet hν m))
    have hhigh : brjunoShellMax ω m ≤ Real.log γ + (m : ℝ) * (τ * Real.log 2) := by
      refine brjunoShellMax_le_of_forall hν fun k hk ↦ ?_
      obtain ⟨hk_pos_nat, hk_le⟩ := mem_brjunoShellSet_iff.mp hk
      obtain ⟨hne, hinv_le⟩ := hω.2.2 k (intL1Norm_pos_iff.mp hk_pos_nat)
      have hk_le_real : (intL1Norm k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk_le
      have hbound : (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * ((2 : ℝ) ^ m) ^ τ :=
        hinv_le.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le_real hτ_pos.le) hγ.le)
      calc
        Real.log ((|freqPairing k ω.ofLp|)⁻¹)
          ≤ Real.log (γ * ((2 : ℝ) ^ m) ^ τ) :=
            Real.log_le_log (inv_pos.mpr (abs_pos.mpr hne)) hbound
        _ = Real.log γ + (m : ℝ) * (τ * Real.log 2) := by
            rw [Real.log_mul hγ.ne' (Real.rpow_pos_of_pos (by positivity) τ).ne',
              Real.log_rpow (by positivity), Real.log_pow]
            ring
    have hc₀ : 0 ≤ c₀ := abs_nonneg _
    have hlogγ : 0 ≤ Real.log γ := Real.log_nonneg hω.1.le
    have hm_term : 0 ≤ (m : ℝ) * (τ * Real.log 2) :=
      mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hτ_pos.le (Real.log_nonneg one_le_two))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgeom1 : Summable (fun m : ℕ ↦ (c₀ + Real.log γ) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgeom2 : Summable (fun m : ℕ ↦ (2 * (τ * Real.log 2)) * (3 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded (hgeom1.add hgeom2) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ m)]
  have hm_pow : (1 / 2 : ℝ) ^ m * (m : ℝ) ≤ 2 * (3 / 4 : ℝ) ^ m := by
    calc
      (1 / 2 : ℝ) ^ m * (m : ℝ) ≤ (1 / 2 : ℝ) ^ m * (2 * (3 / 2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (nat_cast_le_two_mul_three_halves_pow m) (by positivity)
      _ = 2 * ((1 / 2 : ℝ) * (3 / 2 : ℝ)) ^ m := by rw [mul_pow]; ring
      _ = 2 * (3 / 4 : ℝ) ^ m := by norm_num
  have h1 := mul_le_mul_of_nonneg_left (hshell_abs m) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ m)
  have h2 := mul_le_mul_of_nonneg_right hm_pow (mul_nonneg hτ_pos.le (Real.log_nonneg one_le_two))
  linarith

end FrequencyHierarchy

/-! ### Planar Diophantine witness $(\frac{1}{2}, \frac{1}{2\sqrt{2}})$ -/

section DiophantineWitness

/-- Concrete planar ($\nu = 2$) Diophantine frequency vector
$(\frac{1}{2}, \frac{1}{2\sqrt{2}}) \in \mathbb{R}^2$. -/
noncomputable def diophantineFreqWitness : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / (2 * Real.sqrt 2)]

/-- Definitional formula for `diophantineFreqWitness`. -/
lemma diophantineFreqWitness_def :
    diophantineFreqWitness = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / (2 * Real.sqrt 2)] := rfl

/-- `diophantineFreqWitness` satisfies the Euclidean norm bound
$\sum_{i=1}^2 \omega_i^2 = \frac{3}{8} \le 1$. -/
theorem hasUnitFreqBound_diophantineFreqWitness :
    HasUnitFreqBound diophantineFreqWitness := by
  rw [hasUnitFreqBound_def, diophantineFreqWitness_def, Fin.sum_univ_two]
  have h2 : (1 / (2 * Real.sqrt 2)) ^ 2 = (1 / 8 : ℝ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Underlying $(\frac{1}{8}, 1)$-Diophantine small-divisor property of
`diophantineFreqWitness`, derived from `Dynamics.isDiophantineVector_one_sqrt_two`. -/
theorem isDiophantineVector_diophantineFreqWitness :
    IsDiophantineVector diophantineFreqWitness.ofLp (1 / 8) 1 := by
  have hswap : IsDiophantineVector ![Real.sqrt 2, 1] (1 / 2) 1 := by
    rw [show (![Real.sqrt 2, 1] : Fin 2 → ℝ) = ![1, Real.sqrt 2] ∘ Equiv.swap 0 1 from
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)]
    exact (isDiophantineVector_comp_equiv_iff (Equiv.swap (0 : Fin 2) 1)).mpr
      isDiophantineVector_one_sqrt_two
  have hc_pos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
  have hsmul := hswap.smul hc_pos.ne'
  have hvec : (1 / (2 * Real.sqrt 2) : ℝ) • ![Real.sqrt 2, 1] = diophantineFreqWitness.ofLp := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, by simp [diophantineFreqWitness_def]⟩)
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [diophantineFreqWitness_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp [hsqrt_ne]
  rw [hvec, abs_of_pos hc_pos] at hsmul
  have hsqrt_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hγ_le : (1 / 8 : ℝ) ≤ 1 / (2 * Real.sqrt 2) * (1 / 2) := by
    calc
      (1 / 8 : ℝ) ≤ 1 / (4 * Real.sqrt 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 1 / (2 * Real.sqrt 2) * (1 / 2) := by ring
  exact hsmul.mono (by norm_num) hγ_le le_rfl

/-- `diophantineFreqWitness` is $(8, \frac{3}{2})$-Diophantine in the sense of
`IsDiophantineFreq`. -/
theorem isDiophantineFreq_diophantineFreqWitness :
    IsDiophantineFreq diophantineFreqWitness 8 (3 / 2) :=
  IsDiophantineVector.isDiophantineFreq
    (isDiophantineVector_diophantineFreqWitness.mono
      (by norm_num : (0 : ℝ) < 1 / 8) le_rfl (by norm_num : (1 : ℝ) ≤ 3 / 2))
    (by norm_num) (by norm_num) (by norm_num)

/-- `diophantineFreqWitness` satisfies the exponential non-resonance condition with
$\gamma = 8$, $\rho = 3$, and $M = 3$. -/
theorem isExpNonresonant_diophantineFreqWitness :
    IsExpNonresonant diophantineFreqWitness 8 3 3 := by
  intro k hk
  have hdio := isDiophantineVector_diophantineFreqWitness
  refine ⟨hdio.freqPairing_ne_zero hk, ?_⟩
  have hinv := hdio.inv_abs_freqPairing_le hk
  rw [Real.rpow_one] at hinv
  have hexp : (intL1Norm k : ℝ) ≤ Real.exp ((3 / 3 : ℝ) * (intL1Norm k : ℝ)) := by
    simpa using (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (intL1Norm k : ℝ))
  linarith

/-- For any positive threshold `bound > 0`, rescaling `diophantineFreqWitness` yields a planar
($\nu = 2$) frequency vector $\omega$ and Diophantine constant $\gamma > 1$ satisfying
`HasUnitFreqBound ω`, `IsDiophantineFreq ω γ (3 / 2)`, $0 < \omega_0$, and
$\omega_0 \le \min(\frac{1}{2}, \mathrm{bound})$. -/
theorem exists_scaled_diophantineFreqWitness (bound : ℝ) (hbound : 0 < bound) :
    ∃ (ω : EuclideanSpace ℝ (Fin 2)) (γ : ℝ), 1 < γ ∧ HasUnitFreqBound ω ∧
      IsDiophantineFreq ω γ (3 / 2) ∧ 0 < ω.ofLp 0 ∧ ω.ofLp 0 ≤ min (1 / 2) bound := by
  let c : ℝ := min 1 (2 * bound)
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hc_le_one : c ≤ 1 := min_le_left 1 (2 * bound)
  have hc_le_two_bound : c ≤ 2 * bound := min_le_right 1 (2 * bound)
  have hdio : IsDiophantineFreq (c • diophantineFreqWitness) (8 / c) (3 / 2) :=
    isDiophantineFreq_diophantineFreqWitness.smul hc_pos hc_le_one
  have hfst : (c • diophantineFreqWitness).ofLp 0 = c * (1 / 2) := by
    simp [diophantineFreqWitness_def]
  refine ⟨c • diophantineFreqWitness, 8 / c, hdio.1,
    hasUnitFreqBound_diophantineFreqWitness.smul hc_pos.le hc_le_one, hdio, ?_, ?_⟩
  · rw [hfst]; positivity
  · rw [hfst]
    exact le_min (by linarith) (by linarith)

end DiophantineWitness

/-! ### Planar Liouvillean witness and strip-shrinking small-divisor counterexample -/

section LiouvilleanWitness

/-- Rapidly growing lacunary dyadic exponent sequence: $e_0 = 3$ and
$e_{r+1} = 2^{e_r} + \sum_{j=0}^r 2^{e_r - e_j}$. -/
def liouvExp : ℕ → ℕ
  | 0 => 3
  | r + 1 =>
      2 ^ liouvExp r +
        (Finset.range (r + 1)).attach.sum fun j ↦ 2 ^ (liouvExp r - liouvExp j.1)
termination_by n => n
decreasing_by
  · simp_wf
  · simp_wf
    have hj : j.1 < r + 1 := Finset.mem_range.mp j.2
    omega

/-- Initial value $e_0 = 3$ of `liouvExp`. -/
@[simp, grind =]
lemma liouvExp_zero : liouvExp 0 = 3 := by simp [liouvExp]

/-- Recurrence formula $e_{r+1} = 2^{e_r} + \sum_{j=0}^r 2^{e_r - e_j}$ for `liouvExp`. -/
lemma liouvExp_succ (r : ℕ) :
    liouvExp (r + 1) =
      2 ^ liouvExp r + ∑ j ∈ Finset.range (r + 1), 2 ^ (liouvExp r - liouvExp j) := by
  rw [liouvExp]
  congr 1
  exact Finset.sum_attach (Finset.range (r + 1)) fun j ↦ 2 ^ (liouvExp r - liouvExp j)

/-- Super-exponential growth lower bound $2^{e_r} < e_{r+1}$ for `liouvExp`. -/
theorem two_pow_liouvExp_lt_succ (r : ℕ) : 2 ^ liouvExp r < liouvExp (r + 1) := by
  rw [liouvExp_succ]
  refine Nat.lt_add_of_pos_right ?_
  rw [Finset.sum_range_succ]
  simp

/-- Strict monotonicity of `liouvExp`. -/
theorem strictMono_liouvExp : StrictMono liouvExp :=
  strictMono_nat_of_lt_succ fun r ↦
    (Nat.lt_two_pow_self (n := liouvExp r)).trans (two_pow_liouvExp_lt_succ r)

private lemma three_add_le_liouvExp (r : ℕ) : 3 + r ≤ liouvExp r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlt : liouvExp r < liouvExp (r + 1) := strictMono_liouvExp (Nat.lt_add_one r)
    omega

private lemma liouvExp_one : liouvExp 1 = 9 := by
  rw [liouvExp_succ]
  norm_num

private lemma sum_range_two_pow_lt (n : ℕ) : ∑ m ∈ Finset.range n, 2 ^ m < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega

/-- Upper bound $e_{r+1} \le 2 \cdot 2^{e_r}$ on consecutive terms of `liouvExp`. -/
theorem liouvExp_succ_le_two_mul_two_pow (r : ℕ) : liouvExp (r + 1) ≤ 2 * 2 ^ liouvExp r := by
  rw [liouvExp_succ, two_mul]
  refine Nat.add_le_add_left ?_ _
  let f : ℕ → ℕ := fun j ↦ liouvExp r - liouvExp j
  have hinj : Set.InjOn f (Finset.range (r + 1)) := by
    intro i hi j hj hij
    have hi_le := strictMono_liouvExp.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hj_le := strictMono_liouvExp.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact strictMono_liouvExp.injective (by dsimp only [f] at hij; omega)
  have hsub : (Finset.range (r + 1)).image f ⊆ Finset.range (liouvExp r) := by
    rintro m hm
    rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
    have hj0 := three_add_le_liouvExp j
    have hr0 := three_add_le_liouvExp r
    exact Finset.mem_range.mpr (by dsimp only [f]; omega)
  exact (Finset.sum_image (f := fun m ↦ 2 ^ m) hinj).symm.le.trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _).trans
      (sum_range_two_pow_lt (liouvExp r)).le)

/-- Lacunary Liouville-type real constant $\alpha = \sum_{r=0}^\infty 2^{-e_r}$. -/
noncomputable def liouvAlpha : ℝ := ∑' r : ℕ, (1 / 2 : ℝ) ^ liouvExp r

/-- Definitional formula for `liouvAlpha`. -/
lemma liouvAlpha_def : liouvAlpha = ∑' r : ℕ, (1 / 2 : ℝ) ^ liouvExp r := rfl

private lemma summable_liouvAlpha_terms : Summable fun r : ℕ ↦ (1 / 2 : ℝ) ^ liouvExp r :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun r ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (strictMono_liouvExp.id_le r))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma liouvAlpha_pos : 0 < liouvAlpha :=
  Summable.tsum_pos summable_liouvAlpha_terms (fun _ ↦ by positivity) 0 (by positivity)

private lemma liouvAlpha_le_one_fourth : liouvAlpha ≤ 1 / 4 := by
  rw [liouvAlpha_def]
  have hmaj : Summable fun r : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ r :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∑' r : ℕ, (1 / 2 : ℝ) ^ liouvExp r ≤ ∑' r : ℕ, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ r := by
    refine Summable.tsum_le_tsum (fun r ↦ ?_) summable_liouvAlpha_terms hmaj
    calc
      (1 / 2 : ℝ) ^ liouvExp r ≤ (1 / 2 : ℝ) ^ (3 + r) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (three_add_le_liouvExp r)
      _ = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ r := by rw [pow_add]; norm_num
  rw [tsum_mul_left, tsum_geometric_two] at hle
  linarith

/-- Concrete planar ($\nu = 2$) Liouvillean frequency witness
$(\frac{1}{2}\alpha, -\frac{1}{2}) \in \mathbb{R}^2$. -/
noncomputable def liouvilleanFreqWitness : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 2 : ℝ) * liouvAlpha, -1 / 2]

/-- Definitional formula for `liouvilleanFreqWitness`. -/
lemma liouvilleanFreqWitness_def :
    liouvilleanFreqWitness = WithLp.toLp 2 ![(1 / 2 : ℝ) * liouvAlpha, -1 / 2] := rfl

/-- `liouvilleanFreqWitness` satisfies the unit Euclidean norm constraint
$\sum_{i=1}^2 \omega_i^2 \le 1$. -/
theorem hasUnitFreqBound_liouvilleanFreqWitness : HasUnitFreqBound liouvilleanFreqWitness := by
  rw [hasUnitFreqBound_def, liouvilleanFreqWitness_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [liouvAlpha_pos.le, liouvAlpha_le_one_fourth]

/-- Integer resonant-approximant mode sequence
$k^{(r)} = (2^{e_r}, \sum_{j=0}^r 2^{e_r - e_j}) \in \mathbb{Z}^2$ for
`liouvilleanFreqWitness`. -/
def liouvMode (r : ℕ) : Fin 2 → ℤ :=
  ![(2 ^ liouvExp r : ℤ), ∑ j ∈ Finset.range (r + 1), (2 ^ (liouvExp r - liouvExp j) : ℤ)]

/-- Definitional formula for `liouvMode`. -/
lemma liouvMode_def (r : ℕ) :
    liouvMode r =
      ![(2 ^ liouvExp r : ℤ),
        ∑ j ∈ Finset.range (r + 1), (2 ^ (liouvExp r - liouvExp j) : ℤ)] := rfl

/-- Every mode `liouvMode r` is nonzero. -/
theorem liouvMode_ne_zero (r : ℕ) : liouvMode r ≠ 0 := fun h0 ↦
  pow_ne_zero (liouvExp r) (by decide : (2 : ℤ) ≠ 0) (by simpa [liouvMode_def] using congrFun h0 0)

/-- The lattice $\ell^1$-norm of `liouvMode r` equals $e_{r+1}$. -/
theorem intL1Norm_liouvMode (r : ℕ) : intL1Norm (liouvMode r) = liouvExp (r + 1) := by
  rw [intL1Norm_def, Fin.sum_univ_two, liouvExp_succ, liouvMode_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : ((2 : ℤ) ^ liouvExp r).natAbs = 2 ^ liouvExp r := by
    rw [← Nat.cast_ofNat, ← Nat.cast_pow, Int.natAbs_natCast]
  have hcast :
      (∑ j ∈ Finset.range (r + 1), (2 : ℤ) ^ (liouvExp r - liouvExp j)) =
        ((∑ j ∈ Finset.range (r + 1), 2 ^ (liouvExp r - liouvExp j) : ℕ) : ℤ) := by
    push_cast; rfl
  rw [h0, hcast, Int.natAbs_natCast]

private noncomputable def liouvPrefix (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ liouvExp j

private noncomputable def liouvTail (r : ℕ) : ℝ :=
  ∑' m : ℕ, (1 / 2 : ℝ) ^ liouvExp (m + (r + 1))

private lemma liouvAlpha_eq_prefix_add_tail (r : ℕ) :
    liouvAlpha = liouvPrefix r + liouvTail r :=
  (summable_liouvAlpha_terms.sum_add_tsum_nat_add (r + 1)).symm

private lemma two_pow_mul_liouvPrefix (r : ℕ) :
    (2 : ℝ) ^ liouvExp r * liouvPrefix r =
      ((∑ j ∈ Finset.range (r + 1), 2 ^ (liouvExp r - liouvExp j) : ℕ) : ℝ) := by
  rw [liouvPrefix, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le := strictMono_liouvExp.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  calc
    (2 : ℝ) ^ liouvExp r * (1 / 2 : ℝ) ^ liouvExp j
      = (2 : ℝ) ^ ((liouvExp r - liouvExp j) + liouvExp j) * (1 / 2 : ℝ) ^ liouvExp j := by
          rw [Nat.sub_add_cancel hj_le]
    _ = (2 : ℝ) ^ (liouvExp r - liouvExp j) * ((2 : ℝ) * (1 / 2 : ℝ)) ^ liouvExp j := by
          rw [pow_add, mul_pow, mul_assoc]
    _ = ((2 ^ (liouvExp r - liouvExp j) : ℕ) : ℝ) := by norm_num

private lemma summable_liouvTail_terms (r : ℕ) :
    Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ liouvExp (m + (r + 1)) :=
  summable_liouvAlpha_terms.comp_injective (add_left_injective (r + 1))

private lemma liouvTail_ge (r : ℕ) : (1 / 2 : ℝ) ^ liouvExp (r + 1) ≤ liouvTail r := by
  rw [liouvTail, (summable_liouvTail_terms r).tsum_eq_zero_add, zero_add]
  have hnn : 0 ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ liouvExp (m + 1 + (r + 1)) :=
    tsum_nonneg fun _ ↦ by positivity
  linarith

private lemma liouvExp_add_ge (r m : ℕ) : liouvExp (r + 1) + m ≤ liouvExp (m + (r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt := strictMono_liouvExp (show m + (r + 1) < m + 1 + (r + 1) by omega)
    omega

private lemma liouvTail_le (r : ℕ) : liouvTail r ≤ 2 * (1 / 2 : ℝ) ^ liouvExp (r + 1) := by
  rw [liouvTail]
  have hmaj : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ liouvExp (r + 1) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle := Summable.tsum_le_tsum
    (fun m ↦ (pow_le_pow_of_le_one (by norm_num) (by norm_num) (liouvExp_add_ge r m)).trans_eq
      (pow_add _ _ _))
    (summable_liouvTail_terms r) hmaj
  rw [tsum_mul_left, tsum_geometric_two] at hle
  linarith

private lemma freqPairing_liouvMode_eq (r : ℕ) :
    freqPairing (liouvMode r) liouvilleanFreqWitness.ofLp =
      (1 / 2 : ℝ) * (2 : ℝ) ^ liouvExp r * liouvTail r := by
  rw [freqPairing_def, Fin.sum_univ_two, liouvMode_def, liouvilleanFreqWitness_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_pow, Int.cast_ofNat, Int.cast_sum]
  have hpref := two_pow_mul_liouvPrefix r
  push_cast at hpref
  rw [liouvAlpha_eq_prefix_add_tail r]
  linarith

/-- Strict positivity of $|\langle k^{(r)}, \omega \rangle|$ along `liouvMode`. -/
theorem abs_freqPairing_liouvMode_pos (r : ℕ) :
    0 < |freqPairing (liouvMode r) liouvilleanFreqWitness.ofLp| := by
  rw [freqPairing_liouvMode_eq r]
  exact abs_pos.mpr (mul_pos (by positivity)
    ((by positivity : 0 < (1 / 2 : ℝ) ^ liouvExp (r + 1)).trans_le (liouvTail_ge r))).ne'

/-- Super-exponentially small divisor bound
$|\langle k^{(r)}, \omega \rangle| \le 2^{e_r} \cdot 2^{-e_{r+1}}$ along `liouvMode`. -/
theorem abs_freqPairing_liouvMode_le (r : ℕ) :
    |freqPairing (liouvMode r) liouvilleanFreqWitness.ofLp| ≤
      (2 : ℝ) ^ liouvExp r * (1 / 2 : ℝ) ^ liouvExp (r + 1) := by
  rw [freqPairing_liouvMode_eq r]
  have htail_pos := (by positivity : 0 < (1 / 2 : ℝ) ^ liouvExp (r + 1)).trans_le (liouvTail_ge r)
  rw [abs_of_pos (mul_pos (by positivity) htail_pos)]
  linarith [mul_le_mul_of_nonneg_left (liouvTail_le r)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ liouvExp r)]

private lemma inv_two_pow_mul_half_pow_liouvExp (r : ℕ) :
    ((2 : ℝ) ^ liouvExp r * (1 / 2 : ℝ) ^ liouvExp (r + 1))⁻¹ =
      (2 : ℝ) ^ (liouvExp (r + 1) - liouvExp r) := by
  have her_le : liouvExp r ≤ liouvExp (r + 1) := strictMono_liouvExp.monotone (Nat.le_succ r)
  let d : ℕ := liouvExp (r + 1) - liouvExp r
  have hsplit : liouvExp (r + 1) = d + liouvExp r := (Nat.sub_add_cancel her_le).symm
  have hprod : (2 : ℝ) ^ liouvExp r * (1 / 2 : ℝ) ^ liouvExp (r + 1) = ((2 : ℝ) ^ d)⁻¹ := by
    rw [hsplit, pow_add]
    calc
      (2 : ℝ) ^ liouvExp r * ((1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ liouvExp r)
        = ((2 : ℝ) * (1 / 2 : ℝ)) ^ liouvExp r * (1 / 2 : ℝ) ^ d := by rw [mul_pow]; ring
      _ = ((2 : ℝ) ^ d)⁻¹ := by rw [← inv_pow]; norm_num
  rw [hprod, inv_inv]

private lemma two_mul_add_two_le_two_pow {n : ℕ} (hn : 3 ≤ n) : 2 * n + 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ≤ 2 ^ m :=
      (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.pow_succ]; omega

private lemma coprime_sum_liouvExp_two_pow (r : ℕ) :
    Nat.Coprime (∑ j ∈ Finset.range (r + 1), 2 ^ (liouvExp r - liouvExp j))
      (2 ^ liouvExp r) := by
  set S : ℕ := ∑ j ∈ Finset.range (r + 1), 2 ^ (liouvExp r - liouvExp j)
  have hnot_dvd : ¬ 2 ∣ S := by
    rw [show S = (∑ j ∈ Finset.range r, 2 ^ (liouvExp r - liouvExp j)) + 1 by
      simp [S, Finset.sum_range_succ]]
    have hdvd_init : 2 ∣ ∑ j ∈ Finset.range r, 2 ^ (liouvExp r - liouvExp j) :=
      Finset.dvd_sum fun j hj ↦ dvd_pow_self 2
        (by have hlt := strictMono_liouvExp (Finset.mem_range.mp hj); omega)
    exact fun hdvd_S ↦ by have hd1 : 2 ∣ 1 := (Nat.dvd_add_right hdvd_init).mp hdvd_S; omega
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot_dvd).symm.pow_right (liouvExp r)

private lemma two_mul_liouvExp_add_three_le_succ (r : ℕ) :
    2 * liouvExp r + 3 ≤ liouvExp (r + 1) := by
  have h3 : 3 ≤ liouvExp r := by have h := three_add_le_liouvExp r; omega
  have hpow := two_mul_add_two_le_two_pow h3
  have hlt := two_pow_liouvExp_lt_succ r
  omega

private lemma exists_cutoff_liouvExp {P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    ∃ r : ℕ, P ≤ 2 ^ (liouvExp (r + 1) - liouvExp r - 2) ∧ liouvExp r + 1 ≤ P + Q + 2 := by
  classical
  let U : ℕ → ℕ := fun r ↦ 2 ^ (liouvExp (r + 1) - liouvExp r - 2)
  have hU_ge : ∀ r : ℕ, liouvExp (r + 1) ≤ U r := fun r ↦ by
    have hg := two_mul_liouvExp_add_three_le_succ r
    calc
      liouvExp (r + 1) ≤ 2 * 2 ^ liouvExp r := liouvExp_succ_le_two_mul_two_pow r
      _ = 2 ^ (liouvExp r + 1) := by rw [Nat.pow_succ, mul_comm]
      _ ≤ U r := Nat.pow_le_pow_right (by omega) (by omega)
  have hex : ∃ r : ℕ, P ≤ U r :=
    ⟨P, ((Nat.le_succ P).trans (strictMono_liouvExp.id_le (P + 1))).trans (hU_ge P)⟩
  let r : ℕ := Nat.find hex
  refine ⟨r, Nat.find_spec hex, ?_⟩
  rcases eq_or_ne r 0 with hr0 | hr_pos
  · rw [hr0, liouvExp_zero]; omega
  · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos
    have hlt : liouvExp r < P := by
      rw [hr']
      exact (hU_ge r').trans_lt (Nat.lt_of_not_le (Nat.find_min hex (by omega)))
    omega

private lemma liouvAlpha_approx_of_eq {P Q r : ℕ} (hP : 1 ≤ P)
    (heq : P * ∑ j ∈ Finset.range (r + 1), 2 ^ (liouvExp r - liouvExp j) = Q * 2 ^ liouvExp r) :
    (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (P + Q) ≤
      |((P : ℝ) * liouvPrefix r - (Q : ℝ)) + (P : ℝ) * liouvTail r| := by
  set S : ℕ := ∑ j ∈ Finset.range (r + 1), 2 ^ (liouvExp r - liouvExp j)
  have hzero : (P : ℝ) * liouvPrefix r - (Q : ℝ) = 0 := by
    have hcast : (P : ℝ) * (S : ℝ) = (Q : ℝ) * (2 : ℝ) ^ liouvExp r := by exact_mod_cast heq
    have hpref := two_pow_mul_liouvPrefix r
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) ^ liouvExp r ≠ 0)
    calc
      (2 : ℝ) ^ liouvExp r * ((P : ℝ) * liouvPrefix r - (Q : ℝ))
        = (P : ℝ) * ((2 : ℝ) ^ liouvExp r * liouvPrefix r) -
            (Q : ℝ) * (2 : ℝ) ^ liouvExp r := by ring
      _ = (P : ℝ) * (S : ℝ) - (Q : ℝ) * (2 : ℝ) ^ liouvExp r := by rw [hpref]
      _ = (2 : ℝ) ^ liouvExp r * 0 := by rw [sub_eq_zero.mpr hcast, mul_zero]
  have hdvd : 2 ^ liouvExp r ∣ P :=
    (coprime_sum_liouvExp_two_pow r).symm.dvd_of_dvd_mul_right ⟨Q, heq.trans (mul_comm Q _)⟩
  rcases hdvd with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hm; omega
  have hpow2_pos : 0 < 2 ^ liouvExp r := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hQ_eq : Q = m * S := Nat.eq_of_mul_eq_mul_right hpow2_pos <| by
    rw [heq.symm, hm]; ring
  have hPQ_ge : liouvExp (r + 1) ≤ P + Q := by
    calc
      liouvExp (r + 1) = 1 * (2 ^ liouvExp r + S) := by rw [one_mul, liouvExp_succ]
      _ ≤ m * (2 ^ liouvExp r + S) := Nat.mul_le_mul_right _ hm_pos
      _ = P + Q := by rw [hm, hQ_eq]; ring
  have hP_ge : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have htail_pos : 0 < (P : ℝ) * liouvTail r :=
    mul_pos (by positivity) ((by positivity : 0 < (1 / 2 : ℝ) ^ liouvExp (r + 1)).trans_le
      (liouvTail_ge r))
  rw [hzero, zero_add, abs_of_pos htail_pos]
  calc
    (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (P + Q) ≤ (1 / 2 : ℝ) ^ (P + Q) := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (P + Q)]
    _ ≤ 1 * (1 / 2 : ℝ) ^ liouvExp (r + 1) := by
        rw [one_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hPQ_ge
    _ ≤ (P : ℝ) * liouvTail r :=
        mul_le_mul hP_ge (liouvTail_ge r) (by positivity) (by positivity)

private lemma liouvAlpha_approx_of_ne {P Q r : ℕ}
    (hr_le : P ≤ 2 ^ (liouvExp (r + 1) - liouvExp r - 2))
    (her_le_PQ : liouvExp r + 1 ≤ P + Q + 2)
    (hne : P * ∑ j ∈ Finset.range (r + 1), 2 ^ (liouvExp r - liouvExp j) ≠ Q * 2 ^ liouvExp r) :
    (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (P + Q) ≤
      |((P : ℝ) * liouvPrefix r - (Q : ℝ)) + (P : ℝ) * liouvTail r| := by
  set S : ℕ := ∑ j ∈ Finset.range (r + 1), 2 ^ (liouvExp r - liouvExp j)
  have hint_ne : ((P : ℤ) * (S : ℤ) - (Q : ℤ) * (2 : ℤ) ^ liouvExp r) ≠ 0 := fun hsub0 ↦
    hne (by exact_mod_cast sub_eq_zero.mp hsub0)
  have hone_le : (1 : ℝ) ≤ |(P : ℝ) * (S : ℝ) - (Q : ℝ) * (2 : ℝ) ^ liouvExp r| := by
    exact_mod_cast Int.one_le_abs hint_ne
  have hmain_ge : (1 / 2 : ℝ) ^ liouvExp r ≤ |(P : ℝ) * liouvPrefix r - (Q : ℝ)| := by
    have hrew : (2 : ℝ) ^ liouvExp r * ((P : ℝ) * liouvPrefix r - (Q : ℝ)) =
        (P : ℝ) * (S : ℝ) - (Q : ℝ) * (2 : ℝ) ^ liouvExp r := by
      rw [← two_pow_mul_liouvPrefix r]; ring
    have habs : (1 : ℝ) ≤ (2 : ℝ) ^ liouvExp r * |(P : ℝ) * liouvPrefix r - (Q : ℝ)| := by
      rwa [← hrew, abs_mul, abs_of_pos (by positivity)] at hone_le
    have hmul := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ (1 / 2 : ℝ) ^ liouvExp r)
    have hc : (1 / 2 : ℝ) ^ liouvExp r * (2 : ℝ) ^ liouvExp r = 1 := by rw [← mul_pow]; norm_num
    rwa [mul_one, ← mul_assoc, hc, one_mul] at hmul
  have hPT_le : (P : ℝ) * liouvTail r ≤ (1 / 2 : ℝ) ^ (liouvExp r + 1) := by
    have hP_U : (P : ℝ) ≤ ((2 ^ (liouvExp (r + 1) - liouvExp r - 2) : ℕ) : ℝ) := by
      exact_mod_cast hr_le
    let d : ℕ := liouvExp (r + 1) - liouvExp r - 2
    have hexp_split : liouvExp (r + 1) = (d + 1) + (liouvExp r + 1) := by
      have hg := two_mul_liouvExp_add_three_le_succ r; dsimp only [d]; omega
    calc
      (P : ℝ) * liouvTail r
        ≤ ((2 ^ d : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ liouvExp (r + 1)) :=
          mul_le_mul hP_U (liouvTail_le r)
            ((by positivity : 0 < (1 / 2 : ℝ) ^ liouvExp (r + 1)).le.trans (liouvTail_ge r))
            (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ (d + 1) * ((1 / 2 : ℝ) ^ (d + 1) * (1 / 2 : ℝ) ^ (liouvExp r + 1)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_succ, hexp_split,
            pow_add (1 / 2 : ℝ)]
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (d + 1) * (1 / 2 : ℝ) ^ (liouvExp r + 1) := by
          rw [← mul_assoc, ← mul_pow]
      _ = (1 / 2 : ℝ) ^ (liouvExp r + 1) := by norm_num
  have hPT_nonneg : 0 ≤ (P : ℝ) * liouvTail r :=
    mul_nonneg (Nat.cast_nonneg P)
      ((by positivity : 0 < (1 / 2 : ℝ) ^ liouvExp (r + 1)).le.trans (liouvTail_ge r))
  have htri := abs_add_le (((P : ℝ) * liouvPrefix r - (Q : ℝ)) + (P : ℝ) * liouvTail r)
    (-((P : ℝ) * liouvTail r))
  rw [add_neg_cancel_right, abs_neg, abs_of_nonneg hPT_nonneg] at htri
  have hhalf_pow :
      (1 / 2 : ℝ) ^ liouvExp r - (1 / 2 : ℝ) ^ (liouvExp r + 1) =
        (1 / 2 : ℝ) ^ (liouvExp r + 1) := by
    rw [pow_succ]; ring
  calc
    (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (P + Q) = (1 / 2 : ℝ) ^ (P + Q + 2) := by
        rw [pow_add ((1 / 2 : ℝ)) (P + Q) 2]; ring
    _ ≤ (1 / 2 : ℝ) ^ (liouvExp r + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) her_le_PQ
    _ ≤ |((P : ℝ) * liouvPrefix r - (Q : ℝ)) + (P : ℝ) * liouvTail r| := by linarith

private lemma pos_nat_liouvAlpha_approx_lower {P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (P + Q) ≤ |(P : ℝ) * liouvAlpha - (Q : ℝ)| := by
  obtain ⟨r, hr_le, her_le_PQ⟩ := exists_cutoff_liouvExp hP hQ
  rw [liouvAlpha_eq_prefix_add_tail r, show (P : ℝ) * (liouvPrefix r + liouvTail r) - (Q : ℝ) =
    ((P : ℝ) * liouvPrefix r - (Q : ℝ)) + (P : ℝ) * liouvTail r by ring]
  by_cases heq : P * ∑ j ∈ Finset.range (r + 1), 2 ^ (liouvExp r - liouvExp j) = Q * 2 ^ liouvExp r
  · exact liouvAlpha_approx_of_eq hP heq
  · exact liouvAlpha_approx_of_ne hr_le her_le_PQ heq

private lemma nonneg_int_liouvAlpha_approx_lower {p q : ℤ} (hp : 0 ≤ p)
    (hpq : ¬ (p = 0 ∧ q = 0)) :
    (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (p.natAbs + q.natAbs) ≤ |(p : ℝ) * liouvAlpha - (q : ℝ)| := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs fun hq0 ↦ hpq ⟨rfl, hq0⟩
    have hpow_le : (1 / 2 : ℝ) ^ ((0 : ℤ).natAbs + q.natAbs) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    simp only [Int.cast_zero, zero_mul, zero_sub, abs_neg]
    linarith
  · by_cases hq_pos : 1 ≤ q
    · lift p to ℕ using hp_pos.le
      lift q to ℕ using (by omega)
      have hb := pos_nat_liouvAlpha_approx_lower (by omega : 1 ≤ p) (by omega : 1 ≤ q)
      simp only [Int.natAbs_natCast, Int.cast_natCast] at hb ⊢
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (p + q)]
    · have hq_nonpos : (q : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      have hα_ge : (1 / 8 : ℝ) ≤ liouvAlpha := by
        rw [liouvAlpha_eq_prefix_add_tail 0, liouvPrefix, Finset.range_one, Finset.sum_singleton,
          liouvExp_zero]
        linarith [(by positivity : (0 : ℝ) ≤ (1 / 2) ^ liouvExp 1).trans (liouvTail_ge 0)]
      have hpow_le : (1 / 2 : ℝ) ^ (p.natAbs + q.natAbs) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      rw [abs_of_nonneg (by nlinarith [liouvAlpha_pos])]
      nlinarith [liouvAlpha_pos]

/-- `liouvilleanFreqWitness` satisfies the exponential non-resonance condition
`IsExpNonresonant` at $\gamma = 32$, $\rho_0 = 3 \ln 2$, and $M = 3$. -/
theorem isExpNonresonant_liouvilleanFreqWitness :
    IsExpNonresonant liouvilleanFreqWitness 32 (3 * Real.log 2) 3 := by
  intro k hk
  have hpq_ne : ¬ (k 0 = 0 ∧ k 1 = 0) := fun ⟨h0, h1⟩ ↦
    hk (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
  have hpair_abs :
      |freqPairing k liouvilleanFreqWitness.ofLp| =
        (1 / 2 : ℝ) * |(k 0 : ℝ) * liouvAlpha - (k 1 : ℝ)| := by
    rw [freqPairing_def, Fin.sum_univ_two, liouvilleanFreqWitness_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (k 0 : ℝ) * (1 / 2 * liouvAlpha) + (k 1 : ℝ) * (-1 / 2) =
      (1 / 2 : ℝ) * ((k 0 : ℝ) * liouvAlpha - (k 1 : ℝ)) by ring,
      abs_mul, abs_of_pos (by norm_num)]
  have hdiff_ge :
      (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ intL1Norm k ≤ |(k 0 : ℝ) * liouvAlpha - (k 1 : ℝ)| := by
    rw [intL1Norm_def, Fin.sum_univ_two]
    rcases le_or_gt 0 (k 0) with hk0 | hk0
    · exact nonneg_int_liouvAlpha_approx_lower hk0 hpq_ne
    · have hb := nonneg_int_liouvAlpha_approx_lower (by omega : 0 ≤ -k 0)
        (fun ⟨h0, h1⟩ ↦ hpq_ne ⟨neg_eq_zero.mp h0, neg_eq_zero.mp h1⟩)
      simp only [Int.natAbs_neg, Int.cast_neg] at hb
      rwa [show -(k 0 : ℝ) * liouvAlpha - -(k 1 : ℝ) = -((k 0 : ℝ) * liouvAlpha - (k 1 : ℝ)) by
        ring, abs_neg] at hb
  have hpair_ge :
      (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ intL1Norm k ≤
        |freqPairing k liouvilleanFreqWitness.ofLp| := by linarith
  have hlow_pos : 0 < (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ intL1Norm k := by positivity
  refine ⟨abs_pos.mp (hlow_pos.trans_le hpair_ge), ?_⟩
  have hexp_eq :
      Real.exp ((3 * Real.log 2 / 3) * (intL1Norm k : ℝ)) = (2 : ℝ) ^ intL1Norm k := by
    rw [show 3 * Real.log 2 / 3 = Real.log 2 by ring, mul_comm, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  rw [hexp_eq]
  refine (inv_anti₀ hlow_pos hpair_ge).trans_eq ?_
  rw [mul_inv, ← inv_pow]; norm_num

/-- `liouvilleanFreqWitness` is a genuine Liouvillean (non-resonant and non-Brjuno)
frequency vector in $\mathbb{R}^2$. -/
theorem isLiouvilleanFreq_liouvilleanFreqWitness :
    IsLiouvilleanFreq liouvilleanFreqWitness := by
  refine ⟨fun k hk ↦ isExpNonresonant_liouvilleanFreqWitness.freqPairing_ne_zero hk, ?_⟩
  rintro ⟨_, hsum⟩
  let mSeq : ℕ → ℕ := fun r ↦ liouvExp r + 1
  have hm_mono : StrictMono mSeq := fun a b hab ↦ Nat.add_lt_add_right (strictMono_liouvExp hab) 1
  have hterm_ge : ∀ r : ℕ, (1 / 4 : ℝ) * Real.log 2 ≤
      (1 / 2 : ℝ) ^ mSeq r * brjunoShellMax liouvilleanFreqWitness (mSeq r) := by
    intro r
    have hmem : liouvMode r ∈ brjunoShellSet 2 (mSeq r) := by
      rw [mem_brjunoShellSet_iff, intL1Norm_liouvMode]
      refine ⟨(Nat.zero_le _).trans_lt (two_pow_liouvExp_lt_succ r), ?_⟩
      simpa [mSeq, Nat.pow_succ, mul_comm] using liouvExp_succ_le_two_mul_two_pow r
    have h3 : 3 ≤ liouvExp r := by have h := three_add_le_liouvExp r; omega
    have hgap_pow : 2 ^ (liouvExp r - 1) ≤ liouvExp (r + 1) - liouvExp r := by
      have her_le := two_mul_add_two_le_two_pow h3
      have hhalf : 2 * 2 ^ (liouvExp r - 1) = 2 ^ liouvExp r := by
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ liouvExp r), Nat.pow_succ, mul_comm]
      have hlt := two_pow_liouvExp_lt_succ r
      omega
    have hinv_ge :
        (2 : ℝ) ^ (liouvExp (r + 1) - liouvExp r) ≤
          (|freqPairing (liouvMode r) liouvilleanFreqWitness.ofLp|)⁻¹ := by
      have hinv := inv_anti₀ (abs_freqPairing_liouvMode_pos r) (abs_freqPairing_liouvMode_le r)
      rwa [inv_two_pow_mul_half_pow_liouvExp] at hinv
    have hlog_ge :
        (2 ^ (liouvExp r - 1) : ℝ) * Real.log 2 ≤
          brjunoShellMax liouvilleanFreqWitness (mSeq r) := by
      have hlog1 := Real.log_le_log (by positivity) hinv_ge
      rw [Real.log_pow] at hlog1
      have hcast_gap :
          (2 : ℝ) ^ (liouvExp r - 1) ≤ ((liouvExp (r + 1) - liouvExp r : ℕ) : ℝ) := by
        exact_mod_cast hgap_pow
      exact (mul_le_mul_of_nonneg_right hcast_gap (Real.log_nonneg one_le_two)).trans
        (hlog1.trans (log_inv_abs_freqPairing_le_brjunoShellMax hmem))
    have hm_split : mSeq r = (liouvExp r - 1) + 2 := by dsimp only [mSeq]; omega
    have hc : (1 / 2 : ℝ) ^ (liouvExp r - 1) * (2 : ℝ) ^ (liouvExp r - 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (1 / 4 : ℝ) * Real.log 2
        = ((1 / 2 : ℝ) ^ (liouvExp r - 1) * (1 / 2 : ℝ) ^ 2) *
            ((2 : ℝ) ^ (liouvExp r - 1) * Real.log 2) := by
            calc
              (1 / 4 : ℝ) * Real.log 2
                = ((1 / 2 : ℝ) ^ (liouvExp r - 1) * (2 : ℝ) ^ (liouvExp r - 1)) *
                    (1 / 2 : ℝ) ^ 2 * Real.log 2 := by rw [hc]; norm_num
              _ = ((1 / 2 : ℝ) ^ (liouvExp r - 1) * (1 / 2 : ℝ) ^ 2) *
                    ((2 : ℝ) ^ (liouvExp r - 1) * Real.log 2) := by ring
      _ = (1 / 2 : ℝ) ^ mSeq r * ((2 : ℝ) ^ (liouvExp r - 1) * Real.log 2) := by
            rw [hm_split, pow_add]
      _ ≤ (1 / 2 : ℝ) ^ mSeq r * brjunoShellMax liouvilleanFreqWitness (mSeq r) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  have htend := hsum.tendsto_atTop_zero.comp hm_mono.tendsto_atTop
  have hle_zero := ge_of_tendsto htend (Eventually.of_forall hterm_ge)
  linarith [Real.log_pos one_lt_two]

private lemma six_mul_le_two_pow {m : ℕ} (hm : 6 ≤ m) : 6 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h6 : 6 ≤ 2 ^ k := (by norm_num : 6 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.pow_succ]; omega

/-- At every shrunk analyticity strip $\rho_n = (\frac{2}{3})^n (3 \ln 2)$ ($n \ge 1$) with
$M = 3$, `liouvilleanFreqWitness` violates `IsExpNonresonant` for every constant
$\gamma \in \mathbb{R}$. -/
theorem not_isExpNonresonant_liouvilleanFreqWitness_shrunk {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) :
    ¬ IsExpNonresonant liouvilleanFreqWitness γ (((2 : ℝ) / 3) ^ n * (3 * Real.log 2)) 3 := by
  intro hnr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨R, hR⟩ := exists_nat_gt (6 * max γ 0 / Real.log 2)
  let r : ℕ := R + 1
  have hinv_le := hnr.inv_abs_freqPairing_le (liouvMode_ne_zero r)
  rw [intL1Norm_liouvMode] at hinv_le
  have hpos := abs_freqPairing_liouvMode_pos r
  have hγ_pos : 0 < γ := by
    by_contra hγ_nonpos; push Not at hγ_nonpos
    linarith [inv_pos.mpr hpos, mul_nonpos_of_nonpos_of_nonneg hγ_nonpos
      (Real.exp_nonneg (((((2 : ℝ) / 3) ^ n * (3 * Real.log 2)) / 3) * (liouvExp (r + 1) : ℝ)))]
  have hrate_le :
      (((2 : ℝ) / 3) ^ n * (3 * Real.log 2)) / 3 ≤ (2 / 3 : ℝ) * Real.log 2 := by
    rw [show (((2 : ℝ) / 3) ^ n * (3 * Real.log 2)) / 3 = ((2 : ℝ) / 3) ^ n * Real.log 2 by ring]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_eq (pow_one _)) hlog2_pos.le
  have hupper :
      (|freqPairing (liouvMode r) liouvilleanFreqWitness.ofLp|)⁻¹ ≤
        γ * Real.exp ((2 / 3 : ℝ) * Real.log 2 * (liouvExp (r + 1) : ℝ)) := by
    refine hinv_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hγ_pos.le)
    exact (mul_le_mul_of_nonneg_right hrate_le (Nat.cast_nonneg _)).trans_eq (by ring)
  have her_ge9 : 9 ≤ liouvExp r := by
    simpa [liouvExp_one] using strictMono_liouvExp.monotone (Nat.succ_pos R)
  have hsix_er : 6 * liouvExp r ≤ liouvExp (r + 1) :=
    (six_mul_le_two_pow (by omega : 6 ≤ liouvExp r)).trans (two_pow_liouvExp_lt_succ r).le
  have hlower :
      Real.exp ((5 / 6 : ℝ) * Real.log 2 * (liouvExp (r + 1) : ℝ)) ≤
        (|freqPairing (liouvMode r) liouvilleanFreqWitness.ofLp|)⁻¹ := by
    have hinv := inv_anti₀ hpos (abs_freqPairing_liouvMode_le r)
    have her_le : liouvExp r ≤ liouvExp (r + 1) := strictMono_liouvExp.monotone (Nat.le_succ r)
    rw [inv_two_pow_mul_half_pow_liouvExp, ← Real.rpow_natCast,
      Nat.cast_sub her_le, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_mul] at hinv
    refine (Real.exp_le_exp.mpr ?_).trans hinv
    have hcast6 : 6 * (liouvExp r : ℝ) ≤ (liouvExp (r + 1) : ℝ) := by exact_mod_cast hsix_er
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right (hlower.trans hupper)
    (Real.exp_nonneg (-(2 / 3 : ℝ) * Real.log 2 * (liouvExp (r + 1) : ℝ)))
  rw [← Real.exp_add, mul_assoc γ, ← Real.exp_add,
    show (2 / 3 : ℝ) * Real.log 2 * (liouvExp (r + 1) : ℝ) +
      -(2 / 3 : ℝ) * Real.log 2 * (liouvExp (r + 1) : ℝ) = 0 by ring,
    Real.exp_zero, mul_one,
    show (5 / 6 : ℝ) * Real.log 2 * (liouvExp (r + 1) : ℝ) +
      -(2 / 3 : ℝ) * Real.log 2 * (liouvExp (r + 1) : ℝ) =
      (1 / 6 : ℝ) * Real.log 2 * (liouvExp (r + 1) : ℝ) by ring] at hmul
  have h1 := Real.add_one_le_exp ((1 / 6 : ℝ) * Real.log 2 * (liouvExp (r + 1) : ℝ))
  have hR_le : (R : ℝ) ≤ (liouvExp (r + 1) : ℝ) := by
    exact_mod_cast (Nat.le_add_right R 2).trans (strictMono_liouvExp.id_le (r + 1))
  have hdiv := (div_lt_iff₀ hlog2_pos).mp hR
  nlinarith [le_max_left γ 0]

end LiouvilleanWitness

end Papers.arxiv_2401_02628
