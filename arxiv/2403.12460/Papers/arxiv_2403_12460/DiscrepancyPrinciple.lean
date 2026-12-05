module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Liuhong Chen, "Stochastic
   variance reduced gradient method for linear ill-posed inverse problems", arXiv:2403.12460
   (v1), https://arxiv.org/abs/2403.12460, DOI: https://doi.org/10.1088/1361-6420/add04b.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12460.Stability

/-!
# SVRG with the Discrepancy Principle and Almost-Sure Termination

A posteriori discrepancy-principle stopping rule for the two-step-size stochastic variance reduced
gradient method on general real Hilbert spaces, formalizing Section 5 of Qinian Jin and Liuhong
Chen, *"Stochastic variance reduced gradient method for linear ill-posed inverse problems"*
(`main.tex`, `arXiv:2403.12460v1`), under standard Lean axioms.

## Main declarations

- **Discrepancy-principle decrease constant and step-size admissibility**: `svrgDPConst`,
  `svrgDPConst_def`, `lt_one_div_maxSqOpNorm_iff`, `exists_svrgDPConst_pos`.
- **Pathwise discrepancy stopping index and frozen-iterate API**: `svrgDPStopIndex`,
  `svrgDPStopIndex_def`, `svrgDPStopIndex_eq_zero_of_le`, `svrgDPStopIndex_le_of_le`,
  `norm_svrgDPOuter_sub_le_at_stopIndex`, `lt_norm_svrgDPOuter_sub_of_lt_stopIndex`,
  `svrgDPOuter_eq_at_stopIndex_of_ge`.
- **Conditional/full expectation decrease and almost-sure finite termination**:
  `condExp_norm_svrgDPOuter_sub_sq_succ_le`, `expect_norm_svrgDPOuter_sub_sq_succ_le`,
  `sum_expect_svrgDPFlag_norm_sub_sq_le`, `measure_forall_gt_svrgDPOuter_eq_zero`,
  `ae_exists_norm_svrgDPOuter_sub_le`, `ae_svrgDPStopIndex_spec`,
  `expect_norm_svrgDPOuter_sub_sq_succ_le_of_lt_inv`,
  `ae_exists_norm_svrgDPOuter_sub_le_of_lt_inv`, `ae_svrgDPStopIndex_spec_of_lt_inv`.

## Source correspondence

- Section 1 (`\label{noise}`, line 163): standing noise-level positivity $\delta > 0$ with
  $\|y^\delta - y\| \le \delta$.
- Section 5 (lines 922, 959–965, Algorithm 4 `\label{alg:SVRG-DP}`): sample-path-dependent
  discrepancy stopping index $n_\delta$ and freezing of iterates once
  $\|A x_n^\delta - y^\delta\| \le \tau \delta$.
- Section 5 (Proposition 5.1 `\label{prop:DP}`, equation `(5.1)` `\label{RBCD.DP1}`, equation
  `(5.2)` `\label{RBCD.DP2}`, lines 967–1032): epoch decrease constant $c_1$, conditional and full
  expectation decrease of $\|x_n^\delta - x^\dagger\|^2$, telescoped residual-sum bound, zero
  probability of non-termination, and almost-sure finite termination.
- Section 5 (lines 1034–1040): almost-sure stopping-index characterization
  $\|A x_{n_\delta}^\delta - y^\delta\| \le \tau \delta < \|A x_n^\delta - y^\delta\|$ for
  $0 \le n < n_\delta$.

## Formalization Notes

1. **Component norm parameter (`\label{L}`, equation `(1.6)`, line 279 & `\label{prop:DP}`, line
   968)**: step-size conditions and variance estimates require `maxSqOpNorm A`
   ($L = \max_i \|A_i\|^2$). We establish the decrease and termination theorems under the general
   denominator condition $1 - \gamma_1 L > 0$ and also provide literal $\gamma_1 < 1 / L$
   corollaries via `lt_one_div_maxSqOpNorm_iff`.
2. **Epoch filtration index (Section 1, line 267 & lines 985, 1000)**: conditional expectations at
   epoch $n$ condition on `epochFiltration N m n` ($\mathcal{F}_{n, 0}$).
-/

public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_12460

section DPConst

section Seminormed

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Discrepancy-principle epoch-decrease constant
$c_1 = 2 \gamma_0 - \frac{2 \gamma_0}{\tau} - \gamma_0^2 \|A\|^2 - \frac{2 m \gamma_1^2 L}{N} -
\frac{m \gamma_1}{2 N (1 - \gamma_1 L) \tau^2}$ with $L = \max_i \|A_i\|^2$. -/
noncomputable def svrgDPConst [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ)
    (τ γ₀ γ₁ : ℝ) : ℝ :=
  2 * γ₀ - 2 * γ₀ / τ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
    2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) -
    (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A) * τ ^ 2)

theorem svrgDPConst_def [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ) (τ γ₀ γ₁ : ℝ) :
    svrgDPConst A m τ γ₀ γ₁ =
      2 * γ₀ - 2 * γ₀ / τ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
        2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) -
        (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A) * τ ^ 2) := by rfl

end Seminormed

section NormedTarget

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- For a positive inner step size $\gamma_1 > 0$, the literal bound $\gamma_1 < 1 / L$ holds if and
only if the stacked operator $A$ is nonzero and $1 - \gamma_1 L > 0$. -/
theorem lt_one_div_maxSqOpNorm_iff [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i} {γ₁ : ℝ}
    (hγ₁ : 0 < γ₁) :
    γ₁ < 1 / maxSqOpNorm A ↔ piLp2 A ≠ 0 ∧ 0 < 1 - γ₁ * maxSqOpNorm A := by
  constructor
  · intro hlt
    have hL : 0 < maxSqOpNorm A := one_div_pos.mp (hγ₁.trans hlt)
    have hmul : γ₁ * maxSqOpNorm A < 1 := (lt_div_iff₀ hL).mp hlt
    exact ⟨(maxSqOpNorm_pos_iff A).mp hL, sub_pos.mpr hmul⟩
  · rintro ⟨hA, hsub⟩
    have hL : 0 < maxSqOpNorm A := (maxSqOpNorm_pos_iff A).mpr hA
    exact (lt_div_iff₀ hL).mpr (sub_pos.mp hsub)

/-- For any nonzero stacked operator $A$, update frequency $m \in \mathbb{N}$, and discrepancy
parameter $\tau > 1$, there exist positive step sizes $\gamma_0 > 0$ and $0 < \gamma_1 < 1 / L$
such that `svrgDPConst A m τ γ₀ γ₁ > 0`. -/
theorem exists_svrgDPConst_pos [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    (hA : piLp2 A ≠ 0) (m : ℕ) {τ : ℝ} (hτ : 1 < τ) :
    ∃ γ₀ > 0, ∃ γ₁ > 0,
      γ₁ < 1 / maxSqOpNorm A ∧ 0 < svrgDPConst A m τ γ₀ γ₁ := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hτ₀ : 0 < τ := zero_lt_one.trans hτ
  have hL : 0 < maxSqOpNorm A := (maxSqOpNorm_pos_iff A).mpr hA
  set M : ℝ := ‖piLp2 A‖ ^ 2
  have hM : 0 < M := hL.trans_le (maxSqOpNorm_le_opNorm_sq_piLp2 A)
  set η₀ : ℝ := 1 - 1 / τ
  have hη₀ : 0 < η₀ := sub_pos.mpr ((div_lt_one hτ₀).mpr hτ)
  set γ₀ : ℝ := η₀ / M
  have hγ₀ : 0 < γ₀ := div_pos hη₀ hM
  set B : ℝ := η₀ ^ 2 / M
  have hB : 0 < B := div_pos (sq_pos_of_pos hη₀) hM
  have houter : 2 * γ₀ - 2 * γ₀ / τ - γ₀ ^ 2 * M = B := by
    simp only [γ₀, B, η₀]
    field_simp [hM.ne', hτ₀.ne']
    ring
  set γ₁ : ℝ := min (1 / (2 * maxSqOpNorm A)) ((N : ℝ) * B / (4 * ((m : ℝ) + 1)))
  have hγ₁ : 0 < γ₁ := lt_min (by positivity) (by positivity)
  have hγ₁_le_half : γ₁ ≤ 1 / (2 * maxSqOpNorm A) := min_le_left _ _
  have hγ₁_le_B : γ₁ ≤ (N : ℝ) * B / (4 * ((m : ℝ) + 1)) := min_le_right _ _
  have hγ₁L_le : γ₁ * maxSqOpNorm A ≤ 1 / 2 := by
    calc
      γ₁ * maxSqOpNorm A ≤ 1 / (2 * maxSqOpNorm A) * maxSqOpNorm A :=
        mul_le_mul_of_nonneg_right hγ₁_le_half hL.le
      _ = 1 / 2 := by field_simp [hL.ne']
  have hL₁_half : 1 / 2 ≤ 1 - γ₁ * maxSqOpNorm A := by linarith
  have hL₁_pos : 0 < 1 - γ₁ * maxSqOpNorm A := by linarith
  have hγ₁_lt : γ₁ < 1 / maxSqOpNorm A := (lt_one_div_maxSqOpNorm_iff hγ₁).mpr ⟨hA, hL₁_pos⟩
  have hpen₁ : 2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) ≤ (m : ℝ) * γ₁ / (N : ℝ) := by
    have h2L : 2 * (γ₁ * maxSqOpNorm A) ≤ 1 := by linarith
    have hsq : 2 * γ₁ ^ 2 * maxSqOpNorm A ≤ γ₁ := by
      calc
        2 * γ₁ ^ 2 * maxSqOpNorm A = γ₁ * (2 * (γ₁ * maxSqOpNorm A)) := by ring
        _ ≤ γ₁ * 1 := mul_le_mul_of_nonneg_left h2L hγ₁.le
        _ = γ₁ := mul_one γ₁
    calc
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)
        = (m : ℝ) / (N : ℝ) * (2 * γ₁ ^ 2 * maxSqOpNorm A) := by ring
      _ ≤ (m : ℝ) / (N : ℝ) * γ₁ := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (m : ℝ) * γ₁ / (N : ℝ) := by ring
  have hpen₂ :
      (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A) * τ ^ 2) ≤
        (m : ℝ) * γ₁ / (N : ℝ) := by
    have hτ_sq : 1 ≤ τ ^ 2 := one_le_pow₀ hτ.le
    have hden : (N : ℝ) ≤ 2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A) * τ ^ 2 := by
      calc
        (N : ℝ) = 2 * (N : ℝ) * (1 / 2) * 1 := by ring
        _ ≤ 2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A) * τ ^ 2 := by gcongr
    exact div_le_div_of_nonneg_left (by positivity) hN hden
  have hsum_pen : 2 * (m : ℝ) * γ₁ / (N : ℝ) ≤ B / 2 := by
    have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    calc
      2 * (m : ℝ) * γ₁ / (N : ℝ) ≤ 2 * ((m : ℝ) + 1) * γ₁ / (N : ℝ) := by gcongr
      _ ≤ 2 * ((m : ℝ) + 1) * ((N : ℝ) * B / (4 * ((m : ℝ) + 1))) / (N : ℝ) := by gcongr
      _ = B / 2 := by
          have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hN.ne', hm1]
          ring
  have htwo_pen : 2 * (m : ℝ) * γ₁ / (N : ℝ) =
      (m : ℝ) * γ₁ / (N : ℝ) + (m : ℝ) * γ₁ / (N : ℝ) := by ring
  refine ⟨γ₀, hγ₀, γ₁, hγ₁, hγ₁_lt, ?_⟩
  rw [svrgDPConst_def, show ‖piLp2 A‖ ^ 2 = M from rfl, houter]
  linarith

end NormedTarget

end DPConst

section StopIndex

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

/-- Pathwise discrepancy-principle stopping index $n_\delta(\omega)$, equal to the least epoch
$n \in \mathbb{N}$ such that $\|A x_n^\delta(\omega) - y^\delta\| \le \tau \delta$ when such an
epoch exists, and `0` otherwise. -/
noncomputable def svrgDPStopIndex (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) (ω : SamplePath N) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ≤ τ * δ
    then Nat.find h else 0

theorem svrgDPStopIndex_def (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) (ω : SamplePath N) :
    svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω =
      by
        classical
        exact if h : ∃ n : ℕ, ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ≤ τ * δ
          then Nat.find h else 0 := by rfl

/-- If epoch $n$ satisfies the discrepancy bound
$\|A x_n^\delta(\omega) - y^\delta\| \le \tau \delta$, then
`svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω ≤ n`. -/
theorem svrgDPStopIndex_le_of_le {A : ∀ i : Fin N, X →L[ℝ] Y i} {yδ : PiLp 2 Y} {m : ℕ}
    {τ δ γ₀ γ₁ : ℝ} {x₀ : X} {n : ℕ} {ω : SamplePath N}
    (h : ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ≤ τ * δ) :
    svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω ≤ n := by
  classical
  have hex : ∃ k : ℕ, ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ k ω) - yδ‖ ≤ τ * δ := ⟨n, h⟩
  rw [svrgDPStopIndex_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Nat.find_min' hex h

/-- When the initial guess satisfies $\|A x_0 - y^\delta\| \le \tau \delta$, the discrepancy
stopping index vanishes. -/
@[simp, grind =]
theorem svrgDPStopIndex_eq_zero_of_le {A : ∀ i : Fin N, X →L[ℝ] Y i} {yδ : PiLp 2 Y} {m : ℕ}
    {τ δ γ₀ γ₁ : ℝ} {x₀ : X}
    (h : ‖piLp2 A x₀ - yδ‖ ≤ τ * δ) (ω : SamplePath N) :
    svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω = 0 := by
  have h0 : ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ 0 ω) - yδ‖ ≤ τ * δ := by
    rwa [svrgDPOuter_zero]
  exact Nat.eq_zero_of_le_zero (svrgDPStopIndex_le_of_le h0)

/-- Whenever the discrepancy threshold is met at some finite epoch along $\omega$, the iterate at
`svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω` satisfies the threshold
$\|A x_{n_\delta}^\delta(\omega) - y^\delta\| \le \tau \delta$. -/
theorem norm_svrgDPOuter_sub_le_at_stopIndex {A : ∀ i : Fin N, X →L[ℝ] Y i} {yδ : PiLp 2 Y}
    {m : ℕ} {τ δ γ₀ γ₁ : ℝ} {x₀ : X} {ω : SamplePath N}
    (h : ∃ n : ℕ, ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ≤ τ * δ) :
    ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω) ω) -
      yδ‖ ≤ τ * δ := by
  classical
  rw [svrgDPStopIndex_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec h

/-- Every epoch $n$ strictly prior to `svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω` violates the
discrepancy threshold: $\tau \delta < \|A x_n^\delta(\omega) - y^\delta\|$. -/
theorem lt_norm_svrgDPOuter_sub_of_lt_stopIndex {A : ∀ i : Fin N, X →L[ℝ] Y i} {yδ : PiLp 2 Y}
    {m : ℕ} {τ δ γ₀ γ₁ : ℝ} {x₀ : X} {n : ℕ} {ω : SamplePath N}
    (hn : n < svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω) :
    τ * δ < ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ := by
  classical
  rw [svrgDPStopIndex_def] at hn
  split_ifs at hn with h
  · exact not_le.mp (Nat.find_min h hn)
  · omega

/-- Once the discrepancy threshold is met at some finite epoch along $\omega$, all outer snapshots
from `svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω` onward remain frozen at the stopped iterate. -/
theorem svrgDPOuter_eq_at_stopIndex_of_ge {A : ∀ i : Fin N, X →L[ℝ] Y i} {yδ : PiLp 2 Y}
    {m : ℕ} {τ δ γ₀ γ₁ : ℝ} {x₀ : X} {ω : SamplePath N}
    (h : ∃ k : ℕ, ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ k ω) - yδ‖ ≤ τ * δ)
    {n : ℕ} (hn : svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω ≤ n) :
    svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω =
      svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω) ω := by
  have hstop := norm_svrgDPOuter_sub_le_at_stopIndex h
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    have hk : ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ k ω) - yδ‖ ≤ τ * δ := by
      rwa [ih]
    rw [svrgDPOuter_succ_of_le hk, ih]

end StopIndex

private lemma young_linear_le_sq {a c δ r : ℝ} (ha : 0 < a) :
    2 * c * δ * r ≤ a * r ^ 2 + c ^ 2 / a * δ ^ 2 := by
  have hsq : 0 ≤ (r - c / a * δ) ^ 2 := sq_nonneg _
  have hexp : a * r ^ 2 + c ^ 2 / a * δ ^ 2 - 2 * c * δ * r = a * (r - c / a * δ) ^ 2 := by
    field_simp [ha.ne']
    ring
  have hnn : 0 ≤ a * r ^ 2 + c ^ 2 / a * δ ^ 2 - 2 * c * δ * r := by
    rw [hexp]; exact mul_nonneg ha.le hsq
  linarith

section InnerBound

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]

private lemma neg_inner_sub_sol_le {A : ∀ i : Fin N, X →L[ℝ] Y i} {y yδ : PiLp 2 Y} {xdag : X}
    {δ : ℝ} (hxdag : piLp2 A xdag = y) (hyδ : ‖yδ - y‖ ≤ δ) (x : X) :
    -⟪piLp2 A (x - xdag), piLp2 A x - yδ⟫_ℝ ≤
      -‖piLp2 A x - yδ‖ ^ 2 + δ * ‖piLp2 A x - yδ‖ := by
  let r := piLp2 A x - yδ
  have hdecomp : piLp2 A (x - xdag) = r + (yδ - y) := by
    dsimp only [r]; rw [map_sub, hxdag]; abel
  rw [hdecomp, inner_add_left, real_inner_self_eq_norm_sq]
  have hcs : -⟪yδ - y, r⟫_ℝ ≤ ‖yδ - y‖ * ‖r‖ :=
    (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm (yδ - y) r))
  have hδ : ‖yδ - y‖ * ‖r‖ ≤ δ * ‖r‖ := mul_le_mul_of_nonneg_right hyδ (norm_nonneg r)
  dsimp only [r] at hcs hδ ⊢
  linarith

end InnerBound

section DiscrepancyTermination

variable {N : ℕ} [NeZero N]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

private lemma inner_dp_step_ae {A : ∀ i : Fin N, X →L[ℝ] Y i} {y yδ : PiLp 2 Y} {xdag : X}
    {τ δ γ₀ γ₁ : ℝ} (hxdag : piLp2 A xdag = y) (hyδ : ‖yδ - y‖ ≤ δ)
    (hγ₁ : 0 < γ₁) (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A) (m : ℕ) (x₀ : X) (n k : ℕ) :
    (sampleMeasure N)[fun ω ↦
        ‖svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n (k + 1) ω - xdag‖ ^ 2 | epochFiltration N m n]
      ≤ᵐ[sampleMeasure N]
      (sampleMeasure N)[fun ω ↦
          ‖svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k ω - xdag‖ ^ 2 | epochFiltration N m n] +
        fun ω ↦ svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
          (γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
            2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
              ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let u : SamplePath N → X × X :=
    fun ω ↦ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω, svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k ω)
  have hu : DependsOnFinset (pastPairs m n k) u :=
    ((dependsOnFinset_svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n).mono
      (fun p hp ↦ by simp only [mem_pastPairs] at hp ⊢; omega)).prodMk
      (dependsOnFinset_svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k)
  let ψ : X × X → Fin N → ℝ := fun p i ↦
    ‖p.2 - (γ₁ * svrgDPFlag A yδ τ δ p.1) • svrgStochGrad A yδ p.1 p.2 i - xdag‖ ^ 2
  have hstep_eq : (fun ω ↦ ‖svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n (k + 1) ω - xdag‖ ^ 2) =
      fun ω ↦ ψ (u ω) (ω (n, k)) := by
    ext ω; simp [ψ, u]
  have hcond := DependsOnFinset.condExp_stepFiltration_coord hu ψ
  rw [← hstep_eq] at hcond
  have hpnt (ω : SamplePath N) :
      (N : ℝ)⁻¹ • ∑ i : Fin N, ψ (u ω) i ≤
        ‖svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k ω - xdag‖ ^ 2 +
          svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
            (γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
              2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
                ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2) := by
    rw [smul_eq_mul]
    dsimp only [ψ, u]
    set xs := svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω
    set xk := svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k ω
    rcases svrgDPFlag_eq_zero_or_one A yδ τ δ xs with hμ | hμ
    · simp_rw [hμ, mul_zero, zero_smul, sub_zero]
      rw [zero_mul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hN.ne']
    · rw [hμ, mul_one, one_mul]
      have havg := avg_norm_sub_smul_svrgStochGrad_sub_sq_le A yδ γ₁ xs xk xdag
      have hinner := neg_inner_sub_sol_le hxdag hyδ xk
      set rk := piLp2 A xk - yδ
      have hmul_inner :
          -(2 * γ₁ / (N : ℝ) * ⟪piLp2 A (xk - xdag), rk⟫_ℝ) ≤
            -(2 * γ₁ / (N : ℝ)) * ‖rk‖ ^ 2 + 2 * (γ₁ / (N : ℝ)) * δ * ‖rk‖ := by
        have h1 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * γ₁ / (N : ℝ))
        have h1L : 2 * γ₁ / (N : ℝ) * -⟪piLp2 A (xk - xdag), rk⟫_ℝ =
            -(2 * γ₁ / (N : ℝ) * ⟪piLp2 A (xk - xdag), rk⟫_ℝ) := by ring
        have h1R : 2 * γ₁ / (N : ℝ) * (-‖rk‖ ^ 2 + δ * ‖rk‖) =
            -(2 * γ₁ / (N : ℝ)) * ‖rk‖ ^ 2 + 2 * (γ₁ / (N : ℝ)) * δ * ‖rk‖ := by ring
        linarith
      have hyoung : 2 * (γ₁ / (N : ℝ)) * δ * ‖rk‖ ≤
          (2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) * ‖rk‖ ^ 2 +
            (γ₁ / (N : ℝ)) ^ 2 /
              (2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) * δ ^ 2 :=
        young_linear_le_sq (by positivity)
      have hsimp_young :
          (γ₁ / (N : ℝ)) ^ 2 /
              (2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) * δ ^ 2 =
            γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) := by
        field_simp [hN.ne', hγ₁.ne', hL₁.ne']
      have hring_cancel :
          -(2 * γ₁ / (N : ℝ)) * ‖rk‖ ^ 2 +
            (2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) * ‖rk‖ ^ 2 +
            2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖rk‖ ^ 2 = 0 := by ring
      rw [hsimp_young] at hyoung
      linarith
  let rhs_k : SamplePath N → ℝ := fun ω ↦ ‖svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k ω - xdag‖ ^ 2
  let rhs_snap : SamplePath N → ℝ := fun ω ↦
    svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
      (γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
        2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
          ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2)
  have hstep_le :
      (sampleMeasure N)[fun ω ↦ ‖svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n (k + 1) ω - xdag‖ ^ 2 |
        stepFiltration N m n k] ≤ᵐ[sampleMeasure N] fun ω ↦ rhs_k ω + rhs_snap ω :=
    hcond.trans_le (Filter.Eventually.of_forall hpnt)
  have hdep_k : DependsOnFinset (pastPairs m n k) rhs_k :=
    (dependsOnFinset_svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k).comp fun x ↦ ‖x - xdag‖ ^ 2
  have hdep_snap : DependsOnFinset (pastPairs m n 0) rhs_snap :=
    (dependsOnFinset_svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n).comp fun x ↦
      svrgDPFlag A yδ τ δ x *
        (γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
          2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A x - yδ‖ ^ 2)
  have htower := condExp_condExp_of_le
    (f := fun ω ↦ ‖svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n (k + 1) ω - xdag‖ ^ 2)
    (μ := sampleMeasure N) (epochFiltration_le_stepFiltration N m n k) (stepFiltration_le N m n k)
  have hmono := condExp_mono (m := epochFiltration N m n) integrable_condExp
    ((DependsOnFinset.integrable hdep_k).add (DependsOnFinset.integrable hdep_snap)) hstep_le
  have hadd := condExp_add (DependsOnFinset.integrable hdep_k)
    (DependsOnFinset.integrable hdep_snap) (epochFiltration N m n)
  have hfix := DependsOnFinset.condExp_epochFiltration_eq hdep_snap
  exact htower.symm.trans_le (hmono.trans_eq (hadd.trans (by rw [hfix])))

/-- Epoch-conditional error decrease under the discrepancy principle:
$\mathbb{E}[\|x_{n+1}^\delta - x^\dagger\|^2 \mid \mathcal{F}_n] \le \|x_n^\delta - x^\dagger\|^2 -
c_1 \mu_n \|A x_n^\delta - y^\delta\|^2$. -/
theorem condExp_norm_svrgDPOuter_sub_sq_succ_le {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {xdag : X} {τ δ γ₀ γ₁ : ℝ}
    (hxdag : piLp2 A xdag = y) (hyδ : ‖yδ - y‖ ≤ δ)
    (hτ : 1 < τ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A) (m : ℕ) (x₀ : X) (n : ℕ) :
    (sampleMeasure N)[fun ω ↦
        ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (n + 1) ω - xdag‖ ^ 2 | epochFiltration N m n]
      ≤ᵐ[sampleMeasure N]
      fun ω ↦ ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 -
        svrgDPConst A m τ γ₀ γ₁ *
          (svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
            ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hτ₀ : 0 < τ := zero_lt_one.trans hτ
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hyδ
  have hrew_succ : (fun ω ↦ ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (n + 1) ω - xdag‖ ^ 2) =
      fun ω ↦ ‖svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n m ω - xdag‖ ^ 2 := by
    ext ω; rw [svrgDPOuter_succ]
  rw [hrew_succ]
  have htele : ∀ k : ℕ,
      (sampleMeasure N)[fun ω ↦
          ‖svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k ω - xdag‖ ^ 2 | epochFiltration N m n]
        ≤ᵐ[sampleMeasure N]
        fun ω ↦ ‖svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n 0 ω - xdag‖ ^ 2 +
          (k : ℝ) * (svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
            (γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
              2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
                ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2)) := by
    intro k
    induction k with
    | zero =>
      have hfix := DependsOnFinset.condExp_epochFiltration_eq
        ((dependsOnFinset_svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n 0).comp fun x ↦ ‖x - xdag‖ ^ 2)
      rw [hfix]
      exact Filter.Eventually.of_forall fun _ ↦ by simp
    | succ k ih =>
      refine (inner_dp_step_ae hxdag hyδ hγ₁ hL₁ m x₀ n k).trans ?_
      filter_upwards [ih] with ω hω
      push_cast [Nat.cast_add, Nat.cast_one]
      dsimp only [Pi.add_apply] at hω ⊢
      linarith
  refine (htele m).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rcases lt_or_ge (τ * δ)
      ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ with hgt | hle
  · have hflag : svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) = 1 :=
      svrgDPFlag_eq_one_of_lt hgt
    have hzero_step : svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n 0 ω =
        svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω -
          γ₀ • svrgFullGrad A yδ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) := by
      rw [svrgDPInner_zero, hflag, mul_one]
    rw [hzero_step, hflag, one_mul, one_mul]
    set xn := svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω
    set rn := piLp2 A xn - yδ
    have houter := norm_sub_smul_svrgFullGrad_sub_sq_le A yδ γ₀ xn xdag
    have hinner := neg_inner_sub_sol_le hxdag hyδ xn
    have hmul_outer :
        -(2 * γ₀ * ⟪piLp2 A (xn - xdag), rn⟫_ℝ) ≤
          -(2 * γ₀) * ‖rn‖ ^ 2 + 2 * γ₀ * δ * ‖rn‖ := by
      have h1 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * γ₀)
      have h1L : 2 * γ₀ * -⟪piLp2 A (xn - xdag), rn⟫_ℝ =
          -(2 * γ₀ * ⟪piLp2 A (xn - xdag), rn⟫_ℝ) := by ring
      have h1R : 2 * γ₀ * (-‖rn‖ ^ 2 + δ * ‖rn‖) =
          -(2 * γ₀) * ‖rn‖ ^ 2 + 2 * γ₀ * δ * ‖rn‖ := by ring
      linarith
    have hδ_le : δ ≤ ‖rn‖ / τ := by
      rw [le_div_iff₀ hτ₀]
      linarith
    have hδ_sq_le : δ ^ 2 ≤ ‖rn‖ ^ 2 / τ ^ 2 :=
      (pow_le_pow_left₀ hδ₀ hδ_le 2).trans_eq (div_pow ‖rn‖ τ 2)
    have hlin_dp : 2 * γ₀ * δ * ‖rn‖ ≤ 2 * γ₀ / τ * ‖rn‖ ^ 2 := by
      calc
        2 * γ₀ * δ * ‖rn‖ ≤ 2 * γ₀ * (‖rn‖ / τ) * ‖rn‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le (by positivity))
            (norm_nonneg rn)
        _ = 2 * γ₀ / τ * ‖rn‖ ^ 2 := by ring
    have hsq_dp :
        (m : ℝ) * γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) ≤
          (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A) * τ ^ 2) * ‖rn‖ ^ 2 := by
      calc
        (m : ℝ) * γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A))
          = ((m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A))) * δ ^ 2 := by ring
        _ ≤ ((m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A))) * (‖rn‖ ^ 2 / τ ^ 2) :=
            mul_le_mul_of_nonneg_left hδ_sq_le (by positivity)
        _ = (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A) * τ ^ 2) * ‖rn‖ ^ 2 := by
            field_simp [hN.ne', hL₁.ne', hτ₀.ne']
    have halg_lhs :
        (m : ℝ) * (γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
          2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖rn‖ ^ 2) =
          (m : ℝ) * γ₁ * δ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) +
            2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖rn‖ ^ 2 := by
      ring
    have halg_rhs :
        (2 * γ₀ - 2 * γ₀ / τ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
          2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) -
          (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A) * τ ^ 2)) * ‖rn‖ ^ 2 =
          (2 * γ₀) * ‖rn‖ ^ 2 - 2 * γ₀ / τ * ‖rn‖ ^ 2 -
            γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 * ‖rn‖ ^ 2 -
            2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) * ‖rn‖ ^ 2 -
            (m : ℝ) * γ₁ / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A) * τ ^ 2) * ‖rn‖ ^ 2 := by
      ring
    rw [svrgDPConst_def, halg_lhs, halg_rhs]
    linarith
  · have hflag : svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) = 0 :=
      svrgDPFlag_eq_zero_of_le hle
    have hfreeze : svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n 0 ω = svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω :=
      svrgDPInner_eq_outer_of_le hle 0
    rw [hfreeze, hflag, zero_mul, mul_zero, add_zero, zero_mul, mul_zero, sub_zero]

/-- Full-expectation epoch error decrease under the discrepancy principle:
$\mathbb{E}[\|x_{n+1}^\delta - x^\dagger\|^2] \le \mathbb{E}[\|x_n^\delta - x^\dagger\|^2] -
c_1 \mathbb{E}[\mu_n \|A x_n^\delta - y^\delta\|^2]$ for every epoch $n \ge 0$. -/
theorem expect_norm_svrgDPOuter_sub_sq_succ_le {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {xdag : X} {τ δ γ₀ γ₁ : ℝ}
    (hxdag : piLp2 A xdag = y) (hyδ : ‖yδ - y‖ ≤ δ)
    (hτ : 1 < τ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A) (m : ℕ) (x₀ : X) (n : ℕ) :
    ∫ ω, ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (n + 1) ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
      (∫ ω, ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N) -
        svrgDPConst A m τ γ₀ γ₁ *
          ∫ ω, svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
            ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2 ∂sampleMeasure N := by
  have hcond := condExp_norm_svrgDPOuter_sub_sq_succ_le hxdag hyδ hτ hγ₀ hγ₁ hL₁ m x₀ n
  let fn : SamplePath N → ℝ := fun ω ↦ ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω - xdag‖ ^ 2
  let gn : SamplePath N → ℝ := fun ω ↦
    svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
      ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2
  have hint_fn : Integrable fn (sampleMeasure N) :=
    DependsOnFinset.integrable
      ((dependsOnFinset_svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n).comp fun x ↦ ‖x - xdag‖ ^ 2)
  have hint_gn : Integrable gn (sampleMeasure N) :=
    DependsOnFinset.integrable
      ((dependsOnFinset_svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n).comp fun x ↦
        svrgDPFlag A yδ τ δ x * ‖piLp2 A x - yδ‖ ^ 2)
  calc
    ∫ ω, ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (n + 1) ω - xdag‖ ^ 2 ∂sampleMeasure N
      = ∫ ω, (sampleMeasure N)[fun ω' ↦
          ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (n + 1) ω' - xdag‖ ^ 2 |
          epochFiltration N m n] ω ∂sampleMeasure N :=
        (integral_condExp (epochFiltration_le N m n)).symm
    _ ≤ ∫ ω, (fn ω - svrgDPConst A m τ γ₀ γ₁ * gn ω) ∂sampleMeasure N :=
        integral_mono_ae integrable_condExp (hint_fn.sub (hint_gn.const_mul _)) hcond
    _ = (∫ ω, fn ω ∂sampleMeasure N) -
          svrgDPConst A m τ γ₀ γ₁ * ∫ ω, gn ω ∂sampleMeasure N := by
        rw [integral_sub hint_fn (hint_gn.const_mul _), integral_const_mul]

/-- Telescoped residual-sum estimate
$c_1 \sum_{n=0}^l \mathbb{E}[\mu_n \|A x_n^\delta - y^\delta\|^2] \le \|x_0 - x^\dagger\|^2$ for
every integer $l \ge 0$. -/
theorem sum_expect_svrgDPFlag_norm_sub_sq_le {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {xdag : X} {τ δ γ₀ γ₁ : ℝ}
    (hxdag : piLp2 A xdag = y) (hyδ : ‖yδ - y‖ ≤ δ)
    (hτ : 1 < τ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A) (m : ℕ) (x₀ : X) (l : ℕ) :
    svrgDPConst A m τ γ₀ γ₁ *
        ∑ n ∈ Finset.range (l + 1),
          ∫ ω, svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
            ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2 ∂sampleMeasure N ≤
      ‖x₀ - xdag‖ ^ 2 := by
  have htele : ∀ k : ℕ,
      svrgDPConst A m τ γ₀ γ₁ *
          ∑ n ∈ Finset.range k,
            ∫ ω, svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
              ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2 ∂sampleMeasure N ≤
        ‖x₀ - xdag‖ ^ 2 -
          ∫ ω, ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ k ω - xdag‖ ^ 2 ∂sampleMeasure N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hstep := expect_norm_svrgDPOuter_sub_sq_succ_le hxdag hyδ hτ hγ₀ hγ₁ hL₁ m x₀ k
      linarith
  have hnn : 0 ≤ ∫ ω, ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (l + 1) ω - xdag‖ ^ 2 ∂sampleMeasure N :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith [htele (l + 1)]

/-- The non-termination event $\{\omega \mid \forall n \ge 0,\; \tau \delta <
\|A x_n^\delta(\omega) - y^\delta\|\}$ has probability zero whenever $\delta > 0$ and
`svrgDPConst A m τ γ₀ γ₁ > 0`. -/
theorem measure_forall_gt_svrgDPOuter_eq_zero {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {xdag : X} {m : ℕ} {τ δ γ₀ γ₁ : ℝ}
    (hxdag : piLp2 A xdag = y) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hτ : 1 < τ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hc₁ : 0 < svrgDPConst A m τ γ₀ γ₁) (x₀ : X) :
    sampleMeasure N {ω | ∀ n : ℕ,
      τ * δ < ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖} = 0 := by
  have hτ₀ : 0 < τ := zero_lt_one.trans hτ
  let E : Set (SamplePath N) := {ω | ∀ n : ℕ,
    τ * δ < ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖}
  have hE_eq : E = ⋂ n : ℕ,
      {ω | τ * δ < ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖} := by
    ext ω; simp [E]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    refine MeasurableSet.iInter fun n ↦ ?_
    have hsm : StronglyMeasurable
        (fun ω ↦ ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖) :=
      DependsOnFinset.stronglyMeasurable
        ((dependsOnFinset_svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n).comp fun x ↦ ‖piLp2 A x - yδ‖)
    exact measurableSet_lt measurable_const hsm.measurable
  have hterm_ge (n : ℕ) :
      (sampleMeasure N).real E * (τ * δ) ^ 2 ≤
        ∫ ω, svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
          ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2 ∂sampleMeasure N := by
    have hint_gn : Integrable
        (fun ω ↦ svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
          ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2)
        (sampleMeasure N) :=
      DependsOnFinset.integrable
        ((dependsOnFinset_svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n).comp fun x ↦
          svrgDPFlag A yδ τ δ x * ‖piLp2 A x - yδ‖ ^ 2)
    calc
      (sampleMeasure N).real E * (τ * δ) ^ 2
        = ∫ ω, E.indicator (fun _ ↦ (τ * δ) ^ 2) ω ∂sampleMeasure N := by
            rw [integral_indicator_const _ hE_meas, smul_eq_mul]
      _ ≤ ∫ ω, svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
            ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2 ∂sampleMeasure N := by
            refine integral_mono ((integrable_const _).indicator hE_meas) hint_gn fun ω ↦ ?_
            by_cases hω : ω ∈ E
            · rw [Set.indicator_of_mem hω, svrgDPFlag_eq_one_of_lt (hω n), one_mul]
              exact pow_le_pow_left₀ (by positivity) (hω n).le 2
            · rw [Set.indicator_of_notMem hω]
              exact mul_nonneg (svrgDPFlag_nonneg _ _ _ _ _) (sq_nonneg _)
  have hbound (l : ℕ) :
      svrgDPConst A m τ γ₀ γ₁ * ((l : ℝ) + 1) * (τ * δ) ^ 2 * (sampleMeasure N).real E ≤
        ‖x₀ - xdag‖ ^ 2 := by
    have hsum_ge :
        ((l : ℝ) + 1) * ((sampleMeasure N).real E * (τ * δ) ^ 2) ≤
          ∑ n ∈ Finset.range (l + 1),
            ∫ ω, svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
              ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2 ∂sampleMeasure N := by
      calc
        ((l : ℝ) + 1) * ((sampleMeasure N).real E * (τ * δ) ^ 2)
          = ∑ _n ∈ Finset.range (l + 1), (sampleMeasure N).real E * (τ * δ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ n ∈ Finset.range (l + 1),
              ∫ ω, svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
                ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2 ∂sampleMeasure N :=
            Finset.sum_le_sum fun n _ ↦ hterm_ge n
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hc₁.le
    have hdp2 := sum_expect_svrgDPFlag_norm_sub_sq_le hxdag hyδ hτ hγ₀ hγ₁ hL₁ m x₀ l
    linarith
  have hreal_zero : (sampleMeasure N).real E = 0 := by
    by_contra hne
    have hpos : 0 < (sampleMeasure N).real E :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have hden_pos : 0 < svrgDPConst A m τ γ₀ γ₁ * (τ * δ) ^ 2 * (sampleMeasure N).real E := by
      positivity
    obtain ⟨l, hl⟩ := exists_nat_gt
      (‖x₀ - xdag‖ ^ 2 / (svrgDPConst A m τ γ₀ γ₁ * (τ * δ) ^ 2 * (sampleMeasure N).real E))
    have hlt := (div_lt_iff₀ hden_pos).mp hl
    have hbl := hbound l
    have hexp :
        svrgDPConst A m τ γ₀ γ₁ * ((l : ℝ) + 1) * (τ * δ) ^ 2 * (sampleMeasure N).real E =
          (l : ℝ) * (svrgDPConst A m τ γ₀ γ₁ * (τ * δ) ^ 2 * (sampleMeasure N).real E) +
            svrgDPConst A m τ γ₀ γ₁ * (τ * δ) ^ 2 * (sampleMeasure N).real E := by ring
    linarith
  rw [measureReal_def] at hreal_zero
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal_zero).resolve_right
    (measure_ne_top (sampleMeasure N) E)

/-- Almost-sure finite termination of SVRG under the discrepancy principle: for almost every sample
path $\omega$, there exists a finite epoch $n \in \mathbb{N}$ such that
$\|A x_n^\delta(\omega) - y^\delta\| \le \tau \delta$. -/
theorem ae_exists_norm_svrgDPOuter_sub_le {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {xdag : X} {m : ℕ} {τ δ γ₀ γ₁ : ℝ}
    (hxdag : piLp2 A xdag = y) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hτ : 1 < τ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hc₁ : 0 < svrgDPConst A m τ γ₀ γ₁) (x₀ : X) :
    ∀ᵐ ω ∂sampleMeasure N, ∃ n : ℕ,
      ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ≤ τ * δ := by
  rw [ae_iff]
  have hset : {ω : SamplePath N | ¬ ∃ n : ℕ,
      ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ≤ τ * δ} =
    {ω : SamplePath N | ∀ n : ℕ,
      τ * δ < ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖} := by
    ext ω; simp
  rw [hset]
  exact measure_forall_gt_svrgDPOuter_eq_zero hxdag hδ hyδ hτ hγ₀ hγ₁ hL₁ hc₁ x₀

/-- Almost-sure specification of the discrepancy stopping index $n_\delta =
\mathrm{svrgDPStopIndex}$: along almost every sample path $\omega$,
$\|A x_{n_\delta}^\delta(\omega) - y^\delta\| \le \tau \delta$, every prior epoch $n < n_\delta$
satisfies $\tau \delta < \|A x_n^\delta(\omega) - y^\delta\|$, and every subsequent epoch
$n \ge n_\delta$ stays frozen at $x_{n_\delta}^\delta(\omega)$. -/
theorem ae_svrgDPStopIndex_spec {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {xdag : X} {m : ℕ} {τ δ γ₀ γ₁ : ℝ}
    (hxdag : piLp2 A xdag = y) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hτ : 1 < τ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hc₁ : 0 < svrgDPConst A m τ γ₀ γ₁) (x₀ : X) :
    ∀ᵐ ω ∂sampleMeasure N,
      ‖piLp2 A
          (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω) ω) - yδ‖ ≤
        τ * δ ∧
      (∀ n < svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω,
        τ * δ < ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖) ∧
      (∀ n, svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω ≤ n →
        svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω =
          svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω) ω) := by
  filter_upwards [ae_exists_norm_svrgDPOuter_sub_le hxdag hδ hyδ hτ hγ₀ hγ₁ hL₁ hc₁ x₀] with ω hω
  exact ⟨norm_svrgDPOuter_sub_le_at_stopIndex hω,
    fun _ hn ↦ lt_norm_svrgDPOuter_sub_of_lt_stopIndex hn,
    fun _ hn ↦ svrgDPOuter_eq_at_stopIndex_of_ge hω hn⟩

/-- Full-expectation epoch error decrease under the literal inner step-size bound
$0 < \gamma_1 < 1 / L$. -/
theorem expect_norm_svrgDPOuter_sub_sq_succ_le_of_lt_inv {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {xdag : X} {τ δ γ₀ γ₁ : ℝ}
    (hxdag : piLp2 A xdag = y) (hyδ : ‖yδ - y‖ ≤ δ)
    (hτ : 1 < τ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hγ₁L : γ₁ < 1 / maxSqOpNorm A) (m : ℕ) (x₀ : X) (n : ℕ) :
    ∫ ω, ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (n + 1) ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
      (∫ ω, ‖svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N) -
        svrgDPConst A m τ γ₀ γ₁ *
          ∫ ω, svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) *
            ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ^ 2 ∂sampleMeasure N := by
  exact expect_norm_svrgDPOuter_sub_sq_succ_le hxdag hyδ hτ hγ₀ hγ₁
    ((lt_one_div_maxSqOpNorm_iff hγ₁).mp hγ₁L).2 m x₀ n

/-- Almost-sure finite termination of SVRG under the discrepancy principle and the literal inner
step-size bound $0 < \gamma_1 < 1 / L$. -/
theorem ae_exists_norm_svrgDPOuter_sub_le_of_lt_inv {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {xdag : X} {m : ℕ} {τ δ γ₀ γ₁ : ℝ}
    (hxdag : piLp2 A xdag = y) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hτ : 1 < τ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hγ₁L : γ₁ < 1 / maxSqOpNorm A)
    (hc₁ : 0 < svrgDPConst A m τ γ₀ γ₁) (x₀ : X) :
    ∀ᵐ ω ∂sampleMeasure N, ∃ n : ℕ,
      ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ≤ τ * δ := by
  exact ae_exists_norm_svrgDPOuter_sub_le hxdag hδ hyδ hτ hγ₀ hγ₁
    ((lt_one_div_maxSqOpNorm_iff hγ₁).mp hγ₁L).2 hc₁ x₀

/-- Almost-sure stopping-index specification under the literal inner step-size bound
$0 < \gamma_1 < 1 / L$. -/
theorem ae_svrgDPStopIndex_spec_of_lt_inv {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y yδ : PiLp 2 Y} {xdag : X} {m : ℕ} {τ δ γ₀ γ₁ : ℝ}
    (hxdag : piLp2 A xdag = y) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hτ : 1 < τ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hγ₁L : γ₁ < 1 / maxSqOpNorm A)
    (hc₁ : 0 < svrgDPConst A m τ γ₀ γ₁) (x₀ : X) :
    ∀ᵐ ω ∂sampleMeasure N,
      ‖piLp2 A
          (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω) ω) - yδ‖ ≤
        τ * δ ∧
      (∀ n < svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω,
        τ * δ < ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖) ∧
      (∀ n, svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω ≤ n →
        svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω =
          svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (svrgDPStopIndex A yδ m τ δ γ₀ γ₁ x₀ ω) ω) := by
  exact ae_svrgDPStopIndex_spec hxdag hδ hyδ hτ hγ₀ hγ₁
    ((lt_one_div_maxSqOpNorm_iff hγ₁).mp hγ₁L).2 hc₁ x₀

end DiscrepancyTermination

end Papers.arxiv_2403_12460
