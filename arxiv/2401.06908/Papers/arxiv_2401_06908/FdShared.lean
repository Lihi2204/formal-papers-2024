module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Mach, Zdenek Becvar, Mohammadsaleh
   Nikooroo, "Multi-hop Relaying with Mixed Half and Full Duplex Relays for Offloading to MEC",
   arXiv:2401.06908 (v1), https://arxiv.org/abs/2401.06908v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06908.HalfDuplex
public import Papers.arxiv_2401_06908.FdOrthogonal

/-!
# HD+FD--Shared Multi-Hop Relaying Optimization (Section IV.C, Lemma 3)

This module formalizes Section IV.C of Pavel Mach, Zdenek Becvar, and
Mohammadsaleh Nikooroo, *"Multi-hop Relaying with Mixed Half and Full Duplex Relays for Offloading
to MEC"* (`arXiv:2401.06908v1`), covering the coupled self-interference and cross-hop
interference power equations, their closed-form decoupled
solution, the sum energy expression, the reduced
optimization problem, Lemma 3 (convexity of `(P3)` and all its constraints via
factorization into positive, decreasing, convex functions), and intended-domain non-vacuity
witnesses for `(P1)`, `(P2)`, and `(P3)`.

## Main declarations

* `Papers.arxiv_2401_06908.fdSharedGamma` and `Papers.arxiv_2401_06908.fdSharedBeta`:
  spectral-efficiency factor $\Gamma = 2^{D/(t_2^{fd_s} b_2)} - 1$ and interference loop gain
  $\beta = \frac{g_{2,3} g_{2,2}}{g_2 g_3}$.
* `Papers.arxiv_2401_06908.fdSharedPower₂` and `Papers.arxiv_2401_06908.fdSharedPower₃`:
  closed-form decoupled powers $p_2, p_3$, with algebraic equivalence
  `fdSharedPower_solve_iff` to the coupled system– and
  positivity characterization `fdSharedPower_pos_iff`.
* `Papers.arxiv_2401_06908.fdSharedHopEnergy₂`, `Papers.arxiv_2401_06908.fdSharedHopEnergy₃`,
  `Papers.arxiv_2401_06908.fdSharedTotalEnergy`, and
  `Papers.arxiv_2401_06908.fdSharedReducedEnergy`: HD+FD--Shared sum energy objective.
* `Papers.arxiv_2401_06908.IsFdSharedFeasible`: feasible set of problem.
* `Papers.arxiv_2401_06908.lemma3_fdSharedObjective_convexOn` and
  `Papers.arxiv_2401_06908.lemma3_fdSharedFeasible_convex`: Lemma 3 (convexity of the objective
  and constraints of `(P3)`).
* `Papers.arxiv_2401_06908.exists_intendedDomain_hdFeasible`,
  `Papers.arxiv_2401_06908.exists_intendedDomain_fdOrthoFeasible`, and
  `Papers.arxiv_2401_06908.exists_intendedDomain_fdSharedFeasible`: concrete intended-domain
  feasibility witnesses at realistic 6G/MEC parameters.

## Source correspondence

Read against `Offloading_relaying_CR2.tex` (`arXiv:2401.06908v1`):
* `\label{IVc}` (lines 382–448):
  - Eqs. (23)–(24) `\label{p1_FD2}`, `\label{p2_FD2}` (lines 385, 390) and
    Eq. (25) `\label{pr1r2&pm_FD2}` (lines 396–400): `fdSharedGamma`, `fdSharedBeta`,
    `fdSharedPower₂`, `fdSharedPower₃`, `fdSharedPower_solve_iff`, `fdSharedPower_pos_iff`
  - Eq. (26) `\label{E_HDFD2}` (lines 404–406): `fdSharedHopEnergy₂`, `fdSharedHopEnergy₃`,
    `fdSharedTotalEnergy`
  - Eq. (27) `\label{P3}` (lines 411–423): `fdSharedReducedEnergy`, `IsFdSharedFeasible`
  - Lemma 3 (lines 432–445): `lemma3_fdSharedObjective_convexOn`, `lemma3_fdSharedFeasible_convex`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open Set

namespace Papers.arxiv_2401_06908

/-! ### Coupled SINR power equations and closed-form solution -/

/-- Dimensionless target SNR factor $\Gamma = 2^{D/(t_2^{fd_s} b_2)} - 1$. -/
def fdSharedGamma (D b₂ t₂ : ℝ) : ℝ :=
  rpowTwoDiv D (t₂ * b₂)

/-- Definitional unfolding of `fdSharedGamma`. -/
theorem fdSharedGamma_def (D b₂ t₂ : ℝ) :
    fdSharedGamma D b₂ t₂ = (2 : ℝ) ^ (D / (t₂ * b₂)) - 1 := rfl

/-- Interference loop gain $\beta = \frac{g_{2,3} g_{2,2}}{g_2 g_3}$. -/
def fdSharedBeta (g₂ g₃ g₂₂ g₂₃ : ℝ) : ℝ :=
  g₂₃ * g₂₂ / (g₂ * g₃)

/-- Definitional unfolding of `fdSharedBeta`. -/
theorem fdSharedBeta_def (g₂ g₃ g₂₂ g₂₃ : ℝ) :
    fdSharedBeta g₂ g₃ g₂₂ g₂₃ = g₂₃ * g₂₂ / (g₂ * g₃) := rfl

/-- Decoupled transmit power $p_2 = \frac{K_2 \Gamma}{g_2(1 - \beta\Gamma^2)}
\bigl(1 + \frac{g_{2,2}\Gamma}{g_3}\bigr)$ at the first relay in HD+FD--Shared mode. -/
def fdSharedPower₂ (σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂ : ℝ) : ℝ :=
  let K₂ : ℝ := b₂ * (σ + I_b)
  let Γ : ℝ := fdSharedGamma D b₂ t₂
  let β : ℝ := fdSharedBeta g₂ g₃ g₂₂ g₂₃
  (K₂ * Γ / (g₂ * (1 - β * Γ ^ 2))) * (1 + g₂₂ * Γ / g₃)

/-- Decoupled transmit power $p_3 = \frac{K_2 \Gamma}{g_3(1 - \beta\Gamma^2)}
\bigl(1 + \frac{g_{2,3}\Gamma}{g_2}\bigr)$ at the second relay in HD+FD--Shared mode. -/
def fdSharedPower₃ (σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂ : ℝ) : ℝ :=
  let K₂ : ℝ := b₂ * (σ + I_b)
  let Γ : ℝ := fdSharedGamma D b₂ t₂
  let β : ℝ := fdSharedBeta g₂ g₃ g₂₂ g₂₃
  (K₂ * Γ / (g₃ * (1 - β * Γ ^ 2))) * (1 + g₂₃ * Γ / g₂)

/-- Exact equivalence between the coupled linear power system (\ref{p1_FD2})–(\ref{p2_FD2})
and the closed-form solution (\ref{pr1r2&pm_FD2}) whenever $g_2 \ne 0$, $g_3 \ne 0$, and
$1 - \beta\Gamma^2 \ne 0$. -/
theorem fdSharedPower_solve_iff {σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂ p₂ p₃ : ℝ}
    (hg₂ : g₂ ≠ 0) (hg₃ : g₃ ≠ 0)
    (hdet : 1 - fdSharedBeta g₂ g₃ g₂₂ g₂₃ * (fdSharedGamma D b₂ t₂) ^ 2 ≠ 0) :
    (p₂ = (b₂ * (σ + I_b) + p₃ * g₂₂) / g₂ * fdSharedGamma D b₂ t₂ ∧
     p₃ = (b₂ * (σ + I_b) + p₂ * g₂₃) / g₃ * fdSharedGamma D b₂ t₂) ↔
      (p₂ = fdSharedPower₂ σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂ ∧
       p₃ = fdSharedPower₃ σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂) := by
  set K₂ : ℝ := b₂ * (σ + I_b)
  set Γ : ℝ := fdSharedGamma D b₂ t₂
  have h1m : 1 - fdSharedBeta g₂ g₃ g₂₂ g₂₃ * Γ ^ 2 =
      (g₂ * g₃ - g₂₃ * g₂₂ * Γ ^ 2) / (g₂ * g₃) := by
    dsimp [fdSharedBeta]
    field_simp [hg₂, hg₃]
  have hdet' : g₂ * g₃ - g₂₃ * g₂₂ * Γ ^ 2 ≠ 0 := by
    rw [h1m, div_ne_zero_iff] at hdet
    exact hdet.1
  have hp2_eq : fdSharedPower₂ σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂ =
      K₂ * Γ * (g₃ + g₂₂ * Γ) / (g₂ * g₃ - g₂₃ * g₂₂ * Γ ^ 2) := by
    dsimp [fdSharedPower₂]
    rw [h1m, ← mul_div_assoc, mul_div_mul_left _ _ hg₂]
    field_simp [hg₃, hdet']
    ring
  have hp3_eq : fdSharedPower₃ σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂ =
      K₂ * Γ * (g₂ + g₂₃ * Γ) / (g₂ * g₃ - g₂₃ * g₂₂ * Γ ^ 2) := by
    dsimp [fdSharedPower₃]
    rw [h1m, mul_comm g₂ g₃, ← mul_div_assoc, mul_div_mul_left _ _ hg₃]
    field_simp [hg₂, hdet']
    ring
  rw [hp2_eq, hp3_eq]
  constructor
  · rintro ⟨hp2, hp3⟩
    rw [div_mul_eq_mul_div, eq_div_iff hg₂] at hp2
    rw [div_mul_eq_mul_div, eq_div_iff hg₃] at hp3
    constructor
    · rw [eq_div_iff hdet']
      linear_combination g₃ * hp2 + g₂₂ * Γ * hp3
    · rw [eq_div_iff hdet']
      linear_combination g₂ * hp3 + g₂₃ * Γ * hp2
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp [hg₂, hg₃]
      have hd : -(Γ ^ 2 * g₂₂ * g₂₃) + g₃ * g₂ ≠ 0 := by convert hdet' using 1; ring
      linear_combination K₂ * Γ * mul_inv_cancel₀ hd
    · field_simp [hg₂, hg₃]
      have hd : -(Γ ^ 2 * g₂₃ * g₂₂) + g₂ * g₃ ≠ 0 := by convert hdet' using 1; ring
      linear_combination K₂ * Γ * mul_inv_cancel₀ hd

/-- Positivity characterization for the closed-form shared-bandwidth relay powers: for positive
channel gains and $0 < \Gamma$, both $p_2 > 0$ and $p_3 > 0$ hold if and only if the
interference stability condition $\beta\Gamma^2 < 1$ is satisfied. -/
theorem fdSharedPower_pos_iff {σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂ : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hb₂ : 0 < b₂) (ht₂ : 0 < t₂)
    (hg₂ : 0 < g₂) (hg₃ : 0 < g₃) (hg₂₂ : 0 ≤ g₂₂) (hg₂₃ : 0 ≤ g₂₃) :
    (0 < fdSharedPower₂ σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂ ∧
     0 < fdSharedPower₃ σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂) ↔
      fdSharedBeta g₂ g₃ g₂₂ g₂₃ * (fdSharedGamma D b₂ t₂) ^ 2 < 1 := by
  set K₂ : ℝ := b₂ * (σ + I_b)
  set Γ : ℝ := fdSharedGamma D b₂ t₂
  set β : ℝ := fdSharedBeta g₂ g₃ g₂₂ g₂₃
  have hK₂ : 0 < K₂ := mul_pos hb₂ hN
  have hΓ : 0 < Γ := rpowTwoDiv_pos hD (mul_pos ht₂ hb₂)
  have hf₂ : 0 < 1 + g₂₂ * Γ / g₃ := by positivity
  have hf₃ : 0 < 1 + g₂₃ * Γ / g₂ := by positivity
  dsimp [fdSharedPower₂, fdSharedPower₃]
  constructor
  · rintro ⟨hp2, _⟩
    have hq2 : 0 < K₂ * Γ / (g₂ * (1 - β * Γ ^ 2)) :=
      pos_of_mul_pos_left hp2 hf₂.le
    have hden : 0 < g₂ * (1 - β * Γ ^ 2) := (div_pos_iff_of_pos_left (mul_pos hK₂ hΓ)).1 hq2
    have h1m : 0 < 1 - β * Γ ^ 2 := pos_of_mul_pos_right hden hg₂.le
    linarith
  · intro hstab
    have h1m : 0 < 1 - β * Γ ^ 2 := sub_pos.2 hstab
    exact ⟨mul_pos (div_pos (mul_pos hK₂ hΓ) (mul_pos hg₂ h1m)) hf₂,
      mul_pos (div_pos (mul_pos hK₂ hΓ) (mul_pos hg₃ h1m)) hf₃⟩

/-! ### Shared-bandwidth energy objective and factor-decomposition convexity (Lemma 3) -/

/-- Second-hop transmission energy $E_2^{fd_s} = t_2^{fd_s} p_2$ in HD+FD--Shared mode. -/
def fdSharedHopEnergy₂ (σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂ : ℝ) : ℝ :=
  t₂ * fdSharedPower₂ σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂

/-- Third-hop transmission energy $E_3^{fd_s} = t_2^{fd_s} p_3$ in HD+FD--Shared mode. -/
def fdSharedHopEnergy₃ (σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂ : ℝ) : ℝ :=
  t₂ * fdSharedPower₃ σ I_b D g₂ g₃ g₂₂ g₂₃ b₂ t₂

/-- Total three-hop energy $E_1^{hd} + E_2^{fd_s} + E_3^{fd_s}$. -/
def fdSharedTotalEnergy (σ I_b D : ℝ) (g : Fin 3 → ℝ) (g₂₂ g₂₃ b₁ b₂ t₁ t₂ : ℝ) : ℝ :=
  hdHopEnergy σ I_b D b₁ t₁ (g 0) +
    fdSharedHopEnergy₂ σ I_b D (g 1) (g 2) g₂₂ g₂₃ b₂ t₂ +
    fdSharedHopEnergy₃ σ I_b D (g 1) (g 2) g₂₂ g₂₃ b₂ t₂

/-- Reduced HD+FD--Shared sum energy objective of `(P3)` as a function of
$t = (t_1^{hd}, t_2^{fd_s}) \in \mathbb{R}^2$ at full bandwidth $b_1 = b_2 = b_3 = B_{\max}$. -/
def fdSharedReducedEnergy (σ I_b D B_max : ℝ) (g : Fin 3 → ℝ) (g₂₂ g₂₃ : ℝ) (t : Fin 2 → ℝ) :
    ℝ :=
  fdSharedTotalEnergy σ I_b D g g₂₂ g₂₃ B_max B_max (t 0) (t 1)

/-- Stability domain $\{t_2 > 0 \mid \beta \Gamma(t_2)^2 < 1\}$ for the full-duplex shared-bandwidth
slot duration $t_2^{fd_s}$. -/
def fdSharedStableSet (D B_max g₂ g₃ g₂₂ g₂₃ : ℝ) : Set ℝ :=
  {t₂ : ℝ | 0 < t₂ ∧ fdSharedBeta g₂ g₃ g₂₂ g₂₃ * (fdSharedGamma D B_max t₂) ^ 2 < 1}

/-- The stability domain `fdSharedStableSet` is convex whenever $D > 0, B_{\max} > 0, \beta \ge 0$.
-/
theorem convex_fdSharedStableSet {D B_max g₂ g₃ g₂₂ g₂₃ : ℝ}
    (hD : 0 < D) (hB : 0 < B_max) (hβ : 0 ≤ fdSharedBeta g₂ g₃ g₂₂ g₂₃) :
    Convex ℝ (fdSharedStableSet D B_max g₂ g₃ g₂₂ g₂₃) := by
  intro t₁ ⟨ht₁, hs₁⟩ t₂ ⟨ht₂, hs₂⟩ a b ha hb hab
  have ht_pos : 0 < a * t₁ + b * t₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, ht₂]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁) (mul_nonneg hb ht₂.le)
  refine ⟨ht_pos, ?_⟩
  have hmin_le : min t₁ t₂ ≤ a * t₁ + b * t₂ := by
    calc min t₁ t₂ = (a + b) * min t₁ t₂ := by rw [hab, one_mul]
      _ = a * min t₁ t₂ + b * min t₁ t₂ := by ring
      _ ≤ a * t₁ + b * t₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left t₁ t₂) ha)
            (mul_le_mul_of_nonneg_left (min_le_right t₁ t₂) hb)
  have hmin_pos : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  have hΓ_anti : fdSharedGamma D B_max (a * t₁ + b * t₂) ≤ fdSharedGamma D B_max (min t₁ t₂) :=
    (strictAntiOn_rpowTwoDiv hD).antitoneOn (mul_pos hmin_pos hB) (mul_pos ht_pos hB)
      (mul_le_mul_of_nonneg_right hmin_le hB.le)
  have hΓ_nonneg : 0 ≤ fdSharedGamma D B_max (a * t₁ + b * t₂) :=
    (rpowTwoDiv_pos hD (mul_pos ht_pos hB)).le
  have hΓmin_nonneg : 0 ≤ fdSharedGamma D B_max (min t₁ t₂) :=
    (rpowTwoDiv_pos hD (mul_pos hmin_pos hB)).le
  have hsq : (fdSharedGamma D B_max (a * t₁ + b * t₂)) ^ 2 ≤
      (fdSharedGamma D B_max (min t₁ t₂)) ^ 2 :=
    sq_le_sq.2 (by
      rw [abs_of_nonneg hΓ_nonneg, abs_of_nonneg hΓmin_nonneg]
      exact hΓ_anti)
  rcases le_total t₁ t₂ with h12 | h21
  · rw [min_eq_left h12] at hsq
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq hβ) hs₁
  · rw [min_eq_right h21] at hsq
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq hβ) hs₂

/-- Antitonicity of `fdSharedGamma D B_max` on $(0, \infty)$. -/
theorem antitoneOn_fdSharedGamma {D B_max : ℝ} (hD : 0 < D) (hB : 0 < B_max) :
    AntitoneOn (fdSharedGamma D B_max) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  exact (strictAntiOn_rpowTwoDiv hD).antitoneOn (mul_pos ht₁ hB) (mul_pos ht₂ hB)
    (mul_le_mul_of_nonneg_right h12 hB.le)

/-- Convexity of `fdSharedGamma D B_max` on $(0, \infty)$. -/
theorem convexOn_fdSharedGamma {D B_max : ℝ} (hD : 0 < D) (hB : 0 < B_max) :
    ConvexOn ℝ (Ioi 0) (fdSharedGamma D B_max) := by
  refine ⟨convex_Ioi 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  simp only [fdSharedGamma, smul_eq_mul]
  have hlin : (a * t₁ + b * t₂) * B_max = a * (t₁ * B_max) + b * (t₂ * B_max) := by ring
  rw [hlin]
  have hc := (convexOn_rpowTwoDiv hD).2 (mul_pos ht₁ hB) (mul_pos ht₂ hB) ha hb hab
  simpa only [smul_eq_mul] using hc

/-- Antitonicity of `fdSharedPower₂` on `fdSharedStableSet`. -/
theorem antitoneOn_fdSharedPower₂ {σ I_b D B_max g₂ g₃ g₂₂ g₂₃ : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max)
    (hg₂ : 0 < g₂) (hg₃ : 0 < g₃) (hg₂₂ : 0 ≤ g₂₂) (hg₂₃ : 0 ≤ g₂₃) :
    AntitoneOn (fdSharedPower₂ σ I_b D g₂ g₃ g₂₂ g₂₃ B_max)
      (fdSharedStableSet D B_max g₂ g₃ g₂₂ g₂₃) := by
  intro t₁ ⟨ht₁, hs₁⟩ t₂ ⟨ht₂, hs₂⟩ h12
  set K₂ : ℝ := B_max * (σ + I_b)
  set β : ℝ := fdSharedBeta g₂ g₃ g₂₂ g₂₃
  set Γ₁ : ℝ := fdSharedGamma D B_max t₁
  set Γ₂ : ℝ := fdSharedGamma D B_max t₂
  have hK₂ : 0 < K₂ := mul_pos hB hN
  have hβ : 0 ≤ β := by dsimp [β, fdSharedBeta]; positivity
  have hΓ₁_pos : 0 < Γ₁ := rpowTwoDiv_pos hD (mul_pos ht₁ hB)
  have hΓ₂_pos : 0 < Γ₂ := rpowTwoDiv_pos hD (mul_pos ht₂ hB)
  have hΓ_le : Γ₂ ≤ Γ₁ := antitoneOn_fdSharedGamma hD hB ht₁ ht₂ h12
  have h1m₁ : 0 < 1 - β * Γ₁ ^ 2 := sub_pos.2 hs₁
  have h1m₂ : 0 < 1 - β * Γ₂ ^ 2 := sub_pos.2 hs₂
  have h1m_le : 1 - β * Γ₁ ^ 2 ≤ 1 - β * Γ₂ ^ 2 := by
    have hsq : Γ₂ ^ 2 ≤ Γ₁ ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hΓ₂_pos, abs_of_pos hΓ₁_pos])
    nlinarith
  have hq_le : K₂ * Γ₂ / (g₂ * (1 - β * Γ₂ ^ 2)) ≤ K₂ * Γ₁ / (g₂ * (1 - β * Γ₁ ^ 2)) := by
    rw [div_le_div_iff₀ (mul_pos hg₂ h1m₂) (mul_pos hg₂ h1m₁)]
    have hnum : K₂ * Γ₂ ≤ K₂ * Γ₁ := mul_le_mul_of_nonneg_left hΓ_le hK₂.le
    have hden : g₂ * (1 - β * Γ₁ ^ 2) ≤ g₂ * (1 - β * Γ₂ ^ 2) :=
      mul_le_mul_of_nonneg_left h1m_le hg₂.le
    exact mul_le_mul hnum hden (mul_pos hg₂ h1m₁).le (mul_pos hK₂ hΓ₁_pos).le
  have hf_le : 1 + g₂₂ * Γ₂ / g₃ ≤ 1 + g₂₂ * Γ₁ / g₃ := by gcongr
  dsimp [fdSharedPower₂]
  exact mul_le_mul hq_le hf_le (by positivity)
    (div_nonneg (mul_nonneg hK₂.le hΓ₁_pos.le) (mul_pos hg₂ h1m₁).le)

/-- Antitonicity of `fdSharedPower₃` on `fdSharedStableSet`. -/
theorem antitoneOn_fdSharedPower₃ {σ I_b D B_max g₂ g₃ g₂₂ g₂₃ : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max)
    (hg₂ : 0 < g₂) (hg₃ : 0 < g₃) (hg₂₂ : 0 ≤ g₂₂) (hg₂₃ : 0 ≤ g₂₃) :
    AntitoneOn (fdSharedPower₃ σ I_b D g₂ g₃ g₂₂ g₂₃ B_max)
      (fdSharedStableSet D B_max g₂ g₃ g₂₂ g₂₃) := by
  intro t₁ ⟨ht₁, hs₁⟩ t₂ ⟨ht₂, hs₂⟩ h12
  set K₂ : ℝ := B_max * (σ + I_b)
  set β : ℝ := fdSharedBeta g₂ g₃ g₂₂ g₂₃
  set Γ₁ : ℝ := fdSharedGamma D B_max t₁
  set Γ₂ : ℝ := fdSharedGamma D B_max t₂
  have hK₂ : 0 < K₂ := mul_pos hB hN
  have hβ : 0 ≤ β := by dsimp [β, fdSharedBeta]; positivity
  have hΓ₁_pos : 0 < Γ₁ := rpowTwoDiv_pos hD (mul_pos ht₁ hB)
  have hΓ₂_pos : 0 < Γ₂ := rpowTwoDiv_pos hD (mul_pos ht₂ hB)
  have hΓ_le : Γ₂ ≤ Γ₁ := antitoneOn_fdSharedGamma hD hB ht₁ ht₂ h12
  have h1m₁ : 0 < 1 - β * Γ₁ ^ 2 := sub_pos.2 hs₁
  have h1m₂ : 0 < 1 - β * Γ₂ ^ 2 := sub_pos.2 hs₂
  have h1m_le : 1 - β * Γ₁ ^ 2 ≤ 1 - β * Γ₂ ^ 2 := by
    have hsq : Γ₂ ^ 2 ≤ Γ₁ ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hΓ₂_pos, abs_of_pos hΓ₁_pos])
    nlinarith
  have hq_le : K₂ * Γ₂ / (g₃ * (1 - β * Γ₂ ^ 2)) ≤ K₂ * Γ₁ / (g₃ * (1 - β * Γ₁ ^ 2)) := by
    rw [div_le_div_iff₀ (mul_pos hg₃ h1m₂) (mul_pos hg₃ h1m₁)]
    have hnum : K₂ * Γ₂ ≤ K₂ * Γ₁ := mul_le_mul_of_nonneg_left hΓ_le hK₂.le
    have hden : g₃ * (1 - β * Γ₁ ^ 2) ≤ g₃ * (1 - β * Γ₂ ^ 2) :=
      mul_le_mul_of_nonneg_left h1m_le hg₃.le
    exact mul_le_mul hnum hden (mul_pos hg₃ h1m₁).le (mul_pos hK₂ hΓ₁_pos).le
  have hf_le : 1 + g₂₃ * Γ₂ / g₂ ≤ 1 + g₂₃ * Γ₁ / g₂ := by gcongr
  dsimp [fdSharedPower₃]
  exact mul_le_mul hq_le hf_le (by positivity)
    (div_nonneg (mul_nonneg hK₂.le hΓ₁_pos.le) (mul_pos hg₃ h1m₁).le)

/-- Factor-decomposition convexity for `fdSharedHopEnergy₂` on `fdSharedStableSet` (Lemma 3):
$E_2^{fd_s}(t_2) = (t_2 K_2 \Gamma(t_2)) \cdot \frac{1}{g_2(1 - \beta\Gamma(t_2)^2)} \cdot
\bigl(1 + \frac{g_{2,2}\Gamma(t_2)}{g_3}\bigr)$ is a product of three positive, antitone,
convex functions on `fdSharedStableSet`, hence positive, antitone, and convex. -/
theorem lemma3_fdSharedHopEnergy₂_convexOn {σ I_b D B_max g₂ g₃ g₂₂ g₂₃ : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max)
    (hg₂ : 0 < g₂) (hg₃ : 0 < g₃) (hg₂₂ : 0 ≤ g₂₂) (hg₂₃ : 0 ≤ g₂₃) :
    ConvexOn ℝ (fdSharedStableSet D B_max g₂ g₃ g₂₂ g₂₃)
      (fdSharedHopEnergy₂ σ I_b D g₂ g₃ g₂₂ g₂₃ B_max) := by
  set S : Set ℝ := fdSharedStableSet D B_max g₂ g₃ g₂₂ g₂₃
  set K₂ : ℝ := B_max * (σ + I_b)
  set β : ℝ := fdSharedBeta g₂ g₃ g₂₂ g₂₃
  have hK₂ : 0 < K₂ := mul_pos hB hN
  have hβ : 0 ≤ β := by dsimp [β, fdSharedBeta]; positivity
  have hS_conv : Convex ℝ S := convex_fdSharedStableSet hD hB hβ
  have hS_sub : S ⊆ Ioi 0 := fun _ ht ↦ ht.1
  let f₁ : ℝ → ℝ := fun t₂ ↦ t₂ * K₂ * fdSharedGamma D B_max t₂
  let f₂ : ℝ → ℝ := fun t₂ ↦ (g₂ * (1 - β * (fdSharedGamma D B_max t₂) ^ 2))⁻¹
  let f₃ : ℝ → ℝ := fun t₂ ↦ 1 + g₂₂ * fdSharedGamma D B_max t₂ / g₃
  have hf₁_eq : f₁ = fun t₂ ↦ (σ + I_b) * mulRpowTwoDiv D (t₂ * B_max) := by
    ext t₂
    dsimp [f₁, K₂, fdSharedGamma]
    rw [mulRpowTwoDiv_def, rpowTwoDiv_def]
    ring
  have hf₁_nonneg : ∀ t₂ ∈ S, 0 ≤ f₁ t₂ := fun t₂ ht ↦ by
    rw [hf₁_eq]
    exact (mul_pos hN (mulRpowTwoDiv_pos hD (mul_pos ht.1 hB))).le
  have hf₁_anti : AntitoneOn f₁ S := by
    intro t₁ ht₁ t₂ ht₂ h12
    rw [hf₁_eq]
    exact mul_le_mul_of_nonneg_left
      ((strictAntiOn_mulRpowTwoDiv hD).antitoneOn (mul_pos ht₁.1 hB) (mul_pos ht₂.1 hB)
        (mul_le_mul_of_nonneg_right h12 hB.le)) hN.le
  have hf₁_conv : ConvexOn ℝ S f₁ := by
    rw [hf₁_eq]
    refine ⟨hS_conv, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hlin : (a * t₁ + b * t₂) * B_max = a * (t₁ * B_max) + b * (t₂ * B_max) := by ring
    simp only [smul_eq_mul, hlin]
    have hc := (convexOn_mulRpowTwoDiv hD).2 (mul_pos ht₁.1 hB) (mul_pos ht₂.1 hB) ha hb hab
    simp only [smul_eq_mul] at hc
    nlinarith
  have hΓ_conv : ConvexOn ℝ S (fdSharedGamma D B_max) :=
    (convexOn_fdSharedGamma hD hB).subset hS_sub hS_conv
  have hΓ_anti : AntitoneOn (fdSharedGamma D B_max) S :=
    (antitoneOn_fdSharedGamma hD hB).mono hS_sub
  have hΓ_nonneg : ∀ t₂ ∈ S, 0 ≤ fdSharedGamma D B_max t₂ :=
    fun t₂ ht ↦ (rpowTwoDiv_pos hD (mul_pos ht.1 hB)).le
  have hΓsq_conv : ConvexOn ℝ S (fun t₂ ↦ (fdSharedGamma D B_max t₂) ^ 2) := by
    have heq : (fun t₂ ↦ (fdSharedGamma D B_max t₂) ^ 2) =
        fdSharedGamma D B_max * fdSharedGamma D B_max := by
      ext t₂; simp [sq]
    rw [heq]
    exact (convexOn_mul_of_antitoneOn hΓ_conv hΓ_conv hΓ_nonneg hΓ_nonneg hΓ_anti hΓ_anti).2.2
  have hh_concave : ConcaveOn ℝ S (fun t₂ ↦ g₂ * (1 - β * (fdSharedGamma D B_max t₂) ^ 2)) := by
    have heq : (fun t₂ ↦ g₂ * (1 - β * (fdSharedGamma D B_max t₂) ^ 2)) =
        (fun _ ↦ g₂) - (fun t₂ ↦ (g₂ * β) * (fdSharedGamma D B_max t₂) ^ 2) := by
      ext t₂; simp only [Pi.sub_apply]; ring
    rw [heq]
    exact (concaveOn_const g₂ hS_conv).sub (hΓsq_conv.smul (mul_nonneg hg₂.le hβ))
  have hh_pos : ∀ t₂ ∈ S, 0 < g₂ * (1 - β * (fdSharedGamma D B_max t₂) ^ 2) :=
    fun t₂ ht ↦ mul_pos hg₂ (sub_pos.2 ht.2)
  have hf₂_nonneg : ∀ t₂ ∈ S, 0 ≤ f₂ t₂ := fun t₂ ht ↦ inv_nonneg.2 (hh_pos t₂ ht).le
  have hf₂_anti : AntitoneOn f₂ S := by
    intro t₁ ht₁ t₂ ht₂ h12
    dsimp [f₂]
    rw [inv_le_inv₀ (hh_pos t₂ ht₂) (hh_pos t₁ ht₁)]
    have hΓ_le := hΓ_anti ht₁ ht₂ h12
    have hsq : (fdSharedGamma D B_max t₂) ^ 2 ≤ (fdSharedGamma D B_max t₁) ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_nonneg (hΓ_nonneg t₂ ht₂), abs_of_nonneg (hΓ_nonneg t₁ ht₁)])
    have hβsq : β * (fdSharedGamma D B_max t₂) ^ 2 ≤ β * (fdSharedGamma D B_max t₁) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hβ
    nlinarith
  have hf₂_conv : ConvexOn ℝ S f₂ := by
    refine ⟨hS_conv, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    set h : ℝ → ℝ := fun t₂ ↦ g₂ * (1 - β * (fdSharedGamma D B_max t₂) ^ 2)
    have hh1 : 0 < h t₁ := hh_pos t₁ ht₁
    have hh2 : 0 < h t₂ := hh_pos t₂ ht₂
    have hhc : a * h t₁ + b * h t₂ ≤ h (a * t₁ + b * t₂) := hh_concave.2 ht₁ ht₂ ha hb hab
    have hcomb_pos : 0 < a * h t₁ + b * h t₂ := lt_of_lt_of_le
      (by rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; simp [hab, hh2]
          · exact add_pos_of_pos_of_nonneg (mul_pos ha' hh1) (mul_nonneg hb hh2.le))
      le_rfl
    have hinv_mono : (h (a * t₁ + b * t₂))⁻¹ ≤ (a * h t₁ + b * h t₂)⁻¹ :=
      (inv_le_inv₀ (hh_pos _ (hS_conv ht₁ ht₂ ha hb hab)) hcomb_pos).2 hhc
    have hinv_conv := (convexOn_zpow (-1)).2 hh1 hh2 ha hb hab
    simp only [zpow_neg_one, smul_eq_mul] at hinv_conv
    exact hinv_mono.trans hinv_conv
  have hf₃_nonneg : ∀ t₂ ∈ S, 0 ≤ f₃ t₂ := fun t₂ ht ↦ by
    dsimp [f₃]
    have := hΓ_nonneg t₂ ht
    positivity
  have hf₃_anti : AntitoneOn f₃ S := by
    intro t₁ ht₁ t₂ ht₂ h12
    dsimp [f₃]
    have := hΓ_anti ht₁ ht₂ h12
    gcongr
  have hf₃_conv : ConvexOn ℝ S f₃ := by
    have heq : f₃ = (fun _ ↦ (1 : ℝ)) + (fun t₂ ↦ (g₂₂ / g₃) * fdSharedGamma D B_max t₂) := by
      ext t₂; dsimp [f₃]; ring
    rw [heq]
    exact (convexOn_const 1 hS_conv).add (hΓ_conv.smul (div_nonneg hg₂₂ hg₃.le))
  obtain ⟨hf12_nonneg, hf12_anti, hf12_conv⟩ :=
    convexOn_mul_of_antitoneOn hf₁_conv hf₂_conv hf₁_nonneg hf₂_nonneg hf₁_anti hf₂_anti
  obtain ⟨_, _, hf123_conv⟩ :=
    convexOn_mul_of_antitoneOn hf12_conv hf₃_conv hf12_nonneg hf₃_nonneg hf12_anti hf₃_anti
  have heq_total : fdSharedHopEnergy₂ σ I_b D g₂ g₃ g₂₂ g₂₃ B_max = (f₁ * f₂) * f₃ := by
    ext t₂
    simp only [Pi.mul_apply, fdSharedHopEnergy₂, fdSharedPower₂, f₁, f₂, f₃, K₂, β, div_eq_mul_inv]
    ring
  rwa [heq_total]

/-- Factor-decomposition convexity for `fdSharedHopEnergy₃` on `fdSharedStableSet` (Lemma 3),
proved symmetrically to `lemma3_fdSharedHopEnergy₂_convexOn`. -/
theorem lemma3_fdSharedHopEnergy₃_convexOn {σ I_b D B_max g₂ g₃ g₂₂ g₂₃ : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max)
    (hg₂ : 0 < g₂) (hg₃ : 0 < g₃) (hg₂₂ : 0 ≤ g₂₂) (hg₂₃ : 0 ≤ g₂₃) :
    ConvexOn ℝ (fdSharedStableSet D B_max g₂ g₃ g₂₂ g₂₃)
      (fdSharedHopEnergy₃ σ I_b D g₂ g₃ g₂₂ g₂₃ B_max) := by
  have hsymm : fdSharedHopEnergy₃ σ I_b D g₂ g₃ g₂₂ g₂₃ B_max =
      fdSharedHopEnergy₂ σ I_b D g₃ g₂ g₂₃ g₂₂ B_max := by
    ext t₂
    simp only [fdSharedHopEnergy₃, fdSharedHopEnergy₂, fdSharedPower₃, fdSharedPower₂,
      fdSharedBeta, mul_comm g₃ g₂, mul_comm g₂₃ g₂₂]
  have hset : fdSharedStableSet D B_max g₂ g₃ g₂₂ g₂₃ =
      fdSharedStableSet D B_max g₃ g₂ g₂₃ g₂₂ := by
    ext t₂
    simp only [fdSharedStableSet, mem_ofPred_eq, fdSharedBeta, mul_comm g₃ g₂, mul_comm g₂₃ g₂₂]
  rw [hsymm, hset]
  exact lemma3_fdSharedHopEnergy₂_convexOn hN hD hB hg₃ hg₂ hg₂₃ hg₂₂

/-- Feasible slot-time set of the HD+FD--Shared problem `(P3)`:
(a) $t_1^{hd} + t_2^{fd_s} \le T_{\max} - t^{cp}$,
(b) $t_1^{hd} > 0, t_2^{fd_s} > 0$,
stability $\beta\Gamma(t_2^{fd_s})^2 < 1$, and
(c) $p_n \le P_{\max}$ for $n = 1, 2, 3$ at $b_1 = b_2 = b_3 = B_{\max}$. -/
def IsFdSharedFeasible (σ I_b D T_max t_cp P_max B_max : ℝ) (g : Fin 3 → ℝ) (g₂₂ g₂₃ : ℝ)
    (t : Fin 2 → ℝ) : Prop :=
  (t 0 + t 1 ≤ T_max - t_cp) ∧
  (0 < t 0 ∧ 0 < t 1) ∧
  (fdSharedBeta (g 1) (g 2) g₂₂ g₂₃ * (fdSharedGamma D B_max (t 1)) ^ 2 < 1) ∧
  (hdHopPower σ I_b D B_max (t 0) (g 0) ≤ P_max ∧
   fdSharedPower₂ σ I_b D (g 1) (g 2) g₂₂ g₂₃ B_max (t 1) ≤ P_max ∧
   fdSharedPower₃ σ I_b D (g 1) (g 2) g₂₂ g₂₃ B_max (t 1) ≤ P_max)

/-- **Lemma 3 (Objective convexity)**: for positive system parameters and nonnegative interference
gains, `fdSharedReducedEnergy` is convex on the stability domain
$\{t \in \mathbb{R}^2 \mid t_0 > 0,\; t_1 > 0,\; \beta\Gamma(t_1)^2 < 1\}$. -/
theorem lemma3_fdSharedObjective_convexOn {σ I_b D B_max : ℝ} {g : Fin 3 → ℝ} {g₂₂ g₂₃ : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max)
    (hg : ∀ i, 0 < g i) (hg₂₂ : 0 ≤ g₂₂) (hg₂₃ : 0 ≤ g₂₃) :
    ConvexOn ℝ {t : Fin 2 → ℝ | t 0 ∈ Ioi (0 : ℝ) ∧
      t 1 ∈ fdSharedStableSet D B_max (g 1) (g 2) g₂₂ g₂₃}
      (fdSharedReducedEnergy σ I_b D B_max g g₂₂ g₂₃) := by
  have hβ : 0 ≤ fdSharedBeta (g 1) (g 2) g₂₂ g₂₃ := by
    rw [fdSharedBeta_def]
    have hg1 := hg 1
    have hg2 := hg 2
    positivity
  have hdom : Convex ℝ {t : Fin 2 → ℝ | t 0 ∈ Ioi (0 : ℝ) ∧
      t 1 ∈ fdSharedStableSet D B_max (g 1) (g 2) g₂₂ g₂₃} := by
    intro t₁ ⟨ht1_0, ht1_1⟩ t₂ ⟨ht2_0, ht2_1⟩ a b ha hb hab
    exact ⟨show (a • t₁ 0 + b • t₂ 0) ∈ Ioi (0 : ℝ) from convex_Ioi 0 ht1_0 ht2_0 ha hb hab,
      convex_fdSharedStableSet hD hB hβ ht1_1 ht2_1 ha hb hab⟩
  refine ⟨hdom, fun t₁ ⟨ht1_0, ht1_1⟩ t₂ ⟨ht2_0, ht2_1⟩ a b ha hb hab ↦ ?_⟩
  have h1 :
      hdHopEnergy σ I_b D B_max ((a • t₁ + b • t₂) 0) (g 0) ≤
        a * hdHopEnergy σ I_b D B_max (t₁ 0) (g 0) +
          b * hdHopEnergy σ I_b D B_max (t₂ 0) (g 0) := by
    simp only [hdHopEnergy_eq_mulRpowTwoDiv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : (a * t₁ 0 + b * t₂ 0) * B_max = a * (t₁ 0 * B_max) + b * (t₂ 0 * B_max) := by
      ring
    rw [hlin]
    have hc := (convexOn_mulRpowTwoDiv hD).2 (mul_pos ht1_0 hB) (mul_pos ht2_0 hB) ha hb hab
    simp only [smul_eq_mul] at hc
    have hcoeff : 0 < (σ + I_b) / g 0 := div_pos hN (hg 0)
    nlinarith
  have h2 := (lemma3_fdSharedHopEnergy₂_convexOn hN hD hB (hg 1) (hg 2) hg₂₂ hg₂₃).2
    ht1_1 ht2_1 ha hb hab
  have h3 := (lemma3_fdSharedHopEnergy₃_convexOn hN hD hB (hg 1) (hg 2) hg₂₂ hg₂₃).2
    ht1_1 ht2_1 ha hb hab
  simp only [fdSharedReducedEnergy, fdSharedTotalEnergy, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at h1 h2 h3 ⊢
  linarith

/-- **Lemma 3 (Constraint convexity)**: all constraints of the HD+FD--Shared problem `(P3)`
define a convex feasible set in $\mathbb{R}^2$. -/
theorem lemma3_fdSharedFeasible_convex {σ I_b D T_max t_cp P_max B_max : ℝ} {g : Fin 3 → ℝ}
    {g₂₂ g₂₃ : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max) (hP : 0 < P_max)
    (hg : ∀ i, 0 < g i) (hg₂₂ : 0 ≤ g₂₂) (hg₂₃ : 0 ≤ g₂₃) :
    Convex ℝ {t : Fin 2 → ℝ | IsFdSharedFeasible σ I_b D T_max t_cp P_max B_max g g₂₂ g₂₃ t} := by
  have hβ : 0 ≤ fdSharedBeta (g 1) (g 2) g₂₂ g₂₃ := by
    rw [fdSharedBeta_def]
    have hg1 := hg 1
    have hg2 := hg 2
    positivity
  rintro t₁ ⟨ht1_sum, ⟨ht1_0, ht1_1⟩, hstab1, hp1_0, hp1_1, hp1_2⟩
    t₂ ⟨ht2_sum, ⟨ht2_0, ht2_1⟩, hstab2, hp2_0, hp2_1, hp2_2⟩ a b ha hb hab
  have h0_pos : 0 < (a • t₁ + b • t₂) 0 :=
    show (a • t₁ 0 + b • t₂ 0) ∈ Ioi (0 : ℝ) from convex_Ioi 0 ht1_0 ht2_0 ha hb hab
  have hstab_combo := convex_fdSharedStableSet hD hB hβ ⟨ht1_1, hstab1⟩ ⟨ht2_1, hstab2⟩ ha hb hab
  refine ⟨?_, ⟨h0_pos, hstab_combo.1⟩, hstab_combo.2, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (a * t₁ 0 + b * t₂ 0) + (a * t₁ 1 + b * t₂ 1)
        = a * (t₁ 0 + t₁ 1) + b * (t₂ 0 + t₂ 1) := by ring
      _ ≤ a * (T_max - t_cp) + b * (T_max - t_cp) :=
          add_le_add (mul_le_mul_of_nonneg_left ht1_sum ha) (mul_le_mul_of_nonneg_left ht2_sum hb)
      _ = (a + b) * (T_max - t_cp) := by ring
      _ = T_max - t_cp := by rw [hab, one_mul]
  · rw [hdHopPower_le_iff_minSlotTime_le hN hB hP (hg 0) h0_pos]
    have h1 := (hdHopPower_le_iff_minSlotTime_le hN hB hP (hg 0) ht1_0).1 hp1_0
    have h2 := (hdHopPower_le_iff_minSlotTime_le hN hB hP (hg 0) ht2_0).1 hp2_0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc hdMinSlotTime σ I_b D B_max P_max (g 0)
        = (a + b) * hdMinSlotTime σ I_b D B_max P_max (g 0) := by rw [hab, one_mul]
      _ = a * hdMinSlotTime σ I_b D B_max P_max (g 0) +
            b * hdMinSlotTime σ I_b D B_max P_max (g 0) := by ring
      _ ≤ a * t₁ 0 + b * t₂ 0 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  · have hmin_le : min (t₁ 1) (t₂ 1) ≤ (a • t₁ + b • t₂) 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc min (t₁ 1) (t₂ 1) = (a + b) * min (t₁ 1) (t₂ 1) := by rw [hab, one_mul]
        _ = a * min (t₁ 1) (t₂ 1) + b * min (t₁ 1) (t₂ 1) := by ring
        _ ≤ a * t₁ 1 + b * t₂ 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    rcases le_total (t₁ 1) (t₂ 1) with h12 | h21
    · rw [min_eq_left h12] at hmin_le
      exact ((antitoneOn_fdSharedPower₂ hN hD hB (hg 1) (hg 2) hg₂₂ hg₂₃)
        ⟨ht1_1, hstab1⟩ hstab_combo hmin_le).trans hp1_1
    · rw [min_eq_right h21] at hmin_le
      exact ((antitoneOn_fdSharedPower₂ hN hD hB (hg 1) (hg 2) hg₂₂ hg₂₃)
        ⟨ht2_1, hstab2⟩ hstab_combo hmin_le).trans hp2_1
  · have hmin_le : min (t₁ 1) (t₂ 1) ≤ (a • t₁ + b • t₂) 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc min (t₁ 1) (t₂ 1) = (a + b) * min (t₁ 1) (t₂ 1) := by rw [hab, one_mul]
        _ = a * min (t₁ 1) (t₂ 1) + b * min (t₁ 1) (t₂ 1) := by ring
        _ ≤ a * t₁ 1 + b * t₂ 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    rcases le_total (t₁ 1) (t₂ 1) with h12 | h21
    · rw [min_eq_left h12] at hmin_le
      exact ((antitoneOn_fdSharedPower₃ hN hD hB (hg 1) (hg 2) hg₂₂ hg₂₃)
        ⟨ht1_1, hstab1⟩ hstab_combo hmin_le).trans hp1_2
    · rw [min_eq_right h21] at hmin_le
      exact ((antitoneOn_fdSharedPower₃ hN hD hB (hg 1) (hg 2) hg₂₂ hg₂₃)
        ⟨ht2_1, hstab2⟩ hstab_combo hmin_le).trans hp2_2

/-! ### Intended-domain non-vacuity checks (Table I physical regime) -/

/-- Non-vacuity witness for `(P1)` (HD+HD): at realistic 6G/MEC parameters ($D = 10^6$ bits,
$B_{\max} = 20$ MHz, $P_{\max} = 100$ mW, $T_{\max} = 0.6$ s, $c = 1500$ cycles/bit,
$F_M = 40$ GHz, $\sigma + I_b = 10^{-17}$ W/Hz, channel gains $g_i = 10^{-8}$), the slot
allocation $t = (0.1, 0.1, 0.1)$ s is feasible for `(P1)`. -/
theorem exists_intendedDomain_hdFeasible :
    ∃ (σ I_b D T_max P_max B_max c F_M : ℝ) (g : Fin 3 → ℝ) (t : Fin 3 → ℝ),
      0 < σ + I_b ∧ 0 < D ∧ 0 < B_max ∧ 0 < P_max ∧ (∀ i, 0 < g i) ∧
      IsHdFeasible σ I_b D T_max (mecComputeDelay c D F_M) P_max B_max g t := by
  refine ⟨1e-17, 0, 1e6, 0.6, 0.1, 2e7, 1500, 4e10,
    fun _ ↦ 1e-8, fun _ ↦ 0.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro _; norm_num
  · refine ⟨?_, fun _ ↦ by norm_num, fun _ ↦ ?_⟩
    · rw [mecComputeDelay_def]
      simp
      norm_num
    · rw [hdHopPower_def]
      have hrpow : (2 : ℝ) ^ ((1e6 : ℝ) / (0.1 * 2e7)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      norm_num at hrpow
      nlinarith

/-- Non-vacuity witness for `(P2)` (HD+FD--Orthogonal) at the same 6G/MEC parameter regime with
$t_1 = 0.1$ s, $t_2 = 0.1$ s, $b_2 = 10$ MHz, and $b_3 = 10$ MHz. -/
theorem exists_intendedDomain_fdOrthoFeasible :
    ∃ (σ I_b D T_max P_max B_max c F_M : ℝ) (g : Fin 3 → ℝ) (x : Fin 4 → ℝ),
      0 < σ + I_b ∧ 0 < D ∧ 0 < B_max ∧ 0 < P_max ∧ (∀ i, 0 < g i) ∧
      IsFdOrthoFeasible σ I_b D T_max (mecComputeDelay c D F_M) P_max B_max g x := by
  refine ⟨1e-17, 0, 1e6, 0.6, 0.1, 2e7, 1500, 4e10,
    fun _ ↦ 1e-8, ![0.1, 0.1, 1e7, 1e7], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro _; norm_num
  · rw [isFdOrthoFeasible_iff, mecComputeDelay_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hdHopPower_def]
    have hrpow1 : (2 : ℝ) ^ ((1e6 : ℝ) / (0.1 * 2e7)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hrpow2 : (2 : ℝ) ^ ((1e6 : ℝ) / (0.1 * 1e7)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    norm_num at hrpow1 hrpow2
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
      ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩ <;> nlinarith

/-- Non-vacuity witness for `(P3)` (HD+FD--Shared) with strictly positive self-interference and
cross-hop interference $g_{2,2} = g_{2,3} = 10^{-11} > 0$ at $t = (0.1, 0.1)$ s. -/
theorem exists_intendedDomain_fdSharedFeasible :
    ∃ (σ I_b D T_max P_max B_max c F_M g₂₂ g₂₃ : ℝ) (g : Fin 3 → ℝ) (t : Fin 2 → ℝ),
      0 < σ + I_b ∧ 0 < D ∧ 0 < B_max ∧ 0 < P_max ∧ 0 < g₂₂ ∧ 0 < g₂₃ ∧
      (∀ i, 0 < g i) ∧
      IsFdSharedFeasible σ I_b D T_max (mecComputeDelay c D F_M) P_max B_max g g₂₂ g₂₃ t := by
  refine ⟨1e-17, 0, 1e6, 0.6, 0.1, 2e7, 1500, 4e10, 1e-11, 1e-11,
    fun _ ↦ 1e-8, fun _ ↦ 0.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro _; norm_num
  · have hΓ_pos : 0 < fdSharedGamma 1e6 2e7 0.1 :=
      rpowTwoDiv_pos (by norm_num) (by norm_num)
    have hΓ_le : fdSharedGamma 1e6 2e7 0.1 ≤ 1 := by
      rw [fdSharedGamma_def]
      have hrpow : (2 : ℝ) ^ ((1e6 : ℝ) / (0.1 * 2e7)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      norm_num at hrpow
      linarith
    have hΓsq : (fdSharedGamma 1e6 2e7 0.1) ^ 2 ≤ 1 := by nlinarith
    have hβ : fdSharedBeta 1e-8 1e-8 1e-11 1e-11 = 1e-6 := by
      rw [fdSharedBeta_def]; norm_num
    have hprod : fdSharedGamma 1e6 2e7 0.1 * (1 + 1e-11 * fdSharedGamma 1e6 2e7 0.1 / 1e-8) ≤
        1 * (1 + 1e-11 * 1 / 1e-8) := by gcongr
    refine ⟨?_, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
    · rw [mecComputeDelay_def]; simp; norm_num
    · rw [hβ]; nlinarith
    · rw [hdHopPower_def]
      have hrpow : (2 : ℝ) ^ ((1e6 : ℝ) / (0.1 * 2e7)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      norm_num at hrpow
      nlinarith
    · dsimp [fdSharedPower₂]
      rw [hβ]
      have hden : 0 < (1e-8 : ℝ) * (1 - 1e-6 * (fdSharedGamma 1e6 2e7 0.1) ^ 2) := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith
    · dsimp [fdSharedPower₃]
      rw [hβ]
      have hden : 0 < (1e-8 : ℝ) * (1 - 1e-6 * (fdSharedGamma 1e6 2e7 0.1) ^ 2) := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith

end Papers.arxiv_2401_06908
