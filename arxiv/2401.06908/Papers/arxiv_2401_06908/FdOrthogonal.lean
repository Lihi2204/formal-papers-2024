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

/-!
# HD+FD--Orthogonal Multi-Hop Relaying Optimization (Section IV.B, Lemma 2)

This module formalizes Section IV.B of Pavel Mach, Zdenek Becvar, and
Mohammadsaleh Nikooroo, *"Multi-hop Relaying with Mixed Half and Full Duplex Relays for Offloading
to MEC"* (`arXiv:2401.06908v1`), covering the HD+FD--Orthogonal sum energy expression,
optimality of first-hop bandwidth $b_1 = B_{\max}$, the joint resource
allocation problem, and Lemma 2 (joint convexity of the objective and all
constraints of `(P2)` with respect to $\boldsymbol{\mathcal{T}}$ and $\boldsymbol{\mathcal{B}}$).

## Main declarations

* `Papers.arxiv_2401_06908.fdOrthoTotalEnergy` and
  `Papers.arxiv_2401_06908.fdOrthoReducedEnergy`: HD+FD--Orthogonal sum energy consumption
  before and after setting $b_1 = B_{\max}$.
* `Papers.arxiv_2401_06908.fdOrthoReducedEnergy_le_fdOrthoTotalEnergy`: optimality of setting
  $b_1 = B_{\max}$ on the first (half-duplex) hop.
* `Papers.arxiv_2401_06908.fdOrthoHopEnergy_strictConvexOn` and
  `Papers.arxiv_2401_06908.fdOrthoHopEnergy_convexOn`: joint strict convexity and joint
  convexity of each full-duplex orthogonal hop energy $(t_n^{fd_o}, b_n) \mapsto E_n^{fd_o}$.
* `Papers.arxiv_2401_06908.IsFdOrthoFeasible`: joint feasibility predicate for problem `(P2)`
  over $(t_1^{hd}, t_2^{fd_o}, b_2, b_3) \in \mathbb{R}^4$.
* `Papers.arxiv_2401_06908.lemma2_fdOrthoObjective_strictConvexOn`,
  `Papers.arxiv_2401_06908.lemma2_fdOrthoObjective_convexOn`,
  `Papers.arxiv_2401_06908.lemma2_fdOrthoPower_convexOn`, and
  `Papers.arxiv_2401_06908.lemma2_fdOrthoFeasible_convex`: Lemma 2 (joint strict convexity and
  convexity of the objective and all constraints of `(P2)`).

## Source correspondence

Read against `Offloading_relaying_CR2.tex` (`arXiv:2401.06908v1`):
* `\label{IVb}` (lines 318–381):
  - Eq. (17) `\label{E_HDFD1}` (lines 322–325): `fdOrthoTotalEnergy`
  - First-hop bandwidth optimality $b_1 = B_{\max}$ (line 327):
    `fdOrthoReducedEnergy_le_fdOrthoTotalEnergy`
  - Eq. (18) `\label{P2}` (lines 328–344): `fdOrthoReducedEnergy`, `IsFdOrthoFeasible`
  - Lemma 2 (lines 354–378, Eqs. 19–22 `\label{E_FD1_convex_step1}`–`\label{E_FD1_convex_step4}`):
    `fdOrthoHopEnergy_strictConvexOn`, `lemma2_fdOrthoObjective_strictConvexOn`,
    `lemma2_fdOrthoObjective_convexOn`, `lemma2_fdOrthoPower_convexOn`,
    `lemma2_fdOrthoFeasible_convex`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open Set

namespace Papers.arxiv_2401_06908

/-! ### HD+FD--Orthogonal energy objective and first-hop bandwidth optimality -/

/-- Sum transmission energy $E_1^{hd} + E_2^{fd_o} + E_3^{fd_o}$ for HD+FD--Orthogonal relaying
with simultaneous second- and third-hop duration $t_2^{fd_o} = t_3^{fd_o}$. -/
def fdOrthoTotalEnergy (σ I_b D : ℝ) (g : Fin 3 → ℝ) (t₁ t₂ b₁ b₂ b₃ : ℝ) : ℝ :=
  hdHopEnergy σ I_b D b₁ t₁ (g 0) +
    hdHopEnergy σ I_b D b₂ t₂ (g 1) +
    hdHopEnergy σ I_b D b₃ t₂ (g 2)

/-- Reduced HD+FD--Orthogonal sum energy objective of `(P2)` as a function of the 4-tuple
$x = (t_1^{hd}, t_2^{fd_o}, b_2, b_3)$ after setting $b_1 = B_{\max}$. -/
def fdOrthoReducedEnergy (σ I_b D B_max : ℝ) (g : Fin 3 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  fdOrthoTotalEnergy σ I_b D g (x 0) (x 1) B_max (x 2) (x 3)

/-- Setting $b_1 = B_{\max}$ minimizes `fdOrthoTotalEnergy` over all $0 < b_1 \le B_{\max}$. -/
theorem fdOrthoReducedEnergy_le_fdOrthoTotalEnergy {σ I_b D B_max : ℝ} {g : Fin 3 → ℝ}
    {t₁ t₂ b₁ b₂ b₃ : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hg₀ : 0 < g 0) (ht₁ : 0 < t₁)
    (hb₁_pos : 0 < b₁) (hb₁_le : b₁ ≤ B_max) :
    fdOrthoReducedEnergy σ I_b D B_max g ![t₁, t₂, b₂, b₃] ≤
      fdOrthoTotalEnergy σ I_b D g t₁ t₂ b₁ b₂ b₃ := by
  simp only [fdOrthoReducedEnergy, fdOrthoTotalEnergy, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hB : 0 < B_max := lt_of_lt_of_le hb₁_pos hb₁_le
  have h1 := (hdHopEnergy_strictAntiOn_bandwidth hN hD ht₁ hg₀).antitoneOn hb₁_pos hB hb₁_le
  linarith

/-! ### Joint convexity of full-duplex orthogonal hop energy and power -/

/-- Joint strict convexity of $(t, b) \mapsto E_n^{fd_o}(t, b)$ on $(0, \infty) \times (0, \infty)$
for positive parameters, established from positive definiteness of the $2 \times 2$ Hessian. -/
theorem fdOrthoHopEnergy_strictConvexOn {σ I_b D g_i : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hg : 0 < g_i) :
    StrictConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ hdHopEnergy σ I_b D p.2 p.1 g_i) := by
  have heq : (fun p : ℝ × ℝ ↦ hdHopEnergy σ I_b D p.2 p.1 g_i) =
      fun p : ℝ × ℝ ↦ ((σ + I_b) / g_i) * (p.1 * p.2 * ((2 : ℝ) ^ (D / (p.1 * p.2)) - 1)) := by
    ext p
    rw [hdHopEnergy_eq_mulRpowTwoDiv, mulRpowTwoDiv_def]
  rw [heq]
  have hbase := strictConvexOn_bivariateEnergy hD
  refine ⟨hbase.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hbase.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlt ⊢
  have hc : 0 < (σ + I_b) / g_i := div_pos hN hg
  nlinarith

/-- Joint convexity of $(t, b) \mapsto E_n^{fd_o}(t, b)$ on $(0, \infty) \times (0, \infty)$. -/
theorem fdOrthoHopEnergy_convexOn {σ I_b D g_i : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hg : 0 < g_i) :
    ConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ hdHopEnergy σ I_b D p.2 p.1 g_i) :=
  (fdOrthoHopEnergy_strictConvexOn hN hD hg).convexOn

/-- Joint strict convexity of $(t, b) \mapsto p_n^{fd_o}(t, b)$ on
$(0, \infty) \times (0, \infty)$ for positive parameters. -/
theorem lemma2_fdOrthoPower_strictConvexOn {σ I_b D g_i : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hg : 0 < g_i) :
    StrictConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ hdHopPower σ I_b D p.2 p.1 g_i) := by
  have heq : (fun p : ℝ × ℝ ↦ hdHopPower σ I_b D p.2 p.1 g_i) =
      fun p : ℝ × ℝ ↦ ((σ + I_b) / g_i) * (p.2 * ((2 : ℝ) ^ (D / (p.1 * p.2)) - 1)) := by
    ext p
    rw [hdHopPower_def]
    ring
  rw [heq]
  have hbase := strictConvexOn_bivariatePower hD
  refine ⟨hbase.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hbase.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlt ⊢
  have hc : 0 < (σ + I_b) / g_i := div_pos hN hg
  nlinarith

/-- Joint convexity of $(t, b) \mapsto p_n^{fd_o}(t, b)$ on $(0, \infty) \times (0, \infty)$. -/
theorem lemma2_fdOrthoPower_convexOn {σ I_b D g_i : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hg : 0 < g_i) :
    ConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ hdHopPower σ I_b D p.2 p.1 g_i) :=
  (lemma2_fdOrthoPower_strictConvexOn hN hD hg).convexOn

/-! ### Feasible set of problem `(P2)` and Lemma 2 -/

/-- Joint feasibility predicate for the HD+FD--Orthogonal optimization problem `(P2)` over
$x = (t_1^{hd}, t_2^{fd_o}, b_2, b_3) \in \mathbb{R}^4$:
(a) $t_1^{hd} + t_2^{fd_o} \le T_{\max} - t^{cp}$,
(b) $t_1^{hd} > 0, t_2^{fd_o} > 0$,
(c) $b_2 + b_3 \le B_{\max}$,
(d) $b_2 > 0, b_3 > 0$, and
(e) $p_n \le P_{\max}$ for $n = 1, 2, 3$. -/
def IsFdOrthoFeasible (σ I_b D T_max t_cp P_max B_max : ℝ) (g : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    Prop :=
  (x 0 + x 1 ≤ T_max - t_cp) ∧
  (0 < x 0 ∧ 0 < x 1) ∧
  (x 2 + x 3 ≤ B_max) ∧
  (0 < x 2 ∧ 0 < x 3) ∧
  (hdHopPower σ I_b D B_max (x 0) (g 0) ≤ P_max ∧
   hdHopPower σ I_b D (x 2) (x 1) (g 1) ≤ P_max ∧
   hdHopPower σ I_b D (x 3) (x 1) (g 2) ≤ P_max)

/-- Definitional characterization of `IsFdOrthoFeasible`. -/
theorem isFdOrthoFeasible_iff {σ I_b D T_max t_cp P_max B_max : ℝ} {g : Fin 3 → ℝ}
    {x : Fin 4 → ℝ} :
    IsFdOrthoFeasible σ I_b D T_max t_cp P_max B_max g x ↔
      (x 0 + x 1 ≤ T_max - t_cp) ∧
      (0 < x 0 ∧ 0 < x 1) ∧
      (x 2 + x 3 ≤ B_max) ∧
      (0 < x 2 ∧ 0 < x 3) ∧
      (hdHopPower σ I_b D B_max (x 0) (g 0) ≤ P_max ∧
       hdHopPower σ I_b D (x 2) (x 1) (g 1) ≤ P_max ∧
       hdHopPower σ I_b D (x 3) (x 1) (g 2) ≤ P_max) := Iff.rfl

/-- **Lemma 2 (Objective joint strict convexity)**: for positive system parameters,
`fdOrthoReducedEnergy` is strictly jointly convex with respect to
$(t_1^{hd}, t_2^{fd_o}, b_2, b_3) \in (0, \infty)^4$. -/
theorem lemma2_fdOrthoObjective_strictConvexOn {σ I_b D B_max : ℝ} {g : Fin 3 → ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max) (hg : ∀ i, 0 < g i) :
    StrictConvexOn ℝ {x : Fin 4 → ℝ | ∀ i, 0 < x i} (fdOrthoReducedEnergy σ I_b D B_max g) := by
  have hconv_set : Convex ℝ {x : Fin 4 → ℝ | ∀ i, 0 < x i} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab i
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, hx₂ i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx₁ i)) (mul_nonneg hb (hx₂ i).le)
  refine ⟨hconv_set, fun x₁ hx₁ x₂ hx₂ hx_ne a b ha hb hab ↦ ?_⟩
  have h1_le :
      hdHopEnergy σ I_b D B_max ((a • x₁ + b • x₂) 0) (g 0) ≤
        a * hdHopEnergy σ I_b D B_max (x₁ 0) (g 0) +
          b * hdHopEnergy σ I_b D B_max (x₂ 0) (g 0) := by
    simp only [hdHopEnergy_eq_mulRpowTwoDiv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : (a * x₁ 0 + b * x₂ 0) * B_max = a * (x₁ 0 * B_max) + b * (x₂ 0 * B_max) := by
      ring
    rw [hlin]
    have hmul := (convexOn_mulRpowTwoDiv hD).2 (mul_pos (hx₁ 0) hB) (mul_pos (hx₂ 0) hB)
      ha.le hb.le hab
    simp only [smul_eq_mul] at hmul
    have hc : 0 < (σ + I_b) / g 0 := div_pos hN (hg 0)
    nlinarith
  have h2_le :
      hdHopEnergy σ I_b D ((a • x₁ + b • x₂) 2) ((a • x₁ + b • x₂) 1) (g 1) ≤
        a * hdHopEnergy σ I_b D (x₁ 2) (x₁ 1) (g 1) +
          b * hdHopEnergy σ I_b D (x₂ 2) (x₂ 1) (g 1) :=
    (fdOrthoHopEnergy_convexOn hN hD (hg 1)).2
      (show (x₁ 1, x₁ 2) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx₁ 1, hx₁ 2⟩)
      (show (x₂ 1, x₂ 2) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx₂ 1, hx₂ 2⟩)
      ha.le hb.le hab
  have h3_le :
      hdHopEnergy σ I_b D ((a • x₁ + b • x₂) 3) ((a • x₁ + b • x₂) 1) (g 2) ≤
        a * hdHopEnergy σ I_b D (x₁ 3) (x₁ 1) (g 2) +
          b * hdHopEnergy σ I_b D (x₂ 3) (x₂ 1) (g 2) :=
    (fdOrthoHopEnergy_convexOn hN hD (hg 2)).2
      (show (x₁ 1, x₁ 3) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx₁ 1, hx₁ 3⟩)
      (show (x₂ 1, x₂ 3) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx₂ 1, hx₂ 3⟩)
      ha.le hb.le hab
  simp only [fdOrthoReducedEnergy, fdOrthoTotalEnergy, smul_eq_mul]
  by_cases h0 : x₁ 0 ≠ x₂ 0
  · have h1_lt :
        hdHopEnergy σ I_b D B_max ((a • x₁ + b • x₂) 0) (g 0) <
          a * hdHopEnergy σ I_b D B_max (x₁ 0) (g 0) +
            b * hdHopEnergy σ I_b D B_max (x₂ 0) (g 0) := by
      simp only [hdHopEnergy_eq_mulRpowTwoDiv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlin : (a * x₁ 0 + b * x₂ 0) * B_max = a * (x₁ 0 * B_max) + b * (x₂ 0 * B_max) := by
        ring
      rw [hlin]
      have hne_mul : x₁ 0 * B_max ≠ x₂ 0 * B_max := fun h ↦ h0 (mul_right_cancel₀ hB.ne' h)
      have hmul := (strictConvexOn_mulRpowTwoDiv hD).2 (mul_pos (hx₁ 0) hB) (mul_pos (hx₂ 0) hB)
        hne_mul ha hb hab
      simp only [smul_eq_mul] at hmul
      have hc : 0 < (σ + I_b) / g 0 := div_pos hN (hg 0)
      nlinarith
    linarith
  · push Not at h0
    by_cases h12 : (x₁ 1, x₁ 2) ≠ (x₂ 1, x₂ 2)
    · have h2_lt :
          hdHopEnergy σ I_b D ((a • x₁ + b • x₂) 2) ((a • x₁ + b • x₂) 1) (g 1) <
            a * hdHopEnergy σ I_b D (x₁ 2) (x₁ 1) (g 1) +
              b * hdHopEnergy σ I_b D (x₂ 2) (x₂ 1) (g 1) :=
        (fdOrthoHopEnergy_strictConvexOn hN hD (hg 1)).2
          (show (x₁ 1, x₁ 2) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx₁ 1, hx₁ 2⟩)
          (show (x₂ 1, x₂ 2) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx₂ 1, hx₂ 2⟩)
          h12 ha hb hab
      linarith
    · push Not at h12
      have h13 : (x₁ 1, x₁ 3) ≠ (x₂ 1, x₂ 3) := by
        intro heq13
        apply hx_ne
        ext i
        fin_cases i
        · exact h0
        · exact congrArg Prod.fst h12
        · exact congrArg Prod.snd h12
        · exact congrArg Prod.snd heq13
      have h3_lt :
          hdHopEnergy σ I_b D ((a • x₁ + b • x₂) 3) ((a • x₁ + b • x₂) 1) (g 2) <
            a * hdHopEnergy σ I_b D (x₁ 3) (x₁ 1) (g 2) +
              b * hdHopEnergy σ I_b D (x₂ 3) (x₂ 1) (g 2) :=
        (fdOrthoHopEnergy_strictConvexOn hN hD (hg 2)).2
          (show (x₁ 1, x₁ 3) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx₁ 1, hx₁ 3⟩)
          (show (x₂ 1, x₂ 3) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx₂ 1, hx₂ 3⟩)
          h13 ha hb hab
      linarith

/-- **Lemma 2 (Objective joint convexity)**: `fdOrthoReducedEnergy` is jointly convex on
$\{x \in \mathbb{R}^4 \mid \forall i,\; x_i > 0\}$. -/
theorem lemma2_fdOrthoObjective_convexOn {σ I_b D B_max : ℝ} {g : Fin 3 → ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max) (hg : ∀ i, 0 < g i) :
    ConvexOn ℝ {x : Fin 4 → ℝ | ∀ i, 0 < x i} (fdOrthoReducedEnergy σ I_b D B_max g) :=
  (lemma2_fdOrthoObjective_strictConvexOn hN hD hB hg).convexOn

/-- **Lemma 2 (Constraint joint convexity)**: all constraints (\ref{P2}a)–(\ref{P2}e) of the
HD+FD--Orthogonal problem `(P2)` define a convex feasible set in $\mathbb{R}^4$. -/
theorem lemma2_fdOrthoFeasible_convex {σ I_b D T_max t_cp P_max B_max : ℝ} {g : Fin 3 → ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max) (hP : 0 < P_max) (hg : ∀ i, 0 < g i) :
    Convex ℝ {x : Fin 4 → ℝ | IsFdOrthoFeasible σ I_b D T_max t_cp P_max B_max g x} := by
  rintro x₁ ⟨ht1_sum, ⟨ht1_0, ht1_1⟩, hb1_sum, ⟨hb1_2, hb1_3⟩, hp1_0, hp1_1, hp1_2⟩
    x₂ ⟨ht2_sum, ⟨ht2_0, ht2_1⟩, hb2_sum, ⟨hb2_2, hb2_3⟩, hp2_0, hp2_1, hp2_2⟩ a b ha hb hab
  have hpos_coord : ∀ i : Fin 4, 0 < (a • x₁ + b • x₂) i := by
    intro i
    have hx1i : 0 < x₁ i := by fin_cases i <;> assumption
    have hx2i : 0 < x₂ i := by fin_cases i <;> assumption
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, hx2i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx1i) (mul_nonneg hb hx2i.le)
  refine ⟨?_, ⟨hpos_coord 0, hpos_coord 1⟩, ?_, ⟨hpos_coord 2, hpos_coord 3⟩, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (a * x₁ 0 + b * x₂ 0) + (a * x₁ 1 + b * x₂ 1)
        = a * (x₁ 0 + x₁ 1) + b * (x₂ 0 + x₂ 1) := by ring
      _ ≤ a * (T_max - t_cp) + b * (T_max - t_cp) :=
          add_le_add (mul_le_mul_of_nonneg_left ht1_sum ha) (mul_le_mul_of_nonneg_left ht2_sum hb)
      _ = (a + b) * (T_max - t_cp) := by ring
      _ = T_max - t_cp := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (a * x₁ 2 + b * x₂ 2) + (a * x₁ 3 + b * x₂ 3)
        = a * (x₁ 2 + x₁ 3) + b * (x₂ 2 + x₂ 3) := by ring
      _ ≤ a * B_max + b * B_max :=
          add_le_add (mul_le_mul_of_nonneg_left hb1_sum ha) (mul_le_mul_of_nonneg_left hb2_sum hb)
      _ = (a + b) * B_max := by ring
      _ = B_max := by rw [hab, one_mul]
  · rw [hdHopPower_le_iff_minSlotTime_le hN hB hP (hg 0) (hpos_coord 0)]
    have h1 := (hdHopPower_le_iff_minSlotTime_le hN hB hP (hg 0) ht1_0).1 hp1_0
    have h2 := (hdHopPower_le_iff_minSlotTime_le hN hB hP (hg 0) ht2_0).1 hp2_0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc hdMinSlotTime σ I_b D B_max P_max (g 0)
        = (a + b) * hdMinSlotTime σ I_b D B_max P_max (g 0) := by rw [hab, one_mul]
      _ = a * hdMinSlotTime σ I_b D B_max P_max (g 0) +
            b * hdMinSlotTime σ I_b D B_max P_max (g 0) := by ring
      _ ≤ a * x₁ 0 + b * x₂ 0 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  · have hconv := (lemma2_fdOrthoPower_convexOn hN hD (hg 1)).2
      (show (x₁ 1, x₁ 2) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨ht1_1, hb1_2⟩)
      (show (x₂ 1, x₂ 2) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨ht2_1, hb2_2⟩)
      ha hb hab
    simp only [smul_eq_mul] at hconv
    calc hdHopPower σ I_b D ((a • x₁ + b • x₂) 2) ((a • x₁ + b • x₂) 1) (g 1)
        ≤ a * hdHopPower σ I_b D (x₁ 2) (x₁ 1) (g 1) +
            b * hdHopPower σ I_b D (x₂ 2) (x₂ 1) (g 1) := hconv
      _ ≤ a * P_max + b * P_max :=
          add_le_add (mul_le_mul_of_nonneg_left hp1_1 ha) (mul_le_mul_of_nonneg_left hp2_1 hb)
      _ = (a + b) * P_max := by ring
      _ = P_max := by rw [hab, one_mul]
  · have hconv := (lemma2_fdOrthoPower_convexOn hN hD (hg 2)).2
      (show (x₁ 1, x₁ 3) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨ht1_1, hb1_3⟩)
      (show (x₂ 1, x₂ 3) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨ht2_1, hb2_3⟩)
      ha hb hab
    simp only [smul_eq_mul] at hconv
    calc hdHopPower σ I_b D ((a • x₁ + b • x₂) 3) ((a • x₁ + b • x₂) 1) (g 2)
        ≤ a * hdHopPower σ I_b D (x₁ 3) (x₁ 1) (g 2) +
            b * hdHopPower σ I_b D (x₂ 3) (x₂ 1) (g 2) := hconv
      _ ≤ a * P_max + b * P_max :=
          add_le_add (mul_le_mul_of_nonneg_left hp1_2 ha) (mul_le_mul_of_nonneg_left hp2_2 hb)
      _ = (a + b) * P_max := by ring
      _ = P_max := by rw [hab, one_mul]

end Papers.arxiv_2401_06908
