module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Affordable
   mixed-integer Lagrangian methods: optimality conditions and convergence analysis",
   arXiv:2406.12436, https://arxiv.org/abs/2406.12436. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12436.Lagrangian

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.TFAE

/-!
# Conic Lagrangian Duality and Local Saddle Points

This module formalizes conic Lagrangian duality and local saddle-point characterizations of
KKT-criticality for both the classical and partial augmented Lagrangians of mixed-integer nonlinear
programs under standard Lean axioms.

## Main declarations

- Conic constraint predicate `MixedIntegerNLP.IsConic`, polar multiplier cone
  `MixedIntegerNLP.dualCone`, and indicator conjugate identity
  `MixedIntegerNLP.fenchelConjugate_indicator_constrSet`.
- Slack Lagrangian `MixedIntegerNLP.slackLagrangian`, generalized Lagrangian
  `MixedIntegerNLP.genLagrangian`, slack marginalization
  `MixedIntegerNLP.iInf_slackLagrangian_eq_genLagrangian`, and polar-domain characterizations
  (`MixedIntegerNLP.genLagrangian_of_mem_dualCone`,
  `MixedIntegerNLP.genLagrangian_of_notMem_dualCone`).
- Primal-dual local saddle points `IsLocalSaddlePoint`, continuous-ball normal-cone stationarity
  `dual_psiMeas_eq_zero_iff_mem_normalCone`, and classical Lagrangian saddle-point equivalence
  `MixedIntegerNLP.isKKTWithMultiplier_iff_isLocalSaddlePoint_lagrangian`.
- Primal feasibility / dual stationarity equivalence `MixedIntegerNLP.aux_primal_feasibility_tfae`,
  inclusion consequence `MixedIntegerNLP.aux_primal_feasibility_mem`, primal gradient coincidence
  `MixedIntegerNLP.gradient_augLagrangian_primal_eq_of_mem_normalCone`, and augmented Lagrangian
  saddle-point equivalence `MixedIntegerNLP.saddlePoint_augLagrangian_tfae`.

## Source correspondence

- Section 4.1 Equations `\eqref{eq:conj_polar_cone_identity}`--`\eqref{eq:dual_domain_polar_cone}`,
  Definition 4.1 `\label{def:primal_dual_critical}`, and Theorem 4.2
  `\label{thm:local_saddle_Lagrangian}` (`main.tex:1048-1253`, `arXiv:2406.12436`):
  `MixedIntegerNLP.IsConic`, `MixedIntegerNLP.dualCone`,
  `MixedIntegerNLP.fenchelConjugate_indicator_constrSet`, `MixedIntegerNLP.slackLagrangian`,
  `MixedIntegerNLP.genLagrangian`, `MixedIntegerNLP.iInf_slackLagrangian_eq_genLagrangian`,
  `MixedIntegerNLP.genLagrangian_of_mem_dualCone`,
  `MixedIntegerNLP.genLagrangian_of_notMem_dualCone`, `IsLocalSaddlePoint`,
  `dual_psiMeas_eq_zero_iff_mem_normalCone`,
  `MixedIntegerNLP.isKKTWithMultiplier_iff_isLocalSaddlePoint_lagrangian`.
- Section 4.2 Lemma 4.3 `\label{lem:auxResultPrimalFeas}` and Theorem 4.4
  `\label{thm:saddlePointAugmentedLagrangian}` (`main.tex:1256-1351`, `arXiv:2406.12436`):
  `MixedIntegerNLP.aux_primal_feasibility_tfae`, `MixedIntegerNLP.aux_primal_feasibility_mem`,
  `MixedIntegerNLP.gradient_augLagrangian_primal_eq_of_mem_normalCone`,
  `MixedIntegerNLP.saddlePoint_augLagrangian_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12436

open scoped Topology InnerProductSpace Gradient

/-! ### Conic MINLP duality, slack/generalized Lagrangians, and polar multiplier cone -/

namespace MixedIntegerNLP

/-- Conic structure on the target constraint set $\mathcal{K} := \mathcal{C}$: closure under
nonnegative scalar multiplication. -/
def IsConic {n m : ℕ} (P : MixedIntegerNLP n m) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ u ∈ P.constrSet, c • u ∈ P.constrSet

/-- Definitional equality for `IsConic`. -/
lemma isConic_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.IsConic = (∀ c : ℝ, 0 ≤ c → ∀ u ∈ P.constrSet, c • u ∈ P.constrSet) := by rfl

/-- Equivalence characterization for `IsConic`. -/
@[simp, grind =]
lemma isConic_iff {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.IsConic ↔ ∀ c : ℝ, 0 ≤ c → ∀ u ∈ P.constrSet, c • u ∈ P.constrSet := by rw [isConic_def]

/-- Explicit cone-scaling property extracted from `P.IsConic`. -/
lemma IsConic.smul_mem {n m : ℕ} {P : MixedIntegerNLP n m} (hCone : P.IsConic) :
    ∀ c : ℝ, 0 ≤ c → ∀ u ∈ P.constrSet, c • u ∈ P.constrSet :=
  P.isConic_iff.mp hCone

/-- Every nonempty conic constraint set contains the origin $0 \in \mathcal{K}$. -/
lemma IsConic.zero_mem {n m : ℕ} {P : MixedIntegerNLP n m} (hCone : P.IsConic) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ P.constrSet := by
  obtain ⟨u₀, hu₀⟩ := P.constrSet_nonempty
  simpa using hCone.smul_mem 0 le_rfl u₀ hu₀

/-- Valid multiplier cone $\mathcal{Y} = \mathcal{K}^\circ$ given by the polar cone of
`P.constrSet`. -/
noncomputable def dualCone {n m : ℕ} (P : MixedIntegerNLP n m) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  Optimization.polarCone P.constrSet

/-- Definitional equality for `dualCone`. -/
lemma dualCone_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.dualCone = Optimization.polarCone P.constrSet := by rfl

/-- Membership characterization for `dualCone`. -/
@[simp, grind =]
lemma mem_dualCone_iff {n m : ℕ} (P : MixedIntegerNLP n m) {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ P.dualCone ↔ ∀ z ∈ P.constrSet, ⟪y, z⟫_ℝ ≤ 0 := by
  rw [dualCone_def, Optimization.mem_polarCone_iff]

/-- The origin always belongs to `P.dualCone`. -/
lemma zero_mem_dualCone {n m : ℕ} (P : MixedIntegerNLP n m) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ P.dualCone := by
  rw [dualCone_def]; exact Optimization.zero_mem_polarCone P.constrSet

/-- Closedness of `P.dualCone`. -/
theorem isClosed_dualCone {n m : ℕ} (P : MixedIntegerNLP n m) : IsClosed P.dualCone := by
  rw [dualCone_def]; exact Optimization.isClosed_polarCone P.constrSet

/-- Convexity of `P.dualCone`. -/
theorem convex_dualCone {n m : ℕ} (P : MixedIntegerNLP n m) : Convex ℝ P.dualCone := by
  rw [dualCone_def]; exact Optimization.convex_polarCone P.constrSet

/-- Nonnegative scaling of `P.dualCone`. -/
lemma smul_mem_dualCone {n m : ℕ} (P : MixedIntegerNLP n m) {c : ℝ} (hc : 0 ≤ c)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ P.dualCone) : c • y ∈ P.dualCone := by
  rw [dualCone_def] at hy ⊢; exact Optimization.smul_mem_polarCone hc hy

/-- Fenchel conjugate of the constraint-cone indicator equals the indicator of the polar dual
cone: $\iota_{\mathcal{K}}^* = \iota_{\mathcal{K}^\circ}$. -/
theorem fenchelConjugate_indicator_constrSet {n m : ℕ} (P : MixedIntegerNLP n m)
    (hCone : P.IsConic) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
        (Optimization.erealIndicator P.constrSet) =
      Optimization.erealIndicator P.dualCone := by
  rw [P.dualCone_def]
  exact Optimization.fenchelConjugate_erealIndicator_cone hCone.zero_mem
    fun c hc u hu ↦ hCone.smul_mem c hc.le u hu

/-- Classical Lagrangian $\mathcal{L}^{\mathrm{S}}(x, s, y) = f(x) + \langle y, c(x) - s \rangle$
of the slack-reformulated problem. -/
noncomputable def slackLagrangian {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (s y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.obj x + ⟪y, P.constr x - s⟫_ℝ

/-- Unapplied functional definition of `slackLagrangian`. -/
lemma slackLagrangian_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.slackLagrangian = fun x s y ↦ P.obj x + ⟪y, P.constr x - s⟫_ℝ := by rfl

/-- Pointwise evaluation of `slackLagrangian`. -/
@[simp, grind =]
lemma slackLagrangian_apply {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (s y : EuclideanSpace ℝ (Fin m)) :
    P.slackLagrangian x s y = P.obj x + ⟪y, P.constr x - s⟫_ℝ := by rfl

private lemma slackLagrangian_eq_sub {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (s y : EuclideanSpace ℝ (Fin m)) :
    P.slackLagrangian x s y = P.lagrangian x y - ⟪y, s⟫_ℝ := by
  rw [slackLagrangian_apply, lagrangian_apply, inner_sub_right]; ring

/-- Generalized Lagrangian $\ell(x, y) = \mathcal{L}(x, y) - \iota_{\mathcal{K}}^*(y)$ obtained by
marginalizing out the slack variable $s \in \mathcal{K}$. -/
noncomputable def genLagrangian {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  (P.lagrangian x y : EReal) -
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (Optimization.erealIndicator P.constrSet) y

/-- Unapplied functional definition of `genLagrangian`. -/
lemma genLagrangian_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.genLagrangian = fun x y ↦
      (P.lagrangian x y : EReal) -
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
          (Optimization.erealIndicator P.constrSet) y := by rfl

/-- Pointwise evaluation of `genLagrangian`. -/
@[simp, grind =]
lemma genLagrangian_apply {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.genLagrangian x y =
      (P.lagrangian x y : EReal) -
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
          (Optimization.erealIndicator P.constrSet) y := by rfl

/-- Marginalization identity $\inf_{s \in \mathcal{K}} \mathcal{L}^{\mathrm{S}}(x, s, y) =
\ell(x, y)$ over the target constraint set. -/
theorem iInf_slackLagrangian_eq_genLagrangian {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (⨅ s : P.constrSet, (P.slackLagrangian x s.1 y : EReal)) = P.genLagrangian x y := by
  let B := innerₗ (EuclideanSpace ℝ (Fin m))
  let C : EReal := TauCeti.fenchelConjugate B (Optimization.erealIndicator P.constrSet) y
  let I : EReal := ⨅ s : P.constrSet, (P.slackLagrangian x s.1 y : EReal)
  change I = (P.lagrangian x y : EReal) - C
  have hGe : (P.lagrangian x y : EReal) - C ≤ I := by
    refine le_iInf fun s ↦ ?_
    have hSub :=
      TauCeti.sub_le_fenchelConjugate (B := B) (Optimization.erealIndicator P.constrSet) s.1 y
    rw [Optimization.erealIndicator_of_mem s.2, sub_zero,
      show B s.1 y = ⟪y, s.1⟫_ℝ from real_inner_comm y s.1] at hSub
    exact (EReal.sub_le_sub le_rfl hSub).trans_eq
      (by rw [← EReal.coe_sub, P.slackLagrangian_eq_sub])
  refine le_antisymm ?_ hGe
  obtain ⟨s₀, hs₀⟩ := P.constrSet_nonempty
  have hCBot : C ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot (B := B)
    (x := s₀) (by simp [Optimization.erealIndicator_of_mem hs₀]) y
  have hExistsSlack : ∀ a : ℝ, (a : EReal) < C →
      ∃ s ∈ P.constrSet, P.slackLagrangian x s y < P.lagrangian x y - a := fun a ha ↦ by
    rw [show C = ⨆ s, ((B s y : EReal) - Optimization.erealIndicator P.constrSet s) from
      TauCeti.fenchelConjugate_apply (B := B) _ y] at ha
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp ha
    have hsMem : s ∈ P.constrSet := by
      by_contra hsNot
      rw [Optimization.erealIndicator_of_notMem hsNot, EReal.sub_top] at hs
      exact not_lt_bot hs
    rw [Optimization.erealIndicator_of_mem hsMem, sub_zero,
      show B s y = ⟪y, s⟫_ℝ from real_inner_comm y s, EReal.coe_lt_coe_iff] at hs
    exact ⟨s, hsMem, by rw [P.slackLagrangian_eq_sub]; linarith⟩
  rcases eq_or_ne C ⊤ with hCTop | hCTop
  · rw [hCTop, EReal.sub_top, le_bot_iff, EReal.eq_bot_iff_forall_lt]
    intro M
    obtain ⟨s, hsMem, hsLt⟩ := hExistsSlack (P.lagrangian x y - M)
      (by rw [hCTop]; exact EReal.coe_lt_top _)
    exact lt_of_le_of_lt
      (iInf_le (fun u : P.constrSet ↦ (P.slackLagrangian x u.1 y : EReal)) ⟨s, hsMem⟩)
      (EReal.coe_lt_coe_iff.mpr (by linarith))
  · set r : ℝ := C.toReal
    have hr : (r : EReal) = C := EReal.coe_toReal hCTop hCBot
    rw [← hr, ← EReal.coe_sub]
    have hITop : I ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (iInf_le (fun u : P.constrSet ↦ (P.slackLagrangian x u.1 y : EReal)) ⟨s₀, hs₀⟩)
    rcases eq_or_ne I ⊥ with hIBot | hIBot
    · rw [hIBot]; exact bot_le
    · rw [← EReal.coe_toReal hITop hIBot, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨s, hsMem, hsLt⟩ := hExistsSlack (r - ε)
        (by rw [← hr, EReal.coe_lt_coe_iff]; linarith)
      have hILe : I ≤ (P.slackLagrangian x s y : EReal) :=
        iInf_le (fun u : P.constrSet ↦ (P.slackLagrangian x u.1 y : EReal)) ⟨s, hsMem⟩
      rw [← EReal.coe_toReal hITop hIBot, EReal.coe_le_coe_iff] at hILe
      linarith

/-- On the valid multiplier cone $y \in \mathcal{Y} = \mathcal{K}^\circ$, the generalized
Lagrangian agrees with the classical Lagrangian $\ell(x, y) = \mathcal{L}(x, y)$. -/
theorem genLagrangian_of_mem_dualCone {n m : ℕ} (P : MixedIntegerNLP n m) (hCone : P.IsConic)
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ P.dualCone) :
    P.genLagrangian x y = (P.lagrangian x y : EReal) := by
  rw [genLagrangian_apply, congr_fun (P.fenchelConjugate_indicator_constrSet hCone) y,
    Optimization.erealIndicator_of_mem hy, sub_zero]

/-- Outside the valid multiplier cone $y \notin \mathcal{Y}$, $\ell(x, y) = -\infty$ (`⊥`),
so the dual effective domain of $\ell(x, \cdot)$ is $\mathcal{Y} = \mathcal{K}^\circ$. -/
theorem genLagrangian_of_notMem_dualCone {n m : ℕ} (P : MixedIntegerNLP n m) (hCone : P.IsConic)
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∉ P.dualCone) :
    P.genLagrangian x y = ⊥ := by
  rw [genLagrangian_apply, congr_fun (P.fenchelConjugate_indicator_constrSet hCone) y,
    Optimization.erealIndicator_of_notMem hy, EReal.sub_top]

end MixedIntegerNLP

/-! ### Local saddle points and continuous-ball normal-cone characterization -/

/-- Local saddle point $(x, y) \in X \times Y$ of a bivariate function
$L : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}$ with respect to a primal partial-localization
norm `N` and a purely continuous dual norm `M`. -/
def IsLocalSaddlePoint {n m : ℕ} {I : Set (Fin n)} (N : PLNorm n I) (M : PLNorm m ∅)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  x ∈ X ∧ y ∈ Y ∧ ∃ Δ > 0,
    psiMeas N (fun u ↦ L u y) X x Δ = 0 ∧
    psiMeas M (fun v ↦ -L x v) Y y Δ = 0

/-- Definitional equality for `IsLocalSaddlePoint`. -/
lemma isLocalSaddlePoint_def {n m : ℕ} {I : Set (Fin n)} (N : PLNorm n I) (M : PLNorm m ∅)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    IsLocalSaddlePoint N M L X Y x y =
      (x ∈ X ∧ y ∈ Y ∧ ∃ Δ > 0,
        psiMeas N (fun u ↦ L u y) X x Δ = 0 ∧
        psiMeas M (fun v ↦ -L x v) Y y Δ = 0) := by rfl

/-- Equivalence characterization for `IsLocalSaddlePoint`. -/
@[simp, grind =]
lemma isLocalSaddlePoint_iff {n m : ℕ} {I : Set (Fin n)} (N : PLNorm n I) (M : PLNorm m ∅)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    IsLocalSaddlePoint N M L X Y x y ↔
      x ∈ X ∧ y ∈ Y ∧ ∃ Δ > 0,
        psiMeas N (fun u ↦ L u y) X x Δ = 0 ∧
        psiMeas M (fun v ↦ -L x v) Y y Δ = 0 := by
  rw [isLocalSaddlePoint_def]

private lemma isCompact_plBall_of_eq_empty {m : ℕ} {I : Set (Fin m)} (hI : I = ∅) (M : PLNorm m I)
    (y : EuclideanSpace ℝ (Fin m)) (Δ : ℝ) :
    IsCompact (plBall M y Δ) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_plBall M y Δ, ?_⟩
  obtain ⟨c, hcPos, hcBound⟩ := exists_pos_le_plNorm M
  let B : ℝ := max (Δ / c) 0
  rw [isBounded_iff_forall_norm_le]
  refine ⟨√(∑ i : Fin m, (|y i| + B) ^ 2), fun w hw ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : i ∉ I := by simp [hI]
  have hDiv : |w i - y i| ≤ Δ / c :=
    (le_div_iff₀' hcPos).mpr ((hcBound (w - y) i hi).trans (mem_plBall_iff.mp hw))
  have hCoord : |w i| ≤ |y i| + B := by
    calc
      |w i| = |(w i - y i) + y i| := by ring_nf
      _ ≤ |w i - y i| + |y i| := abs_add_le _ _
      _ ≤ |y i| + B := by linarith [le_max_left (Δ / c) 0]
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hCoord 2

/-- When the integer index set is empty ($I = \emptyset$), the localized set
$X \cap \mathbb{B}_{\mathrm{PL}}(y, \Delta)$ is compact for any closed convex $X$, and vanishing of
`psiMeas` at radius $\Delta > 0$ is equivalent to the global variational inequality
$\langle \nabla \varphi(y), y - u \rangle \le 0$ for all $u \in X$. -/
lemma psiMeas_eq_zero_iff_forall_inner_le_of_eq_empty {m : ℕ} {I : Set (Fin m)}
    (hI : I = ∅) (M : PLNorm m I) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hClosed : IsClosed X) (hConv : Convex ℝ X)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ X) {Δ : ℝ} (hΔ : 0 < Δ) :
    IsCompact (X ∩ plBall M y Δ) ∧
      (psiMeas M φ X y Δ = 0 ↔ ∀ u ∈ X, ⟪∇ φ y, y - u⟫_ℝ ≤ 0) := by
  have hComp : IsCompact (X ∩ plBall M y Δ) :=
    (isCompact_plBall_of_eq_empty hI M y Δ).inter_left hClosed
  refine ⟨hComp, ?_⟩
  rw [psiMeas_eq_zero_iff M φ hComp hy hΔ.le]
  refine ⟨fun hLoc u hu ↦ ?_, fun hGlob w hw ↦ hGlob w hw.1⟩
  by_cases hIn : M (u - y) ≤ Δ
  · exact hLoc u ⟨hu, mem_plBall_iff.mpr hIn⟩
  · push Not at hIn
    have hNormPos : 0 < M (u - y) := hΔ.trans hIn
    let t : ℝ := Δ / M (u - y)
    have htPos : 0 < t := div_pos hΔ hNormPos
    have htLt : t < 1 := (div_lt_one hNormPos).mpr hIn
    let w : EuclideanSpace ℝ (Fin m) := (1 - t) • y + t • u
    have hwX : w ∈ X :=
      hConv hy hu (sub_nonneg.mpr htLt.le) htPos.le (sub_add_cancel 1 t)
    have hwSub : w - y = t • (u - y) := by dsimp [w]; module
    have hwBall : w ∈ plBall M y Δ := by
      rw [mem_plBall_iff, hwSub, M.map_smul_eq_mul, abs_of_pos htPos]
      dsimp [t]; rw [div_mul_cancel₀ _ hNormPos.ne']
    have hVal := hLoc w ⟨hwX, hwBall⟩
    have hyw : y - w = t • (y - u) := by dsimp [w]; module
    rw [hyw, real_inner_smul_right] at hVal
    exact nonpos_of_mul_nonpos_right hVal htPos

/-- Continuous-ball normal-cone characterization: for any closed convex set $Y \subseteq
\mathbb{R}^m$, purely continuous partial-localization norm $M$, function $\varphi$ satisfying
$\nabla \varphi(y) = -g$ at $y \in Y$, and radius $\Delta > 0$, the intersection
$Y \cap \mathbb{B}_{\mathrm{PL}}(y, \Delta)$ is compact and
$\Psi_{\varphi, Y}(y, \Delta) = 0 \iff g \in N_Y(y)$. -/
theorem dual_psiMeas_eq_zero_iff_mem_normalCone {m : ℕ} (M : PLNorm m ∅)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hClosed : IsClosed Y) (hConv : Convex ℝ Y) {y g : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ Y) (hg : ∇ φ y = -g) {Δ : ℝ} (hΔ : 0 < Δ) :
    IsCompact (Y ∩ plBall M y Δ) ∧
      (psiMeas M φ Y y Δ = 0 ↔ g ∈ Optimization.normalCone Y y) := by
  obtain ⟨hComp, hEquiv⟩ :=
    psiMeas_eq_zero_iff_forall_inner_le_of_eq_empty rfl M φ hClosed hConv hy hΔ
  refine ⟨hComp, ?_⟩
  rw [hEquiv, Optimization.mem_normalCone_iff, and_iff_right hy]
  refine forall₂_congr fun u _ ↦ ?_
  rw [hg, inner_neg_left, ← inner_neg_right, neg_sub]

namespace MixedIntegerNLP

/-- For a conic mixed-integer nonlinear program, $x$ is KKT-critical with multiplier $y$ if and
only if $(x, y)$ is a local saddle point of the classical Lagrangian $\mathcal{L}$ over
$\mathcal{X} \times \mathcal{Y}$. -/
theorem isKKTWithMultiplier_iff_isLocalSaddlePoint_lagrangian {n m : ℕ} (P : MixedIntegerNLP n m)
    (hCone : P.IsConic) (N : PLNorm n P.intVars) (M : PLNorm m ∅)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.IsKKTWithMultiplier N x y ↔
      IsLocalSaddlePoint N M P.lagrangian P.mixedIntSet P.dualCone x y := by
  rw [isKKTWithMultiplier_iff, isLocalSaddlePoint_iff]
  have hRecip : P.constr x ∈ Optimization.normalCone P.dualCone y ↔
      y ∈ Optimization.normalCone P.constrSet (P.constr x) := by
    rw [P.dualCone_def]
    exact Optimization.mem_normalCone_polarCone_iff P.constrSet_nonempty P.isClosed_constrSet
      P.convex_constrSet hCone.smul_mem
  refine ⟨?_, ?_⟩
  · rintro ⟨Δ, hΔ, hKKT⟩
    obtain ⟨hx, _, hPrimal, hyNC⟩ := (P.isDeltaKKTWithMultiplier_iff N Δ x y).mp hKKT
    have hyDual : y ∈ P.dualCone := by
      rw [P.dualCone_def]
      exact ((Optimization.mem_normalCone_cone_iff hCone.zero_mem hCone.smul_mem).mp hyNC).2.1
    have hDualPsi : psiMeas M (fun v ↦ -P.lagrangian x v) P.dualCone y Δ = 0 :=
      ((dual_psiMeas_eq_zero_iff_mem_normalCone M (fun v ↦ -P.lagrangian x v) P.isClosed_dualCone
        P.convex_dualCone hyDual (P.gradient_neg_lagrangian_dual x y) hΔ).2).mpr
        (hRecip.mpr hyNC)
    exact ⟨hx, hyDual, Δ, hΔ, hPrimal, hDualPsi⟩
  · rintro ⟨hx, hyDual, Δ, hΔ, hPrimal, hDualPsi⟩
    have hcNC : P.constr x ∈ Optimization.normalCone P.dualCone y :=
      ((dual_psiMeas_eq_zero_iff_mem_normalCone M (fun v ↦ -P.lagrangian x v) P.isClosed_dualCone
        P.convex_dualCone hyDual (P.gradient_neg_lagrangian_dual x y) hΔ).2).mp hDualPsi
    exact ⟨Δ, hΔ, (P.isDeltaKKTWithMultiplier_iff N Δ x y).mpr ⟨hx, hΔ, hPrimal, hRecip.mp hcNC⟩⟩

/-! ### Saddle points of the augmented Lagrangian -/

/-- For a conic mixed-integer nonlinear program and any $\Delta, \mu > 0$, normal-cone
complementarity $y \in N_{\mathcal{K}}(c(x))$, vanishing of the augmented Lagrangian dual gradient
$\nabla_y \mathcal{L}_\mu(x, y) = 0$, and dual stationarity
$y \in \mathcal{Y} \wedge \Psi_{-\mathcal{L}_\mu(x, \cdot), \mathcal{Y}}(y, \Delta) = 0$ are
mutually equivalent. -/
theorem aux_primal_feasibility_tfae {n m : ℕ} (P : MixedIntegerNLP n m) (hCone : P.IsConic)
    (M : PLNorm m ∅) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) :
    List.TFAE
      [ y ∈ Optimization.normalCone P.constrSet (P.constr x),
        ∇ (fun v ↦ P.augLagrangian μ x v) y = 0,
        y ∈ P.dualCone ∧
          psiMeas M (fun v ↦ -P.augLagrangian μ x v) P.dualCone y Δ = 0 ] := by
  tfae_have 1 ↔ 2 := by
    rw [P.gradient_augLagrangian_dual hμ x y, sub_eq_zero, P.augSlack_apply]
    refine ⟨fun hy ↦
      (Optimization.mem_normalCone_iff_forall_metricProj P.constrSet_nonempty P.isClosed_constrSet
        P.convex_constrSet).mp hy μ hμ,
      fun hProj ↦
      (Optimization.mem_normalCone_iff_exists_metricProj P.constrSet_nonempty P.isClosed_constrSet
        P.convex_constrSet).mpr ⟨μ, hμ, hProj⟩⟩
  tfae_have 1 → 3 := by
    intro hyNC
    have hyDual : y ∈ P.dualCone := by
      rw [P.dualCone_def]
      exact ((Optimization.mem_normalCone_cone_iff hCone.zero_mem hCone.smul_mem).mp hyNC).2.1
    have hProj : P.constr x = P.augSlack μ x y := by
      rw [P.augSlack_apply]
      exact (Optimization.mem_normalCone_iff_forall_metricProj P.constrSet_nonempty
        P.isClosed_constrSet P.convex_constrSet).mp hyNC μ hμ
    have hGradZero : ∇ (fun v ↦ -P.augLagrangian μ x v) y = -(0 : EuclideanSpace ℝ (Fin m)) := by
      rw [P.gradient_neg_augLagrangian_dual hμ x y, hProj, sub_self]
    have hPsi : psiMeas M (fun v ↦ -P.augLagrangian μ x v) P.dualCone y Δ = 0 :=
      ((dual_psiMeas_eq_zero_iff_mem_normalCone M (fun v ↦ -P.augLagrangian μ x v)
        P.isClosed_dualCone P.convex_dualCone hyDual hGradZero hΔ).2).mpr
        (Optimization.zero_mem_normalCone hyDual)
    exact ⟨hyDual, hPsi⟩
  tfae_have 3 → 2 := by
    rintro ⟨hyDual, hPsi⟩
    have hGradNC : P.constr x - P.augSlack μ x y ∈ Optimization.normalCone P.dualCone y :=
      ((dual_psiMeas_eq_zero_iff_mem_normalCone M (fun v ↦ -P.augLagrangian μ x v)
        P.isClosed_dualCone P.convex_dualCone hyDual
        (P.gradient_neg_augLagrangian_dual hμ x y) hΔ).2).mp hPsi
    let z : EuclideanSpace ℝ (Fin m) := P.constr x + μ • y
    let p : EuclideanSpace ℝ (Fin m) :=
      Optimization.metricProj (Optimization.polarCone P.constrSet) z
    have hDecomp : Optimization.metricProj P.constrSet z + p = z :=
      Optimization.add_polarCone_metricProj_eq_self P.constrSet_nonempty P.isClosed_constrSet
        P.convex_constrSet hCone.smul_mem z
    have hResEq : P.constr x - P.augSlack μ x y = p - μ • y := by
      have hpSub : p = z - P.augSlack μ x y := by
        rw [P.augSlack_apply]; exact eq_sub_of_add_eq' hDecomp
      rw [hpSub]; dsimp [z]; abel
    have hpMem : p ∈ P.dualCone := by
      rw [P.dualCone_def]
      exact Optimization.metricProj_mem ⟨0, Optimization.zero_mem_polarCone P.constrSet⟩
        (Optimization.isClosed_polarCone P.constrSet)
        (Optimization.convex_polarCone P.constrSet) z
    have hwMem : μ⁻¹ • p ∈ P.dualCone := P.smul_mem_dualCone (inv_nonneg.mpr hμ.le) hpMem
    have hVI := (Optimization.mem_normalCone_iff.mp (hResEq ▸ hGradNC)).2 (μ⁻¹ • p) hwMem
    have hFactor : μ⁻¹ • p - y = μ⁻¹ • (p - μ • y) := by
      rw [smul_sub, inv_smul_smul₀ hμ.ne']
    rw [hFactor, real_inner_smul_right, real_inner_self_eq_norm_sq] at hVI
    have hNormSqNonpos : ‖p - μ • y‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hVI (inv_pos.mpr hμ)
    have hpEq : p - μ • y = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hNormSqNonpos (sq_nonneg _)))
    rw [P.gradient_augLagrangian_dual hμ x y, hResEq, hpEq]
  tfae_finish

/-- Any of the three equivalent conditions of `aux_primal_feasibility_tfae` implies primal
constraint feasibility $c(x) \in \mathcal{K}$ and dual cone membership $y \in \mathcal{Y}$. -/
theorem aux_primal_feasibility_mem {n m : ℕ} (P : MixedIntegerNLP n m) (hCone : P.IsConic)
    (M : PLNorm m ∅) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ)
    (h : y ∈ Optimization.normalCone P.constrSet (P.constr x) ∨
      ∇ (fun v ↦ P.augLagrangian μ x v) y = 0 ∨
      (y ∈ P.dualCone ∧
        psiMeas M (fun v ↦ -P.augLagrangian μ x v) P.dualCone y Δ = 0)) :
    P.constr x ∈ P.constrSet ∧ y ∈ P.dualCone := by
  have hTFAE := P.aux_primal_feasibility_tfae hCone M x y hΔ hμ
  have hyNC : y ∈ Optimization.normalCone P.constrSet (P.constr x) := by
    rcases h with h1 | h2 | h3
    · exact h1
    · exact (hTFAE.out 2 1).mp h2
    · exact (hTFAE.out 3 1).mp h3
  obtain ⟨hc, hyPol, _⟩ :=
    (Optimization.mem_normalCone_cone_iff hCone.zero_mem hCone.smul_mem).mp hyNC
  exact ⟨hc, P.dualCone_def.symm ▸ hyPol⟩

/-- Primal gradient coincidence $\nabla_x \mathcal{L}_\mu(x, y) = \nabla_x \mathcal{L}(x, y)$
whenever $y \in N_{\mathcal{K}}(c(x))$ and $\mu > 0$. -/
theorem gradient_augLagrangian_primal_eq_of_mem_normalCone {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) {μ : ℝ} (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ Optimization.normalCone P.constrSet (P.constr x)) :
    ∇ (fun u ↦ P.augLagrangian μ u y) x = ∇ (fun u ↦ P.lagrangian u y) x := by
  have hSlack : P.constr x = P.augSlack μ x y := by
    rw [P.augSlack_apply]
    exact (Optimization.mem_normalCone_iff_forall_metricProj P.constrSet_nonempty
      P.isClosed_constrSet P.convex_constrSet).mp hy μ hμ
  have hMult : P.augMultiplier μ x y = y := by
    rw [P.augMultiplier_apply, hSlack, sub_self, smul_zero, add_zero]
  rw [P.gradient_augLagrangian_primal_eq_lagrangian hSmooth hμ x y, hMult]

/-- For a smooth conic mixed-integer nonlinear program, KKT-criticality of $x$ with multiplier $y$,
existence of $\mu > 0$ such that $(x, y)$ is a local saddle point of $\mathcal{L}_\mu$ over
$\mathcal{X} \times \mathcal{Y}$, and the local saddle point property of $(x, y)$ for
$\mathcal{L}_\mu$ at every $\mu > 0$ are mutually equivalent. -/
theorem saddlePoint_augLagrangian_tfae {n m : ℕ} (P : MixedIntegerNLP n m) (hCone : P.IsConic)
    (hSmooth : P.IsSmooth) (N : PLNorm n P.intVars) (M : PLNorm m ∅)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    List.TFAE
      [ P.IsKKTWithMultiplier N x y,
        ∃ μ > 0, IsLocalSaddlePoint N M (P.augLagrangian μ) P.mixedIntSet P.dualCone x y,
        ∀ μ > 0, IsLocalSaddlePoint N M (P.augLagrangian μ) P.mixedIntSet P.dualCone x y ] := by
  tfae_have 3 → 2 := fun hAll ↦ ⟨1, zero_lt_one, hAll 1 zero_lt_one⟩
  tfae_have 2 → 1 := by
    rintro ⟨μ, hμ, hSaddle⟩
    obtain ⟨hx, hyDual, Δ, hΔ, hPrimalAL, hDualAL⟩ :=
      (isLocalSaddlePoint_iff N M (P.augLagrangian μ) P.mixedIntSet P.dualCone x y).mp hSaddle
    have hCond3 : y ∈ P.dualCone ∧
        psiMeas M (fun v ↦ -P.augLagrangian μ x v) P.dualCone y Δ = 0 := ⟨hyDual, hDualAL⟩
    have hyNC : y ∈ Optimization.normalCone P.constrSet (P.constr x) :=
      ((P.aux_primal_feasibility_tfae hCone M x y hΔ hμ).out 3 1).mp hCond3
    have hPrimalL : psiMeas N (fun u ↦ P.lagrangian u y) P.mixedIntSet x Δ = 0 := by
      rw [← psiMeas_congr_gradient N P.mixedIntSet Δ
        (P.gradient_augLagrangian_primal_eq_of_mem_normalCone hSmooth hμ hyNC)]
      exact hPrimalAL
    exact (P.isKKTWithMultiplier_iff N x y).mpr
      ⟨Δ, hΔ, (P.isDeltaKKTWithMultiplier_iff N Δ x y).mpr ⟨hx, hΔ, hPrimalL, hyNC⟩⟩
  tfae_have 1 → 3 := by
    intro hKKT μ hμ
    obtain ⟨Δ, hΔ, hΔKKT⟩ := (P.isKKTWithMultiplier_iff N x y).mp hKKT
    obtain ⟨hx, _, hPrimalL, hyNC⟩ := (P.isDeltaKKTWithMultiplier_iff N Δ x y).mp hΔKKT
    have hCond3 : y ∈ P.dualCone ∧
        psiMeas M (fun v ↦ -P.augLagrangian μ x v) P.dualCone y Δ = 0 :=
      ((P.aux_primal_feasibility_tfae hCone M x y hΔ hμ).out 1 3).mp hyNC
    have hPrimalAL : psiMeas N (fun u ↦ P.augLagrangian μ u y) P.mixedIntSet x Δ = 0 := by
      rw [psiMeas_congr_gradient N P.mixedIntSet Δ
        (P.gradient_augLagrangian_primal_eq_of_mem_normalCone hSmooth hμ hyNC)]
      exact hPrimalL
    exact (isLocalSaddlePoint_iff N M (P.augLagrangian μ) P.mixedIntSet P.dualCone x y).mpr
      ⟨hx, hCond3.1, Δ, hΔ, hPrimalAL, hCond3.2⟩
  tfae_finish

end MixedIntegerNLP

end Papers.arxiv_2406_12436
