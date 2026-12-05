module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raman Goyal, Dhrubajit Chowdhury, Shantanu
   Rane, "System Design Approach for Control of Differentially Private Dynamical Systems",
   arXiv:2403.08065 (v1), https://arxiv.org/abs/2403.08065v1, DOI:
   https://doi.org/10.23919/ACC60939.2024.10644971. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TrajectoryGaussianMechanism

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Trajectory Differential Privacy and the Gaussian Mechanism

This module formalizes Section `\label{s:DP}` of Raman Goyal, Dhrubajit Chowdhury, and Shantanu
Rane, *"System Design Approach for Control of Differentially Private Dynamical Systems"*
(`arXiv:2403.08065v1`), developing $\ell^2$ and $\ell^p$ trajectory spaces, $\beta$-adjacency
and its $\{0, 1\}$-valued indicator, $p$-norm trajectory sensitivity, $(\varepsilon, \delta)$-
differential privacy for trajectory mechanisms, and the trajectory Gaussian mechanism together with
a formal counterexample and repair for the sensitivity-radius scaling discrepancy in the paper's
Gaussian mechanism lemma.

## Main declarations

- `Papers.arxiv_2403_08065.adjIndicator`, `Papers.arxiv_2403_08065.adjIndicator_def`,
  `Papers.arxiv_2403_08065.adjIndicator_eq_one_iff`,
  `Papers.arxiv_2403_08065.adjIndicator_eq_zero_iff`,
  `Papers.arxiv_2403_08065.adjIndicator_symm`, `Papers.arxiv_2403_08065.adjIndicator_refl`:
  $\{0, 1\}$-valued indicator for trajectory $\beta$-adjacency on $\ell^2(\mathbb{N}; \mathbb{R}^n)$
  and its basic properties.
- `Papers.arxiv_2403_08065.TrajLp`, `Papers.arxiv_2403_08065.IsTrajLpAdjacent`,
  `Papers.arxiv_2403_08065.isTrajLpAdjacent_def`,
  `Papers.arxiv_2403_08065.isTrajLpAdjacent_iff`,
  `Papers.arxiv_2403_08065.isTrajLpAdjacent_two_iff`,
  `Papers.arxiv_2403_08065.trajLpSensitivity`,
  `Papers.arxiv_2403_08065.trajLpSensitivity_def`,
  `Papers.arxiv_2403_08065.trajLpSensitivity_two_eq`:
  infinite-horizon $\ell^p$ trajectory spaces, $\beta$-adjacency, $p$-norm sensitivity, and
  equivalence with `InformationTheory.trajSensitivity` at $p = 2$.
- `Papers.arxiv_2403_08065.IsTrajDiffPrivate`,
  `Papers.arxiv_2403_08065.isTrajDiffPrivate_def`,
  `Papers.arxiv_2403_08065.isTrajDiffPrivate_iff`,
  `Papers.arxiv_2403_08065.isTrajDiffPrivate_antitone_adj`,
  `Papers.arxiv_2403_08065.isTrajDiffPrivate_mono_privacy`:
  $(\varepsilon, \delta)$-differential privacy for trajectory mechanisms with respect to
  $\beta$-adjacency and its monotonicity properties.
- `Papers.arxiv_2403_08065.exists_not_isTrajDiffPrivate_of_paper_lemma1`,
  `Papers.arxiv_2403_08065.gaussianMechanism_isTrajDiffPrivate`,
  `Papers.arxiv_2403_08065.gaussianMechanism_isTrajDiffPrivate_linear`,
  `Papers.arxiv_2403_08065.exists_isTrajDiffPrivate_gaussianMechanism_linear`:
  counterexample to the extra $\beta$ factor in the source Gaussian mechanism bound, repaired
  nonlinear $\beta$-sensitivity and linear unit-sensitivity Gaussian mechanism theorems, and a
  nontrivial scaling witness.

## Source correspondence

From `main.tex` (`arXiv:2403.08065v1`), Section `\label{s:DP}`
(lines 123–157):

- Definition 1 (lines 130–132, Adjacency for trajectories): reuses `InformationTheory.TrajL2` and
  `InformationTheory.IsTrajAdjacent`, and defines `Papers.arxiv_2403_08065.adjIndicator`.
- Definition 2 (lines 136–141, $p$-norm sensitivity): defines `Papers.arxiv_2403_08065.TrajLp`,
  `Papers.arxiv_2403_08065.IsTrajLpAdjacent`, and `Papers.arxiv_2403_08065.trajLpSensitivity`,
  and proves `Papers.arxiv_2403_08065.trajLpSensitivity_two_eq`.
- Definition 3 (lines 145–150, Differential privacy for trajectories): defines
  `Papers.arxiv_2403_08065.IsTrajDiffPrivate` together with monotonicity in adjacency radius and
  privacy parameters.
- Lemma 1 (lines 154–156, Gaussian mechanism): formalizes the counterexample
  `Papers.arxiv_2403_08065.exists_not_isTrajDiffPrivate_of_paper_lemma1`, the repaired nonlinear
  theorem `Papers.arxiv_2403_08065.gaussianMechanism_isTrajDiffPrivate`, the unit-sensitivity
  linear theorem `Papers.arxiv_2403_08065.gaussianMechanism_isTrajDiffPrivate_linear`, and the
  non-vacuity witness `Papers.arxiv_2403_08065.exists_isTrajDiffPrivate_gaussianMechanism_linear`.

## Formalization Notes

- Section `\label{s:DP}`, Definition 2 (line 139) and Lemma 1 (line 155) of `arXiv:2403.08065v1`:
  Definition 2 defines $\Delta_p \mathcal{G}$ as the supremum of
  $\|\mathcal{G}(x) - \mathcal{G}(\tilde{x})\|_p$ over $\beta$-adjacent pairs
  ($\mathrm{Adj}_\beta(x, \tilde{x}) = 1$, printed with `B` in place of `\beta`), so
  $\Delta_2 \mathcal{G}$ already incorporates the adjacency parameter $\beta$. Lemma 1 then states
  $\sigma \ge \Delta_2 \mathcal{G} \cdot \beta \cdot \kappa(\delta, \varepsilon)$, multiplying by
  $\beta$ a second time. For $\beta < 1$ (e.g. $\beta = 1 / 10$, $\varepsilon = 1$,
  $\delta = 1 / 100$, $\mathcal{G} = \mathrm{id}$ on $\ell^2(\mathbb{N}; \mathbb{R}^1)$, where
  $\Delta_2 \mathrm{id} = 1 / 10$ and $\sigma = (1 / 100)\,\kappa(1 / 100, 1)$), the mechanism
  fails $(\varepsilon, \delta)$-differential privacy
  (`exists_not_isTrajDiffPrivate_of_paper_lemma1`). Dropping the duplicate $\beta$ factor
  (`gaussianMechanism_isTrajDiffPrivate`) or replacing $\Delta_2 \mathcal{G}$ with unit-radius
  sensitivity $\Delta_1 \mathcal{G}$ for bounded linear operators
  (`gaussianMechanism_isTrajDiffPrivate_linear`) yields valid $(\varepsilon, \delta)$-differential
  privacy guarantees.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_08065

/-! ### Trajectory adjacency indicator -/

section AdjacencyIndicator

/-- Indicator $\mathrm{Adj}_\beta(v, w) \in \{0, 1\}$ of trajectory $\beta$-adjacency on
$\ell^2(\mathbb{N}; \mathbb{R}^n)$, taking value $1$ when $\|v - w\|_{\ell^2} \le \beta$ and
$0$ otherwise. -/
noncomputable def adjIndicator {n : ℕ} (β : ℝ) (v w : InformationTheory.TrajL2 n) : ℕ :=
  @ite ℕ (InformationTheory.IsTrajAdjacent β v w) (Classical.propDecidable _) 1 0

/-- Unfolding formula for `Papers.arxiv_2403_08065.adjIndicator`. -/
lemma adjIndicator_def {n : ℕ} (β : ℝ) (v w : InformationTheory.TrajL2 n) :
    adjIndicator β v w =
      @ite ℕ (InformationTheory.IsTrajAdjacent β v w) (Classical.propDecidable _) 1 0 :=
  rfl

/-- Characterization of when the trajectory adjacency indicator equals $1$. -/
@[simp, grind =]
lemma adjIndicator_eq_one_iff {n : ℕ} (β : ℝ) (v w : InformationTheory.TrajL2 n) :
    adjIndicator β v w = 1 ↔ InformationTheory.IsTrajAdjacent β v w := by
  classical
  rw [adjIndicator_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ False.elim h01, fun h_adj ↦ False.elim (h h_adj)⟩

/-- Characterization of when the trajectory adjacency indicator equals $0$. -/
@[simp, grind =]
lemma adjIndicator_eq_zero_iff {n : ℕ} (β : ℝ) (v w : InformationTheory.TrajL2 n) :
    adjIndicator β v w = 0 ↔ ¬ InformationTheory.IsTrajAdjacent β v w := by
  classical
  rw [adjIndicator_def]
  split_ifs with h
  · exact ⟨fun h10 ↦ False.elim h10, fun hn ↦ False.elim (hn h)⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Symmetry of the trajectory adjacency indicator:
$\mathrm{Adj}_\beta(v, w) = \mathrm{Adj}_\beta(w, v)$. -/
lemma adjIndicator_symm {n : ℕ} (β : ℝ) (v w : InformationTheory.TrajL2 n) :
    adjIndicator β v w = adjIndicator β w v := by
  by_cases h : InformationTheory.IsTrajAdjacent β v w
  · rw [(adjIndicator_eq_one_iff β v w).mpr h,
      (adjIndicator_eq_one_iff β w v).mpr (InformationTheory.isTrajAdjacent_symm h)]
  · rw [(adjIndicator_eq_zero_iff β v w).mpr h,
      (adjIndicator_eq_zero_iff β w v).mpr
        (fun hwv ↦ h (InformationTheory.isTrajAdjacent_symm hwv))]

/-- Reflexivity of the trajectory adjacency indicator for $\beta \ge 0$:
$\mathrm{Adj}_\beta(v, v) = 1$. -/
lemma adjIndicator_refl {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (v : InformationTheory.TrajL2 n) :
    adjIndicator β v v = 1 :=
  (adjIndicator_eq_one_iff β v v).mpr (InformationTheory.isTrajAdjacent_refl hβ v)

end AdjacencyIndicator

/-! ### $\ell^p$ trajectory spaces and $p$-norm sensitivity -/

section LpSensitivity

/-- Infinite-horizon $\ell^p$ trajectory space
$\ell^p(\mathbb{N}; \mathbb{R}^n) := \mathrm{lp}(\lambda \_ : \mathbb{N} \mapsto
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n), p)$. -/
abbrev TrajLp (n : ℕ) (p : ℝ≥0∞) : Type :=
  lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin n)) p

/-- Two $\ell^p$ trajectories $v, w \in \ell^p(\mathbb{N}; \mathbb{R}^n)$ are
$\beta$-adjacent if $\|v - w\|_{\ell^p} \le \beta$. -/
def IsTrajLpAdjacent {n : ℕ} {p : ℝ≥0∞} (β : ℝ) (v w : TrajLp n p) : Prop :=
  ‖v - w‖ ≤ β

/-- Unfolding formula for `Papers.arxiv_2403_08065.IsTrajLpAdjacent`. -/
lemma isTrajLpAdjacent_def {n : ℕ} {p : ℝ≥0∞} (β : ℝ) (v w : TrajLp n p) :
    IsTrajLpAdjacent β v w = (‖v - w‖ ≤ β) := rfl

/-- Characterization of `Papers.arxiv_2403_08065.IsTrajLpAdjacent`. -/
@[simp, grind =]
lemma isTrajLpAdjacent_iff {n : ℕ} {p : ℝ≥0∞} (β : ℝ) (v w : TrajLp n p) :
    IsTrajLpAdjacent β v w ↔ ‖v - w‖ ≤ β := Iff.rfl

/-- Bridge equating $\ell^2$ trajectory $\beta$-adjacency `IsTrajLpAdjacent` ($p = 2$) with
`InformationTheory.IsTrajAdjacent`. -/
lemma isTrajLpAdjacent_two_iff {n : ℕ} (β : ℝ) (v w : InformationTheory.TrajL2 n) :
    IsTrajLpAdjacent (p := 2) β v w ↔ InformationTheory.IsTrajAdjacent β v w := by
  rw [isTrajLpAdjacent_iff, InformationTheory.isTrajAdjacent_iff]

/-- Trajectory $p$-norm sensitivity
$\Delta_p G := \sup \{ \|G(x) - G(x')\|_{\ell^p} \mid \|x - x'\|_{\ell^p} \le \beta \}$
of an operator $G : \ell^p(\mathbb{N}; \mathbb{R}^{n_x}) \to
\ell^p(\mathbb{N}; \mathbb{R}^{n_y})$. -/
noncomputable def trajLpSensitivity {nₓ n_y : ℕ} (p : ℝ≥0∞) (β : ℝ)
    (G : TrajLp nₓ p → TrajLp n_y p) : ℝ :=
  sSup { r : ℝ | ∃ x x', IsTrajLpAdjacent β x x' ∧ r = ‖G x - G x'‖ }

/-- Unfolding formula for `Papers.arxiv_2403_08065.trajLpSensitivity`. -/
lemma trajLpSensitivity_def {nₓ n_y : ℕ} (p : ℝ≥0∞) (β : ℝ)
    (G : TrajLp nₓ p → TrajLp n_y p) :
    trajLpSensitivity p β G =
      sSup { r : ℝ | ∃ x x', IsTrajLpAdjacent β x x' ∧ r = ‖G x - G x'‖ } := rfl

/-- At exponent $p = 2$, `trajLpSensitivity 2 β G` coincides with
`InformationTheory.trajSensitivity β G`. -/
lemma trajLpSensitivity_two_eq {nₓ n_y : ℕ} (β : ℝ)
    (G : InformationTheory.TrajL2 nₓ → InformationTheory.TrajL2 n_y) :
    trajLpSensitivity 2 β G = InformationTheory.trajSensitivity β G := by
  rw [trajLpSensitivity_def, InformationTheory.trajSensitivity_def]
  refine congrArg sSup (Set.ext fun r ↦ ?_)
  simp only [Set.mem_ofPred_eq, isTrajLpAdjacent_def, InformationTheory.isTrajAdjacent_def]

end LpSensitivity

/-! ### Differential privacy for trajectory mechanisms -/

section TrajectoryDifferentialPrivacy

/-- A trajectory mechanism
$M : \ell^2(\mathbb{N}; \mathbb{R}^{n_x}) \to \mathrm{Measure}(\mathbb{N} \times
\mathrm{Fin}\,n_y \to \mathbb{R})$
is $(\varepsilon, \delta)$-differentially private with respect to $\beta$-adjacency if for all
$\beta$-adjacent input trajectories $x, x' \in \ell^2(\mathbb{N}; \mathbb{R}^{n_x})$, the output
distributions $M(x)$ and $M(x')$ are $(\varepsilon, \delta)$-indistinguishable. -/
def IsTrajDiffPrivate {nₓ n_y : ℕ} (β ε δ : ℝ)
    (M : InformationTheory.TrajL2 nₓ → Measure (ℕ × Fin n_y → ℝ)) : Prop :=
  ∀ ⦃x x' : InformationTheory.TrajL2 nₓ⦄,
    InformationTheory.IsTrajAdjacent β x x' →
      InformationTheory.IsApproxIndistinguishable ε δ (M x) (M x')

/-- Unfolding formula for `Papers.arxiv_2403_08065.IsTrajDiffPrivate`. -/
lemma isTrajDiffPrivate_def {nₓ n_y : ℕ} (β ε δ : ℝ)
    (M : InformationTheory.TrajL2 nₓ → Measure (ℕ × Fin n_y → ℝ)) :
    IsTrajDiffPrivate β ε δ M =
      (∀ ⦃x x' : InformationTheory.TrajL2 nₓ⦄,
        InformationTheory.IsTrajAdjacent β x x' →
          InformationTheory.IsApproxIndistinguishable ε δ (M x) (M x')) := rfl

/-- Characterization of `Papers.arxiv_2403_08065.IsTrajDiffPrivate`. -/
@[simp, grind =]
lemma isTrajDiffPrivate_iff {nₓ n_y : ℕ} (β ε δ : ℝ)
    (M : InformationTheory.TrajL2 nₓ → Measure (ℕ × Fin n_y → ℝ)) :
    IsTrajDiffPrivate β ε δ M ↔
      ∀ ⦃x x' : InformationTheory.TrajL2 nₓ⦄,
        InformationTheory.IsTrajAdjacent β x x' →
          InformationTheory.IsApproxIndistinguishable ε δ (M x) (M x') := Iff.rfl

/-- Antitonicity of trajectory differential privacy in the adjacency radius: if
$\beta_1 \le \beta_2$ and $M$ is $(\varepsilon, \delta)$-differentially private for
$\beta_2$-adjacency, then $M$ is $(\varepsilon, \delta)$-differentially private for
$\beta_1$-adjacency. -/
lemma isTrajDiffPrivate_antitone_adj {nₓ n_y : ℕ} {β₁ β₂ ε δ : ℝ}
    {M : InformationTheory.TrajL2 nₓ → Measure (ℕ × Fin n_y → ℝ)}
    (hM : IsTrajDiffPrivate β₂ ε δ M) (hβ : β₁ ≤ β₂) :
    IsTrajDiffPrivate β₁ ε δ M := by
  rw [isTrajDiffPrivate_iff] at hM ⊢
  intro x x' hAdj
  rw [InformationTheory.isTrajAdjacent_iff] at hAdj
  exact hM ((InformationTheory.isTrajAdjacent_iff β₂ x x').mpr (hAdj.trans hβ))

/-- Monotonicity of trajectory differential privacy in the privacy parameters: if
$\varepsilon_1 \le \varepsilon_2$ and $\delta_1 \le \delta_2$, then
$(\varepsilon_1, \delta_1)$-differential privacy implies
$(\varepsilon_2, \delta_2)$-differential privacy. -/
lemma isTrajDiffPrivate_mono_privacy {nₓ n_y : ℕ} {β ε₁ ε₂ δ₁ δ₂ : ℝ}
    {M : InformationTheory.TrajL2 nₓ → Measure (ℕ × Fin n_y → ℝ)}
    (hM : IsTrajDiffPrivate β ε₁ δ₁ M) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsTrajDiffPrivate β ε₂ δ₂ M := by
  rw [isTrajDiffPrivate_iff] at hM ⊢
  intro x x' hAdj
  exact (hM hAdj).mono hε hδ

end TrajectoryDifferentialPrivacy

/-! ### Gaussian mechanism: counterexample to duplicate $\beta$ factor and repaired guarantees -/

section GaussianMechanism

private lemma nontrivial_trajL2 (n : ℕ) [NeZero n] : Nontrivial (InformationTheory.TrajL2 n) := by
  let u : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun _ ↦ 1)
  let x : InformationTheory.TrajL2 n := lp.single 2 (0 : ℕ) u
  refine ⟨⟨x, 0, fun hx0 ↦ ?_⟩⟩
  have hval : (x 0) ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ =
      (0 : InformationTheory.TrajL2 n) 0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := by
    rw [hx0]
  simp [x, u] at hval

private lemma trajGaussianMechanism_map_eval {nₓ n_y : ℕ}
    (G : InformationTheory.TrajL2 nₓ → InformationTheory.TrajL2 n_y)
    (v : ℝ≥0) (x : InformationTheory.TrajL2 nₓ) (p₀ : ℕ × Fin n_y) :
    (InformationTheory.trajGaussianMechanism G v x).map (fun f ↦ f p₀) =
      ProbabilityTheory.gaussianReal ((G x p₀.1) p₀.2) v := by
  rw [InformationTheory.trajGaussianMechanism_def, InformationTheory.trajGaussianNoise_def]
  have hmeas1 : Measurable (fun w : ℕ × Fin n_y → ℝ ↦ fun p ↦ (G x p.1) p.2 + w p) := by
    fun_prop
  have hmeas2 : Measurable (fun f : ℕ × Fin n_y → ℝ ↦ f p₀) := measurable_pi_apply p₀
  have hmeas3 : Measurable (fun z : ℝ ↦ (G x p₀.1) p₀.2 + z) :=
    measurable_id.const_add _
  rw [Measure.map_map hmeas2 hmeas1]
  change (Measure.infinitePi fun _ : ℕ × Fin n_y ↦ ProbabilityTheory.gaussianReal 0 v).map
      ((fun z : ℝ ↦ (G x p₀.1) p₀.2 + z) ∘ fun w : ℕ × Fin n_y → ℝ ↦ w p₀) =
    ProbabilityTheory.gaussianReal ((G x p₀.1) p₀.2) v
  rw [← Measure.map_map hmeas3 (measurable_pi_apply p₀), Measure.infinitePi_map_eval]
  simpa using ProbabilityTheory.gaussianReal_map_const_add (μ := 0) (v := v) ((G x p₀.1) p₀.2)

private lemma measureReal_Ioi_gaussianReal_eq_gaussianQ (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (x : ℝ) :
    (ProbabilityTheory.gaussianReal m v).real (Set.Ioi x) =
      ProbabilityTheory.gaussianQ ((x - m) / √(v : ℝ)) := by
  rw [ProbabilityTheory.gaussianQ_eq_cdf_neg,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv x]
  ring_nf

private lemma not_isApproxIndistinguishable_gaussianReal_one_tenth :
    let σ : ℝ := (1 / 100 : ℝ) * InformationTheory.gaussianMechanismScale (1 / 100) 1
    ¬ InformationTheory.IsApproxIndistinguishable 1 (1 / 100)
        (ProbabilityTheory.gaussianReal (1 / 10) ⟨σ ^ 2, sq_nonneg σ⟩)
        (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  intro σ hInd
  set ε : ℝ := 1
  set δ : ℝ := 1 / 100
  set Δ : ℝ := 1 / 10
  set c : ℝ := InformationTheory.gaussianMechanismScale δ ε
  have hε : 0 < ε := by norm_num
  have hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hc_pos : 0 < c := InformationTheory.gaussianMechanismScale_pos hε hδ
  have hσ_pos : 0 < σ := by positivity
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have hcoe : σ ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hsqrt_v : √(v : ℝ) = σ := Real.sqrt_sq hσ_pos.le
  set x₀ : ℝ := Δ / 2 + σ ^ 2 / Δ
  let E : Set ℝ := Set.Ioi x₀
  have hE : MeasurableSet E := measurableSet_Ioi
  have hIndE := (hInd.approxIndistinguishableReal hE).1
  set z : ℝ := InformationTheory.gaussianTailQInv δ
  have hz_gt : 1 < z :=
    InformationTheory.one_lt_gaussianTailQInv_of_le_one_tenth ⟨by norm_num, by norm_num⟩
  have hz_bdd : BddBelow { x : ℝ | InformationTheory.gaussianTailQ x ≤ δ } := by
    refine ⟨0, fun x hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hx
    by_contra! hx0
    have hle : (1 / 2 : ℝ) ≤ InformationTheory.gaussianTailQ x := by
      rw [← InformationTheory.gaussianTailQ_zero]
      exact InformationTheory.gaussianTailQ_antitone hx0.le
    have hδ_lt : δ < 1 / 2 := by norm_num [δ]
    exact lt_irrefl _ (hle.trans_lt (hx.trans_lt hδ_lt))
  have hz_le : z ≤ 4 := by
    have hq4 : InformationTheory.gaussianTailQ 4 ≤ δ := by
      rw [InformationTheory.gaussianTailQ_def,
        ← ProbabilityTheory.gaussianQ_eq_integral_gaussianPDFReal 4]
      have hchern :=
        ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (x := 4) (by norm_num)
      have hexp2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
      have hexp8 : (256 : ℝ) < Real.exp 8 := by
        calc
          (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
          _ < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ hexp2 (by norm_num) (by norm_num)
          _ = Real.exp (8 * 1) := (Real.exp_nat_mul 1 8).symm
          _ = Real.exp 8 := by norm_num
      have hexp_neg8 : Real.exp (-(4 : ℝ) ^ 2 / 2) < 1 / 256 := by
        rw [show -(4 : ℝ) ^ 2 / 2 = -8 by norm_num, Real.exp_neg, one_div]
        exact inv_strictAnti₀ (by norm_num) hexp8
      have hhalf : (1 / 2 : ℝ) * Real.exp (-(4 : ℝ) ^ 2 / 2) < δ := by
        simp only [δ]
        linarith
      exact hchern.trans hhalf.le
    exact csInf_le hz_bdd hq4
  have hs_lt : √(z ^ 2 + 2 * ε) < 17 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have hc_lt : c < 33 / 8 := by
    dsimp only [c]
    rw [InformationTheory.gaussianMechanismScale_def]
    linarith
  set t : ℝ := σ / Δ
  have ht_pos : 0 < t := div_pos hσ_pos (by norm_num)
  have ht_lt : t < 33 / 80 := by
    have ht_eq : t = c / 10 := by
      simp only [t, σ, c, Δ, δ, ε]
      ring
    linarith
  have hP_ge : 1 / 2 ≤ (ProbabilityTheory.gaussianReal Δ v).real E := by
    rw [measureReal_Ioi_gaussianReal_eq_gaussianQ Δ hv_ne x₀, hsqrt_v]
    have hargP : (x₀ - Δ) / σ = t - (2 * t)⁻¹ := by
      simp only [x₀, t, Δ]
      field_simp [hσ_pos.ne']
      ring
    have hargP_neg : t - (2 * t)⁻¹ ≤ 0 := by
      have hinv : (40 / 33 : ℝ) < (2 * t)⁻¹ := by
        rw [← one_div, lt_div_iff₀ (by positivity)]
        linarith
      linarith
    rw [hargP, ← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.antitone_gaussianQ hargP_neg
  have hQ_le : Real.exp ε * (ProbabilityTheory.gaussianReal 0 v).real E < 4 / 9 := by
    rw [measureReal_Ioi_gaussianReal_eq_gaussianQ 0 hv_ne x₀, hsqrt_v]
    have hargQ : (x₀ - 0) / σ = t + (2 * t)⁻¹ := by
      simp only [x₀, t, Δ]
      field_simp [hσ_pos.ne']
      ring
    have hargQ_gt : (3 / 2 : ℝ) < t + (2 * t)⁻¹ := by
      set a : ℝ := 33 / 80
      have hdiff : t + (2 * t)⁻¹ - (a + (2 * a)⁻¹) =
          (a - t) * ((2 * a * t)⁻¹ - 1) := by
        field_simp [ht_pos.ne']
        ring
      have h2at_lt : 2 * a * t < 1 := by
        have h1 : 2 * a * t < 2 * a * a := by gcongr
        have h2 : 2 * a * a < 1 := by
          simp only [a]
          norm_num
        exact h1.trans h2
      have hfac2 : 0 < (2 * a * t)⁻¹ - 1 := by
        rw [sub_pos, one_lt_inv₀ (by positivity)]
        exact h2at_lt
      have hprod_pos : 0 < (a - t) * ((2 * a * t)⁻¹ - 1) :=
        mul_pos (sub_pos.mpr ht_lt) hfac2
      have ha_gt : (3 / 2 : ℝ) < a + (2 * a)⁻¹ := by
        simp only [a]
        norm_num
      linarith
    have hchern := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
      (x := t + (2 * t)⁻¹) (by linarith)
    have hsq_gt : (9 / 4 : ℝ) < (t + (2 * t)⁻¹) ^ 2 := by nlinarith
    have hexp_prod : Real.exp ε * ((1 / 2 : ℝ) * Real.exp (-(t + (2 * t)⁻¹) ^ 2 / 2)) =
        (1 / 2 : ℝ) * Real.exp (1 - (t + (2 * t)⁻¹) ^ 2 / 2) := by
      rw [← mul_assoc, mul_comm (Real.exp ε) (1 / 2), mul_assoc, ← Real.exp_add]
      congr 2
      simp only [ε]
      ring
    have hexp_lt : Real.exp (1 - (t + (2 * t)⁻¹) ^ 2 / 2) < 8 / 9 := by
      have harg_lt : 1 - (t + (2 * t)⁻¹) ^ 2 / 2 < -(1 / 8 : ℝ) := by linarith
      have h1 : Real.exp (1 - (t + (2 * t)⁻¹) ^ 2 / 2) < Real.exp (-(1 / 8 : ℝ)) :=
        Real.exp_lt_exp.mpr harg_lt
      have h2 : Real.exp (-(1 / 8 : ℝ)) ≤ 8 / 9 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
      exact h1.trans_le h2
    have hstep1 : Real.exp ε * ProbabilityTheory.gaussianQ (t + (2 * t)⁻¹) ≤
        Real.exp ε * ((1 / 2 : ℝ) * Real.exp (-(t + (2 * t)⁻¹) ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hchern (Real.exp_nonneg ε)
    rw [hargQ]
    linarith
  simp only [δ] at hIndE
  linarith

/-- **Counterexample to the extra adjacency-radius factor in the Gaussian mechanism bound**:
for $\mathcal{G} = \mathrm{id}$ on $\ell^2(\mathbb{N}; \mathbb{R}^1)$, $\beta = 1 / 10$,
$\varepsilon = 1$, and $\delta = 1 / 100$, the $\beta$-sensitivity is
$\Delta_2 \mathcal{G} = 1 / 10$, so setting
$\sigma = \Delta_2 \mathcal{G} \cdot \beta \cdot \kappa(\delta, \varepsilon) =
(1 / 100)\,\kappa(1 / 100, 1)$ satisfies the printed threshold while failing
$(\varepsilon, \delta)$-differential privacy with respect to $\beta$-adjacency. -/
theorem exists_not_isTrajDiffPrivate_of_paper_lemma1 :
    ∃ (nₓ n_y : ℕ) (G : InformationTheory.TrajL2 nₓ → InformationTheory.TrajL2 n_y)
      (β ε δ σ : ℝ),
      0 < β ∧ 0 < ε ∧ δ ∈ Set.Ioo 0 (1 / 2) ∧ 0 < σ ∧
      BddAbove { r : ℝ | ∃ x x', InformationTheory.IsTrajAdjacent β x x' ∧ r = ‖G x - G x'‖ } ∧
      InformationTheory.trajSensitivity β G * β *
        InformationTheory.gaussianMechanismScale δ ε ≤ σ ∧
      ¬ IsTrajDiffPrivate β ε δ
        (InformationTheory.trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩) := by
  set β : ℝ := 1 / 10
  set ε : ℝ := 1
  set δ : ℝ := 1 / 100
  let G : InformationTheory.TrajL2 1 → InformationTheory.TrajL2 1 := id
  set σ : ℝ :=
    InformationTheory.trajSensitivity β G * β * InformationTheory.gaussianMechanismScale δ ε
  let u₀ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1 / 10)
  have hu₀_norm : ‖u₀‖ = 1 / 10 := by
    rw [EuclideanSpace.norm_eq]
    simp only [u₀, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [Real.sqrt_sq (norm_nonneg _)]
    simp
  let x : InformationTheory.TrajL2 1 := lp.single 2 (0 : ℕ) u₀
  have hx_norm : ‖x‖ = 1 / 10 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 1)) (by norm_num) (0 : ℕ) u₀,
      hu₀_norm]
  have hNontrivial : Nontrivial (InformationTheory.TrajL2 1) := nontrivial_trajL2 1
  have hTop : NontrivialTopology (InformationTheory.TrajL2 1) := inferInstance
  have hsens : InformationTheory.trajSensitivity β G = 1 / 10 := by
    have hid : G = (ContinuousLinearMap.id ℝ (InformationTheory.TrajL2 1) :
        InformationTheory.TrajL2 1 → InformationTheory.TrajL2 1) := rfl
    rw [hid, InformationTheory.trajSensitivity_continuousLinearMap _ (by norm_num : 0 ≤ β),
      ContinuousLinearMap.norm_id]
    norm_num [β]
  have hσ_eq : σ = (1 / 100 : ℝ) * InformationTheory.gaussianMechanismScale (1 / 100) 1 := by
    simp only [σ, hsens, β, ε, δ]
    ring
  have hε : 0 < ε := by norm_num
  have hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hσ_pos : 0 < σ := by
    rw [hσ_eq]
    have hc_pos : 0 < InformationTheory.gaussianMechanismScale (1 / 100) 1 :=
      InformationTheory.gaussianMechanismScale_pos hε hδ
    positivity
  have hBdd : BddAbove
      { r : ℝ | ∃ u u', InformationTheory.IsTrajAdjacent β u u' ∧ r = ‖G u - G u'‖ } := by
    refine ⟨β, ?_⟩
    rintro r ⟨u, u', hAdj, rfl⟩
    simpa [G, InformationTheory.isTrajAdjacent_iff] using hAdj
  refine ⟨1, 1, G, β, ε, δ, σ, by norm_num, hε, hδ, hσ_pos, hBdd, le_rfl, fun hDP ↦ ?_⟩
  have hx_adj : InformationTheory.IsTrajAdjacent β x 0 := by
    rw [InformationTheory.isTrajAdjacent_iff, sub_zero, hx_norm]
  have hInd : InformationTheory.IsApproxIndistinguishable ε δ
      (InformationTheory.trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ x)
      (InformationTheory.trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩ 0) :=
    (isTrajDiffPrivate_iff β ε δ _).mp hDP hx_adj
  let p₀ : ℕ × Fin 1 := (0, 0)
  have hMap := hInd.map (f := fun f : ℕ × Fin 1 → ℝ ↦ f p₀) (measurable_pi_apply p₀)
  rw [trajGaussianMechanism_map_eval G ⟨σ ^ 2, sq_nonneg σ⟩ x p₀,
    trajGaussianMechanism_map_eval G ⟨σ ^ 2, sq_nonneg σ⟩ 0 p₀] at hMap
  have hGx : (G x p₀.1) p₀.2 = 1 / 10 := by
    simp [G, x, p₀, u₀]
  have hG0 : (G 0 p₀.1) p₀.2 = 0 := by
    simp [G, p₀]
  rw [hGx, hG0] at hMap
  have hContra := not_isApproxIndistinguishable_gaussianReal_one_tenth
  dsimp only at hContra
  rw [← hσ_eq] at hContra
  exact hContra hMap

/-- **Repaired Gaussian mechanism theorem (nonlinear $\beta$-sensitivity form)**: if
$G : \ell^2(\mathbb{N}; \mathbb{R}^{n_x}) \to \ell^2(\mathbb{N}; \mathbb{R}^{n_y})$ has bounded
$\beta$-sensitivity $\Delta_\beta(G)$, $\varepsilon > 0$, $\delta \in (0, 1 / 2)$, and
$\sigma \ge \Delta_\beta(G)\,\kappa(\delta, \varepsilon)$ ($\sigma > 0$), then the trajectory
Gaussian mechanism $x \mapsto G(x) + v^p$ with i.i.d. $\mathcal{N}(0, \sigma^2)$ noise is
$(\varepsilon, \delta)$-differentially private with respect to $\beta$-adjacency. -/
theorem gaussianMechanism_isTrajDiffPrivate {nₓ n_y : ℕ}
    (G : InformationTheory.TrajL2 nₓ → InformationTheory.TrajL2 n_y) {β ε δ σ : ℝ}
    (hBdd : BddAbove { r : ℝ | ∃ u u', InformationTheory.IsTrajAdjacent β u u' ∧
      r = ‖G u - G u'‖ })
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2))
    (hσ_pos : 0 < σ)
    (hσ : InformationTheory.trajSensitivity β G *
      InformationTheory.gaussianMechanismScale δ ε ≤ σ) :
    IsTrajDiffPrivate β ε δ
      (InformationTheory.trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩) := by
  rw [isTrajDiffPrivate_iff]
  intro x x' hAdj
  exact InformationTheory.isTrajApproxDP_gaussianMechanism G hBdd hε hδ hσ_pos hσ hAdj

/-- **Repaired Gaussian mechanism theorem (linear unit-sensitivity form)**: for any bounded linear
operator $G : \ell^2(\mathbb{N}; \mathbb{R}^{n_x}) \to_L \ell^2(\mathbb{N}; \mathbb{R}^{n_y})$,
if $\varepsilon > 0$, $\delta \in (0, 1 / 2)$, and
$\sigma \ge \Delta_1(G)\,\beta\,\kappa(\delta, \varepsilon)$ ($\sigma > 0$), where
$\Delta_1(G) = \|G\|$ is the unit-radius sensitivity, then the trajectory Gaussian mechanism is
$(\varepsilon, \delta)$-differentially private with respect to $\beta$-adjacency. -/
theorem gaussianMechanism_isTrajDiffPrivate_linear {nₓ n_y : ℕ}
    (G : InformationTheory.TrajL2 nₓ →L[ℝ] InformationTheory.TrajL2 n_y) {β ε δ σ : ℝ}
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2))
    (hσ_pos : 0 < σ)
    (hσ : InformationTheory.unitTrajSensitivity G * β *
      InformationTheory.gaussianMechanismScale δ ε ≤ σ) :
    IsTrajDiffPrivate β ε δ
      (InformationTheory.trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩) := by
  rw [isTrajDiffPrivate_iff]
  intro x x' hAdj
  exact InformationTheory.isTrajApproxDP_gaussianMechanism_linear G hε hδ hσ_pos hσ hAdj

/-- **Non-vacuity witness for the linear trajectory Gaussian mechanism**: for a nonzero scalar
multiple $G = c \cdot \mathrm{id}$ on $\ell^2(\mathbb{N}; \mathbb{R}^2)$ and positive
parameters $\beta, \varepsilon, \delta, \sigma$, the trajectory Gaussian mechanism satisfies
$(\varepsilon, \delta)$-differential privacy with respect to $\beta$-adjacency. -/
theorem exists_isTrajDiffPrivate_gaussianMechanism_linear :
    ∃ (G : InformationTheory.TrajL2 2 →L[ℝ] InformationTheory.TrajL2 2) (β ε δ σ : ℝ),
      G ≠ 0 ∧ 0 < β ∧ 0 < ε ∧ δ ∈ Set.Ioo 0 (1 / 2) ∧ 0 < σ ∧
      IsTrajDiffPrivate β ε δ
        (InformationTheory.trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hNontrivial : Nontrivial (InformationTheory.TrajL2 2) := nontrivial_trajL2 2
  have hTop : NontrivialTopology (InformationTheory.TrajL2 2) := inferInstance
  let c : ℝ := 2
  let G : InformationTheory.TrajL2 2 →L[ℝ] InformationTheory.TrajL2 2 :=
    c • ContinuousLinearMap.id ℝ (InformationTheory.TrajL2 2)
  have hG_ne : G ≠ 0 := by
    intro hG0
    have hnorm : ‖G‖ = 0 := by rw [hG0, norm_zero]
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one] at hnorm
    norm_num [c] at hnorm
  have hunit : InformationTheory.unitTrajSensitivity G = 2 := by
    rw [InformationTheory.unitTrajSensitivity_continuousLinearMap G]
    simp only [G, norm_smul, ContinuousLinearMap.norm_id, mul_one, c]
    norm_num
  set β : ℝ := 1 / 2
  set ε : ℝ := 1
  set δ : ℝ := 1 / 4
  set σ : ℝ :=
    InformationTheory.unitTrajSensitivity G * β * InformationTheory.gaussianMechanismScale δ ε
  have hε : 0 < ε := by norm_num
  have hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hσ_pos : 0 < σ := by
    have hc_pos : 0 < InformationTheory.gaussianMechanismScale δ ε :=
      InformationTheory.gaussianMechanismScale_pos hε hδ
    have hσ_eq : σ =
        InformationTheory.unitTrajSensitivity G * β *
          InformationTheory.gaussianMechanismScale δ ε := rfl
    rw [hσ_eq, hunit]
    positivity
  exact ⟨G, β, ε, δ, σ, hG_ne, by norm_num, hε, hδ, hσ_pos,
    gaussianMechanism_isTrajDiffPrivate_linear G hε hδ hσ_pos le_rfl⟩

end GaussianMechanism

end Papers.arxiv_2403_08065

end
