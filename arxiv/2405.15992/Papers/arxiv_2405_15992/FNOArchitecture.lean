module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2405_15992.FNOLayers
public import Papers.arxiv_2405_15992.FNOParamFlattening
import Mathlib.Data.Set.Card.Arithmetic

/-!
# FNO Model Classes, Approximation Spaces, Covering Bounds, and Erratum 5 for `arXiv:2405.15992v1`

This module formalizes Section 3.0.1–3.0.3 and Appendix E.1–E.3 of Kovachki, Lanthaler, and
Mhaskar (`paper.tex`, lines 455–599, 656–704, 730–750, 1708–1810, and 2178–2193):

* Bounded-parameter FNO model classes `fnoClass` ($\mathrm{FNO}_{\kappa, d_c, L, B}$), `fnoSigma`
  ($\Sigma_m$), and `fnoSigmaPrime` ($\Sigma_m' := \{\Psi \in \Sigma_m : \|\Psi\| \le 2\}$), with
  compactness of all three classes in `C(𝒦, SpatialL2 d dout)` (Remark 3.7, `rem:compact`).
* FNO approximation spaces `fnoApproxSemiNorm`, `fnoApproxNorm`, `MemFnoApproxSpace`
  ($\mathcal{A}^\gamma$), `fnoApproxUnitBall` ($\mathcal{U}(\mathcal{A}^\gamma)$), the
  constant-output functional subspace `fnoFunctionalUnitBall` ($\mathcal{U}(\mathcal{A}^\gamma_0)$),
  and the clipped approximation bound `sInf_dist_fnoSigmaPrime_le` (eq. (3.7)).
* **Erratum 5 counterexamples** refuting:
  1. a `𝒦`-independent constant $C = C(d)$ in Proposition 3.9 (`prop:fno-covering`), using the
     linear 1D FNO $\Psi(u; w) = w \cdot u$ on $\mathcal{K}_R = \{0, R e_0\} \subset L^2((0,1))$;
  2. the literal `log (B * L * dc * κ / ε)` and `log (m / ε)` factors when $\varepsilon \ge B L d_c
     \kappa$ or $\varepsilon \ge m$;
  3. omitting the $\max(1, \varepsilon^{-1})$ factor inside the log when $\varepsilon = B$ varies
     over $B \ge 1$.
* **Repaired covering bounds**: `prop_fno_covering` with $\mathcal{K}$-dependent constant and
  $\log(e + B L d_c \kappa \max(1, \varepsilon^{-1}))$, and `cor_sigmam_covering` with
  $C m^7 \log(e + m \max(1, \varepsilon^{-1}))$.

## Main declarations

* `Papers.«arxiv-2405.15992».fnoClass`, `Papers.«arxiv-2405.15992».fnoSigma`,
  `Papers.«arxiv-2405.15992».fnoSigmaPrime`
* `Papers.«arxiv-2405.15992».isCompact_fnoClass`, `Papers.«arxiv-2405.15992».isCompact_fnoSigma`,
  `Papers.«arxiv-2405.15992».isCompact_fnoSigmaPrime`
* `Papers.«arxiv-2405.15992».fnoApproxSemiNorm`, `Papers.«arxiv-2405.15992».fnoApproxNorm`,
  `Papers.«arxiv-2405.15992».MemFnoApproxSpace`, `Papers.«arxiv-2405.15992».fnoApproxUnitBall`,
  `Papers.«arxiv-2405.15992».fnoFunctionalUnitBall`,
  `Papers.«arxiv-2405.15992».sInf_dist_fnoSigmaPrime_le`
* `Papers.«arxiv-2405.15992».not_prop_fno_covering_independent_of_compact`,
  `Papers.«arxiv-2405.15992».not_prop_fno_covering_large_eps`,
  `Papers.«arxiv-2405.15992».not_cor_sigmam_covering_large_eps`,
  `Papers.«arxiv-2405.15992».not_prop_fno_covering_without_depth_log`
* `Papers.«arxiv-2405.15992».prop_fno_covering`,
  `Papers.«arxiv-2405.15992».cor_sigmam_covering`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`):
  - Section 3.0.2 (lines 539–580): `eq:sigman`, `eq:Agamma-def`, `eq:Bgamma`,
    $\mathcal{U}(\mathcal{A}^\gamma_0)$.
  - Section 3.0.3 (lines 656–704, 730–750): $\Sigma_m'$, eq. (3.7), `rem:compact` (Remark 3.7),
    `prop:fno-covering` (Proposition 3.9), `cor:sigmam-covering` (Corollary 3.10).
  - Parameter flattening & Lemma E.5 (`lem:lip-covering`) live in `FNOParamFlattening.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped ENNReal NNReal ContDiff Topology BigOperators

/-! ### 1. FNO Model Classes $\mathrm{FNO}_{\kappa, d_c, L, B}$, $\Sigma_m$, $\Sigma_m'$ and
Compactness (`rem:compact`) -/

section ModelClasses

variable {d din dout : ℕ}

/-- Bounded-parameter FNO operator class $\mathrm{FNO}_{\kappa, d_c, L, B} \subset
C(\mathcal{K}; L^2((0,1)^d; \mathbb{R}^{d_{\mathrm{out}}}))$.
Empty when `dc = 0`, `din > dc`, or `dout > dc`. -/
def fnoClass (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (_hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) (κ dc L : ℕ) (B : ℝ) : Set C(𝒦, SpatialL2 d dout) :=
  {Ψ | ∃ (hdc : 1 ≤ dc) (hdin : din ≤ dc) (hdout : dout ≤ dc)
      (θ : FNOParams ⟨d, din, dout, dc, κ, L⟩),
      ‖θ‖ ≤ B ∧ Ψ = evalFNOContinuousMap hdc hdin hdout σ hσ 𝒦 θ}

theorem fnoClass_def (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) (κ dc L : ℕ) (B : ℝ) :
    fnoClass (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 κ dc L B =
      {Ψ | ∃ (hdc : 1 ≤ dc) (hdin : din ≤ dc) (hdout : dout ≤ dc)
          (θ : FNOParams ⟨d, din, dout, dc, κ, L⟩),
          ‖θ‖ ≤ B ∧ Ψ = evalFNOContinuousMap hdc hdin hdout σ hσ 𝒦 θ} := by
  rw [fnoClass]

@[simp]
theorem mem_fnoClass_iff {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} {κ dc L : ℕ} {B : ℝ} {Ψ : C(𝒦, SpatialL2 d dout)} :
    Ψ ∈ fnoClass σ hσ hσ0 𝒦 κ dc L B ↔
      ∃ (hdc : 1 ≤ dc) (hdin : din ≤ dc) (hdout : dout ≤ dc)
        (θ : FNOParams ⟨d, din, dout, dc, κ, L⟩),
        ‖θ‖ ≤ B ∧ Ψ = evalFNOContinuousMap hdc hdin hdout σ hσ 𝒦 θ := by
  rw [fnoClass_def]; rfl

theorem zero_mem_fnoClass (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) (κ dc L : ℕ) (hdc : 1 ≤ dc) (hdin : din ≤ dc)
    (hdout : dout ≤ dc) {B : ℝ} (hB : 0 ≤ B) :
    (0 : C(𝒦, SpatialL2 d dout)) ∈ fnoClass σ hσ hσ0 𝒦 κ dc L B :=
  ⟨hdc, hdin, hdout, (0 : FNOParams ⟨d, din, dout, dc, κ, L⟩), by simpa,
    (evalFNOContinuousMap_zero (arch := ⟨d, din, dout, dc, κ, L⟩) hdc hdin hdout σ hσ hσ0 𝒦).symm⟩

/-- Valid architectures contributing to $\Sigma_m$: $1 \le \kappa, 1 \le d_c, 1 \le L$ with
$\kappa^d \le m$, $d_c \le m$, $L \le m$, and $d_{\mathrm{in}}, d_{\mathrm{out}} \le d_c$. -/
structure SigmaArchIdx (d din dout m : ℕ) where
  /-- Fourier mode cut-off $\kappa \ge 1$ with $\kappa^d \le m$. -/
  κ : ℕ
  /-- Hidden channel width $d_c \ge \max(1, d_{\mathrm{in}}, d_{\mathrm{out}})$ with $d_c \le m$. -/
  dc : ℕ
  /-- Hidden depth $1 \le L \le m$. -/
  L : ℕ
  hκ_pos : 1 ≤ κ
  hκ_pow : κ ^ d ≤ m
  hdc_pos : 1 ≤ dc
  hdin : din ≤ dc
  hdout : dout ≤ dc
  hdc_le : dc ≤ m
  hL_pos : 1 ≤ L
  hL_le : L ≤ m
  deriving DecidableEq

private lemma kappa_le_of_pow_le {d κ m : ℕ} (hd : 1 ≤ d) (hpow : κ ^ d ≤ m) : κ ≤ m :=
  (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hd) κ).trans hpow

lemma finite_sigmaArchIdx {d : ℕ} (hd : 1 ≤ d) (din dout m : ℕ) :
    Finite (SigmaArchIdx d din dout m) := by
  refine Finite.of_injective
    (fun a : SigmaArchIdx d din dout m ↦
      ((⟨a.κ, Nat.lt_succ_of_le (kappa_le_of_pow_le hd a.hκ_pow)⟩ : Fin (m + 1)),
       (⟨a.dc, Nat.lt_succ_of_le a.hdc_le⟩ : Fin (m + 1)),
       (⟨a.L, Nat.lt_succ_of_le a.hL_le⟩ : Fin (m + 1)))) ?_
  rintro ⟨κ₁, dc₁, L₁, _, _, _, _, _, _, _, _⟩ ⟨κ₂, dc₂, L₂, _, _, _, _, _, _, _, _⟩ h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

/-- FNO model class $\Sigma_m \subset C(\mathcal{K}; L^2((0,1)^d; \mathbb{R}^{d_{\mathrm{out}}}))$
bounded by $\kappa^d, d_c, L \le m$, $1 \le \kappa, d_c, L$,
$d_{\mathrm{in}}, d_{\mathrm{out}} \le d_c$, and $\|\theta\|_\infty \le \exp(m)$. -/
def fnoSigma (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) (m : ℕ) : Set C(𝒦, SpatialL2 d dout) :=
  {Ψ | ∃ (κ dc L : ℕ), 1 ≤ κ ∧ κ ^ d ≤ m ∧ dc ≤ m ∧ 1 ≤ L ∧ L ≤ m ∧
      Ψ ∈ fnoClass σ hσ hσ0 𝒦 κ dc L (Real.exp (m : ℝ))}

theorem fnoSigma_def (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) (m : ℕ) :
    fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m =
      {Ψ | ∃ (κ dc L : ℕ), 1 ≤ κ ∧ κ ^ d ≤ m ∧ dc ≤ m ∧ 1 ≤ L ∧ L ≤ m ∧
          Ψ ∈ fnoClass σ hσ hσ0 𝒦 κ dc L (Real.exp (m : ℝ))} := by
  rw [fnoSigma]

@[simp]
theorem mem_fnoSigma_iff {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} {m : ℕ} {Ψ : C(𝒦, SpatialL2 d dout)} :
    Ψ ∈ fnoSigma σ hσ hσ0 𝒦 m ↔
      ∃ (κ dc L : ℕ), 1 ≤ κ ∧ κ ^ d ≤ m ∧ dc ≤ m ∧ 1 ≤ L ∧ L ≤ m ∧
        Ψ ∈ fnoClass σ hσ hσ0 𝒦 κ dc L (Real.exp (m : ℝ)) := by
  rw [fnoSigma_def]; rfl

theorem zero_mem_fnoSigma (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) {m : ℕ} (hm : 1 ≤ m) (hdin : din ≤ m) (hdout : dout ≤ m) :
    (0 : C(𝒦, SpatialL2 d dout)) ∈ fnoSigma σ hσ hσ0 𝒦 m :=
  ⟨1, m, 1, le_rfl, by simpa, le_rfl, le_rfl, hm,
    zero_mem_fnoClass σ hσ hσ0 𝒦 1 m 1 hm hdin hdout (Real.exp_pos _).le⟩

/-- Bounded-norm subset
$\Sigma_m' := \{\Psi \in \Sigma_m : \|\Psi\|_{C(\mathcal{K}; L^2)} \le 2\}$. -/
def fnoSigmaPrime (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) (m : ℕ) [CompactSpace 𝒦] : Set C(𝒦, SpatialL2 d dout) :=
  {Ψ ∈ fnoSigma σ hσ hσ0 𝒦 m | ‖Ψ‖ ≤ 2}

theorem fnoSigmaPrime_def (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) (m : ℕ) [CompactSpace 𝒦] :
    fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m =
      {Ψ ∈ fnoSigma σ hσ hσ0 𝒦 m | ‖Ψ‖ ≤ 2} := by
  rw [fnoSigmaPrime]

@[simp]
theorem mem_fnoSigmaPrime_iff {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {m : ℕ} {Ψ : C(𝒦, SpatialL2 d dout)} :
    Ψ ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m ↔ Ψ ∈ fnoSigma σ hσ hσ0 𝒦 m ∧ ‖Ψ‖ ≤ 2 := by
  rw [fnoSigmaPrime_def]; rfl

theorem zero_mem_fnoSigmaPrime (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] {m : ℕ} (hm : 1 ≤ m)
    (hdin : din ≤ m) (hdout : dout ≤ m) :
    (0 : C(𝒦, SpatialL2 d dout)) ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m :=
  ⟨zero_mem_fnoSigma σ hσ hσ0 𝒦 hm hdin hdout, by simp⟩

end ModelClasses

/-! ### 2. Compactness of FNO Model Classes (`rem:compact`) -/

section Compactness

variable {d din dout : ℕ}

private lemma exists_sup_norm_on_compact {d din : ℕ} {𝒦 : Set (SpatialL2 d din)}
    (h𝒦 : IsCompact 𝒦) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ 𝒦, ‖u‖ ≤ M := by
  rcases h𝒦.isBounded.subset_closedBall (0 : SpatialL2 d din) with ⟨M, hM⟩
  refine ⟨max 0 M, le_max_left 0 M, fun u hu ↦ ?_⟩
  exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hu : ‖u‖ ≤ M).trans
    (le_max_right 0 M)

private lemma continuous_evalFNOContinuousMap {arch : FNOArch} (hdc : 1 ≤ arch.dc)
    (hdin : arch.din ≤ arch.dc) (hdout : arch.dout ≤ arch.dc) (σ : ℝ → ℝ)
    (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 arch.d arch.din)} (h𝒦 : IsCompact 𝒦) :
    Continuous (evalFNOContinuousMap hdc hdin hdout σ hσ 𝒦) := by
  have _ : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
  rw [continuous_iff_continuousAt]; intro θ₀
  set B : ℝ := max 1 (‖θ₀‖ + 1)
  have hnbhd : Metric.closedBall (0 : FNOParams arch) B ∈ 𝓝 θ₀ := by
    refine mem_nhds_iff.mpr ⟨Metric.ball θ₀ 1, fun θ hθ ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : dist θ θ₀ < 1 := Metric.mem_ball.mp hθ
    calc ‖θ‖ = dist θ 0 := (dist_zero_right θ).symm
      _ ≤ dist θ θ₀ + dist θ₀ 0 := dist_triangle θ θ₀ 0
      _ ≤ 1 + ‖θ₀‖ := by rw [dist_zero_right]; linarith
      _ ≤ B := by rw [add_comm]; exact le_max_right 1 _
  obtain ⟨M, hM0, hM⟩ := exists_sup_norm_on_compact h𝒦
  have hlip := lipschitzOnWith_evalFNOContinuousMap (arch := arch) hdc hdin hdout σ hσ hσ0
    (B := B) (M := M) (le_max_left 1 _) hM0 hM
  exact (hlip.continuousOn.continuousWithinAt (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (by linarith) (le_max_right 1 (‖θ₀‖ + 1)))).continuousAt hnbhd

/-- $\mathrm{FNO}_{\kappa, d_c, L, B}$ is compact in
$C(\mathcal{K}; L^2((0,1)^d; \mathbb{R}^{d_{\mathrm{out}}}))$ for every compact $\mathcal{K}$. -/
theorem isCompact_fnoClass (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 d din)} (h𝒦 : IsCompact 𝒦) (κ dc L : ℕ) (B : ℝ) :
    IsCompact (fnoClass (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 κ dc L B) := by
  have _ : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
  by_cases hvalid : 1 ≤ dc ∧ din ≤ dc ∧ dout ≤ dc
  · rcases hvalid with ⟨hdc, hdin, hdout⟩
    have himg : fnoClass (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 κ dc L B =
        evalFNOContinuousMap (arch := ⟨d, din, dout, dc, κ, L⟩) hdc hdin hdout σ hσ 𝒦 ''
          Metric.closedBall (0 : FNOParams ⟨d, din, dout, dc, κ, L⟩) B := by
      ext Ψ; simp only [mem_fnoClass_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun ⟨_, _, _, θ, hθ, hΨ⟩ ↦ ⟨θ, hθ, hΨ.symm⟩,
        fun ⟨θ, hθ, hΨ⟩ ↦ ⟨hdc, hdin, hdout, θ, hθ, hΨ.symm⟩⟩
    rw [himg]
    exact (isCompact_closedBall_fnoParams _ B).image
      (continuous_evalFNOContinuousMap hdc hdin hdout σ hσ hσ0 h𝒦)
  · have hemp : fnoClass (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 κ dc L B = ∅ := by
      ext Ψ; simp only [mem_fnoClass_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hdc, hdin, hdout, _⟩; exact hvalid ⟨hdc, hdin, hdout⟩
    rw [hemp]; exact isCompact_empty

/-- $\Sigma_m$ is compact in $C(\mathcal{K}; L^2((0,1)^d; \mathbb{R}^{d_{\mathrm{out}}}))$ for
$d \ge 1$ and compact $\mathcal{K}$. -/
theorem isCompact_fnoSigma {d : ℕ} (hd : 1 ≤ d) (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) {𝒦 : Set (SpatialL2 d din)} (h𝒦 : IsCompact 𝒦) (m : ℕ) :
    IsCompact (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) := by
  have _ : Finite (SigmaArchIdx d din dout m) := finite_sigmaArchIdx hd din dout m
  have hunion : fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m =
      ⋃ a : SigmaArchIdx d din dout m,
        fnoClass σ hσ hσ0 𝒦 a.κ a.dc a.L (Real.exp (m : ℝ)) := by
    ext Ψ; constructor
    · rintro ⟨κ, dc, L, hκ, hκp, hdc_le, hL, hL_le, hdc, hdin, hdout, θ, hθ, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨κ, dc, L, hκ, hκp, hdc, hdin, hdout, hdc_le, hL, hL_le⟩,
        ⟨hdc, hdin, hdout, θ, hθ, rfl⟩⟩
    · rintro hΨ; rcases Set.mem_iUnion.mp hΨ with ⟨a, ha⟩
      exact ⟨a.κ, a.dc, a.L, a.hκ_pos, a.hκ_pow, a.hdc_le, a.hL_pos, a.hL_le, ha⟩
  rw [hunion]
  exact isCompact_iUnion fun a ↦ isCompact_fnoClass σ hσ hσ0 h𝒦 a.κ a.dc a.L (Real.exp (m : ℝ))

/-- $\Sigma_m' = \{\Psi \in \Sigma_m : \|\Psi\| \le 2\}$ is compact in
$C(\mathcal{K}; L^2((0,1)^d; \mathbb{R}^{d_{\mathrm{out}}}))$ for $d \ge 1$ and compact
$\mathcal{K}$. -/
theorem isCompact_fnoSigmaPrime {d : ℕ} (hd : 1 ≤ d) (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] (m : ℕ) :
    IsCompact (fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) := by
  have h𝒦 : IsCompact 𝒦 := isCompact_iff_compactSpace.mpr inferInstance
  have heq : fnoSigmaPrime (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m =
      fnoSigma σ hσ hσ0 𝒦 m ∩ Metric.closedBall (0 : C(𝒦, SpatialL2 d dout)) 2 := by
    ext Ψ; simp [mem_fnoSigmaPrime_iff, Metric.mem_closedBall, dist_zero_right]
  rw [heq]; exact (isCompact_fnoSigma hd σ hσ hσ0 h𝒦 m).inter_right Metric.isClosed_closedBall

end Compactness

/-! ### 3. FNO Approximation Spaces $\mathcal{A}^\gamma$, $\mathcal{A}^\gamma_0$ and Eq. (3.7) -/

section ApproximationSpaces

variable {d din dout : ℕ}

/-- Best approximation distance $\inf_{\Psi \in S} \|\mathcal{G} - \Psi\|_{C(\mathcal{K}; L^2)}$
for a subset $S \subset C(\mathcal{K}; L^2)$. -/
def bestApproxDist {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    (S : Set C(𝒦, SpatialL2 d dout)) (G : C(𝒦, SpatialL2 d dout)) : ℝ :=
  sInf {r : ℝ | ∃ Ψ ∈ S, r = dist G Ψ}

theorem bestApproxDist_nonneg {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    (S : Set C(𝒦, SpatialL2 d dout)) (G : C(𝒦, SpatialL2 d dout)) :
    0 ≤ bestApproxDist S G :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ dist_nonneg

theorem bestApproxDist_le_dist {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    {S : Set C(𝒦, SpatialL2 d dout)} {G Ψ : C(𝒦, SpatialL2 d dout)} (hΨ : Ψ ∈ S) :
    bestApproxDist S G ≤ dist G Ψ :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ dist_nonneg⟩ ⟨Ψ, hΨ, rfl⟩

/-- FNO approximation pseudo-seminorm $|\mathcal{G}|_{\mathcal{A}^\gamma} :=
\sup_{m \in \mathbb{N}_+} m^\gamma \inf_{\Psi \in \Sigma_m} \|\mathcal{G} - \Psi\|$. -/
def fnoApproxSemiNorm (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] (γ : ℝ)
    (G : C(𝒦, SpatialL2 d dout)) : ℝ :=
  sSup (Set.range fun m : ℕ+ ↦ (m : ℝ) ^ γ * bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G)

/-- FNO approximation pseudo-norm $\|\mathcal{G}\|_{\mathcal{A}^\gamma} :=
\|\mathcal{G}\|_{C(\mathcal{K}; L^2)} + |\mathcal{G}|_{\mathcal{A}^\gamma}$. -/
def fnoApproxNorm (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] (γ : ℝ)
    (G : C(𝒦, SpatialL2 d dout)) : ℝ :=
  ‖G‖ + fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G

/-- Membership in the FNO approximation space $\mathcal{A}^\gamma$: existence of
$C_{\mathcal{G}} \ge 0$ such that
$\inf_{\Psi \in \Sigma_m} \|\mathcal{G} - \Psi\| \le C_{\mathcal{G}} m^{-\gamma}$ for all
$m \ge 1$. -/
def MemFnoApproxSpace (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] (γ : ℝ)
    (G : C(𝒦, SpatialL2 d dout)) : Prop :=
  ∃ Cg ≥ 0, ∀ m : ℕ+, bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G ≤ Cg * (m : ℝ) ^ (-γ)

theorem memFnoApproxSpace_iff {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ : ℝ}
    {G : C(𝒦, SpatialL2 d dout)} :
    MemFnoApproxSpace σ hσ hσ0 𝒦 γ G ↔
      ∃ Cg ≥ 0, ∀ m : ℕ+, bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G ≤ Cg * (m : ℝ) ^ (-γ) := by
  rfl

theorem fnoApproxSemiNorm_nonneg (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] (γ : ℝ)
    (G : C(𝒦, SpatialL2 d dout)) : 0 ≤ fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G :=
  Real.sSup_nonneg (by
    rintro _ ⟨m, rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (bestApproxDist_nonneg _ _))

private lemma mul_rpow_bestApprox_le_of_mem {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ Cg : ℝ} {G : C(𝒦, SpatialL2 d dout)}
    (h : ∀ m : ℕ+, bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G ≤ Cg * (m : ℝ) ^ (-γ)) (m : ℕ+) :
    (m : ℝ) ^ γ * bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G ≤ Cg := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.pos
  calc (m : ℝ) ^ γ * bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G
      ≤ (m : ℝ) ^ γ * (Cg * (m : ℝ) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left (h m) (Real.rpow_nonneg hm_pos.le _)
    _ = Cg * ((m : ℝ) ^ γ * (m : ℝ) ^ (-γ)) := by ring
    _ = Cg := by rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]

theorem fnoApproxSemiNorm_le_of_mem {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ : ℝ}
    {G : C(𝒦, SpatialL2 d dout)} {Cg : ℝ} (hCg : 0 ≤ Cg)
    (h : ∀ m : ℕ+, bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G ≤ Cg * (m : ℝ) ^ (-γ)) :
    fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ Cg :=
  Real.sSup_le (by rintro _ ⟨m, rfl⟩; exact mul_rpow_bestApprox_le_of_mem h m) hCg

theorem bddAbove_fnoApproxSemiNorm {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ : ℝ}
    {G : C(𝒦, SpatialL2 d dout)} (hG : MemFnoApproxSpace σ hσ hσ0 𝒦 γ G) :
    BddAbove (Set.range fun m : ℕ+ ↦ (m : ℝ) ^ γ * bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G) := by
  rcases hG with ⟨Cg, -, h⟩
  exact ⟨max Cg 0, by
    rintro _ ⟨m, rfl⟩; exact (mul_rpow_bestApprox_le_of_mem h m).trans (le_max_left _ _)⟩

theorem mul_rpow_bestApproxDist_le_fnoApproxSemiNorm {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ}
    {hσ0 : σ 0 = 0} {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ : ℝ}
    {G : C(𝒦, SpatialL2 d dout)} (hG : MemFnoApproxSpace σ hσ hσ0 𝒦 γ G) (m : ℕ+) :
    (m : ℝ) ^ γ * bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G ≤
      fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G :=
  le_csSup (bddAbove_fnoApproxSemiNorm hG) ⟨m, rfl⟩

/-- Unit ball $\mathcal{U}(\mathcal{A}^\gamma) := \{\mathcal{G} \in \mathcal{A}^\gamma :
\|\mathcal{G}\|_{\mathcal{A}^\gamma} \le 1\}$. -/
def fnoApproxUnitBall (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] (γ : ℝ) :
    Set C(𝒦, SpatialL2 d dout) :=
  {G | MemFnoApproxSpace σ hσ hσ0 𝒦 γ G ∧ fnoApproxNorm σ hσ hσ0 𝒦 γ G ≤ 1}

@[simp]
theorem mem_fnoApproxUnitBall_iff {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ : ℝ}
    {G : C(𝒦, SpatialL2 d dout)} :
    G ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ ↔
      MemFnoApproxSpace σ hσ hσ0 𝒦 γ G ∧ fnoApproxNorm σ hσ hσ0 𝒦 γ G ≤ 1 := by rfl

/-- Embedding of scalar functionals $C(\mathcal{K}; \mathbb{R}) \to C(\mathcal{K};
L^2((0, 1)^d; \mathbb{R}))$ as constant-output operators. -/
def functionalToOperator (𝒦 : Set (SpatialL2 d din)) (g : C(𝒦, ℝ)) :
    C(𝒦, SpatialL2 d 1) where
  toFun u := constSpatialL2 d (g u)
  continuous_toFun := by
    have hc : Continuous (fun y : ℝ ↦ constSpatialL2 d y) := by
      rw [continuous_iff_continuousAt]; intro y
      refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {y'} hy' ↦ ?_⟩
      rwa [dist_constSpatialL2, ← Real.dist_eq]
    exact hc.comp g.continuous

@[simp]
theorem functionalToOperator_apply (𝒦 : Set (SpatialL2 d din)) (g : C(𝒦, ℝ)) (u : 𝒦) :
    functionalToOperator 𝒦 g u = constSpatialL2 d (g u) := by
  rw [functionalToOperator]; rfl

/-- Functional unit ball $\mathcal{U}(\mathcal{A}^\gamma_0) \subset C(\mathcal{K}; \mathbb{R})$:
scalar functionals whose constant-output lifts belong to $\mathcal{U}(\mathcal{A}^\gamma)$. -/
def fnoFunctionalUnitBall (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    (𝒦 : Set (SpatialL2 d din)) [CompactSpace 𝒦] (γ : ℝ) : Set C(𝒦, ℝ) :=
  {g | functionalToOperator 𝒦 g ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ}

@[simp]
theorem mem_fnoFunctionalUnitBall_iff {σ : ℝ → ℝ} {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0}
    {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦] {γ : ℝ} {g : C(𝒦, ℝ)} :
    g ∈ fnoFunctionalUnitBall σ hσ hσ0 𝒦 γ ↔
      functionalToOperator 𝒦 g ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ := by rfl

/-- For $\mathcal{G} \in \mathcal{U}(\mathcal{A}^\gamma)$, $m \ge 1$, and $\gamma > 0$, the
clipped class $\Sigma_m' = \{\Psi \in \Sigma_m : \|\Psi\| \le 2\}$ still approximates $\mathcal{G}$
at rate $|\mathcal{G}|_{\mathcal{A}^\gamma} m^{-\gamma}$. -/
theorem sInf_dist_fnoSigmaPrime_le {d : ℕ} (hd : 1 ≤ d) {σ : ℝ → ℝ}
    {hσ : LipschitzWith 1 σ} {hσ0 : σ 0 = 0} {𝒦 : Set (SpatialL2 d din)} [CompactSpace 𝒦]
    {γ : ℝ} (hγ : 0 < γ) {G : C(𝒦, SpatialL2 d dout)}
    {m : ℕ+} (hdin : din ≤ (m : ℕ)) (hdout : dout ≤ (m : ℕ))
    (hG : G ∈ fnoApproxUnitBall σ hσ hσ0 𝒦 γ) :
    bestApproxDist (fnoSigmaPrime σ hσ hσ0 𝒦 m) G ≤
      fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G * (m : ℝ) ^ (-γ) := by
  have h𝒦 : IsCompact 𝒦 := isCompact_iff_compactSpace.mpr inferInstance
  rcases hG with ⟨hmem, hnorm⟩
  have hnorm_def : ‖G‖ + fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ 1 := hnorm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_pow_le1 : (m : ℝ) ^ (-γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
  have hsemi_le1 : fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G ≤ 1 := by linarith [norm_nonneg G]
  have hG_norm_le1 : ‖G‖ ≤ 1 := by linarith [fnoApproxSemiNorm_nonneg σ hσ hσ0 𝒦 γ G]
  have hrate : bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G ≤
      fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G * (m : ℝ) ^ (-γ) := by
    have hmul := mul_rpow_bestApproxDist_le_fnoApproxSemiNorm hmem m
    have hrpow_inv : (m : ℝ) ^ (-γ) * (m : ℝ) ^ γ = 1 := by
      rw [← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero]
    calc bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G
        = (m : ℝ) ^ (-γ) * ((m : ℝ) ^ γ * bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G) := by
          rw [← mul_assoc, hrpow_inv, one_mul]
      _ ≤ (m : ℝ) ^ (-γ) * fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hm_pos.le _)
      _ = fnoApproxSemiNorm σ hσ hσ0 𝒦 γ G * (m : ℝ) ^ (-γ) := mul_comm _ _
  have hS_ne : (fnoSigma σ hσ hσ0 𝒦 m).Nonempty :=
    ⟨0, zero_mem_fnoSigma σ hσ hσ0 𝒦 m.2 hdin hdout⟩
  have hS_comp : IsCompact (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) :=
    isCompact_fnoSigma hd σ hσ hσ0 h𝒦 m
  obtain ⟨Ψ, hΨ_mem, hΨ_min⟩ :=
    hS_comp.exists_isMinOn hS_ne (continuous_const.dist continuous_id).continuousOn
  have hΨ_dist : dist G Ψ = bestApproxDist (fnoSigma σ hσ hσ0 𝒦 m) G := by
    apply le_antisymm
    · exact le_csInf ⟨dist G hS_ne.some, hS_ne.some, hS_ne.some_mem, rfl⟩
        fun _ ⟨Ψ', hΨ', hr⟩ ↦ hr ▸ hΨ_min hΨ'
    · exact bestApproxDist_le_dist hΨ_mem
  have hΨ_norm : ‖Ψ‖ ≤ 2 := by
    have hdist_le1 : dist G Ψ ≤ 1 :=
      hΨ_dist.symm ▸ hrate.trans
        (mul_le_mul hsemi_le1 hm_pow_le1 (Real.rpow_nonneg hm_pos.le _) zero_le_one |>.trans_eq
          (one_mul 1))
    calc ‖Ψ‖ = dist Ψ 0 := (dist_zero_right Ψ).symm
      _ ≤ dist Ψ G + dist G 0 := dist_triangle Ψ G 0
      _ = dist G Ψ + ‖G‖ := by rw [dist_comm Ψ G, dist_zero_right]
      _ ≤ 1 + 1 := add_le_add hdist_le1 hG_norm_le1
      _ = 2 := by norm_num
  exact (bestApproxDist_le_dist (show Ψ ∈ fnoSigmaPrime σ hσ hσ0 𝒦 m from
    ⟨hΨ_mem, hΨ_norm⟩)).trans_eq hΨ_dist |>.trans hrate

end ApproximationSpaces

/-! ### 4. Erratum 5 Counterexamples (`paper.tex`, lines 732–749) -/

section Erratum4Counterexamples

private def basisInput1D : SpatialL2 1 1 := trigModeVecLp 1 1 0 0

private lemma norm_basisInput1D : ‖basisInput1D‖ = 1 :=
  (orthonormal_trigModeVec 1 1).1 ((0 : Fin 1 → ℤ), (0 : Fin 1))

private abbrev linArch1D : FNOArch := ⟨1, 1, 1, 1, 1, 1⟩

private def linParam1D (p q : ℝ) : FNOParams linArch1D where
  lift _ _ := p
  layers _ :=
    { W := fun _ _ ↦ 1
      Phat := 0
      bhat := 0
      Phat_neg := fun _ _ _ ↦ by simp
      bhat_neg := fun _ _ ↦ by simp }
  proj _ _ := q

private lemma nnnorm_constMat1 (c : ℝ) : ‖fun _ _ : Fin 1 ↦ c‖₊ = ‖c‖₊ := by
  have h1 : ‖fun _ : Fin 1 ↦ c‖₊ = ‖c‖₊ := by
    rw [Pi.nnNorm_def, Finset.sup_const (Finset.univ_nonempty (α := Fin 1))]
  rw [Pi.nnNorm_def]; simp_rw [h1, Finset.sup_const (Finset.univ_nonempty (α := Fin 1))]

private lemma norm_linParam1D (p q : ℝ) : ‖linParam1D p q‖ = max |p| (max 1 |q|) := by
  rw [norm_fnoParams_eq]
  have hp : ‖(linParam1D p q).lift‖ = |p| := by
    change ((‖fun _ _ : Fin 1 ↦ p‖₊ : ℝ≥0) : ℝ) = |p|
    rw [nnnorm_constMat1 p, coe_nnNorm, Real.norm_eq_abs]
  have hq : ‖(linParam1D p q).proj‖ = |q| := by
    change ((‖fun _ _ : Fin 1 ↦ q‖₊ : ℝ≥0) : ℝ) = |q|
    rw [nnnorm_constMat1 q, coe_nnNorm, Real.norm_eq_abs]
  have hl : ‖(linParam1D p q).layers‖ = 1 := by
    have hlayer0 : ‖(linParam1D p q).layers (0 : Fin 1)‖₊ = 1 := by
      rw [← NNReal.coe_inj, coe_nnNorm, norm_layerParams_eq]
      have hW : ‖((linParam1D p q).layers (0 : Fin 1)).W‖ = 1 := by
        change ((‖fun _ _ : Fin 1 ↦ (1 : ℝ)‖₊ : ℝ≥0) : ℝ) = 1
        rw [nnnorm_constMat1 1, nnNorm_one, NNReal.coe_one]
      have hP : ‖((linParam1D p q).layers (0 : Fin 1)).Phat‖ = 0 := by simp [linParam1D]
      have hb : ‖((linParam1D p q).layers (0 : Fin 1)).bhat‖ = 0 := by simp [linParam1D]
      rw [hW, hP, hb]; norm_num
    change ((‖(linParam1D p q).layers‖₊ : ℝ≥0) : ℝ) = 1
    rw [Pi.nnNorm_def]; simp [show ∀ i : Fin 1, ‖(linParam1D p q).layers i‖₊ = 1 from
      fun i ↦ by fin_cases i; exact hlayer0]
  rw [hp, hl, hq]

private lemma pointwiseMat_const_1D (M : Fin 1 → Fin 1 → ℝ) (c : ℝ) (hM : M 0 0 = c)
    (v : SpatialL2 1 1) : pointwiseMat M v = c • v := by
  ext1
  filter_upwards [pointwiseMat_coeFn M v, Lp.coeFn_smul c v] with x hx hsm
  rw [hx, hsm]; ext i; fin_cases i; simp [hM]

private lemma evalFNO_linParam1D (p q : ℝ) (u : SpatialL2 1 1) :
    evalFNO (arch := linArch1D) id LipschitzWith.id (linParam1D p q) u = (q * p) • u := by
  have hlift : pointwiseMat (linParam1D p q).lift u = p • u := pointwiseMat_const_1D _ p rfl u
  have hlayer : ∀ v : SpatialL2 1 1,
      evalLayer (d := 1) (dc := 1) (κ := 1) id LipschitzWith.id
        ((linParam1D p q).layers ⟨0, by decide⟩) v = v := fun v ↦ by
    have hvW : pointwiseMat (d := 1) (m := 1) (n := 1)
        ((linParam1D p q).layers ⟨0, by decide⟩).W v = v := by
      simpa using pointwiseMat_const_1D ((linParam1D p q).layers ⟨0, by decide⟩).W 1 rfl v
    have hP0 : spectralConv (d := 1) (dc := 1) (κ := 1)
        ((linParam1D p q).layers ⟨0, by decide⟩).Phat v = 0 := spectralConv_zero_param v
    have hb0 : spectralBias (d := 1) (dc := 1) (κ := 1)
        ((linParam1D p q).layers ⟨0, by decide⟩).bhat = 0 := spectralBias_zero
    rw [evalLayer_def, hvW, hP0, hb0, add_zero, add_zero, pointwiseAct_id]
  have hproj : ∀ v : SpatialL2 1 1, pointwiseMat (linParam1D p q).proj v = q • v :=
    pointwiseMat_const_1D _ q rfl
  rw [evalFNO_def, evalPrefix_one_of_pos (arch := linArch1D) (by decide), hlift,
    hlayer (p • u), hproj (p • u), smul_smul]

private lemma evalFNOContinuousMap_linParam1D (K : Set (SpatialL2 1 1)) (p q : ℝ) (u : K) :
    evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl id LipschitzWith.id K
      (linParam1D p q) u = (q * p) • u.1 :=
  evalFNO_linParam1D p q u.1

private lemma mem_fnoClass_linParam1D (𝒦 : Set (SpatialL2 1 1)) {p q B : ℝ}
    (hp : |p| ≤ B) (h1 : 1 ≤ B) (hq : |q| ≤ B) :
    evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl id LipschitzWith.id 𝒦
      (linParam1D p q) ∈ fnoClass id LipschitzWith.id rfl 𝒦 1 1 1 B := by
  refine ⟨le_rfl, le_rfl, le_rfl, linParam1D p q, ?_, rfl⟩
  change ‖linParam1D p q‖ ≤ B; rw [norm_linParam1D]; exact max_le hp (max_le h1 hq)

private lemma two_mul_coe_lt_edist {X : Type*} [PseudoMetricSpace X] {x y : X} {ε : ℝ≥0}
    (hdist : (2 : ℝ) * ε < dist x y) :
    (2 : ℝ≥0∞) * (ε : ℝ≥0∞) < edist x y := by
  have hpos : (0 : ℝ) < dist x y := by linarith [show (0 : ℝ) ≤ 2 * ε by positivity]
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hdist

private lemma fin_grid_extCovering_ge {X : Type*} [PseudoMetricSpace X] {S : Set X} {n : ℕ}
    (f : Fin n → X) (hf_mem : ∀ i, f i ∈ S) {ε : ℝ≥0}
    (hf_sep : ∀ i j : Fin n, i ≠ j → (2 : ℝ) * ε < dist (f i) (f j)) :
    (n : ℕ∞) ≤ Metric.externalCoveringNumber ε S := by
  have hsep : Metric.IsSeparated (2 * ε) (Set.range f) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact two_mul_coe_lt_edist (hf_sep i j fun h ↦ hij (congrArg f h))
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hlt := hf_sep i j hne; rw [hij, dist_self] at hlt; linarith [NNReal.coe_nonneg ε]
  have hpack := hsep.encard_le_packingNumber (Set.range_subset_iff.mpr hf_mem)
  have hc : (Set.range f).encard = (n : ℕ∞) := by
    rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [← hc]; exact hpack.trans (Metric.packingNumber_two_mul_le_externalCoveringNumber _ _)

private lemma log_two_le_log_extCovering_pair {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) {ε : ℝ≥0} (hdist : (2 : ℝ) * ε < dist x y)
    {N : ℕ} (hcov : Metric.externalCoveringNumber ε S ≤ (N : ℕ∞)) :
    0 < Real.log (N : ℝ) := by
  let f : Fin 2 → X := fun i ↦ if i = 0 then x else y
  have hf_mem : ∀ i : Fin 2, f i ∈ S := fun i ↦ by fin_cases i <;> assumption
  have hf_sep : ∀ i j : Fin 2, i ≠ j → (2 : ℝ) * ε < dist (f i) (f j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdist
    · simpa [f, dist_comm] using hdist
    · exact (hij rfl).elim
  have h2_le : (2 : ℕ∞) ≤ Metric.externalCoveringNumber ε S :=
    fin_grid_extCovering_ge f hf_mem hf_sep
  exact Real.log_pos (by exact_mod_cast (by exact_mod_cast h2_le.trans hcov : 2 ≤ N))

private lemma dist_linParam_ge {K : Set (SpatialL2 1 1)} (u : SpatialL2 1 1) (hu : u ∈ K)
    [CompactSpace K] (p q p' q' : ℝ) :
    |(q * p - q' * p')| * ‖u‖ ≤
      dist
        (evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl id LipschitzWith.id K
          (linParam1D p q))
        (evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl id LipschitzWith.id K
          (linParam1D p' q')) := by
  have hge := ContinuousMap.dist_apply_le_dist
    (f := (evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl
      id LipschitzWith.id K (linParam1D p q) : C(K, SpatialL2 1 1)))
    (g := (evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl
      id LipschitzWith.id K (linParam1D p' q') : C(K, SpatialL2 1 1))) ⟨u, hu⟩
  rw [show evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl id LipschitzWith.id K
        (linParam1D p q) ⟨u, hu⟩ = (q * p) • u from
      evalFNOContinuousMap_linParam1D K p q ⟨u, hu⟩,
    show evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl id LipschitzWith.id K
        (linParam1D p' q') ⟨u, hu⟩ = (q' * p') • u from
      evalFNOContinuousMap_linParam1D K p' q' ⟨u, hu⟩,
    dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs] at hge
  exact hge

private lemma nat_abs_sub_ge_one {i j : ℕ} (hij : i ≠ j) :
    (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hij))
  have h1R : (1 : ℝ) ≤ ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h1R

private lemma linParam1D_pair_dist_gt {K : Set (SpatialL2 1 1)}
    (hmem : (3 : ℝ) • basisInput1D ∈ K) [CompactSpace K] :
    (2 : ℝ) * Real.toNNReal 1 < dist
      (evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl
        id LipschitzWith.id K (linParam1D 0 1))
      (evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl
        id LipschitzWith.id K (linParam1D 1 1)) := by
  have hge := dist_linParam_ge ((3 : ℝ) • basisInput1D) hmem 0 1 1 1
  rw [norm_smul, Real.norm_eq_abs, norm_basisInput1D, mul_one] at hge
  norm_num at hge; simp only [Real.coe_toNNReal _ zero_le_one]; linarith

private lemma ceil_log_contradiction {C : ℝ} {C0 R N : ℕ}
    (hC0 : C0 = Nat.ceil (Real.exp ((max C 0) * Real.log (Real.exp 1 + 1)) + 1))
    (hR : R = C0 * 3 + 6) (hkN : R / 3 + 1 ≤ N)
    (hlog : Real.log (N : ℝ) ≤ C * Real.log (Real.exp 1 + 1)) : False := by
  have hk1 : C0 ≤ R / 3 := by subst hR; omega
  have h1 : Real.exp ((max C 0) * Real.log (Real.exp 1 + 1)) + 1 ≤ (C0 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hC0.symm.le)
  have h2 : (C0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : C0 < N)
  have hlog_pos : 0 < Real.log (Real.exp 1 + 1) :=
    Real.log_pos (by linarith [Real.exp_one_gt_two])
  have hlog_lt : (max C 0) * Real.log (Real.exp 1 + 1) < Real.log (N : ℝ) := by
    rw [← Real.log_exp ((max C 0) * Real.log (Real.exp 1 + 1))]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  linarith [mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_pos.le]

/-- Counterexample: the FNO covering constant cannot be independent of the compact input set
$\mathcal{K}$. For $\mathcal{K}_R = \{0, R e_0\} \subset L^2((0,1))$ and linear 1D FNOs
$\Psi(u; w) = w \cdot u$ ($|w| \le 1$), $\log \mathcal{N}^{\mathrm{ext}}(\mathrm{FNO}, 1) \ge
\log(R/3) \to \infty$ as $R \to \infty$, while any $\mathcal{K}$-independent bound is constant. -/
theorem not_prop_fno_covering_independent_of_compact :
    ¬ ∃ C : ℝ, ∀ (𝒦 : Set (SpatialL2 1 1)) (h𝒦 : IsCompact 𝒦) (_ : 𝒦.Nonempty)
      (ε : ℝ), 0 < ε →
      have : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
      ∃ N : ℕ, 1 ≤ N ∧
        Metric.externalCoveringNumber (Real.toNNReal ε)
          (fnoClass (d := 1) (din := 1) (dout := 1) id LipschitzWith.id rfl 𝒦 1 1 1 1) ≤
            (N : ℕ∞) ∧
        Real.log (N : ℝ) ≤
          C * (1 : ℝ) ^ (1 : ℕ) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 *
            Real.log (Real.exp 1 + (1 * 1 * 1 * 1 : ℝ) / ε) := by
  rintro ⟨C, hC⟩
  set C0 : ℕ := Nat.ceil (Real.exp ((max C 0) * Real.log (Real.exp 1 + 1)) + 1)
  set R : ℕ := C0 * 3 + 6
  set K : Set (SpatialL2 1 1) := {0, (R : ℝ) • basisInput1D}
  have hK : IsCompact K := (Set.finite_singleton _ |>.insert _).isCompact
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨N, _, hcov, hlog⟩ := hC K hK ⟨0, by simp [K]⟩ 1 zero_lt_one
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  set kmax : ℕ := R / 3
  let f : Fin (kmax + 1) → C(K, SpatialL2 1 1) := fun j ↦
    evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl id LipschitzWith.id K
      (linParam1D ((3 * (j : ℝ)) / (R : ℝ)) 1)
  have hf_mem : ∀ j, f j ∈ fnoClass id LipschitzWith.id rfl K 1 1 1 1 := fun j ↦
    mem_fnoClass_linParam1D K (by
      rw [abs_of_nonneg (by positivity), div_le_one hR_pos]
      have hj : j.1 ≤ kmax := Nat.le_of_lt_succ j.isLt
      exact_mod_cast (by omega : 3 * j.1 ≤ R)) le_rfl (by norm_num)
  have hle_ext := fin_grid_extCovering_ge f hf_mem (ε := Real.toNNReal 1) fun i j hij ↦ by
    have hij_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    have hmem : (R : ℝ) • basisInput1D ∈ K := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hge := dist_linParam_ge ((R : ℝ) • basisInput1D) hmem
      ((3 * (i : ℝ)) / (R : ℝ)) 1 ((3 * (j : ℝ)) / (R : ℝ)) 1
    rw [norm_smul, norm_basisInput1D, mul_one, Real.norm_eq_abs, abs_of_pos hR_pos,
      one_mul, one_mul] at hge
    have hmul : |3 * (i : ℝ) / (R : ℝ) - 3 * (j : ℝ) / (R : ℝ)| * (R : ℝ) =
        3 * |(i : ℝ) - (j : ℝ)| := by
      have hsub : 3 * (i : ℝ) / (R : ℝ) - 3 * (j : ℝ) / (R : ℝ) =
          (3 * ((i : ℝ) - (j : ℝ))) / (R : ℝ) := by ring
      rw [hsub, abs_div, abs_of_pos hR_pos, div_mul_cancel₀ _ hR_pos.ne', abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have habs := nat_abs_sub_ge_one hij_nat
    rw [Real.coe_toNNReal _ zero_le_one]; linarith
  simp only [one_pow, pow_one, mul_one, div_one] at hlog
  exact ceil_log_contradiction rfl rfl (by exact_mod_cast hle_ext.trans hcov) hlog

/-- Counterexample: the unshifted logarithm $\log(B L d_c \kappa / \varepsilon)$ vanishes at
$\varepsilon = B L d_c \kappa = 1$, while $\log \mathcal{N}^{\mathrm{ext}} > 0$
on $\mathcal{K} = \{0, 3 e_0\}$. -/
theorem not_prop_fno_covering_large_eps :
    ∃ (𝒦 : Set (SpatialL2 1 1)) (h𝒦 : IsCompact 𝒦) (_ : 𝒦.Nonempty) (ε : ℝ), 0 < ε ∧
      have : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
      ∀ C : ℝ, ¬ ∃ N : ℕ, 1 ≤ N ∧
        Metric.externalCoveringNumber (Real.toNNReal ε)
          (fnoClass (d := 1) (din := 1) (dout := 1) id LipschitzWith.id rfl 𝒦 1 1 1 1) ≤
            (N : ℕ∞) ∧
        Real.log (N : ℝ) ≤
          C * (1 : ℝ) ^ (1 : ℕ) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 *
            Real.log ((1 * 1 * 1 * 1 : ℝ) / ε) := by
  set K : Set (SpatialL2 1 1) := {0, (3 : ℝ) • basisInput1D}
  have hK : IsCompact K := (Set.finite_singleton _ |>.insert _).isCompact
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine ⟨K, hK, ⟨0, by simp [K]⟩, 1, zero_lt_one, ?_⟩
  rintro _ C ⟨N, -, hcov, hlog⟩
  have hdist := linParam1D_pair_dist_gt (K := K) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hlog_pos := log_two_le_log_extCovering_pair
    (mem_fnoClass_linParam1D K (by norm_num) le_rfl (by norm_num))
    (mem_fnoClass_linParam1D K (by norm_num) le_rfl (by norm_num)) hdist hcov
  simp only [mul_one, div_one, Real.log_one] at hlog; linarith

/-- Counterexample: the unshifted logarithm $\log(m \varepsilon^{-1})$ vanishes at
$\varepsilon = m = 1$, while $\log \mathcal{N}^{\mathrm{ext}}(\Sigma_1, 1) > 0$ on
$\mathcal{K} = \{0, 3 e_0\}$. -/
theorem not_cor_sigmam_covering_large_eps :
    ∃ (𝒦 : Set (SpatialL2 1 1)) (h𝒦 : IsCompact 𝒦) (_ : 𝒦.Nonempty) (ε : ℝ), 0 < ε ∧
      have : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
      ∀ C : ℝ, ¬ ∃ N : ℕ, 1 ≤ N ∧
        Metric.externalCoveringNumber (Real.toNNReal ε)
          (fnoSigma (d := 1) (din := 1) (dout := 1) id LipschitzWith.id rfl 𝒦 1) ≤
            (N : ℕ∞) ∧
        Real.log (N : ℝ) ≤ C * (1 : ℝ) ^ 7 * Real.log ((1 : ℝ) * ε⁻¹) := by
  set K : Set (SpatialL2 1 1) := {0, (3 : ℝ) • basisInput1D}
  have hK : IsCompact K := (Set.finite_singleton _ |>.insert _).isCompact
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine ⟨K, hK, ⟨0, by simp [K]⟩, 1, zero_lt_one, ?_⟩
  rintro _ C ⟨N, -, hcov, hlog⟩
  have hsub : fnoClass (d := 1) (din := 1) (dout := 1) id LipschitzWith.id rfl K 1 1 1 1 ⊆
      fnoSigma (d := 1) (din := 1) (dout := 1) id LipschitzWith.id rfl K 1 := by
    rintro Ψ ⟨hdc, hdin, hdout, θ, hθ, hΨ⟩
    exact ⟨1, 1, 1, le_rfl, by norm_num, le_rfl, le_rfl, le_rfl, hdc, hdin, hdout, θ,
      hθ.trans (by simp : (1 : ℝ) ≤ Real.exp (1 : ℕ)), hΨ⟩
  have hdist := linParam1D_pair_dist_gt (K := K) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hlog_pos := log_two_le_log_extCovering_pair
    (hsub (mem_fnoClass_linParam1D K (by norm_num) le_rfl (by norm_num)))
    (hsub (mem_fnoClass_linParam1D K (by norm_num) le_rfl (by norm_num))) hdist hcov
  simp only [inv_one, mul_one, one_pow, Real.log_one, mul_zero] at hlog; linarith

/-- Counterexample: even with $\log(e + B L d_c \kappa / \varepsilon)$, the covering bound
cannot omit $\max(1, \varepsilon^{-1})$ when $\varepsilon = B$ varies over $B \ge 1$. For
$\mathcal{K} = \{e_0\}$ and $P = B, W_1 = 1, Q \in [-B, B]$, $\Psi(e_0) = Q B e_0$ spans
$[-B^2, B^2] e_0$, giving $\log \mathcal{N}^{\mathrm{ext}} \ge \log(B / 3) \to \infty$ while
$\log(e + 1)$ is constant. -/
theorem not_prop_fno_covering_without_depth_log :
    ∃ (𝒦 : Set (SpatialL2 1 1)) (h𝒦 : IsCompact 𝒦) (_ : 𝒦.Nonempty),
      have : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
      ∀ C : ℝ, ∃ (B : ℝ), 1 ≤ B ∧
        ¬ ∃ N : ℕ, 1 ≤ N ∧
          Metric.externalCoveringNumber (Real.toNNReal B)
            (fnoClass (d := 1) (din := 1) (dout := 1) id LipschitzWith.id rfl 𝒦 1 1 1 B) ≤
              (N : ℕ∞) ∧
          Real.log (N : ℝ) ≤
            C * (1 : ℝ) ^ (1 : ℕ) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 *
              Real.log (Real.exp 1 + (B * 1 * 1 * 1 : ℝ) / B) := by
  set K : Set (SpatialL2 1 1) := {basisInput1D}
  have hK : IsCompact K := isCompact_singleton
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine ⟨K, hK, ⟨basisInput1D, rfl⟩, ?_⟩
  intro _ C
  set C0 : ℕ := Nat.ceil (Real.exp ((max C 0) * Real.log (Real.exp 1 + 1)) + 1)
  set M : ℕ := C0 * 3 + 6
  set B : ℝ := (M : ℝ)
  have hB1 : 1 ≤ B := by change (1 : ℝ) ≤ (M : ℝ); exact_mod_cast (by omega : 1 ≤ M)
  refine ⟨B, hB1, ?_⟩
  rintro ⟨N, -, hcov, hlog⟩
  set kmax : ℕ := M / 3
  let f' : Fin (kmax + 1) → C(K, SpatialL2 1 1) := fun j ↦
    evalFNOContinuousMap (arch := linArch1D) le_rfl le_rfl le_rfl id LipschitzWith.id K
      (linParam1D B (3 * (j : ℝ)))
  have hf_mem : ∀ j, f' j ∈ fnoClass id LipschitzWith.id rfl K 1 1 1 B := fun j ↦
    mem_fnoClass_linParam1D K (by rw [abs_of_nonneg (by positivity)]) hB1 (by
      rw [abs_of_nonneg (by positivity)]
      have hj : j.1 ≤ kmax := Nat.le_of_lt_succ j.isLt
      change 3 * ((j : ℕ) : ℝ) ≤ (M : ℝ); exact_mod_cast (by omega : 3 * j.1 ≤ M))
  have hle_ext := fin_grid_extCovering_ge f' hf_mem (ε := Real.toNNReal B) fun i j hij ↦ by
    have hij_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    have hB_pos : 0 < B := by positivity
    have hge := dist_linParam_ge basisInput1D (Set.mem_singleton basisInput1D)
      B (3 * (i : ℝ)) B (3 * (j : ℝ))
    rw [norm_basisInput1D, mul_one,
      show 3 * (i : ℝ) * B - 3 * (j : ℝ) * B = 3 * B * ((i : ℝ) - (j : ℝ)) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hB_pos] at hge
    have habs := nat_abs_sub_ge_one hij_nat
    have hmul : 3 * B ≤ 3 * B * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| :=
      le_mul_of_one_le_right (by positivity) habs
    rw [Real.coe_toNNReal _ hB_pos.le]; linarith
  have hBne : B ≠ 0 := by positivity
  simp only [one_pow, pow_one, mul_one, div_self hBne] at hlog
  exact ceil_log_contradiction rfl rfl (by exact_mod_cast hle_ext.trans hcov) hlog

end Erratum4Counterexamples

/-! ### 5. Repaired FNO Metric Entropy Bounds (`prop:fno-covering`, `cor:sigmam-covering`) -/

section RepairedCovering

private lemma coveringNumber_fnoClass_explicit {d din dout : ℕ} (σ : ℝ → ℝ)
    (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0) {𝒦 : Set (SpatialL2 d din)} (h𝒦 : IsCompact 𝒦)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u ∈ 𝒦, ‖u‖ ≤ M)
    {κ dc L : ℕ} (hκ : 1 ≤ κ) (hdc : 1 ≤ dc) (hL : 1 ≤ L)
    (hdin : din ≤ dc) (hdout : dout ≤ dc) {B : ℝ} (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    have : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
    let arch : FNOArch := ⟨d, din, dout, dc, κ, L⟩
    let K : ℝ := fnoParamLipConst arch B M
    let N : ℕ := (Nat.ceil (2 * Real.sqrt 2 * B * K / ε)) ^ (paramDim arch)
    1 ≤ N ∧
      Metric.externalCoveringNumber (Real.toNNReal ε)
        (fnoClass (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 κ dc L B) ≤ (N : ℕ∞) := by
  have _ : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
  set arch : FNOArch := ⟨d, din, dout, dc, κ, L⟩
  set K : ℝ := fnoParamLipConst arch B M
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hdc1 : (1 : ℝ) ≤ dc := by exact_mod_cast hdc
  have hK_ge1 : 1 ≤ K := by
    have hL2 : (3 : ℝ) ≤ (L : ℝ) + 2 := by linarith [show (1 : ℝ) ≤ L by exact_mod_cast hL]
    have hpow : (1 : ℝ) ≤ (2 * (dc : ℝ) * B) ^ (L + 2) := one_le_pow₀ (by nlinarith)
    have hkap : (1 : ℝ) ≤ M + (2 * (κ : ℝ)) ^ ((d : ℝ) / 2) := by
      linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 2 * κ) (by positivity : (0 : ℝ) ≤ d / 2)]
    rw [show K = fnoParamLipConst arch B M from rfl, fnoParamLipConst_def]
    nlinarith [mul_le_mul hL2 hpow zero_le_one (by positivity)]
  have hK_pos : 0 < K := by linarith
  have hB_pos : 0 < B := by linarith
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  set δ : ℝ≥0 := Real.toNNReal (ε / (2 * Real.sqrt 2 * K))
  have hδ_pos : 0 < δ := Real.toNNReal_pos.mpr (div_pos hε (by positivity))
  set m1 : ℕ := Nat.ceil (2 * Real.sqrt 2 * B * K / ε)
  have hm1_pos : 1 ≤ m1 := Nat.ceil_pos.mpr (by positivity)
  have hm1_eq : Nat.ceil (B / (δ : ℝ)) = m1 := by
    rw [Real.coe_toNNReal _ (div_pos hε (by positivity)).le, div_div_eq_mul_div]
    congr 1; ring
  refine ⟨Nat.one_le_pow _ _ hm1_pos, ?_⟩
  have himg : fnoClass (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 κ dc L B =
      evalFNOContinuousMap (arch := arch) hdc hdin hdout σ hσ 𝒦 ''
        Metric.closedBall (0 : FNOParams arch) B := by
    ext Ψ; simp only [mem_fnoClass_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨_, _, _, θ, hθ, hΨ⟩ ↦ ⟨θ, hθ, hΨ.symm⟩,
      fun ⟨θ, hθ, hΨ⟩ ↦ ⟨hdc, hdin, hdout, θ, hθ, hΨ.symm⟩⟩
  have hlip :=
    lipschitzOnWith_evalFNOContinuousMap (arch := arch) hdc hdin hdout σ hσ hσ0 hB hM0 hM
  have hcov_ball : Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt 2) * δ)
      (Metric.closedBall (0 : FNOParams arch) B) ≤ ((m1 ^ paramDim arch : ℕ) : ℕ∞) := by
    simpa [hm1_eq, Nat.cast_pow] using
      externalCoveringNumber_closedBall_fnoParams_le arch hB_pos hδ_pos
  have hlt_top : Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt 2) * δ)
      (Metric.closedBall (0 : FNOParams arch) B) < ⊤ :=
    hcov_ball.trans_lt (WithTop.coe_lt_top _)
  obtain ⟨C, hC_cov, hC_fin⟩ : ∃ C : Set (FNOParams arch),
      Metric.IsCover (Real.toNNReal (Real.sqrt 2) * δ)
        (Metric.closedBall (0 : FNOParams arch) B) C ∧ C.Finite := by
    have hne := hlt_top.ne
    simp only [Metric.externalCoveringNumber, ne_eq, iInf_eq_top, Set.encard_eq_top_iff,
      not_forall, not_infinite] at hne
    obtain ⟨C, hC1, hC2⟩ := hne
    exact ⟨C, hC1, hC2⟩
  let _hne_sub : Nonempty {C : Set (FNOParams arch) //
      Metric.IsCover (Real.toNNReal (Real.sqrt 2) * δ)
        (Metric.closedBall (0 : FNOParams arch) B) C} := ⟨⟨C, hC_cov⟩⟩
  obtain ⟨Cmin, hCmin⟩ := ENat.exists_eq_iInf
    (fun S : {S : Set (FNOParams arch) // Metric.IsCover (Real.toNNReal (Real.sqrt 2) * δ)
      (Metric.closedBall (0 : FNOParams arch) B) S} ↦ (S : Set (FNOParams arch)).encard)
  have hCmin_enc : Cmin.1.encard ≤ ((m1 ^ paramDim arch : ℕ) : ℕ∞) := by
    have h_eq : Cmin.1.encard = Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt 2) * δ)
        (Metric.closedBall (0 : FNOParams arch) B) := by
      rw [hCmin]; simp_rw [Metric.externalCoveringNumber, iInf_subtype]
    exact h_eq ▸ hcov_ball
  let F := evalFNOContinuousMap (arch := arch) hdc hdin hdout σ hσ 𝒦
  classical
  let pick : FNOParams arch → FNOParams arch := fun c ↦
    if h : ∃ θ ∈ Metric.closedBall (0 : FNOParams arch) B,
        edist θ c ≤ (Real.toNNReal (Real.sqrt 2) * δ : ℝ≥0∞)
    then h.choose else 0
  have hpick_mem : ∀ c, pick c ∈ Metric.closedBall (0 : FNOParams arch) B := fun c ↦ by
    dsimp [pick]
    split_ifs with h
    · exact h.choose_spec.1
    · simp [hB_pos.le]
  have hcov_img : Metric.IsCover (Real.toNNReal ε) (F '' Metric.closedBall (0 : FNOParams arch) B)
      ((F ∘ pick) '' Cmin.1) := by
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨c, hc_mem, hθc⟩ := Cmin.2 hθ
    have hθc' : edist θ c ≤ ((Real.toNNReal (Real.sqrt 2) : ℝ≥0∞) * (δ : ℝ≥0∞)) := by
      simpa using hθc
    have hex : ∃ θ' ∈ Metric.closedBall (0 : FNOParams arch) B,
        edist θ' c ≤ ((Real.toNNReal (Real.sqrt 2) : ℝ≥0∞) * (δ : ℝ≥0∞)) := ⟨θ, hθ, hθc'⟩
    refine ⟨F (pick c), ⟨c, hc_mem, rfl⟩, ?_⟩
    have hpick_ed : edist (pick c) c ≤ ((Real.toNNReal (Real.sqrt 2) : ℝ≥0∞) * (δ : ℝ≥0∞)) := by
      dsimp [pick]
      split_ifs
      exact hex.choose_spec.2
    have hθ_pick_ed : edist θ (pick c) ≤
        2 * ((Real.toNNReal (Real.sqrt 2) : ℝ≥0∞) * (δ : ℝ≥0∞)) := by
      calc edist θ (pick c) ≤ edist θ c + edist c (pick c) := edist_triangle _ _ _
        _ = edist θ c + edist (pick c) c := by rw [edist_comm c (pick c)]
        _ ≤ ((Real.toNNReal (Real.sqrt 2) : ℝ≥0∞) * (δ : ℝ≥0∞)) +
              ((Real.toNNReal (Real.sqrt 2) : ℝ≥0∞) * (δ : ℝ≥0∞)) := add_le_add hθc' hpick_ed
        _ = 2 * ((Real.toNNReal (Real.sqrt 2) : ℝ≥0∞) * (δ : ℝ≥0∞)) := by ring
    change edist (F θ) (F (pick c)) ≤ (Real.toNNReal ε : ℝ≥0∞)
    have h_mul_eq : (Real.toNNReal K : ℝ≥0∞) *
        (2 * ((Real.toNNReal (Real.sqrt 2) : ℝ≥0∞) * (δ : ℝ≥0∞))) =
        (Real.toNNReal ε : ℝ≥0∞) := by
      have hreal : K * (2 * (Real.sqrt 2 * (ε / (2 * Real.sqrt 2 * K)))) = ε := by
        field_simp [hK_pos.ne', hs2_pos.ne']
      have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := by norm_num
      rw [h2, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
      congr 1
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal K hK_pos.le,
        Real.coe_toNNReal (Real.sqrt 2) hs2_pos.le, Real.coe_toNNReal ε hε.le,
        δ, Real.coe_toNNReal (ε / (2 * Real.sqrt 2 * K)) (div_pos hε (by positivity)).le]
      exact hreal
    calc edist (F θ) (F (pick c)) ≤ (Real.toNNReal K : ℝ≥0∞) * edist θ (pick c) :=
          hlip hθ (hpick_mem c)
      _ ≤ (Real.toNNReal K : ℝ≥0∞) *
            (2 * ((Real.toNNReal (Real.sqrt 2) : ℝ≥0∞) * (δ : ℝ≥0∞))) := by gcongr
      _ = (Real.toNNReal ε : ℝ≥0∞) := h_mul_eq
  rw [himg]
  exact hcov_img.externalCoveringNumber_le_encard.trans
    ((Set.encard_image_le _ _).trans hCmin_enc)

/-- For $1 \le \kappa, 1 \le d_c, 1 \le L$, $d_{\mathrm{in}}, d_{\mathrm{out}} \le d_c$, $B \ge 1$,
compact nonempty $\mathcal{K} \subset L^2((0,1)^d; \mathbb{R}^{d_{\mathrm{in}}})$, and
$\varepsilon > 0$, there exists $C = C(d, \mathcal{K}) > 0$ depending only on $(d, \mathcal{K})$
such that $\log \mathcal{N}^{\mathrm{ext}}(\mathrm{FNO}_{\kappa, d_c, L, B}, \varepsilon) \le
C \kappa^d L^2 d_c^2 \log(e + B L d_c \kappa \max(1, \varepsilon^{-1}))$. -/
theorem prop_fno_covering {d din dout : ℕ} (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {𝒦 : Set (SpatialL2 d din)} (h𝒦 : IsCompact 𝒦) (_ : 𝒦.Nonempty) :
    have : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
    ∃ C : ℝ, 0 < C ∧ ∀ {κ dc L : ℕ}, 1 ≤ κ → 1 ≤ dc → 1 ≤ L →
      din ≤ dc → dout ≤ dc → ∀ {B ε : ℝ}, 1 ≤ B → 0 < ε →
      ∃ N : ℕ, 1 ≤ N ∧
        Metric.externalCoveringNumber (Real.toNNReal ε)
          (fnoClass (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 κ dc L B) ≤ (N : ℕ∞) ∧
        Real.log (N : ℝ) ≤
          C * (κ : ℝ) ^ d * (L : ℝ) ^ 2 * (dc : ℝ) ^ 2 *
            Real.log (Real.exp 1 + B * (L : ℝ) * (dc : ℝ) * (κ : ℝ) * max 1 ε⁻¹) := by
  have _ : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
  obtain ⟨M, hM0, hM⟩ := exists_sup_norm_on_compact h𝒦
  refine ⟨5 * (2 ^ d : ℝ) * (4 * (d : ℝ) + M + 20), by positivity, ?_⟩
  intro κ dc L hκ hdc hL hdin hdout B ε hB hε
  set arch : FNOArch := ⟨d, din, dout, dc, κ, L⟩
  obtain ⟨hN1, hcov⟩ :=
    coveringNumber_fnoClass_explicit σ hσ hσ0 h𝒦 hM0 hM hκ hdc hL hdin hdout hB hε
  set K : ℝ := fnoParamLipConst arch B M
  set m1 : ℕ := Nat.ceil (2 * Real.sqrt 2 * B * K / ε)
  refine ⟨m1 ^ paramDim arch, hN1, hcov, ?_⟩
  have hK_pos : 0 < K := by
    have : 0 < M + (2 * (κ : ℝ)) ^ ((d : ℝ) / 2) := by
      linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * (κ : ℝ)) ((d : ℝ) / 2)]
    rw [show K = fnoParamLipConst arch B M from rfl, fnoParamLipConst_def]; positivity
  have hm1_pos : 1 ≤ m1 := Nat.ceil_pos.mpr (by positivity)
  rw [Nat.cast_pow, Real.log_pow]
  have hdim_le :
      (paramDim arch : ℝ) ≤ 5 * (2 ^ d : ℝ) * (κ : ℝ) ^ d * (L : ℝ) * (dc : ℝ) ^ 2 := by
    have hp' : (paramDim arch : ℝ) ≤ 5 * (2 * (κ : ℝ)) ^ d * (L : ℝ) * (dc : ℝ) ^ 2 := by
      exact_mod_cast paramDim_le arch hκ hL hdc hdin hdout
    rw [mul_pow] at hp'; linarith
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hdc1 : (1 : ℝ) ≤ dc := by exact_mod_cast hdc
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set R : ℝ := B * (L : ℝ) * (dc : ℝ) * (κ : ℝ)
  set A : ℝ := Real.exp 1 + R * max 1 ε⁻¹
  have hBL_ge1 : 1 ≤ B * (L : ℝ) := one_le_mul_of_one_le_of_one_le hB hL1
  have hBLdc_ge1 : 1 ≤ B * (L : ℝ) * (dc : ℝ) := one_le_mul_of_one_le_of_one_le hBL_ge1 hdc1
  have hR_ge1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hBLdc_ge1 hκ1
  have hA_gt_e : Real.exp 1 < A := by
    have : 0 < R * max 1 ε⁻¹ := mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    linarith
  have hA_ge_R : R ≤ A :=
    by linarith [Real.exp_pos 1, le_mul_of_one_le_right (by linarith : 0 ≤ R) (le_max_left 1 ε⁻¹)]
  have hA_ge_inv : ε⁻¹ ≤ A := by
    have h2 : ε⁻¹ ≤ R * max 1 ε⁻¹ := by
      simpa using mul_le_mul hR_ge1 (le_max_right 1 ε⁻¹) (by positivity) (by linarith)
    linarith [Real.exp_pos 1]
  have hA_ge2 : 2 ≤ A := (Real.exp_one_gt_two.trans hA_gt_e).le
  have hlogA_ge1 : 1 ≤ Real.log A :=
    (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hA_gt_e.le
  have hlog2_le : Real.log 2 ≤ Real.log A := Real.log_le_log zero_lt_two hA_ge2
  have hs2_le2 : 2 * Real.sqrt 2 ≤ 4 := by
    have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hslope : Real.log (m1 : ℝ) ≤ (4 * (d : ℝ) + M + 20) * (L : ℝ) * Real.log A := by
    have hκR : (κ : ℝ) ≤ R :=
      by simpa [R] using mul_le_mul_of_nonneg_right hBLdc_ge1 (by positivity : (0 : ℝ) ≤ κ)
    have hpow_κ : (2 * (κ : ℝ)) ^ ((d : ℝ) / 2) ≤ (2 * A) ^ d := by
      have hre : (2 * (κ : ℝ)) ^ ((d : ℝ) / 2) ≤ (2 * (κ : ℝ)) ^ (d : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [show (0 : ℝ) ≤ d by positivity])
      rw [Real.rpow_natCast] at hre
      exact hre.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)
    have hMκ : M + (2 * (κ : ℝ)) ^ ((d : ℝ) / 2) ≤ (M + 2) * (2 * A) ^ d := by
      have h1 : (1 : ℝ) ≤ (2 * A) ^ d := one_le_pow₀ (by linarith)
      calc M + (2 * (κ : ℝ)) ^ ((d : ℝ) / 2) ≤ M + (2 * A) ^ d := by linarith
        _ ≤ M * (2 * A) ^ d + 2 * (2 * A) ^ d := by
            gcongr
            · exact le_mul_of_one_le_right hM0 h1
            · linarith
        _ = (M + 2) * (2 * A) ^ d := by ring
    have h2dcB : 2 * (dc : ℝ) * B ≤ 2 * A := by
      have hdbR : (dc : ℝ) * B ≤ R := by
        simpa [R, mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left
          (one_le_mul_of_one_le_of_one_le hL1 hκ1) (by positivity : (0 : ℝ) ≤ (dc : ℝ) * B)
      linarith
    have hB_le : B ≤ 2 * A := by
      have hLdcK := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1 hdc1) hκ1
      have hBR : B ≤ R :=
        by simpa [R, mul_assoc] using mul_le_mul_of_nonneg_left hLdcK (by positivity)
      linarith
    have hL2_le : (L : ℝ) + 2 ≤ 3 * A := by
      have hBdcK := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hdc1) hκ1
      have hLR : (L : ℝ) ≤ R := by
        simpa [R, mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left hBdcK (by positivity : (0 : ℝ) ≤ L)
      linarith
    have hm1_le : (m1 : ℝ) ≤ 2 * Real.sqrt 2 * B * K / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hBK_eps : 2 * Real.sqrt 2 * B * K / ε ≤
        3 * (M + 2) * 2 ^ (d + L + 5) * A ^ (d + L + 5) := by
      have hK_le : K ≤ 3 * A * (2 * A) ^ (L + 2) * ((M + 2) * (2 * A) ^ d) := by
        have hpow_L2 := pow_le_pow_left₀ (by positivity) h2dcB (L + 2)
        rw [show K = fnoParamLipConst arch B M from rfl, fnoParamLipConst_def]; gcongr
      calc 2 * Real.sqrt 2 * B * K / ε = (2 * Real.sqrt 2) * (B * K * ε⁻¹) := by ring
        _ ≤ 4 * ((2 * A) * (3 * A * (2 * A) ^ (L + 2) * ((M + 2) * (2 * A) ^ d)) * A) :=
            mul_le_mul hs2_le2
              (mul_le_mul (mul_le_mul hB_le hK_le hK_pos.le (by positivity))
                hA_ge_inv (by positivity) (by positivity))
              (by positivity) (by norm_num)
        _ = 3 * (M + 2) * 2 ^ (d + L + 5) * A ^ (d + L + 5) := by
            rw [mul_pow, mul_pow, show d + L + 5 = 2 + 1 + (L + 2) + d by ring]
            simp only [pow_add, pow_one]; ring
    have hm1_prod : (m1 : ℝ) ≤ (4 * (M + 2)) * 2 ^ (d + L + 5) * A ^ (d + L + 5) := by
      have hp2 : (1 : ℝ) ≤ 2 ^ (d + L + 5) := one_le_pow₀ (by norm_num)
      have hpA : (1 : ℝ) ≤ A ^ (d + L + 5) := one_le_pow₀ (by linarith)
      have h1_le : 1 ≤ (M + 2) * 2 ^ (d + L + 5) * A ^ (d + L + 5) :=
        by nlinarith [mul_le_mul (by linarith : (1 : ℝ) ≤ M + 2) hp2 zero_le_one (by positivity)]
      linarith
    have hlog_m1 : Real.log (m1 : ℝ) ≤
        Real.log (4 * (M + 2)) + ((d : ℝ) + (L : ℝ) + 5) * Real.log 2 +
          ((d : ℝ) + (L : ℝ) + 5) * Real.log A := by
      have hm1_posR : (0 : ℝ) < (m1 : ℝ) := by exact_mod_cast hm1_pos
      have h4M_pos : 0 < 4 * (M + 2) := by linarith
      have hpow2_pos : (0 : ℝ) < 2 ^ (d + L + 5) := by positivity
      have hpowA_pos : (0 : ℝ) < A ^ (d + L + 5) := by positivity
      calc Real.log (m1 : ℝ)
          ≤ Real.log ((4 * (M + 2)) * 2 ^ (d + L + 5) * A ^ (d + L + 5)) :=
            Real.log_le_log hm1_posR hm1_prod
        _ = Real.log (4 * (M + 2)) + ((d : ℝ) + (L : ℝ) + 5) * Real.log 2 +
              ((d : ℝ) + (L : ℝ) + 5) * Real.log A := by
            rw [Real.log_mul (mul_pos h4M_pos hpow2_pos).ne' hpowA_pos.ne',
              Real.log_mul h4M_pos.ne' hpow2_pos.ne', Real.log_pow, Real.log_pow]
            push_cast; ring
    have hlog4M : Real.log (4 * (M + 2)) ≤ M + 8 := by
      have h2 : Real.log 4 ≤ 4 := Real.log_le_self (by norm_num)
      have h3 : Real.log (M + 2) ≤ M + 1 :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by ring_nf; linarith)
      rw [Real.log_mul (by norm_num) (by linarith)]; linarith
    have hd_pos : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hlog2_mul := mul_le_mul_of_nonneg_left hlog2_le (by positivity : 0 ≤ (d : ℝ) + L + 5)
    have hM8_mul : M + 8 ≤ (M + 8) * Real.log A := le_mul_of_one_le_right (by linarith) hlogA_ge1
    have hlin : 2 * (d : ℝ) + 2 * (L : ℝ) + M + 18 ≤ (4 * (d : ℝ) + M + 20) * (L : ℝ) := by
      have hM_L := le_mul_of_one_le_right hM0 hL1
      have hd_L := le_mul_of_one_le_right hd_pos hL1
      nlinarith
    calc Real.log (m1 : ℝ)
        ≤ (M + 8) * Real.log A + ((d : ℝ) + (L : ℝ) + 5) * Real.log A +
            ((d : ℝ) + (L : ℝ) + 5) * Real.log A := by linarith
      _ = (2 * (d : ℝ) + 2 * (L : ℝ) + M + 18) * Real.log A := by ring
      _ ≤ (4 * (d : ℝ) + M + 20) * (L : ℝ) * Real.log A :=
          mul_le_mul_of_nonneg_right hlin (by linarith)
  calc (paramDim arch : ℝ) * Real.log (m1 : ℝ)
      ≤ (5 * (2 ^ d : ℝ) * (κ : ℝ) ^ d * (L : ℝ) * (dc : ℝ) ^ 2) *
          ((4 * (d : ℝ) + M + 20) * (L : ℝ) * Real.log A) :=
        mul_le_mul hdim_le hslope (Real.log_nonneg (by exact_mod_cast hm1_pos)) (by positivity)
    _ = 5 * (2 ^ d : ℝ) * (4 * (d : ℝ) + M + 20) *
          (κ : ℝ) ^ d * (L : ℝ) ^ 2 * (dc : ℝ) ^ 2 * Real.log A := by ring

private lemma externalCoveringNumber_iUnion_le {X ι : Type*} [PseudoEMetricSpace X] [Fintype ι]
    (s : ι → Set X) (ε : ℝ≥0) :
    Metric.externalCoveringNumber ε (⋃ i, s i) ≤
      ∑ i : ι, Metric.externalCoveringNumber ε (s i) := by
  by_cases htop : ∃ i, Metric.externalCoveringNumber ε (s i) = ⊤
  · obtain ⟨i, hi⟩ := htop
    have hsum : (∑ i : ι, Metric.externalCoveringNumber ε (s i)) = ⊤ :=
      WithTop.sum_eq_top.mpr ⟨i, Finset.mem_univ i, hi⟩
    rw [hsum]; exact le_top
  · push Not at htop
    have hex : ∀ i : ι, ∃ C : Set X, C.Finite ∧ Metric.IsCover ε (s i) C ∧
        C.encard = Metric.externalCoveringNumber ε (s i) := fun i ↦ by
      have hne : Metric.externalCoveringNumber ε (s i) ≠ ⊤ := htop i
      simp only [Metric.externalCoveringNumber, ne_eq, iInf_eq_top, Set.encard_eq_top_iff,
        not_forall, not_infinite] at hne
      obtain ⟨C', hC'_cov, hC'_fin⟩ := hne
      have : Nonempty { C : Set X // Metric.IsCover ε (s i) C } := ⟨C', hC'_cov⟩
      obtain ⟨C, hC⟩ := ENat.exists_eq_iInf
        (fun C : { C : Set X // Metric.IsCover ε (s i) C } ↦ (C : Set X).encard)
      refine ⟨C, Set.encard_lt_top_iff.mp ?_, C.2, ?_⟩
      · simp only [hC, iInf_lt_top, Set.encard_lt_top_iff, Subtype.exists, exists_prop]
        exact ⟨C', hC'_cov, hC'_fin⟩
      · rw [hC]; simp_rw [iInf_subtype]; rfl
    choose C _ hC_cov hC_card using hex
    have hcov_union : Metric.IsCover ε (⋃ i, s i) (⋃ i, C i) := fun x hx ↦ by
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      obtain ⟨c, hci, hdc⟩ := hC_cov i hxi; exact ⟨c, Set.mem_iUnion.mpr ⟨i, hci⟩, hdc⟩
    calc Metric.externalCoveringNumber ε (⋃ i, s i)
        ≤ (⋃ i, C i).encard := hcov_union.externalCoveringNumber_le_encard
      _ ≤ ∑ i : ι, (C i).encard := Set.encard_iUnion_le_of_fintype C
      _ = ∑ i : ι, Metric.externalCoveringNumber ε (s i) := by simp [hC_card]

/-- For $d \ge 1$, $m \ge 1$, compact nonempty
$\mathcal{K} \subset L^2((0,1)^d; \mathbb{R}^{d_{\mathrm{in}}})$, and $\varepsilon > 0$, there
exists $C = C(d, \mathcal{K}) > 0$ such that
$\log \mathcal{N}^{\mathrm{ext}}(\Sigma_m, \varepsilon) \le
C m^7 \log(e + m \max(1, \varepsilon^{-1}))$. -/
theorem cor_sigmam_covering {d din dout : ℕ} (hd : 1 ≤ d) (σ : ℝ → ℝ) (hσ : LipschitzWith 1 σ)
    (hσ0 : σ 0 = 0) {𝒦 : Set (SpatialL2 d din)} (h𝒦 : IsCompact 𝒦) (h𝒦_ne : 𝒦.Nonempty) :
    have : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {ε : ℝ}, 0 < ε →
      ∃ N : ℕ, 1 ≤ N ∧
        Metric.externalCoveringNumber (Real.toNNReal ε)
          (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) ≤ (N : ℕ∞) ∧
        Real.log (N : ℝ) ≤
          C * (m : ℝ) ^ 7 * Real.log (Real.exp 1 + (m : ℝ) * max 1 ε⁻¹) := by
  have _ : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
  obtain ⟨C0, hC0_pos, hprop⟩ := prop_fno_covering (dout := dout) σ hσ hσ0 h𝒦 h𝒦_ne
  refine ⟨5 * C0 + 3, by positivity, ?_⟩
  intro m hm ε hε
  have _ : Finite (SigmaArchIdx d din dout m) := finite_sigmaArchIdx hd din dout m
  let _fintype_idx : Fintype (SigmaArchIdx d din dout m) :=
    Fintype.ofFinite (SigmaArchIdx d din dout m)
  have hunion : fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m =
      ⋃ a : SigmaArchIdx d din dout m, fnoClass σ hσ hσ0 𝒦 a.κ a.dc a.L (Real.exp (m : ℝ)) := by
    ext Ψ; constructor
    · rintro ⟨κ, dc, L, hκ, hκp, hdc_le, hL, hL_le, hdc, hdin, hdout, θ, hθ, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨κ, dc, L, hκ, hκp, hdc, hdin, hdout, hdc_le, hL, hL_le⟩,
        ⟨hdc, hdin, hdout, θ, hθ, rfl⟩⟩
    · rintro hΨ; rcases Set.mem_iUnion.mp hΨ with ⟨a, ha⟩
      exact ⟨a.κ, a.dc, a.L, a.hκ_pos, a.hκ_pow, a.hdc_le, a.hL_pos, a.hL_le, ha⟩
  have hB_ge1 : 1 ≤ Real.exp (m : ℝ) := Real.one_le_exp (Nat.cast_nonneg m)
  have hex : ∀ a : SigmaArchIdx d din dout m, ∃ Na : ℕ, 1 ≤ Na ∧
      Metric.externalCoveringNumber (Real.toNNReal ε)
        (fnoClass (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 a.κ a.dc a.L
          (Real.exp (m : ℝ))) ≤ (Na : ℕ∞) ∧
      Real.log (Na : ℝ) ≤
        C0 * (a.κ : ℝ) ^ d * (a.L : ℝ) ^ 2 * (a.dc : ℝ) ^ 2 *
          Real.log (Real.exp 1 + Real.exp (m : ℝ) * (a.L : ℝ) * (a.dc : ℝ) * (a.κ : ℝ) *
            max 1 ε⁻¹) := fun a ↦ hprop a.hκ_pos a.hdc_pos a.hL_pos a.hdin a.hdout hB_ge1 hε
  choose Na hNa_pos hNa_cov hNa_log using hex
  set Nmax : ℕ := Finset.univ.sup Na
  have hcard_idx : Fintype.card (SigmaArchIdx d din dout m) ≤ m ^ 3 := by
    let inj : SigmaArchIdx d din dout m → Fin m × Fin m × Fin m := fun a ↦
      (⟨a.κ - 1, by have := kappa_le_of_pow_le hd a.hκ_pow; have := a.hκ_pos; omega⟩,
       ⟨a.dc - 1, by have := a.hdc_le; have := a.hdc_pos; omega⟩,
       ⟨a.L - 1, by have := a.hL_le; have := a.hL_pos; omega⟩)
    have hinj : Function.Injective inj := by
      rintro ⟨κ₁, dc₁, L₁, _, _, _, _, _, _, _, _⟩
        ⟨κ₂, dc₂, L₂, _, _, _, _, _, _, _, _⟩ h
      simp only [inj, Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ : κ₁ = κ₂ ∧ dc₁ = dc₂ ∧ L₁ = L₂ := ⟨by omega, by omega, by omega⟩
      rfl
    exact (Fintype.card_le_of_injective inj hinj).trans_eq (by simp [Fintype.card_prod]; ring)
  set Ntot : ℕ := m ^ 3 * max 1 Nmax
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hNtot_pos : 1 ≤ Ntot := Nat.mul_pos (Nat.pow_pos hm) (le_max_left 1 Nmax)
  have hcov_tot : Metric.externalCoveringNumber (Real.toNNReal ε)
      (fnoSigma (d := d) (din := din) (dout := dout) σ hσ hσ0 𝒦 m) ≤ (Ntot : ℕ∞) := by
    rw [hunion]
    calc Metric.externalCoveringNumber (Real.toNNReal ε)
          (⋃ a : SigmaArchIdx d din dout m,
            fnoClass σ hσ hσ0 𝒦 a.κ a.dc a.L (Real.exp (m : ℝ)))
        ≤ ∑ a : SigmaArchIdx d din dout m,
            Metric.externalCoveringNumber (Real.toNNReal ε)
              (fnoClass σ hσ hσ0 𝒦 a.κ a.dc a.L (Real.exp (m : ℝ))) :=
          externalCoveringNumber_iUnion_le _ _
      _ ≤ ∑ a : SigmaArchIdx d din dout m, (Na a : ℕ∞) := Finset.sum_le_sum fun a _ ↦ hNa_cov a
      _ ≤ ∑ _a : SigmaArchIdx d din dout m, ((max 1 Nmax : ℕ) : ℕ∞) :=
          Finset.sum_le_sum fun a _ ↦ Nat.cast_le.mpr
            ((Finset.le_sup (Finset.mem_univ a)).trans (le_max_right 1 Nmax))
      _ = (Fintype.card (SigmaArchIdx d din dout m) * max 1 Nmax : ℕ) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ (Ntot : ℕ∞) := Nat.cast_le.mpr (Nat.mul_le_mul_right _ hcard_idx)
  refine ⟨Ntot, hNtot_pos, hcov_tot, ?_⟩
  set U : ℝ := Real.exp 1 + (m : ℝ) * max 1 ε⁻¹
  have hU_gt_e : Real.exp 1 < U := by linarith [show 0 < (m : ℝ) * max 1 ε⁻¹ by positivity]
  have hlogU_ge1 : 1 ≤ Real.log U :=
    (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hU_gt_e.le
  have hm_le_U : (m : ℝ) ≤ U :=
    by linarith [Real.exp_pos 1, le_mul_of_one_le_right (Nat.cast_nonneg m) (le_max_left 1 ε⁻¹)]
  have hlog_m : Real.log (m : ℝ) ≤ (m : ℝ) * Real.log U :=
    (Real.log_le_self (Nat.cast_nonneg m)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg m) hlogU_ge1)
  have hNa_each : ∀ a : SigmaArchIdx d din dout m,
      Real.log (Na a : ℝ) ≤ 5 * C0 * (m : ℝ) ^ 7 * Real.log U := fun a ↦ by
    have hκd : (a.κ : ℝ) ^ d ≤ (m : ℝ) := by exact_mod_cast a.hκ_pow
    have hκm : (a.κ : ℝ) ≤ (m : ℝ) := by exact_mod_cast kappa_le_of_pow_le hd a.hκ_pow
    have hdc_m : (a.dc : ℝ) ≤ (m : ℝ) := by exact_mod_cast a.hdc_le
    have hL_m : (a.L : ℝ) ≤ (m : ℝ) := by exact_mod_cast a.hL_le
    have hpref : C0 * (a.κ : ℝ) ^ d * (a.L : ℝ) ^ 2 * (a.dc : ℝ) ^ 2 ≤ C0 * (m : ℝ) ^ 5 :=
      (by gcongr : C0 * (a.κ : ℝ) ^ d * (a.L : ℝ) ^ 2 * (a.dc : ℝ) ^ 2 ≤
        C0 * (m : ℝ) * (m : ℝ) ^ 2 * (m : ℝ) ^ 2).trans_eq (by ring)
    have harg : Real.exp 1 + Real.exp (m : ℝ) * (a.L : ℝ) * (a.dc : ℝ) * (a.κ : ℝ) * max 1 ε⁻¹ ≤
        Real.exp (m : ℝ) * U ^ 4 := by
      have hm_U : (a.L : ℝ) * (a.dc : ℝ) * (a.κ : ℝ) * max 1 ε⁻¹ ≤ U ^ 3 := by
        have h1 : (a.L : ℝ) ≤ U := hL_m.trans hm_le_U
        have h2 : (a.dc : ℝ) ≤ U := hdc_m.trans hm_le_U
        have h3 : (a.κ : ℝ) * max 1 ε⁻¹ ≤ U := by
          have : (a.κ : ℝ) * max 1 ε⁻¹ ≤ (m : ℝ) * max 1 ε⁻¹ :=
            mul_le_mul_of_nonneg_right hκm (le_trans zero_le_one (le_max_left 1 _))
          linarith [Real.exp_pos 1]
        have hmul : (a.L : ℝ) * (a.dc : ℝ) * ((a.κ : ℝ) * max 1 ε⁻¹) ≤ U * U * U := by gcongr
        linarith [show U * U * U = U ^ 3 by ring,
          show (a.L : ℝ) * (a.dc : ℝ) * ((a.κ : ℝ) * max 1 ε⁻¹) =
            (a.L : ℝ) * (a.dc : ℝ) * (a.κ : ℝ) * max 1 ε⁻¹ by ring]
      have he_le : Real.exp 1 ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hm1
      have h1U3 : 1 + U ^ 3 ≤ U ^ 4 := by
        have hU3 : 1 ≤ U ^ 3 := one_le_pow₀ (by linarith [Real.exp_one_gt_two])
        rw [show U ^ 4 = U ^ 3 * U by ring]; nlinarith [Real.exp_one_gt_two]
      calc Real.exp 1 + Real.exp (m : ℝ) * (a.L : ℝ) * (a.dc : ℝ) * (a.κ : ℝ) * max 1 ε⁻¹
          ≤ Real.exp (m : ℝ) + Real.exp (m : ℝ) * U ^ 3 := by
            nlinarith [mul_le_mul_of_nonneg_left hm_U (Real.exp_pos (m : ℝ)).le]
        _ = Real.exp (m : ℝ) * (1 + U ^ 3) := by ring
        _ ≤ Real.exp (m : ℝ) * U ^ 4 := mul_le_mul_of_nonneg_left h1U3 (Real.exp_pos _).le
    have hlog_arg :
        Real.log (Real.exp 1 + Real.exp (m : ℝ) * (a.L : ℝ) * (a.dc : ℝ) * (a.κ : ℝ) *
          max 1 ε⁻¹) ≤ 5 * (m : ℝ) * Real.log U := by
      have hpos : 0 < Real.exp 1 +
          Real.exp (m : ℝ) * (a.L : ℝ) * (a.dc : ℝ) * (a.κ : ℝ) * max 1 ε⁻¹ := by positivity
      have hne4 : U ^ 4 ≠ 0 := pow_ne_zero 4 (by linarith [Real.exp_one_gt_two])
      calc Real.log (Real.exp 1 +
            Real.exp (m : ℝ) * (a.L : ℝ) * (a.dc : ℝ) * (a.κ : ℝ) * max 1 ε⁻¹)
          ≤ Real.log (Real.exp (m : ℝ) * U ^ 4) := Real.log_le_log hpos harg
        _ = (m : ℝ) + 4 * Real.log U := by
            rw [Real.log_mul (Real.exp_pos _).ne' hne4, Real.log_exp, Real.log_pow]; push_cast; ring
        _ ≤ (m : ℝ) * Real.log U + 4 * (m : ℝ) * Real.log U := by
            nlinarith [le_mul_of_one_le_right (Nat.cast_nonneg m) hlogU_ge1,
              show 0 ≤ Real.log U by linarith]
        _ = 5 * (m : ℝ) * Real.log U := by ring
    calc Real.log (Na a : ℝ)
        ≤ (C0 * (a.κ : ℝ) ^ d * (a.L : ℝ) ^ 2 * (a.dc : ℝ) ^ 2) *
            Real.log (Real.exp 1 + Real.exp (m : ℝ) * (a.L : ℝ) * (a.dc : ℝ) * (a.κ : ℝ) *
              max 1 ε⁻¹) := hNa_log a
      _ ≤ (C0 * (m : ℝ) ^ 5) * (5 * (m : ℝ) * Real.log U) := by
          gcongr; exact Real.log_nonneg (by
            linarith [show (1 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_two],
              show 0 ≤ Real.exp (m : ℝ) * (a.L : ℝ) * (a.dc : ℝ) * (a.κ : ℝ) *
                max 1 ε⁻¹ by positivity])
      _ = 5 * C0 * (m : ℝ) ^ 6 * Real.log U := by ring
      _ ≤ 5 * C0 * (m : ℝ) ^ 7 * Real.log U := by
          have hm6 : (m : ℝ) ^ 6 ≤ (m : ℝ) ^ 7 :=
            (pow_succ (m : ℝ) 6).symm ▸ le_mul_of_one_le_right (by positivity) hm1
          have hlogU_nonneg : 0 ≤ Real.log U := by linarith
          gcongr
  have hmax_le : Real.log ((max 1 Nmax : ℕ) : ℝ) ≤ 5 * C0 * (m : ℝ) ^ 7 * Real.log U := by
    by_cases hne : (Finset.univ : Finset (SigmaArchIdx d din dout m)).Nonempty
    · obtain ⟨a0, _, ha0⟩ :=
        Finset.exists_mem_eq_sup (Finset.univ : Finset (SigmaArchIdx d din dout m)) hne Na
      have hle : 1 ≤ Nmax := (hNa_pos a0).trans (Finset.le_sup (Finset.mem_univ a0))
      have hlog_eq : Real.log ((max 1 Nmax : ℕ) : ℝ) = Real.log (Na a0 : ℝ) :=
        congrArg (fun n : ℕ ↦ Real.log (n : ℝ)) ((max_eq_right hle).trans ha0)
      exact hlog_eq.le.trans (hNa_each a0)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hN0 : Nmax = 0 := by simp [Nmax, hne]
      simp only [hN0, zero_le, max_eq_left, Nat.cast_one, Real.log_one]
      have hlogU_nonneg : 0 ≤ Real.log U := by linarith
      positivity
  have hm3 : Real.log ((m ^ 3 : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ 7 * Real.log U := by
    rw [Nat.cast_pow, Real.log_pow]
    have hm17 : (m : ℝ) ≤ (m : ℝ) ^ 7 := by
      simpa using (pow_le_pow_right₀ hm1 (by norm_num) : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ 7)
    have hlogU_nonneg : 0 ≤ Real.log U := by linarith
    calc ((3 : ℕ) : ℝ) * Real.log (m : ℝ) ≤ 3 * (m : ℝ) * Real.log U := by push_cast; linarith
      _ ≤ 3 * (m : ℝ) ^ 7 * Real.log U := by gcongr
  have hmax_ne0 : ((max 1 Nmax : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 Nmax))
  calc Real.log (Ntot : ℝ)
      = Real.log ((m ^ 3 : ℕ) : ℝ) + Real.log ((max 1 Nmax : ℕ) : ℝ) := by
        simp only [Ntot, Nat.cast_mul]; exact Real.log_mul (by positivity) hmax_ne0
    _ ≤ 3 * (m : ℝ) ^ 7 * Real.log U + 5 * C0 * (m : ℝ) ^ 7 * Real.log U := add_le_add hm3 hmax_le
    _ = (5 * C0 + 3) * (m : ℝ) ^ 7 * Real.log U := by ring

end RepairedCovering

end Papers.arxiv_2405_15992
end
