module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Mohamed Seif, Michal Yemini,
   Andrea J. Goldsmith, H. Vincent Poor, "Privacy Preserving Semi-Decentralized Mean Estimation
   over Intermittently-Connected Networks", arXiv:2406.03766 (v1),
   https://arxiv.org/abs/2406.03766. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03766.SystemModel
public import Papers.arxiv_2406_03766.LocalPrivacyAndBernstein
public import Papers.arxiv_2406_03766.RelayPrivacy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Field

/-!
# Privacy-Constrained Weight Optimization and Erdős–Rényi Collaboration

This module formalizes Section V and Appendices E–F of `arXiv:2406.03766v1` under standard
Lean axioms:

1. **Privacy cone and Euclidean projection (Algorithm 3 & Appendix E)**: `privacySlope`,
   `privacyCone`, closed-form projection `coneProj`, feasibility (`coneProj_mem`),
   variational characterization (`coneProj_variational`), distance optimality
   (`coneProj_dist_sq_le`), and projected gradient descent (`pgdStep`, `pgdRun`, `pgdRun_mem`).
2. **Erdős–Rényi optimal collaboration (Section V-B & Appendix F)**: closed-form specializations
   of `tivUpperBound`, `tivUpperBoundPaper`, `pivUpperBound`, `biasL1`, and `biasL2`, optimal
   parameters (`erdosRenyiOptAlpha`, `erdosRenyiOptGamma`, `erdosRenyiOptSigma`), and global
   optimality (`erdosRenyiOpt_global_min`).
3. **Asymptotics, baseline divergence, and central privacy scaling (Section V-B & Appendix F)**:
   $\lambda \to \infty$ optimal MSE `erdosRenyiLimitMSE` (and verbatim Equation (18)
   `erdosRenyiLimitMSEPaper`, which omits a factor of $m^{-1}$ in the privacy-variance term),
   non-collaborative baseline `erNonCollabMSE` divergence, verbatim Appendix F central privacy
   expressions `erBernsteinRadiusPaper` / `erRelayIdentityEpsilonPaper` (inheriting Formalization
   Notes 2 and 3), and amended Erdős–Rényi central privacy bounds
   `erRelayIdentityEpsilonRepaired_le` and `erRelayIdentityEpsilonRepaired_asymptotic_le`
   ($\mathcal{O}(1/(m\sqrt{n - m}))$).

## Main declarations

- `Papers.arxiv_2406_03766.privacySlope`
- `Papers.arxiv_2406_03766.privacyCone`
- `Papers.arxiv_2406_03766.coneProj`
- `Papers.arxiv_2406_03766.coneProj_mem`
- `Papers.arxiv_2406_03766.coneProj_variational`
- `Papers.arxiv_2406_03766.coneProj_dist_sq_le`
- `Papers.arxiv_2406_03766.pgdStep`
- `Papers.arxiv_2406_03766.pgdRun`
- `Papers.arxiv_2406_03766.pgdRun_mem`
- `Papers.arxiv_2406_03766.erdosRenyiOptAlpha`
- `Papers.arxiv_2406_03766.erdosRenyiOptGamma`
- `Papers.arxiv_2406_03766.erdosRenyiOptSigma`
- `Papers.arxiv_2406_03766.erdosRenyiOpt_global_min`
- `Papers.arxiv_2406_03766.erdosRenyiLimitMSE`
- `Papers.arxiv_2406_03766.tendsto_erdosRenyiOpt_mse`
- `Papers.arxiv_2406_03766.erNonCollabMSE`
- `Papers.arxiv_2406_03766.erRelayIdentityEpsilonPaper_le`
- `Papers.arxiv_2406_03766.erRelayIdentityEpsilonRepaired`
- `Papers.arxiv_2406_03766.erRelayIdentityEpsilonRepaired_le`
- `Papers.arxiv_2406_03766.erRelayIdentityEpsilonRepaired_asymptotic_le`

## Source correspondence

From `main.tex` (`arXiv:2406.03766v1`):
- Section V, Algorithm 3, Appendix E: `privacySlope`, `privacyCone`, `coneProj`, `pgdStep`,
  `pgdRun`.
- Subsection V-B (Equations (16)–(18)), Appendix F: `erdosRenyiOptAlpha`, `erdosRenyiOptGamma`,
  `erdosRenyiOptSigma`, `erdosRenyiLimitMSE`, `erNonCollabMSE`,
  `erRelayIdentityEpsilonRepaired_le`, `erRelayIdentityEpsilonRepaired_asymptotic_le`.
-/

public section

namespace Papers.arxiv_2406_03766

open Filter Topology
open scoped BigOperators

/-! ### Privacy cone, Euclidean projection, and projected gradient descent -/

/-- Privacy cone slope $\rho_{ij} = \beta_{ij} = \frac{2R}{\underline{\epsilon}_{ij}}
\sqrt{2\log(1.25 / \underline{\delta}_{ij})}$. -/
@[expose] noncomputable def privacySlope (R eps delta : ℝ) : ℝ :=
  (2 * R / eps) * Real.sqrt (2 * Real.log (1.25 / delta))

@[simp]
theorem privacySlope_apply (R eps delta : ℝ) :
    privacySlope R eps delta = (2 * R / eps) * Real.sqrt (2 * Real.log (1.25 / delta)) :=
  rfl

/-- Nonnegativity of `privacySlope` whenever `0 ≤ R` and `0 ≤ eps`. -/
theorem privacySlope_nonneg {R eps : ℝ} (hR : 0 ≤ R) (heps : 0 ≤ eps) (delta : ℝ) :
    0 ≤ privacySlope R eps delta :=
  mul_nonneg (div_nonneg (by linarith) heps) (Real.sqrt_nonneg _)

/-- Peer-to-peer privacy cone $\mathcal{K}(\rho) = \{(\alpha, \sigma) \mid 0 \le \alpha,\;
\rho \alpha \le \sigma\}$. -/
@[expose] def privacyCone (ρ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ ρ * q.1 ≤ q.2}

@[simp]
theorem mem_privacyCone_iff (ρ : ℝ) (q : ℝ × ℝ) :
    q ∈ privacyCone ρ ↔ 0 ≤ q.1 ∧ ρ * q.1 ≤ q.2 :=
  Iff.rfl

/-- The origin `(0, 0)` belongs to `privacyCone ρ`. -/
theorem zero_mem_privacyCone (ρ : ℝ) : (0, 0) ∈ privacyCone ρ := by
  simp

/-- Closed-form Euclidean projection of `q = (α, σ)` onto `privacyCone ρ` across the three
regions of Algorithm 3 and Appendix E. -/
@[expose] noncomputable def coneProj (ρ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  if 0 ≤ q.2 ∧ q.1 < 0 then
    (0, q.2)
  else if q.2 < 0 ∨ q.2 < ρ * q.1 then
    (max ((q.1 + ρ * q.2) / (1 + ρ ^ 2)) 0,
     max (ρ * (q.1 + ρ * q.2) / (1 + ρ ^ 2)) 0)
  else
    q

@[simp]
theorem coneProj_apply (ρ : ℝ) (q : ℝ × ℝ) :
    coneProj ρ q =
      if 0 ≤ q.2 ∧ q.1 < 0 then (0, q.2)
      else if q.2 < 0 ∨ q.2 < ρ * q.1 then
        (max ((q.1 + ρ * q.2) / (1 + ρ ^ 2)) 0,
         max (ρ * (q.1 + ρ * q.2) / (1 + ρ ^ 2)) 0)
      else q :=
  rfl

/-- `coneProj ρ q` lies in `privacyCone ρ` whenever `0 ≤ ρ`. -/
theorem coneProj_mem {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ × ℝ) :
    coneProj ρ q ∈ privacyCone ρ := by
  rw [coneProj_apply, mem_privacyCone_iff]
  split_ifs with h1 h2
  · exact ⟨le_rfl, by simpa using h1.1⟩
  · refine ⟨le_max_right _ _, ?_⟩
    set t := (q.1 + ρ * q.2) / (1 + ρ ^ 2)
    have hrt : ρ * (q.1 + ρ * q.2) / (1 + ρ ^ 2) = ρ * t := by simp only [t]; ring
    rw [hrt]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ ht)]; simp
    · rw [max_eq_left ht.le, max_eq_left (mul_nonneg hρ ht.le)]
  · push Not at h1 h2
    exact ⟨h1 h2.1, h2.2⟩

/-- `coneProj ρ` fixes points already in `privacyCone ρ` when `0 ≤ ρ`. -/
theorem coneProj_of_mem {ρ : ℝ} (hρ : 0 ≤ ρ) {q : ℝ × ℝ} (hq : q ∈ privacyCone ρ) :
    coneProj ρ q = q := by
  rw [mem_privacyCone_iff] at hq
  have hq2 : 0 ≤ q.2 := le_trans (mul_nonneg hρ hq.1) hq.2
  rw [coneProj_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith [hq.1, h.2])),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (by rcases h with h | h <;> linarith [hq.2]))]

/-- Variational inequality $\langle q - \Pi_{\mathcal{K}}(q), z - \Pi_{\mathcal{K}}(q) \rangle
\le 0$ for all $z \in \mathcal{K}(\rho)$. -/
theorem coneProj_variational {ρ : ℝ} (hρ : 0 ≤ ρ) (q z : ℝ × ℝ) (hz : z ∈ privacyCone ρ) :
    (q.1 - (coneProj ρ q).1) * (z.1 - (coneProj ρ q).1) +
      (q.2 - (coneProj ρ q).2) * (z.2 - (coneProj ρ q).2) ≤ 0 := by
  rw [mem_privacyCone_iff] at hz
  rw [coneProj_apply]
  split_ifs with h1 h2
  · simp only [sub_zero, sub_self]
    nlinarith [h1.2, hz.1]
  · have hden : 0 < 1 + ρ ^ 2 := by positivity
    set t := (q.1 + ρ * q.2) / (1 + ρ ^ 2)
    have hrt : ρ * (q.1 + ρ * q.2) / (1 + ρ ^ 2) = ρ * t := by simp only [t]; ring
    rw [hrt]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ ht)]
      simp only [sub_zero]
      have hnum : q.1 + ρ * q.2 ≤ 0 :=
        ((div_nonpos_iff.mp ht).resolve_left (fun h ↦ by linarith)).1
      have hq2 : q.2 ≤ 0 := by
        by_contra hq2pos; push Not at hq2pos
        have hq1 : 0 ≤ q.1 := by
          by_contra hq1neg; push Not at hq1neg; exact h1 ⟨hq2pos.le, hq1neg⟩
        rcases h2 with h2a | h2b
        · linarith
        · have : 0 < ρ * q.1 := lt_trans hq2pos h2b
          nlinarith
      have hid : q.1 * z.1 + q.2 * z.2 = (q.1 + ρ * q.2) * z.1 + q.2 * (z.2 - ρ * z.1) := by ring
      rw [hid]; nlinarith [hz.1, hz.2]
    · rw [max_eq_left ht.le, max_eq_left (mul_nonneg hρ ht.le)]
      have hnum : 0 < q.1 + ρ * q.2 := by
        have := mul_pos ht hden
        have hmul : t * (1 + ρ ^ 2) = q.1 + ρ * q.2 := div_mul_cancel₀ _ hden.ne'
        linarith
      have hdiff : q.2 - ρ * q.1 < 0 := by
        rcases h2 with hq2 | hlt
        · have hq1 : 0 ≤ q.1 := by
            by_contra hq1neg; push Not at hq1neg
            have : q.1 + ρ * q.2 < 0 := by nlinarith
            linarith
          nlinarith
        · linarith
      have horth : q.1 - t = -ρ * (q.2 - ρ * t) := by simp only [t]; field_simp; ring
      have hsign : q.2 - ρ * t < 0 := by
        have heq : q.2 - ρ * t = (q.2 - ρ * q.1) / (1 + ρ ^ 2) := by
          simp only [t]; field_simp; ring
        rw [heq]; exact div_neg_of_neg_of_pos hdiff hden
      have hfac : (q.1 - t) * (z.1 - t) + (q.2 - ρ * t) * (z.2 - ρ * t) =
          (q.2 - ρ * t) * (z.2 - ρ * z.1) := by rw [horth]; ring
      rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg hsign.le (sub_nonneg.mpr hz.2)
  · simp

/-- `coneProj ρ q` minimizes squared Euclidean distance to `q` over `privacyCone ρ`. -/
theorem coneProj_dist_sq_le {ρ : ℝ} (hρ : 0 ≤ ρ) (q z : ℝ × ℝ) (hz : z ∈ privacyCone ρ) :
    (q.1 - (coneProj ρ q).1) ^ 2 + (q.2 - (coneProj ρ q).2) ^ 2 ≤
      (q.1 - z.1) ^ 2 + (q.2 - z.2) ^ 2 := by
  have hvar := coneProj_variational hρ q z hz
  set p := coneProj ρ q
  have hid : (q.1 - z.1) ^ 2 + (q.2 - z.2) ^ 2 =
      ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) + ((p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2) -
        2 * ((q.1 - p.1) * (z.1 - p.1) + (q.2 - p.2) * (z.2 - p.2)) := by ring
  nlinarith [sq_nonneg (p.1 - z.1), sq_nonneg (p.2 - z.2)]

/-- Uniqueness of the Euclidean projection onto `privacyCone ρ`. -/
theorem coneProj_eq_of_dist_sq_le {ρ : ℝ} (hρ : 0 ≤ ρ) {q z : ℝ × ℝ}
    (hz : z ∈ privacyCone ρ)
    (hdist : (q.1 - z.1) ^ 2 + (q.2 - z.2) ^ 2 ≤
      (q.1 - (coneProj ρ q).1) ^ 2 + (q.2 - (coneProj ρ q).2) ^ 2) :
    z = coneProj ρ q := by
  have hvar := coneProj_variational hρ q z hz
  set p := coneProj ρ q
  have hid : (q.1 - z.1) ^ 2 + (q.2 - z.2) ^ 2 =
      ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) + ((p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2) -
        2 * ((q.1 - p.1) * (z.1 - p.1) + (q.2 - p.2) * (z.2 - p.2)) := by ring
  have hsq1 : (p.1 - z.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - z.1), sq_nonneg (p.2 - z.2)]
  have hsq2 : (p.2 - z.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - z.1), sq_nonneg (p.2 - z.2)]
  ext
  · linarith [sq_eq_zero_iff.mp hsq1]
  · linarith [sq_eq_zero_iff.mp hsq2]

/-- Partial derivative $\frac{\partial \mathcal{E}}{\partial \alpha_{ij}}$ of the
$\ell_2$-regularized MSE objective with respect to $\alpha_{ij}$. -/
@[expose] noncomputable def objGradAlpha {n : ℕ} (R lam : ℝ) (p : Fin n → ℝ)
    (P E : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  (R ^ 2 / (n : ℝ) ^ 2) *
    (2 * p j * P i j * (1 - P i j) * A i j +
     2 * p j * (1 - p j) * P i j * ∑ l : Fin n, P l j * A l j +
     p i * p j * ((E i j - P i j * P j i) + (E j i - P j i * P i j)) * A j i +
     2 * (∑ k : Fin n, (expectedNodeWeight p P A k - 1)) * p j * P i j) +
  2 * lam * (expectedNodeWeight p P A i - 1) * p j * P i j

@[simp]
theorem objGradAlpha_apply {n : ℕ} (R lam : ℝ) (p : Fin n → ℝ)
    (P E : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ) (i j : Fin n) :
    objGradAlpha R lam p P E A i j =
      (R ^ 2 / (n : ℝ) ^ 2) *
        (2 * p j * P i j * (1 - P i j) * A i j +
         2 * p j * (1 - p j) * P i j * ∑ l : Fin n, P l j * A l j +
         p i * p j * ((E i j - P i j * P j i) + (E j i - P j i * P i j)) * A j i +
         2 * (∑ k : Fin n, (expectedNodeWeight p P A k - 1)) * p j * P i j) +
      2 * lam * (expectedNodeWeight p P A i - 1) * p j * P i j :=
  rfl

/-- Partial derivative $\frac{\partial \mathcal{E}}{\partial \sigma_{ij}} =
\frac{2d}{n^2} p_j p_{ij} \sigma_{ij}$. -/
@[expose] noncomputable def objGradSigma {n : ℕ} (d : ℕ) (p : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (Sigma : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  (2 * (d : ℝ) / (n : ℝ) ^ 2) * p j * P i j * Sigma i j

@[simp]
theorem objGradSigma_apply {n : ℕ} (d : ℕ) (p : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (Sigma : Fin n → Fin n → ℝ) (i j : Fin n) :
    objGradSigma d p P Sigma i j =
      (2 * (d : ℝ) / (n : ℝ) ^ 2) * p j * P i j * Sigma i j :=
  rfl

/-- One projected gradient descent step of Algorithm 3 (`algo:projected-gradient-descent`). -/
@[expose] noncomputable def pgdStep {n : ℕ} (R : ℝ) (d : ℕ) (eps delta : Fin n → Fin n → ℝ)
    (lam etaAlpha etaSigma : ℝ) (p : Fin n → ℝ) (P E : Fin n → Fin n → ℝ)
    (state : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
  (fun i j ↦ (coneProj (privacySlope R (eps i j) (delta i j))
    (state.1 i j - etaAlpha * objGradAlpha R lam p P E state.1 i j,
     state.2 i j - etaSigma * objGradSigma d p P state.2 i j)).1,
   fun i j ↦ (coneProj (privacySlope R (eps i j) (delta i j))
    (state.1 i j - etaAlpha * objGradAlpha R lam p P E state.1 i j,
     state.2 i j - etaSigma * objGradSigma d p P state.2 i j)).2)

@[simp]
theorem pgdStep_apply {n : ℕ} (R : ℝ) (d : ℕ) (eps delta : Fin n → Fin n → ℝ)
    (lam etaAlpha etaSigma : ℝ) (p : Fin n → ℝ) (P E : Fin n → Fin n → ℝ)
    (state : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    pgdStep R d eps delta lam etaAlpha etaSigma p P E state =
      (fun i j ↦ (coneProj (privacySlope R (eps i j) (delta i j))
        (state.1 i j - etaAlpha * objGradAlpha R lam p P E state.1 i j,
         state.2 i j - etaSigma * objGradSigma d p P state.2 i j)).1,
       fun i j ↦ (coneProj (privacySlope R (eps i j) (delta i j))
        (state.1 i j - etaAlpha * objGradAlpha R lam p P E state.1 i j,
         state.2 i j - etaSigma * objGradSigma d p P state.2 i j)).2) :=
  rfl

/-- `t`-step projected gradient descent trajectory `(A^{(t)}, Σ^{(t)})` from `(A₀, Σ₀)`. -/
@[expose] noncomputable def pgdRun {n : ℕ} (R : ℝ) (d : ℕ) (eps delta : Fin n → Fin n → ℝ)
    (lam etaAlpha etaSigma : ℝ) (p : Fin n → ℝ) (P E : Fin n → Fin n → ℝ)
    (A₀ Sigma₀ : Fin n → Fin n → ℝ) (t : ℕ) :
    (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
  (pgdStep R d eps delta lam etaAlpha etaSigma p P E)^[t] (A₀, Sigma₀)

@[simp]
theorem pgdRun_zero {n : ℕ} (R : ℝ) (d : ℕ) (eps delta : Fin n → Fin n → ℝ)
    (lam etaAlpha etaSigma : ℝ) (p : Fin n → ℝ) (P E : Fin n → Fin n → ℝ)
    (A₀ Sigma₀ : Fin n → Fin n → ℝ) :
    pgdRun R d eps delta lam etaAlpha etaSigma p P E A₀ Sigma₀ 0 = (A₀, Sigma₀) :=
  rfl

@[simp]
theorem pgdRun_succ {n : ℕ} (R : ℝ) (d : ℕ) (eps delta : Fin n → Fin n → ℝ)
    (lam etaAlpha etaSigma : ℝ) (p : Fin n → ℝ) (P E : Fin n → Fin n → ℝ)
    (A₀ Sigma₀ : Fin n → Fin n → ℝ) (t : ℕ) :
    pgdRun R d eps delta lam etaAlpha etaSigma p P E A₀ Sigma₀ (t + 1) =
      pgdStep R d eps delta lam etaAlpha etaSigma p P E
        (pgdRun R d eps delta lam etaAlpha etaSigma p P E A₀ Sigma₀ t) :=
  Function.iterate_succ_apply' _ _ _

/-- Every iterate of Algorithm 3 lies in `privacyCone (ρ i j)` for all `(i, j)`. -/
theorem pgdRun_mem {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (d : ℕ) {eps delta : Fin n → Fin n → ℝ}
    (heps : ∀ i j, 0 ≤ eps i j) (lam etaAlpha etaSigma : ℝ)
    (p : Fin n → ℝ) (P E : Fin n → Fin n → ℝ) {A₀ Sigma₀ : Fin n → Fin n → ℝ}
    (h0 : ∀ i j, (A₀ i j, Sigma₀ i j) ∈ privacyCone (privacySlope R (eps i j) (delta i j)))
    (t : ℕ) (i j : Fin n) :
    ((pgdRun R d eps delta lam etaAlpha etaSigma p P E A₀ Sigma₀ t).1 i j,
     (pgdRun R d eps delta lam etaAlpha etaSigma p P E A₀ Sigma₀ t).2 i j) ∈
      privacyCone (privacySlope R (eps i j) (delta i j)) := by
  cases t with
  | zero => exact h0 i j
  | succ k =>
    rw [pgdRun_succ, pgdStep_apply]
    exact coneProj_mem (privacySlope_nonneg hR (heps i j) _) _

/-! ### Erdős–Rényi network topology specialization -/

/-- Two-tier PS connectivity probability vector: $p_i = q$ on $\mathcal{M}$ and $0$ outside. -/
@[expose] def erNodeProb {n : ℕ} (M : Finset (Fin n)) (q : ℝ) (i : Fin n) : ℝ :=
  if i ∈ M then q else 0

@[simp]
theorem erNodeProb_apply {n : ℕ} (M : Finset (Fin n)) (q : ℝ) (i : Fin n) :
    erNodeProb M q i = if i ∈ M then q else 0 :=
  rfl

/-- Erdős–Rényi peer-to-peer link probability: $p_{ii} = 1$ and $p_{ij} = p$ for $i \ne j$. -/
@[expose] def erLinkProb {n : ℕ} (p : ℝ) (i j : Fin n) : ℝ :=
  if i = j then 1 else p

@[simp]
theorem erLinkProb_apply {n : ℕ} (p : ℝ) (i j : Fin n) :
    erLinkProb p i j = if i = j then 1 else p :=
  rfl

/-- Independent-link reciprocal correlation $E_{ij} = p_{ij} p_{ji}$. -/
@[expose] def erCorrProb {n : ℕ} (p : ℝ) (i j : Fin n) : ℝ :=
  if i = j then 1 else p ^ 2

@[simp]
theorem erCorrProb_apply {n : ℕ} (p : ℝ) (i j : Fin n) :
    erCorrProb p i j = if i = j then 1 else p ^ 2 :=
  rfl

/-- Two-tier collaboration weight matrix: $\alpha_{ii} = \gamma$, $\alpha_{ij} = \alpha$
for $i \notin \mathcal{M}, j \in \mathcal{M}$, and $0$ otherwise. -/
@[expose] def erWeightMatrix {n : ℕ} (M : Finset (Fin n)) (α γ : ℝ) (i j : Fin n) : ℝ :=
  if i = j then γ else if i ∉ M ∧ j ∈ M then α else 0

@[simp]
theorem erWeightMatrix_apply {n : ℕ} (M : Finset (Fin n)) (α γ : ℝ) (i j : Fin n) :
    erWeightMatrix M α γ i j = if i = j then γ else if i ∉ M ∧ j ∈ M then α else 0 :=
  rfl

/-- Two-tier privacy noise matrix: $\sigma_{ij} = \sigma$ for
$i \notin \mathcal{M}, j \in \mathcal{M}$, and $0$ otherwise. -/
@[expose] def erNoiseMatrix {n : ℕ} (M : Finset (Fin n)) (σ : ℝ) (i j : Fin n) : ℝ :=
  if i ∉ M ∧ j ∈ M then σ else 0

@[simp]
theorem erNoiseMatrix_apply {n : ℕ} (M : Finset (Fin n)) (σ : ℝ) (i j : Fin n) :
    erNoiseMatrix M σ i j = if i ∉ M ∧ j ∈ M then σ else 0 :=
  rfl

private lemma sum_twoTier {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m)
    (f : Fin n → ℝ) (vIn vOut : ℝ)
    (hIn : ∀ i ∈ M, f i = vIn) (hOut : ∀ i ∉ M, f i = vOut) :
    ∑ i : Fin n, f i = (m : ℝ) * vIn + ((n : ℝ) - (m : ℝ)) * vOut := by
  have hsub : M ⊆ Finset.univ := Finset.subset_univ M
  have hle : m ≤ n := by rw [← hM]; simpa using Finset.card_le_card hsub
  rw [← Finset.sum_sdiff hsub, add_comm]
  have h1 : ∑ i ∈ M, f i = (m : ℝ) * vIn := by
    rw [Finset.sum_congr rfl hIn, Finset.sum_const, nsmul_eq_mul, hM]
  have h2 : ∑ i ∈ Finset.univ \ M, f i = ((n : ℝ) - (m : ℝ)) * vOut := by
    have h2' : ∀ i ∈ Finset.univ \ M, f i = vOut := fun i hi ↦ hOut i (Finset.mem_sdiff.mp hi).2
    rw [Finset.sum_congr rfl h2', Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hM, Nat.cast_sub hle]
  rw [h1, h2]

/-- Expected node weight $S_i = q \gamma$ for $i \in \mathcal{M}$. -/
theorem er_expectedNodeWeight_mem {n : ℕ} {M : Finset (Fin n)} (q p α γ : ℝ)
    {i : Fin n} (hi : i ∈ M) :
    expectedNodeWeight (erNodeProb M q) (erLinkProb p) (erWeightMatrix M α γ) i = q * γ := by
  rw [expectedNodeWeight_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hzero : ∑ j ∈ Finset.univ.erase i,
      erNodeProb M q j * erLinkProb p i j * erWeightMatrix M α γ i j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [erLinkProb_apply, erWeightMatrix_apply, (Finset.ne_of_mem_erase hj).symm, hi]
  rw [hzero, add_zero]
  simp [erNodeProb_apply, erLinkProb_apply, erWeightMatrix_apply, hi]

/-- Expected node weight $S_i = m p q \alpha$ for $i \notin \mathcal{M}$. -/
theorem er_expectedNodeWeight_notMem {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m)
    (q p α γ : ℝ) {i : Fin n} (hi : i ∉ M) :
    expectedNodeWeight (erNodeProb M q) (erLinkProb p) (erWeightMatrix M α γ) i =
      (m : ℝ) * p * q * α := by
  rw [expectedNodeWeight_apply, sum_twoTier hM _ (q * p * α) 0]
  · ring
  · intro j hj
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [erNodeProb_apply, erLinkProb_apply, erWeightMatrix_apply, hj, hi, hij]
  · intro j hj
    simp [erNodeProb_apply, hj]

/-- Closed-form $\ell_2$ bias regularizer $\beta_2(\alpha, \gamma)$ (eq. 1505 / 1526). -/
theorem er_biasL2_eq {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m) (q p α γ : ℝ) :
    biasL2 (erNodeProb M q) (erLinkProb p) (erWeightMatrix M α γ) =
      (m : ℝ) * (q * γ - 1) ^ 2 + ((n : ℝ) - (m : ℝ)) * ((m : ℝ) * p * q * α - 1) ^ 2 := by
  rw [biasL2_apply, sum_twoTier hM _ ((q * γ - 1) ^ 2) (((m : ℝ) * p * q * α - 1) ^ 2)]
  · intro i hi; rw [er_expectedNodeWeight_mem q p α γ hi]
  · intro i hi; rw [er_expectedNodeWeight_notMem hM q p α γ hi]

/-- Closed-form $\ell_1$ bias regularizer $\beta_1(\alpha, \gamma)$. -/
theorem er_biasL1_eq {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m) (q p α γ : ℝ) :
    biasL1 (erNodeProb M q) (erLinkProb p) (erWeightMatrix M α γ) =
      (m : ℝ) * |q * γ - 1| + ((n : ℝ) - (m : ℝ)) * |(m : ℝ) * p * q * α - 1| := by
  rw [biasL1_apply, sum_twoTier hM _ |q * γ - 1| |(m : ℝ) * p * q * α - 1|]
  · intro i hi; rw [er_expectedNodeWeight_mem q p α γ hi]
  · intro i hi; rw [er_expectedNodeWeight_notMem hM q p α γ hi]

private lemma er_tiv_terms {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m) (q p α γ : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      erNodeProb M q j * erLinkProb p i j * (1 - erLinkProb p i j) *
        erWeightMatrix M α γ i j ^ 2) +
    (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      erNodeProb M q j * (1 - erNodeProb M q j) * erLinkProb p i j * erLinkProb p l j *
        erWeightMatrix M α γ i j * erWeightMatrix M α γ l j) +
    (∑ i : Fin n, ∑ j : Fin n,
      erNodeProb M q i * erNodeProb M q j *
        (erCorrProb p i j - erLinkProb p i j * erLinkProb p j i) *
        erWeightMatrix M α γ i j * erWeightMatrix M α γ j i) =
      (m : ℝ) * ((n : ℝ) - (m : ℝ)) * q * p * (1 - p) * α ^ 2 +
        (m : ℝ) * q * (1 - q) * (γ + ((n : ℝ) - (m : ℝ)) * p * α) ^ 2 := by
  have ht1 :
      (∑ i : Fin n, ∑ j : Fin n,
        erNodeProb M q j * erLinkProb p i j * (1 - erLinkProb p i j) *
          erWeightMatrix M α γ i j ^ 2) =
        (m : ℝ) * ((n : ℝ) - (m : ℝ)) * q * p * (1 - p) * α ^ 2 := by
    rw [Finset.sum_comm, sum_twoTier hM _ (((n : ℝ) - (m : ℝ)) * (q * p * (1 - p) * α ^ 2)) 0]
    · ring
    · intro j hj
      rw [sum_twoTier hM _ 0 (q * p * (1 - p) * α ^ 2)]
      · ring
      · intro i hi; by_cases hij : i = j <;> simp [erLinkProb_apply, erWeightMatrix_apply, hi, hij]
      · intro i hi
        have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        simp [erNodeProb_apply, erLinkProb_apply, erWeightMatrix_apply, hj, hi, hij]
    · intro j hj; exact Finset.sum_eq_zero fun i _ ↦ by simp [erNodeProb_apply, hj]
  have ht2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        erNodeProb M q j * (1 - erNodeProb M q j) * erLinkProb p i j * erLinkProb p l j *
          erWeightMatrix M α γ i j * erWeightMatrix M α γ l j) =
        (m : ℝ) * q * (1 - q) * (γ + ((n : ℝ) - (m : ℝ)) * p * α) ^ 2 := by
    have hfac :
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          erNodeProb M q j * (1 - erNodeProb M q j) * erLinkProb p i j * erLinkProb p l j *
            erWeightMatrix M α γ i j * erWeightMatrix M α γ l j) =
          ∑ j : Fin n, erNodeProb M q j * (1 - erNodeProb M q j) *
            (∑ i : Fin n, erLinkProb p i j * erWeightMatrix M α γ i j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hfac, sum_twoTier hM _ (q * (1 - q) * (γ + ((n : ℝ) - (m : ℝ)) * p * α) ^ 2) 0]
    · ring
    · intro j hj
      have hcol :
          (∑ i : Fin n, erLinkProb p i j * erWeightMatrix M α γ i j) =
            γ + ((n : ℝ) - (m : ℝ)) * (p * α) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have herase :
            ∑ i ∈ Finset.univ.erase j, erLinkProb p i j * erWeightMatrix M α γ i j =
              ((n : ℝ) - (m : ℝ)) * (p * α) := by
          have hall :
              (∑ i : Fin n, if i = j then 0 else erLinkProb p i j * erWeightMatrix M α γ i j) =
                (m : ℝ) * 0 + ((n : ℝ) - (m : ℝ)) * (p * α) :=
            sum_twoTier hM _ 0 (p * α)
              (fun i hi ↦ by by_cases hij : i = j <;> simp [erWeightMatrix_apply, hi, hij])
              (fun i hi ↦ by
                have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
                simp [erLinkProb_apply, erWeightMatrix_apply, hj, hi, hij])
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            ite_eq_left_iff.mpr (by simp), zero_add] at hall
          have hcongr :
              ∑ x ∈ Finset.univ.erase j,
                (if x = j then (0 : ℝ) else erLinkProb p x j * erWeightMatrix M α γ x j) =
                ∑ x ∈ Finset.univ.erase j, erLinkProb p x j * erWeightMatrix M α γ x j :=
            Finset.sum_congr rfl fun x hx ↦
              ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hx).1 h)
          linarith
        rw [herase]
        simp [erLinkProb_apply, erWeightMatrix_apply]
      rw [hcol]
      simp only [erNodeProb_apply, hj, ↓reduceIte]
      ring
    · intro j hj; simp [erNodeProb_apply, hj]
  have ht3 :
      (∑ i : Fin n, ∑ j : Fin n,
        erNodeProb M q i * erNodeProb M q j *
          (erCorrProb p i j - erLinkProb p i j * erLinkProb p j i) *
          erWeightMatrix M α γ i j * erWeightMatrix M α γ j i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [erCorrProb_apply, erLinkProb_apply]
    · have hji : j ≠ i := Ne.symm hij
      simp only [erCorrProb_apply, erLinkProb_apply, hij, hji, ↓reduceIte]
      ring
  rw [ht1, ht2, ht3, add_zero]

/-- Closed-form topology-induced variance `tivUpperBoundPaper` (eq. 1522–1524). -/
theorem er_tivUpperBoundPaper_eq {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m)
    (R q p α γ : ℝ) :
    tivUpperBoundPaper R (erNodeProb M q) (erLinkProb p) (erCorrProb p) (erWeightMatrix M α γ) =
      (R ^ 2 / (n : ℝ) ^ 2) *
        ((m : ℝ) * ((n : ℝ) - (m : ℝ)) * q * p * (1 - p) * α ^ 2 +
         (m : ℝ) * q * (1 - q) * (γ + ((n : ℝ) - (m : ℝ)) * p * α) ^ 2 +
         ((m : ℝ) * q * (γ + ((n : ℝ) - (m : ℝ)) * p * α) - (n : ℝ)) ^ 2) := by
  rw [tivUpperBoundPaper_apply, er_tiv_terms hM]
  have hsumS :
      (∑ i : Fin n,
        (expectedNodeWeight (erNodeProb M q) (erLinkProb p) (erWeightMatrix M α γ) i - 1)) =
        (m : ℝ) * q * (γ + ((n : ℝ) - (m : ℝ)) * p * α) - (n : ℝ) := by
    rw [sum_twoTier hM _ (q * γ - 1) ((m : ℝ) * p * q * α - 1)]
    · ring
    · intro i hi; rw [er_expectedNodeWeight_mem q p α γ hi]
    · intro i hi; rw [er_expectedNodeWeight_notMem hM q p α γ hi]
  rw [hsumS]

/-- Closed-form repaired topology-induced variance `tivUpperBound`. -/
theorem er_tivUpperBound_eq {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m)
    (R q p α γ : ℝ) :
    tivUpperBound R (erNodeProb M q) (erLinkProb p) (erCorrProb p) (erWeightMatrix M α γ) =
      (R ^ 2 / (n : ℝ) ^ 2) *
        ((m : ℝ) * ((n : ℝ) - (m : ℝ)) * q * p * (1 - p) * α ^ 2 +
         (m : ℝ) * q * (1 - q) * (γ + ((n : ℝ) - (m : ℝ)) * p * α) ^ 2 +
         ((m : ℝ) * |q * γ - 1| + ((n : ℝ) - (m : ℝ)) * |(m : ℝ) * p * q * α - 1|) ^ 2) := by
  rw [tivUpperBound_apply, er_tiv_terms hM, ← biasL1_apply, er_biasL1_eq hM]

/-- Closed-form privacy-induced variance `pivUpperBound` (eq. 1496 / 1525). -/
theorem er_pivUpperBound_eq {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m)
    (d : ℕ) (q p σ : ℝ) :
    pivUpperBound d (erNodeProb M q) (erLinkProb p) (erNoiseMatrix M σ) =
      ((d : ℝ) / (n : ℝ) ^ 2) * q * p * (m : ℝ) * ((n : ℝ) - (m : ℝ)) * σ ^ 2 := by
  rw [pivUpperBound_apply, Finset.sum_comm,
    sum_twoTier hM _ (((n : ℝ) - (m : ℝ)) * (q * p * σ ^ 2)) 0]
  · ring
  · intro j hj
    rw [sum_twoTier hM _ 0 (q * p * σ ^ 2)]
    · ring
    · intro i hi; simp [erNoiseMatrix_apply, hi]
    · intro i hi
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [erNodeProb_apply, erLinkProb_apply, erNoiseMatrix_apply, hj, hi, hij]
  · intro j hj; exact Finset.sum_eq_zero fun i _ ↦ by simp [erNodeProb_apply, hj]

/-! ### Closed-form optimal Erdős–Rényi weights and global optimality -/

/-- Closed-form optimal cross-node collaboration weight $\alpha_*(\lambda)$ (eq. 704). -/
@[expose] noncomputable def erdosRenyiOptAlpha (R : ℝ) (d : ℕ) (xi eps lam : ℝ)
    (n m : ℕ) (p q : ℝ) : ℝ :=
  q * ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2) *
        ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 + ((m : ℝ) - 1) * q) + q) +
      (m : ℝ) * p * q * ((R ^ 2 / (lam * (m : ℝ) * (n : ℝ))) * (1 + ((m : ℝ) - 1) * q) + q))⁻¹ *
    (R ^ 2 / (lam * (n : ℝ)) + 1)

@[simp]
theorem erdosRenyiOptAlpha_apply (R : ℝ) (d : ℕ) (xi eps lam : ℝ)
    (n m : ℕ) (p q : ℝ) :
    erdosRenyiOptAlpha R d xi eps lam n m p q =
      q * ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2) *
            ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 + ((m : ℝ) - 1) * q) + q) +
          (m : ℝ) * p * q *
            ((R ^ 2 / (lam * (m : ℝ) * (n : ℝ))) * (1 + ((m : ℝ) - 1) * q) + q))⁻¹ *
        (R ^ 2 / (lam * (n : ℝ)) + 1) :=
  rfl

/-- Closed-form optimal self-weight $\gamma_*(\lambda)$ (eq. 705). -/
@[expose] noncomputable def erdosRenyiOptGamma (R : ℝ) (d : ℕ) (xi eps lam : ℝ)
    (n m : ℕ) (p q : ℝ) : ℝ :=
  ((R ^ 2 / (n : ℝ) ^ 2) * (1 + ((m : ℝ) - 1) * q) + lam * q)⁻¹ *
    ((R ^ 2 / (n : ℝ) ^ 2) *
      ((n : ℝ) - (1 + ((m : ℝ) - 1) * q) * ((n : ℝ) - (m : ℝ)) * p *
        erdosRenyiOptAlpha R d xi eps lam n m p q) + lam)

@[simp]
theorem erdosRenyiOptGamma_apply (R : ℝ) (d : ℕ) (xi eps lam : ℝ)
    (n m : ℕ) (p q : ℝ) :
    erdosRenyiOptGamma R d xi eps lam n m p q =
      ((R ^ 2 / (n : ℝ) ^ 2) * (1 + ((m : ℝ) - 1) * q) + lam * q)⁻¹ *
        ((R ^ 2 / (n : ℝ) ^ 2) *
          ((n : ℝ) - (1 + ((m : ℝ) - 1) * q) * ((n : ℝ) - (m : ℝ)) * p *
            erdosRenyiOptAlpha R d xi eps lam n m p q) + lam) :=
  rfl

/-- Closed-form optimal privacy noise scale $\sigma_*(\lambda) = \xi R \alpha_*(\lambda) / \epsilon$
(eq. 705). -/
@[expose] noncomputable def erdosRenyiOptSigma (R : ℝ) (d : ℕ) (xi eps lam : ℝ)
    (n m : ℕ) (p q : ℝ) : ℝ :=
  xi * R * erdosRenyiOptAlpha R d xi eps lam n m p q / eps

@[simp]
theorem erdosRenyiOptSigma_apply (R : ℝ) (d : ℕ) (xi eps lam : ℝ)
    (n m : ℕ) (p q : ℝ) :
    erdosRenyiOptSigma R d xi eps lam n m p q =
      xi * R * erdosRenyiOptAlpha R d xi eps lam n m p q / eps :=
  rfl

private lemma er_denom_pos {R : ℝ} (hR : 0 < R) (d : ℕ) (xi : ℝ) {eps lam : ℝ}
    (heps : 0 < eps) (hlam : 0 < lam) {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    0 < (R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2) *
          ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 + ((m : ℝ) - 1) * q) + q) +
        (m : ℝ) * p * q *
          ((R ^ 2 / (lam * (m : ℝ) * (n : ℝ))) * (1 + ((m : ℝ) - 1) * q) + q) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hmn
  have h1mq : 0 < 1 + ((m : ℝ) - 1) * q := by nlinarith
  have hK : 0 ≤ 1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2 := by positivity
  have ht1 : 0 ≤ (R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2) *
      ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 + ((m : ℝ) - 1) * q) + q) := by positivity
  have ht2 : 0 < (m : ℝ) * p * q *
      ((R ^ 2 / (lam * (m : ℝ) * (n : ℝ))) * (1 + ((m : ℝ) - 1) * q) + q) := by positivity
  linarith

/-- Positivity of $\alpha_*(\lambda)$ on the valid Erdős–Rényi parameter regime. -/
theorem erdosRenyiOptAlpha_pos {R : ℝ} (hR : 0 < R) (d : ℕ) (xi : ℝ) {eps lam : ℝ}
    (heps : 0 < eps) (hlam : 0 < lam) {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    0 < erdosRenyiOptAlpha R d xi eps lam n m p q := by
  rw [erdosRenyiOptAlpha_apply]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hmn
  have hden := er_denom_pos hR d xi heps hlam hm hmn hp hp1 hq
  positivity

private lemma erdosRenyiOptGamma_eq_ratio {R : ℝ} (hR : 0 < R) (d : ℕ) (xi : ℝ) {eps lam : ℝ}
    (heps : 0 < eps) (hlam : 0 < lam) {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    erdosRenyiOptGamma R d xi eps lam n m p q =
      (((R ^ 2 / (n : ℝ) ^ 2) * (1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2) +
        lam * (m : ℝ) * p * q) / (lam * q)) *
        erdosRenyiOptAlpha R d xi eps lam n m p q := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hmn
  have h1mq : 0 < 1 + ((m : ℝ) - 1) * q := by nlinarith
  have hgden : 0 < (R ^ 2 / (n : ℝ) ^ 2) * (1 + ((m : ℝ) - 1) * q) + lam * q := by positivity
  have haden := er_denom_pos hR d xi heps hlam hm hmn hp hp1 hq
  rw [erdosRenyiOptGamma_apply, erdosRenyiOptAlpha_apply]
  field_simp [hgden.ne', haden.ne', hlam.ne', hq.ne', hnR.ne', (show (m : ℝ) ≠ 0 by linarith),
    heps.ne']
  ring

/-- Positivity of $\gamma_*(\lambda)$ on the valid Erdős–Rényi parameter regime. -/
theorem erdosRenyiOptGamma_pos {R : ℝ} (hR : 0 < R) (d : ℕ) (xi : ℝ) {eps lam : ℝ}
    (heps : 0 < eps) (hlam : 0 < lam) {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    0 < erdosRenyiOptGamma R d xi eps lam n m p q := by
  rw [erdosRenyiOptGamma_eq_ratio hR d xi heps hlam hm hmn hp hp1 hq]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hmn
  have hK : 0 ≤ 1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2 := by positivity
  have hα := erdosRenyiOptAlpha_pos hR d xi heps hlam hm hmn hp hp1 hq
  positivity

/-- Nonnegativity of $\sigma_*(\lambda)$ when `0 ≤ xi`. -/
theorem erdosRenyiOptSigma_nonneg {R : ℝ} (hR : 0 < R) (d : ℕ) {xi eps lam : ℝ}
    (hxi : 0 ≤ xi) (heps : 0 < eps) (hlam : 0 < lam) {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    0 ≤ erdosRenyiOptSigma R d xi eps lam n m p q := by
  rw [erdosRenyiOptSigma_apply]
  have hα := erdosRenyiOptAlpha_pos hR d xi heps hlam hm hmn hp hp1 hq
  positivity

/-- `(α_*(λ), σ_*(λ))` lies in `privacyCone (privacySlope R eps delta)` when
`xi = 2 * Real.sqrt (2 * Real.log (1.25 / delta))`. -/
theorem erdosRenyiOpt_cone_feasible {R : ℝ} (hR : 0 < R) (d : ℕ) {eps delta lam : ℝ}
    (heps : 0 < eps) (hlam : 0 < lam) {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    (erdosRenyiOptAlpha R d (2 * Real.sqrt (2 * Real.log (1.25 / delta))) eps lam n m p q,
     erdosRenyiOptSigma R d (2 * Real.sqrt (2 * Real.log (1.25 / delta))) eps lam n m p q) ∈
      privacyCone (privacySlope R eps delta) := by
  rw [mem_privacyCone_iff, erdosRenyiOptSigma_apply, privacySlope_apply]
  have hα := erdosRenyiOptAlpha_pos hR d
    (2 * Real.sqrt (2 * Real.log (1.25 / delta))) heps hlam hm hmn hp hp1 hq
  exact ⟨hα.le, le_of_eq (by ring)⟩

private lemma er_stationarity {R : ℝ} (hR : 0 < R) (d : ℕ) (xi : ℝ) {eps lam : ℝ}
    (heps : 0 < eps) (hlam : 0 < lam) {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    let αs := erdosRenyiOptAlpha R d xi eps lam n m p q
    let γs := erdosRenyiOptGamma R d xi eps lam n m p q
    let c := R ^ 2 / (n : ℝ) ^ 2
    let K := 1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2
    let us := γs + ((n : ℝ) - (m : ℝ)) * p * αs
    c * (1 - q) * us + c * ((m : ℝ) * q * us - (n : ℝ)) + lam * (q * γs - 1) = 0 ∧
      c * K * αs + c * (1 - q) * us + c * ((m : ℝ) * q * us - (n : ℝ)) +
        lam * ((m : ℝ) * p * q * αs - 1) = 0 := by
  intro αs γs c K us
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hmn
  have h1mq : 0 < 1 + ((m : ℝ) - 1) * q := by nlinarith
  have hgden : 0 < c * (1 + ((m : ℝ) - 1) * q) + lam * q := by simp only [c]; positivity
  have hγ : γs = ((c * K + lam * (m : ℝ) * p * q) / (lam * q)) * αs := by
    simpa [αs, γs, c, K] using erdosRenyiOptGamma_eq_ratio hR d xi heps hlam hm hmn hp hp1 hq
  have h1 : c * (1 - q) * us + c * ((m : ℝ) * q * us - (n : ℝ)) + lam * (q * γs - 1) = 0 := by
    simp only [us, γs, erdosRenyiOptGamma_apply, c]; field_simp [hgden.ne', hnR.ne']; ring
  have h2 : c * K * αs + lam * ((m : ℝ) * p * q * αs - 1) - lam * (q * γs - 1) = 0 := by
    rw [hγ]; field_simp [hlam.ne', hq.ne']; ring
  exact ⟨h1, by linarith⟩

/-- Global optimality of `(α_*(λ), γ_*(λ), σ_*(λ))` (eq. 704–705) for the Erdős–Rényi
$\ell_2$-regularized MSE minimization problem over all feasible `α ≥ 0`, `σ ≥ xi * R * α / eps`. -/
theorem erdosRenyiOpt_global_min {R : ℝ} (hR : 0 < R) (d : ℕ) {xi eps lam : ℝ}
    (hxi : 0 ≤ xi) (heps : 0 < eps) (hlam : 0 < lam) {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {M : Finset (Fin n)} (hM : M.card = m) {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) {α γ σ : ℝ} (hα : 0 ≤ α)
    (hσ : xi * R * α / eps ≤ σ) :
    let αs := erdosRenyiOptAlpha R d xi eps lam n m p q
    let γs := erdosRenyiOptGamma R d xi eps lam n m p q
    let σs := erdosRenyiOptSigma R d xi eps lam n m p q
    tivUpperBoundPaper R (erNodeProb M q) (erLinkProb p) (erCorrProb p)
      (erWeightMatrix M αs γs) +
        pivUpperBound d (erNodeProb M q) (erLinkProb p) (erNoiseMatrix M σs) +
        lam * biasL2 (erNodeProb M q) (erLinkProb p) (erWeightMatrix M αs γs) ≤
      tivUpperBoundPaper R (erNodeProb M q) (erLinkProb p) (erCorrProb p)
        (erWeightMatrix M α γ) +
          pivUpperBound d (erNodeProb M q) (erLinkProb p) (erNoiseMatrix M σ) +
          lam * biasL2 (erNodeProb M q) (erLinkProb p) (erWeightMatrix M α γ) := by
  intro αs γs σs
  rw [er_tivUpperBoundPaper_eq hM, er_tivUpperBoundPaper_eq hM,
    er_pivUpperBound_eq hM, er_pivUpperBound_eq hM, er_biasL2_eq hM, er_biasL2_eq hM]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmnR : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hmn
  have hσ0 : 0 ≤ xi * R * α / eps := by positivity
  have hσsq : (xi * R * α / eps) ^ 2 ≤ σ ^ 2 := by nlinarith
  have hpiv_mono :
      ((d : ℝ) / (n : ℝ) ^ 2) * q * p * (m : ℝ) * ((n : ℝ) - (m : ℝ)) *
        (xi * R * α / eps) ^ 2 ≤
      ((d : ℝ) / (n : ℝ) ^ 2) * q * p * (m : ℝ) * ((n : ℝ) - (m : ℝ)) * σ ^ 2 :=
    mul_le_mul_of_nonneg_left hσsq (by positivity)
  obtain ⟨hst1, hst2⟩ := er_stationarity hR d xi heps hlam hm hmn hp hp1 hq
  set c := R ^ 2 / (n : ℝ) ^ 2
  set K := 1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2
  set u := γ + ((n : ℝ) - (m : ℝ)) * p * α
  set us := γs + ((n : ℝ) - (m : ℝ)) * p * αs
  set dα := α - αs
  set dγ := γ - γs
  set du := dγ + ((n : ℝ) - (m : ℝ)) * p * dα
  have hquad :
      (c * ((m : ℝ) * ((n : ℝ) - (m : ℝ)) * q * p * (1 - p) * α ^ 2 +
            (m : ℝ) * q * (1 - q) * u ^ 2 + ((m : ℝ) * q * u - (n : ℝ)) ^ 2) +
       ((d : ℝ) / (n : ℝ) ^ 2) * q * p * (m : ℝ) * ((n : ℝ) - (m : ℝ)) *
         (xi * R * α / eps) ^ 2 +
       lam * ((m : ℝ) * (q * γ - 1) ^ 2 +
              ((n : ℝ) - (m : ℝ)) * ((m : ℝ) * p * q * α - 1) ^ 2)) -
      (c * ((m : ℝ) * ((n : ℝ) - (m : ℝ)) * q * p * (1 - p) * αs ^ 2 +
            (m : ℝ) * q * (1 - q) * us ^ 2 + ((m : ℝ) * q * us - (n : ℝ)) ^ 2) +
       ((d : ℝ) / (n : ℝ) ^ 2) * q * p * (m : ℝ) * ((n : ℝ) - (m : ℝ)) * σs ^ 2 +
       lam * ((m : ℝ) * (q * γs - 1) ^ 2 +
              ((n : ℝ) - (m : ℝ)) * ((m : ℝ) * p * q * αs - 1) ^ 2)) =
      c * (m : ℝ) * ((n : ℝ) - (m : ℝ)) * q * p * K * dα ^ 2 +
      c * (m : ℝ) * q * (1 - q) * du ^ 2 + c * ((m : ℝ) * q * du) ^ 2 +
      lam * (m : ℝ) * q ^ 2 * dγ ^ 2 + lam * ((n : ℝ) - (m : ℝ)) * ((m : ℝ) * p * q * dα) ^ 2 +
      2 * (m : ℝ) * q * dγ *
        (c * (1 - q) * us + c * ((m : ℝ) * q * us - (n : ℝ)) + lam * (q * γs - 1)) +
      2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) * q * p * dα *
        (c * K * αs + c * (1 - q) * us + c * ((m : ℝ) * q * us - (n : ℝ)) +
          lam * ((m : ℝ) * p * q * αs - 1)) := by
    simp only [σs, erdosRenyiOptSigma_apply, c, K, u, us, dα, dγ, du]
    field_simp [hnR.ne', heps.ne']; ring
  rw [hst1, hst2] at hquad
  have hK : 0 ≤ K := by simp only [K]; positivity
  have h1q : 0 ≤ 1 - q := by linarith
  have hsq_nonneg :
      0 ≤ c * (m : ℝ) * ((n : ℝ) - (m : ℝ)) * q * p * K * dα ^ 2 +
          c * (m : ℝ) * q * (1 - q) * du ^ 2 + c * ((m : ℝ) * q * du) ^ 2 +
          lam * (m : ℝ) * q ^ 2 * dγ ^ 2 +
          lam * ((n : ℝ) - (m : ℝ)) * ((m : ℝ) * p * q * dα) ^ 2 := by
    have : 0 ≤ ((m : ℝ) * p * q * dα) ^ 2 := sq_nonneg _
    simp only [c]; positivity
  linarith

/-! ### Asymptotics (`λ → ∞`), non-collaborative baseline, and central privacy scaling -/

/-- Exact limiting optimal MSE $\mathrm{MSE}_*$ as $\lambda \to \infty$. -/
@[expose] noncomputable def erdosRenyiLimitMSE (R : ℝ) (d : ℕ) (xi eps : ℝ)
    (n m : ℕ) (p q : ℝ) : ℝ :=
  R ^ 2 * ((((n : ℝ) - (m : ℝ)) / ((n : ℝ) ^ 2 * p * q)) *
    ((1 - p) / (m : ℝ) + xi ^ 2 * (d : ℝ) / ((m : ℝ) * eps ^ 2)) + (1 - q) / ((m : ℝ) * q))

@[simp]
theorem erdosRenyiLimitMSE_apply (R : ℝ) (d : ℕ) (xi eps : ℝ)
    (n m : ℕ) (p q : ℝ) :
    erdosRenyiLimitMSE R d xi eps n m p q =
      R ^ 2 * ((((n : ℝ) - (m : ℝ)) / ((n : ℝ) ^ 2 * p * q)) *
        ((1 - p) / (m : ℝ) + xi ^ 2 * (d : ℝ) / ((m : ℝ) * eps ^ 2)) + (1 - q) / ((m : ℝ) * q)) :=
  rfl

/-- Verbatim expression from eq. (731), which omits $m^{-1}$ on $\xi^2 d / \epsilon^2$. -/
@[expose] noncomputable def erdosRenyiLimitMSEPaper (R : ℝ) (d : ℕ) (xi eps : ℝ)
    (n m : ℕ) (p q : ℝ) : ℝ :=
  R ^ 2 * ((((n : ℝ) - (m : ℝ)) / ((n : ℝ) ^ 2 * p * q)) *
    ((1 - p) / (m : ℝ) + xi ^ 2 * (d : ℝ) / eps ^ 2) + (1 - q) / ((m : ℝ) * q))

@[simp]
theorem erdosRenyiLimitMSEPaper_apply (R : ℝ) (d : ℕ) (xi eps : ℝ)
    (n m : ℕ) (p q : ℝ) :
    erdosRenyiLimitMSEPaper R d xi eps n m p q =
      R ^ 2 * ((((n : ℝ) - (m : ℝ)) / ((n : ℝ) ^ 2 * p * q)) *
        ((1 - p) / (m : ℝ) + xi ^ 2 * (d : ℝ) / eps ^ 2) + (1 - q) / ((m : ℝ) * q)) :=
  rfl

/-- `erdosRenyiLimitMSE ≤ erdosRenyiLimitMSEPaper` for `1 ≤ m ≤ n` and `0 < p, q`. -/
theorem erdosRenyiLimitMSE_le_paper (R : ℝ) (d : ℕ) (xi eps : ℝ)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    erdosRenyiLimitMSE R d xi eps n m p q ≤ erdosRenyiLimitMSEPaper R d xi eps n m p q := by
  rw [erdosRenyiLimitMSE_apply, erdosRenyiLimitMSEPaper_apply]
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmnR : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hdiv : xi ^ 2 * (d : ℝ) / ((m : ℝ) * eps ^ 2) ≤ xi ^ 2 * (d : ℝ) / eps ^ 2 := by
    by_cases heps : eps = 0
    · simp [heps]
    · have heps2 : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
      have hd : 0 ≤ xi ^ 2 * (d : ℝ) := by positivity
      rw [div_le_div_iff₀ (mul_pos (by linarith) heps2) heps2]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left heps2.le hmR) hd
  have hpref : 0 ≤ ((n : ℝ) - (m : ℝ)) / ((n : ℝ) ^ 2 * p * q) := by positivity
  have hmul :
      ((n : ℝ) - (m : ℝ)) / ((n : ℝ) ^ 2 * p * q) * (xi ^ 2 * (d : ℝ) / ((m : ℝ) * eps ^ 2)) ≤
        ((n : ℝ) - (m : ℝ)) / ((n : ℝ) ^ 2 * p * q) * (xi ^ 2 * (d : ℝ) / eps ^ 2) :=
    mul_le_mul_of_nonneg_left hdiv hpref
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R)

private lemma tendsto_const_div_mul_atTop (a b : ℝ) :
    Tendsto (fun lam : ℝ ↦ a / (lam * b)) atTop (nhds 0) := by
  have h1 : Tendsto (fun lam : ℝ ↦ (a / b) * lam⁻¹) atTop (nhds ((a / b) * 0)) :=
    tendsto_const_nhds.mul tendsto_inv_atTop_zero
  have heq : (fun lam : ℝ ↦ a / (lam * b)) = fun lam ↦ (a / b) * lam⁻¹ := by ext lam; ring
  rw [heq]; simpa using h1

/-- As $\lambda \to \infty$, $\alpha_*(\lambda) \to (m p q)^{-1}$ (eq. 725). -/
theorem tendsto_erdosRenyiOptAlpha (R : ℝ) (d : ℕ) (xi eps : ℝ)
    {n m : ℕ} (hm : 0 < m) (_hn : 0 < n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun lam ↦ erdosRenyiOptAlpha R d xi eps lam n m p q)
      atTop (nhds (((m : ℝ) * p * q)⁻¹)) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnum :
      Tendsto (fun lam : ℝ ↦ q * (R ^ 2 / (lam * (n : ℝ)) + 1)) atTop (nhds (q * (0 + 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_div_mul_atTop _ _).add tendsto_const_nhds)
  have ht1 : Tendsto (fun lam : ℝ ↦
      (R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2) *
        ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 + ((m : ℝ) - 1) * q) + q))
      atTop (nhds (0 * (1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2) * (0 * (1 + ((m : ℝ) - 1) * q) + q))) :=
    ((tendsto_const_div_mul_atTop _ _).mul tendsto_const_nhds).mul
      (((tendsto_const_div_mul_atTop _ _).mul tendsto_const_nhds).add tendsto_const_nhds)
  have ht2 : Tendsto (fun lam : ℝ ↦
      (m : ℝ) * p * q * ((R ^ 2 / (lam * ((m : ℝ) * (n : ℝ)))) * (1 + ((m : ℝ) - 1) * q) + q))
      atTop (nhds ((m : ℝ) * p * q * (0 * (1 + ((m : ℝ) - 1) * q) + q))) :=
    tendsto_const_nhds.mul
      (((tendsto_const_div_mul_atTop _ _).mul tendsto_const_nhds).add tendsto_const_nhds)
  have hden0 :
      0 * (1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2) * (0 * (1 + ((m : ℝ) - 1) * q) + q) +
        (m : ℝ) * p * q * (0 * (1 + ((m : ℝ) - 1) * q) + q) ≠ 0 := by
    simp only [zero_mul, zero_add]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hmR hp.ne') hq.ne') hq.ne'
  have heq : (fun lam ↦ erdosRenyiOptAlpha R d xi eps lam n m p q) = fun lam ↦
      (q * (R ^ 2 / (lam * (n : ℝ)) + 1)) /
        ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2) *
          ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 + ((m : ℝ) - 1) * q) + q) +
        (m : ℝ) * p * q *
          ((R ^ 2 / (lam * ((m : ℝ) * (n : ℝ)))) * (1 + ((m : ℝ) - 1) * q) + q)) := by
    ext lam; simp only [erdosRenyiOptAlpha_apply]; ring
  have hlim : (q * (0 + 1)) /
      (0 * (1 - p + (d : ℝ) * xi ^ 2 / eps ^ 2) * (0 * (1 + ((m : ℝ) - 1) * q) + q) +
        (m : ℝ) * p * q * (0 * (1 + ((m : ℝ) - 1) * q) + q)) = ((m : ℝ) * p * q)⁻¹ := by
    field_simp [hmR, hp.ne', hq.ne']; ring
  rw [heq, ← hlim]
  exact hnum.div (ht1.add ht2) hden0

/-- As $\lambda \to \infty$, $\gamma_*(\lambda) \to q^{-1}$ (eq. 725). -/
theorem tendsto_erdosRenyiOptGamma (R : ℝ) (d : ℕ) (xi eps : ℝ)
    {n m : ℕ} (hm : 0 < m) (hn : 0 < n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun lam ↦ erdosRenyiOptGamma R d xi eps lam n m p q)
      atTop (nhds (q⁻¹)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hα := tendsto_erdosRenyiOptAlpha R d xi eps hm hn hp hq
  have hnum : Tendsto (fun lam : ℝ ↦
      (R ^ 2 / (lam * (n : ℝ) ^ 2)) * ((n : ℝ) - (1 + ((m : ℝ) - 1) * q) * ((n : ℝ) - (m : ℝ)) *
        p * erdosRenyiOptAlpha R d xi eps lam n m p q) + 1)
      atTop (nhds (0 * ((n : ℝ) - (1 + ((m : ℝ) - 1) * q) * ((n : ℝ) - (m : ℝ)) * p *
        ((m : ℝ) * p * q)⁻¹) + 1)) :=
    ((tendsto_const_div_mul_atTop _ _).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hα))).add tendsto_const_nhds
  have hden : Tendsto (fun lam : ℝ ↦
      (R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 + ((m : ℝ) - 1) * q) + q)
      atTop (nhds (0 * (1 + ((m : ℝ) - 1) * q) + q)) :=
    ((tendsto_const_div_mul_atTop _ _).mul tendsto_const_nhds).add tendsto_const_nhds
  have hev : (fun lam ↦ erdosRenyiOptGamma R d xi eps lam n m p q) =ᶠ[atTop] fun lam ↦
      ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * ((n : ℝ) - (1 + ((m : ℝ) - 1) * q) * ((n : ℝ) - (m : ℝ)) *
        p * erdosRenyiOptAlpha R d xi eps lam n m p q) + 1) /
      ((R ^ 2 / (lam * (n : ℝ) ^ 2)) * (1 + ((m : ℝ) - 1) * q) + q) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    simp only [erdosRenyiOptGamma_apply]; field_simp [hlam.ne', hnR]
  have hlim : (0 * ((n : ℝ) - (1 + ((m : ℝ) - 1) * q) * ((n : ℝ) - (m : ℝ)) * p *
      ((m : ℝ) * p * q)⁻¹) + 1) / (0 * (1 + ((m : ℝ) - 1) * q) + q) = q⁻¹ := by
    field_simp [hq.ne']; ring
  have hdiv := hnum.div hden (by simpa using hq.ne')
  rw [hlim] at hdiv
  exact hdiv.congr' hev.symm

/-- As $\lambda \to \infty$, $\sigma_*(\lambda) \to \frac{\xi R}{m p q \epsilon}$. -/
theorem tendsto_erdosRenyiOptSigma (R : ℝ) (d : ℕ) (xi eps : ℝ)
    {n m : ℕ} (hm : 0 < m) (hn : 0 < n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun lam ↦ erdosRenyiOptSigma R d xi eps lam n m p q)
      atTop (nhds (xi * R / ((m : ℝ) * p * q * eps))) := by
  have hα := tendsto_erdosRenyiOptAlpha R d xi eps hm hn hp hq
  have heq : (fun lam ↦ erdosRenyiOptSigma R d xi eps lam n m p q) =
      fun lam ↦ (xi * R / eps) * erdosRenyiOptAlpha R d xi eps lam n m p q := by
    ext lam; simp only [erdosRenyiOptSigma_apply]; ring
  rw [heq]
  convert tendsto_const_nhds.mul hα using 2
  ring

/-- At $(\alpha_*, \gamma_*, \sigma_*) = ((mpq)^{-1}, q^{-1}, \frac{\xi R}{mpq\epsilon})$,
`tivUpperBound + pivUpperBound` equals `erdosRenyiLimitMSE`. -/
theorem er_limit_mse_eq {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m)
    (hm : 0 < m) (hn : 0 < n) (R : ℝ) (d : ℕ) (xi : ℝ) {eps p q : ℝ}
    (heps : eps ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    tivUpperBound R (erNodeProb M q) (erLinkProb p) (erCorrProb p)
      (erWeightMatrix M (((m : ℝ) * p * q)⁻¹) (q⁻¹)) +
        pivUpperBound d (erNodeProb M q) (erLinkProb p)
          (erNoiseMatrix M (xi * R / ((m : ℝ) * p * q * eps))) =
      erdosRenyiLimitMSE R d xi eps n m p q := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [er_tivUpperBound_eq hM, er_pivUpperBound_eq hM, erdosRenyiLimitMSE_apply]
  have hqinv : q * q⁻¹ - 1 = 0 := by field_simp [hq]; ring
  have hmpqinv : (m : ℝ) * p * q * ((m : ℝ) * p * q)⁻¹ - 1 = 0 := by
    field_simp [hmR, hp, hq]; ring
  rw [hqinv, hmpqinv]
  simp only [abs_zero]
  field_simp [hmR, hnR, heps, hp, hq]; ring

/-- As $\lambda \to \infty$, the total MSE at $(\alpha_*(\lambda), \gamma_*(\lambda),
\sigma_*(\lambda))$ converges to `erdosRenyiLimitMSE`. -/
theorem tendsto_erdosRenyiOpt_mse {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m)
    (hm : 0 < m) (hn : 0 < n) (R : ℝ) (d : ℕ) (xi : ℝ) {eps p q : ℝ}
    (heps : 0 < eps) (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun lam ↦
      tivUpperBound R (erNodeProb M q) (erLinkProb p) (erCorrProb p)
        (erWeightMatrix M (erdosRenyiOptAlpha R d xi eps lam n m p q)
          (erdosRenyiOptGamma R d xi eps lam n m p q)) +
      pivUpperBound d (erNodeProb M q) (erLinkProb p)
        (erNoiseMatrix M (erdosRenyiOptSigma R d xi eps lam n m p q)))
      atTop (nhds (erdosRenyiLimitMSE R d xi eps n m p q)) := by
  have hα := tendsto_erdosRenyiOptAlpha R d xi eps hm hn hp hq
  have hγ := tendsto_erdosRenyiOptGamma R d xi eps hm hn hp hq
  have hσ := tendsto_erdosRenyiOptSigma R d xi eps hm hn hp hq
  rw [← er_limit_mse_eq hM hm hn R d xi heps.ne' hp.ne' hq.ne']
  simp_rw [er_tivUpperBound_eq hM, er_pivUpperBound_eq hM]
  refine (tendsto_const_nhds.mul (((tendsto_const_nhds.mul (hα.pow 2)).add
    (tendsto_const_nhds.mul ((hγ.add (tendsto_const_nhds.mul hα)).pow 2))).add
      (((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hγ).sub tendsto_const_nhds).abs).add
        (tendsto_const_nhds.mul
          ((tendsto_const_nhds.mul hα).sub tendsto_const_nhds).abs)).pow 2))).add
    (tendsto_const_nhds.mul (hσ.pow 2))

/-- Non-collaborative unbiased MSE baseline $\frac{R^2}{n^2}\left(\frac{m}{q} +
\frac{n - m}{q'} - n\right)$ (eq. 743). -/
@[expose] noncomputable def erNonCollabMSE (R : ℝ) (n m : ℕ) (q q' : ℝ) : ℝ :=
  (R ^ 2 / (n : ℝ) ^ 2) * ((m : ℝ) / q + ((n : ℝ) - (m : ℝ)) / q' - (n : ℝ))

@[simp]
theorem erNonCollabMSE_apply (R : ℝ) (n m : ℕ) (q q' : ℝ) :
    erNonCollabMSE R n m q q' =
      (R ^ 2 / (n : ℝ) ^ 2) * ((m : ℝ) / q + ((n : ℝ) - (m : ℝ)) / q' - (n : ℝ)) :=
  rfl

/-- Without peer-to-peer collaboration ($P = I_n$, $A_{ii} = p_i^{-1}$), `tivUpperBound`
equals `erNonCollabMSE` (eq. 743). -/
theorem er_nonCollab_tivUpperBound_eq {n m : ℕ} {M : Finset (Fin n)} (hM : M.card = m)
    (R : ℝ) {q q' : ℝ} (hq : q ≠ 0) (hq' : q' ≠ 0) :
    let pnc : Fin n → ℝ := fun i ↦ if i ∈ M then q else q'
    let Anc : Fin n → Fin n → ℝ := fun i j ↦ if i = j then (pnc i)⁻¹ else 0
    tivUpperBound R pnc (erLinkProb 0) (erCorrProb 0) Anc = erNonCollabMSE R n m q q' := by
  intro pnc Anc
  rw [tivUpperBound_apply, erNonCollabMSE_apply]
  have ht1 : (∑ i : Fin n, ∑ j : Fin n,
      pnc j * erLinkProb 0 i j * (1 - erLinkProb 0 i j) * Anc i j ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      by_cases hij : i = j <;> simp [erLinkProb_apply, hij]
  have ht3 : (∑ i : Fin n, ∑ j : Fin n,
      pnc i * pnc j * (erCorrProb 0 i j - erLinkProb 0 i j * erLinkProb 0 j i) *
        Anc i j * Anc j i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      by_cases hij : i = j
      · subst hij; simp [erCorrProb_apply, erLinkProb_apply]
      · have hji : j ≠ i := Ne.symm hij
        simp only [erCorrProb_apply, erLinkProb_apply, hij, hji, ↓reduceIte]; ring
  have ht4 : (∑ i : Fin n, |expectedNodeWeight pnc (erLinkProb 0) Anc i - 1|) ^ 2 = 0 := by
    have hzero : ∑ i : Fin n, |expectedNodeWeight pnc (erLinkProb 0) Anc i - 1| = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [expectedNodeWeight_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, pnc j * erLinkProb 0 i j * Anc i j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [Anc, (Finset.ne_of_mem_erase hj).symm]
      have hpnc : pnc i ≠ 0 := by by_cases hi : i ∈ M <;> simp [pnc, hi, hq, hq']
      rw [hrest, add_zero]; simp [erLinkProb_apply, Anc, mul_inv_cancel₀ hpnc]
    rw [hzero]; ring
  have ht2 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      pnc j * (1 - pnc j) * erLinkProb 0 i j * erLinkProb 0 l j * Anc i j * Anc l j) =
      (m : ℝ) / q + ((n : ℝ) - (m : ℝ)) / q' - (n : ℝ) := by
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        pnc j * (1 - pnc j) * erLinkProb 0 i j * erLinkProb 0 l j * Anc i j * Anc l j) =
        ∑ j : Fin n, ((pnc j)⁻¹ - 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        Finset.sum_eq_zero (fun i hi ↦ Finset.sum_eq_zero fun l _ ↦ by
          simp [Anc, (Finset.mem_erase.mp hi).1]),
        add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        Finset.sum_eq_zero (fun l hl ↦ by simp [Anc, (Finset.mem_erase.mp hl).1]), add_zero]
      have hpnc : pnc j ≠ 0 := by by_cases hj : j ∈ M <;> simp [pnc, hj, hq, hq']
      simp only [erLinkProb_apply, Anc, ↓reduceIte]; field_simp [hpnc]
    rw [hdiag, sum_twoTier hM _ (q⁻¹ - 1) (q'⁻¹ - 1)]
    · ring
    · intro j hj; simp [pnc, hj]
    · intro j hj; simp [pnc, hj]
  rw [ht1, ht2, ht3, ht4]; ring

/-- Non-collaborative MSE diverges to $+\infty$ as $q' \to 0^+$ when $m < n$ and $R > 0$. -/
theorem tendsto_erNonCollabMSE_atTop {R : ℝ} (hR : 0 < R) {n m : ℕ} (hmn : m < n) (q : ℝ) :
    Tendsto (fun q' ↦ erNonCollabMSE R n m q q') (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hmn
  have hmnR : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  simp_rw [erNonCollabMSE_apply]
  refine Tendsto.const_mul_atTop (by positivity) ?_
  have hshift := tendsto_atTop_add_const_left (nhdsWithin 0 (Set.Ioi 0)) ((m : ℝ) / q - (n : ℝ))
    (Tendsto.const_mul_atTop hmnR tendsto_inv_nhdsGT_zero)
  convert hshift using 1; ext q'; ring

/-! ### Central privacy scaling over Erdős–Rényi topologies -/

/-- Expected aggregate noise variance $\zeta_j^{\circ} = (n - m) p \sigma_*^2$ (eq. 1551). -/
@[expose] def erExpectedNoiseVar (n m : ℕ) (p σ : ℝ) : ℝ :=
  ((n : ℝ) - (m : ℝ)) * p * σ ^ 2

@[simp]
theorem erExpectedNoiseVar_apply (n m : ℕ) (p σ : ℝ) :
    erExpectedNoiseVar n m p σ = ((n : ℝ) - (m : ℝ)) * p * σ ^ 2 :=
  rfl

/-- Verbatim Bernstein concentration radius $r$ from Appendix F, which inherits Formalization
Note 2 (omitting the factor of $2$ in the Bernstein denominator and writing $\sigma_*^2/9$
instead of $\sigma_*^4/9$ inside the square root). -/
@[expose] noncomputable def erBernsteinRadiusPaper (n m : ℕ) (p σ delta' : ℝ) : ℝ :=
  bernsteinRadiusPaper (σ ^ 2) (((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 4) delta'

@[simp]
theorem erBernsteinRadiusPaper_apply (n m : ℕ) (p σ delta' : ℝ) :
    erBernsteinRadiusPaper n m p σ delta' =
      bernsteinRadiusPaper (σ ^ 2) (((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 4) delta' :=
  rfl

/-- Repaired Bernstein concentration radius $r$ for $\zeta_j$ on an Erdős–Rényi topology,
instantiating `bernsteinRadius` with $M = \sigma_*^2$ and $V = (n - m)p(1 - p)\sigma_*^4$. -/
@[expose] noncomputable def erBernsteinRadius (n m : ℕ) (p σ delta' : ℝ) : ℝ :=
  bernsteinRadius (σ ^ 2) (((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 4) delta'

@[simp]
theorem erBernsteinRadius_apply (n m : ℕ) (p σ delta' : ℝ) :
    erBernsteinRadius n m p σ delta' =
      bernsteinRadius (σ ^ 2) (((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 4) delta' :=
  rfl

/-- Tail budget $\delta' = 2 \exp(-12(n - m)p(1 - p)\sigma_*^2)$ from eq. (1555). -/
@[expose] noncomputable def erBernsteinDelta' (n m : ℕ) (p σ : ℝ) : ℝ :=
  2 * Real.exp (-(12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 2))

@[simp]
theorem erBernsteinDelta'_apply (n m : ℕ) (p σ : ℝ) :
    erBernsteinDelta' n m p σ =
      2 * Real.exp (-(12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 2)) :=
  rfl

/-- Verbatim central node-identity privacy parameter $\epsilon_{ij}^{(p)}$ at relay
$j \in \mathcal{M}$ from Appendix F, which omits the variance-shift logarithmic term
of Formalization Note 3 when $\sigma_* > 0$. -/
@[expose] noncomputable def erRelayIdentityEpsilonPaper (R xi eps : ℝ) (n m : ℕ)
    (p q r : ℝ) : ℝ :=
  (xi * R / (2 * (m : ℝ) * p * q)) *
    (Real.sqrt (erExpectedNoiseVar n m p (xi * R / ((m : ℝ) * p * q * eps)) - r))⁻¹

@[simp]
theorem erRelayIdentityEpsilonPaper_apply (R xi eps : ℝ) (n m : ℕ) (p q r : ℝ) :
    erRelayIdentityEpsilonPaper R xi eps n m p q r =
      (xi * R / (2 * (m : ℝ) * p * q)) *
        (Real.sqrt (erExpectedNoiseVar n m p (xi * R / ((m : ℝ) * p * q * eps)) - r))⁻¹ :=
  rfl

/-- Repaired central node-identity privacy parameter $\epsilon_{ij}^{(p,\mathrm{rep})}$ at relay
$j \in \mathcal{M}$ over an Erdős–Rényi topology, incorporating the variance-inflation term
$\frac{d}{2}\log\frac{\zeta_j^{\circ} - r}{\zeta_j^{\circ} - r - \sigma_*^2}$ from
`relayIdentityEpsilonRepaired`. -/
@[expose] noncomputable def erRelayIdentityEpsilonRepaired (d : ℕ) (R xi eps : ℝ) (n m : ℕ)
    (p q r : ℝ) : ℝ :=
  let σs := xi * R / ((m : ℝ) * p * q * eps)
  erRelayIdentityEpsilonPaper R xi eps n m p q r +
    ((d : ℝ) / 2) *
      Real.log ((erExpectedNoiseVar n m p σs - r) / (erExpectedNoiseVar n m p σs - r - σs ^ 2))

@[simp]
theorem erRelayIdentityEpsilonRepaired_apply (d : ℕ) (R xi eps : ℝ) (n m : ℕ) (p q r : ℝ) :
    erRelayIdentityEpsilonRepaired d R xi eps n m p q r =
      let σs := xi * R / ((m : ℝ) * p * q * eps)
      erRelayIdentityEpsilonPaper R xi eps n m p q r +
        ((d : ℝ) / 2) *
          Real.log ((erExpectedNoiseVar n m p σs - r) /
            (erExpectedNoiseVar n m p σs - r - σs ^ 2)) :=
  rfl

/-- Connection between `erRelayIdentityEpsilonRepaired` and `relayIdentityEpsilonRepaired` from
`RelayPrivacy.lean` when $p > 0$ and $\sqrt{2\log(1.25/\delta_p)} = \xi$. -/
theorem erRelayIdentityEpsilonRepaired_eq_relayIdentityEpsilonRepaired (d : ℕ)
    {R xi eps : ℝ} (hxi : 0 ≤ xi) (n m : ℕ) {p q r δ_p : ℝ} (hp : 0 < p)
    (hδp : 2 * Real.log (1.25 / δ_p) = xi ^ 2) :
    erRelayIdentityEpsilonRepaired d R xi eps n m p q r =
      relayIdentityEpsilonRepaired d R p (1 / (2 * (m : ℝ) * p * q))
        (xi * R / ((m : ℝ) * p * q * eps))
        (erExpectedNoiseVar n m p (xi * R / ((m : ℝ) * p * q * eps))) r δ_p := by
  rw [erRelayIdentityEpsilonRepaired_apply, relayIdentityEpsilonRepaired_apply,
    relayIdentityEpsilon_apply, erRelayIdentityEpsilonPaper_apply,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hp),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hp), hδp, Real.sqrt_sq hxi]
  dsimp only
  ring

/-- Validity $\delta' \in (0, 1]$ under the lower bound of eq. (1561). -/
theorem erBernsteinDelta'_mem_Ioc {n m : ℕ} (hmn : m < n) {p σ : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hlow : Real.sqrt (Real.log 2 / (12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p))) ≤ σ) :
    erBernsteinDelta' n m p σ ∈ Set.Ioc 0 1 := by
  rw [erBernsteinDelta'_apply, Set.mem_Ioc]
  refine ⟨by positivity, ?_⟩
  have hmnR : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have h1p : 0 < 1 - p := by linarith
  have hden : 0 < 12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p) := by positivity
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsq : Real.log 2 / (12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p)) ≤ σ ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (Real.log 2 / (12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p))) :=
      Real.sqrt_nonneg _
    have hmul : Real.sqrt (Real.log 2 / (12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p))) ^ 2 ≤ σ ^ 2 := by
      nlinarith
    rwa [Real.sq_sqrt (div_nonneg hlog2 hden.le)] at hmul
  have hL : Real.log 2 ≤ 12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 2 := by
    have := (div_le_iff₀ hden).mp hsq; linarith
  have hexp : Real.exp (-(12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 2)) ≤ 2⁻¹ := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Verbatim algebraic identity $\zeta_j^{\circ} - r_{\mathrm{paper}} =
(n - m) p \sigma_*^2 (1 - 2\sigma_*(\sigma_* + 2)(1 - p))$ from Appendix G, eq. (1570). -/
theorem erExpectedNoiseVar_sub_erBernsteinRadiusPaper_eq {n m : ℕ} (hmn : m < n) {p σ : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hσ : 0 < σ) :
    erExpectedNoiseVar n m p σ -
        erBernsteinRadiusPaper n m p σ (erBernsteinDelta' n m p σ) =
      ((n : ℝ) - (m : ℝ)) * p * σ ^ 2 * (1 - 2 * σ * (σ + 2) * (1 - p)) := by
  have hmnR : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have h1p : 0 < 1 - p := by linarith
  set L := 12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 2
  have hLpos : 0 < L := by simp only [L]; positivity
  have hlog : Real.log (2 / erBernsteinDelta' n m p σ) = L := by
    rw [erBernsteinDelta'_apply]
    have hdiv : 2 / (2 * Real.exp (-L)) = Real.exp L := by rw [Real.exp_neg]; field_simp
    rw [hdiv, Real.log_exp]
  rw [erExpectedNoiseVar_apply, erBernsteinRadiusPaper_apply, bernsteinRadiusPaper_apply, hlog]
  have hfrac : 4 * (((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 4) / L = σ ^ 2 / 3 := by
    simp only [L]; field_simp [hmnR.ne', hp.ne', h1p.ne', hσ.ne']; ring
  rw [hfrac]
  have hsq : σ ^ 2 / 9 + σ ^ 2 / 3 = (2 * σ / 3) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  simp only [L]
  field_simp [hmnR.ne', hp.ne', h1p.ne', hσ.ne']
  ring

/-- Positivity of $\zeta_j^{\circ} - r_{\mathrm{paper}}$ for $p > 7/8$ under eq. (1578). -/
theorem erExpectedNoiseVar_sub_erBernsteinRadius_pos {n m : ℕ} (hmn : m < n) {p σ : ℝ}
    (hp : 7 / 8 < p) (hp1 : p < 1) (hσ : 0 < σ)
    (hhigh : σ ≤ (Real.sqrt (2 * (1 - p)))⁻¹ - 2) :
    0 < ((n : ℝ) - (m : ℝ)) * p * σ ^ 2 * (1 - 2 * σ * (σ + 2) * (1 - p)) := by
  have hmnR : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have h1p : 0 < 1 - p := by linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * (1 - p)) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : σ + 2 ≤ (Real.sqrt (2 * (1 - p)))⁻¹ := by linarith
  have hsq : (σ + 2) ^ 2 ≤ (2 * (1 - p))⁻¹ := by
    have hmul : (σ + 2) ^ 2 ≤ ((Real.sqrt (2 * (1 - p)))⁻¹) ^ 2 := by
      nlinarith [show 0 ≤ σ + 2 by linarith]
    rwa [inv_pow, Real.sq_sqrt (by positivity)] at hmul
  have hprod : 2 * σ * (σ + 2) * (1 - p) < 1 := by
    have h1 : 2 * (1 - p) * (σ + 2) ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * (1 - p) by positivity)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    nlinarith
  have hp0 : 0 < p := by linarith
  have hfac : 0 < 1 - 2 * σ * (σ + 2) * (1 - p) := by linarith
  positivity

/-- Verbatim Appendix G eq. (1587) bound for the un-repaired paper formulas
`erRelayIdentityEpsilonPaper` and `erBernsteinRadiusPaper` under eq. (1561) and (1578). -/
theorem erRelayIdentityEpsilonPaper_le {R xi eps : ℝ} (hR : 0 < R) (hxi : 0 < xi)
    (heps : 0 < eps) {n m : ℕ} (hm : 0 < m) (hmn : m < n) {p q : ℝ} (hp : 7 / 8 < p)
    (hp1 : p < 1) (hq : 0 < q)
    (_hlow : Real.sqrt (Real.log 2 / (12 * ((n : ℝ) - (m : ℝ)) * p * (1 - p))) ≤
      xi * R / ((m : ℝ) * p * q * eps))
    (hhigh : xi * R / ((m : ℝ) * p * q * eps) ≤ (Real.sqrt (2 * (1 - p)))⁻¹ - 2) :
    let σs := xi * R / ((m : ℝ) * p * q * eps)
    erRelayIdentityEpsilonPaper R xi eps n m p q
      (erBernsteinRadiusPaper n m p σs (erBernsteinDelta' n m p σs)) ≤
      (xi * R / (2 * (m : ℝ) * p * q)) *
        (((n : ℝ) - (m : ℝ)) * p * σs ^ 2 *
          (1 - 2 * σs * (σs + 2) * (1 - p))) ^ (-(1 / 2 : ℝ)) := by
  intro σs
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp0 : 0 < p := by linarith
  have hσs : 0 < σs := by simp only [σs]; positivity
  have heq := erExpectedNoiseVar_sub_erBernsteinRadiusPaper_eq hmn hp0 hp1 hσs
  have hpos := erExpectedNoiseVar_sub_erBernsteinRadius_pos hmn hp hp1 hσs hhigh
  rw [erRelayIdentityEpsilonPaper_apply]
  change (xi * R / (2 * (m : ℝ) * p * q)) *
      (Real.sqrt (erExpectedNoiseVar n m p σs -
        erBernsteinRadiusPaper n m p σs (erBernsteinDelta' n m p σs)))⁻¹ ≤ _
  rw [heq, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]

/-- Repaired residual-variance lower bound using the exact quadratic Bernstein radius
`erBernsteinRadius` at tail budget $\delta' = 2 \exp(-\frac{1}{8}(n - m)p(1 - p)\sigma_*^2)$:
for $7/8 < p < 1$ and $0 < \sigma_* \le 1$, at least half of the expected noise variance survives
concentration: $\zeta_j^{\circ} - r \ge \frac{1}{2}(n - m)p\sigma_*^2$. -/
theorem erExpectedNoiseVar_sub_erBernsteinRadius_ge {n m : ℕ} (hmn : m < n) {p σ : ℝ}
    (hp : 7 / 8 < p) (hp1 : p < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    let L := (1 / 8 : ℝ) * ((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 2
    ((n : ℝ) - (m : ℝ)) * p * σ ^ 2 / 2 ≤
      erExpectedNoiseVar n m p σ - erBernsteinRadius n m p σ (2 * Real.exp (-L)) := by
  intro L
  have hmnR : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hLpos : 0 < L := by simp only [L]; positivity
  have hlog : Real.log (2 / (2 * Real.exp (-L))) = L := by
    have hdiv : 2 / (2 * Real.exp (-L)) = Real.exp L := by rw [Real.exp_neg]; field_simp
    rw [hdiv, Real.log_exp]
  rw [erExpectedNoiseVar_apply, erBernsteinRadius_apply, bernsteinRadius_apply, hlog]
  have hσsq1 : σ ^ 2 ≤ 1 := by nlinarith
  have hvar : 2 * (((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 4) / L = 16 * σ ^ 2 := by
    simp only [L]; field_simp [hmnR.ne', hp0.ne', h1p.ne', hσ0.ne']; ring
  rw [hvar]
  have hrad_le : Real.sqrt ((σ ^ 2) ^ 2 / 9 + 16 * σ ^ 2) ≤ (13 / 3 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : (σ ^ 2) ^ 2 / 9 ≤ 1 / 9 := by nlinarith [sq_nonneg σ]
    nlinarith
  have hdiv_eq :
      (σ ^ 2 / 3 + Real.sqrt ((σ ^ 2) ^ 2 / 9 + 16 * σ ^ 2)) / (1 / L) =
        (σ ^ 2 / 3 + Real.sqrt ((σ ^ 2) ^ 2 / 9 + 16 * σ ^ 2)) * L := by
    field_simp [hLpos.ne']
  have hr_le_8L :
      (σ ^ 2 / 3 + Real.sqrt ((σ ^ 2) ^ 2 / 9 + 16 * σ ^ 2)) / (1 / L) ≤ 8 * L := by
    rw [hdiv_eq]
    nlinarith
  have h8L : 8 * L = ((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 2 := by simp only [L]; ring
  have h1p_half : 1 - p ≤ 1 / 2 := by linarith
  have hhalf :
      ((n : ℝ) - (m : ℝ)) * p * (1 - p) * σ ^ 2 ≤ ((n : ℝ) - (m : ℝ)) * p * σ ^ 2 / 2 := by
    have : 0 ≤ ((n : ℝ) - (m : ℝ)) * p * σ ^ 2 := by positivity
    nlinarith
  linarith

/-- Repaired Erdős–Rényi central node-identity privacy bound: with the exact quadratic Bernstein
radius `erBernsteinRadius` and variance-shifted leakage `erRelayIdentityEpsilonRepaired`,
when $7/8 < p < 1$, $0 < \sigma_* \le 1$, and $(n - m) p \ge 4$,
$$\epsilon_{ij}^{(p,\mathrm{rep})} \le
\frac{\xi R}{2 m p q \sqrt{\frac{1}{2}(n - m) p \sigma_*^2}} +
\frac{d}{2}\log\!\left(\frac{(n - m)p}{(n - m)p - 2}\right).$$ -/
theorem erRelayIdentityEpsilonRepaired_le (d : ℕ) {R xi eps : ℝ} (hR : 0 < R) (hxi : 0 < xi)
    (heps : 0 < eps) {n m : ℕ} (hm : 0 < m) (hmn : m < n) {p q : ℝ} (hp : 7 / 8 < p)
    (hp1 : p < 1) (hq : 0 < q)
    (hσ1 : xi * R / ((m : ℝ) * p * q * eps) ≤ 1)
    (hnmp : 4 ≤ ((n : ℝ) - (m : ℝ)) * p) :
    let σs := xi * R / ((m : ℝ) * p * q * eps)
    let L := (1 / 8 : ℝ) * ((n : ℝ) - (m : ℝ)) * p * (1 - p) * σs ^ 2
    erRelayIdentityEpsilonRepaired d R xi eps n m p q
      (erBernsteinRadius n m p σs (2 * Real.exp (-L))) ≤
      (xi * R / (2 * (m : ℝ) * p * q)) *
        (Real.sqrt (((n : ℝ) - (m : ℝ)) * p * σs ^ 2 / 2))⁻¹ +
        ((d : ℝ) / 2) *
          Real.log ((((n : ℝ) - (m : ℝ)) * p) / (((n : ℝ) - (m : ℝ)) * p - 2)) := by
  intro σs L
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp0 : 0 < p := by linarith
  have hσs : 0 < σs := by simp only [σs]; positivity
  have hres_ge := erExpectedNoiseVar_sub_erBernsteinRadius_ge hmn hp hp1 hσs hσ1
  dsimp only at hres_ge
  set z := erExpectedNoiseVar n m p σs - erBernsteinRadius n m p σs (2 * Real.exp (-L))
  have hv_half : 0 < ((n : ℝ) - (m : ℝ)) * p * σs ^ 2 / 2 := by positivity
  have hz_pos : 0 < z := lt_of_lt_of_le hv_half hres_ge
  have hz_sub_ge : (((n : ℝ) - (m : ℝ)) * p - 2) * σs ^ 2 / 2 ≤ z - σs ^ 2 := by linarith
  have hz_sub_pos : 0 < z - σs ^ 2 := by
    have : 0 < (((n : ℝ) - (m : ℝ)) * p - 2) * σs ^ 2 / 2 := by nlinarith [sq_pos_of_pos hσs]
    linarith
  rw [erRelayIdentityEpsilonRepaired_apply, erRelayIdentityEpsilonPaper_apply]
  dsimp only
  have hterm1 :
      (xi * R / (2 * (m : ℝ) * p * q)) * (Real.sqrt z)⁻¹ ≤
        (xi * R / (2 * (m : ℝ) * p * q)) *
          (Real.sqrt (((n : ℝ) - (m : ℝ)) * p * σs ^ 2 / 2))⁻¹ := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (Real.sqrt_pos.mpr hv_half) (Real.sqrt_le_sqrt hres_ge)
  have hratio_le :
      z / (z - σs ^ 2) ≤ (((n : ℝ) - (m : ℝ)) * p) / (((n : ℝ) - (m : ℝ)) * p - 2) := by
    rw [div_le_div_iff₀ hz_sub_pos (by linarith)]
    nlinarith [sq_pos_of_pos hσs]
  have hlog_le :
      Real.log (z / (z - σs ^ 2)) ≤
        Real.log ((((n : ℝ) - (m : ℝ)) * p) / (((n : ℝ) - (m : ℝ)) * p - 2)) :=
    Real.log_le_log (div_pos hz_pos hz_sub_pos) hratio_le
  have hterm2 :
      ((d : ℝ) / 2) * Real.log (z / (z - σs ^ 2)) ≤
        ((d : ℝ) / 2) *
          Real.log ((((n : ℝ) - (m : ℝ)) * p) / (((n : ℝ) - (m : ℝ)) * p - 2)) :=
    mul_le_mul_of_nonneg_left hlog_le (by positivity)
  linarith

/-- Asymptotic $\mathcal{O}(1/(m\sqrt{n - m}))$ scaling of the repaired Erdős–Rényi central
node-identity privacy leakage (Section V-B and Appendix G, eq. 1588): for $1 \le m$,
$7/8 < p < 1$, $0 < \sigma_* \le 1$, and $(n - m)p \ge 16m^2$,
$$\epsilon_{ij}^{(p,\mathrm{rep})} \le
\frac{C}{m \sqrt{n - m}}, \qquad
C = \frac{\xi R}{2 p q \sigma_* \sqrt{p / 2}} + d.$$ -/
theorem erRelayIdentityEpsilonRepaired_asymptotic_le (d : ℕ) {R xi eps : ℝ} (hR : 0 < R)
    (hxi : 0 < xi) (heps : 0 < eps) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {p q : ℝ}
    (hp : 7 / 8 < p) (hp1 : p < 1) (hq : 0 < q)
    (hσ1 : xi * R / ((m : ℝ) * p * q * eps) ≤ 1)
    (hlarge : 16 * (m : ℝ) ^ 2 ≤ ((n : ℝ) - (m : ℝ)) * p) :
    let σs := xi * R / ((m : ℝ) * p * q * eps)
    let L := (1 / 8 : ℝ) * ((n : ℝ) - (m : ℝ)) * p * (1 - p) * σs ^ 2
    erRelayIdentityEpsilonRepaired d R xi eps n m p q
      (erBernsteinRadius n m p σs (2 * Real.exp (-L))) ≤
      ((xi * R / (2 * p * q * σs * Real.sqrt (p / 2))) + (d : ℝ)) /
        ((m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ))) := by
  intro σs L
  have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmR : (0 : ℝ) < (m : ℝ) := by linarith
  have hmnR : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hp0 : 0 < p := by linarith
  have hσs : 0 < σs := by simp only [σs]; positivity
  have hm_sq_ge : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hnmp4 : 4 ≤ ((n : ℝ) - (m : ℝ)) * p := by linarith
  have hbase := erRelayIdentityEpsilonRepaired_le d hR hxi heps hm0 hmn hp hp1 hq hσ1 hnmp4
  dsimp only at hbase
  have hsqrt_prod :
      Real.sqrt (((n : ℝ) - (m : ℝ)) * p * σs ^ 2 / 2) =
        σs * Real.sqrt (p / 2) * Real.sqrt ((n : ℝ) - (m : ℝ)) := by
    have hrearr :
        ((n : ℝ) - (m : ℝ)) * p * σs ^ 2 / 2 = σs ^ 2 * ((p / 2) * ((n : ℝ) - (m : ℝ))) := by ring
    rw [hrearr, Real.sqrt_mul (sq_nonneg σs), Real.sqrt_sq hσs.le,
      Real.sqrt_mul (by positivity), mul_assoc]
  have hterm1_eq :
      (xi * R / (2 * (m : ℝ) * p * q)) *
        (Real.sqrt (((n : ℝ) - (m : ℝ)) * p * σs ^ 2 / 2))⁻¹ =
        (xi * R / (2 * p * q * σs * Real.sqrt (p / 2))) /
          ((m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ))) := by
    rw [hsqrt_prod]
    field_simp [hmR.ne', hp0.ne', hq.ne', hσs.ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < p / 2)).ne',
      (Real.sqrt_pos.mpr hmnR).ne']
  have hlog_bound :
      ((d : ℝ) / 2) *
        Real.log ((((n : ℝ) - (m : ℝ)) * p) / (((n : ℝ) - (m : ℝ)) * p - 2)) ≤
        (d : ℝ) / ((m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ))) := by
    have hden_pos : 0 < ((n : ℝ) - (m : ℝ)) * p - 2 := by linarith
    have hpos_arg : 0 < (((n : ℝ) - (m : ℝ)) * p) / (((n : ℝ) - (m : ℝ)) * p - 2) :=
      div_pos (by positivity) hden_pos
    have hlog1 :
        Real.log ((((n : ℝ) - (m : ℝ)) * p) / (((n : ℝ) - (m : ℝ)) * p - 2)) ≤
          2 / (((n : ℝ) - (m : ℝ)) * p - 2) := by
      have h := Real.log_le_sub_one_of_pos hpos_arg
      have hsub :
          (((n : ℝ) - (m : ℝ)) * p) / (((n : ℝ) - (m : ℝ)) * p - 2) - 1 =
            2 / (((n : ℝ) - (m : ℝ)) * p - 2) := by
        field_simp [hden_pos.ne']; ring
      linarith
    have hden_ge : (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) ≤ ((n : ℝ) - (m : ℝ)) * p - 2 := by
      have hhalf_ge : (1 / 2 : ℝ) * (((n : ℝ) - (m : ℝ)) * p) ≤ ((n : ℝ) - (m : ℝ)) * p - 2 := by
        linarith
      have hmn_le : (n : ℝ) - (m : ℝ) ≤ 2 * (((n : ℝ) - (m : ℝ)) * p) := by nlinarith
      have hstep1 :
          (m : ℝ) ^ 2 * ((n : ℝ) - (m : ℝ)) ≤ 2 * (m : ℝ) ^ 2 * (((n : ℝ) - (m : ℝ)) * p) := by
        have := mul_le_mul_of_nonneg_left hmn_le (sq_nonneg (m : ℝ))
        exact le_of_le_of_eq this (by ring)
      have hsq_le :
          ((m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ))) ^ 2 ≤ (((n : ℝ) - (m : ℝ)) * p - 2) ^ 2 := by
        calc
          ((m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ))) ^ 2
              = (m : ℝ) ^ 2 * (Real.sqrt ((n : ℝ) - (m : ℝ))) ^ 2 := by ring
          _ = (m : ℝ) ^ 2 * ((n : ℝ) - (m : ℝ)) := by rw [Real.sq_sqrt hmnR.le]
          _ ≤ 2 * (m : ℝ) ^ 2 * (((n : ℝ) - (m : ℝ)) * p) := hstep1
          _ ≤ (1 / 8 : ℝ) * (((n : ℝ) - (m : ℝ)) * p) ^ 2 := by nlinarith
          _ ≤ ((1 / 2 : ℝ) * (((n : ℝ) - (m : ℝ)) * p)) ^ 2 := by nlinarith
          _ ≤ (((n : ℝ) - (m : ℝ)) * p - 2) ^ 2 := by nlinarith
      calc
        (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ))
            = Real.sqrt (((m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ))) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((((n : ℝ) - (m : ℝ)) * p - 2) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = ((n : ℝ) - (m : ℝ)) * p - 2 := Real.sqrt_sq hden_pos.le
    have hdiv_le :
        2 / (((n : ℝ) - (m : ℝ)) * p - 2) ≤
          2 / ((m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hmR (Real.sqrt_pos.mpr hmnR)) hden_ge
    have hmul_d :
        ((d : ℝ) / 2) * Real.log ((((n : ℝ) - (m : ℝ)) * p) / (((n : ℝ) - (m : ℝ)) * p - 2)) ≤
          ((d : ℝ) / 2) * (2 / ((m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)))) :=
      mul_le_mul_of_nonneg_left (hlog1.trans hdiv_le) (by positivity)
    have hmul_eq :
        ((d : ℝ) / 2) * (2 / ((m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)))) =
          (d : ℝ) / ((m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ))) := by
      field_simp [hmR.ne', (Real.sqrt_pos.mpr hmnR).ne']
    linarith
  rw [add_div]
  linarith

end Papers.arxiv_2406_03766
