module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Waqas Bin Hamed, Hans De
   Sterck, "Sum-of-norms regularized Nonnegative Matrix Factorization", arXiv:2407.00706 (v2),
   https://arxiv.org/abs/2407.00706v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_00706.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proximal Operators and Proximal Average for SON-NMF

Formalization of the proximal average framework and closed-form proximal operators used in
Section 4 ("Algorithm for solving $\mathrm{SON}_{2,1}$-NMF") of Ang, Bin Hamed, and De Sterck.
All results are proved under standard Lean axioms.

## Main declarations

- `moreauEnv`, `proxOp`, `coe_moreauEnv_eq_iInf`, `eq_proxOp_iff`: Moreau–Yosida
  envelope $\mathrm{M}_f^\mu(\mathbf{v})$ and proximal operator $\mathrm{P}_f^\mu(\mathbf{v})$
  for extended-real closed proper convex functions $f : \mathbb{R}^m \to \overline{\mathbb{R}}$
  (`VariationalAnalysis.InGamma0`).
- `moreauEnv_proximalAverage`, `proxOp_proximalAverage`, `weightedSumFn`, `finiteProxAvg`,
  `finiteProxAvg_le_weightedSumFn`, `weightedSumFn_sub_finiteProxAvg_le`, `moreauEnv_finiteProxAvg`,
  `two_eps_minimizer_of_eps_minimizer_proxAvg`: proximal average $A$ on $\Gamma_0(\mathbb{R}^m)$,
  its Moreau envelope and proximal operator identities, sandwich bounds
  $0 \le \psi - A \le \frac{\mu}{2}\sum_i \alpha_i M_i^2$, and the $2\varepsilon$-solution
  guarantee for $\phi + \psi$.
- `proxOp_smul`: positive scaling rule $\mathrm{P}_{\nu \psi}^\mu = \mathrm{P}_\psi^{\nu \mu}$
  on $\Gamma_0(\mathbb{R}^m)$.
- `proxOp_norm_sub`, `proxOp_norm_sub_of_norm_le`, `proxOp_norm_sub_of_lt_norm`: closed-form
  proximal operator of the shifted Euclidean norm
  $\mathbf{x} \mapsto \|\mathbf{x} - \mathbf{c}\|_2$.
- `realMedian`, `proxOp_negPartL1`, `proxOp_negPartL1_eq_median`: closed-form coordinatewise
  median formula for $\mathrm{P}_{\mu \|\max\{-\cdot, \mathbf{0}\}\|_1}^1(\mathbf{v})$.

## Source correspondence

- `main.tex` (`arXiv:2407.00706v2`):
  - Section 4.1 ("Proximal average"), Eq. (8): `moreauEnv`, `proxOp`,
    `coe_moreauEnv_eq_iInf`, `moreauEnv_eq_sInf`, `eq_proxOp_iff`.
  - Section 4.1, Eq. `(#)`, Algorithm 2, and sandwich bound: `moreauEnv_proximalAverage`,
    `proxOp_proximalAverage`, `weightedSumFn`, `finiteProxAvg`, `finiteProxAvg_le_weightedSumFn`,
    `weightedSumFn_sub_finiteProxAvg_le`, `moreauEnv_finiteProxAvg`, `proxOp_finiteProxAvg`,
    `two_eps_minimizer_of_eps_minimizer_proxAvg`.
  - Section 4.2 ("Update on w"), Lemma 5 (Scaling): `proxOp_smul`.
  - Section 4.2, Lemma 6 (Proximal operator of $\|\mathbf{x} - \mathbf{c}\|_2$):
    `proxOp_norm_sub`, `proxOp_norm_sub_of_norm_le`, `proxOp_norm_sub_of_lt_norm`.
  - Section 4.2, Lemma 7 (Proximal operator of $\mu \|\max\{-\mathbf{x}, \mathbf{0}\}\|_1$):
    `realMedian`, `proxOp_negPartL1`, `proxOp_negPartL1_eq_median`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_00706

/-! ### Proximal Operator and Moreau–Yosida Envelope -/

/-- Moreau–Yosida envelope
$\mathrm{M}_f^\mu(\mathbf{v}) = \inf_{\boldsymbol{\xi}} \bigl(f(\boldsymbol{\xi}) +
\frac{1}{2\mu}\|\boldsymbol{\xi} - \mathbf{v}\|_2^2\bigr)$ for an extended-real function
$f : \mathbb{R}^m \to \overline{\mathbb{R}}$ and step size $\mu > 0$ (Eq. (8)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def moreauEnv {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  TauCeti.moreauEnvelope f (Real.toNNReal μ) v

theorem moreauEnv_def {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    moreauEnv f μ v = TauCeti.moreauEnvelope f (Real.toNNReal μ) v := rfl

/-- Proximal operator
$\mathrm{P}_f^\mu(\mathbf{v}) = \arg\min_{\boldsymbol{\xi}} \bigl(f(\boldsymbol{\xi}) +
\frac{1}{2\mu}\|\boldsymbol{\xi} - \mathbf{v}\|_2^2\bigr)$ for an extended-real function
$f : \mathbb{R}^m \to \overline{\mathbb{R}}$ and step size $\mu > 0$ (Eq. (8)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def proxOp {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  TauCeti.proximalMap f (Real.toNNReal μ) v

theorem proxOp_def {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    proxOp f μ v = TauCeti.proximalMap f (Real.toNNReal μ) v := rfl

private lemma convex_epigraph_coe_of_convexOn {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | ((f p.1 : EReal) ≤ (p.2 : EReal))} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  have hconv := hf.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hconv
  calc f (a • p.1 + b • q.1)
      ≤ a * f p.1 + b * f q.1 := hconv
    _ ≤ a * p.2 + b * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

private lemma lowerSemicontinuous_coe_of_continuous {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Continuous f) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin m) ↦ (f x : EReal)) :=
  (continuous_coe_real_ereal.comp hf).lowerSemicontinuous

/-- Every finite-valued convex continuous function on $\mathbb{R}^m$ belongs to $\Gamma_0$. -/
theorem inGamma0_coe_of_convexOn_continuous {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) :
    VariationalAnalysis.InGamma0 (fun x : EuclideanSpace ℝ (Fin m) ↦ (f x : EReal)) :=
  ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    lowerSemicontinuous_coe_of_continuous hf_cont,
    convex_epigraph_coe_of_convexOn hf_conv⟩

private lemma isProper_of_inGamma0 {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : VariationalAnalysis.InGamma0 f) : TauCeti.IsProper f :=
  TauCeti.isProper_iff.mpr ⟨hf.ne_bot, hf.exists_ne_top⟩

/-- The proximal point always lies in the effective domain of $f \in \Gamma_0(\mathbb{R}^m)$. -/
theorem apply_proxOp_ne_top {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin m)) :
    f (proxOp f μ v) ≠ ⊤ := by
  have hτ : 0 < Real.toNNReal μ := Real.toNNReal_pos.mpr hμ
  exact TauCeti.apply_proximalMap_ne_top (isProper_of_inGamma0 hf)
    hf.convex_epigraph hf.lowerSemicontinuous hτ v

/-- Attainment identity for the Moreau–Yosida envelope at the proximal point for
$f \in \Gamma_0(\mathbb{R}^m)$:
$\mathrm{M}_f^\mu(\mathbf{v}) = f(\mathrm{P}_f^\mu(\mathbf{v})) +
\frac{1}{2\mu}\|\mathrm{P}_f^\mu(\mathbf{v}) - \mathbf{v}\|_2^2$. -/
theorem moreauEnv_eq_toReal_add_div {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin m)) :
    moreauEnv f μ v = (f (proxOp f μ v)).toReal + (1 / (2 * μ)) * ‖proxOp f μ v - v‖ ^ 2 := by
  have hτ : 0 < Real.toNNReal μ := Real.toNNReal_pos.mpr hμ
  have h := TauCeti.moreauEnvelope_eq_toReal_add_div (isProper_of_inGamma0 hf)
    hf.convex_epigraph hf.lowerSemicontinuous hτ v
  rw [moreauEnv_def, proxOp_def, h, Real.coe_toNNReal μ hμ.le, norm_sub_rev]
  ring

/-- Global extended-real upper bound
$\mathrm{M}_f^\mu(\mathbf{v}) \le f(\boldsymbol{\xi}) +
\frac{1}{2\mu}\|\boldsymbol{\xi} - \mathbf{v}\|_2^2$ for all $\boldsymbol{\xi} \in \mathbb{R}^m$
and $f \in \Gamma_0(\mathbb{R}^m)$. -/
theorem coe_moreauEnv_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {μ : ℝ} (hμ : 0 < μ)
    (v xi : EuclideanSpace ℝ (Fin m)) :
    ((moreauEnv f μ v : ℝ) : EReal) ≤
      f xi + (((1 / (2 * μ)) * ‖xi - v‖ ^ 2 : ℝ) : EReal) := by
  have hτ : 0 < Real.toNNReal μ := Real.toNNReal_pos.mpr hμ
  have hcoe : ((moreauEnv f μ v : ℝ) : EReal) = TauCeti.moreauYosida f (Real.toNNReal μ) v :=
    TauCeti.coe_moreauEnvelope_eq_moreauYosida (isProper_of_inGamma0 hf)
      hf.convex_epigraph hf.lowerSemicontinuous hτ v
  rw [hcoe]
  have hle := TauCeti.moreauYosida_le f (Real.toNNReal μ) (edist_ne_top v xi)
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev,
    Real.coe_toNNReal μ hμ.le] at hle
  simpa only [one_div_mul_eq_div] using hle

/-- Real-valued upper bound $\mathrm{M}_f^\mu(\mathbf{v}) \le f(\boldsymbol{\xi}) +
\frac{1}{2\mu}\|\boldsymbol{\xi} - \mathbf{v}\|_2^2$ whenever $f(\boldsymbol{\xi}) \ne +\infty$. -/
theorem moreauEnv_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {μ : ℝ} (hμ : 0 < μ)
    (v xi : EuclideanSpace ℝ (Fin m)) (hxi : f xi ≠ ⊤) :
    moreauEnv f μ v ≤ (f xi).toReal + (1 / (2 * μ)) * ‖xi - v‖ ^ 2 := by
  have hτ : 0 < Real.toNNReal μ := Real.toNNReal_pos.mpr hμ
  have h := TauCeti.moreauEnvelope_le_toReal_add_div (isProper_of_inGamma0 hf)
    hf.convex_epigraph hf.lowerSemicontinuous hτ v (z := xi) hxi
  rw [moreauEnv_def]
  rw [Real.coe_toNNReal μ hμ.le, norm_sub_rev, ← one_div_mul_eq_div] at h
  exact h

/-- Real-valued upper bound specialized to finite-valued convex continuous functions. -/
theorem moreauEnv_coe_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {μ : ℝ} (hμ : 0 < μ)
    (v xi : EuclideanSpace ℝ (Fin m)) :
    moreauEnv (fun x ↦ (f x : EReal)) μ v ≤ f xi + (1 / (2 * μ)) * ‖xi - v‖ ^ 2 := by
  have h := moreauEnv_le (inGamma0_coe_of_convexOn_continuous hf_conv hf_cont) hμ v xi
    (EReal.coe_ne_top _)
  simpa only [EReal.toReal_coe] using h

/-- Extended-real variational infimum formula (Eq. (8)) for
$f \in \Gamma_0(\mathbb{R}^m)$:
$\mathrm{M}_f^\mu(\mathbf{v}) = \inf_{\boldsymbol{\xi} \in \mathbb{R}^m}
\bigl(f(\boldsymbol{\xi}) + \frac{1}{2\mu}\|\boldsymbol{\xi} - \mathbf{v}\|_2^2\bigr)$. -/
theorem coe_moreauEnv_eq_iInf {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ((moreauEnv f μ v : ℝ) : EReal) =
      ⨅ xi : EuclideanSpace ℝ (Fin m), f xi + (((1 / (2 * μ)) * ‖xi - v‖ ^ 2 : ℝ) : EReal) := by
  refine le_antisymm (le_iInf fun xi ↦ coe_moreauEnv_le hf hμ v xi) ?_
  have hle := iInf_le (fun xi : EuclideanSpace ℝ (Fin m) ↦
    f xi + (((1 / (2 * μ)) * ‖xi - v‖ ^ 2 : ℝ) : EReal)) (proxOp f μ v)
  have hcoe_f : ((f (proxOp f μ v)).toReal : EReal) = f (proxOp f μ v) :=
    EReal.coe_toReal (apply_proxOp_ne_top hf hμ v) (hf.ne_bot _)
  have h_att : ((moreauEnv f μ v : ℝ) : EReal) =
      f (proxOp f μ v) + (((1 / (2 * μ)) * ‖proxOp f μ v - v‖ ^ 2 : ℝ) : EReal) := by
    rw [moreauEnv_eq_toReal_add_div hf hμ v, EReal.coe_add, hcoe_f]
  exact h_att ▸ hle

/-- Real-valued variational infimum formula (Eq. (8)) for finite convex continuous
functions. -/
theorem moreauEnv_eq_sInf {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin m)) :
    moreauEnv (fun x ↦ (f x : EReal)) μ v =
      sInf (Set.range fun xi : EuclideanSpace ℝ (Fin m) ↦ f xi + (1 / (2 * μ)) * ‖xi - v‖ ^ 2) := by
  have hg0 := inGamma0_coe_of_convexOn_continuous hf_conv hf_cont
  have hbdd : BddBelow (Set.range fun xi : EuclideanSpace ℝ (Fin m) ↦
      f xi + (1 / (2 * μ)) * ‖xi - v‖ ^ 2) :=
    ⟨moreauEnv (fun x ↦ (f x : EReal)) μ v,
      Set.forall_mem_range.mpr fun xi ↦ moreauEnv_coe_le hf_conv hf_cont hμ v xi⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf (Set.range_nonempty _)
      (Set.forall_mem_range.mpr fun xi ↦ moreauEnv_coe_le hf_conv hf_cont hμ v xi)
  · rw [moreauEnv_eq_toReal_add_div hg0 hμ v, EReal.toReal_coe]
    exact csInf_le hbdd ⟨proxOp (fun x ↦ (f x : EReal)) μ v, rfl⟩

/-- Global optimality characterization of the proximal operator (Eq. (8)) for
$f \in \Gamma_0(\mathbb{R}^m)$:
$\mathbf{p} = \mathrm{P}_f^\mu(\mathbf{v})$ if and only if
$f(\mathbf{p}) + \frac{1}{2\mu}\|\mathbf{p} - \mathbf{v}\|_2^2 \le f(\boldsymbol{\xi}) +
\frac{1}{2\mu}\|\boldsymbol{\xi} - \mathbf{v}\|_2^2$ for all $\boldsymbol{\xi} \in \mathbb{R}^m$. -/
theorem eq_proxOp_iff {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {μ : ℝ} (hμ : 0 < μ)
    {v p : EuclideanSpace ℝ (Fin m)} :
    p = proxOp f μ v ↔
      ∀ xi : EuclideanSpace ℝ (Fin m),
        f p + (((1 / (2 * μ)) * ‖p - v‖ ^ 2 : ℝ) : EReal) ≤
          f xi + (((1 / (2 * μ)) * ‖xi - v‖ ^ 2 : ℝ) : EReal) := by
  have hτ : 0 < Real.toNNReal μ := Real.toNNReal_pos.mpr hμ
  rw [proxOp_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_of_inGamma0 hf)
    hf.convex_epigraph hf.lowerSemicontinuous hτ, TauCeti.mem_moreauYosidaResolvent_iff]
  refine ⟨fun h xi ↦ ?_, fun h ↦ ⟨edist_ne_top v p, fun xi _ ↦ ?_⟩⟩
  · have hxi := h.2 xi (edist_ne_top v xi)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm,
      norm_sub_rev v p, norm_sub_rev v xi, Real.coe_toNNReal μ hμ.le] at hxi
    simpa only [one_div_mul_eq_div] using hxi
  · rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm,
      norm_sub_rev v p, norm_sub_rev v xi, Real.coe_toNNReal μ hμ.le]
    simpa only [one_div_mul_eq_div] using h xi

/-- Real-valued optimality characterization of `proxOp` for finite convex continuous functions. -/
theorem eq_proxOp_coe_iff {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {μ : ℝ} (hμ : 0 < μ)
    {v p : EuclideanSpace ℝ (Fin m)} :
    p = proxOp (fun x ↦ (f x : EReal)) μ v ↔
      ∀ xi : EuclideanSpace ℝ (Fin m),
        f p + (1 / (2 * μ)) * ‖p - v‖ ^ 2 ≤ f xi + (1 / (2 * μ)) * ‖xi - v‖ ^ 2 := by
  rw [eq_proxOp_iff (inGamma0_coe_of_convexOn_continuous hf_conv hf_cont) hμ]
  refine forall_congr' fun xi ↦ ?_
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- Minimizing property of `proxOp f μ v` against every candidate point $\boldsymbol{\xi}$ for
$f \in \Gamma_0(\mathbb{R}^m)$. -/
theorem proxOp_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {μ : ℝ} (hμ : 0 < μ)
    (v xi : EuclideanSpace ℝ (Fin m)) :
    f (proxOp f μ v) + (((1 / (2 * μ)) * ‖proxOp f μ v - v‖ ^ 2 : ℝ) : EReal) ≤
      f xi + (((1 / (2 * μ)) * ‖xi - v‖ ^ 2 : ℝ) : EReal) :=
  (eq_proxOp_iff hf hμ).mp rfl xi

/-- Real-valued minimizing property of `proxOp` for finite convex continuous functions. -/
theorem proxOp_coe_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {μ : ℝ} (hμ : 0 < μ)
    (v xi : EuclideanSpace ℝ (Fin m)) :
    f (proxOp (fun x ↦ (f x : EReal)) μ v) +
        (1 / (2 * μ)) * ‖proxOp (fun x ↦ (f x : EReal)) μ v - v‖ ^ 2 ≤
      f xi + (1 / (2 * μ)) * ‖xi - v‖ ^ 2 :=
  (eq_proxOp_coe_iff hf_conv hf_cont hμ).mp rfl xi

/-! ### Proximal Average Approximation and $2\varepsilon$-Suboptimality -/

/-- Weighted sum $\psi(\mathbf{x}) = \sum_{i=1}^N \alpha_i \psi_i(\mathbf{x})$
(Eq. (7)). -/
@[expose, nolint defsWithUnderscore]
def weightedSumFn {m N : ℕ} (α : Fin N → ℝ)
    (ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin N, α i * ψ i x

theorem weightedSumFn_def {m N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    weightedSumFn α ψ x = ∑ i : Fin N, α i * ψ i x := rfl

@[simp, grind =]
theorem weightedSumFn_apply {m N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    weightedSumFn α ψ x = ∑ i : Fin N, α i * ψ i x := rfl

/-- Finite proximal average $A(\mathbf{x})$ of $\{\psi_1, \dots, \psi_N\}$ with weights
$\alpha_i \ge 0$ ($\sum_i \alpha_i = 1$) and parameter $\mu > 0$ (Eq. `(#)`):
$$A(\mathbf{x}) = \inf \left\{ \sum_{i=1}^N \alpha_i \Bigl(\psi_i(\mathbf{y}_i) +
\frac{1}{2\mu}\|\mathbf{y}_i - \mathbf{x}\|_2^2\Bigr) :
\sum_{i=1}^N \alpha_i \mathbf{y}_i = \mathbf{x} \right\}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def finiteProxAvg {m N : ℕ} (α : Fin N → ℝ)
    (ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sInf {val : ℝ | ∃ y : Fin N → EuclideanSpace ℝ (Fin m),
    (∑ i : Fin N, α i • y i) = x ∧
      val = ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2)}

theorem finiteProxAvg_def {m N : ℕ} (α : Fin N → ℝ)
    (ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    finiteProxAvg α ψ μ x = sInf {val : ℝ | ∃ y : Fin N → EuclideanSpace ℝ (Fin m),
      (∑ i : Fin N, α i • y i) = x ∧
        val = ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2)} := rfl

/-- Euclidean variance identity: whenever $\sum_i \alpha_i = 1$ and
$\sum_i \alpha_i \mathbf{y}_i = \mathbf{x}$,
$\sum_i \alpha_i \|\mathbf{y}_i - \mathbf{x}\|_2^2 + \|\mathbf{x} - \mathbf{v}\|_2^2 =
\sum_i \alpha_i \|\mathbf{y}_i - \mathbf{v}\|_2^2$. -/
theorem sum_smul_norm_sub_sq {m N : ℕ} {α : Fin N → ℝ} (hα_sum : ∑ i : Fin N, α i = 1)
    {y : Fin N → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin m)}
    (hy : ∑ i : Fin N, α i • y i = x) (v : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin N, α i * ‖y i - x‖ ^ 2) + ‖x - v‖ ^ 2 = ∑ i : Fin N, α i * ‖y i - v‖ ^ 2 := by
  have hinner : ∑ i : Fin N, α i * ⟪y i - x, x - v⟫ = 0 := by
    have h1 : ∑ i : Fin N, α i * ⟪y i - x, x - v⟫ =
        ⟪∑ i : Fin N, α i • (y i - x), x - v⟫ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
    have h2 : ∑ i : Fin N, α i • (y i - x) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, hy, ← Finset.sum_smul, hα_sum, one_smul,
        sub_self]
    rw [h1, h2, inner_zero_left]
  have hsum_norm : ∑ i : Fin N, α i * ‖x - v‖ ^ 2 = ‖x - v‖ ^ 2 := by
    rw [← Finset.sum_mul, hα_sum, one_mul]
  have hexp : ∑ i : Fin N, α i * ‖y i - v‖ ^ 2 =
      (∑ i : Fin N, α i * ‖y i - x‖ ^ 2) +
        2 * (∑ i : Fin N, α i * ⟪y i - x, x - v⟫) +
        (∑ i : Fin N, α i * ‖x - v‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : ‖y i - v‖ ^ 2 = ‖y i - x‖ ^ 2 + 2 * ⟪y i - x, x - v⟫ + ‖x - v‖ ^ 2 := by
      rw [show y i - v = (y i - x) + (x - v) by abel, norm_add_sq_real]
    rw [hsq]
    ring
  linarith

private lemma lowerBound_finiteProxAvg_of_lipschitzWith {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    {M : Fin N → ℝ≥0} (hLip : ∀ i : Fin N, LipschitzWith (M i) (ψ i))
    {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin m))
    (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    weightedSumFn α ψ x - (μ / 2) * ∑ i : Fin N, α i * (M i : ℝ) ^ 2 ≤
      ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2) := by
  rw [weightedSumFn_apply, sub_le_iff_le_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdist : ψ i x - ψ i (y i) ≤ (M i : ℝ) * ‖y i - x‖ := by
    have hd := (hLip i).dist_le_mul x (y i)
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hd
    exact le_trans (le_abs_self _) hd
  have hsq : 0 ≤ (1 / (2 * μ)) * (‖y i - x‖ - μ * (M i : ℝ)) ^ 2 := by positivity
  have hterm : ψ i x ≤
      ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2 + (μ / 2) * (M i : ℝ) ^ 2 := by
    have hid : (1 / (2 * μ)) * ‖y i - x‖ ^ 2 + (μ / 2) * (M i : ℝ) ^ 2 -
        (M i : ℝ) * ‖y i - x‖ = (1 / (2 * μ)) * (‖y i - x‖ - μ * (M i : ℝ)) ^ 2 := by
      field_simp [hμ.ne']
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hterm (hα i)
  linarith [show α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2 + (μ / 2) * (M i : ℝ) ^ 2) =
    α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2) + α i * ((μ / 2) * (M i : ℝ) ^ 2) by ring,
    show α i * ((μ / 2) * (M i : ℝ) ^ 2) = (μ / 2) * (α i * (M i : ℝ) ^ 2) by ring]

private lemma bddBelow_finiteProxAvg_set_of_lipschitzWith {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    {M : Fin N → ℝ≥0} (hLip : ∀ i : Fin N, LipschitzWith (M i) (ψ i))
    {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin m)) :
    BddBelow {val : ℝ | ∃ y : Fin N → EuclideanSpace ℝ (Fin m),
      (∑ i : Fin N, α i • y i) = x ∧
        val = ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2)} :=
  ⟨weightedSumFn α ψ x - (μ / 2) * ∑ i : Fin N, α i * (M i : ℝ) ^ 2, by
    rintro val ⟨y, -, rfl⟩
    exact lowerBound_finiteProxAvg_of_lipschitzWith hα hLip hμ x y⟩

private lemma lowerBound_finiteProxAvg_of_convexOn {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (ψ i))
    (hψ_cont : ∀ i : Fin N, Continuous (ψ i))
    {μ : ℝ} (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin m)}
    {y : Fin N → EuclideanSpace ℝ (Fin m)} (hy : ∑ i : Fin N, α i • y i = x)
    (v : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin N, α i * moreauEnv (fun x ↦ (ψ i x : EReal)) μ v) -
        (1 / (2 * μ)) * ‖x - v‖ ^ 2 ≤
      ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2) := by
  rw [sub_le_iff_le_add]
  have hvar := sum_smul_norm_sub_sq hα_sum hy v
  have hsplit : (∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2)) +
      (1 / (2 * μ)) * ‖x - v‖ ^ 2 =
      ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - v‖ ^ 2) := by
    have h1 : ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2) =
        (∑ i : Fin N, α i * ψ i (y i)) + (1 / (2 * μ)) * ∑ i : Fin N, α i * ‖y i - x‖ ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - v‖ ^ 2) =
        (∑ i : Fin N, α i * ψ i (y i)) + (1 / (2 * μ)) * ∑ i : Fin N, α i * ‖y i - v‖ ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2]
    linear_combination (1 / (2 * μ)) * hvar
  rw [hsplit]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (moreauEnv_coe_le (hψ_conv i) (hψ_cont i) hμ v (y i)) (hα i)

private lemma bddBelow_finiteProxAvg_set_of_convexOn {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (ψ i))
    (hψ_cont : ∀ i : Fin N, Continuous (ψ i))
    {μ : ℝ} (hμ : 0 < μ) (x v : EuclideanSpace ℝ (Fin m)) :
    BddBelow {val : ℝ | ∃ y : Fin N → EuclideanSpace ℝ (Fin m),
      (∑ i : Fin N, α i • y i) = x ∧
        val = ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2)} :=
  ⟨(∑ i : Fin N, α i * moreauEnv (fun x ↦ (ψ i x : EReal)) μ v) -
      (1 / (2 * μ)) * ‖x - v‖ ^ 2, by
    rintro val ⟨y, hy, rfl⟩
    exact lowerBound_finiteProxAvg_of_convexOn hα hα_sum hψ_conv hψ_cont hμ hy v⟩

/-- Upper bound for `finiteProxAvg` from any convex combination
$\sum_i \alpha_i \mathbf{y}_i = \mathbf{x}$ whenever the candidate set is bounded below. -/
theorem finiteProxAvg_le_of_sum_smul_eq {m N : ℕ} {α : Fin N → ℝ}
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} {μ : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hbdd : BddBelow {val : ℝ | ∃ y : Fin N → EuclideanSpace ℝ (Fin m),
      (∑ i : Fin N, α i • y i) = x ∧
        val = ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2)})
    {y : Fin N → EuclideanSpace ℝ (Fin m)} (hy : ∑ i : Fin N, α i • y i = x) :
    finiteProxAvg α ψ μ x ≤ ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2) :=
  csInf_le hbdd ⟨y, hy, rfl⟩

/-- Lower bound $0 \le \psi(\mathbf{x}) - A(\mathbf{x})$ ($A(\mathbf{x}) \le \psi(\mathbf{x})$)
whenever the defining candidate set is bounded below (taking $\mathbf{y}_i = \mathbf{x}$). -/
theorem finiteProxAvg_le_weightedSumFn {m N : ℕ} {α : Fin N → ℝ} (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} {μ : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hbdd : BddBelow {val : ℝ | ∃ y : Fin N → EuclideanSpace ℝ (Fin m),
      (∑ i : Fin N, α i • y i) = x ∧
        val = ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2)}) :
    finiteProxAvg α ψ μ x ≤ weightedSumFn α ψ x := by
  have hy : ∑ i : Fin N, α i • x = x := by
    rw [← Finset.sum_smul, hα_sum, one_smul]
  have hle := finiteProxAvg_le_of_sum_smul_eq hbdd hy
  simpa [weightedSumFn_apply] using hle

/-- Lower bound $0 \le \psi(\mathbf{x}) - A(\mathbf{x})$ ($A(\mathbf{x}) \le \psi(\mathbf{x})$)
under Lipschitz continuity of each $\psi_i$ (Section 4.1, line 853). -/
theorem finiteProxAvg_le_weightedSumFn_of_lipschitzWith {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    {M : Fin N → ℝ≥0} (hLip : ∀ i : Fin N, LipschitzWith (M i) (ψ i))
    {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin m)) :
    finiteProxAvg α ψ μ x ≤ weightedSumFn α ψ x :=
  finiteProxAvg_le_weightedSumFn hα_sum
    (bddBelow_finiteProxAvg_set_of_lipschitzWith hα hLip hμ x)

/-- Upper approximation bound
$\psi(\mathbf{x}) - A(\mathbf{x}) \le \frac{\mu}{2}\sum_{i=1}^N \alpha_i M_i^2$ when each
$\psi_i$ is $M_i$-Lipschitz (Section 4.1, line 853). -/
theorem weightedSumFn_sub_finiteProxAvg_le {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    {M : Fin N → ℝ≥0} (hLip : ∀ i : Fin N, LipschitzWith (M i) (ψ i))
    {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin m)) :
    weightedSumFn α ψ x - finiteProxAvg α ψ μ x ≤
      (μ / 2) * ∑ i : Fin N, α i * (M i : ℝ) ^ 2 := by
  have hne : {val : ℝ | ∃ y : Fin N → EuclideanSpace ℝ (Fin m),
      (∑ i : Fin N, α i • y i) = x ∧
        val = ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2)}.Nonempty :=
    ⟨weightedSumFn α ψ x, fun _ ↦ x, by rw [← Finset.sum_smul, hα_sum, one_smul], by
      simp [weightedSumFn_apply]⟩
  have hcs : weightedSumFn α ψ x - (μ / 2) * ∑ i : Fin N, α i * (M i : ℝ) ^ 2 ≤
      finiteProxAvg α ψ μ x := by
    refine le_csInf hne ?_
    rintro val ⟨y, -, rfl⟩
    exact lowerBound_finiteProxAvg_of_lipschitzWith hα hLip hμ x y
  linarith

private lemma sum_filter_pos_eq_one {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 0 < α i), α i = 1 := by
  rw [← hα_sum]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  have hle : α i ≤ 0 := not_lt.mp (fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
  exact le_antisymm hle (hα i)

/-- Moreau–Yosida envelope identity (Eq. `(#)`) for the extended-real proximal average of
closed, proper, convex functions $\psi_i \in \Gamma_0(\mathbb{R}^m)$:
$\mathrm{M}_A^\mu(\mathbf{v}) = \sum_{i=1}^N \alpha_i \mathrm{M}_{\psi_i}^\mu(\mathbf{v})$. -/
theorem moreauEnv_proximalAverage {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : ∀ i : Fin N, VariationalAnalysis.InGamma0 (ψ i))
    {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin m)) :
    moreauEnv
      (VariationalAnalysis.proximalAverage (Finset.univ.filter fun i : Fin N ↦ 0 < α i)
        ψ α μ) μ v =
      ∑ i : Fin N, α i * moreauEnv (ψ i) μ v := by
  have hα_s := sum_filter_pos_eq_one hα hα_sum
  have hτ_eq : (⟨μ, hμ.le⟩ : ℝ≥0) = Real.toNNReal μ := by
    ext; simp [Real.coe_toNNReal _ hμ.le]
  rw [moreauEnv_def, TauCeti.moreauEnvelope_def, ← hτ_eq,
    VariationalAnalysis.toReal_moreauYosida_proximalAverage
      (fun i _ ↦ hψ i) (fun i _ ↦ hα i) hα_s hμ v]
  have hterm (i : Fin N) :
      (TauCeti.moreauYosida (ψ i) ⟨μ, hμ.le⟩ v).toReal = moreauEnv (ψ i) μ v := by
    rw [moreauEnv_def, TauCeti.moreauEnvelope_def, hτ_eq]
  simp_rw [hterm]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  have h0 : α i = 0 := le_antisymm
    (not_lt.mp (fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))) (hα i)
  simp [h0]

/-- Algorithm 2 (line 836) proximal operator identity for the
extended-real proximal average of $\psi_i \in \Gamma_0(\mathbb{R}^m)$:
$\mathrm{P}_A^\mu(\mathbf{v}) = \sum_{i=1}^N \alpha_i \mathrm{P}_{\psi_i}^\mu(\mathbf{v})$. -/
theorem proxOp_proximalAverage {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : ∀ i : Fin N, VariationalAnalysis.InGamma0 (ψ i))
    {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin m)) :
    proxOp
      (VariationalAnalysis.proximalAverage (Finset.univ.filter fun i : Fin N ↦ 0 < α i)
        ψ α μ) μ v =
      ∑ i : Fin N, α i • proxOp (ψ i) μ v := by
  let s : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ 0 < α i
  have hα_s := sum_filter_pos_eq_one hα hα_sum
  have hτ_eq : (⟨μ, hμ.le⟩ : ℝ≥0) = Real.toNNReal μ := by
    ext; simp [Real.coe_toNNReal _ hμ.le]
  have hτ_pos : 0 < (⟨μ, hμ.le⟩ : ℝ≥0) := NNReal.coe_pos.mp hμ
  have hp_g := VariationalAnalysis.inGamma0_proximalAverage
    (fun i _ ↦ hψ i) (fun i _ ↦ hα i) hα_s hμ
  have hp_mem := VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent
    hp_g.isProperPotential hp_g.convex_epigraph hp_g.lowerSemicontinuous hτ_pos v
  have hp_eq : TauCeti.proximalMap
      (VariationalAnalysis.proximalAverage s ψ α μ) ⟨μ, hμ.le⟩ v =
      VariationalAnalysis.proximalOp
        (VariationalAnalysis.proximalAverage s ψ α μ) ⟨μ, hμ.le⟩ v :=
    ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      (isProper_of_inGamma0 hp_g) hp_g.convex_epigraph hp_g.lowerSemicontinuous hτ_pos).mpr
      hp_mem).symm
  have h_each (i : Fin N) :
      VariationalAnalysis.proximalOp (ψ i) ⟨μ, hμ.le⟩ v = proxOp (ψ i) μ v := by
    have h1 := VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent
      (hψ i).isProperPotential (hψ i).convex_epigraph (hψ i).lowerSemicontinuous hτ_pos v
    rw [proxOp_def, ← hτ_eq]
    exact (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      (isProper_of_inGamma0 (hψ i)) (hψ i).convex_epigraph (hψ i).lowerSemicontinuous
      hτ_pos).mpr h1
  rw [proxOp_def, ← hτ_eq, hp_eq,
    VariationalAnalysis.proximalOp_proximalAverage (fun i _ ↦ hψ i) (fun i _ ↦ hα i) hα_s hμ v]
  simp_rw [h_each]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  have h0 : α i = 0 := le_antisymm
    (not_lt.mp (fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))) (hα i)
  simp [h0]

/-- Bridge identifying the real-valued `finiteProxAvg` with the canonical extended-real
`VariationalAnalysis.proximalAverage` restricted to the positive-weight support
$\{i : \alpha_i > 0\}$. -/
theorem coe_finiteProxAvg_eq_proximalAverage {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (ψ i))
    (hψ_cont : ∀ i : Fin N, Continuous (ψ i))
    {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin m)) :
    ((finiteProxAvg α ψ μ x : ℝ) : EReal) =
      VariationalAnalysis.proximalAverage (Finset.univ.filter fun i : Fin N ↦ 0 < α i)
        (fun i z ↦ (ψ i z : EReal)) α μ x := by
  let s : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ 0 < α i
  have hα_pos : ∀ i ∈ s, 0 < α i := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hα_s := sum_filter_pos_eq_one hα hα_sum
  have hf_g0 : ∀ i ∈ s, VariationalAnalysis.InGamma0 (fun z : EuclideanSpace ℝ (Fin m) ↦
      (ψ i z : EReal)) := fun i _ ↦ inGamma0_coe_of_convexOn_continuous (hψ_conv i) (hψ_cont i)
  rw [VariationalAnalysis.proximalAverage_eq_iInf hf_g0 hα_pos hα_s hμ x]
  have hterm_eq (y : Fin N → EuclideanSpace ℝ (Fin m)) (hy_s : ∑ i ∈ s, α i • y i = x) :
      ((∑ i ∈ s, (α i : EReal) * (ψ i (y i) : EReal)) +
        (((2 * μ)⁻¹ * (∑ i ∈ s, α i * ‖y i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal)) =
      ((∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2) : ℝ) : EReal) := by
    have hy_all : ∑ i : Fin N, α i • y i = x := by
      rw [← hy_s]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have h0 : α i = 0 := le_antisymm
        (not_lt.mp (fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))) (hα i)
      simp [h0]
    have hvar := sum_smul_norm_sub_sq hα_sum hy_all 0
    simp only [sub_zero] at hvar
    have hsum_psi : (∑ i ∈ s, (α i : EReal) * (ψ i (y i) : EReal)) =
        ((∑ i : Fin N, α i * ψ i (y i) : ℝ) : EReal) := by
      have h1 : (∑ i ∈ s, (α i : EReal) * (ψ i (y i) : EReal)) =
          ((∑ i ∈ s, α i * ψ i (y i) : ℝ) : EReal) := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ih, ← EReal.coe_mul, ← EReal.coe_add]
      rw [h1, EReal.coe_eq_coe_iff]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have h0 : α i = 0 := le_antisymm
        (not_lt.mp (fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))) (hα i)
      simp [h0]
    have hsum_norm : ∑ i ∈ s, α i * ‖y i‖ ^ 2 = ∑ i : Fin N, α i * ‖y i‖ ^ 2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have h0 : α i = 0 := le_antisymm
        (not_lt.mp (fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))) (hα i)
      simp [h0]
    rw [hsum_psi, hsum_norm, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have hsplit : ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2) =
        (∑ i : Fin N, α i * ψ i (y i)) +
          (1 / (2 * μ)) * ∑ i : Fin N, α i * ‖y i - x‖ ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    congr 1
    have hdiff : ∑ i : Fin N, α i * ‖y i‖ ^ 2 - ‖x‖ ^ 2 = ∑ i : Fin N, α i * ‖y i - x‖ ^ 2 := by
      linarith
    rw [hdiff, one_div]
  have hbdd := bddBelow_finiteProxAvg_set_of_convexOn hα hα_sum hψ_conv hψ_cont hμ x x
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ le_iInf fun hy_s ↦ ?_
    rw [hterm_eq y hy_s, EReal.coe_le_coe_iff]
    have hy_all : ∑ i : Fin N, α i • y i = x := by
      rw [← hy_s]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have h0 : α i = 0 := le_antisymm
        (not_lt.mp (fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))) (hα i)
      simp [h0]
    exact finiteProxAvg_le_of_sum_smul_eq hbdd hy_all
  · have hne : {val : ℝ | ∃ y : Fin N → EuclideanSpace ℝ (Fin m),
        (∑ i : Fin N, α i • y i) = x ∧
          val = ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2)}.Nonempty :=
      ⟨weightedSumFn α ψ x, fun _ ↦ x, by rw [← Finset.sum_smul, hα_sum, one_smul],
        by simp [weightedSumFn_apply]⟩
    have h_le_all : ∀ val ∈ {val : ℝ | ∃ y : Fin N → EuclideanSpace ℝ (Fin m),
        (∑ i : Fin N, α i • y i) = x ∧
          val = ∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2)},
        (⨅ (y : Fin N → EuclideanSpace ℝ (Fin m)) (_ : ∑ i ∈ s, α i • y i = x),
          ((∑ i ∈ s, (α i : EReal) * (ψ i (y i) : EReal)) +
            (((2 * μ)⁻¹ * (∑ i ∈ s, α i * ‖y i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal))) ≤
          (val : EReal) := by
      rintro val ⟨y, hy_all, rfl⟩
      have hy_s : ∑ i ∈ s, α i • y i = x := by
        rw [← hy_all]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have h0 : α i = 0 := le_antisymm
          (not_lt.mp (fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))) (hα i)
        simp [h0]
      calc (⨅ (y' : Fin N → EuclideanSpace ℝ (Fin m)) (_ : ∑ i ∈ s, α i • y' i = x),
            ((∑ i ∈ s, (α i : EReal) * (ψ i (y' i) : EReal)) +
              (((2 * μ)⁻¹ * (∑ i ∈ s, α i * ‖y' i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal)))
          ≤ ((∑ i ∈ s, (α i : EReal) * (ψ i (y i) : EReal)) +
              (((2 * μ)⁻¹ * (∑ i ∈ s, α i * ‖y i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal)) :=
            iInf₂_le y hy_s
        _ = ((∑ i : Fin N, α i * (ψ i (y i) + (1 / (2 * μ)) * ‖y i - x‖ ^ 2) : ℝ) : EReal) :=
            hterm_eq y hy_s
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ,
        (finiteProxAvg α ψ μ x : EReal) < (r : EReal) ∧
        (r : EReal) < ⨅ (y : Fin N → EuclideanSpace ℝ (Fin m)) (_ : ∑ i ∈ s, α i • y i = x),
          ((∑ i ∈ s, (α i : EReal) * (ψ i (y i) : EReal)) +
            (((2 * μ)⁻¹ * (∑ i ∈ s, α i * ‖y i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal)) :=
      EReal.exists_between_coe_real hlt
    rw [EReal.coe_lt_coe_iff, finiteProxAvg_def] at hr1
    obtain ⟨val, hval_mem, hval_lt⟩ := exists_lt_of_csInf_lt hne hr1
    have hval_le := h_le_all val hval_mem
    have : (r : EReal) < (val : EReal) := lt_of_lt_of_le hr2 hval_le
    rw [EReal.coe_lt_coe_iff] at this
    linarith

/-- Moreau–Yosida envelope identity for the finite proximal average (Eq. `(#)`):
$\mathrm{M}_A^\mu(\mathbf{v}) = \sum_{i=1}^N \alpha_i \mathrm{M}_{\psi_i}^\mu(\mathbf{v})$. -/
theorem moreauEnv_finiteProxAvg {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (ψ i))
    (hψ_cont : ∀ i : Fin N, Continuous (ψ i))
    {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin m)) :
    moreauEnv (fun x ↦ (finiteProxAvg α ψ μ x : EReal)) μ v =
      ∑ i : Fin N, α i * moreauEnv (fun x ↦ (ψ i x : EReal)) μ v := by
  have hfn_eq : (fun x : EuclideanSpace ℝ (Fin m) ↦ (finiteProxAvg α ψ μ x : EReal)) =
      VariationalAnalysis.proximalAverage (Finset.univ.filter fun i : Fin N ↦ 0 < α i)
        (fun i z ↦ (ψ i z : EReal)) α μ :=
    funext fun x ↦ coe_finiteProxAvg_eq_proximalAverage hα hα_sum hψ_conv hψ_cont hμ x
  rw [hfn_eq]
  exact moreauEnv_proximalAverage hα hα_sum
    (fun i ↦ inGamma0_coe_of_convexOn_continuous (hψ_conv i) (hψ_cont i)) hμ v

/-- Algorithm 2 (line 836) proximal operator identity for finite
convex continuous functions:
$\mathrm{P}_A^\mu(\mathbf{v}) = \sum_{i=1}^N \alpha_i \mathrm{P}_{\psi_i}^\mu(\mathbf{v})$. -/
theorem proxOp_finiteProxAvg {m N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (ψ i))
    (hψ_cont : ∀ i : Fin N, Continuous (ψ i))
    {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin m)) :
    proxOp (fun x ↦ (finiteProxAvg α ψ μ x : EReal)) μ v =
      ∑ i : Fin N, α i • proxOp (fun x ↦ (ψ i x : EReal)) μ v := by
  have hfn_eq : (fun x : EuclideanSpace ℝ (Fin m) ↦ (finiteProxAvg α ψ μ x : EReal)) =
      VariationalAnalysis.proximalAverage (Finset.univ.filter fun i : Fin N ↦ 0 < α i)
        (fun i z ↦ (ψ i z : EReal)) α μ :=
    funext fun x ↦ coe_finiteProxAvg_eq_proximalAverage hα hα_sum hψ_conv hψ_cont hμ x
  rw [hfn_eq]
  exact proxOp_proximalAverage hα hα_sum
    (fun i ↦ inGamma0_coe_of_convexOn_continuous (hψ_conv i) (hψ_cont i)) hμ v

/-- $2\varepsilon$-suboptimality guarantee (Section 4.1, line 853): if
$\frac{\mu}{2}\sum_{i=1}^N \alpha_i M_i^2 \le \varepsilon$ and $\hat{\mathbf{x}}$ is an
$\varepsilon$-minimizer of $\phi + A$, then $\hat{\mathbf{x}}$ is a $2\varepsilon$-minimizer of
$\phi + \psi$. -/
theorem two_eps_minimizer_of_eps_minimizer_proxAvg {m N : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 ≤ α i) (hα_sum : ∑ i : Fin N, α i = 1)
    {ψ : Fin N → EuclideanSpace ℝ (Fin m) → ℝ}
    {M : Fin N → ℝ≥0} (hLip : ∀ i : Fin N, LipschitzWith (M i) (ψ i))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hμ_eps : (μ / 2) * ∑ i : Fin N, α i * (M i : ℝ) ^ 2 ≤ ε)
    {xHat : EuclideanSpace ℝ (Fin m)}
    (hxHat : ∀ x : EuclideanSpace ℝ (Fin m),
      φ xHat + finiteProxAvg α ψ μ xHat ≤ φ x + finiteProxAvg α ψ μ x + ε)
    (x : EuclideanSpace ℝ (Fin m)) :
    φ xHat + weightedSumFn α ψ xHat ≤ φ x + weightedSumFn α ψ x + 2 * ε := by
  have h1 := weightedSumFn_sub_finiteProxAvg_le hα hα_sum hLip hμ xHat
  have h2 := finiteProxAvg_le_weightedSumFn_of_lipschitzWith hα hα_sum hLip hμ x
  have h3 := hxHat x
  linarith

/-! ### Section 4.2 Closed-Form Proximal Operator Lemmas -/

private lemma ereal_mul_add_coe {ν : ℝ} (hν : 0 < ν) {a : EReal} (ha : a ≠ ⊥) (b : ℝ) :
    (ν : EReal) * (a + (b : EReal)) = (ν : EReal) * a + ((ν * b : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => exact False.elim (ha rfl)
  | top =>
    have htop : (ν : EReal) * (⊤ : EReal) = ⊤ := EReal.coe_mul_top_of_pos hν
    rw [EReal.top_add_coe, htop, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, mul_add]

/-- **Lemma 5 (Scaling, lines 905–907)**: for any extended-real closed proper convex function
$\psi \in \Gamma_0(\mathbb{R}^m)$ and $\nu > 0, \mu > 0$,
$\mathrm{P}_{\nu \psi}^\mu(\mathbf{v}) = \mathrm{P}_\psi^{\nu \mu}(\mathbf{v})$. -/
theorem proxOp_smul {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : VariationalAnalysis.InGamma0 ψ)
    {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin m)) :
    proxOp (fun x ↦ (ν : EReal) * ψ x) μ v = proxOp ψ (ν * μ) v := by
  have hνψ : VariationalAnalysis.InGamma0 (fun x ↦ (ν : EReal) * ψ x) := hψ.smul_pos hν
  symm
  rw [eq_proxOp_iff hνψ hμ]
  intro xi
  have hopt := proxOp_le hψ (mul_pos hν hμ) v xi
  have hmul := mul_le_mul_of_nonneg_left hopt (EReal.coe_nonneg.mpr hν.le)
  have hscale (z : EuclideanSpace ℝ (Fin m)) :
      (ν : EReal) * (ψ z + (((1 / (2 * (ν * μ))) * ‖z - v‖ ^ 2 : ℝ) : EReal)) =
        (ν : EReal) * ψ z + (((1 / (2 * μ)) * ‖z - v‖ ^ 2 : ℝ) : EReal) := by
    rw [ereal_mul_add_coe hν (hψ.ne_bot z)]
    congr 1
    rw [EReal.coe_eq_coe_iff]
    field_simp [hν.ne', hμ.ne']
  rwa [hscale, hscale] at hmul

/-- Positive scaling corollary of Lemma 5 for finite-valued convex continuous functions. -/
theorem proxOp_coe_smul {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_cont : Continuous ψ)
    {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin m)) :
    proxOp (fun x ↦ ((ν * ψ x : ℝ) : EReal)) μ v =
      proxOp (fun x ↦ (ψ x : EReal)) (ν * μ) v := by
  simpa only [EReal.coe_mul] using
    proxOp_smul (inGamma0_coe_of_convexOn_continuous hψ_conv hψ_cont) hν hμ v

private lemma convexOn_norm_sub {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x - c‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hsplit : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c
        = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsplit]
  calc ‖a • (x - c) + b • (y - c)‖
      ≤ ‖a • (x - c)‖ + ‖b • (y - c)‖ := norm_add_le _ _
    _ = a * ‖x - c‖ + b * ‖y - c‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma continuous_norm_sub {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x - c‖) :=
  (continuous_id.sub continuous_const).norm

/-- **Lemma 6 (interior case, $\|\mathbf{v} - \mathbf{c}\|_2 \le \mu$)**:
$\mathrm{P}_{\|\cdot - \mathbf{c}\|_2}^\mu(\mathbf{v}) = \mathbf{c}$. -/
theorem proxOp_norm_sub_of_norm_le {m : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {v c : EuclideanSpace ℝ (Fin m)} (hvc : ‖v - c‖ ≤ μ) :
    proxOp (fun x ↦ (‖x - c‖ : EReal)) μ v = c := by
  symm
  rw [eq_proxOp_coe_iff (convexOn_norm_sub c) (continuous_norm_sub c) hμ]
  intro xi
  simp only [sub_self, norm_zero, zero_add]
  have htri : ‖v - c‖ ≤ ‖xi - v‖ + ‖xi - c‖ := by
    calc ‖v - c‖ = ‖(v - xi) + (xi - c)‖ := by congr 1; abel
      _ ≤ ‖v - xi‖ + ‖xi - c‖ := norm_add_le _ _
      _ = ‖xi - v‖ + ‖xi - c‖ := by rw [norm_sub_rev]
  have hcv : ‖c - v‖ = ‖v - c‖ := norm_sub_rev c v
  rw [hcv]
  have hsq : ‖v - c‖ ^ 2 ≤ 2 * μ * ‖xi - c‖ + ‖xi - v‖ ^ 2 := by
    by_cases hle : ‖xi - v‖ ≤ ‖v - c‖
    · nlinarith [norm_nonneg (xi - c), norm_nonneg (xi - v), norm_nonneg (v - c)]
    · push Not at hle
      nlinarith [norm_nonneg (xi - c), norm_nonneg (xi - v), norm_nonneg (v - c)]
  have hdiv := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 2 * μ by positivity)
  have hid1 : ‖v - c‖ ^ 2 / (2 * μ) = (1 / (2 * μ)) * ‖v - c‖ ^ 2 := by ring
  have hid2 : (2 * μ * ‖xi - c‖ + ‖xi - v‖ ^ 2) / (2 * μ) =
      ‖xi - c‖ + (1 / (2 * μ)) * ‖xi - v‖ ^ 2 := by
    field_simp [hμ.ne']
  linarith

/-- **Lemma 6 (exterior case, $\mu < \|\mathbf{v} - \mathbf{c}\|_2$)**:
$\mathrm{P}_{\|\cdot - \mathbf{c}\|_2}^\mu(\mathbf{v}) =
\mathbf{v} - \frac{\mu}{\|\mathbf{v} - \mathbf{c}\|_2}(\mathbf{v} - \mathbf{c})$. -/
theorem proxOp_norm_sub_of_lt_norm {m : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {v c : EuclideanSpace ℝ (Fin m)} (hvc : μ < ‖v - c‖) :
    proxOp (fun x ↦ (‖x - c‖ : EReal)) μ v = v - (μ / ‖v - c‖) • (v - c) := by
  set r : ℝ := ‖v - c‖
  have hr : 0 < r := lt_trans hμ hvc
  set p : EuclideanSpace ℝ (Fin m) := v - (μ / r) • (v - c)
  symm
  rw [eq_proxOp_coe_iff (convexOn_norm_sub c) (continuous_norm_sub c) hμ]
  intro xi
  have hpc_vec : p - c = (1 - μ / r) • (v - c) := by
    simp only [p]
    rw [sub_smul, one_smul]
    abel
  have h1mr : 0 ≤ 1 - μ / r := by
    rw [sub_nonneg, div_le_one hr]
    exact hvc.le
  have hpc_norm : ‖p - c‖ = r - μ := by
    rw [hpc_vec, norm_smul, Real.norm_of_nonneg h1mr]
    change (1 - μ / r) * r = r - μ
    field_simp [hr.ne']
  have hpv_vec : p - v = (-(μ / r)) • (v - c) := by
    simp only [p, neg_smul]
    abel
  have hpv_norm : ‖p - v‖ = μ := by
    rw [hpv_vec, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr (by positivity)), neg_neg]
    change (μ / r) * r = μ
    field_simp [hr.ne']
  have hlhs : ‖p - c‖ + (1 / (2 * μ)) * ‖p - v‖ ^ 2 = r - μ / 2 := by
    rw [hpc_norm, hpv_norm]
    field_simp [hμ.ne']
    ring
  have hcs : ⟪v - c, xi - c⟫ ≤ r * ‖xi - c‖ := by
    simpa [r] using real_inner_le_norm (v - c) (xi - c)
  have hexp : ‖xi - v‖ ^ 2 = ‖xi - c‖ ^ 2 - 2 * ⟪v - c, xi - c⟫ + r ^ 2 := by
    rw [show xi - v = (xi - c) - (v - c) by abel, norm_sub_sq_real,
      real_inner_comm (xi - c) (v - c)]
  have hdiff : (1 / (2 * μ)) * (‖xi - c‖ - (r - μ)) ^ 2 ≤
      ‖xi - c‖ + (1 / (2 * μ)) * ‖xi - v‖ ^ 2 - (r - μ / 2) := by
    rw [hexp]
    have hid : ‖xi - c‖ + (1 / (2 * μ)) * (‖xi - c‖ ^ 2 - 2 * ⟪v - c, xi - c⟫ + r ^ 2) -
        (r - μ / 2) - (1 / (2 * μ)) * (‖xi - c‖ - (r - μ)) ^ 2 =
        (1 / μ) * (r * ‖xi - c‖ - ⟪v - c, xi - c⟫) := by
      field_simp [hμ.ne']
      ring
    have hnonneg : 0 ≤ (1 / μ) * (r * ‖xi - c‖ - ⟪v - c, xi - c⟫) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hcs)
    linarith
  have hsq_nonneg : 0 ≤ (1 / (2 * μ)) * (‖xi - c‖ - (r - μ)) ^ 2 := by positivity
  linarith

/-- **Lemma 6 (lines 909–916)**: closed-form proximal operator of the shifted Euclidean norm:
$\mathrm{P}_{\|\cdot - \mathbf{c}\|_2}^\mu(\mathbf{v}) =
\mathbf{v} - \frac{1}{\max\{1, \|\mathbf{v} - \mathbf{c}\|_2 / \mu\}}(\mathbf{v} - \mathbf{c})$. -/
theorem proxOp_norm_sub {m : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (v c : EuclideanSpace ℝ (Fin m)) :
    proxOp (fun x ↦ (‖x - c‖ : EReal)) μ v = v - (1 / max 1 (‖v - c‖ / μ)) • (v - c) := by
  by_cases hvc : ‖v - c‖ ≤ μ
  · have hdiv : ‖v - c‖ / μ ≤ 1 := (div_le_one hμ).mpr hvc
    rw [proxOp_norm_sub_of_norm_le hμ hvc, max_eq_left hdiv, div_one, one_smul, sub_sub_cancel]
  · push Not at hvc
    have hdiv : 1 ≤ ‖v - c‖ / μ := (one_le_div hμ).mpr hvc.le
    rw [proxOp_norm_sub_of_lt_norm hμ hvc, max_eq_right hdiv, one_div_div]

/-! ### Lemma 7: Proximal Operator of $\mu \|\max\{-\mathbf{x}, \mathbf{0}\}\|_1$ -/

/-- Elementwise median of three real numbers
$\mathrm{median}(a, b, c) = \max(\min(a, b), \min(\max(a, b), c))$. -/
@[expose, nolint defsWithUnderscore]
def realMedian (a b c : ℝ) : ℝ :=
  max (min a b) (min (max a b) c)

theorem realMedian_def (a b c : ℝ) :
    realMedian a b c = max (min a b) (min (max a b) c) := rfl

/-- Explicit piecewise evaluation of `realMedian (t + μ) 0 t` for $\mu > 0$. -/
theorem realMedian_add_zero_self {t μ : ℝ} (hμ : 0 < μ) :
    realMedian (t + μ) 0 t = if t + μ < 0 then t + μ else if t ≤ 0 then 0 else t := by
  rw [realMedian_def]
  split_ifs <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

private lemma convexOn_mul_negPartL1 {m : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin m) ↦ μ * negPartL1 x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [negPartL1_def, smul_eq_mul]
  have hsum : ∑ i : Fin m, max (-(a • x + b • y) i) 0 ≤
      a * (∑ i : Fin m, max (-x i) 0) + b * (∑ i : Fin m, max (-y i) 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine max_le ?_
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    have h1 : -x i ≤ max (-x i) 0 := le_max_left _ _
    have h2 : -y i ≤ max (-y i) 0 := le_max_left _ _
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsum hμ
  linarith [show μ * (a * (∑ i : Fin m, max (-x i) 0) + b * (∑ i : Fin m, max (-y i) 0)) =
    a * (μ * ∑ i : Fin m, max (-x i) 0) + b * (μ * ∑ i : Fin m, max (-y i) 0) by ring]

private lemma continuous_mul_negPartL1 {m : ℕ} (μ : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ μ * negPartL1 x) := by
  simp only [negPartL1_def]
  refine continuous_const.mul ?_
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact ((continuous_neg.comp (EuclideanSpace.proj a).continuous).max continuous_const).add ih

private lemma scalar_prox_negPart_ineq {u μ y : ℝ} (hμ : 0 < μ) :
    let s := if u + μ < 0 then u + μ else if u ≤ 0 then 0 else u
    μ * max (-s) 0 + (1 / 2) * (s - u) ^ 2 ≤ μ * max (-y) 0 + (1 / 2) * (y - u) ^ 2 := by
  intro s
  dsimp only [s]
  split_ifs with h1 h2
  · have hs_neg : -(u + μ) > 0 := by linarith
    rw [max_eq_left hs_neg.le]
    have hy : -y ≤ max (-y) 0 := le_max_left _ _
    have hsq : 0 ≤ (y - (u + μ)) ^ 2 := sq_nonneg _
    nlinarith
  · rw [neg_zero, max_self, zero_sub, neg_sq, mul_zero, zero_add]
    by_cases hy0 : y ≤ 0
    · rw [max_eq_left (neg_nonneg.mpr hy0)]
      have hsq : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith
    · push Not at hy0
      rw [max_eq_right (neg_nonpos.mpr hy0.le)]
      have hsq : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith
  · push Not at h2
    rw [max_eq_right (neg_nonpos.mpr h2.le), sub_self]
    have hmax : 0 ≤ max (-y) 0 := le_max_right _ _
    have hsq : 0 ≤ (y - u) ^ 2 := sq_nonneg _
    nlinarith

/-- **Lemma 7 (piecewise formula, lines 923–932)**:
$\bigl[\mathrm{P}_{\mu \|\max\{-\cdot, \mathbf{0}\}\|_1}^1(\mathbf{v})\bigr]_i =
\begin{cases} v_i + \mu & v_i + \mu < 0, \\ 0 & v_i \le 0 \le v_i + \mu, \\
v_i & v_i > 0. \end{cases}$ -/
theorem proxOp_negPartL1 {m : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    proxOp (fun x ↦ ((μ * negPartL1 x : ℝ) : EReal)) 1 v i =
      if v i + μ < 0 then v i + μ else if v i ≤ 0 then 0 else v i := by
  let p : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun j : Fin m ↦ if v j + μ < 0 then v j + μ else if v j ≤ 0 then 0 else v j)
  have hp : p = proxOp (fun x ↦ ((μ * negPartL1 x : ℝ) : EReal)) 1 v := by
    rw [eq_proxOp_coe_iff (convexOn_mul_negPartL1 hμ.le)
      (continuous_mul_negPartL1 μ) zero_lt_one]
    intro xi
    have hcoord (j : Fin m) :
        μ * max (-p j) 0 + (1 / 2) * (p j - v j) ^ 2 ≤
          μ * max (-xi j) 0 + (1 / 2) * (xi j - v j) ^ 2 := by
      simpa only [p] using scalar_prox_negPart_ineq (u := v j) (y := xi j) hμ
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hnorm (z : EuclideanSpace ℝ (Fin m)) :
        ‖z - v‖ ^ 2 = ∑ j : Fin m, (z j - v j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [negPartL1_def, negPartL1_def, hnorm p, hnorm xi, mul_one]
    exact hsum
  rw [← hp]

/-- **Lemma 7 (median form, line 921)**:
$\bigl[\mathrm{P}_{\mu \|\max\{-\cdot, \mathbf{0}\}\|_1}^1(\mathbf{v})\bigr]_i =
\mathrm{median}(v_i + \mu, 0, v_i)$. -/
theorem proxOp_negPartL1_eq_median {m : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    proxOp (fun x ↦ ((μ * negPartL1 x : ℝ) : EReal)) 1 v i = realMedian (v i + μ) 0 (v i) := by
  rw [proxOp_negPartL1 hμ v i, realMedian_add_zero_self hμ]

end Papers.arxiv_2407_00706
