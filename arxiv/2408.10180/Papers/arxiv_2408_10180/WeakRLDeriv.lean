module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10180.BochnerSobolev
public import Papers.arxiv_2408_10180.FractionalSemigroup

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Weak Riemann–Liouville Fractional Derivatives and $L^1$ Closure of Iterated Weak Derivatives

Develops the weak left-sided Riemann–Liouville fractional derivative $D_{t_0, t}^\alpha$ on bounded
open intervals $(t_0, t_1)$ with values in a real Banach space $X$, proves its coincidence with
$k$-th weak derivatives at integer orders $\alpha = k \in \mathbb{N}$ and the fractional
fundamental theorem of calculus $D_{t_0, t}^\beta J_{t_0, t}^\alpha f = J_{t_0, t}^{\alpha - \beta}
f$ on $L^1(t_0, t_1; X)$ for $0 < \beta \le \alpha$, and establishes 1D closure of iterated weak
derivatives under $L^1(t_0, t_1; X)$ convergence.

## Main declarations

- `Papers.«arxiv-2408.10180».HasWeakRLDerivOn`: weak left-sided Riemann–Liouville fractional
  derivative $D_{t_0, t}^\alpha f =
  \frac{\mathrm{d}^{\lceil \alpha \rceil}}{\mathrm{d}t^{\lceil \alpha \rceil}}
  [J_{t_0, t}^{\lceil \alpha \rceil - \alpha} f]$ on $(t_0, t_1)$.
- `Papers.«arxiv-2408.10180».hasWeakRLDerivOn_natCast_iff`,
  `Papers.«arxiv-2408.10180».BochnerWkp.hasWeakRLDerivOn_natCast`: coincidence of $D_{t_0, t}^k$
  with the $k$-th iterated weak derivative for $k \in \mathbb{N}$ and evaluation on
  $W^{k, p}(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».hasIteratedWeakDerivOn_riemannLiouvilleIntegral`,
  `Papers.«arxiv-2408.10180».hasWeakRLDerivOn_riemannLiouvilleIntegral`: iterated weak derivatives
  of fractional integrals and $D_{t_0, t}^\beta [J_{t_0, t}^\alpha f] = J_{t_0, t}^{\alpha - \beta}
  f$ in the weak sense on $(t_0, t_1)$ for $0 < \beta \le \alpha$ and $f \in L^1(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».hasIteratedWeakDerivOn_of_tendsto_setIntegral_norm`: 1D closure of
  `HasIteratedWeakDerivOn` on $(t_0, t_1)$ under $L^1(t_0, t_1; X)$ convergence of functions and
  weak derivatives.

## Source correspondence

* `main.tex` (Section 2, Definition 5 & `\label{remarkparaajud}`,
  lines 145–170):
  - `Papers.«arxiv-2408.10180».HasWeakRLDerivOn`,
    `Papers.«arxiv-2408.10180».hasWeakRLDerivOn_natCast_iff`,
    `Papers.«arxiv-2408.10180».BochnerWkp.hasWeakRLDerivOn_natCast`,
    `Papers.«arxiv-2408.10180».hasIteratedWeakDerivOn_riemannLiouvilleIntegral`,
    `Papers.«arxiv-2408.10180».hasWeakRLDerivOn_riemannLiouvilleIntegral`.
* `main.tex` (Section 3, Proposition 8, lines 178–185 — 1D
  weak-derivative closure prerequisite):
  - `Papers.«arxiv-2408.10180».hasIteratedWeakDerivOn_of_tendsto_setIntegral_norm`.

## Formalization notes

* **Ceiling notation $[\alpha]$ in Definition 5 (line 149)**: Line 149 prose states that $[\cdot]$
  denotes "the least integer greater than $\alpha$" ($\lfloor \alpha \rfloor + 1$), whereas every
  mathematical formula and proof in the manuscript — Remark 6(i) ($D_{t_0, t}^k f =
  \frac{\mathrm{d}^k}{\mathrm{d}t^k}[J_{t_0, t}^0 f] = f^{(k)}$ for $k \in \mathbb{N}$),
  Definition 7, Proposition 8, Remark 9 ($\|f\|_{W_{RL}^{k, p}} = \|f\|_{W^{k - 1, p}} +
  \|D_{t_0, t}^k f\|_{L^p} = \|f\|_{W^{k, p}}$), Theorem 10, and Theorem 11(ii)–(iii) — requires
  and uses the ceiling $\lceil \alpha \rceil$ (`Nat.ceil α`, the least integer greater than or
  equal to $\alpha$). We formalize $[\alpha]$ as `⌈α⌉₊`.
* **Duplicate LaTeX label**: `\label{fracinit}` is used twice in `main.tex` (Definition 3 line 115
  and Definition 5 line 147).
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

/-! ### Weak Riemann–Liouville Fractional Derivative $D_{t_0, t}^\alpha$ -/

section WeakRLDeriv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `HasWeakRLDerivOn α t₀ t₁ f g` states that $g : \mathbb{R} \to X$ is the weak left-sided
Riemann–Liouville fractional derivative $D_{t_0, t}^\alpha f =
\frac{\mathrm{d}^{\lceil \alpha \rceil}}{\mathrm{d}t^{\lceil \alpha \rceil}}
[J_{t_0, t}^{\lceil \alpha \rceil - \alpha} f]$ of order $\alpha$ on $(t_0, t_1)$. -/
def HasWeakRLDerivOn (α t₀ t₁ : ℝ) (f g : ℝ → X) : Prop :=
  HasIteratedWeakDerivOn t₀ t₁ (riemannLiouvilleIntegralExt ((⌈α⌉₊ : ℝ) - α) t₀ f) ⌈α⌉₊ g

/-- Definitional unfolding of `HasWeakRLDerivOn`. -/
lemma hasWeakRLDerivOn_def (α t₀ t₁ : ℝ) (f g : ℝ → X) :
    HasWeakRLDerivOn α t₀ t₁ f g =
      HasIteratedWeakDerivOn t₀ t₁ (riemannLiouvilleIntegralExt ((⌈α⌉₊ : ℝ) - α) t₀ f) ⌈α⌉₊ g := by
  rw [HasWeakRLDerivOn]

@[grind =]
theorem hasWeakRLDerivOn_iff {α t₀ t₁ : ℝ} {f g : ℝ → X} :
    HasWeakRLDerivOn α t₀ t₁ f g ↔
      HasIteratedWeakDerivOn t₀ t₁ (riemannLiouvilleIntegralExt ((⌈α⌉₊ : ℝ) - α) t₀ f) ⌈α⌉₊ g := by
  rw [HasWeakRLDerivOn]

/-- Almost-everywhere uniqueness of the weak Riemann–Liouville fractional derivative on
$(t_0, t_1)$. -/
theorem HasWeakRLDerivOn.ae_eq {α t₀ t₁ : ℝ} {f g₁ g₂ : ℝ → X}
    (h₁ : HasWeakRLDerivOn α t₀ t₁ f g₁) (h₂ : HasWeakRLDerivOn α t₀ t₁ f g₂) :
    g₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] g₂ :=
  HasIteratedWeakDerivOn.ae_eq h₁ h₂

/-- `HasWeakRLDerivOn` respects almost-everywhere equality in the differentiated function on
$(t_0, t_1)$. -/
theorem HasWeakRLDerivOn.congr_ae {α t₀ t₁ : ℝ} {f₁ f₂ g : ℝ → X}
    (h : HasWeakRLDerivOn α t₀ t₁ f₁ g) (hf : f₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] f₂) :
    HasWeakRLDerivOn α t₀ t₁ f₂ g :=
  HasIteratedWeakDerivOn.congr_ae h (riemannLiouvilleIntegralExt_ae_eq_of_ae_eq hf)

/-- `HasWeakRLDerivOn` respects almost-everywhere equality in the weak fractional derivative on
$(t_0, t_1)$. -/
theorem HasWeakRLDerivOn.congr_ae_deriv {α t₀ t₁ : ℝ} {f g₁ g₂ : ℝ → X}
    (h : HasWeakRLDerivOn α t₀ t₁ f g₁) (hg : g₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] g₂) :
    HasWeakRLDerivOn α t₀ t₁ f g₂ :=
  HasIteratedWeakDerivOn.congr_ae_deriv h hg

/-- On a complete space, the zero function has $0$ as its weak Riemann–Liouville fractional
derivative of every order $\alpha$. -/
@[simp]
theorem hasWeakRLDerivOn_zero [CompleteSpace X] (α t₀ t₁ : ℝ) :
    HasWeakRLDerivOn α t₀ t₁ (0 : ℝ → X) (0 : ℝ → X) := by
  rw [hasWeakRLDerivOn_iff, riemannLiouvilleIntegralExt_zero_right]
  exact hasIteratedWeakDerivOn_zero t₀ t₁ ⌈α⌉₊

/-- Weak Riemann–Liouville fractional differentiation commutes with negation. -/
theorem HasWeakRLDerivOn.neg {α t₀ t₁ : ℝ} {f g : ℝ → X}
    (h : HasWeakRLDerivOn α t₀ t₁ f g) : HasWeakRLDerivOn α t₀ t₁ (-f) (-g) := by
  rw [hasWeakRLDerivOn_iff, riemannLiouvilleIntegralExt_neg]
  exact HasIteratedWeakDerivOn.neg h

/-- Weak Riemann–Liouville fractional differentiation commutes with real scalar multiplication. -/
theorem HasWeakRLDerivOn.const_smul {α t₀ t₁ : ℝ} {f g : ℝ → X}
    (h : HasWeakRLDerivOn α t₀ t₁ f g) (c : ℝ) :
    HasWeakRLDerivOn α t₀ t₁ (c • f) (c • g) := by
  rw [hasWeakRLDerivOn_iff, riemannLiouvilleIntegralExt_const_smul]
  exact HasIteratedWeakDerivOn.const_smul h c

/-- Additivity of weak Riemann–Liouville fractional derivatives on integrable functions on
$(t_0, t_1)$. -/
theorem HasWeakRLDerivOn.add {α t₀ t₁ : ℝ} {f₁ f₂ g₁ g₂ : ℝ → X}
    (hf₁ : IntegrableOn f₁ (Ioo t₀ t₁)) (hf₂ : IntegrableOn f₂ (Ioo t₀ t₁))
    (h₁ : HasWeakRLDerivOn α t₀ t₁ f₁ g₁) (h₂ : HasWeakRLDerivOn α t₀ t₁ f₂ g₂) :
    HasWeakRLDerivOn α t₀ t₁ (f₁ + f₂) (g₁ + g₂) := by
  rw [hasWeakRLDerivOn_iff]
  set γ : ℝ := (⌈α⌉₊ : ℝ) - α
  have hsum : HasIteratedWeakDerivOn t₀ t₁
      (riemannLiouvilleIntegralExt γ t₀ f₁ + riemannLiouvilleIntegralExt γ t₀ f₂) ⌈α⌉₊ (g₁ + g₂) :=
    HasIteratedWeakDerivOn.add h₁ h₂
  by_cases hγ0 : γ = 0
  · simpa [γ, hγ0] using hsum
  · have hγ_pos : 0 < γ := lt_of_le_of_ne (sub_nonneg.mpr (Nat.le_ceil α)) (Ne.symm hγ0)
    refine hsum.congr_ae ?_
    simp only [riemannLiouvilleIntegralExt_of_pos hγ_pos]
    filter_upwards [ae_riemannLiouvilleIntegrable hγ_pos hf₁,
      ae_riemannLiouvilleIntegrable hγ_pos hf₂] with x hx₁ hx₂
    exact (riemannLiouvilleIntegral_add hx₁ hx₂).symm

/-- Subtractivity of weak Riemann–Liouville fractional derivatives on integrable functions on
$(t_0, t_1)$. -/
theorem HasWeakRLDerivOn.sub {α t₀ t₁ : ℝ} {f₁ f₂ g₁ g₂ : ℝ → X}
    (hf₁ : IntegrableOn f₁ (Ioo t₀ t₁)) (hf₂ : IntegrableOn f₂ (Ioo t₀ t₁))
    (h₁ : HasWeakRLDerivOn α t₀ t₁ f₁ g₁) (h₂ : HasWeakRLDerivOn α t₀ t₁ f₂ g₂) :
    HasWeakRLDerivOn α t₀ t₁ (f₁ - f₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hf₁ hf₂.neg h₂.neg

/-- At any integer order $k \in \mathbb{N}$, the weak Riemann–Liouville fractional derivative
$D_{t_0, t}^k$ coincides with the $k$-th iterated weak derivative. -/
theorem hasWeakRLDerivOn_natCast_iff (k : ℕ) {t₀ t₁ : ℝ} {f g : ℝ → X} :
    HasWeakRLDerivOn (k : ℝ) t₀ t₁ f g ↔ HasIteratedWeakDerivOn t₀ t₁ f k g := by
  rw [hasWeakRLDerivOn_iff, Nat.ceil_natCast, sub_self, riemannLiouvilleIntegralExt_zero]

end WeakRLDeriv

section WeakRLDerivBanach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Every $f \in W^{k, p}(t_0, t_1; X)$ ($1 \le p \le \infty$, $k \in \mathbb{N}$) has its $k$-th
weak derivative `f.iteratedWeakDerivLp k le_rfl` as its order-$k$ weak Riemann–Liouville
derivative $D_{t_0, t}^k f$. -/
theorem BochnerWkp.hasWeakRLDerivOn_natCast {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ}
    (f : BochnerWkp X k p t₀ t₁) :
    HasWeakRLDerivOn (k : ℝ) t₀ t₁ (⇑f.toAEEqFun) (⇑(f.iteratedWeakDerivLp k le_rfl)) := by
  rw [hasWeakRLDerivOn_natCast_iff]
  exact f.iteratedWeakDerivLp_spec k le_rfl

private lemma hasWeakLineDerivOn_riemannLiouvilleIntegral_one {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : IntegrableOn f (Ioo t₀ t₁)) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (riemannLiouvilleIntegral 1 t₀ f) f 1 := by
  refine (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hf).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx.1.le]

private lemma hasWeakLineDerivOn_riemannLiouvilleIntegral_one_add {γ t₀ t₁ : ℝ} {f : ℝ → X}
    (hγ : 0 ≤ γ) (hf : IntegrableOn f (Ioo t₀ t₁)) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (riemannLiouvilleIntegral (1 + γ) t₀ f) (riemannLiouvilleIntegralExt γ t₀ f) 1 := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simpa using hasWeakLineDerivOn_riemannLiouvilleIntegral_one hf
  · rw [riemannLiouvilleIntegralExt_of_pos hγ_pos]
    have hg : IntegrableOn (riemannLiouvilleIntegral γ t₀ f) (Ioo t₀ t₁) :=
      memLp_one_iff_integrable.mp
        (memLp_riemannLiouvilleIntegral hγ_pos le_rfl (memLp_one_iff_integrable.mpr hf))
    exact (hasWeakLineDerivOn_riemannLiouvilleIntegral_one hg).congr_ae
      (riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae zero_lt_one hγ_pos hf)

/-- Iterated weak derivative of a Riemann–Liouville fractional integral on $(t_0, t_1)$: for
$k \in \mathbb{N}$, $\gamma \ge 0$ with $k + \gamma > 0$, and $f \in L^1(t_0, t_1; X)$, the $k$-th
weak derivative of $J_{t_0, t}^{k + \gamma} f$ on $(t_0, t_1)$ is $J_{t_0, t}^\gamma f$. -/
theorem hasIteratedWeakDerivOn_riemannLiouvilleIntegral {k : ℕ} {γ t₀ t₁ : ℝ} {f : ℝ → X}
    (hγ : 0 ≤ γ) (hkγ : 0 < (k : ℝ) + γ) (hf : IntegrableOn f (Ioo t₀ t₁)) :
    HasIteratedWeakDerivOn t₀ t₁ (riemannLiouvilleIntegral ((k : ℝ) + γ) t₀ f) k
      (riemannLiouvilleIntegralExt γ t₀ f) := by
  induction k generalizing γ with
  | zero =>
    have hγ_pos : 0 < γ := by simpa using hkγ
    simp only [Nat.cast_zero, zero_add, riemannLiouvilleIntegralExt_of_pos hγ_pos,
      hasIteratedWeakDerivOn_zero_iff]
    refine ⟨?_, EventuallyEq.rfl⟩
    exact IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.mp
      (memLp_riemannLiouvilleIntegral hγ_pos le_rfl (memLp_one_iff_integrable.mpr hf)))
  | succ k ih =>
    have h1γ_pos : 0 < 1 + γ := by linarith
    have hk1γ : ((k + 1 : ℕ) : ℝ) + γ = (k : ℝ) + (1 + γ) := by push_cast; ring
    rw [hk1γ, hasIteratedWeakDerivOn_succ_iff]
    refine ⟨riemannLiouvilleIntegral (1 + γ) t₀ f, ?_,
      hasWeakLineDerivOn_riemannLiouvilleIntegral_one_add hγ hf⟩
    simpa only [riemannLiouvilleIntegralExt_of_pos h1γ_pos] using
      ih h1γ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Fractional fundamental theorem of calculus for weak Riemann–Liouville derivatives on
$L^1(t_0, t_1; X)$: for $0 < \beta \le \alpha$ and $f$ integrable on $(t_0, t_1)$,
$D_{t_0, t}^\beta [J_{t_0, t}^\alpha f] = J_{t_0, t}^{\alpha - \beta} f$ in the weak sense on
$(t_0, t_1)$. -/
theorem hasWeakRLDerivOn_riemannLiouvilleIntegral {α β t₀ t₁ : ℝ} {f : ℝ → X}
    (hβ : 0 < β) (hβα : β ≤ α) (hf : IntegrableOn f (Ioo t₀ t₁)) :
    HasWeakRLDerivOn β t₀ t₁ (riemannLiouvilleIntegral α t₀ f)
      (riemannLiouvilleIntegralExt (α - β) t₀ f) := by
  rw [hasWeakRLDerivOn_iff]
  have hceil_pos : 0 < (⌈β⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hβ)
  have hα_pos : 0 < α := hβ.trans_le hβα
  have hsub_nn : 0 ≤ α - β := sub_nonneg.mpr hβα
  have hiter := hasIteratedWeakDerivOn_riemannLiouvilleIntegral (k := ⌈β⌉₊) hsub_nn
    (add_pos_of_pos_of_nonneg hceil_pos hsub_nn) hf
  refine hiter.congr_ae ?_
  rcases eq_or_lt_of_le (sub_nonneg.mpr (Nat.le_ceil β) : 0 ≤ (⌈β⌉₊ : ℝ) - β) with hδ0 | hδ_pos
  · have hsum : (⌈β⌉₊ : ℝ) + (α - β) = α := by linarith
    rw [hsum, ← hδ0, riemannLiouvilleIntegralExt_zero]
  · rw [riemannLiouvilleIntegralExt_of_pos hδ_pos,
      show (⌈β⌉₊ : ℝ) + (α - β) = ((⌈β⌉₊ : ℝ) - β) + α by ring]
    exact (riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae hδ_pos hα_pos hf).symm

end WeakRLDerivBanach

/-! ### 1D Closure of Iterated Weak Derivatives Under $L^1$ Convergence -/

section IteratedWeakDerivClosure

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def iterPrim (c : ℝ) : ℕ → (ℝ → X) → ℝ → X
  | 0, g => g
  | k + 1, g => fun x ↦ ∫ s in c..x, iterPrim c k g s

private lemma tendsto_setIntegral_testFunction_smul {t₀ t₁ : ℝ} {r : ℕ → ℝ → X} {r₀ : ℝ → X}
    (hr : ∀ n, IntegrableOn (r n) (Ioo t₀ t₁)) (hr₀ : IntegrableOn r₀ (Ioo t₀ t₁))
    (hlim : Tendsto (fun n ↦ ∫ x in Ioo t₀ t₁, ‖r n x - r₀ x‖) atTop (𝓝 0))
    (ψ : 𝓓(⟨Ioo t₀ t₁, isOpen_Ioo⟩, ℝ)) :
    Tendsto (fun n ↦ ∫ x in Ioo t₀ t₁, (ψ : ℝ → ℝ) x • r n x) atTop
      (𝓝 (∫ x in Ioo t₀ t₁, (ψ : ℝ → ℝ) x • r₀ x)) := by
  obtain ⟨M, hM⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hlim.const_mul M) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [← integral_sub (ψ.integrable_smul (hr n).locallyIntegrableOn).integrableOn
    (ψ.integrable_smul hr₀.locallyIntegrableOn).integrableOn, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hr n).sub hr₀).norm.const_mul M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
  rw [← smul_sub, norm_smul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

private lemma iterPrim_integrableOn {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (k : ℕ) {g : ℝ → X}
    (hg : IntegrableOn g (Ioo t₀ t₁)) :
    IntegrableOn (iterPrim ((t₀ + t₁) / 2) k g) (Ioo t₀ t₁) := by
  have hc : (t₀ + t₁) / 2 ∈ Icc t₀ t₁ := ⟨by linarith, by linarith⟩
  induction k with
  | zero => exact hg
  | succ k ih =>
    exact ((TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo ih
      hc).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma iterPrim_sub_on_Ioo {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (k : ℕ) {g₁ g₂ : ℝ → X}
    (hg₁ : IntegrableOn g₁ (Ioo t₀ t₁)) (hg₂ : IntegrableOn g₂ (Ioo t₀ t₁))
    {x : ℝ} (hx : x ∈ Ioo t₀ t₁) :
    iterPrim ((t₀ + t₁) / 2) k g₁ x - iterPrim ((t₀ + t₁) / 2) k g₂ x =
      iterPrim ((t₀ + t₁) / 2) k (g₁ - g₂) x := by
  have hc : (t₀ + t₁) / 2 ∈ Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hsub : ∀ {y}, y ∈ Ioo t₀ t₁ → y ∈ uIcc t₀ t₁ :=
      fun hy ↦ uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hy
    have hi₁ := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
      (iterPrim_integrableOn hlt k hg₁)).mono_set (uIcc_subset_uIcc (hsub hc) (hsub hx))
    have hi₂ := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
      (iterPrim_integrableOn hlt k hg₂)).mono_set (uIcc_subset_uIcc (hsub hc) (hsub hx))
    dsimp only [iterPrim]; rw [← intervalIntegral.integral_sub hi₁ hi₂]
    refine intervalIntegral.integral_congr fun s hs ↦ ih ?_
    rw [uIcc] at hs
    exact ⟨lt_of_lt_of_le (lt_min hc.1 hx.1) hs.1, lt_of_le_of_lt hs.2 (max_lt hc.2 hx.2)⟩

private lemma setIntegral_norm_iterPrim_le {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (k : ℕ) {g : ℝ → X}
    (hg : IntegrableOn g (Ioo t₀ t₁)) :
    ∫ x in Ioo t₀ t₁, ‖iterPrim ((t₀ + t₁) / 2) k g x‖ ≤
      (t₁ - t₀) ^ k * ∫ x in Ioo t₀ t₁, ‖g x‖ := by
  have hc : (t₀ + t₁) / 2 ∈ Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
  induction k with
  | zero => simp [iterPrim]
  | succ k ih =>
    let w := iterPrim ((t₀ + t₁) / 2) k g
    have hw : IntegrableOn w (Ioo t₀ t₁) := iterPrim_integrableOn hlt k hg
    let M : ℝ := ∫ s in Ioo t₀ t₁, ‖w s‖
    have hpt : ∀ x ∈ Ioo t₀ t₁, ‖iterPrim ((t₀ + t₁) / 2) (k + 1) g x‖ ≤ M := fun x hx ↦ by
      dsimp only [iterPrim]
      rw [show M = ∫ s in Icc t₀ t₁, ‖w s‖ from integral_Icc_eq_integral_Ioo.symm]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (setIntegral_mono_set
        ((integrableOn_Icc_iff_integrableOn_Ioo (f := w) (a := t₀) (b := t₁)).mpr hw).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall ?_))
      exact uIoc_subset_uIcc.trans (uIcc_subset_Icc (Ioo_subset_Icc_self hc)
        (Ioo_subset_Icc_self hx))
    calc ∫ x in Ioo t₀ t₁, ‖iterPrim ((t₀ + t₁) / 2) (k + 1) g x‖
        ≤ ∫ _ in Ioo t₀ t₁, M := setIntegral_mono_on (iterPrim_integrableOn hlt (k + 1) hg).norm
            (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo hpt
      _ = (t₁ - t₀) * M := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hlt).le, smul_eq_mul]
      _ ≤ (t₁ - t₀) * ((t₁ - t₀) ^ k * ∫ x in Ioo t₀ t₁, ‖g x‖) :=
          mul_le_mul_of_nonneg_left ih (sub_pos.mpr hlt).le
      _ = (t₁ - t₀) ^ (k + 1) * ∫ x in Ioo t₀ t₁, ‖g x‖ := by rw [pow_succ', mul_assoc]

private lemma tendsto_setIntegral_norm_sub_iterPrim {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (k : ℕ)
    {ψ h : ℕ → ℝ → X} {ψ₀ h₀ : ℝ → X}
    (hψ : ∀ n, IntegrableOn (ψ n) (Ioo t₀ t₁)) (hh : ∀ n, IntegrableOn (h n) (Ioo t₀ t₁))
    (hψ₀ : IntegrableOn ψ₀ (Ioo t₀ t₁)) (hh₀ : IntegrableOn h₀ (Ioo t₀ t₁))
    (hψ_lim : Tendsto (fun n ↦ ∫ x in Ioo t₀ t₁, ‖ψ n x - ψ₀ x‖) atTop (𝓝 0))
    (hh_lim : Tendsto (fun n ↦ ∫ x in Ioo t₀ t₁, ‖h n x - h₀ x‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in Ioo t₀ t₁,
      ‖(ψ n - iterPrim ((t₀ + t₁) / 2) k (h n)) x -
        (ψ₀ - iterPrim ((t₀ + t₁) / 2) k h₀) x‖) atTop (𝓝 0) := by
  let c := (t₀ + t₁) / 2
  have hprim_lim : Tendsto
      (fun n ↦ ∫ x in Ioo t₀ t₁, ‖iterPrim c k (h n) x - iterPrim c k h₀ x‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hh_lim.const_mul ((t₁ - t₀) ^ k))
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      congrArg norm (iterPrim_sub_on_Ioo hlt k (hh n) hh₀ hx)]
    exact setIntegral_norm_iterPrim_le hlt k ((hh n).sub hh₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hψ_lim.add hprim_lim)
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hi₁ : IntegrableOn (fun x ↦ ‖ψ n x - ψ₀ x‖) (Ioo t₀ t₁) := ((hψ n).sub hψ₀).norm
  have hi₂ : IntegrableOn (fun x ↦ ‖iterPrim c k (h n) x - iterPrim c k h₀ x‖) (Ioo t₀ t₁) :=
    ((iterPrim_integrableOn hlt k (hh n)).sub (iterPrim_integrableOn hlt k hh₀)).norm
  have hi_lhs : IntegrableOn
      (fun x ↦ ‖(ψ n - iterPrim c k (h n)) x - (ψ₀ - iterPrim c k h₀) x‖) (Ioo t₀ t₁) :=
    (((hψ n).sub (iterPrim_integrableOn hlt k (hh n))).sub
      (hψ₀.sub (iterPrim_integrableOn hlt k hh₀))).norm
  rw [← integral_add hi₁ hi₂]
  refine setIntegral_mono_on hi_lhs (hi₁.add hi₂) measurableSet_Ioo fun x _ ↦ ?_
  dsimp only [Pi.sub_apply]
  exact (congrArg norm (by abel : ψ n x - iterPrim c k (h n) x - (ψ₀ x - iterPrim c k h₀ x) =
    (ψ n x - ψ₀ x) - (iterPrim c k (h n) x - iterPrim c k h₀ x))).trans_le (norm_sub_le _ _)

private lemma integral_lineDerivCLM_iterate_smul {t₀ t₁ : ℝ} {u w : ℝ → X} {k : ℕ}
    (h : HasIteratedWeakDerivOn t₀ t₁ u k w) (φ : 𝓓(⟨Ioo t₀ t₁, isOpen_Ioo⟩, ℝ)) :
    ∫ x, (((TestFunction.lineDerivCLM ℝ (1 : ℝ))^[k] φ :
        𝓓(⟨Ioo t₀ t₁, isOpen_Ioo⟩, ℝ)) : ℝ → ℝ) x • u x =
      (-1 : ℝ) ^ k • ∫ x, (φ : ℝ → ℝ) x • w x := by
  induction k generalizing w φ with
  | zero =>
    rw [hasIteratedWeakDerivOn_zero_iff] at h
    simp only [Function.iterate_zero, id_eq, pow_zero, one_smul]
    rw [← TauCeti.setIntegral_smul_eq_integral_smul (w := u) φ,
      ← TauCeti.setIntegral_smul_eq_integral_smul (w := w) φ]
    exact integral_congr_ae (h.2.mono fun x hx ↦ congrArg ((φ : ℝ → ℝ) x • ·) hx)
  | succ k ih =>
    obtain ⟨v, huv, hvw⟩ := hasIteratedWeakDerivOn_succ_iff.mp h
    simp only [Function.iterate_succ_apply]; rw [ih huv (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ)]
    have hdφ : ((TestFunction.lineDerivCLM ℝ (1 : ℝ) φ :
        𝓓(⟨Ioo t₀ t₁, isOpen_Ioo⟩, ℝ)) : ℝ → ℝ) = fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 :=
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
    simp_rw [hdφ]
    rw [hvw.integral_lineDeriv_smul_eq_neg_integral_smul φ, smul_neg, pow_succ, mul_neg_one,
      neg_smul]

section Complete

variable [CompleteSpace X]

private lemma hasIteratedWeakDerivOn_iterPrim {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (k : ℕ) {g : ℝ → X}
    (hg : IntegrableOn g (Ioo t₀ t₁)) :
    HasIteratedWeakDerivOn t₀ t₁ (iterPrim ((t₀ + t₁) / 2) k g) k g := by
  have hc : (t₀ + t₁) / 2 ∈ Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
  induction k with
  | zero => exact hasIteratedWeakDerivOn_zero_iff.mpr ⟨hg.locallyIntegrableOn, EventuallyEq.rfl⟩
  | succ k ih =>
    have h1 : HasIteratedWeakDerivOn t₀ t₁
        (iterPrim ((t₀ + t₁) / 2) (k + 1) g) 1 (iterPrim ((t₀ + t₁) / 2) k g) :=
      hasIteratedWeakDerivOn_one_iff.mpr (TauCeti.hasWeakLineDerivOn_intervalIntegral
        (iterPrim_integrableOn hlt k hg).locallyIntegrableOn hc)
    simpa only [Nat.add_comm 1 k] using h1.trans ih

private lemma hasIteratedWeakDerivOn_zero_of_tendsto_setIntegral_norm {t₀ t₁ : ℝ}
    (hlt : t₀ < t₁) (m : ℕ) {r : ℕ → ℝ → X} {r₀ : ℝ → X}
    (hr : ∀ n, IntegrableOn (r n) (Ioo t₀ t₁)) (hr₀ : IntegrableOn r₀ (Ioo t₀ t₁))
    (hd : ∀ n, HasIteratedWeakDerivOn t₀ t₁ (r n) m 0)
    (hlim : Tendsto (fun n ↦ ∫ x in Ioo t₀ t₁, ‖r n x - r₀ x‖) atTop (𝓝 0)) :
    HasIteratedWeakDerivOn t₀ t₁ r₀ m 0 := by
  induction m generalizing r r₀ with
  | zero =>
    have hconst : ∀ n, ∫ x in Ioo t₀ t₁, ‖r n x - r₀ x‖ = ∫ x in Ioo t₀ t₁, ‖r₀ x‖ := fun n ↦
      integral_congr_ae ((hasIteratedWeakDerivOn_zero_iff.mp (hd n)).2.mono fun _ hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, zero_sub, norm_neg])
    simp_rw [hconst] at hlim
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hr₀.norm).mp (tendsto_nhds_unique tendsto_const_nhds hlim)
    exact hasIteratedWeakDerivOn_zero_iff.mpr
      ⟨hr₀.locallyIntegrableOn, hae0.mono fun _ hx ↦ norm_eq_zero.mp hx⟩
  | succ k ih =>
    choose a ha_deriv using fun n ↦
      let ⟨w, hwk, hw0⟩ := hasIteratedWeakDerivOn_succ_iff.mp (hd n)
      let ⟨a, ha_ae⟩ := hw0.exists_ae_eq_const
      (⟨a, hwk.congr_ae_deriv ha_ae⟩ : ∃ a : X, HasIteratedWeakDerivOn t₀ t₁ (r n) k (fun _ ↦ a))
    let β : ContDiffBump ((t₀ + t₁) / 2) :=
      ⟨(t₁ - t₀) / 8, (t₁ - t₀) / 4, by linarith, by linarith⟩
    have hρs : tsupport (β.normed volume) ⊆ Ioo t₀ t₁ := by
      have hrOut : β.rOut = (t₁ - t₀) / 4 := rfl
      rw [β.tsupport_normed_eq, hrOut, Real.closedBall_eq_Icc]
      exact Icc_subset_Ioo (by linarith) (by linarith)
    let ρ : 𝓓(⟨Ioo t₀ t₁, isOpen_Ioo⟩, ℝ) :=
      ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, hρs⟩
    let ψ : 𝓓(⟨Ioo t₀ t₁, isOpen_Ioo⟩, ℝ) := (TestFunction.lineDerivCLM ℝ (1 : ℝ))^[k] ρ
    have ha_eq : ∀ n, a n = (-1 : ℝ) ^ k • ∫ x in Ioo t₀ t₁, (ψ : ℝ → ℝ) x • r n x := fun n ↦ by
      have hpair := integral_lineDerivCLM_iterate_smul (ha_deriv n) ρ
      change ∫ x, (ψ : ℝ → ℝ) x • r n x = (-1 : ℝ) ^ k • ∫ x, (ρ : ℝ → ℝ) x • a n at hpair
      have hlhs : ∫ x in Ioo t₀ t₁, (ψ : ℝ → ℝ) x • r n x = ∫ x, (ψ : ℝ → ℝ) x • r n x :=
        TauCeti.setIntegral_smul_eq_integral_smul ψ
      have hρ_int : ∫ x, (ρ : ℝ → ℝ) x = 1 := β.integral_normed
      rw [← hlhs, integral_smul_const, hρ_int, one_smul] at hpair
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      calc a n = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) • a n := by rw [hsign, one_smul]
        _ = (-1 : ℝ) ^ k • ∫ x in Ioo t₀ t₁, (ψ : ℝ → ℝ) x • r n x := by rw [mul_smul, ← hpair]
    let alim : X := (-1 : ℝ) ^ k • ∫ x in Ioo t₀ t₁, (ψ : ℝ → ℝ) x • r₀ x
    have ha_lim : Tendsto a atTop (𝓝 alim) := by
      rw [funext ha_eq]
      exact (tendsto_setIntegral_testFunction_smul hr hr₀ hlim ψ).const_smul ((-1 : ℝ) ^ k)
    have ha_l1 : Tendsto (fun n ↦ ∫ _ in Ioo t₀ t₁, ‖a n - alim‖) atTop (𝓝 0) := by
      simp_rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_pos.mpr hlt).le, smul_eq_mul]
      simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp ha_lim).const_mul (t₁ - t₀)
    have hc_an : ∀ n, IntegrableOn (fun _ : ℝ ↦ a n) (Ioo t₀ t₁) :=
      fun n ↦ integrableOn_const (C := a n) measure_Ioo_lt_top.ne
    have hc_alim : IntegrableOn (fun _ : ℝ ↦ alim) (Ioo t₀ t₁) :=
      integrableOn_const (C := alim) measure_Ioo_lt_top.ne
    have hq₀_deriv := ih (fun n ↦ (hr n).sub (iterPrim_integrableOn hlt k (hc_an n)))
      (hr₀.sub (iterPrim_integrableOn hlt k hc_alim))
      (fun n ↦ by
        simpa only [sub_self] using
          (ha_deriv n).sub (hasIteratedWeakDerivOn_iterPrim hlt k (hc_an n)))
      (tendsto_setIntegral_norm_sub_iterPrim hlt k hr hc_an hr₀ hc_alim hlim ha_l1)
    have hadd := hq₀_deriv.add (hasIteratedWeakDerivOn_iterPrim hlt k hc_alim)
    rw [sub_add_cancel, zero_add] at hadd
    exact hasIteratedWeakDerivOn_succ_iff.mpr ⟨_, hadd, TauCeti.hasWeakLineDerivOn_const alim⟩

/-- Closure of $m$-th iterated weak derivatives on $(t_0, t_1)$ under $L^1(t_0, t_1; X)$
convergence: if $\psi_n \to \psi_0$ and $h_n \to h_0$ in $L^1(t_0, t_1; X)$ and each $\psi_n$ has
$h_n$ as its $m$-th weak derivative on $(t_0, t_1)$, then $\psi_0$ has $h_0$ as its $m$-th weak
derivative on $(t_0, t_1)$. -/
theorem hasIteratedWeakDerivOn_of_tendsto_setIntegral_norm {t₀ t₁ : ℝ} {m : ℕ}
    {ψ h : ℕ → ℝ → X} {ψ₀ h₀ : ℝ → X}
    (hψ : ∀ n, IntegrableOn (ψ n) (Ioo t₀ t₁)) (hh : ∀ n, IntegrableOn (h n) (Ioo t₀ t₁))
    (hψ₀ : IntegrableOn ψ₀ (Ioo t₀ t₁)) (hh₀ : IntegrableOn h₀ (Ioo t₀ t₁))
    (hd : ∀ n, HasIteratedWeakDerivOn t₀ t₁ (ψ n) m (h n))
    (hψ_lim : Tendsto (fun n ↦ ∫ x in Ioo t₀ t₁, ‖ψ n x - ψ₀ x‖) atTop (𝓝 0))
    (hh_lim : Tendsto (fun n ↦ ∫ x in Ioo t₀ t₁, ‖h n x - h₀ x‖) atTop (𝓝 0)) :
    HasIteratedWeakDerivOn t₀ t₁ ψ₀ m h₀ := by
  rcases le_or_gt t₁ t₀ with hle | hlt
  · have hμ0 : volume.restrict (Ioo t₀ t₁) = 0 := by simp [Ioo_eq_empty_of_le hle]
    exact ((hasIteratedWeakDerivOn_zero t₀ t₁ m).congr_ae
      (by simp [hμ0, EventuallyEq])).congr_ae_deriv (by simp [hμ0, EventuallyEq])
  · have hr₀_deriv := hasIteratedWeakDerivOn_zero_of_tendsto_setIntegral_norm hlt m
      (fun n ↦ (hψ n).sub (iterPrim_integrableOn hlt m (hh n)))
      (hψ₀.sub (iterPrim_integrableOn hlt m hh₀))
      (fun n ↦ by
        simpa only [sub_self] using (hd n).sub (hasIteratedWeakDerivOn_iterPrim hlt m (hh n)))
      (tendsto_setIntegral_norm_sub_iterPrim hlt m hψ hh hψ₀ hh₀ hψ_lim hh_lim)
    have hadd := hr₀_deriv.add (hasIteratedWeakDerivOn_iterPrim hlt m hh₀)
    rwa [sub_add_cancel, zero_add] at hadd

end Complete

end IteratedWeakDerivClosure

end Papers.arxiv_2408_10180
