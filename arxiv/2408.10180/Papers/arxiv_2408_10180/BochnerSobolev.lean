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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit

/-!
# Iterated Weak Derivatives and Bochner–Sobolev Spaces on Bounded Intervals

Develops one-dimensional iterated weak derivatives and the Banach spaces $W^{k, p}(t_0, t_1; X)$ of
Bochner–Sobolev functions on open intervals $(t_0, t_1)$ with values in an arbitrary real Banach
space $X$, equipped with the sum norm $\|f\|_{W^{k, p}} = \sum_{j = 0}^k \|f^{(j)}\|_{L^p}$,
together with order and exponent monotonicity and the canonical linear isometric isomorphism
$W^{0, p}(t_0, t_1; X) \simeq_{l i} L^p(t_0, t_1; X)$.

## Main declarations

- `Papers.«arxiv-2408.10180».HasIteratedWeakDerivOn`: iterated weak derivative of order
  $k \in \mathbb{N}$ on $(t_0, t_1)$ built recursively on `TauCeti.HasWeakLineDerivOn`.
- `Papers.«arxiv-2408.10180».bochnerSobolevSubmodule`: the $\mathbb{R}$-submodule
  $W^{k, p}(t_0, t_1; X)$ of $\mathbb{R} \to_{\mu} X$ ($\mu = \mathrm{volume}|_{(t_0, t_1)}$)
  consisting of functions in $L^p(t_0, t_1; X)$ whose weak derivatives up to order $k$ exist on
  $(t_0, t_1)$ and belong to $L^p(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».BochnerWkp`,
  `Papers.«arxiv-2408.10180».BochnerWkp.iteratedWeakDerivLp`,
  `Papers.«arxiv-2408.10180».BochnerWkp.iteratedWeakDerivLpCLM`,
  `Papers.«arxiv-2408.10180».BochnerWkp.instCompleteSpace`: bundled Banach space
  $W^{k, p}(t_0, t_1; X)$ equipped with the sum norm
  $\|f\|_{W^{k, p}} = \sum_{j = 0}^k \|f^{(j)}\|_{L^p(t_0, t_1; X)}$ and continuous linear
  derivative projections.
- `Papers.«arxiv-2408.10180».bochnerWkpZeroLinearIsometryEquiv`: canonical linear isometric
  isomorphism $W^{0, p}(t_0, t_1; X) \simeq_{l i} L^p(t_0, t_1; X)$ for $1 \le p \le \infty$.

## Source correspondence

* `main.tex` (Section 2, Definition 2, lines 104–109):
  - `Papers.«arxiv-2408.10180».HasIteratedWeakDerivOn`,
    `Papers.«arxiv-2408.10180».bochnerSobolevSubmodule`,
    `Papers.«arxiv-2408.10180».bochnerSobolevSubmodule_zero_eq_lpSubmodule`,
    `Papers.«arxiv-2408.10180».BochnerWkp`,
    `Papers.«arxiv-2408.10180».BochnerWkp.instCompleteSpace`,
    `Papers.«arxiv-2408.10180».bochnerWkpZeroLinearIsometryEquiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Iterated 1D Weak Derivatives -/

section IteratedWeakDeriv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `HasIteratedWeakDerivOn t₀ t₁ f k g` states that $g : \mathbb{R} \to X$ is a $k$-th weak
derivative of $f : \mathbb{R} \to X$ on the open interval $(t_0, t_1)$: at order $0$, $f$ is
locally integrable on $(t_0, t_1)$ and agrees with $g$ almost everywhere on $(t_0, t_1)$; at order
$k + 1$, there exists an order-$k$ weak derivative $h$ of $f$ on $(t_0, t_1)$ having $g$ as its
weak derivative in direction $1$. -/
def HasIteratedWeakDerivOn (t₀ t₁ : ℝ) (f : ℝ → X) : ℕ → (ℝ → X) → Prop
  | 0 => fun g ↦ LocallyIntegrableOn f (Ioo t₀ t₁) ∧ f =ᵐ[volume.restrict (Ioo t₀ t₁)] g
  | k + 1 => fun g ↦
      ∃ h : ℝ → X, HasIteratedWeakDerivOn t₀ t₁ f k h ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ h g 1

@[simp, grind =]
theorem hasIteratedWeakDerivOn_zero_iff {t₀ t₁ : ℝ} {f g : ℝ → X} :
    HasIteratedWeakDerivOn t₀ t₁ f 0 g ↔
      LocallyIntegrableOn f (Ioo t₀ t₁) ∧ f =ᵐ[volume.restrict (Ioo t₀ t₁)] g := by
  rw [HasIteratedWeakDerivOn]

@[grind =]
theorem hasIteratedWeakDerivOn_succ_iff {t₀ t₁ : ℝ} {f g : ℝ → X} {k : ℕ} :
    HasIteratedWeakDerivOn t₀ t₁ f (k + 1) g ↔
      ∃ h : ℝ → X, HasIteratedWeakDerivOn t₀ t₁ f k h ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ h g 1 := by
  rw [HasIteratedWeakDerivOn]

/-- An order-$1$ iterated weak derivative on $(t_0, t_1)$ coincides with
`TauCeti.HasWeakLineDerivOn` in direction $1$. -/
theorem hasIteratedWeakDerivOn_one_iff {t₀ t₁ : ℝ} {f g : ℝ → X} :
    HasIteratedWeakDerivOn t₀ t₁ f 1 g ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ f g 1 := by
  rw [hasIteratedWeakDerivOn_succ_iff]
  exact ⟨fun ⟨_, hf, hg⟩ ↦ hg.congr_ae hf.2.symm,
    fun hg ↦ ⟨f, ⟨hg.locallyIntegrableOn, EventuallyEq.rfl⟩, hg⟩⟩

/-- Any function admitting a $k$-th weak derivative on $(t_0, t_1)$ is locally integrable on
$(t_0, t_1)$. -/
theorem HasIteratedWeakDerivOn.locallyIntegrableOn {t₀ t₁ : ℝ} {f g : ℝ → X} {k : ℕ}
    (h : HasIteratedWeakDerivOn t₀ t₁ f k g) : LocallyIntegrableOn f (Ioo t₀ t₁) := by
  induction k generalizing g with
  | zero => exact h.1
  | succ _ ih => obtain ⟨u, hu, -⟩ := h; exact ih hu

/-- Any $k$-th weak derivative on $(t_0, t_1)$ is locally integrable on $(t_0, t_1)$. -/
theorem HasIteratedWeakDerivOn.locallyIntegrableOn_deriv {t₀ t₁ : ℝ} {f g : ℝ → X} {k : ℕ}
    (h : HasIteratedWeakDerivOn t₀ t₁ f k g) : LocallyIntegrableOn g (Ioo t₀ t₁) := by
  cases k with
  | zero => exact h.1.congr h.2
  | succ _ => obtain ⟨_, _, hg⟩ := h; exact hg.locallyIntegrableOn_deriv

/-- Almost-everywhere uniqueness of $k$-th weak derivatives on $(t_0, t_1)$. -/
theorem HasIteratedWeakDerivOn.ae_eq {t₀ t₁ : ℝ} {f g₁ g₂ : ℝ → X} {k : ℕ}
    (h₁ : HasIteratedWeakDerivOn t₀ t₁ f k g₁) (h₂ : HasIteratedWeakDerivOn t₀ t₁ f k g₂) :
    g₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] g₂ := by
  induction k generalizing g₁ g₂ with
  | zero => exact h₁.2.symm.trans h₂.2
  | succ _ ih =>
    obtain ⟨u₁, hu₁, hd₁⟩ := h₁
    obtain ⟨u₂, hu₂, hd₂⟩ := h₂
    exact (hd₁.congr_ae (ih hu₁ hu₂)).ae_eq hd₂

/-- `HasIteratedWeakDerivOn` respects almost-everywhere equality in the differentiated function on
$(t_0, t_1)$. -/
theorem HasIteratedWeakDerivOn.congr_ae {t₀ t₁ : ℝ} {f₁ f₂ g : ℝ → X} {k : ℕ}
    (h : HasIteratedWeakDerivOn t₀ t₁ f₁ k g) (hf : f₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] f₂) :
    HasIteratedWeakDerivOn t₀ t₁ f₂ k g := by
  induction k generalizing g with
  | zero => exact ⟨h.1.congr hf, hf.symm.trans h.2⟩
  | succ _ ih => obtain ⟨u, hu, hd⟩ := h; exact ⟨u, ih hu, hd⟩

/-- `HasIteratedWeakDerivOn` respects almost-everywhere equality in the weak derivative on
$(t_0, t_1)$. -/
theorem HasIteratedWeakDerivOn.congr_ae_deriv {t₀ t₁ : ℝ} {f g₁ g₂ : ℝ → X} {k : ℕ}
    (h : HasIteratedWeakDerivOn t₀ t₁ f k g₁) (hg : g₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] g₂) :
    HasIteratedWeakDerivOn t₀ t₁ f k g₂ := by
  cases k with
  | zero => exact ⟨h.1, h.2.trans hg⟩
  | succ _ => obtain ⟨u, hu, hd⟩ := h; exact ⟨u, hu, hd.congr_ae_deriv hg⟩

/-- On a complete space, the zero function has $0$ as its $k$-th weak derivative of every order. -/
@[simp]
theorem hasIteratedWeakDerivOn_zero [CompleteSpace X] (t₀ t₁ : ℝ) (k : ℕ) :
    HasIteratedWeakDerivOn t₀ t₁ (0 : ℝ → X) k (0 : ℝ → X) := by
  induction k with
  | zero => exact ⟨locallyIntegrableOn_zero, EventuallyEq.rfl⟩
  | succ _ ih => exact ⟨0, ih, TauCeti.hasWeakLineDerivOn_zero⟩

/-- Iterated weak differentiation commutes with negation. -/
theorem HasIteratedWeakDerivOn.neg {t₀ t₁ : ℝ} {f g : ℝ → X} {k : ℕ}
    (h : HasIteratedWeakDerivOn t₀ t₁ f k g) : HasIteratedWeakDerivOn t₀ t₁ (-f) k (-g) := by
  induction k generalizing g with
  | zero => exact ⟨h.1.neg, h.2.neg⟩
  | succ _ ih => obtain ⟨u, hu, hd⟩ := h; exact ⟨-u, ih hu, hd.neg⟩

/-- Iterated weak differentiation is additive. -/
theorem HasIteratedWeakDerivOn.add {t₀ t₁ : ℝ} {f₁ f₂ g₁ g₂ : ℝ → X} {k : ℕ}
    (h₁ : HasIteratedWeakDerivOn t₀ t₁ f₁ k g₁) (h₂ : HasIteratedWeakDerivOn t₀ t₁ f₂ k g₂) :
    HasIteratedWeakDerivOn t₀ t₁ (f₁ + f₂) k (g₁ + g₂) := by
  induction k generalizing g₁ g₂ with
  | zero => exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  | succ _ ih =>
    obtain ⟨u₁, hu₁, hd₁⟩ := h₁
    obtain ⟨u₂, hu₂, hd₂⟩ := h₂
    exact ⟨u₁ + u₂, ih hu₁ hu₂, hd₁.add hd₂⟩

/-- Iterated weak differentiation commutes with subtraction. -/
theorem HasIteratedWeakDerivOn.sub {t₀ t₁ : ℝ} {f₁ f₂ g₁ g₂ : ℝ → X} {k : ℕ}
    (h₁ : HasIteratedWeakDerivOn t₀ t₁ f₁ k g₁) (h₂ : HasIteratedWeakDerivOn t₀ t₁ f₂ k g₂) :
    HasIteratedWeakDerivOn t₀ t₁ (f₁ - f₂) k (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Iterated weak differentiation commutes with real scalar multiplication. -/
theorem HasIteratedWeakDerivOn.const_smul {t₀ t₁ : ℝ} {f g : ℝ → X} {k : ℕ}
    (h : HasIteratedWeakDerivOn t₀ t₁ f k g) (c : ℝ) :
    HasIteratedWeakDerivOn t₀ t₁ (c • f) k (c • g) := by
  induction k generalizing g with
  | zero => exact ⟨h.1.smul c, h.2.const_smul c⟩
  | succ _ ih => obtain ⟨u, hu, hd⟩ := h; exact ⟨c • u, ih hu, hd.const_smul c⟩

/-- Composition of iterated weak derivatives: if $g$ is an order-$k$ weak derivative of $f$ and $h$
is an order-$m$ weak derivative of $g$ on $(t_0, t_1)$, then $h$ is an order-$(k + m)$ weak
derivative of $f$ on $(t_0, t_1)$. -/
theorem HasIteratedWeakDerivOn.trans {t₀ t₁ : ℝ} {f g h : ℝ → X} {k m : ℕ}
    (hk : HasIteratedWeakDerivOn t₀ t₁ f k g) (hm : HasIteratedWeakDerivOn t₀ t₁ g m h) :
    HasIteratedWeakDerivOn t₀ t₁ f (k + m) h := by
  induction m generalizing h with
  | zero => exact hk.congr_ae_deriv hm.2
  | succ _ ih => obtain ⟨u, hu, hd⟩ := hm; exact ⟨u, ih hu, hd⟩

end IteratedWeakDeriv

/-! ### Bochner–Sobolev Submodule and Banach Space $W^{k, p}(t_0, t_1; X)$ -/

/-- Every function in $L^p(t_0, t_1; X)$ for $1 \le p \le \infty$ is locally integrable on the
bounded open interval $(t_0, t_1)$. -/
lemma memLp_locallyIntegrableOn_Ioo {X : Type*} [NormedAddCommGroup X]
    {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hp : 1 ≤ p) (hf : MemLp f p (volume.restrict (Ioo t₀ t₁))) :
    LocallyIntegrableOn f (Ioo t₀ t₁) := by
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  exact IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.mp (hf.mono_exponent hp))

section BochnerSobolevSubmodule

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The $\mathbb{R}$-submodule $W^{k, p}(t_0, t_1; X)$ of $\mathbb{R} \to_{\mu} X$ (where
$\mu = \mathrm{volume}|_{(t_0, t_1)}$) consisting of functions in $L^p(t_0, t_1; X)$ whose weak
derivatives of all orders $j \le k$ exist on $(t_0, t_1)$ and belong to $L^p(t_0, t_1; X)$. -/
noncomputable def bochnerSobolevSubmodule (k : ℕ) (p : ℝ≥0∞) (t₀ t₁ : ℝ) :
    Submodule ℝ (ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) where
  carrier := {f | MemLp (⇑f) p (volume.restrict (Ioo t₀ t₁)) ∧
    ∀ j ≤ k, ∃ g : ℝ → X,
      HasIteratedWeakDerivOn t₀ t₁ (⇑f) j g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁))}
  zero_mem' := ⟨MemLp.zero.ae_eq AEEqFun.coeFn_zero.symm, fun j _ ↦
    ⟨0, (hasIteratedWeakDerivOn_zero t₀ t₁ j).congr_ae AEEqFun.coeFn_zero.symm, MemLp.zero⟩⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine ⟨(hf₁.1.add hf₂.1).ae_eq (AEEqFun.coeFn_add f₁ f₂).symm, fun j hj ↦ ?_⟩
    obtain ⟨g₁, hg₁, hgp₁⟩ := hf₁.2 j hj
    obtain ⟨g₂, hg₂, hgp₂⟩ := hf₂.2 j hj
    exact ⟨g₁ + g₂, (hg₁.add hg₂).congr_ae (AEEqFun.coeFn_add f₁ f₂).symm, hgp₁.add hgp₂⟩
  smul_mem' c {f} hf := by
    refine ⟨(hf.1.const_smul c).ae_eq (AEEqFun.coeFn_smul c f).symm, fun j hj ↦ ?_⟩
    obtain ⟨g, hg, hgp⟩ := hf.2 j hj
    exact ⟨c • g, (hg.const_smul c).congr_ae (AEEqFun.coeFn_smul c f).symm, hgp.const_smul c⟩

variable {X}

@[simp, grind =]
theorem mem_bochnerSobolevSubmodule_iff {k : ℕ} {p : ℝ≥0∞} {t₀ t₁ : ℝ}
    {f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X} :
    f ∈ bochnerSobolevSubmodule X k p t₀ t₁ ↔
      MemLp (⇑f) p (volume.restrict (Ioo t₀ t₁)) ∧
        ∀ j ≤ k, ∃ g : ℝ → X,
          HasIteratedWeakDerivOn t₀ t₁ (⇑f) j g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁)) := by
  rw [bochnerSobolevSubmodule]; rfl

/-- At order $0$ and for $1 \le p$, the Bochner–Sobolev submodule $W^{0, p}(t_0, t_1; X)$ coincides
with $L^p(t_0, t_1; X)$. -/
theorem bochnerSobolevSubmodule_zero_eq_lpSubmodule {p : ℝ≥0∞} (hp : 1 ≤ p) (t₀ t₁ : ℝ) :
    bochnerSobolevSubmodule X 0 p t₀ t₁ =
      Lp.LpSubmodule ℝ X p (volume.restrict (Ioo t₀ t₁)) := by
  ext f
  rw [mem_bochnerSobolevSubmodule_iff]
  change _ ↔ f ∈ Lp X p (volume.restrict (Ioo t₀ t₁))
  rw [Lp.mem_Lp_iff_memLp]
  refine ⟨fun h ↦ h.1, fun hf ↦ ⟨hf, fun j hj ↦ ?_⟩⟩
  obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
  exact ⟨⇑f, ⟨memLp_locallyIntegrableOn_Ioo hp hf, EventuallyEq.rfl⟩, hf⟩

/-- Monotonicity of $W^{k, p}(t_0, t_1; X)$ in the differentiation order: if $k_1 \le k_2$, then
$W^{k_2, p}(t_0, t_1; X) \le W^{k_1, p}(t_0, t_1; X)$. -/
theorem bochnerSobolevSubmodule_anti_order {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (p : ℝ≥0∞) (t₀ t₁ : ℝ) :
    bochnerSobolevSubmodule X k₂ p t₀ t₁ ≤ bochnerSobolevSubmodule X k₁ p t₀ t₁ :=
  fun _ hf ↦ ⟨hf.1, fun j hj ↦ hf.2 j (hj.trans hk)⟩

/-- Monotonicity of $W^{k, p}(t_0, t_1; X)$ in the integrability exponent on bounded intervals: if
$p \le q$, then $W^{k, q}(t_0, t_1; X) \le W^{k, p}(t_0, t_1; X)$. -/
theorem bochnerSobolevSubmodule_anti_exp {p q : ℝ≥0∞} (k : ℕ) (t₀ t₁ : ℝ) (hpq : p ≤ q) :
    bochnerSobolevSubmodule X k q t₀ t₁ ≤ bochnerSobolevSubmodule X k p t₀ t₁ := by
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  intro f hf
  refine ⟨hf.1.mono_exponent hpq, fun j hj ↦ ?_⟩
  obtain ⟨g, hg, hgq⟩ := hf.2 j hj
  exact ⟨g, hg, hgq.mono_exponent hpq⟩

end BochnerSobolevSubmodule

section BochnerWkp

private lemma tendsto_lintegral_enorm_sub_of_tendsto_lp
    {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ}
    {u : ℕ → Lp X p (volume.restrict (Ioo t₀ t₁))} {g : Lp X p (volume.restrict (Ioo t₀ t₁))}
    (hu : Tendsto u atTop (𝓝 g)) :
    Tendsto (fun n ↦ ∫⁻ x in Ioo t₀ t₁, ‖u n x - g x‖ₑ) atTop (𝓝 0) := by
  let μ := volume.restrict (Ioo t₀ t₁)
  let C : ℝ≥0∞ := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hC_ne : C ≠ ∞ := by
    have hμ : μ univ ≠ ∞ := by simp [μ]
    have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
      simp only [ENNReal.toReal_one, div_one, sub_nonneg]
      rcases eq_or_ne p ∞ with rfl | hpt
      · simp
      · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt (Fact.out : 1 ≤ p)
        exact (one_div_le (zero_lt_one.trans_le hp1) zero_lt_one).mpr (by simpa using hp1)
    exact ENNReal.rpow_ne_top_of_nonneg hexp hμ
  have hbound : ∀ n, ∫⁻ x in Ioo t₀ t₁, ‖u n x - g x‖ₑ ≤ ‖u n - g‖ₑ * C := fun n ↦ by
    have hsub : (fun x ↦ ‖u n x - g x‖ₑ) =ᵐ[μ] fun x ↦ ‖(u n - g) x‖ₑ :=
      (Lp.coeFn_sub (u n) g).symm.mono fun x hx ↦ by dsimp only; rw [← Pi.sub_apply, hx]
    calc ∫⁻ x in Ioo t₀ t₁, ‖u n x - g x‖ₑ
        = ∫⁻ x, ‖(u n - g) x‖ₑ ∂μ := lintegral_congr_ae hsub
      _ = eLpNorm (⇑(u n - g)) 1 μ :=
          (eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)).symm
      _ ≤ eLpNorm (⇑(u n - g)) p μ * C :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos Fact.out zero_lt_one
      _ = ‖u n - g‖ₑ * C := by rw [Lp.eNorm_def]
  have hlim : Tendsto (fun n ↦ ‖u n - g‖ₑ * C) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖u n - g‖ₑ) atTop (𝓝 0) := by
      simp_rw [← ofReal_norm]
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hu)
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hC_ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hbound

/-- Bundled Bochner–Sobolev space $W^{k, p}(t_0, t_1; X)$ on $(t_0, t_1)$ for $1 \le p \le \infty$,
equipped with the sum norm $\|f\|_{W^{k, p}} = \sum_{j = 0}^k \|f^{(j)}\|_{L^p(t_0, t_1; X)}$. -/
@[ext]
structure BochnerWkp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) where
  /-- Underlying almost-everywhere equivalence class on $(t_0, t_1)$. -/
  toAEEqFun : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X
  /-- Proof that `toAEEqFun` and all weak derivatives up to order $k$ belong to $L^p$. -/
  mem_bochnerSobolev : toAEEqFun ∈ bochnerSobolevSubmodule X k p t₀ t₁

namespace BochnerWkp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ}

/-- `BochnerWkp.toAEEqFun` is injective. -/
theorem toAEEqFun_injective : Function.Injective (toAEEqFun : BochnerWkp X k p t₀ t₁ → _) :=
  fun _ _ ↦ BochnerWkp.ext

/-- Zero element of $W^{k, p}(t_0, t_1; X)$. -/
noncomputable instance instZero : Zero (BochnerWkp X k p t₀ t₁) :=
  ⟨⟨0, (bochnerSobolevSubmodule X k p t₀ t₁).zero_mem⟩⟩

/-- Pointwise addition in $W^{k, p}(t_0, t_1; X)$. -/
noncomputable instance instAdd : Add (BochnerWkp X k p t₀ t₁) :=
  ⟨fun f g ↦ ⟨f.1 + g.1, (bochnerSobolevSubmodule X k p t₀ t₁).add_mem f.2 g.2⟩⟩

/-- Pointwise negation in $W^{k, p}(t_0, t_1; X)$. -/
noncomputable instance instNeg : Neg (BochnerWkp X k p t₀ t₁) :=
  ⟨fun f ↦ ⟨-f.1, (bochnerSobolevSubmodule X k p t₀ t₁).neg_mem f.2⟩⟩

/-- Pointwise subtraction in $W^{k, p}(t_0, t_1; X)$. -/
noncomputable instance instSub : Sub (BochnerWkp X k p t₀ t₁) :=
  ⟨fun f g ↦ ⟨f.1 - g.1, (bochnerSobolevSubmodule X k p t₀ t₁).sub_mem f.2 g.2⟩⟩

/-- Natural-number scalar multiplication on $W^{k, p}(t_0, t_1; X)$. -/
noncomputable instance instSMulNat : SMul ℕ (BochnerWkp X k p t₀ t₁) :=
  ⟨fun n f ↦ ⟨n • f.1, (bochnerSobolevSubmodule X k p t₀ t₁).nsmul_mem f.2 n⟩⟩

/-- Integer scalar multiplication on $W^{k, p}(t_0, t_1; X)$. -/
noncomputable instance instSMulInt : SMul ℤ (BochnerWkp X k p t₀ t₁) :=
  ⟨fun n f ↦ ⟨n • f.1, (bochnerSobolevSubmodule X k p t₀ t₁).toAddSubgroup.zsmul_mem f.2 n⟩⟩

/-- Real scalar multiplication on $W^{k, p}(t_0, t_1; X)$. -/
noncomputable instance instSMulReal : SMul ℝ (BochnerWkp X k p t₀ t₁) :=
  ⟨fun c f ↦ ⟨c • f.1, (bochnerSobolevSubmodule X k p t₀ t₁).smul_mem c f.2⟩⟩

@[simp] theorem toAEEqFun_zero : (0 : BochnerWkp X k p t₀ t₁).toAEEqFun = 0 := rfl
@[simp] theorem toAEEqFun_add (f g : BochnerWkp X k p t₀ t₁) :
    (f + g).toAEEqFun = f.toAEEqFun + g.toAEEqFun := rfl
@[simp] theorem toAEEqFun_neg (f : BochnerWkp X k p t₀ t₁) :
    (-f).toAEEqFun = -f.toAEEqFun := rfl
@[simp] theorem toAEEqFun_sub (f g : BochnerWkp X k p t₀ t₁) :
    (f - g).toAEEqFun = f.toAEEqFun - g.toAEEqFun := rfl
@[simp] theorem toAEEqFun_smul (c : ℝ) (f : BochnerWkp X k p t₀ t₁) :
    (c • f).toAEEqFun = c • f.toAEEqFun := rfl

/-- Additive commutative group structure on $W^{k, p}(t_0, t_1; X)$. -/
noncomputable instance instAddCommGroup : AddCommGroup (BochnerWkp X k p t₀ t₁) :=
  toAEEqFun_injective.addCommGroup toAEEqFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector-space structure on $W^{k, p}(t_0, t_1; X)$. -/
noncomputable instance instModule : Module ℝ (BochnerWkp X k p t₀ t₁) :=
  toAEEqFun_injective.module ℝ ⟨⟨toAEEqFun, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Canonical $j$-th weak derivative of $f \in W^{k, p}(t_0, t_1; X)$ as an element of
$L^p(t_0, t_1; X)$ for $j \le k$. -/
noncomputable def iteratedWeakDerivLp (j : ℕ) (hj : j ≤ k) (f : BochnerWkp X k p t₀ t₁) :
    Lp X p (volume.restrict (Ioo t₀ t₁)) :=
  (f.mem_bochnerSobolev.2 j hj).choose_spec.2.toLp (f.mem_bochnerSobolev.2 j hj).choose

/-- Representative specification: `f.iteratedWeakDerivLp j hj` is a $j$-th weak derivative of
`f.toAEEqFun` on $(t_0, t_1)$. -/
theorem iteratedWeakDerivLp_spec (j : ℕ) (hj : j ≤ k) (f : BochnerWkp X k p t₀ t₁) :
    HasIteratedWeakDerivOn t₀ t₁ (⇑f.toAEEqFun) j (⇑(f.iteratedWeakDerivLp j hj)) :=
  (f.mem_bochnerSobolev.2 j hj).choose_spec.1.congr_ae_deriv
    (f.mem_bochnerSobolev.2 j hj).choose_spec.2.coeFn_toLp.symm

/-- Uniqueness characterization of `iteratedWeakDerivLp` in $L^p(t_0, t_1; X)$. -/
theorem iteratedWeakDerivLp_eq_toLp {j : ℕ} (hj : j ≤ k) (f : BochnerWkp X k p t₀ t₁)
    {g : ℝ → X} (hg : HasIteratedWeakDerivOn t₀ t₁ (⇑f.toAEEqFun) j g)
    (hgp : MemLp g p (volume.restrict (Ioo t₀ t₁))) :
    f.iteratedWeakDerivLp j hj = hgp.toLp g := by
  rw [iteratedWeakDerivLp, MemLp.toLp_eq_toLp_iff]
  exact (f.mem_bochnerSobolev.2 j hj).choose_spec.1.ae_eq hg

/-- Underlying $L^p(t_0, t_1; X)$ projection of $f \in W^{k, p}(t_0, t_1; X)$, defined as its
$0$-th weak derivative. -/
noncomputable def toLp (f : BochnerWkp X k p t₀ t₁) : Lp X p (volume.restrict (Ioo t₀ t₁)) :=
  f.iteratedWeakDerivLp 0 (Nat.zero_le k)

/-- Definitional unfolding of `BochnerWkp.toLp`. -/
lemma toLp_def (f : BochnerWkp X k p t₀ t₁) :
    f.toLp = f.iteratedWeakDerivLp 0 (Nat.zero_le k) := by
  rw [toLp]

@[simp]
theorem coe_toLp_eq_toAEEqFun (f : BochnerWkp X k p t₀ t₁) :
    (f.toLp : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) = f.toAEEqFun := by
  apply AEEqFun.ext
  exact (f.iteratedWeakDerivLp_spec 0 (Nat.zero_le k)).2.symm

@[simp]
theorem iteratedWeakDerivLp_zero (j : ℕ) (hj : j ≤ k) :
    (0 : BochnerWkp X k p t₀ t₁).iteratedWeakDerivLp j hj = 0 := by
  have hz : HasIteratedWeakDerivOn t₀ t₁ (⇑(0 : BochnerWkp X k p t₀ t₁).toAEEqFun) j 0 :=
    (hasIteratedWeakDerivOn_zero t₀ t₁ j).congr_ae AEEqFun.coeFn_zero.symm
  rw [iteratedWeakDerivLp_eq_toLp hj 0 hz MemLp.zero]
  simp

@[simp]
theorem iteratedWeakDerivLp_add (j : ℕ) (hj : j ≤ k) (f g : BochnerWkp X k p t₀ t₁) :
    (f + g).iteratedWeakDerivLp j hj = f.iteratedWeakDerivLp j hj + g.iteratedWeakDerivLp j hj := by
  have hadd : HasIteratedWeakDerivOn t₀ t₁ (⇑(f + g).toAEEqFun) j
      (⇑(f.iteratedWeakDerivLp j hj) + ⇑(g.iteratedWeakDerivLp j hj)) :=
    ((f.iteratedWeakDerivLp_spec j hj).add (g.iteratedWeakDerivLp_spec j hj)).congr_ae
      (AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun).symm
  rw [iteratedWeakDerivLp_eq_toLp hj (f + g) hadd ((Lp.memLp _).add (Lp.memLp _)),
    MemLp.toLp_add (Lp.memLp _) (Lp.memLp _), Lp.toLp_coeFn, Lp.toLp_coeFn]

@[simp]
theorem iteratedWeakDerivLp_neg (j : ℕ) (hj : j ≤ k) (f : BochnerWkp X k p t₀ t₁) :
    (-f).iteratedWeakDerivLp j hj = -f.iteratedWeakDerivLp j hj := by
  have hneg : HasIteratedWeakDerivOn t₀ t₁ (⇑(-f).toAEEqFun) j
      (-⇑(f.iteratedWeakDerivLp j hj)) :=
    (f.iteratedWeakDerivLp_spec j hj).neg.congr_ae (AEEqFun.coeFn_neg f.toAEEqFun).symm
  rw [iteratedWeakDerivLp_eq_toLp hj (-f) hneg (Lp.memLp _).neg,
    MemLp.toLp_neg (Lp.memLp _), Lp.toLp_coeFn]

@[simp]
theorem iteratedWeakDerivLp_sub (j : ℕ) (hj : j ≤ k) (f g : BochnerWkp X k p t₀ t₁) :
    (f - g).iteratedWeakDerivLp j hj = f.iteratedWeakDerivLp j hj - g.iteratedWeakDerivLp j hj := by
  have hsub : HasIteratedWeakDerivOn t₀ t₁ (⇑(f - g).toAEEqFun) j
      (⇑(f.iteratedWeakDerivLp j hj) - ⇑(g.iteratedWeakDerivLp j hj)) :=
    ((f.iteratedWeakDerivLp_spec j hj).sub (g.iteratedWeakDerivLp_spec j hj)).congr_ae
      (AEEqFun.coeFn_sub f.toAEEqFun g.toAEEqFun).symm
  rw [iteratedWeakDerivLp_eq_toLp hj (f - g) hsub ((Lp.memLp _).sub (Lp.memLp _)),
    MemLp.toLp_sub (Lp.memLp _) (Lp.memLp _), Lp.toLp_coeFn, Lp.toLp_coeFn]

@[simp]
theorem iteratedWeakDerivLp_smul (j : ℕ) (hj : j ≤ k) (c : ℝ) (f : BochnerWkp X k p t₀ t₁) :
    (c • f).iteratedWeakDerivLp j hj = c • f.iteratedWeakDerivLp j hj := by
  have hsmul : HasIteratedWeakDerivOn t₀ t₁ (⇑(c • f).toAEEqFun) j
      (c • ⇑(f.iteratedWeakDerivLp j hj)) :=
    ((f.iteratedWeakDerivLp_spec j hj).const_smul c).congr_ae
      (AEEqFun.coeFn_smul c f.toAEEqFun).symm
  rw [iteratedWeakDerivLp_eq_toLp hj (c • f) hsmul ((Lp.memLp _).const_smul c),
    MemLp.toLp_const_smul c (Lp.memLp _), Lp.toLp_coeFn]

/-- Sum norm $\|f\|_{W^{k, p}} = \sum_{j = 0}^k \|f^{(j)}\|_{L^p(t_0, t_1; X)}$ on
`BochnerWkp X k p t₀ t₁`. -/
noncomputable def addGroupNorm : AddGroupNorm (BochnerWkp X k p t₀ t₁) where
  toFun f := ∑ j : Fin (k + 1), ‖f.iteratedWeakDerivLp j.1 (Nat.lt_succ_iff.mp j.2)‖
  map_zero' := by simp
  add_le' f g := by
    simp only [iteratedWeakDerivLp_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ norm_add_le _ _
  neg' f := by simp
  eq_zero_of_map_eq_zero' f hf := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)] at hf
    have h0 : f.toLp = 0 := norm_eq_zero.mp (hf 0 (Finset.mem_univ 0))
    ext1
    rw [← coe_toLp_eq_toAEEqFun, h0]
    simp

/-- Normed additive commutative group structure on $W^{k, p}(t_0, t_1; X)$ induced by the sum norm
$\|f\|_{W^{k, p}} = \sum_{j = 0}^k \|f^{(j)}\|_{L^p}$. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BochnerWkp X k p t₀ t₁) :=
  addGroupNorm.toNormedAddCommGroup

/-- Definitional formula for the norm on `BochnerWkp X k p t₀ t₁`. -/
theorem norm_def (f : BochnerWkp X k p t₀ t₁) :
    ‖f‖ = ∑ j : Fin (k + 1), ‖f.iteratedWeakDerivLp j.1 (Nat.lt_succ_iff.mp j.2)‖ := by
  rfl

/-- Real normed-space structure on $W^{k, p}(t_0, t_1; X)$. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BochnerWkp X k p t₀ t₁) where
  norm_smul_le c f := by
    simp only [norm_def, iteratedWeakDerivLp_smul, norm_smul, ← Finset.mul_sum]
    exact le_rfl

/-- Every $j$-th weak derivative $L^p$ norm is bounded by the $W^{k, p}$ norm. -/
theorem norm_iteratedWeakDerivLp_le (j : ℕ) (hj : j ≤ k) (f : BochnerWkp X k p t₀ t₁) :
    ‖f.iteratedWeakDerivLp j hj‖ ≤ ‖f‖ := by
  let idx : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have h_eq : ‖f.iteratedWeakDerivLp j hj‖ =
      ‖f.iteratedWeakDerivLp idx.1 (Nat.lt_succ_iff.mp idx.2)‖ := rfl
  rw [norm_def, h_eq]
  exact Finset.single_le_sum
    (fun i _ ↦ norm_nonneg (f.iteratedWeakDerivLp i.1 (Nat.lt_succ_iff.mp i.2)))
    (Finset.mem_univ idx)

/-- Continuous $\mathbb{R}$-linear projection taking $f \in W^{k, p}(t_0, t_1; X)$ to its $j$-th
weak derivative in $L^p(t_0, t_1; X)$. -/
noncomputable def iteratedWeakDerivLpCLM (j : ℕ) (hj : j ≤ k) :
    BochnerWkp X k p t₀ t₁ →L[ℝ] Lp X p (volume.restrict (Ioo t₀ t₁)) :=
  LinearMap.mkContinuous
    { toFun := iteratedWeakDerivLp j hj
      map_add' := iteratedWeakDerivLp_add j hj
      map_smul' := iteratedWeakDerivLp_smul j hj }
    1 (fun f ↦ by
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using
        norm_iteratedWeakDerivLp_le j hj f)

@[simp, grind =]
theorem iteratedWeakDerivLpCLM_apply (j : ℕ) (hj : j ≤ k) (f : BochnerWkp X k p t₀ t₁) :
    iteratedWeakDerivLpCLM j hj f = f.iteratedWeakDerivLp j hj := by
  rw [iteratedWeakDerivLpCLM]; rfl

private lemma hasWeakLineDerivOn_succ_iteratedWeakDerivLp {j : ℕ} (hj1 : j + 1 ≤ k)
    (f : BochnerWkp X k p t₀ t₁) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (⇑(f.iteratedWeakDerivLp j (Nat.le_of_succ_le hj1)))
      (⇑(f.iteratedWeakDerivLp (j + 1) hj1)) 1 := by
  obtain ⟨u, hu, hd⟩ := f.iteratedWeakDerivLp_spec (j + 1) hj1
  exact hd.congr_ae (hu.ae_eq (f.iteratedWeakDerivLp_spec j (Nat.le_of_succ_le hj1)))

/-- Completeness of the Bochner–Sobolev space $W^{k, p}(t_0, t_1; X)$ for $1 \le p \le \infty$ and
any real Banach space $X$. -/
noncomputable instance instCompleteSpace : CompleteSpace (BochnerWkp X k p t₀ t₁) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : ∀ i : Fin (k + 1),
      CauchySeq fun n ↦ (u n).iteratedWeakDerivLp i.1 (Nat.lt_succ_iff.mp i.2) :=
    fun i ↦ (iteratedWeakDerivLpCLM i.1
      (Nat.lt_succ_iff.mp i.2)).uniformContinuous.comp_cauchySeq hu
  choose g hg using fun i ↦ cauchySeq_tendsto_of_complete (hcauchy i)
  have hderiv : ∀ (j : ℕ) (hj : j ≤ k),
      HasIteratedWeakDerivOn t₀ t₁ (⇑(g 0)) j (⇑(g ⟨j, Nat.lt_succ_of_le hj⟩)) := by
    intro j
    induction j with
    | zero =>
      exact fun _ ↦ ⟨memLp_locallyIntegrableOn_Ioo Fact.out (Lp.memLp (g 0)), EventuallyEq.rfl⟩
    | succ j ih =>
      intro hj1
      have hj : j ≤ k := Nat.le_of_succ_le hj1
      refine ⟨⇑(g ⟨j, Nat.lt_succ_of_le hj⟩), ih hj, ?_⟩
      exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
        (memLp_locallyIntegrableOn_Ioo Fact.out (Lp.memLp _))
        (memLp_locallyIntegrableOn_Ioo Fact.out (Lp.memLp _))
        (fun n ↦ hasWeakLineDerivOn_succ_iteratedWeakDerivLp hj1 (u n))
        (tendsto_lintegral_enorm_sub_of_tendsto_lp (hg ⟨j, Nat.lt_succ_of_le hj⟩))
        (tendsto_lintegral_enorm_sub_of_tendsto_lp (hg ⟨j + 1, Nat.lt_succ_of_le hj1⟩))
  let flim : BochnerWkp X k p t₀ t₁ :=
    ⟨(g 0 : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X),
      ⟨Lp.memLp (g 0), fun j hj ↦
        ⟨⇑(g ⟨j, Nat.lt_succ_of_le hj⟩), hderiv j hj, Lp.memLp _⟩⟩⟩
  have hflim_eq : ∀ i : Fin (k + 1),
      flim.iteratedWeakDerivLp i.1 (Nat.lt_succ_iff.mp i.2) = g i := fun i ↦ by
    rw [iteratedWeakDerivLp_eq_toLp (Nat.lt_succ_iff.mp i.2) flim
      (hderiv i.1 (Nat.lt_succ_iff.mp i.2)) (Lp.memLp (g i)), Lp.toLp_coeFn]
  refine ⟨flim, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simp_rw [norm_def, iteratedWeakDerivLp_sub, hflim_eq]
  suffices ∀ s : Finset (Fin (k + 1)),
      Tendsto (fun n ↦ ∑ i ∈ s,
        ‖(u n).iteratedWeakDerivLp i.1 (Nat.lt_succ_iff.mp i.2) - g i‖) atTop (𝓝 0) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hg i)).add ih

end BochnerWkp

/-- Canonical linear isometric equivalence $W^{0, p}(t_0, t_1; X) \simeq_{l i} L^p(t_0, t_1; X)$
for $1 \le p \le \infty$. -/
noncomputable def bochnerWkpZeroLinearIsometryEquiv
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) :
    BochnerWkp X 0 p t₀ t₁ ≃ₗᵢ[ℝ] Lp X p (volume.restrict (Ioo t₀ t₁)) where
  toFun := BochnerWkp.toLp
  map_add' f g := BochnerWkp.iteratedWeakDerivLp_add 0 (Nat.zero_le 0) f g
  map_smul' c f := by simp [BochnerWkp.toLp_def]
  invFun g := ⟨g.1, by rw [bochnerSobolevSubmodule_zero_eq_lpSubmodule Fact.out]; exact g.2⟩
  left_inv f := BochnerWkp.ext (BochnerWkp.coe_toLp_eq_toAEEqFun f)
  right_inv g := Subtype.ext (BochnerWkp.coe_toLp_eq_toAEEqFun _)
  norm_map' f := by
    change ‖f.toLp‖ = ‖f‖
    simp [BochnerWkp.norm_def, BochnerWkp.toLp_def]

@[simp, grind =]
theorem bochnerWkpZeroLinearIsometryEquiv_apply
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ} (f : BochnerWkp X 0 p t₀ t₁) :
    bochnerWkpZeroLinearIsometryEquiv X p t₀ t₁ f = f.toLp := by
  rw [bochnerWkpZeroLinearIsometryEquiv]; rfl

@[simp, grind =]
theorem bochnerWkpZeroLinearIsometryEquiv_symm_toAEEqFun
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ} (g : Lp X p (volume.restrict (Ioo t₀ t₁))) :
    ((bochnerWkpZeroLinearIsometryEquiv X p t₀ t₁).symm g).toAEEqFun = g.1 := by
  rw [bochnerWkpZeroLinearIsometryEquiv]; rfl

end BochnerWkp

end Papers.arxiv_2408_10180
