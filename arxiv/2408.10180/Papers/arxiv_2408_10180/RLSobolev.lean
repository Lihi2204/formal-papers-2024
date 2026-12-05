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

public import Papers.arxiv_2408_10180.WeakRLDeriv

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Vector-Valued Riemann–Liouville Fractional Sobolev Spaces on Bounded Intervals

Develops the vector-valued Riemann–Liouville fractional Sobolev membership predicate and submodule
$W_{RL}^{\alpha, p}(t_0, t_1; X)$ on bounded open intervals $(t_0, t_1)$ with values in a real
Banach space $X$, together with the bundled Banach space `BochnerRLSobolev` equipped with the norm
$$\|f\|_{W_{RL}^{\alpha, p}} = \|f\|_{W^{\lceil \alpha \rceil - 1, p}} +
  \|D_{t_0, t}^\alpha f\|_{L^p}$$
and its continuous linear projections to $W^{\lceil \alpha \rceil - 1, p}(t_0, t_1; X)$ and
$L^p(t_0, t_1; X)$.

## Main declarations

- `Papers.«arxiv-2408.10180».MemRLSobolev`, `Papers.«arxiv-2408.10180».rlSobolevSubmodule`:
  function-level membership predicate and $\mathbb{R}$-submodule
  $W_{RL}^{\alpha, p}(t_0, t_1; X) \le (\mathbb{R} \to_\mu X)$ for
  $\mu = \mathrm{volume}|_{(t_0, t_1)}$.
- `Papers.«arxiv-2408.10180».rlSobolevSubmodule_le_bochnerSobolevSubmodule`,
  `Papers.«arxiv-2408.10180».rlSobolevSubmodule_anti_exp`: submodule inclusion into
  $W^{\lceil \alpha \rceil - 1, p}(t_0, t_1; X)$ and monotonicity in the integrability exponent $p$.
- `Papers.«arxiv-2408.10180».BochnerRLSobolev`,
  `Papers.«arxiv-2408.10180».BochnerRLSobolev.toBochnerWkpCLM`,
  `Papers.«arxiv-2408.10180».BochnerRLSobolev.weakRLDerivLpCLM`,
  `Papers.«arxiv-2408.10180».BochnerRLSobolev.instCompleteSpace`,
  `Papers.«arxiv-2408.10180».completeSpace_bochnerRLSobolev`: bundled Banach space
  $W_{RL}^{\alpha, p}(t_0, t_1; X)$ and continuous linear projections.

## Source correspondence

* `main.tex` (Section 3, Definition 7, `\label{sobolevriemann}`,
  lines 175–176):
  - `Papers.«arxiv-2408.10180».MemRLSobolev`,
    `Papers.«arxiv-2408.10180».rlSobolevSubmodule`,
    `Papers.«arxiv-2408.10180».rlSobolevSubmodule_le_bochnerSobolevSubmodule`,
    `Papers.«arxiv-2408.10180».rlSobolevSubmodule_anti_exp`.
* `main.tex` (Section 3, Proposition 8, lines 178–185):
  - `Papers.«arxiv-2408.10180».BochnerRLSobolev`,
    `Papers.«arxiv-2408.10180».BochnerRLSobolev.toBochnerWkp`,
    `Papers.«arxiv-2408.10180».BochnerRLSobolev.toBochnerWkpCLM`,
    `Papers.«arxiv-2408.10180».BochnerRLSobolev.weakRLDerivLp`,
    `Papers.«arxiv-2408.10180».BochnerRLSobolev.weakRLDerivLpCLM`,
    `Papers.«arxiv-2408.10180».BochnerRLSobolev.instCompleteSpace`,
    `Papers.«arxiv-2408.10180».completeSpace_bochnerRLSobolev`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Definition 7: Fractional Sobolev Predicate and Submodule $W_{RL}^{\alpha, p}$ -/

/-- Every function in $L^p(t_0, t_1; X)$ for $1 \le p \le \infty$ is Bochner-integrable on the
bounded open interval $(t_0, t_1)$. -/
lemma integrableOn_Ioo_of_memLp {X : Type*} [NormedAddCommGroup X]
    {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hp : 1 ≤ p) (hf : MemLp f p (volume.restrict (Ioo t₀ t₁))) :
    IntegrableOn f (Ioo t₀ t₁) := by
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  exact memLp_one_iff_integrable.mp (hf.mono_exponent hp)

/-- Membership of $f : \mathbb{R} \to X$ in the Riemann–Liouville fractional Sobolev space
$W_{RL}^{\alpha, p}(t_0, t_1; X)$ on $(t_0, t_1)$: $f$ and all its weak derivatives up to order
$\lceil \alpha \rceil - 1$ belong to $L^p(t_0, t_1; X)$, and $f$ admits a weak Riemann–Liouville
fractional derivative $D_{t_0, t}^\alpha f$ on $(t_0, t_1)$ belonging to $L^p(t_0, t_1; X)$. -/
def MemRLSobolev (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (α : ℝ) (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  MemLp f p (volume.restrict (Ioo t₀ t₁)) ∧
    (∀ j ≤ ⌈α⌉₊ - 1, ∃ g : ℝ → X,
      HasIteratedWeakDerivOn t₀ t₁ f j g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁))) ∧
    ∃ g : ℝ → X, HasWeakRLDerivOn α t₀ t₁ f g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁))

section RLSobolevSubmodule

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Definitional unfolding of `MemRLSobolev`. -/
lemma memRLSobolev_def (α : ℝ) (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) :
    MemRLSobolev X α p t₀ t₁ f =
      (MemLp f p (volume.restrict (Ioo t₀ t₁)) ∧
        (∀ j ≤ ⌈α⌉₊ - 1, ∃ g : ℝ → X,
          HasIteratedWeakDerivOn t₀ t₁ f j g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁))) ∧
        ∃ g : ℝ → X, HasWeakRLDerivOn α t₀ t₁ f g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁))) := by
  rw [MemRLSobolev]

@[grind =]
theorem memRLSobolev_iff {α : ℝ} {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X} :
    MemRLSobolev X α p t₀ t₁ f ↔
      MemLp f p (volume.restrict (Ioo t₀ t₁)) ∧
        (∀ j ≤ ⌈α⌉₊ - 1, ∃ g : ℝ → X,
          HasIteratedWeakDerivOn t₀ t₁ f j g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁))) ∧
        ∃ g : ℝ → X, HasWeakRLDerivOn α t₀ t₁ f g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁)) := by
  rw [MemRLSobolev]

/-- The zero function belongs to $W_{RL}^{\alpha, p}(t_0, t_1; X)$ for all parameters. -/
@[simp]
theorem memRLSobolev_zero [CompleteSpace X] (α : ℝ) (p : ℝ≥0∞) (t₀ t₁ : ℝ) :
    MemRLSobolev X α p t₀ t₁ (0 : ℝ → X) :=
  ⟨MemLp.zero, fun j _ ↦ ⟨0, hasIteratedWeakDerivOn_zero t₀ t₁ j, MemLp.zero⟩,
    0, hasWeakRLDerivOn_zero α t₀ t₁, MemLp.zero⟩

/-- `MemRLSobolev` respects almost-everywhere equality on $(t_0, t_1)$. -/
theorem MemRLSobolev.congr_ae {α : ℝ} {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f₁ f₂ : ℝ → X}
    (hf : MemRLSobolev X α p t₀ t₁ f₁) (hae : f₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] f₂) :
    MemRLSobolev X α p t₀ t₁ f₂ := by
  rcases hf with ⟨h0, hiter, g, hg, hgp⟩
  exact ⟨h0.ae_eq hae, fun j hj ↦ let ⟨u, hu, hup⟩ := hiter j hj; ⟨u, hu.congr_ae hae, hup⟩,
    g, hg.congr_ae hae, hgp⟩

/-- Almost-everywhere congruence equivalence for `MemRLSobolev` on $(t_0, t_1)$. -/
theorem memRLSobolev_congr_ae {α : ℝ} {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f₁ f₂ : ℝ → X}
    (hae : f₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] f₂) :
    MemRLSobolev X α p t₀ t₁ f₁ ↔ MemRLSobolev X α p t₀ t₁ f₂ :=
  ⟨fun h ↦ h.congr_ae hae, fun h ↦ h.congr_ae hae.symm⟩

/-- `MemRLSobolev` is closed under real scalar multiplication. -/
theorem MemRLSobolev.const_smul {α : ℝ} {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemRLSobolev X α p t₀ t₁ f) (c : ℝ) : MemRLSobolev X α p t₀ t₁ (c • f) := by
  rcases hf with ⟨h0, hiter, g, hg, hgp⟩
  exact ⟨h0.const_smul c, fun j hj ↦ let ⟨u, hu, hup⟩ := hiter j hj
    ⟨c • u, hu.const_smul c, hup.const_smul c⟩, c • g, hg.const_smul c, hgp.const_smul c⟩

/-- `MemRLSobolev` is closed under negation. -/
theorem MemRLSobolev.neg {α : ℝ} {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemRLSobolev X α p t₀ t₁ f) : MemRLSobolev X α p t₀ t₁ (-f) := by
  simpa using hf.const_smul (-1 : ℝ)

/-- For $1 \le p$, `MemRLSobolev` is closed under addition. -/
theorem MemRLSobolev.add {α : ℝ} {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f₁ f₂ : ℝ → X} (hp : 1 ≤ p)
    (hf₁ : MemRLSobolev X α p t₀ t₁ f₁) (hf₂ : MemRLSobolev X α p t₀ t₁ f₂) :
    MemRLSobolev X α p t₀ t₁ (f₁ + f₂) := by
  rcases hf₁ with ⟨h0₁, hiter₁, g₁, hg₁, hgp₁⟩; rcases hf₂ with ⟨h0₂, hiter₂, g₂, hg₂, hgp₂⟩
  exact ⟨h0₁.add h0₂, fun j hj ↦ let ⟨u₁, hu₁, hup₁⟩ := hiter₁ j hj
    let ⟨u₂, hu₂, hup₂⟩ := hiter₂ j hj; ⟨u₁ + u₂, hu₁.add hu₂, hup₁.add hup₂⟩, g₁ + g₂,
    hg₁.add (integrableOn_Ioo_of_memLp hp h0₁) (integrableOn_Ioo_of_memLp hp h0₂) hg₂,
    hgp₁.add hgp₂⟩

/-- For $1 \le p$, `MemRLSobolev` is closed under subtraction. -/
theorem MemRLSobolev.sub {α : ℝ} {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f₁ f₂ : ℝ → X} (hp : 1 ≤ p)
    (hf₁ : MemRLSobolev X α p t₀ t₁ f₁) (hf₂ : MemRLSobolev X α p t₀ t₁ f₂) :
    MemRLSobolev X α p t₀ t₁ (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using hf₁.add hp hf₂.neg

variable [CompleteSpace X]

variable (X) in
/-- The $\mathbb{R}$-submodule $W_{RL}^{\alpha, p}(t_0, t_1; X)$ of $\mathbb{R} \to_{\mu} X$
($\mu = \mathrm{volume}|_{(t_0, t_1)}$, $1 \le p \le \infty$) consisting of classes in
$W^{\lceil \alpha \rceil - 1, p}(t_0, t_1; X)$ whose weak Riemann–Liouville fractional derivative
$D_{t_0, t}^\alpha f$ exists on $(t_0, t_1)$ and belongs to $L^p(t_0, t_1; X)$. -/
noncomputable def rlSobolevSubmodule (α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) :
    Submodule ℝ (ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) where
  carrier := {f | f ∈ bochnerSobolevSubmodule X (⌈α⌉₊ - 1) p t₀ t₁ ∧
    ∃ g : ℝ → X, HasWeakRLDerivOn α t₀ t₁ (⇑f) g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁))}
  zero_mem' := ⟨(bochnerSobolevSubmodule X (⌈α⌉₊ - 1) p t₀ t₁).zero_mem,
    0, (hasWeakRLDerivOn_zero α t₀ t₁).congr_ae AEEqFun.coeFn_zero.symm, MemLp.zero⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    obtain ⟨g₁, hg₁, hgp₁⟩ := hf₁.2; obtain ⟨g₂, hg₂, hgp₂⟩ := hf₂.2
    exact ⟨(bochnerSobolevSubmodule X (⌈α⌉₊ - 1) p t₀ t₁).add_mem hf₁.1 hf₂.1, g₁ + g₂,
      (hg₁.add (integrableOn_Ioo_of_memLp Fact.out (mem_bochnerSobolevSubmodule_iff.mp hf₁.1).1)
        (integrableOn_Ioo_of_memLp Fact.out (mem_bochnerSobolevSubmodule_iff.mp hf₂.1).1)
        hg₂).congr_ae (AEEqFun.coeFn_add f₁ f₂).symm, hgp₁.add hgp₂⟩
  smul_mem' c {f} hf := by
    obtain ⟨g, hg, hgp⟩ := hf.2
    exact ⟨(bochnerSobolevSubmodule X (⌈α⌉₊ - 1) p t₀ t₁).smul_mem c hf.1, c • g,
      (hg.const_smul c).congr_ae (AEEqFun.coeFn_smul c f).symm, hgp.const_smul c⟩

/-- Definitional unfolding of the carrier of `rlSobolevSubmodule`. -/
lemma rlSobolevSubmodule_def (α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) :
    (rlSobolevSubmodule X α p t₀ t₁ : Set (ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X)) =
      {f | f ∈ bochnerSobolevSubmodule X (⌈α⌉₊ - 1) p t₀ t₁ ∧
        ∃ g : ℝ → X,
          HasWeakRLDerivOn α t₀ t₁ (⇑f) g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁))} := by
  rw [rlSobolevSubmodule]; rfl

@[simp, grind =]
theorem mem_rlSobolevSubmodule_iff {α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ}
    {f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X} :
    f ∈ rlSobolevSubmodule X α p t₀ t₁ ↔
      f ∈ bochnerSobolevSubmodule X (⌈α⌉₊ - 1) p t₀ t₁ ∧
        ∃ g : ℝ → X,
          HasWeakRLDerivOn α t₀ t₁ (⇑f) g ∧ MemLp g p (volume.restrict (Ioo t₀ t₁)) := by
  rw [rlSobolevSubmodule]; rfl

/-- Equivalence between `f ∈ rlSobolevSubmodule X α p t₀ t₁` and `MemRLSobolev X α p t₀ t₁ (⇑f)`. -/
theorem mem_rlSobolevSubmodule_iff_memRLSobolev {α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ}
    {f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X} :
    f ∈ rlSobolevSubmodule X α p t₀ t₁ ↔ MemRLSobolev X α p t₀ t₁ (⇑f) := by
  rw [mem_rlSobolevSubmodule_iff, mem_bochnerSobolevSubmodule_iff, memRLSobolev_iff, and_assoc]

variable (X) in
/-- $W_{RL}^{\alpha, p}(t_0, t_1; X)$ is a submodule of
$W^{\lceil \alpha \rceil - 1, p}(t_0, t_1; X)$. -/
theorem rlSobolevSubmodule_le_bochnerSobolevSubmodule (α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (t₀ t₁ : ℝ) :
    rlSobolevSubmodule X α p t₀ t₁ ≤ bochnerSobolevSubmodule X (⌈α⌉₊ - 1) p t₀ t₁ :=
  fun _ hf ↦ (mem_rlSobolevSubmodule_iff.mp hf).1

variable (X) in
/-- Monotonicity of $W_{RL}^{\alpha, p}(t_0, t_1; X)$ in the integrability exponent on bounded
intervals: for $1 \le p \le q$, $W_{RL}^{\alpha, q}(t_0, t_1; X) \le
W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
theorem rlSobolevSubmodule_anti_exp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (α t₀ t₁ : ℝ) (hpq : p ≤ q) :
    rlSobolevSubmodule X α q t₀ t₁ ≤ rlSobolevSubmodule X α p t₀ t₁ := by
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  intro f hf; rw [mem_rlSobolevSubmodule_iff] at hf ⊢; obtain ⟨hW, g, hg, hgq⟩ := hf
  exact ⟨bochnerSobolevSubmodule_anti_exp (⌈α⌉₊ - 1) t₀ t₁ hpq hW, g, hg, hgq.mono_exponent hpq⟩

end RLSobolevSubmodule

/-! ### Proposition 8: Bundled Banach Space `BochnerRLSobolev` -/

section BochnerRLSobolev

private lemma tendsto_setIntegral_norm_sub_of_tendsto_lp
    {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ}
    {u : ℕ → Lp X p (volume.restrict (Ioo t₀ t₁))} {g : Lp X p (volume.restrict (Ioo t₀ t₁))}
    (hu : Tendsto u atTop (𝓝 g)) :
    Tendsto (fun n ↦ ∫ x in Ioo t₀ t₁, ‖u n x - g x‖) atTop (𝓝 0) := by
  let μ := volume.restrict (Ioo t₀ t₁)
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  let C : ℝ≥0∞ := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hC_ne : C ≠ ∞ := by
    have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
      simp only [ENNReal.toReal_one, div_one, sub_nonneg]
      rcases eq_or_ne p ∞ with rfl | hpt
      · simp
      · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt (Fact.out : 1 ≤ p)
        exact (one_div_le (zero_lt_one.trans_le hp1) zero_lt_one).mpr (by simpa using hp1)
    exact ENNReal.rpow_ne_top_of_nonneg hexp (by simp [μ])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).mul_const C.toReal)
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hsub : (fun x ↦ ‖u n x - g x‖) =ᵐ[μ] fun x ↦ ‖(u n - g) x‖ :=
    (Lp.coeFn_sub (u n) g).symm.mono fun _ hx ↦ by dsimp only; rw [← Pi.sub_apply, hx]
  have hint : Integrable (⇑(u n - g)) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp (u n - g)).mono_exponent Fact.out)
  have hle_enn : ENNReal.ofReal (∫ x, ‖(u n - g) x‖ ∂μ) ≤ eLpNorm (⇑(u n - g)) p μ * C := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hint,
      ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos Fact.out zero_lt_one
  calc ∫ x in Ioo t₀ t₁, ‖u n x - g x‖
      = (ENNReal.ofReal (∫ x, ‖(u n - g) x‖ ∂μ)).toReal := by
        rw [integral_congr_ae hsub, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    _ ≤ (eLpNorm (⇑(u n - g)) p μ * C).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) hC_ne) hle_enn
    _ = ‖u n - g‖ * C.toReal := by rw [ENNReal.toReal_mul, Lp.norm_def]

private lemma coeFn_riemannLiouvilleLpCLM_eq_ext
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ δ : ℝ} (hδ : 0 ≤ δ)
    (v : Lp X p (volume.restrict (Ioo t₀ t₁))) :
    ⇑(riemannLiouvilleLpCLM X δ p t₀ t₁ v) =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegralExt δ t₀ (⇑v) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp
  · rw [riemannLiouvilleIntegralExt_of_pos hδ_pos]
    exact coeFn_riemannLiouvilleLpCLM_of_pos hδ_pos v

/-- Bundled Riemann–Liouville fractional Sobolev space $W_{RL}^{\alpha, p}(t_0, t_1; X)$ on
$(t_0, t_1)$ for $1 \le p \le \infty$, equipped with the norm
$\|f\|_{W_{RL}^{\alpha, p}} = \|f\|_{W^{\lceil \alpha \rceil - 1, p}} +
\|D_{t_0, t}^\alpha f\|_{L^p}$. -/
@[ext]
structure BochnerRLSobolev (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) where
  /-- Underlying almost-everywhere equivalence class on $(t_0, t_1)$. -/
  toAEEqFun : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X
  /-- Proof that `toAEEqFun` belongs to `rlSobolevSubmodule X α p t₀ t₁`. -/
  mem_rlSobolev : toAEEqFun ∈ rlSobolevSubmodule X α p t₀ t₁

namespace BochnerRLSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ}

/-- `BochnerRLSobolev.toAEEqFun` is injective. -/
theorem toAEEqFun_injective : Function.Injective (toAEEqFun : BochnerRLSobolev X α p t₀ t₁ → _) :=
  fun _ _ ↦ BochnerRLSobolev.ext

/-- Zero element of $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instZero : Zero (BochnerRLSobolev X α p t₀ t₁) :=
  ⟨⟨0, (rlSobolevSubmodule X α p t₀ t₁).zero_mem⟩⟩

/-- Addition on $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instAdd : Add (BochnerRLSobolev X α p t₀ t₁) :=
  ⟨fun f g ↦ ⟨f.1 + g.1, (rlSobolevSubmodule X α p t₀ t₁).add_mem f.2 g.2⟩⟩

/-- Negation on $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instNeg : Neg (BochnerRLSobolev X α p t₀ t₁) :=
  ⟨fun f ↦ ⟨-f.1, (rlSobolevSubmodule X α p t₀ t₁).neg_mem f.2⟩⟩

/-- Subtraction on $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instSub : Sub (BochnerRLSobolev X α p t₀ t₁) :=
  ⟨fun f g ↦ ⟨f.1 - g.1, (rlSobolevSubmodule X α p t₀ t₁).sub_mem f.2 g.2⟩⟩

/-- Natural-number scalar action on $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instSMulNat : SMul ℕ (BochnerRLSobolev X α p t₀ t₁) :=
  ⟨fun n f ↦ ⟨n • f.1, (rlSobolevSubmodule X α p t₀ t₁).nsmul_mem f.2 n⟩⟩

/-- Integer scalar action on $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instSMulInt : SMul ℤ (BochnerRLSobolev X α p t₀ t₁) :=
  ⟨fun n f ↦ ⟨n • f.1, (rlSobolevSubmodule X α p t₀ t₁).toAddSubgroup.zsmul_mem f.2 n⟩⟩

/-- Real scalar multiplication on $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instSMulReal : SMul ℝ (BochnerRLSobolev X α p t₀ t₁) :=
  ⟨fun c f ↦ ⟨c • f.1, (rlSobolevSubmodule X α p t₀ t₁).smul_mem c f.2⟩⟩

@[simp] theorem toAEEqFun_zero : (0 : BochnerRLSobolev X α p t₀ t₁).toAEEqFun = 0 := by rfl
@[simp] theorem toAEEqFun_add (f g : BochnerRLSobolev X α p t₀ t₁) :
    (f + g).toAEEqFun = f.toAEEqFun + g.toAEEqFun := by rfl
@[simp] theorem toAEEqFun_neg (f : BochnerRLSobolev X α p t₀ t₁) :
    (-f).toAEEqFun = -f.toAEEqFun := by rfl
@[simp] theorem toAEEqFun_sub (f g : BochnerRLSobolev X α p t₀ t₁) :
    (f - g).toAEEqFun = f.toAEEqFun - g.toAEEqFun := by rfl
@[simp] theorem toAEEqFun_smul (c : ℝ) (f : BochnerRLSobolev X α p t₀ t₁) :
    (c • f).toAEEqFun = c • f.toAEEqFun := by rfl

/-- Additive commutative group structure on $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instAddCommGroup : AddCommGroup (BochnerRLSobolev X α p t₀ t₁) :=
  toAEEqFun_injective.addCommGroup toAEEqFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instModule : Module ℝ (BochnerRLSobolev X α p t₀ t₁) :=
  toAEEqFun_injective.module ℝ ⟨⟨toAEEqFun, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Canonical projection from $W_{RL}^{\alpha, p}(t_0, t_1; X)$ to the underlying integer-order
Bochner–Sobolev space $W^{\lceil \alpha \rceil - 1, p}(t_0, t_1; X)$. -/
noncomputable def toBochnerWkp (f : BochnerRLSobolev X α p t₀ t₁) :
    BochnerWkp X (⌈α⌉₊ - 1) p t₀ t₁ :=
  ⟨f.toAEEqFun, (mem_rlSobolevSubmodule_iff.mp f.mem_rlSobolev).1⟩

/-- Definitional unfolding of `BochnerRLSobolev.toBochnerWkp`. -/
lemma toBochnerWkp_def (f : BochnerRLSobolev X α p t₀ t₁) :
    f.toBochnerWkp = ⟨f.toAEEqFun, (mem_rlSobolevSubmodule_iff.mp f.mem_rlSobolev).1⟩ := by
  rw [toBochnerWkp]

@[simp, grind =]
theorem toBochnerWkp_toAEEqFun (f : BochnerRLSobolev X α p t₀ t₁) :
    f.toBochnerWkp.toAEEqFun = f.toAEEqFun := by rw [toBochnerWkp]

/-- `BochnerRLSobolev.toBochnerWkp` is injective. -/
theorem toBochnerWkp_injective :
    Function.Injective (toBochnerWkp : BochnerRLSobolev X α p t₀ t₁ → _) :=
  fun _ _ h ↦ BochnerRLSobolev.ext (by simpa using congrArg BochnerWkp.toAEEqFun h)

@[simp] theorem toBochnerWkp_zero : (0 : BochnerRLSobolev X α p t₀ t₁).toBochnerWkp = 0 := by
  ext1; simp
@[simp] theorem toBochnerWkp_add (f g : BochnerRLSobolev X α p t₀ t₁) :
    (f + g).toBochnerWkp = f.toBochnerWkp + g.toBochnerWkp := by ext1; simp
@[simp] theorem toBochnerWkp_neg (f : BochnerRLSobolev X α p t₀ t₁) :
    (-f).toBochnerWkp = -f.toBochnerWkp := by ext1; simp
@[simp] theorem toBochnerWkp_sub (f g : BochnerRLSobolev X α p t₀ t₁) :
    (f - g).toBochnerWkp = f.toBochnerWkp - g.toBochnerWkp := by ext1; simp
@[simp] theorem toBochnerWkp_smul (c : ℝ) (f : BochnerRLSobolev X α p t₀ t₁) :
    (c • f).toBochnerWkp = c • f.toBochnerWkp := by ext1; simp

/-- Canonical weak Riemann–Liouville fractional derivative
$D_{t_0, t}^\alpha f \in L^p(t_0, t_1; X)$ of $f \in W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable def weakRLDerivLp (f : BochnerRLSobolev X α p t₀ t₁) :
    Lp X p (volume.restrict (Ioo t₀ t₁)) :=
  (mem_rlSobolevSubmodule_iff.mp f.mem_rlSobolev).2.choose_spec.2.toLp
    (mem_rlSobolevSubmodule_iff.mp f.mem_rlSobolev).2.choose

/-- Representative specification: `f.weakRLDerivLp` is a weak Riemann–Liouville fractional
derivative of order $\alpha$ of `f.toAEEqFun` on $(t_0, t_1)$. -/
theorem weakRLDerivLp_spec (f : BochnerRLSobolev X α p t₀ t₁) :
    HasWeakRLDerivOn α t₀ t₁ (⇑f.toAEEqFun) (⇑f.weakRLDerivLp) :=
  (mem_rlSobolevSubmodule_iff.mp f.mem_rlSobolev).2.choose_spec.1.congr_ae_deriv
    (mem_rlSobolevSubmodule_iff.mp f.mem_rlSobolev).2.choose_spec.2.coeFn_toLp.symm

/-- Uniqueness characterization of `BochnerRLSobolev.weakRLDerivLp` in $L^p(t_0, t_1; X)$. -/
theorem weakRLDerivLp_eq_toLp (f : BochnerRLSobolev X α p t₀ t₁) {g : ℝ → X}
    (hg : HasWeakRLDerivOn α t₀ t₁ (⇑f.toAEEqFun) g)
    (hgp : MemLp g p (volume.restrict (Ioo t₀ t₁))) :
    f.weakRLDerivLp = hgp.toLp g := by
  rw [weakRLDerivLp, MemLp.toLp_eq_toLp_iff]
  exact (mem_rlSobolevSubmodule_iff.mp f.mem_rlSobolev).2.choose_spec.1.ae_eq hg

@[simp]
theorem weakRLDerivLp_zero : (0 : BochnerRLSobolev X α p t₀ t₁).weakRLDerivLp = 0 := by
  have hz := (hasWeakRLDerivOn_zero (X := X) α t₀ t₁).congr_ae AEEqFun.coeFn_zero.symm
  rw [weakRLDerivLp_eq_toLp 0 hz MemLp.zero]; simp

@[simp]
theorem weakRLDerivLp_add (f g : BochnerRLSobolev X α p t₀ t₁) :
    (f + g).weakRLDerivLp = f.weakRLDerivLp + g.weakRLDerivLp := by
  have hi₁ := integrableOn_Ioo_of_memLp Fact.out
    (mem_bochnerSobolevSubmodule_iff.mp (mem_rlSobolevSubmodule_iff.mp f.2).1).1
  have hi₂ := integrableOn_Ioo_of_memLp Fact.out
    (mem_bochnerSobolevSubmodule_iff.mp (mem_rlSobolevSubmodule_iff.mp g.2).1).1
  have hadd := (f.weakRLDerivLp_spec.add hi₁ hi₂ g.weakRLDerivLp_spec).congr_ae
    (AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun).symm
  rw [weakRLDerivLp_eq_toLp (f + g) hadd ((Lp.memLp _).add (Lp.memLp _)),
    MemLp.toLp_add (Lp.memLp _) (Lp.memLp _), Lp.toLp_coeFn, Lp.toLp_coeFn]

@[simp]
theorem weakRLDerivLp_smul (c : ℝ) (f : BochnerRLSobolev X α p t₀ t₁) :
    (c • f).weakRLDerivLp = c • f.weakRLDerivLp := by
  have hsmul := (f.weakRLDerivLp_spec.const_smul c).congr_ae
    (AEEqFun.coeFn_smul c f.toAEEqFun).symm
  rw [weakRLDerivLp_eq_toLp (c • f) hsmul ((Lp.memLp _).const_smul c),
    MemLp.toLp_const_smul c (Lp.memLp _), Lp.toLp_coeFn]

@[simp]
theorem weakRLDerivLp_neg (f : BochnerRLSobolev X α p t₀ t₁) :
    (-f).weakRLDerivLp = -f.weakRLDerivLp := by simpa using weakRLDerivLp_smul (-1 : ℝ) f

@[simp]
theorem weakRLDerivLp_sub (f g : BochnerRLSobolev X α p t₀ t₁) :
    (f - g).weakRLDerivLp = f.weakRLDerivLp - g.weakRLDerivLp := by
  rw [sub_eq_add_neg, weakRLDerivLp_add, weakRLDerivLp_neg, sub_eq_add_neg]

/-- Graph norm $\|f\|_{W_{RL}^{\alpha, p}} = \|f\|_{W^{\lceil \alpha \rceil - 1, p}} +
\|D_{t_0, t}^\alpha f\|_{L^p}$ on `BochnerRLSobolev X α p t₀ t₁`. -/
noncomputable def addGroupNorm : AddGroupNorm (BochnerRLSobolev X α p t₀ t₁) where
  toFun f := ‖f.toBochnerWkp‖ + ‖f.weakRLDerivLp‖
  map_zero' := by simp
  add_le' f g := by
    simp only [toBochnerWkp_add, weakRLDerivLp_add]
    linarith [norm_add_le f.toBochnerWkp g.toBochnerWkp,
      norm_add_le f.weakRLDerivLp g.weakRLDerivLp]
  neg' f := by simp
  eq_zero_of_map_eq_zero' f hf := toBochnerWkp_injective (norm_eq_zero.mp
    (le_antisymm (by linarith [norm_nonneg f.weakRLDerivLp]) (norm_nonneg _)))

/-- Normed additive commutative group structure on $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (BochnerRLSobolev X α p t₀ t₁) :=
  addGroupNorm.toNormedAddCommGroup

/-- Definitional formula for the norm on `BochnerRLSobolev X α p t₀ t₁`. -/
theorem norm_def (f : BochnerRLSobolev X α p t₀ t₁) :
    ‖f‖ = ‖f.toBochnerWkp‖ + ‖f.weakRLDerivLp‖ := by rfl

/-- Normed $\mathbb{R}$-vector space structure on $W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BochnerRLSobolev X α p t₀ t₁) where
  norm_smul_le c f := by
    simp only [norm_def, toBochnerWkp_smul, weakRLDerivLp_smul, norm_smul, ← mul_add]; exact le_rfl

/-- The $W^{\lceil \alpha \rceil - 1, p}$ norm is bounded by the $W_{RL}^{\alpha, p}$ norm. -/
theorem norm_toBochnerWkp_le (f : BochnerRLSobolev X α p t₀ t₁) :
    ‖f.toBochnerWkp‖ ≤ ‖f‖ := by rw [norm_def]; linarith [norm_nonneg f.weakRLDerivLp]

/-- The $L^p$ norm of $D_{t_0, t}^\alpha f$ is bounded by the $W_{RL}^{\alpha, p}$ norm. -/
theorem norm_weakRLDerivLp_le (f : BochnerRLSobolev X α p t₀ t₁) :
    ‖f.weakRLDerivLp‖ ≤ ‖f‖ := by rw [norm_def]; linarith [norm_nonneg f.toBochnerWkp]

/-- Continuous $\mathbb{R}$-linear inclusion from $W_{RL}^{\alpha, p}(t_0, t_1; X)$ to
$W^{\lceil \alpha \rceil - 1, p}(t_0, t_1; X)$. -/
noncomputable def toBochnerWkpCLM :
    BochnerRLSobolev X α p t₀ t₁ →L[ℝ] BochnerWkp X (⌈α⌉₊ - 1) p t₀ t₁ :=
  LinearMap.mkContinuous ⟨⟨toBochnerWkp, toBochnerWkp_add⟩, toBochnerWkp_smul⟩ 1
    fun f ↦ by simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using norm_toBochnerWkp_le f

@[simp, grind =]
theorem toBochnerWkpCLM_apply (f : BochnerRLSobolev X α p t₀ t₁) :
    toBochnerWkpCLM f = f.toBochnerWkp := by rw [toBochnerWkpCLM]; rfl

/-- Continuous $\mathbb{R}$-linear weak fractional derivative operator
$D_{t_0, t}^\alpha : W_{RL}^{\alpha, p}(t_0, t_1; X) \to L^p(t_0, t_1; X)$. -/
noncomputable def weakRLDerivLpCLM :
    BochnerRLSobolev X α p t₀ t₁ →L[ℝ] Lp X p (volume.restrict (Ioo t₀ t₁)) :=
  LinearMap.mkContinuous ⟨⟨weakRLDerivLp, weakRLDerivLp_add⟩, weakRLDerivLp_smul⟩ 1
    fun f ↦ by simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using norm_weakRLDerivLp_le f

@[simp, grind =]
theorem weakRLDerivLpCLM_apply (f : BochnerRLSobolev X α p t₀ t₁) :
    weakRLDerivLpCLM f = f.weakRLDerivLp := by rw [weakRLDerivLpCLM]; rfl

/-- Completeness of the Riemann–Liouville fractional Sobolev space
$W_{RL}^{\alpha, p}(t_0, t_1; X)$. -/
noncomputable instance instCompleteSpace : CompleteSpace (BochnerRLSobolev X α p t₀ t₁) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨gW, hgW⟩ := cauchySeq_tendsto_of_complete
    (toBochnerWkpCLM.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨hLp, hhLp⟩ := cauchySeq_tendsto_of_complete
    (weakRLDerivLpCLM.uniformContinuous.comp_cauchySeq hu)
  let δ : ℝ := (⌈α⌉₊ : ℝ) - α
  have hδ : 0 ≤ δ := sub_nonneg.mpr (Nat.le_ceil α)
  let T := riemannLiouvilleLpCLM X δ p t₀ t₁
  let proj0 := BochnerWkp.iteratedWeakDerivLpCLM (X := X) (k := ⌈α⌉₊ - 1) (p := p)
    (t₀ := t₀) (t₁ := t₁) 0 (Nat.zero_le _)
  have htoLp_lim : Tendsto (fun n ↦ (u n).toBochnerWkp.toLp) atTop (𝓝 gW.toLp) := by
    simpa only [proj0, Function.comp_def, toBochnerWkpCLM_apply, BochnerWkp.toLp_def,
      BochnerWkp.iteratedWeakDerivLpCLM_apply] using (proj0.continuous.tendsto gW).comp hgW
  have hT_lim : Tendsto (fun n ↦ T ((u n).toBochnerWkp.toLp)) atTop (𝓝 (T gW.toLp)) :=
    (T.continuous.tendsto gW.toLp).comp htoLp_lim
  have hTu_ae : ∀ n, ⇑(T ((u n).toBochnerWkp.toLp)) =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegralExt δ t₀ (⇑(u n).toAEEqFun) := fun n ↦ by
    have hc := BochnerWkp.coe_toLp_eq_toAEEqFun (u n).toBochnerWkp
    rw [toBochnerWkp_toAEEqFun] at hc
    exact (coeFn_riemannLiouvilleLpCLM_eq_ext hδ _).trans
      (riemannLiouvilleIntegralExt_ae_eq_of_ae_eq (hc ▸ EventuallyEq.rfl))
  have hTg_ae : ⇑(T gW.toLp) =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegralExt δ t₀ (⇑gW.toAEEqFun) :=
    (coeFn_riemannLiouvilleLpCLM_eq_ext hδ _).trans
      (riemannLiouvilleIntegralExt_ae_eq_of_ae_eq
        ((BochnerWkp.coe_toLp_eq_toAEEqFun gW) ▸ EventuallyEq.rfl))
  have hiter_lim : HasIteratedWeakDerivOn t₀ t₁ (⇑(T gW.toLp)) ⌈α⌉₊ (⇑hLp) :=
    hasIteratedWeakDerivOn_of_tendsto_setIntegral_norm
      (fun _ ↦ integrableOn_Ioo_of_memLp Fact.out (Lp.memLp _))
      (fun _ ↦ integrableOn_Ioo_of_memLp Fact.out (Lp.memLp _))
      (integrableOn_Ioo_of_memLp Fact.out (Lp.memLp _))
      (integrableOn_Ioo_of_memLp Fact.out (Lp.memLp _))
      (fun n ↦ (hasWeakRLDerivOn_iff.mp (u n).weakRLDerivLp_spec).congr_ae (hTu_ae n).symm)
      (tendsto_setIntegral_norm_sub_of_tendsto_lp hT_lim)
      (tendsto_setIntegral_norm_sub_of_tendsto_lp hhLp)
  have hRL_lim : HasWeakRLDerivOn α t₀ t₁ (⇑gW.toAEEqFun) (⇑hLp) :=
    hasWeakRLDerivOn_iff.mpr (hiter_lim.congr_ae hTg_ae)
  let flim : BochnerRLSobolev X α p t₀ t₁ :=
    ⟨gW.toAEEqFun, mem_rlSobolevSubmodule_iff.mpr
      ⟨gW.mem_bochnerSobolev, ⟨⇑hLp, hRL_lim, Lp.memLp hLp⟩⟩⟩
  have hflim_W : flim.toBochnerWkp = gW := BochnerWkp.ext rfl
  have hflim_D : flim.weakRLDerivLp = hLp := by
    rw [weakRLDerivLp_eq_toLp flim hRL_lim (Lp.memLp hLp), Lp.toLp_coeFn]
  refine ⟨flim, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simp_rw [norm_def, toBochnerWkp_sub, weakRLDerivLp_sub, hflim_W, hflim_D]
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hgW).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hhLp)

end BochnerRLSobolev

/-- When $X$ is a Banach space and $1 \le p \le \infty$, $W_{RL}^{\alpha, p}(t_0, t_1; X)$ equipped
with $\|\cdot\|_{W_{RL}^{\alpha, p}}$ is a Banach space. -/
theorem completeSpace_bochnerRLSobolev
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) :
    CompleteSpace (BochnerRLSobolev X α p t₀ t₁) := inferInstance

end BochnerRLSobolev

end Papers.arxiv_2408_10180
