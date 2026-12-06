module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyasse Lamrani, Hanaa Zitane, Delfim F. M.
   Torres, "Controllability and observability of tempered fractional differential systems",
   arXiv:2412.05349, https://arxiv.org/abs/2412.05349, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Tempered Fractional Integrals

Formalizes the left-sided tempered fractional integral ${}^T I_a^{\alpha, \rho} v(t)$ from
Section 2 (`\label{Sec:2}`, `\label{TFI}`) of Ilyasse Lamrani, Hanaa Zitane, and Delfim F. M.
Torres, *Controllability and observability of tempered fractional differential systems*
(`arXiv:2412.05349`), building on `MeasureTheory.riemannLiouvilleIntegral`.

## Main declarations

- `Papers.«arxiv-2412.05349».temperedIntegral`, `Papers.«arxiv-2412.05349».TemperedIntegrable`:
  left-sided tempered fractional integral ${}^T I_a^{\alpha, \rho} v(t)$ and its integrability
  predicate, with linearity, continuity, semigroup composition `temperedIntegral_comp`, Euler Beta
  power rule `temperedIntegral_exp_neg_mul_rpow`, and nontriviality witnesses.

## Source correspondence

* `Lamrani-Zitane-Torres-rv.tex` (`\label{Sec:2}`):
  - `\label{TFI}`: `temperedIntegral`, `temperedIntegral_def`, `TemperedIntegrable`,
    `temperedIntegrable_iff`, `temperedIntegral_eq_integral`,
    `temperedIntegral_eq_intervalIntegral`.
-/

public section

namespace Papers.arxiv_2412_05349

open Filter MeasureTheory Set
open scoped Topology

private lemma exp_mul_smul_exp_neg_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ s : ℝ) (x : E) :
    Real.exp (ρ * s) • (Real.exp (-ρ * s) • x) = x := by
  rw [smul_smul, ← Real.exp_add, show ρ * s + -ρ * s = 0 by ring, Real.exp_zero, one_smul]

section TemperedIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided tempered fractional integral of order $\alpha$ and tempering parameter $\rho$
anchored at $a$:
$({}^T I_a^{\alpha, \rho} v)(t) = e^{-\rho t} (I_{a^+}^\alpha (s \mapsto e^{\rho s} v(s)))(t)$. -/
noncomputable def temperedIntegral (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) : E :=
  Real.exp (-ρ * t) •
    MeasureTheory.riemannLiouvilleIntegral α a (fun s ↦ Real.exp (ρ * s) • v s) t

/-- Definitional unfolding of `temperedIntegral`. -/
theorem temperedIntegral_def (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedIntegral α ρ a v t =
      Real.exp (-ρ * t) •
        MeasureTheory.riemannLiouvilleIntegral α a (fun s ↦ Real.exp (ρ * s) • v s) t := by
  rfl

/-- Integrability predicate for the left-sided tempered fractional integral of order $\alpha$
and tempering parameter $\rho$ anchored at $a$ evaluated at $t$. -/
def TemperedIntegrable (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) : Prop :=
  MeasureTheory.RiemannLiouvilleIntegrable α a (fun s ↦ Real.exp (ρ * s) • v s) t

/-- Unfolding equivalence for `TemperedIntegrable`. -/
@[simp, grind =]
theorem temperedIntegrable_iff {α ρ a : ℝ} {v : ℝ → E} {t : ℝ} :
    TemperedIntegrable α ρ a v t ↔
      MeasureTheory.RiemannLiouvilleIntegrable α a (fun s ↦ Real.exp (ρ * s) • v s) t := by
  rfl

/-- Whenever $t \le a$, every function is vacuously tempered fractional integrable at
$(\alpha, \rho, a, t)$. -/
theorem temperedIntegrable_of_le {α ρ a t : ℝ} (h : t ≤ a) (v : ℝ → E) :
    TemperedIntegrable α ρ a v t :=
  MeasureTheory.riemannLiouvilleIntegrable_of_le h _

/-- The zero function satisfies `TemperedIntegrable` at every `(α, ρ, a, t)`. -/
theorem temperedIntegrable_zero (α ρ a t : ℝ) :
    TemperedIntegrable α ρ a (0 : ℝ → E) t := by
  rw [temperedIntegrable_iff]
  simp

/-- `TemperedIntegrable` is closed under negation. -/
theorem TemperedIntegrable.neg {α ρ a t : ℝ} {v : ℝ → E}
    (hv : TemperedIntegrable α ρ a v t) : TemperedIntegrable α ρ a (-v) t := by
  rw [temperedIntegrable_iff] at hv ⊢
  simpa [smul_neg] using hv.neg

/-- `TemperedIntegrable` is closed under real scalar multiplication. -/
theorem TemperedIntegrable.smul {α ρ a t : ℝ} {v : ℝ → E} (c : ℝ)
    (hv : TemperedIntegrable α ρ a v t) : TemperedIntegrable α ρ a (c • v) t := by
  rw [temperedIntegrable_iff] at hv ⊢
  have hsmul : (fun s ↦ Real.exp (ρ * s) • (c • v) s) =
      c • fun s ↦ Real.exp (ρ * s) • v s := by
    ext s; exact smul_comm _ c (v s)
  rw [hsmul]
  exact hv.smul c

/-- `TemperedIntegrable` is closed under addition. -/
theorem TemperedIntegrable.add {α ρ a t : ℝ} {v w : ℝ → E}
    (hv : TemperedIntegrable α ρ a v t) (hw : TemperedIntegrable α ρ a w t) :
    TemperedIntegrable α ρ a (v + w) t := by
  rw [temperedIntegrable_iff] at hv hw ⊢
  have hadd : (fun s ↦ Real.exp (ρ * s) • (v + w) s) =
      (fun s ↦ Real.exp (ρ * s) • v s) + fun s ↦ Real.exp (ρ * s) • w s := by
    ext s; exact smul_add _ _ _
  rw [hadd]
  exact hv.add hw

/-- `TemperedIntegrable` is closed under subtraction. -/
theorem TemperedIntegrable.sub {α ρ a t : ℝ} {v w : ℝ → E}
    (hv : TemperedIntegrable α ρ a v t) (hw : TemperedIntegrable α ρ a w t) :
    TemperedIntegrable α ρ a (v - w) t := by
  rw [temperedIntegrable_iff] at hv hw ⊢
  have hsub : (fun s ↦ Real.exp (ρ * s) • (v - w) s) =
      (fun s ↦ Real.exp (ρ * s) • v s) - fun s ↦ Real.exp (ρ * s) • w s := by
    ext s; exact smul_sub _ _ _
  rw [hsub]
  exact hv.sub hw

/-- Integral representation of `temperedIntegral` on $(a, t)$:
$({}^T I_a^{\alpha, \rho} v)(t) =
\Gamma(\alpha)^{-1} \int_{(a, t)} e^{-\rho(t - s)} (t - s)^{\alpha - 1} v(s)\,\mathrm{d}s$. -/
theorem temperedIntegral_eq_integral (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedIntegral α ρ a v t =
      (Real.Gamma α)⁻¹ • ∫ s in Ioo a t,
        (Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1)) • v s := by
  rw [temperedIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
    ← integral_smul, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  have hexp : Real.exp (-ρ * t) * Real.exp (ρ * s) = Real.exp (-ρ * (t - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-ρ * t) * ((t - s) ^ (α - 1) / Real.Gamma α) * Real.exp (ρ * s)
      = (Real.Gamma α)⁻¹ * ((Real.exp (-ρ * t) * Real.exp (ρ * s)) * (t - s) ^ (α - 1)) := by
        ring
    _ = (Real.Gamma α)⁻¹ * (Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1)) := by rw [hexp]

/-- Interval-integral representation of `temperedIntegral` when $a \le t$:
$({}^T I_a^{\alpha, \rho} v)(t) =
\Gamma(\alpha)^{-1} \int_a^t e^{-\rho(t - s)} (t - s)^{\alpha - 1} v(s)\,\mathrm{d}s$. -/
theorem temperedIntegral_eq_intervalIntegral {α ρ a t : ℝ} (hat : a ≤ t)
    (v : ℝ → E) :
    temperedIntegral α ρ a v t =
      (Real.Gamma α)⁻¹ • ∫ s in a..t,
        (Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1)) • v s := by
  rw [intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo,
    temperedIntegral_eq_integral]

/-- `temperedIntegral α ρ a v t` depends only on the values of `v` on `Set.Ioo a t`. -/
theorem temperedIntegral_congr {α ρ a t : ℝ} {v w : ℝ → E}
    (h : EqOn v w (Ioo a t)) :
    temperedIntegral α ρ a v t = temperedIntegral α ρ a w t := by
  rw [temperedIntegral_def, temperedIntegral_def]
  congr 1
  exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ by rw [h hs]

/-- Whenever $t \le a$, `temperedIntegral α ρ a v t = 0`. -/
@[grind =]
theorem temperedIntegral_of_le {α ρ a t : ℝ} (h : t ≤ a) (v : ℝ → E) :
    temperedIntegral α ρ a v t = 0 := by
  rw [temperedIntegral_def, MeasureTheory.riemannLiouvilleIntegral_of_le h, smul_zero]

/-- At the basepoint `t = a`, `temperedIntegral α ρ a v a = 0`. -/
@[simp, grind =]
theorem temperedIntegral_same (α ρ a : ℝ) (v : ℝ → E) :
    temperedIntegral α ρ a v a = 0 :=
  temperedIntegral_of_le le_rfl v

/-- `temperedIntegral` maps the zero function to `0`. -/
@[simp, grind =]
theorem temperedIntegral_zero (α ρ a t : ℝ) :
    temperedIntegral α ρ a (0 : ℝ → E) t = 0 := by
  have hzero : (fun s ↦ Real.exp (ρ * s) • (0 : ℝ → E) s) = 0 := by ext s; simp
  rw [temperedIntegral_def, hzero, MeasureTheory.riemannLiouvilleIntegral_zero, smul_zero]

/-- `temperedIntegral` commutes with negation. -/
@[simp, grind =]
theorem temperedIntegral_neg (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedIntegral α ρ a (-v) t = -temperedIntegral α ρ a v t := by
  have hneg : (fun s ↦ Real.exp (ρ * s) • (-v) s) = -fun s ↦ Real.exp (ρ * s) • v s := by
    ext s; exact smul_neg _ _
  rw [temperedIntegral_def, hneg, MeasureTheory.riemannLiouvilleIntegral_neg, smul_neg,
    ← temperedIntegral_def]

/-- `temperedIntegral` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem temperedIntegral_smul (α ρ a c : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedIntegral α ρ a (c • v) t = c • temperedIntegral α ρ a v t := by
  have hsmul : (fun s ↦ Real.exp (ρ * s) • (c • v) s) =
      c • fun s ↦ Real.exp (ρ * s) • v s := by
    ext s; exact smul_comm _ c (v s)
  rw [temperedIntegral_def, hsmul, MeasureTheory.riemannLiouvilleIntegral_const_smul,
    smul_comm, ← temperedIntegral_def]

/-- Additivity of `temperedIntegral` on tempered integrable functions. -/
theorem temperedIntegral_add {α ρ a t : ℝ} {v w : ℝ → E}
    (hv : TemperedIntegrable α ρ a v t) (hw : TemperedIntegrable α ρ a w t) :
    temperedIntegral α ρ a (v + w) t =
      temperedIntegral α ρ a v t + temperedIntegral α ρ a w t := by
  rw [temperedIntegrable_iff] at hv hw
  have hadd : (fun s ↦ Real.exp (ρ * s) • (v + w) s) =
      (fun s ↦ Real.exp (ρ * s) • v s) + fun s ↦ Real.exp (ρ * s) • w s := by
    ext s; exact smul_add _ _ _
  rw [temperedIntegral_def, hadd, MeasureTheory.riemannLiouvilleIntegral_add hv hw, smul_add,
    ← temperedIntegral_def, ← temperedIntegral_def]

/-- Subtractivity of `temperedIntegral` on tempered integrable functions. -/
theorem temperedIntegral_sub {α ρ a t : ℝ} {v w : ℝ → E}
    (hv : TemperedIntegrable α ρ a v t) (hw : TemperedIntegrable α ρ a w t) :
    temperedIntegral α ρ a (v - w) t =
      temperedIntegral α ρ a v t - temperedIntegral α ρ a w t := by
  rw [temperedIntegrable_iff] at hv hw
  have hsub : (fun s ↦ Real.exp (ρ * s) • (v - w) s) =
      (fun s ↦ Real.exp (ρ * s) • v s) - fun s ↦ Real.exp (ρ * s) • w s := by
    ext s; exact smul_sub _ _ _
  rw [temperedIntegral_def, hsub, MeasureTheory.riemannLiouvilleIntegral_sub hv hw, smul_sub,
    ← temperedIntegral_def, ← temperedIntegral_def]

/-- At tempering parameter $\rho = 0$, `temperedIntegral` reduces to the classical
Riemann–Liouville fractional integral. -/
@[simp]
theorem temperedIntegral_zero_rho (α a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedIntegral α 0 a v t = MeasureTheory.riemannLiouvilleIntegral α a v t := by
  simp [temperedIntegral_def]

/-- For $\alpha > 0$, every function $v : \mathbb{R} \to E$ continuous on $[a, t]$ satisfies
`TemperedIntegrable α ρ a v t`. -/
theorem ContinuousOn.temperedIntegrable {α ρ a t : ℝ} {v : ℝ → E} (hα : 0 < α)
    (hv : ContinuousOn v (Icc a t)) : TemperedIntegrable α ρ a v t := by
  rw [temperedIntegrable_iff]
  exact MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hv)

/-- For $\alpha > 0$, $a \le b$, and $v : \mathbb{R} \to E$ continuous on $[a, b]$, the tempered
fractional integral $t \mapsto ({}^T I_a^{\alpha, \rho} v)(t)$ is continuous on $[a, b]$. -/
theorem continuousOn_temperedIntegral {α ρ a b : ℝ} {v : ℝ → E} (hα : 0 < α) (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn (temperedIntegral α ρ a v) (Icc a b) := by
  have heq : temperedIntegral α ρ a v = fun t ↦ Real.exp (-ρ * t) •
      MeasureTheory.riemannLiouvilleIntegral α a (fun s ↦ Real.exp (ρ * s) • v s) t :=
    funext (temperedIntegral_def α ρ a v)
  rw [heq]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
    (MeasureTheory.continuousOn_riemannLiouvilleIntegral hα hab
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hv))

/-- Positive non-vacuity witness: on any `[Nontrivial E]` normed space, for $\alpha > 0$ and
$\rho, a, t \in \mathbb{R}$, there exists a nonzero tempered fractional integrable function. -/
theorem exists_temperedIntegrable [Nontrivial E] {α ρ a t : ℝ} (hα : 0 < α) :
    ∃ v : ℝ → E, v ≠ 0 ∧ TemperedIntegrable α ρ a v t := by
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ c, fun h ↦ hc (congrFun h 0),
    ContinuousOn.temperedIntegrable hα continuousOn_const⟩

/-- Negative non-tautology witness: on any `[Nontrivial E]` normed space, for $\alpha > 0$ and
$a < t$, there exists a function failing `TemperedIntegrable α ρ a v t`. -/
theorem exists_not_temperedIntegrable [Nontrivial E] {α ρ a t : ℝ} (hα : 0 < α) (hat : a < t) :
    ∃ v : ℝ → E, ¬ TemperedIntegrable α ρ a v t := by
  obtain ⟨f, hf⟩ := MeasureTheory.exists_not_riemannLiouvilleIntegrable (E := E) hα hat
  refine ⟨fun s ↦ Real.exp (-ρ * s) • f s, fun h ↦ hf ?_⟩
  rw [temperedIntegrable_iff] at h
  have heq : (fun s ↦ Real.exp (ρ * s) • (Real.exp (-ρ * s) • f s)) = f := by
    ext s; exact exp_mul_smul_exp_neg_mul ρ s (f s)
  rwa [heq] at h

section BanachTemperedIntegral

variable [CompleteSpace E]

/-- **Tempered fractional semigroup theorem**: on a real Banach space $E$, for $\alpha, \beta > 0$,
$v : \mathbb{R} \to E$ continuous on $[a, b]$, and $t \in [a, b]$,
$({}^T I_a^{\alpha, \rho} ({}^T I_a^{\beta, \rho} v))(t) =
({}^T I_a^{\alpha + \beta, \rho} v)(t)$. -/
theorem temperedIntegral_comp {α β ρ a b t : ℝ} {v : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hv : ContinuousOn v (Icc a b)) (ht : t ∈ Icc a b) :
    temperedIntegral α ρ a (temperedIntegral β ρ a v) t =
      temperedIntegral (α + β) ρ a v t := by
  have hv_exp : ContinuousOn (fun s ↦ Real.exp (ρ * s) • v s) (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hv
  have hcongr : MeasureTheory.riemannLiouvilleIntegral α a
        (fun s ↦ Real.exp (ρ * s) • temperedIntegral β ρ a v s) t =
      MeasureTheory.riemannLiouvilleIntegral α a
        (MeasureTheory.riemannLiouvilleIntegral β a (fun u ↦ Real.exp (ρ * u) • v u)) t := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    rw [temperedIntegral_def]
    exact exp_mul_smul_exp_neg_mul ρ s _
  rw [temperedIntegral_def, temperedIntegral_def, hcongr,
    MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hv_exp ht]

/-- Power rule for the tempered fractional integral anchored at $0$: for $\mu > 0$, $\beta > -1$,
and $t > 0$,
$({}^T I_0^{\mu, \rho} (s \mapsto e^{-\rho s} s^\beta c))(t) =
\frac{\Gamma(\beta + 1)}{\Gamma(\mu + \beta + 1)} t^{\mu + \beta} e^{-\rho t} c$. -/
theorem temperedIntegral_exp_neg_mul_rpow {μ ρ β t : ℝ} (hμ : 0 < μ) (hβ : -1 < β)
    (ht : 0 < t) (c : E) :
    temperedIntegral μ ρ 0 (fun s ↦ Real.exp (-ρ * s) • ((s ^ β : ℝ) • c)) t =
      (Real.Gamma (β + 1) / Real.Gamma (μ + β + 1) * t ^ (μ + β)) •
        (Real.exp (-ρ * t) • c) := by
  have hcongr : MeasureTheory.riemannLiouvilleIntegral μ 0
        (fun s ↦ Real.exp (ρ * s) • (Real.exp (-ρ * s) • ((s ^ β : ℝ) • c))) t =
      MeasureTheory.riemannLiouvilleIntegral μ 0 (fun s ↦ (s ^ β : ℝ) • c) t := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    exact exp_mul_smul_exp_neg_mul ρ s _
  have hint_abs : IntervalIntegrable
      (fun s : ℝ ↦ |s - 0| ^ β * |s - t| ^ (μ - 1)) volume 0 t :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow hβ (by linarith)
  have hint_const : IntegrableOn
      (fun s : ℝ ↦ (Real.Gamma μ)⁻¹ * (|s - 0| ^ β * |s - t| ^ (μ - 1))) (Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hint_abs).const_mul _
  have hint : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (μ - 1) / Real.Gamma μ) * (s - 0) ^ β) (Ioo 0 t) := by
    refine hint_const.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    dsimp only
    have hs0 : 0 < s - 0 := by linarith [hs.1]
    have hst : s - t < 0 := sub_neg.mpr hs.2
    rw [abs_of_pos hs0, abs_of_neg hst, neg_sub]
    ring
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight c
  have hcomm := L.integral_comp_comm hint
  have hL_eq : (∫ s in Ioo 0 t, L (((t - s) ^ (μ - 1) / Real.Gamma μ) * (s - 0) ^ β)) =
      MeasureTheory.riemannLiouvilleIntegral μ 0 (fun s ↦ (s ^ β : ℝ) • c) t := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp [L, sub_zero, smul_smul]
  have hscal : (∫ s in Ioo 0 t, ((t - s) ^ (μ - 1) / Real.Gamma μ) * (s - 0) ^ β) =
      Real.Gamma (β + 1) / Real.Gamma (μ + β + 1) * t ^ (μ + β) := by
    have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hμ hβ ht
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
    simpa [smul_eq_mul, sub_zero] using hrl
  rw [temperedIntegral_def, hcongr, ← hL_eq, hcomm]
  dsimp only [L]
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, hscal, smul_comm]

end BanachTemperedIntegral

end TemperedIntegral

end Papers.arxiv_2412_05349
