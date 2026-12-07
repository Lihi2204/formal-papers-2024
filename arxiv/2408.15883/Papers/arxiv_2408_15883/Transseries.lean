module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2408_15883.SeriesSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential Transseries Linearization and Resurgent Parameter Correspondence

Formalizes the transseries analysis of the $m$-th order nonlinear Dyson-Schwinger anomalous
dimension ODE from Section 4.2 of `arXiv:2408.15883v3` under standard Lean axioms:

1. **First-order $\sigma$-linearization over dual numbers**: models $\gamma(x) =
   \gamma_{\mathrm{formal}}(x) + \sigma \gamma_{\mathrm{trans}}(x) \pmod{\sigma^2}$ via
   `PowerSeries (DualNumber R)`, proving that linearizing `odeStepOp` and `nonlinearODEChain`
   around `anomalousDimODE a` yields a genuine $R$-linear $m$-th order differential operator
   `linearizedODEHom` equivalent to the linearized triangular stage system.
2. **Real-analytic differential conjugation on $(0, \infty)$**: proves via `HasDerivAt` and
   `deriv` that conjugating $2x \frac{\mathrm{d}}{\mathrm{d}x} - 1$ by $x^{-\beta}
   \exp(-1 / (\alpha x))$ on $x > 0$ yields $(2 / (\alpha x) - (2\beta + 1))\Phi(x) + 2x \Phi'(x)$.
3. **Characteristic polynomial, resurgent parameter correspondence, and all-orders formal
   solution**: formalizes the conjugated linearized operator in both `LaurentSeries` and
   pole-cleared `PowerSeries`, proving the factorized characteristic polynomial
   $\prod_{j=1}^m (1 - 2 a_j \alpha^{-1})$, the subleading indicial identity forcing
   $(\alpha, \beta) = (\alpha_q, \beta_q)$ for distinct nonzero parameters $a_1, \dots, a_m$, and
   existence and uniqueness of the normalized all-orders formal power series profile $\Phi_q(x) =
   1 + O(x)$.
4. **First-, second-, and third-order models**: proves the symbolic low-order perturbative
   expansions and transseries parameters for $m = 1, 2, 3$, together with the intermediate
   $(1, 2)$ and $\phi^3$ $(2, 3, 6)$ specializations and integer resonance ratios.

## Main declarations

- `Papers.arxiv_2408_15883.dualPowerSeries`, `Papers.arxiv_2408_15883.linearizedODEChain`,
  `Papers.arxiv_2408_15883.linearizedODEHom`: dual-number $\sigma$-linearization of the
  factorized nonlinear ODE.
- `Papers.arxiv_2408_15883.realPointingOp_expTransAnsatz`: real-analytic derivative conjugation
  of $2x \frac{\mathrm{d}}{\mathrm{d}x} - 1$ on $(0, \infty)$.
- `Papers.arxiv_2408_15883.ExpTransAnsatz`, `Papers.arxiv_2408_15883.conjODEChain`,
  `Papers.arxiv_2408_15883.conjODEChainLaurent`: formal exponential transseries ansatz and
  conjugated $m$-th order linear differential operators.
- `Papers.arxiv_2408_15883.transseriesAlpha`, `Papers.arxiv_2408_15883.transseriesBeta`,
  `Papers.arxiv_2408_15883.eq_transseriesAlpha_and_beta_of_conjODEChain_eq_zero`: characteristic
  roots $\alpha_q = 2 a_q$ and resurgent exponents $\beta_q$.
- `Papers.arxiv_2408_15883.transseriesProfile`,
  `Papers.arxiv_2408_15883.existsUnique_transseriesProfile`: unique normalized formal power
  series solution $\Phi_q \in F\llbracket x \rrbracket$ to all orders.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`):
  - `\label{sec trans}` & `\label{eq:trans}` (Section 4.2, lines 821–857):
    `nonlinearODEChain_dualPowerSeries_eq_X_iff`, `realPointingOp_expTransAnsatz`,
    `constantCoeff_conjODEChain`, `eq_transseriesAlpha_and_beta_of_conjODEChain_eq_zero`,
    `existsUnique_transseriesProfile`.
  - Remark 4.3 (lines 858–865): `transseriesBeta_eq_resurgentFormula`.
  - Example 4.4 (lines 875–880): `coeff_anomalousDimODE_fin_one`, `transseries_params_fin_one`.
  - Example 4.5 `\label{sec:degeneracy}` (lines 882–892): `coeff_anomalousDimODE_fin_two`,
    `transseries_params_fin_two`, `transseries_intermediate_model`.
  - Example 4.8 (lines 942–958): `coeff_anomalousDimODE_fin_three`,
    `transseries_params_fin_three`, `transseries_phi3_model`, `phi3_resonance_ratios`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15883

open Finset PowerSeries
open scoped BigOperators

section DualLinearization

variable {R : Type*} [CommRing R]

/-- Pairs two formal power series `f, g : PowerSeries R` into the first-order perturbation
$f(x) + \varepsilon g(x) \in R[\varepsilon]\llbracket x \rrbracket$ over `DualNumber R`. -/
noncomputable def dualPowerSeries (f g : PowerSeries R) : PowerSeries (DualNumber R) :=
  PowerSeries.mk fun n ↦ TrivSqZeroExt.inl (coeff n f) + TrivSqZeroExt.inr (coeff n g)

theorem dualPowerSeries_def (f g : PowerSeries R) :
    dualPowerSeries f g =
      PowerSeries.mk fun n ↦ TrivSqZeroExt.inl (coeff n f) + TrivSqZeroExt.inr (coeff n g) := by
  rfl

@[simp]
theorem coeff_dualPowerSeries (n : ℕ) (f g : PowerSeries R) :
    coeff n (dualPowerSeries f g) =
      TrivSqZeroExt.inl (coeff n f) + TrivSqZeroExt.inr (coeff n g) := coeff_mk n _

/-- Extracts the base ($O(1)$) formal power series from `PowerSeries (DualNumber R)`. -/
noncomputable def fstPowerSeries (F : PowerSeries (DualNumber R)) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (coeff n F).fst

/-- Extracts the infinitesimal ($O(\varepsilon)$) coefficient series from
`PowerSeries (DualNumber R)`. -/
noncomputable def sndPowerSeries (F : PowerSeries (DualNumber R)) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (coeff n F).snd

@[simp]
theorem coeff_fstPowerSeries (n : ℕ) (F : PowerSeries (DualNumber R)) :
    coeff n (fstPowerSeries F) = (coeff n F).fst := coeff_mk n _

@[simp]
theorem coeff_sndPowerSeries (n : ℕ) (F : PowerSeries (DualNumber R)) :
    coeff n (sndPowerSeries F) = (coeff n F).snd := coeff_mk n _

@[simp]
theorem fstPowerSeries_dualPowerSeries (f g : PowerSeries R) :
    fstPowerSeries (dualPowerSeries f g) = f := by ext n; simp

@[simp]
theorem sndPowerSeries_dualPowerSeries (f g : PowerSeries R) :
    sndPowerSeries (dualPowerSeries f g) = g := by ext n; simp

/-- `dualPowerSeries f g` coincides with $f + \varepsilon g$ inside `PowerSeries (DualNumber R)`. -/
theorem dualPowerSeries_eq_add_eps_mul (f g : PowerSeries R) :
    dualPowerSeries f g =
      f.map (TrivSqZeroExt.inlHom R R) + C DualNumber.eps * g.map (TrivSqZeroExt.inlHom R R) := by
  ext n
  · simp [coeff_map, coeff_C_mul, DualNumber.fst_eps]
  · simp [coeff_map, coeff_C_mul, DualNumber.fst_eps, DualNumber.snd_eps]

private theorem dualPowerSeries_X :
    dualPowerSeries (X : PowerSeries R) 0 = (X : PowerSeries (DualNumber R)) := by
  ext n <;> (simp [coeff_X]; split_ifs <;> simp)

private theorem pointingOp_dualPowerSeries (f g : PowerSeries R) :
    pointingOp (dualPowerSeries f g) = dualPowerSeries (pointingOp f) (pointingOp g) := by
  have h2 : (2 : DualNumber R) = TrivSqZeroExt.inl 2 :=
    (map_ofNat (TrivSqZeroExt.inlHom R R) 2).symm
  ext n
  · rw [coeff_pointingOp, coeff_dualPowerSeries, h2]; simp [coeff_pointingOp]
  · rw [coeff_pointingOp, coeff_dualPowerSeries, h2]; simp [coeff_pointingOp]

private theorem dualPowerSeries_mul (f₁ g₁ f₂ g₂ : PowerSeries R) :
    dualPowerSeries f₁ g₁ * dualPowerSeries f₂ g₂ =
      dualPowerSeries (f₁ * f₂) (f₁ * g₂ + g₁ * f₂) := by
  ext n
  · rw [coeff_mul, coeff_dualPowerSeries, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, coeff_mul, TrivSqZeroExt.fst_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [coeff_dualPowerSeries, coeff_dualPowerSeries]; simp [DualNumber.fst_eps]
  · rw [coeff_mul, coeff_dualPowerSeries, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, map_add, coeff_mul, coeff_mul, ← sum_add_distrib,
      TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [coeff_dualPowerSeries, coeff_dualPowerSeries]
    simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, DualNumber.inr_eq_smul_eps,
      TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, DualNumber.fst_eps, DualNumber.snd_eps]
    ring

/-- The $O(\varepsilon)$ linearization of `odeStepOp a γ f` along perturbation `(η, g)`. -/
noncomputable def linearizedStepOp (a : R) (γ f η g : PowerSeries R) : PowerSeries R :=
  (g - C a * γ * pointingOp g) - C a * η * pointingOp f

theorem linearizedStepOp_def (a : R) (γ f η g : PowerSeries R) :
    linearizedStepOp a γ f η g = (g - C a * γ * pointingOp g) - C a * η * pointingOp f := by rfl

/-- Exact Fréchet expansion of `odeStepOp` over `DualNumber R`. -/
theorem odeStepOp_dualPowerSeries (a : R) (γ f η g : PowerSeries R) :
    odeStepOp (TrivSqZeroExt.inl a) (dualPowerSeries γ η) (dualPowerSeries f g) =
      dualPowerSeries (odeStepOp a γ f) (linearizedStepOp a γ f η g) := by
  rw [odeStepOp_def, pointingOp_dualPowerSeries, mul_assoc, dualPowerSeries_mul]
  ext n
  · rw [map_sub, coeff_C_mul, coeff_dualPowerSeries, coeff_dualPowerSeries, coeff_dualPowerSeries,
      coeff_odeStepOp]; simp
  · rw [map_sub, coeff_C_mul, coeff_dualPowerSeries, coeff_dualPowerSeries, coeff_dualPowerSeries,
      linearizedStepOp_def, map_sub, map_sub, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
      map_add]
    simp only [TrivSqZeroExt.snd_sub, DualNumber.snd_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_add, DualNumber.inr_eq_smul_eps,
      TrivSqZeroExt.snd_smul, DualNumber.snd_eps]
    ring

/-- The $O(\varepsilon)$ linearization of `nonlinearODEChain a γ f` with respect to `(η, g)`. -/
noncomputable def linearizedODEChain : ∀ {m : ℕ}, (Fin m → R) → PowerSeries R → PowerSeries R →
    PowerSeries R → PowerSeries R → PowerSeries R
  | 0, _, _, _, _, g => g
  | m + 1, a, γ, η, f, g =>
      linearizedODEChain (fun i : Fin m ↦ a i.castSucc) γ η
        (odeStepOp (a (Fin.last m)) γ f) (linearizedStepOp (a (Fin.last m)) γ f η g)

@[simp]
theorem linearizedODEChain_zero (a : Fin 0 → R) (γ η f g : PowerSeries R) :
    linearizedODEChain a γ η f g = g := by rfl

theorem linearizedODEChain_succ {m : ℕ} (a : Fin (m + 1) → R) (γ η f g : PowerSeries R) :
    linearizedODEChain a γ η f g =
      linearizedODEChain (fun i : Fin m ↦ a i.castSucc) γ η
        (odeStepOp (a (Fin.last m)) γ f) (linearizedStepOp (a (Fin.last m)) γ f η g) := by rfl

/-- Exact dual-number expansion of `nonlinearODEChain` to $O(\varepsilon)$. -/
theorem nonlinearODEChain_dualPowerSeries {m : ℕ} (a : Fin m → R) (γ η f g : PowerSeries R) :
    nonlinearODEChain (fun i ↦ TrivSqZeroExt.inl (a i)) (dualPowerSeries γ η)
        (dualPowerSeries f g) =
      dualPowerSeries (nonlinearODEChain a γ f) (linearizedODEChain a γ η f g) := by
  induction m generalizing f g with
  | zero => rw [nonlinearODEChain_zero, nonlinearODEChain_zero, linearizedODEChain_zero]
  | succ m ih =>
    rw [nonlinearODEChain_succ, odeStepOp_dualPowerSeries, ih, nonlinearODEChain_succ,
      linearizedODEChain_succ]

/-- Perturbing $\gamma + \varepsilon \eta$ in the $m$-th order nonlinear ODE over `DualNumber R`
splits into the base nonlinear ODE for $\gamma$ and the homogeneous linearized ODE for $\eta$. -/
theorem nonlinearODEChain_dualPowerSeries_eq_X_iff {m : ℕ} (a : Fin m → R)
    (γ η : PowerSeries R) :
    nonlinearODEChain (fun i ↦ TrivSqZeroExt.inl (a i)) (dualPowerSeries γ η)
        (dualPowerSeries γ η) = X ↔
      nonlinearODEChain a γ γ = X ∧ linearizedODEChain a γ η γ η = 0 := by
  rw [nonlinearODEChain_dualPowerSeries, ← dualPowerSeries_X (R := R)]
  exact ⟨fun h ↦ ⟨by simpa using congrArg fstPowerSeries h,
    by simpa using congrArg sndPowerSeries h⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private theorem linearizedODEChain_add {m : ℕ} (a : Fin m → R) (γ f η₁ η₂ g₁ g₂ : PowerSeries R) :
    linearizedODEChain a γ (η₁ + η₂) f (g₁ + g₂) =
      linearizedODEChain a γ η₁ f g₁ + linearizedODEChain a γ η₂ f g₂ := by
  induction m generalizing f g₁ g₂ with
  | zero => rfl
  | succ m ih =>
    rw [linearizedODEChain_succ, linearizedODEChain_succ, linearizedODEChain_succ, ← ih]
    congr 1; simp only [linearizedStepOp_def, map_add]; ring

private theorem linearizedODEChain_smul {m : ℕ} (a : Fin m → R) (γ f : PowerSeries R) (c : R)
    (η g : PowerSeries R) :
    linearizedODEChain a γ (c • η) f (c • g) = c • linearizedODEChain a γ η f g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [linearizedODEChain_succ, linearizedODEChain_succ, ← ih]
    congr 1; rw [linearizedStepOp_def, linearizedStepOp_def, pointingOp.map_smul]
    simp only [Algebra.smul_def]; ring

/-- The homogeneous $m$-th order $R$-linear differential operator governing first-order
perturbations $\eta$ around a formal series $\gamma$. -/
noncomputable def linearizedODEHom {m : ℕ} (a : Fin m → R) (γ : PowerSeries R) :
    PowerSeries R →ₗ[R] PowerSeries R where
  toFun η := linearizedODEChain a γ η γ η
  map_add' η₁ η₂ := linearizedODEChain_add a γ γ η₁ η₂ η₁ η₂
  map_smul' c η := by simpa using linearizedODEChain_smul a γ γ c η η

@[simp]
theorem linearizedODEHom_apply {m : ℕ} (a : Fin m → R) (γ η : PowerSeries R) :
    linearizedODEHom a γ η = linearizedODEChain a γ η γ η := by rfl

/-- Stage-system characterization of solutions to the linearized triangular differential system
around `gammaStageODE a`. -/
structure IsLinearizedStageSolution {m : ℕ} (a : Fin m → R) (η : PowerSeries R)
    (H : Fin (m + 1) → PowerSeries R) : Prop where
  /-- Boundary condition $\eta_0 = 0$ since $\gamma_0(x) = x$ has zero variation. -/
  zero_stage : H 0 = 0
  /-- Top-stage identification $\eta_m = \eta$. -/
  last_stage : H (Fin.last m) = η
  /-- Linearized stage recursion $\eta_{j+1} - \eta_j = a_j \eta (2x\partial_x - 1)\gamma_{j+1}
  + a_j \gamma_m (2x\partial_x - 1)\eta_{j+1}$. -/
  step_eq : ∀ j : Fin m,
    H j.succ - H j.castSucc =
      C (a j) * η * pointingOp (gammaStageODE a j.succ) +
        C (a j) * anomalousDimODE a * pointingOp (H j.succ)

private noncomputable def linearStageDown {m : ℕ} (a : Fin m → R) (η : PowerSeries R) :
    ℕ → PowerSeries R
  | 0 => η
  | d + 1 =>
      if hd : d < m then
        linearizedStepOp (a ⟨m - 1 - d, by omega⟩) (anomalousDimODE a)
          (gammaStageODE a ⟨m - d, by omega⟩) η (linearStageDown a η d)
      else η

/-- Equivalence between the $m$-th order homogeneous linearized ODE around `anomalousDimODE a` and
the linearized triangular stage system. -/
theorem linearizedODEHom_anomalousDimODE_eq_zero_iff {m : ℕ} (a : Fin m → R)
    (η : PowerSeries R) :
    linearizedODEHom a (anomalousDimODE a) η = 0 ↔
      ∃ H : Fin (m + 1) → PowerSeries R, IsLinearizedStageSolution a η H := by
  have hchain : ∀ (H : Fin (m + 1) → PowerSeries R),
      (∀ j : Fin m, H j.castSucc =
        linearizedStepOp (a j) (anomalousDimODE a) (gammaStageODE a j.succ) η (H j.succ)) →
      ∀ (k : ℕ) (hk : k ≤ m),
        linearizedODEChain (fun i : Fin k ↦ a ⟨i.1, by omega⟩) (anomalousDimODE a) η
          (gammaStageODE a ⟨k, by omega⟩) (H ⟨k, by omega⟩) = H 0 := by
    intro H hstep k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [linearizedODEChain_succ]
      have hlt : k < m := by omega
      have hf := odeStepOp_gammaStageODE_succ a ⟨k, hlt⟩
      have hg := (hstep ⟨k, hlt⟩).symm
      change linearizedODEChain (fun i : Fin k ↦ a ⟨i.1, by omega⟩) (anomalousDimODE a) η
        (odeStepOp (a ⟨k, hlt⟩) (anomalousDimODE a) (gammaStageODE a (⟨k, hlt⟩ : Fin m).succ))
        (linearizedStepOp (a ⟨k, hlt⟩) (anomalousDimODE a)
          (gammaStageODE a (⟨k, hlt⟩ : Fin m).succ) η (H (⟨k, hlt⟩ : Fin m).succ)) = H 0
      rw [hf, hg]; exact ih (by omega)
  have hm_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  constructor
  · intro h0
    let H : Fin (m + 1) → PowerSeries R := fun j ↦ linearStageDown a η (m - j.1)
    have hstep : ∀ j : Fin m, H j.castSucc =
        linearizedStepOp (a j) (anomalousDimODE a) (gammaStageODE a j.succ) η (H j.succ) := by
      intro j
      have hd : m - j.1 = (m - (j.1 + 1)) + 1 := by omega
      have hlt : m - (j.1 + 1) < m := by omega
      dsimp only [H, Fin.val_castSucc, Fin.val_succ]
      rw [hd, linearStageDown]; split_ifs
      have hidx1 : (⟨m - 1 - (m - (j.1 + 1)), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨m - (m - (j.1 + 1)), by omega⟩ : Fin (m + 1)) = j.succ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2]
    have hlast : H (Fin.last m) = η := by
      dsimp only [H, Fin.val_last]; rw [Nat.sub_self, linearStageDown]
    have htop := hchain H hstep m le_rfl
    rw [hm_last, hlast, ← anomalousDimODE_def] at htop
    refine ⟨H, ⟨htop.symm.trans h0, hlast, fun j ↦ ?_⟩⟩
    rw [hstep j, linearizedStepOp_def]; ring
  · rintro ⟨H, hH⟩
    have hstep : ∀ j : Fin m, H j.castSucc =
        linearizedStepOp (a j) (anomalousDimODE a) (gammaStageODE a j.succ) η (H j.succ) := by
      intro j
      have hj := hH.step_eq j
      rw [linearizedStepOp_def]
      calc H j.castSucc = H j.succ - (H j.succ - H j.castSucc) := by abel
        _ = (H j.succ - C (a j) * anomalousDimODE a * pointingOp (H j.succ)) -
              C (a j) * η * pointingOp (gammaStageODE a j.succ) := by rw [hj]; ring
    have htop := hchain H hstep m le_rfl
    rw [hm_last, hH.last_stage, ← anomalousDimODE_def, hH.zero_stage] at htop
    exact htop

end DualLinearization

section RealAnalyticConjugation

/-- The real pointing differential operator $(2x \frac{\mathrm{d}}{\mathrm{d}x} - 1) F(x)$ on
functions $\mathbb{R} \to \mathbb{R}$. -/
noncomputable def realPointingOp (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * x * deriv F x - F x

theorem realPointingOp_def (F : ℝ → ℝ) :
    realPointingOp F = fun x ↦ 2 * x * deriv F x - F x := by rfl

@[simp]
theorem realPointingOp_apply (F : ℝ → ℝ) (x : ℝ) :
    realPointingOp F x = 2 * x * deriv F x - F x := by rfl

/-- Product-and-chain-rule derivative of the single-scale exponential transseries ansatz
$t \mapsto t^{-\beta} \exp(-1 / (\alpha t)) \Phi(t)$ on $x > 0$. -/
theorem hasDerivAt_expTransAnsatz {α β x : ℝ} (hα : α ≠ 0) (hx : 0 < x) {Φ : ℝ → ℝ} {Φ' : ℝ}
    (hΦ : HasDerivAt Φ Φ' x) :
    HasDerivAt (fun t ↦ t ^ (-β) * Real.exp (-1 / (α * t)) * Φ t)
      (x ^ (-β) * Real.exp (-1 / (α * x)) * ((1 / (α * x ^ 2) - β / x) * Φ x + Φ')) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hαx : α * x ≠ 0 := mul_ne_zero hα hx_ne
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-β)) (-β * x ^ (-β - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx_ne)
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) (α * 1) x := (hasDerivAt_id x).const_mul α
  have hdiv : HasDerivAt (fun t : ℝ ↦ -1 / (α * t)) (-(-(α * 1) / (α * x) ^ 2)) x := by
    have heq : (fun t : ℝ ↦ -1 / (α * t)) = fun t ↦ -(α * t)⁻¹ := funext fun t ↦ by ring
    rw [heq]; exact (hlin.inv hαx).neg
  refine ((hpow.mul hdiv.exp).mul hΦ).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  have hrpow : x ^ (-β - 1) = x ^ (-β) / x := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hrpow]; field_simp [hα, hx_ne]; ring

/-- Real-analytic conjugation identity on $(0, \infty)$: acting with
$2x \frac{\mathrm{d}}{\mathrm{d}x} - 1$ on $x^{-\beta} \exp(-1 / (\alpha x)) \Phi(x)$ factors out
$x^{-\beta} \exp(-1 / (\alpha x))$ and yields $(2 / (\alpha x) - (2\beta + 1)) \Phi(x) +
2x \Phi'(x)$. -/
theorem realPointingOp_expTransAnsatz {α β x : ℝ} (hα : α ≠ 0) (hx : 0 < x) {Φ : ℝ → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) :
    realPointingOp (fun t ↦ t ^ (-β) * Real.exp (-1 / (α * t)) * Φ t) x =
      x ^ (-β) * Real.exp (-1 / (α * x)) *
        ((2 / (α * x) - (2 * β + 1)) * Φ x + 2 * x * deriv Φ x) := by
  rw [realPointingOp_apply, (hasDerivAt_expTransAnsatz hα hx hΦ.hasDerivAt).deriv]
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp [hα, hx_ne]; ring

end RealAnalyticConjugation

section ConjugatedFormalOperators

/-- Formal single-scale exponential transseries ansatz representing
$x^{-\beta} \exp(-\alpha^{-1} / x) \Phi(x)$ via its inverse singular scale $\alpha^{-1}$, power
exponent $\beta$, and formal power series profile $\Phi(x) \in R\llbracket x \rrbracket$. -/
structure ExpTransAnsatz (R : Type*) [CommRing R] where
  /-- Reciprocal exponential scale $\alpha^{-1}$. -/
  alphaInv : R
  /-- Algebraic prefactor exponent $\beta$ in $x^{-\beta}$. -/
  beta : R
  /-- Formal power series profile $\Phi(x) = \sum_{k \ge 0} \phi_k x^k$. -/
  profile : PowerSeries R

variable {R : Type*} [CommRing R]

/-- Coefficient-shift division $f(x) / x = \sum_{n \ge 0} [x^{n+1}]f \cdot x^n$ on
`PowerSeries R`. -/
noncomputable def seriesDivX (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ coeff (n + 1) f

@[simp]
theorem coeff_seriesDivX (n : ℕ) (f : PowerSeries R) :
    coeff n (seriesDivX f) = coeff (n + 1) f := coeff_mk n _

theorem X_mul_seriesDivX {f : PowerSeries R} (hf : constantCoeff f = 0) :
    X * seriesDivX f = f := by
  ext (_ | n)
  · simpa [coeff_zero_eq_constantCoeff] using hf.symm
  · simp

/-- The conjugated pointing operator
$\left(\frac{2\alpha^{-1}}{X} - (2\beta + 1) + 2 X \frac{\mathrm{d}}{\mathrm{d}X}\right) \Phi$ on
`LaurentSeries R`. -/
noncomputable def conjPointingLaurent (αInv β : R) (Φ : LaurentSeries R) : LaurentSeries R :=
  HahnSeries.single (-1 : ℤ) (2 * αInv) * Φ - HahnSeries.C (2 * β + 1) * Φ +
    2 * HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R Φ

/-- A single conjugated linearized factor in `LaurentSeries R`. -/
noncomputable def conjStepLaurent (a αInv β : R) (γ f Φ Ψ : LaurentSeries R) : LaurentSeries R :=
  Ψ - HahnSeries.C a * (γ * conjPointingLaurent αInv β Ψ) -
    HahnSeries.C a * Φ * (2 * HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f - f)

/-- Auxiliary $m$-step recursion for the conjugated linearized chain in `LaurentSeries R`. -/
noncomputable def conjODEChainLaurentAux : ∀ {m : ℕ}, (Fin m → R) → R → R → PowerSeries R →
    PowerSeries R → LaurentSeries R → LaurentSeries R → LaurentSeries R
  | 0, _, _, _, _, _, _, Ψ => Ψ
  | m + 1, a, αInv, β, γ, f, Φ, Ψ =>
      conjODEChainLaurentAux (fun i : Fin m ↦ a i.castSucc) αInv β γ
        (odeStepOp (a (Fin.last m)) γ f) Φ
        (conjStepLaurent (a (Fin.last m)) αInv β (γ : LaurentSeries R) (f : LaurentSeries R) Φ Ψ)

/-- The $m$-th order conjugated linearized ODE operator in `LaurentSeries R` around
`anomalousDimODE a`. -/
noncomputable def conjODEChainLaurent {m : ℕ} (a : Fin m → R) (αInv β : R)
    (Φ : LaurentSeries R) : LaurentSeries R :=
  conjODEChainLaurentAux a αInv β (anomalousDimODE a) (anomalousDimODE a) Φ Φ

/-- Pole-cleared product $\gamma(X) \cdot P_{\alpha, \beta}(\Psi)(X) \in R\llbracket X \rrbracket$
for zero-constant-term $\gamma$. -/
noncomputable def conjMulPointing (αInv β : R) (γ Ψ : PowerSeries R) : PowerSeries R :=
  C (2 * αInv) * seriesDivX γ * Ψ + γ * (pointingOp Ψ - C (2 * β) * Ψ)

theorem conjMulPointing_def (αInv β : R) (γ Ψ : PowerSeries R) :
    conjMulPointing αInv β γ Ψ =
      C (2 * αInv) * seriesDivX γ * Ψ + γ * (pointingOp Ψ - C (2 * β) * Ψ) := by rfl

/-- Pole-cleared conjugated linearized step operator on `PowerSeries R`. -/
noncomputable def conjStepOp (a αInv β : R) (γ f Φ Ψ : PowerSeries R) : PowerSeries R :=
  Ψ - C a * conjMulPointing αInv β γ Ψ - C a * Φ * pointingOp f

theorem conjStepOp_def (a αInv β : R) (γ f Φ Ψ : PowerSeries R) :
    conjStepOp a αInv β γ f Φ Ψ =
      Ψ - C a * conjMulPointing αInv β γ Ψ - C a * Φ * pointingOp f := by rfl

/-- Auxiliary $m$-step recursion for the pole-cleared conjugated linearized operator on
`PowerSeries R`. -/
noncomputable def conjODEChainAux : ∀ {m : ℕ}, (Fin m → R) → R → R → PowerSeries R →
    PowerSeries R → PowerSeries R → PowerSeries R → PowerSeries R
  | 0, _, _, _, _, _, _, Ψ => Ψ
  | m + 1, a, αInv, β, γ, f, Φ, Ψ =>
      conjODEChainAux (fun i : Fin m ↦ a i.castSucc) αInv β γ
        (odeStepOp (a (Fin.last m)) γ f) Φ (conjStepOp (a (Fin.last m)) αInv β γ f Φ Ψ)

theorem conjODEChainAux_zero (a : Fin 0 → R) (αInv β : R) (γ f Φ Ψ : PowerSeries R) :
    conjODEChainAux a αInv β γ f Φ Ψ = Ψ := by rfl

theorem conjODEChainAux_succ {m : ℕ} (a : Fin (m + 1) → R) (αInv β : R)
    (γ f Φ Ψ : PowerSeries R) :
    conjODEChainAux a αInv β γ f Φ Ψ =
      conjODEChainAux (fun i : Fin m ↦ a i.castSucc) αInv β γ
        (odeStepOp (a (Fin.last m)) γ f) Φ (conjStepOp (a (Fin.last m)) αInv β γ f Φ Ψ) := by rfl

/-- The pole-cleared $m$-th order conjugated linearized ODE operator around `anomalousDimODE a` on
`PowerSeries R`. -/
noncomputable def conjODEChain {m : ℕ} (a : Fin m → R) (αInv β : R) (Φ : PowerSeries R) :
    PowerSeries R :=
  conjODEChainAux a αInv β (anomalousDimODE a) (anomalousDimODE a) Φ Φ

theorem conjODEChain_def {m : ℕ} (a : Fin m → R) (αInv β : R) (Φ : PowerSeries R) :
    conjODEChain a αInv β Φ =
      conjODEChainAux a αInv β (anomalousDimODE a) (anomalousDimODE a) Φ Φ := by rfl

private theorem conjODEChainAux_add {m : ℕ} (a : Fin m → R) (αInv β : R)
    (γ f Φ₁ Φ₂ Ψ₁ Ψ₂ : PowerSeries R) :
    conjODEChainAux a αInv β γ f (Φ₁ + Φ₂) (Ψ₁ + Ψ₂) =
      conjODEChainAux a αInv β γ f Φ₁ Ψ₁ + conjODEChainAux a αInv β γ f Φ₂ Ψ₂ := by
  induction m generalizing f Ψ₁ Ψ₂ with
  | zero => rfl
  | succ m ih =>
    simp only [conjODEChainAux]; rw [← ih]; congr 1
    simp only [conjStepOp_def, conjMulPointing_def, map_add]; ring

private theorem conjODEChainAux_smul {m : ℕ} (a : Fin m → R) (αInv β : R) (γ f : PowerSeries R)
    (c : R) (Φ Ψ : PowerSeries R) :
    conjODEChainAux a αInv β γ f (c • Φ) (c • Ψ) = c • conjODEChainAux a αInv β γ f Φ Ψ := by
  induction m generalizing f Ψ with
  | zero => rfl
  | succ m ih =>
    simp only [conjODEChainAux]; rw [← ih]; congr 1
    rw [conjStepOp_def, conjStepOp_def, conjMulPointing_def, conjMulPointing_def,
      pointingOp.map_smul]
    simp only [Algebra.smul_def]; ring

/-- `conjODEChain a αInv β` packaged as an $R$-linear operator on `PowerSeries R`. -/
noncomputable def conjODEChainLinear {m : ℕ} (a : Fin m → R) (αInv β : R) :
    PowerSeries R →ₗ[R] PowerSeries R where
  toFun := conjODEChain a αInv β
  map_add' Φ₁ Φ₂ := conjODEChainAux_add a αInv β _ _ Φ₁ Φ₂ Φ₁ Φ₂
  map_smul' c Φ := by
    rw [RingHom.id_apply, conjODEChain_def, conjODEChain_def]
    exact conjODEChainAux_smul a αInv β _ _ c Φ Φ

@[simp]
theorem conjODEChainLinear_apply {m : ℕ} (a : Fin m → R) (αInv β : R) (Φ : PowerSeries R) :
    conjODEChainLinear a αInv β Φ = conjODEChain a αInv β Φ := by rfl

private theorem coe_derivative_laurent (f : PowerSeries R) :
    LaurentSeries.derivative R (f : LaurentSeries R) =
      ((PowerSeries.derivative f : PowerSeries R) : LaurentSeries R) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases n with k | (_ | k)
  · simp only [Int.ofNat_eq_natCast, Nat.cast_one]
    have hk0 : ¬((k : ℤ) < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
    have hk1 : ¬((k : ℤ) + 1 < 0) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
      Int.natAbs_natCast, show ((k : ℤ) + 1).natAbs = k + 1 by omega,
      show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul, coeff_derivative,
      mul_comm, nsmul_eq_mul]
    push_cast; rfl
  · change ((-1 : ℤ) + 1) • _ = if (-1 : ℤ) < 0 then 0 else _; simp
  · simp only [Nat.cast_one]
    have hneg1 : (Int.negSucc (k + 1) + 1) < 0 := by omega
    have hneg2 : Int.negSucc (k + 1) < 0 := Int.negSucc_lt_zero _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg1 h, ite_eq_left_iff.mpr fun h ↦ absurd hneg2 h,
      smul_zero]

private theorem coe_pointingOp_laurent (f : PowerSeries R) :
    ((pointingOp f : PowerSeries R) : LaurentSeries R) =
      2 * HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R (f : LaurentSeries R) -
        (f : LaurentSeries R) := by
  rw [pointingOp_def, PowerSeries.coe_sub, coe_derivative_laurent]
  have h2 : ((2 : PowerSeries R) : LaurentSeries R) = (2 : LaurentSeries R) :=
    map_ofNat (HahnSeries.ofPowerSeries ℤ R) 2
  rw [PowerSeries.coe_mul, PowerSeries.coe_mul, h2, PowerSeries.coe_X, mul_assoc]

private theorem coe_conjMulPointing_laurent {γ : PowerSeries R} (hγ : constantCoeff γ = 0)
    (αInv β : R) (Ψ : PowerSeries R) :
    ((conjMulPointing αInv β γ Ψ : PowerSeries R) : LaurentSeries R) =
      (γ : LaurentSeries R) * conjPointingLaurent αInv β (Ψ : LaurentSeries R) := by
  have hγX : (γ : LaurentSeries R) =
      HahnSeries.single (1 : ℤ) (1 : R) * (seriesDivX γ : LaurentSeries R) := by
    conv_lhs => rw [← X_mul_seriesDivX hγ]
    rw [PowerSeries.coe_mul, PowerSeries.coe_X]
  have hpole : (γ : LaurentSeries R) * HahnSeries.single (-1 : ℤ) (2 * αInv) =
      HahnSeries.C (2 * αInv) * (seriesDivX γ : LaurentSeries R) := by
    rw [hγX]
    calc (HahnSeries.single (1 : ℤ) (1 : R) * (seriesDivX γ : LaurentSeries R)) *
            HahnSeries.single (-1 : ℤ) (2 * αInv)
        = (HahnSeries.single (1 : ℤ) (1 : R) * HahnSeries.single (-1 : ℤ) (2 * αInv)) *
            (seriesDivX γ : LaurentSeries R) := by ring
      _ = HahnSeries.C (2 * αInv) * (seriesDivX γ : LaurentSeries R) := by
          rw [HahnSeries.single_mul_single, show (1 + -1 : ℤ) = 0 by omega, one_mul]; rfl
  rw [conjMulPointing_def, PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_mul,
    PowerSeries.coe_C, PowerSeries.coe_mul, PowerSeries.coe_sub, PowerSeries.coe_mul,
    PowerSeries.coe_C, coe_pointingOp_laurent, conjPointingLaurent]
  have hC1 : HahnSeries.C (2 * β + 1) = HahnSeries.C (2 * β) + (1 : LaurentSeries R) := by
    rw [map_add, map_one]
  rw [hC1, ← hpole]; ring

/-- Embedding `PowerSeries R ↪ LaurentSeries R` identifies the pole-cleared operator `conjODEChain`
with the genuine Laurent-series operator `conjODEChainLaurent`. -/
theorem coe_conjODEChain_eq_laurent {m : ℕ} (a : Fin m → R) (αInv β : R) (Φ : PowerSeries R) :
    ((conjODEChain a αInv β Φ : PowerSeries R) : LaurentSeries R) =
      conjODEChainLaurent a αInv β (Φ : LaurentSeries R) := by
  let γ := anomalousDimODE a
  have hγ : constantCoeff γ = 0 := constantCoeff_anomalousDimODE a
  suffices haux : ∀ {k : ℕ} (b : Fin k → R) (f Φ₀ Ψ₀ : PowerSeries R),
      ((conjODEChainAux b αInv β γ f Φ₀ Ψ₀ : PowerSeries R) : LaurentSeries R) =
        conjODEChainLaurentAux b αInv β γ f (Φ₀ : LaurentSeries R) (Ψ₀ : LaurentSeries R) from
    haux a γ Φ Φ
  intro k b f Φ₀ Ψ₀
  induction k generalizing f Ψ₀ with
  | zero => rfl
  | succ k ih =>
    simp only [conjODEChainAux, conjODEChainLaurentAux]
    rw [ih (fun i : Fin k ↦ b i.castSucc)]
    congr 1
    rw [conjStepOp_def, PowerSeries.coe_sub, PowerSeries.coe_sub, PowerSeries.coe_mul,
      PowerSeries.coe_C, coe_conjMulPointing_laurent hγ, PowerSeries.coe_mul, PowerSeries.coe_mul,
      PowerSeries.coe_C, coe_pointingOp_laurent, conjStepLaurent]

/-- Equivalence between solving the Laurent-series conjugated ODE and solving `conjODEChain = 0` in
`PowerSeries R`. -/
theorem conjODEChainLaurent_coe_eq_zero_iff {m : ℕ} (a : Fin m → R) (αInv β : R)
    (Φ : PowerSeries R) :
    conjODEChainLaurent a αInv β (Φ : LaurentSeries R) = 0 ↔ conjODEChain a αInv β Φ = 0 := by
  rw [← coe_conjODEChain_eq_laurent, ← PowerSeries.coe_zero]
  exact HahnSeries.ofPowerSeries_injective.eq_iff

end ConjugatedFormalOperators

section CharacteristicAndAllOrders

private noncomputable def conjStageDown {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (αInv β : R) (Φ : PowerSeries R) : ℕ → PowerSeries R
  | 0 => Φ
  | d + 1 =>
      if hd : d < m then
        conjStepOp (a ⟨m - 1 - d, by omega⟩) αInv β (anomalousDimODE a)
          (gammaStageODE a ⟨m - d, by omega⟩) Φ (conjStageDown a αInv β Φ d)
      else Φ

private noncomputable def conjStage {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (αInv β : R) (Φ : PowerSeries R) (k : ℕ) : PowerSeries R :=
  conjStageDown a αInv β Φ (m - k)

private theorem conjStage_self {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R) (αInv β : R)
    (Φ : PowerSeries R) : conjStage a αInv β Φ m = Φ := by
  rw [conjStage, Nat.sub_self, conjStageDown]

private theorem conjStage_step {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R) (αInv β : R)
    (Φ : PowerSeries R) {k : ℕ} (hk : k < m) :
    conjStage a αInv β Φ k =
      conjStepOp (a ⟨k, hk⟩) αInv β (anomalousDimODE a)
        (gammaStageODE a (⟨k, hk⟩ : Fin m).succ) Φ (conjStage a αInv β Φ (k + 1)) := by
  have hd : m - k = (m - (k + 1)) + 1 := by omega
  have hlt : m - (k + 1) < m := by omega
  rw [conjStage, hd, conjStageDown]; split_ifs
  have hidx1 : (⟨m - 1 - (m - (k + 1)), by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
  have hidx2 : (⟨m - (m - (k + 1)), by omega⟩ : Fin (m + 1)) = (⟨k, hk⟩ : Fin m).succ :=
    Fin.ext (by dsimp; omega)
  rw [hidx1, hidx2]; rfl

private theorem conjODEChain_eq_conjStage_zero {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (αInv β : R) (Φ : PowerSeries R) :
    conjODEChain a αInv β Φ = conjStage a αInv β Φ 0 := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ m),
      conjODEChainAux (fun i : Fin k ↦ a ⟨i.1, by omega⟩) αInv β (anomalousDimODE a)
        (gammaStageODE a ⟨k, by omega⟩) Φ (conjStage a αInv β Φ k) =
        conjStage a αInv β Φ 0 by
    have hm := h m le_rfl
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    have ha : (fun i : Fin m ↦ a ⟨i.1, i.isLt⟩) = a := rfl
    rw [conjStage_self, hlast, ← anomalousDimODE_def, ha, ← conjODEChain_def] at hm
    exact hm
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [conjODEChainAux]
    have hlt : k < m := by omega
    have hf := odeStepOp_gammaStageODE_succ a ⟨k, hlt⟩
    have hg := (conjStage_step a αInv β Φ hlt).symm
    change conjODEChainAux (fun i : Fin k ↦ a ⟨i.1, by omega⟩) αInv β (anomalousDimODE a)
      (odeStepOp (a ⟨k, hlt⟩) (anomalousDimODE a) (gammaStageODE a (⟨k, hlt⟩ : Fin m).succ)) Φ
      (conjStepOp (a ⟨k, hlt⟩) αInv β (anomalousDimODE a)
        (gammaStageODE a (⟨k, hlt⟩ : Fin m).succ) Φ (conjStage a αInv β Φ (k + 1))) = _
    rw [hf, hg]; exact ih (by omega)

/-- Leading-order characteristic polynomial identity: the constant term of `conjODEChain` factors
as $\prod_{i=1}^m (1 - 2 a_i \alpha^{-1}) \cdot [x^0]\Phi$. -/
theorem constantCoeff_conjODEChain {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R) (αInv β : R)
    (Φ : PowerSeries R) :
    constantCoeff (conjODEChain a αInv β Φ) =
      (∏ i : Fin m, (1 - 2 * a i * αInv)) * constantCoeff Φ := by
  have hdiv0 : constantCoeff (seriesDivX (anomalousDimODE a)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_seriesDivX, coeff_anomalousDimODE,
      anomalousDimCoeff_one]
  rw [conjODEChain_eq_conjStage_zero]
  suffices h : ∀ (d : ℕ) (hd : d ≤ m),
      constantCoeff (conjStage a αInv β Φ (m - d)) =
        (∏ i : Fin m with m - d ≤ i.1, (1 - 2 * a i * αInv)) * constantCoeff Φ by
    have hm := h m le_rfl
    rw [Nat.sub_self] at hm
    have huniv : ({i : Fin m | 0 ≤ i.1} : Finset (Fin m)) = univ := by ext i; simp
    rwa [huniv] at hm
  intro d hd
  induction d with
  | zero =>
    rw [Nat.sub_zero, conjStage_self]
    have hemp : ({i : Fin m | m ≤ i.1} : Finset (Fin m)) = ∅ := by ext i; simp [i.isLt.not_ge]
    rw [hemp, prod_empty, one_mul]
  | succ d ih =>
    have hk : m - (d + 1) < m := by omega
    have hsucc : m - (d + 1) + 1 = m - d := by omega
    rw [conjStage_step a αInv β Φ hk, hsucc, conjStepOp_def, conjMulPointing_def]
    simp only [map_sub, map_add, map_mul, constantCoeff_C, constantCoeff_anomalousDimODE,
      constantCoeff_pointingOp, constantCoeff_gammaStageODE, neg_zero, zero_mul, mul_zero,
      add_zero, sub_zero, hdiv0, mul_one, ih (by omega)]
    have hsplit : ({i : Fin m | m - (d + 1) ≤ i.1} : Finset (Fin m)) =
        insert ⟨m - (d + 1), hk⟩ ({i : Fin m | m - d ≤ i.1} : Finset (Fin m)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hnot : (⟨m - (d + 1), hk⟩ : Fin m) ∉ ({i : Fin m | m - d ≤ i.1} : Finset (Fin m)) := by
      simp; omega
    rw [hsplit, prod_insert hnot]; ring

/-- The $q$-th characteristic exponential scale $\alpha_q = 2 a_q$. -/
def transseriesAlpha {R : Type*} [Semiring R] {m : ℕ} (a : Fin m → R) (q : Fin m) : R :=
  2 * a q

theorem transseriesAlpha_def {R : Type*} [Semiring R] {m : ℕ} (a : Fin m → R) (q : Fin m) :
    transseriesAlpha a q = 2 * a q := by rfl

@[simp]
theorem transseriesAlpha_apply {R : Type*} [Semiring R] {m : ℕ} (a : Fin m → R) (q : Fin m) :
    transseriesAlpha a q = 2 * a q := by rfl

/-- The $q$-th transseries algebraic exponent
$\beta_q = \frac{1}{2 a_q} \sum_{i \ne q} a_i + \frac{1}{2} \prod_{i \ne q} \frac{a_q}{a_q - a_i}$.
-/
noncomputable def transseriesBeta {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) (q : Fin m) : F :=
  (2 * a q)⁻¹ * (∑ i ∈ univ.erase q, a i) + 2⁻¹ * (∏ i ∈ univ.erase q, a q / (a q - a i))

theorem transseriesBeta_def {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) (q : Fin m) :
    transseriesBeta a q =
      (2 * a q)⁻¹ * (∑ i ∈ univ.erase q, a i) + 2⁻¹ * (∏ i ∈ univ.erase q, a q / (a q - a i)) := by
  rfl

/-- Exact resurgence formula correspondence matching the asymptotic exponent $\beta_q$ from
Section 4.1. -/
theorem transseriesBeta_eq_resurgentFormula {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    (q : Fin m) :
    transseriesBeta a q =
      1 / (2 * a q) * (∑ i ∈ univ.erase q, a i) +
        (1 / 2 : F) * (∏ i ∈ univ.erase q, a q / (a q - a i)) := by
  simp [transseriesBeta_def, one_div]

/-- Over any field, a normalized profile (`constantCoeff Φ = 1`) annihilates the leading term of
`conjODEChain` at $\alpha \ne 0$ if and only if $\alpha = \alpha_q = 2 a_q$ for some $q$. -/
theorem constantCoeff_conjODEChain_eq_zero_iff {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    {α : F} (hα : α ≠ 0) (β : F) {Φ : PowerSeries F} (hΦ : constantCoeff Φ = 1) :
    constantCoeff (conjODEChain a α⁻¹ β Φ) = 0 ↔ ∃ q : Fin m, α = transseriesAlpha a q := by
  rw [constantCoeff_conjODEChain, hΦ, mul_one, prod_eq_zero_iff]
  constructor
  · rintro ⟨q, _, hq⟩
    have hmul : 2 * a q * α⁻¹ = 1 := (sub_eq_zero.mp hq).symm
    exact ⟨q, by calc α = (2 * a q * α⁻¹) * α := by rw [hmul, one_mul]
      _ = transseriesAlpha a q := by rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]; rfl⟩
  · rintro ⟨q, rfl⟩
    refine ⟨q, mem_univ q, ?_⟩
    rw [transseriesAlpha_apply] at hα ⊢
    rw [mul_inv_cancel₀ hα, sub_self]

private theorem coeff_conjStepOp_le_and_succ {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    (j : Fin m) {q : Fin m} (haq : a q ≠ 0) (h2 : (2 : F) ≠ 0) (β : F) (M : ℕ)
    {Φ Ψ : PowerSeries F} (hΦ : ∀ n < M, coeff n Φ = 0) (hΨ : ∀ n < M, coeff n Ψ = 0) :
    (∀ n < M, coeff n (conjStepOp (a j) (2 * a q)⁻¹ β (anomalousDimODE a)
      (gammaStageODE a j.succ) Φ Ψ) = 0) ∧
    coeff M (conjStepOp (a j) (2 * a q)⁻¹ β (anomalousDimODE a)
      (gammaStageODE a j.succ) Φ Ψ) = ((a q - a j) / a q) * coeff M Ψ ∧
    coeff (M + 1) (conjStepOp (a j) (2 * a q)⁻¹ β (anomalousDimODE a)
      (gammaStageODE a j.succ) Φ Ψ) =
      ((a q - a j) / a q) * coeff (M + 1) Ψ -
        a j * (coeff M Φ + (2 * (M : F) - (2 * β + 1) + (a q)⁻¹ * ∑ r : Fin m, a r) *
          coeff M Ψ) := by
  set S := conjStepOp (a j) (2 * a q)⁻¹ β (anomalousDimODE a) (gammaStageODE a j.succ) Φ Ψ
  have hterm_f : ∀ n ≤ M, coeff n (Φ * pointingOp (gammaStageODE a j.succ)) = 0 := by
    intro n hn
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
      coeff i Φ * coeff k (pointingOp (gammaStageODE a j.succ))]
    refine sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hiM : i < M
    · rw [hΦ i hiM, zero_mul]
    · rw [show n - i = 0 by omega, coeff_zero_eq_constantCoeff, constantCoeff_pointingOp,
        constantCoeff_gammaStageODE, neg_zero, mul_zero]
  have hterm_γ : ∀ n ≤ M,
      coeff n (anomalousDimODE a * (pointingOp Ψ - C (2 * β) * Ψ)) = 0 := by
    intro n hn
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
      coeff i (anomalousDimODE a) * coeff k (pointingOp Ψ - C (2 * β) * Ψ)]
    refine sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hkM : n - i < M
    · rw [map_sub, coeff_pointingOp, coeff_C_mul, hΨ (n - i) hkM]; ring
    · rw [show i = 0 by omega, coeff_anomalousDimODE, anomalousDimCoeff_zero, zero_mul]
  have hterm_div_lt : ∀ n < M, coeff n (seriesDivX (anomalousDimODE a) * Ψ) = 0 := fun n hn ↦ by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
      coeff i (seriesDivX (anomalousDimODE a)) * coeff k Ψ]
    exact sum_eq_zero fun i hi ↦ by rw [hΨ (n - i) (by have := mem_range.mp hi; omega), mul_zero]
  refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
  · dsimp only [S]; rw [conjStepOp_def, conjMulPointing_def]
    simp only [map_sub, map_add, mul_assoc, coeff_C_mul]
    rw [hΨ n hn, hterm_div_lt n hn, hterm_γ n hn.le, hterm_f n hn.le]; ring
  · dsimp only [S]; rw [conjStepOp_def, conjMulPointing_def]
    simp only [map_sub, map_add, mul_assoc, coeff_C_mul]
    rw [hterm_γ M le_rfl, hterm_f M le_rfl]
    have hdivM : coeff M (seriesDivX (anomalousDimODE a) * Ψ) = coeff M Ψ := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
        coeff i (seriesDivX (anomalousDimODE a)) * coeff k Ψ, sum_range_succ',
        sum_eq_zero fun i hi ↦ by rw [hΨ (M - (i + 1)) (by have := mem_range.mp hi; omega),
          mul_zero], zero_add]
      simp
    rw [hdivM]; field_simp [haq, h2]; ring
  · dsimp only [S]; rw [conjStepOp_def, conjMulPointing_def]
    simp only [map_sub, map_add, mul_assoc, coeff_C_mul]
    have hf1 : coeff (M + 1) (Φ * pointingOp (gammaStageODE a j.succ)) = coeff M Φ := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
        coeff i Φ * coeff k (pointingOp (gammaStageODE a j.succ)),
        sum_range_succ, sum_range_succ, sum_eq_zero fun x hx ↦ by
          rw [hΦ x (mem_range.mp hx), zero_mul]]
      rw [zero_add, show M + 1 - M = 1 by omega, Nat.sub_self, coeff_pointingOp,
        coeff_gammaStageODE, gammaStageCoeff_one, coeff_zero_eq_constantCoeff,
        constantCoeff_pointingOp, constantCoeff_gammaStageODE, neg_zero, mul_zero, add_zero]
      push_cast; ring
    have hγ1 : coeff (M + 1) (anomalousDimODE a * (pointingOp Ψ - C (2 * β) * Ψ)) =
        (2 * (M : F) - 1 - 2 * β) * coeff M Ψ := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
        coeff i (anomalousDimODE a) * coeff k (pointingOp Ψ - C (2 * β) * Ψ),
        sum_range_succ', sum_range_succ', sum_eq_zero fun k hk ↦ by
          have hlt : M + 1 - (k + 1 + 1) < M := by have := mem_range.mp hk; omega
          rw [map_sub, coeff_pointingOp, coeff_C_mul, hΨ _ hlt]; ring]
      rw [zero_add, show M + 1 - (0 + 1) = M by omega, coeff_anomalousDimODE,
        anomalousDimCoeff_one, one_mul, coeff_anomalousDimODE, anomalousDimCoeff_zero, zero_mul,
        add_zero, map_sub, coeff_pointingOp, coeff_C_mul]; ring
    have hdiv1 : coeff (M + 1) (seriesDivX (anomalousDimODE a) * Ψ) =
        coeff (M + 1) Ψ + (∑ r : Fin m, a r) * coeff M Ψ := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
        coeff i (seriesDivX (anomalousDimODE a)) * coeff k Ψ,
        sum_range_succ', sum_range_succ', sum_eq_zero fun k hk ↦ by
          rw [hΨ (M + 1 - (k + 1 + 1)) (by have := mem_range.mp hk; omega), mul_zero]]
      rw [zero_add, show M + 1 - (0 + 1) = M by omega, Nat.sub_zero, coeff_seriesDivX,
        coeff_anomalousDimODE, anomalousDimCoeff_two, coeff_seriesDivX, coeff_anomalousDimODE,
        anomalousDimCoeff_one, one_mul, add_comm]
    rw [hf1, hγ1, hdiv1]; field_simp [haq, h2]; ring

/-- Unified indicial identity at $\alpha = 2 a_q$: if $\Phi$ vanishes below degree $M$, then
`conjODEChain a (2 * a q)⁻¹ β Φ` vanishes up to degree $M$, and its degree-$(M + 1)$ coefficient is
given in closed form by $[x^M]\Phi$. -/
theorem coeff_conjODEChain_at_alpha {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) {q : Fin m}
    (haq : a q ≠ 0) (h2 : (2 : F) ≠ 0) (β : F) (M : ℕ) {Φ : PowerSeries F}
    (hΦ : ∀ n < M, coeff n Φ = 0) :
    (∀ n ≤ M, coeff n (conjODEChain a (2 * a q)⁻¹ β Φ) = 0) ∧
    coeff (M + 1) (conjODEChain a (2 * a q)⁻¹ β Φ) =
      (a q * (∏ i ∈ univ.erase q, (a q - a i) / a q) *
          (2 * (β - (M : F)) - (a q)⁻¹ * ∑ i ∈ univ.erase q, a i) - a q) * coeff M Φ := by
  let lam : Fin m → F := fun i ↦ (a q - a i) / a q
  have hstage_le : ∀ (d : ℕ) (hd : d ≤ m),
      (∀ n < M, coeff n (conjStage a (2 * a q)⁻¹ β Φ (m - d)) = 0) ∧
      coeff M (conjStage a (2 * a q)⁻¹ β Φ (m - d)) =
        (∏ i : Fin m with m - d ≤ i.1, lam i) * coeff M Φ := by
    intro d hd
    induction d with
    | zero =>
      rw [Nat.sub_zero, conjStage_self]
      have hemp : ({i : Fin m | m ≤ i.1} : Finset (Fin m)) = ∅ := by ext i; simp [i.isLt.not_ge]
      exact ⟨hΦ, by rw [hemp, prod_empty, one_mul]⟩
    | succ d ih =>
      obtain ⟨ih_lt, ih_M⟩ := ih (by omega)
      have hk : m - (d + 1) < m := by omega
      have hsucc : m - (d + 1) + 1 = m - d := by omega
      have hstep := coeff_conjStepOp_le_and_succ a ⟨m - (d + 1), hk⟩ haq h2 β M hΦ ih_lt
      rw [conjStage_step a (2 * a q)⁻¹ β Φ hk, hsucc]
      refine ⟨hstep.1, ?_⟩
      rw [hstep.2.1, ih_M]
      have hsplit : ({i : Fin m | m - (d + 1) ≤ i.1} : Finset (Fin m)) =
          insert ⟨m - (d + 1), hk⟩ ({i : Fin m | m - d ≤ i.1} : Finset (Fin m)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hnot : (⟨m - (d + 1), hk⟩ : Fin m) ∉ ({i : Fin m | m - d ≤ i.1} : Finset (Fin m)) := by
        simp; omega
      rw [hsplit, prod_insert hnot]; dsimp only [lam]; ring
  have hzero_le : ∀ k : ℕ, k ≤ q.1 →
      coeff M (conjStage a (2 * a q)⁻¹ β Φ k) = 0 := by
    intro k hkq
    have hq_lt := q.isLt
    have h := (hstage_le (m - k) (by omega)).2
    rw [show m - (m - k) = k by omega] at h
    rw [h, prod_eq_zero (show q ∈ ({i : Fin m | k ≤ i.1} : Finset (Fin m)) by simp [hkq])
      (by dsimp [lam]; rw [sub_self, zero_div]), zero_mul]
  rw [conjODEChain_eq_conjStage_zero]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rcases lt_or_eq_of_le hn with hlt | rfl
    · have h0 := (hstage_le m le_rfl).1 n hlt; rwa [Nat.sub_self] at h0
    · exact hzero_le 0 (Nat.zero_le q.1)
  · set V := coeff (M + 1) (conjStage a (2 * a q)⁻¹ β Φ q.1)
    have hdown : ∀ (d : ℕ) (hd : d ≤ q.1),
        coeff (M + 1) (conjStage a (2 * a q)⁻¹ β Φ (q.1 - d)) =
          (∏ i : Fin m with q.1 - d ≤ i.1 ∧ i.1 < q.1, lam i) * (V + a q * coeff M Φ) -
            a q * coeff M Φ := by
      intro d hd
      induction d with
      | zero =>
        rw [Nat.sub_zero]
        have hemp : ({i : Fin m | q.1 ≤ i.1 ∧ i.1 < q.1} : Finset (Fin m)) = ∅ := by ext i; simp
        rw [hemp, prod_empty, one_mul]
        change V = V + a q * coeff M Φ - a q * coeff M Φ; ring
      | succ d ih =>
        have hq_lt := q.isLt
        have hk : q.1 - (d + 1) < m := by omega
        have hsucc : q.1 - (d + 1) + 1 = q.1 - d := by omega
        have hlt_prev : ∀ n < M, coeff n (conjStage a (2 * a q)⁻¹ β Φ (q.1 - d)) = 0 := by
          have h := (hstage_le (m - (q.1 - d)) (by omega)).1
          rwa [show m - (m - (q.1 - d)) = q.1 - d by omega] at h
        have hstep := (coeff_conjStepOp_le_and_succ a ⟨q.1 - (d + 1), hk⟩ haq h2 β M hΦ
          hlt_prev).2.2
        rw [conjStage_step a (2 * a q)⁻¹ β Φ hk, hsucc, hstep, hzero_le (q.1 - d) (by omega),
          mul_zero, add_zero, ih (by omega)]
        have hsplit : ({i : Fin m | q.1 - (d + 1) ≤ i.1 ∧ i.1 < q.1} : Finset (Fin m)) =
            insert ⟨q.1 - (d + 1), hk⟩
              ({i : Fin m | q.1 - d ≤ i.1 ∧ i.1 < q.1} : Finset (Fin m)) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨q.1 - (d + 1), hk⟩ : Fin m) ∉
            ({i : Fin m | q.1 - d ≤ i.1 ∧ i.1 < q.1} : Finset (Fin m)) := by simp; omega
        rw [hsplit, prod_insert hnot]; dsimp only [lam]; field_simp [haq]; ring
    have h0 := hdown q.1 le_rfl
    rw [Nat.sub_self, show ({i : Fin m | 0 ≤ i.1 ∧ i.1 < q.1} : Finset (Fin m)) =
      ({i : Fin m | i.1 < q.1} : Finset (Fin m)) by ext i; simp] at h0
    rw [h0]
    have hV : V = -a q * (coeff M Φ +
        (2 * (M : F) - (2 * β + 1) + (a q)⁻¹ * ∑ r : Fin m, a r) *
          ((∏ i : Fin m with q.1 + 1 ≤ i.1, lam i) * coeff M Φ)) := by
      dsimp only [V]
      have hq_lt := q.isLt
      have hlt_q1 : ∀ n < M, coeff n (conjStage a (2 * a q)⁻¹ β Φ (q.1 + 1)) = 0 := by
        have h := (hstage_le (m - (q.1 + 1)) (by omega)).1
        rwa [show m - (m - (q.1 + 1)) = q.1 + 1 by omega] at h
      have hMq1 : coeff M (conjStage a (2 * a q)⁻¹ β Φ (q.1 + 1)) =
          (∏ i : Fin m with q.1 + 1 ≤ i.1, lam i) * coeff M Φ := by
        have h := (hstage_le (m - (q.1 + 1)) (by omega)).2
        rwa [show m - (m - (q.1 + 1)) = q.1 + 1 by omega] at h
      have hstep := (coeff_conjStepOp_le_and_succ a q haq h2 β M hΦ hlt_q1).2.2
      have hq_eq : (⟨q.1, q.isLt⟩ : Fin m) = q := Fin.ext rfl
      rw [conjStage_step a (2 * a q)⁻¹ β Φ q.isLt, hq_eq, hstep, sub_self, zero_div, zero_mul,
        zero_sub, hMq1]
      ring
    have hsum_split : (∑ r : Fin m, a r) = a q + ∑ i ∈ univ.erase q, a i :=
      (add_sum_erase univ a (mem_univ q)).symm
    have hprod_merge : (∏ i : Fin m with i.1 < q.1, lam i) *
        (∏ i : Fin m with q.1 + 1 ≤ i.1, lam i) = ∏ i ∈ univ.erase q, lam i := by
      rw [← prod_union]
      · congr 1; ext i
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq,
          Fin.ext_iff]
        exact ⟨fun h heq ↦ by omega, fun hne ↦ by omega⟩
      · rw [disjoint_iff_ne]
        intro i hi j hj hij
        simp only [mem_filter, mem_univ, true_and] at hi hj
        rw [Fin.ext_iff] at hij; omega
    rw [hV, hsum_split]
    calc (∏ i : Fin m with i.1 < q.1, lam i) *
            (-a q * (coeff M Φ + (2 * (M : F) - (2 * β + 1) + (a q)⁻¹ *
              (a q + ∑ i ∈ univ.erase q, a i)) *
              ((∏ i : Fin m with q.1 + 1 ≤ i.1, lam i) * coeff M Φ)) + a q * coeff M Φ) -
          a q * coeff M Φ
        = a q * ((∏ i : Fin m with i.1 < q.1, lam i) * (∏ i : Fin m with q.1 + 1 ≤ i.1, lam i)) *
            ((2 * β + 1 - 2 * (M : F)) - (a q)⁻¹ * (a q + ∑ i ∈ univ.erase q, a i)) *
            coeff M Φ - a q * coeff M Φ := by ring
      _ = (a q * (∏ i ∈ univ.erase q, lam i) *
            (2 * (β - (M : F)) - (a q)⁻¹ * ∑ i ∈ univ.erase q, a i) - a q) * coeff M Φ := by
        rw [hprod_merge, mul_add (a q)⁻¹, inv_mul_cancel₀ haq]; ring

private theorem prod_sub_div_ne_zero {F : Type*} [Field F] {m : ℕ} {a : Fin m → F}
    (hinj : Function.Injective a) {q : Fin m} (haq : a q ≠ 0) :
    (∏ i ∈ univ.erase q, (a q - a i) / a q) ≠ 0 :=
  prod_ne_zero_iff.mpr fun i hi ↦ div_ne_zero
    (sub_ne_zero.mpr fun heq ↦ (mem_erase.mp hi).1 (hinj heq : q = i).symm) haq

private theorem beta_indicial_cancel {F : Type*} [Field F] [CharZero F] {m : ℕ} {a : Fin m → F}
    (hinj : Function.Injective a) {q : Fin m} (haq : a q ≠ 0) :
    a q * (∏ i ∈ univ.erase q, (a q - a i) / a q) *
      (2 * transseriesBeta a q - (a q)⁻¹ * ∑ i ∈ univ.erase q, a i) - a q = 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hprod_mul : (∏ i ∈ univ.erase q, (a q - a i) / a q) *
      (∏ i ∈ univ.erase q, a q / (a q - a i)) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i hi ↦ ?_
    have hij : a q - a i ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ (mem_erase.mp hi).1 (hinj heq : q = i).symm
    field_simp [haq, hij]
  rw [transseriesBeta_def]
  have h2b : 2 * ((2 * a q)⁻¹ * ∑ i ∈ univ.erase q, a i +
      2⁻¹ * ∏ i ∈ univ.erase q, a q / (a q - a i)) -
      (a q)⁻¹ * ∑ i ∈ univ.erase q, a i =
      ∏ i ∈ univ.erase q, a q / (a q - a i) := by field_simp [haq, h2]; ring
  rw [h2b, mul_assoc, hprod_mul, mul_one, sub_self]

/-- For pairwise distinct nonzero $a_1, \dots, a_m$ over a characteristic-zero field, any normalized
formal transseries profile (`constantCoeff Φ = 1`) solving `conjODEChain a α⁻¹ β Φ = 0` (even to
first subleading order) uniquely forces $(\alpha, \beta) = (\alpha_q, \beta_q)$ for a unique index
$q$. -/
theorem eq_transseriesAlpha_and_beta_of_conjODEChain_eq_zero {F : Type*} [Field F] [CharZero F]
    {m : ℕ} {a : Fin m → F} (hinj : Function.Injective a) (ha : ∀ i, a i ≠ 0) {α : F}
    (hα : α ≠ 0) {β : F} {Φ : PowerSeries F} (hΦ : constantCoeff Φ = 1)
    (h0 : constantCoeff (conjODEChain a α⁻¹ β Φ) = 0)
    (h1 : coeff 1 (conjODEChain a α⁻¹ β Φ) = 0) :
    ∃! q : Fin m, α = transseriesAlpha a q ∧ β = transseriesBeta a q := by
  obtain ⟨q, hαq⟩ := (constantCoeff_conjODEChain_eq_zero_iff a hα β hΦ).mp h0
  refine ⟨q, ⟨hαq, ?_⟩, fun p ⟨hαp, _⟩ ↦ hinj (mul_left_cancel₀ two_ne_zero
    (by simpa [transseriesAlpha_apply] using hαp.symm.trans hαq))⟩
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have haq := ha q
  rw [hαq, transseriesAlpha_apply] at h1
  have hcoeff1 :=
    (coeff_conjODEChain_at_alpha a haq h2 β 0 (Φ := Φ) (fun _ hn ↦ by omega)).2
  rw [Nat.cast_zero, sub_zero, coeff_zero_eq_constantCoeff, hΦ, mul_one] at hcoeff1
  rw [hcoeff1] at h1
  have hprod_ne := prod_sub_div_ne_zero hinj haq
  have hprod_inv : (∏ i ∈ univ.erase q, (a q - a i) / a q)⁻¹ =
      ∏ i ∈ univ.erase q, a q / (a q - a i) := by
    rw [← prod_inv_distrib]; exact prod_congr rfl fun i _ ↦ inv_div (a q - a i) (a q)
  have hlin : 2 * β - (a q)⁻¹ * (∑ i ∈ univ.erase q, a i) =
      ∏ i ∈ univ.erase q, a q / (a q - a i) := by
    have heq := sub_eq_zero.mp h1
    calc 2 * β - (a q)⁻¹ * (∑ i ∈ univ.erase q, a i)
        = (a q * (∏ i ∈ univ.erase q, (a q - a i) / a q))⁻¹ *
            (a q * (∏ i ∈ univ.erase q, (a q - a i) / a q) *
              (2 * β - (a q)⁻¹ * ∑ i ∈ univ.erase q, a i)) := by
            rw [inv_mul_cancel_left₀ (mul_ne_zero haq hprod_ne)]
      _ = (a q * (∏ i ∈ univ.erase q, (a q - a i) / a q))⁻¹ * a q := by rw [heq]
      _ = (∏ i ∈ univ.erase q, (a q - a i) / a q)⁻¹ := by field_simp [haq, hprod_ne]
      _ = ∏ i ∈ univ.erase q, a q / (a q - a i) := hprod_inv
  rw [transseriesBeta_def]
  have hβ : β = 2⁻¹ * ((a q)⁻¹ * ∑ i ∈ univ.erase q, a i +
      ∏ i ∈ univ.erase q, a q / (a q - a i)) := by
    calc β = 2⁻¹ * (2 * β) := by field_simp [h2]
      _ = 2⁻¹ * ((a q)⁻¹ * ∑ i ∈ univ.erase q, a i +
            (2 * β - (a q)⁻¹ * ∑ i ∈ univ.erase q, a i)) := by ring
      _ = 2⁻¹ * ((a q)⁻¹ * ∑ i ∈ univ.erase q, a i +
            ∏ i ∈ univ.erase q, a q / (a q - a i)) := by rw [hlin]
  rw [hβ, mul_add, ← mul_assoc, ← mul_inv]

private noncomputable def transseriesPolyUpTo {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    (q : Fin m) : ℕ → PowerSeries F
  | 0 => 1
  | k + 1 =>
      let P := transseriesPolyUpTo a q k
      let kap : F := -2 * ((k + 1 : ℕ) : F) * a q * (∏ i ∈ univ.erase q, (a q - a i) / a q)
      let c : F := -kap⁻¹ * coeff (k + 2) (conjODEChain a (2 * a q)⁻¹ (transseriesBeta a q) P)
      P + C c * X ^ (k + 1)

/-- Recursive coefficient sequence of the $q$-th normalized formal transseries profile $\Phi_q$. -/
noncomputable def transseriesProfileCoeff {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    (q : Fin m) (n : ℕ) : F := coeff n (transseriesPolyUpTo a q n)

/-- The $q$-th normalized formal transseries profile $\Phi_q(x) \in F\llbracket x \rrbracket$. -/
noncomputable def transseriesProfile {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    (q : Fin m) : PowerSeries F := PowerSeries.mk (transseriesProfileCoeff a q)

theorem transseriesProfile_def {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) (q : Fin m) :
    transseriesProfile a q = PowerSeries.mk (transseriesProfileCoeff a q) := by rfl

@[simp]
theorem coeff_transseriesProfile {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) (q : Fin m)
    (n : ℕ) : coeff n (transseriesProfile a q) = transseriesProfileCoeff a q n := coeff_mk n _

@[simp]
theorem constantCoeff_transseriesProfile {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    (q : Fin m) : constantCoeff (transseriesProfile a q) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_transseriesProfile, transseriesProfileCoeff,
    transseriesPolyUpTo, coeff_zero_eq_constantCoeff, map_one]

private theorem coeff_sum_range_C_mul_X_pow {R : Type*} [CommRing R] (M n : ℕ) (c : ℕ → R) :
    coeff n (∑ r ∈ range M, C (c r) * X ^ r) = if n < M then c n else 0 := by
  rw [map_sum]
  have hX : ∀ r, coeff n (C (c r) * X ^ r) = if n = r then c r else 0 := fun r ↦ by
    rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> ring
  simp_rw [hX]
  rw [Finset.sum_ite_eq (range M) n c]
  simp [mem_range]

private theorem coeff_transseriesPolyUpTo_gt {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    (q : Fin m) (k n : ℕ) (hkn : k < n) : coeff n (transseriesPolyUpTo a q k) = 0 := by
  induction k with
  | zero => rw [transseriesPolyUpTo, coeff_one, ite_eq_right_iff.mpr fun h0 ↦ by omega]
  | succ k ih =>
    rw [transseriesPolyUpTo, map_add, coeff_C_mul, coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, add_zero]
    exact ih (by omega)

private theorem coeff_transseriesPolyUpTo_eq_profile {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    (q : Fin m) {k n : ℕ} (hnk : n ≤ k) :
    coeff n (transseriesPolyUpTo a q k) = transseriesProfileCoeff a q n := by
  induction k with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · rfl
    · rw [transseriesPolyUpTo, map_add, coeff_C_mul, coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, add_zero]
      exact ih (Nat.lt_succ_iff.mp hlt)

private theorem transseriesPolyUpTo_eq_sum {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    (q : Fin m) (k : ℕ) :
    transseriesPolyUpTo a q k =
      ∑ r ∈ range (k + 1), C (coeff r (transseriesProfile a q)) * X ^ r := by
  ext n; rw [coeff_sum_range_C_mul_X_pow]; split_ifs with hlt
  · rw [coeff_transseriesProfile]
    exact coeff_transseriesPolyUpTo_eq_profile a q (Nat.lt_succ_iff.mp hlt)
  · exact coeff_transseriesPolyUpTo_gt a q k n (by omega)

private theorem coeff_conjODEChain_decomp {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {a : Fin m → F} (hinj : Function.Injective a) {q : Fin m} (haq : a q ≠ 0) (k : ℕ)
    (Φ : PowerSeries F) :
    coeff (k + 2) (conjODEChain a (2 * a q)⁻¹ (transseriesBeta a q) Φ) =
      coeff (k + 2) (conjODEChain a (2 * a q)⁻¹ (transseriesBeta a q)
        (∑ r ∈ range (k + 1), C (coeff r Φ) * X ^ r)) +
      (-2 * ((k + 1 : ℕ) : F) * a q * (∏ i ∈ univ.erase q, (a q - a i) / a q)) *
        coeff (k + 1) Φ := by
  set L := conjODEChainLinear a (2 * a q)⁻¹ (transseriesBeta a q)
  set P := ∑ r ∈ range (k + 1), C (coeff r Φ) * X ^ r
  set R := Φ - P - C (coeff (k + 1) Φ) * X ^ (k + 1)
  have hΦ_eq : Φ = P + C (coeff (k + 1) Φ) * X ^ (k + 1) + R := by dsimp [R]; abel
  have hR : ∀ n < k + 2, coeff n R = 0 := by
    intro n hn; dsimp only [R, P]
    rw [map_sub, map_sub, coeff_sum_range_C_mul_X_pow, coeff_C_mul, coeff_X_pow]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, sub_self, sub_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, sub_zero, sub_self]
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hLR : coeff (k + 2) (L R) = 0 :=
    (coeff_conjODEChain_at_alpha a haq h2 (transseriesBeta a q) (k + 2) hR).1 (k + 2) le_rfl
  have hXk_lt : ∀ n < k + 1, coeff n (X ^ (k + 1) : PowerSeries F) = 0 := fun n hn ↦ by
    rw [coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega]
  have hLXk := (coeff_conjODEChain_at_alpha a haq h2 (transseriesBeta a q) (k + 1) hXk_lt).2
  rw [coeff_X_pow_self, mul_one] at hLXk
  have hLXk_val : coeff (k + 2) (L (X ^ (k + 1))) =
      -2 * ((k + 1 : ℕ) : F) * a q * (∏ i ∈ univ.erase q, (a q - a i) / a q) := by
    change coeff (k + 1 + 1) (conjODEChain a (2 * a q)⁻¹ (transseriesBeta a q) (X ^ (k + 1))) = _
    rw [hLXk]
    calc (a q * (∏ i ∈ univ.erase q, (a q - a i) / a q) *
            (2 * (transseriesBeta a q - ((k + 1 : ℕ) : F)) -
              (a q)⁻¹ * ∑ i ∈ univ.erase q, a i) - a q)
        = (a q * (∏ i ∈ univ.erase q, (a q - a i) / a q) *
            (2 * transseriesBeta a q - (a q)⁻¹ * ∑ i ∈ univ.erase q, a i) - a q) +
          (-2 * ((k + 1 : ℕ) : F) * a q * (∏ i ∈ univ.erase q, (a q - a i) / a q)) := by ring
      _ = -2 * ((k + 1 : ℕ) : F) * a q * (∏ i ∈ univ.erase q, (a q - a i) / a q) := by
          rw [beta_indicial_cancel hinj haq, zero_add]
  change coeff (k + 2) (L Φ) = coeff (k + 2) (L P) + _
  conv_lhs => rw [hΦ_eq]
  have hsmul : C (coeff (k + 1) Φ) * X ^ (k + 1) = coeff (k + 1) Φ • (X ^ (k + 1) : F⟦X⟧) := by
    rw [Algebra.smul_def]; rfl
  rw [hsmul, L.map_add, L.map_add, L.map_smul, map_add, map_add, hLR, add_zero,
    LinearMap.map_smul, smul_eq_mul, hLXk_val, mul_comm]

/-- For distinct nonzero $a_1, \dots, a_m$ over a characteristic-zero field,
`transseriesProfile a q` solves `conjODEChain = 0` to all orders in $x$. -/
theorem conjODEChain_transseriesProfile {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {a : Fin m → F} (hinj : Function.Injective a) (ha : ∀ i, a i ≠ 0) (q : Fin m) :
    conjODEChain a (2 * a q)⁻¹ (transseriesBeta a q) (transseriesProfile a q) = 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have haq := ha q
  ext (_ | _ | k)
  · rw [map_zero, coeff_zero_eq_constantCoeff, constantCoeff_conjODEChain,
      prod_eq_zero (mem_univ q) (by field_simp [haq]; ring), zero_mul]
  · rw [map_zero]
    have hc1 := (coeff_conjODEChain_at_alpha a haq h2 (transseriesBeta a q) 0
      (Φ := transseriesProfile a q) (fun _ hn ↦ by omega)).2
    rw [Nat.cast_zero, sub_zero, coeff_zero_eq_constantCoeff, constantCoeff_transseriesProfile,
      mul_one] at hc1
    rw [hc1]; exact beta_indicial_cancel hinj haq
  · rw [map_zero, coeff_conjODEChain_decomp hinj haq k (transseriesProfile a q),
      ← transseriesPolyUpTo_eq_sum a q k]
    set kap : F := -2 * ((k + 1 : ℕ) : F) * a q * (∏ i ∈ univ.erase q, (a q - a i) / a q)
    have hkap_ne : kap ≠ 0 := mul_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
        haq)
      (prod_sub_div_ne_zero hinj haq)
    have hcoeff : coeff (k + 1) (transseriesProfile a q) =
        -kap⁻¹ * coeff (k + 2)
          (conjODEChain a (2 * a q)⁻¹ (transseriesBeta a q) (transseriesPolyUpTo a q k)) := by
      rw [coeff_transseriesProfile, transseriesProfileCoeff, transseriesPolyUpTo, map_add,
        coeff_transseriesPolyUpTo_gt a q k (k + 1) (by omega), zero_add, coeff_C_mul,
        coeff_X_pow_self, mul_one]
    rw [hcoeff]; field_simp [hkap_ne]; ring

/-- All-orders existence and uniqueness of the normalized formal power series transseries profile
$\Phi_q \in F\llbracket x \rrbracket$. -/
theorem existsUnique_transseriesProfile {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {a : Fin m → F} (hinj : Function.Injective a) (ha : ∀ i, a i ≠ 0) (q : Fin m) :
    ∃! Φ : PowerSeries F,
      constantCoeff Φ = 1 ∧
        conjODEChain a (transseriesAlpha a q)⁻¹ (transseriesBeta a q) Φ = 0 := by
  refine ⟨transseriesProfile a q,
    ⟨constantCoeff_transseriesProfile a q, conjODEChain_transseriesProfile hinj ha q⟩, ?_⟩
  rintro Φ ⟨hΦ0, hΦode⟩
  have haq := ha q
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · rw [coeff_zero_eq_constantCoeff, hΦ0, constantCoeff_transseriesProfile]
    · have h1 := congrArg (coeff (k + 2)) hΦode
      have h2 := congrArg (coeff (k + 2)) (conjODEChain_transseriesProfile hinj ha q)
      rw [map_zero, transseriesAlpha_apply] at h1
      rw [map_zero] at h2
      rw [coeff_conjODEChain_decomp hinj haq k Φ] at h1
      rw [coeff_conjODEChain_decomp hinj haq k (transseriesProfile a q)] at h2
      have hsum_eq : (∑ r ∈ range (k + 1), C (coeff r Φ) * X ^ r) =
          (∑ r ∈ range (k + 1), C (coeff r (transseriesProfile a q)) * X ^ r) :=
        sum_congr rfl fun r hr ↦ by rw [ih r (by have := mem_range.mp hr; omega)]
      rw [hsum_eq] at h1
      have hkap_ne : (-2 * ((k + 1 : ℕ) : F) * a q *
          (∏ i ∈ univ.erase q, (a q - a i) / a q)) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
            (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))) haq)
          (prod_sub_div_ne_zero hinj haq)
      exact mul_left_cancel₀ hkap_ne (by linear_combination h1 - h2)

/-- `transseriesProfile a q` also solves the genuine Laurent-series conjugated ODE
`conjODEChainLaurent = 0`. -/
theorem conjODEChainLaurent_transseriesProfile {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {a : Fin m → F} (hinj : Function.Injective a) (ha : ∀ i, a i ≠ 0) (q : Fin m) :
    conjODEChainLaurent a (transseriesAlpha a q)⁻¹ (transseriesBeta a q)
      (transseriesProfile a q : LaurentSeries F) = 0 :=
  (conjODEChainLaurent_coe_eq_zero_iff a _ _ _).mpr (conjODEChain_transseriesProfile hinj ha q)

/-- The $q$-th canonical single-scale exponential transseries ansatz
$(\alpha_q^{-1}, \beta_q, \Phi_q)$. -/
noncomputable def canonicalExpTransAnsatz {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    (q : Fin m) : ExpTransAnsatz F where
  alphaInv := (transseriesAlpha a q)⁻¹
  beta := transseriesBeta a q
  profile := transseriesProfile a q

/-- `canonicalExpTransAnsatz a q` is normalized and annihilated by `conjODEChain`. -/
theorem conjODEChain_canonicalExpTransAnsatz {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {a : Fin m → F} (hinj : Function.Injective a) (ha : ∀ i, a i ≠ 0) (q : Fin m) :
    let A := canonicalExpTransAnsatz a q
    constantCoeff A.profile = 1 ∧ conjODEChain a A.alphaInv A.beta A.profile = 0 :=
  ⟨constantCoeff_transseriesProfile a q, conjODEChain_transseriesProfile hinj ha q⟩

end CharacteristicAndAllOrders

section ConcreteModels

private theorem anomalousDimCoeff_eq_gammaStageCoeff {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin m → R) (n : ℕ) : anomalousDimCoeff a n = gammaStageCoeff a (Fin.last m) n := by
  rw [← coeff_anomalousDimODE, anomalousDimODE_def, coeff_gammaStageODE]

private theorem gammaStageCoeff_two {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (j : Fin (m + 1)) : gammaStageCoeff a j 2 = ∑ i : Fin m with i.succ ≤ j, a i := by
  rw [gammaStageCoeff_add_two (n := 0)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [outerLabelCoeff_add_two (n := 0)]
  simp only [Icc_self, sum_singleton, Nat.cast_one, gammaStageCoeff_one]
  rw [anomalousDimCoeff_one]; ring

private theorem outerLabelCoeff_three {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (j : Fin m) :
    outerLabelCoeff a j 3 = a j * (anomalousDimCoeff a 2 + 3 * gammaStageCoeff a j.succ 2) := by
  rw [outerLabelCoeff_add_two (n := 1)]
  rw [show Icc 1 2 = ({1, 2} : Finset ℕ) from rfl, sum_insert (by decide), sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, gammaStageCoeff_one]
  rw [anomalousDimCoeff_one]; ring

private theorem outerLabelCoeff_four {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (j : Fin m) :
    outerLabelCoeff a j 4 =
      a j * (anomalousDimCoeff a 3 + 3 * anomalousDimCoeff a 2 * gammaStageCoeff a j.succ 2 +
        5 * gammaStageCoeff a j.succ 3) := by
  rw [outerLabelCoeff_add_two (n := 2)]
  rw [show Icc 1 3 = ({1, 2, 3} : Finset ℕ) from rfl, sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, gammaStageCoeff_one]
  rw [anomalousDimCoeff_one]; ring

/-- Symbolic low-order perturbative expansion $\gamma_{\mathrm{formal}}(x) = x + a_1 x^2 +
4 a_1^2 x^3 + 27 a_1^3 x^4 + \dots$ for the first-order case $m = 1$. -/
theorem coeff_anomalousDimODE_fin_one {R : Type*} [CommRing R] (a₁ : R) :
    let γ := anomalousDimODE (![a₁] : Fin 1 → R)
    coeff 0 γ = 0 ∧ coeff 1 γ = 1 ∧ coeff 2 γ = a₁ ∧
      coeff 3 γ = 4 * a₁ ^ 2 ∧ coeff 4 γ = 27 * a₁ ^ 3 := by
  let a : Fin 1 → R := ![a₁]
  simp only [coeff_anomalousDimODE, anomalousDimCoeff_zero, anomalousDimCoeff_one, true_and]
  have hf : ({i : Fin 1 | i.succ ≤ Fin.last 1} : Finset (Fin 1)) = univ := by decide
  have ha2 : anomalousDimCoeff a 2 = a₁ := by rw [anomalousDimCoeff_two, Fin.sum_univ_one]; rfl
  have hg2_1 : gammaStageCoeff a (Fin.last 1) 2 = a₁ :=
    (anomalousDimCoeff_eq_gammaStageCoeff a 2).symm.trans ha2
  have ha3 : anomalousDimCoeff a 3 = 4 * a₁ ^ 2 := by
    rw [anomalousDimCoeff_eq_gammaStageCoeff, gammaStageCoeff_add_two (n := 1), hf,
      Fin.sum_univ_one, outerLabelCoeff_three, ha2, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      hg2_1]
    dsimp [a]; ring
  have hg3_1 : gammaStageCoeff a (Fin.last 1) 3 = 4 * a₁ ^ 2 :=
    (anomalousDimCoeff_eq_gammaStageCoeff a 3).symm.trans ha3
  have ha4 : anomalousDimCoeff a 4 = 27 * a₁ ^ 3 := by
    rw [anomalousDimCoeff_eq_gammaStageCoeff, gammaStageCoeff_add_two (n := 2), hf,
      Fin.sum_univ_one, outerLabelCoeff_four, ha3, ha2, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      hg2_1, hg3_1]
    dsimp [a]; ring
  exact ⟨ha2, ha3, ha4⟩

/-- First-order transseries parameters $(\alpha_1, \beta_1) = (2 a_1, 1 / 2)$ for nonzero $a_1$. -/
theorem transseries_params_fin_one {F : Type*} [Field F] [CharZero F] (a₁ : F) (ha₁ : a₁ ≠ 0) :
    transseriesAlpha (![a₁] : Fin 1 → F) 0 = 2 * a₁ ∧
      transseriesBeta (![a₁] : Fin 1 → F) 0 = 1 / 2 :=
  ⟨rfl, by
    rw [transseriesBeta_def, show (univ.erase (0 : Fin 1)) = ∅ by decide, sum_empty, prod_empty]
    dsimp; field_simp [ha₁, (two_ne_zero : (2 : F) ≠ 0)]; ring⟩

/-- Symbolic low-order perturbative expansion for the second-order case $m = 2$:
$\gamma_{\mathrm{formal}}(x) = x + (a_1 + a_2)x^2 + (4(a_1^2 + a_2^2) + 5 a_1 a_2)x^3 +
(27(a_1^3 + a_2^3) + 40(a_1^2 a_2 + a_1 a_2^2))x^4 + \dots$ -/
theorem coeff_anomalousDimODE_fin_two {R : Type*} [CommRing R] (a₁ a₂ : R) :
    let γ := anomalousDimODE (![a₁, a₂] : Fin 2 → R)
    coeff 0 γ = 0 ∧ coeff 1 γ = 1 ∧ coeff 2 γ = a₁ + a₂ ∧
      coeff 3 γ = 4 * (a₁ ^ 2 + a₂ ^ 2) + 5 * a₁ * a₂ ∧
      coeff 4 γ = 27 * (a₁ ^ 3 + a₂ ^ 3) + 40 * (a₁ ^ 2 * a₂ + a₁ * a₂ ^ 2) := by
  let a : Fin 2 → R := ![a₁, a₂]
  simp only [coeff_anomalousDimODE, anomalousDimCoeff_zero, anomalousDimCoeff_one, true_and]
  have hf1 : ({i : Fin 2 | i.succ ≤ (1 : Fin 3)} : Finset (Fin 2)) = {0} := by decide
  have hf2 : ({i : Fin 2 | i.succ ≤ Fin.last 2} : Finset (Fin 2)) = univ := by decide
  have ha2 : anomalousDimCoeff a 2 = a₁ + a₂ := by
    rw [anomalousDimCoeff_two, Fin.sum_univ_two]; rfl
  have hg2_1 : gammaStageCoeff a 1 2 = a₁ := by rw [gammaStageCoeff_two, hf1, sum_singleton]; rfl
  have hg2_2 : gammaStageCoeff a (Fin.last 2) 2 = a₁ + a₂ :=
    (anomalousDimCoeff_eq_gammaStageCoeff a 2).symm.trans ha2
  have hL3_0 : outerLabelCoeff a 0 3 = a₁ * ((a₁ + a₂) + 3 * a₁) := by
    rw [outerLabelCoeff_three, ha2]; exact congrArg (fun x ↦ a₁ * ((a₁ + a₂) + 3 * x)) hg2_1
  have hL3_1 : outerLabelCoeff a 1 3 = a₂ * ((a₁ + a₂) + 3 * (a₁ + a₂)) := by
    rw [outerLabelCoeff_three, ha2]; exact congrArg (fun x ↦ a₂ * ((a₁ + a₂) + 3 * x)) hg2_2
  have hg3_1 : gammaStageCoeff a 1 3 = a₁ * ((a₁ + a₂) + 3 * a₁) := by
    rw [gammaStageCoeff_add_two (n := 1), hf1, sum_singleton, hL3_0]
  have ha3 : anomalousDimCoeff a 3 = 4 * (a₁ ^ 2 + a₂ ^ 2) + 5 * a₁ * a₂ := by
    rw [anomalousDimCoeff_eq_gammaStageCoeff, gammaStageCoeff_add_two (n := 1), hf2,
      Fin.sum_univ_two, hL3_0, hL3_1]; ring
  have hg3_2 : gammaStageCoeff a (Fin.last 2) 3 = 4 * (a₁ ^ 2 + a₂ ^ 2) + 5 * a₁ * a₂ :=
    (anomalousDimCoeff_eq_gammaStageCoeff a 3).symm.trans ha3
  have ha4 : anomalousDimCoeff a 4 =
      27 * (a₁ ^ 3 + a₂ ^ 3) + 40 * (a₁ ^ 2 * a₂ + a₁ * a₂ ^ 2) := by
    rw [anomalousDimCoeff_eq_gammaStageCoeff, gammaStageCoeff_add_two (n := 2), hf2,
      Fin.sum_univ_two, outerLabelCoeff_four, outerLabelCoeff_four, ha3, ha2]
    rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = Fin.last 2 from rfl,
      hg2_1, hg3_1, hg2_2, hg3_2]; dsimp [a]; ring
  exact ⟨ha2, ha3, ha4⟩

/-- Second-order symbolic transseries parameters $(\alpha_1, \beta_1)$ and $(\alpha_2, \beta_2)$
for distinct nonzero $a_1, a_2$. -/
theorem transseries_params_fin_two {F : Type*} [Field F] [CharZero F] {a₁ a₂ : F}
    (h12 : a₁ ≠ a₂) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    let a : Fin 2 → F := ![a₁, a₂]
    transseriesAlpha a 0 = 2 * a₁ ∧
      transseriesBeta a 0 = a₂ / (2 * a₁) + a₁ / (2 * (a₁ - a₂)) ∧
      transseriesAlpha a 1 = 2 * a₂ ∧
      transseriesBeta a 1 = a₁ / (2 * a₂) + a₂ / (2 * (a₂ - a₁)) := by
  have haux : ∀ {x y : F}, x ≠ 0 → x ≠ y → (2 * x)⁻¹ * y + 2⁻¹ * (x / (x - y)) =
      y / (2 * x) + x / (2 * (x - y)) := fun {x y} hx hxy ↦ by
    have hs : x - y ≠ 0 := sub_ne_zero.mpr hxy; field_simp [hx, hs, (two_ne_zero : (2 : F) ≠ 0)]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rw [transseriesBeta_def, show (univ.erase (0 : Fin 2)) = {1} by decide,
      sum_singleton, prod_singleton]; exact haux ha₁ h12
  · rw [transseriesBeta_def, show (univ.erase (1 : Fin 2)) = {0} by decide,
      sum_singleton, prod_singleton]; exact haux ha₂ h12.symm

/-- Specialization of the second-order transseries parameters to $\{a_1, a_2\} = \{1, 2\}$, giving
$(\alpha_1, \beta_1) = (2, 1 / 2)$ and $(\alpha_2, \beta_2) = (4, 5 / 4)$. -/
theorem transseries_intermediate_model :
    let a : Fin 2 → ℚ := ![1, 2]
    (transseriesAlpha a 0, transseriesBeta a 0) = (2, 1 / 2) ∧
      (transseriesAlpha a 1, transseriesBeta a 1) = (4, 5 / 4) := by
  obtain ⟨hα0, hβ0, hα1, hβ1⟩ :=
    transseries_params_fin_two (a₁ := (1 : ℚ)) (a₂ := 2) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hα0 hβ0 hα1 hβ1 ⊢; rw [hα0, hβ0, hα1, hβ1]; norm_num

/-- Symbolic low-order perturbative expansion for the third-order case $m = 3$:
$\gamma_{\mathrm{formal}}(x) = x + (a_1 + a_2 + a_3)x^2 +
(4(a_1^2 + a_2^2 + a_3^2) + 5(a_1 a_2 + a_1 a_3 + a_2 a_3))x^3 +
(27(a_1^3 + a_2^3 + a_3^3) + 40(a_1^2 a_2 + a_1^2 a_3 + a_2^2 a_1 + a_2^2 a_3 + a_3^2 a_1 +
a_3^2 a_2) + 54 a_1 a_2 a_3)x^4 + \dots$ -/
theorem coeff_anomalousDimODE_fin_three {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) :
    let γ := anomalousDimODE (![a₁, a₂, a₃] : Fin 3 → R)
    coeff 0 γ = 0 ∧ coeff 1 γ = 1 ∧ coeff 2 γ = a₁ + a₂ + a₃ ∧
      coeff 3 γ = 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) + 5 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) ∧
      coeff 4 γ = 27 * (a₁ ^ 3 + a₂ ^ 3 + a₃ ^ 3) +
        40 * (a₁ ^ 2 * a₂ + a₁ ^ 2 * a₃ + a₂ ^ 2 * a₁ + a₂ ^ 2 * a₃ +
          a₃ ^ 2 * a₁ + a₃ ^ 2 * a₂) + 54 * a₁ * a₂ * a₃ := by
  let a : Fin 3 → R := ![a₁, a₂, a₃]
  simp only [coeff_anomalousDimODE, anomalousDimCoeff_zero, anomalousDimCoeff_one, true_and]
  have hf1 : ({i : Fin 3 | i.succ ≤ (1 : Fin 4)} : Finset (Fin 3)) = {0} := by decide
  have hf2 : ({i : Fin 3 | i.succ ≤ (2 : Fin 4)} : Finset (Fin 3)) = {0, 1} := by decide
  have hf3 : ({i : Fin 3 | i.succ ≤ Fin.last 3} : Finset (Fin 3)) = univ := by decide
  have ha2 : anomalousDimCoeff a 2 = a₁ + a₂ + a₃ := by
    rw [anomalousDimCoeff_two, Fin.sum_univ_three]; dsimp [a]
  have hg2_1 : gammaStageCoeff a 1 2 = a₁ := by rw [gammaStageCoeff_two, hf1, sum_singleton]; rfl
  have hg2_2 : gammaStageCoeff a 2 2 = a₁ + a₂ := by
    rw [gammaStageCoeff_two, hf2, sum_insert (by decide), sum_singleton]; rfl
  have hg2_3 : gammaStageCoeff a (Fin.last 3) 2 = a₁ + a₂ + a₃ :=
    (anomalousDimCoeff_eq_gammaStageCoeff a 2).symm.trans ha2
  have hL3_0 : outerLabelCoeff a 0 3 = a₁ * ((a₁ + a₂ + a₃) + 3 * a₁) := by
    rw [outerLabelCoeff_three, ha2]; exact congrArg (fun x ↦ a₁ * (_ + 3 * x)) hg2_1
  have hL3_1 : outerLabelCoeff a 1 3 = a₂ * ((a₁ + a₂ + a₃) + 3 * (a₁ + a₂)) := by
    rw [outerLabelCoeff_three, ha2]; exact congrArg (fun x ↦ a₂ * (_ + 3 * x)) hg2_2
  have hL3_2 : outerLabelCoeff a 2 3 = a₃ * ((a₁ + a₂ + a₃) + 3 * (a₁ + a₂ + a₃)) := by
    rw [outerLabelCoeff_three, ha2]; exact congrArg (fun x ↦ a₃ * (_ + 3 * x)) hg2_3
  have ha3 : anomalousDimCoeff a 3 =
      4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) + 5 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) := by
    rw [anomalousDimCoeff_eq_gammaStageCoeff, gammaStageCoeff_add_two (n := 1), hf3,
      Fin.sum_univ_three, hL3_0, hL3_1, hL3_2]; ring
  have ha4 : anomalousDimCoeff a 4 = 27 * (a₁ ^ 3 + a₂ ^ 3 + a₃ ^ 3) +
      40 * (a₁ ^ 2 * a₂ + a₁ ^ 2 * a₃ + a₂ ^ 2 * a₁ + a₂ ^ 2 * a₃ +
        a₃ ^ 2 * a₁ + a₃ ^ 2 * a₂) + 54 * a₁ * a₂ * a₃ := by
    have hg3_1 : gammaStageCoeff a 1 3 = outerLabelCoeff a 0 3 := by
      rw [gammaStageCoeff_add_two (n := 1), hf1, sum_singleton]
    have hg3_2 : gammaStageCoeff a 2 3 = outerLabelCoeff a 0 3 + outerLabelCoeff a 1 3 := by
      rw [gammaStageCoeff_add_two (n := 1), hf2, sum_insert (by decide), sum_singleton]
    rw [anomalousDimCoeff_eq_gammaStageCoeff, gammaStageCoeff_add_two (n := 2), hf3,
      Fin.sum_univ_three, outerLabelCoeff_four, outerLabelCoeff_four, outerLabelCoeff_four,
      show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
      show (2 : Fin 3).succ = Fin.last 3 from rfl, hg2_1, hg2_2, hg2_3, hg3_1, hg3_2,
      (anomalousDimCoeff_eq_gammaStageCoeff a 3).symm, hL3_0, hL3_1, ha3, ha2]
    dsimp [a]; ring
  exact ⟨ha2, ha3, ha4⟩

/-- Third-order symbolic transseries parameters $(\alpha_q, \beta_q)$ ($q = 1, 2, 3$) for distinct
nonzero $a_1, a_2, a_3$. -/
theorem transseries_params_fin_three {F : Type*} [Field F] [CharZero F] {a₁ a₂ a₃ : F}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    let a : Fin 3 → F := ![a₁, a₂, a₃]
    transseriesAlpha a 0 = 2 * a₁ ∧
      transseriesBeta a 0 =
        (a₂ + a₃) / (2 * a₁) + a₁ ^ 2 / (2 * (a₁ - a₂) * (a₁ - a₃)) ∧
      transseriesAlpha a 1 = 2 * a₂ ∧
      transseriesBeta a 1 =
        (a₁ + a₃) / (2 * a₂) + a₂ ^ 2 / (2 * (a₂ - a₁) * (a₂ - a₃)) ∧
      transseriesAlpha a 2 = 2 * a₃ ∧
      transseriesBeta a 2 =
        (a₁ + a₂) / (2 * a₃) + a₃ ^ 2 / (2 * (a₃ - a₁) * (a₃ - a₂)) := by
  have haux : ∀ {x y z : F}, x ≠ 0 → x ≠ y → x ≠ z →
      (2 * x)⁻¹ * (y + z) + 2⁻¹ * (x / (x - y) * (x / (x - z))) =
        (y + z) / (2 * x) + x ^ 2 / (2 * (x - y) * (x - z)) := fun {x y z} hx hxy hxz ↦ by
    have h1 : x - y ≠ 0 := sub_ne_zero.mpr hxy; have h2 : x - z ≠ 0 := sub_ne_zero.mpr hxz
    field_simp [hx, h1, h2, (two_ne_zero : (2 : F) ≠ 0)]
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩
  · rw [transseriesBeta_def, show (univ.erase (0 : Fin 3)) = {1, 2} by decide,
      sum_insert (by decide), sum_singleton, prod_insert (by decide), prod_singleton]
    exact haux ha₁ h12 h13
  · rw [transseriesBeta_def, show (univ.erase (1 : Fin 3)) = {0, 2} by decide,
      sum_insert (by decide), sum_singleton, prod_insert (by decide), prod_singleton]
    exact haux ha₂ h12.symm h23
  · rw [transseriesBeta_def, show (univ.erase (2 : Fin 3)) = {0, 1} by decide,
      sum_insert (by decide), sum_singleton, prod_insert (by decide), prod_singleton]
    exact haux ha₃ h13.symm h23.symm

/-- Specialization of the third-order transseries parameters to the $\phi^3$ model
$\{a_1, a_2, a_3\} = \{2, 3, 6\}$, giving $(\alpha_1, \beta_1) = (4, 11 / 4)$,
$(\alpha_2, \beta_2) = (6, -1 / 6)$ (so $x^{-\beta_2} = x^{+1/6}$), and
$(\alpha_3, \beta_3) = (12, 23 / 12)$. -/
theorem transseries_phi3_model :
    let a : Fin 3 → ℚ := ![2, 3, 6]
    (transseriesAlpha a 0, transseriesBeta a 0) = (4, 11 / 4) ∧
      (transseriesAlpha a 1, transseriesBeta a 1) = (6, -1 / 6) ∧
      (transseriesAlpha a 2, transseriesBeta a 2) = (12, 23 / 12) := by
  obtain ⟨hα0, hβ0, hα1, hβ1, hα2, hβ2⟩ := transseries_params_fin_three
    (a₁ := (2 : ℚ)) (a₂ := 3) (a₃ := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hα0 hβ0 hα1 hβ1 hα2 hβ2 ⊢; rw [hα0, hβ0, hα1, hβ1, hα2, hβ2]; norm_num

/-- Integer resonance relation of the $\phi^3$ reciprocal parameters
$\{1 / a_1, 1 / a_2, 1 / a_3\} = \{3, 2, 1\} \times \frac{1}{6}$ and reciprocal exponential scales
$\{1 / \alpha_1, 1 / \alpha_2, 1 / \alpha_3\} = \{3, 2, 1\} \times \frac{1}{12}$. -/
theorem phi3_resonance_ratios :
    let a : Fin 3 → ℚ := ![2, 3, 6]
    ((1 / a 0, 1 / a 1, 1 / a 2) = (3 * (1 / 6 : ℚ), 2 * (1 / 6 : ℚ), 1 * (1 / 6 : ℚ))) ∧
      ((1 / transseriesAlpha a 0, 1 / transseriesAlpha a 1, 1 / transseriesAlpha a 2) =
        (3 * (1 / 12 : ℚ), 2 * (1 / 12 : ℚ), 1 * (1 / 12 : ℚ))) := by
  dsimp [transseriesAlpha]; norm_num

end ConcreteModels

end Papers.arxiv_2408_15883
