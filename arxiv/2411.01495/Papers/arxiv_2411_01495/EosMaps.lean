module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, "Interval maps mimicking circle
   rotations", arXiv:2411.01495, https://arxiv.org/abs/2411.01495. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2411_01495.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2411_01495.RemarkKernels

/-!
# EOS Maps, Conjugacies, Negative Schwarzian, and Section 5 Symmetries

This module formalizes Section 4 (`seceos`) and the exact algebraic symmetry and Farey neighbor
identities of Section 5 (`secbif`) of Bielawski, Chotibut, Falniowski, Misiurewicz, and Piliouras,
*Interval maps mimicking circle rotations* (`arXiv:2411.01495`).

## Main declarations

- `Papers.arxiv_2411_01495.eosKernel`, `Papers.arxiv_2411_01495.eosMap`: the logistic kernel
  $g(x) = (e^{-ax} + 1)^{-1}$ and EOS interval map $F(x) = x + b - (e^{-ax} + 1)^{-1}$.
- `Papers.arxiv_2411_01495.predatorPreyMap`, `Papers.arxiv_2411_01495.predatorPreyMap_semiconj`:
  linear rescaling conjugacy with the two-predator-one-prey population model.
- `Papers.arxiv_2411_01495.mwuMap`, `Papers.arxiv_2411_01495.mwuMap_mapsTo_Icc`,
  `Papers.arxiv_2411_01495.logitCoord`, `Papers.arxiv_2411_01495.logitCoord_mwuMap`,
  `Papers.arxiv_2411_01495.mwuMap_eosKernel`: multiplicative weights update map $f_{MW}$,
  $[0, 1]$-invariance, and logit conjugacy with $F$.
- `Papers.arxiv_2411_01495.eosMap_sub_idealPiecewiseRotation_of_ne_zero`,
  `Papers.arxiv_2411_01495.abs_eosMap_sub_idealPiecewiseRotation_le`: exact difference and
  exponential decay estimate $|F(x) - G(x)| \le e^{-a\delta}$ for $|x| \ge \delta$.
- `Papers.arxiv_2411_01495.hasNegSchwarzianOn_eosMap`: negative Schwarzian derivative of EOS maps
  for all $a > 4$.
- `Papers.arxiv_2411_01495.eosCritRoot`, `Papers.arxiv_2411_01495.eosCritPlus`,
  `Papers.arxiv_2411_01495.eosCritMinus`,
  `Papers.arxiv_2411_01495.deriv_eosMap_eq_zero_iff`: critical points $y_- < 0 < y_+$ of EOS
  maps, characterization $F'(x) = 0 \iff x = y_- \lor x = y_+$, and bounds.
- `Papers.arxiv_2411_01495.exists_eosMap_isRotationMimickingMap`: for every coprime $0 < k < n$,
  EOS maps with $b = k/n$ belong to $\mathfrak{F}$ for all sufficiently large $a$.
- `Papers.arxiv_2411_01495.eosMap_neg_conj`, `Papers.arxiv_2411_01495.eosMap_add_neg`,
  `Papers.arxiv_2411_01495.piecewiseLinearizedEosMap`,
  `Papers.arxiv_2411_01495.piecewiseLinearizedEosMap_add_neg`,
  `Papers.arxiv_2411_01495.farey_neighbor_det_and_coprime`: Section 5 reflection symmetries,
  piecewise-linearized map $\widetilde{F}$ (with $\widetilde{F}(x) + \widetilde{F}(-x) = 2b - 1$),
  and Farey neighbor determinant/coprimality identities.

## Source correspondence

- `rotation-arXiv.tex`, Sections `seceos` and `secbif`:
  - Equation `(e2)` and conjugacies with $f_{PP}$, $f_{MW}$ (`(e2f)`):
    `Papers.arxiv_2411_01495.eosMap`, `Papers.arxiv_2411_01495.predatorPreyMap_semiconj`,
    `Papers.arxiv_2411_01495.mwuMap_mapsTo_Icc`,
    `Papers.arxiv_2411_01495.logitCoord_mwuMap`, `Papers.arxiv_2411_01495.mwuMap_eosKernel`
  - Equations `(e5)`, `(e6)`:
    `Papers.arxiv_2411_01495.eosMap_sub_idealPiecewiseRotation_of_ne_zero`,
    `Papers.arxiv_2411_01495.abs_eosMap_sub_idealPiecewiseRotation_le`
  - Equations `(e4)`, `(e7)` and negative Schwarzian:
    `Papers.arxiv_2411_01495.eosCritPlus_bounds`,
    `Papers.arxiv_2411_01495.deriv_eosMap_eq_zero_iff`,
    `Papers.arxiv_2411_01495.eosMap_critPlus_bounds`,
    `Papers.arxiv_2411_01495.hasNegSchwarzianOn_eosMap`,
    `Papers.arxiv_2411_01495.exists_eosMap_isRotationMimickingMap`
  - Remark 4.1 (`arctanKernel` and `erfKernel` families) lives in
    `Papers.arxiv_2411_01495.RemarkKernels`.
  - Section `secbif` identities: `Papers.arxiv_2411_01495.eosMap_neg_conj`,
    `Papers.arxiv_2411_01495.eosMap_add_neg`,
    `Papers.arxiv_2411_01495.piecewiseLinearizedEosMap`,
    `Papers.arxiv_2411_01495.piecewiseLinearizedEosMap_add_neg`,
    `Papers.arxiv_2411_01495.farey_neighbor_det_and_coprime`

## Formalization notes

None.
-/

public section

open Filter Topology Set Dynamics

namespace Papers.arxiv_2411_01495

/-! ### 1. EOS maps and domain conjugacies -/

/-- The logistic kernel $g(x) = (e^{-ax} + 1)^{-1}$ of an EOS map. -/
@[expose] noncomputable def eosKernel (a x : ℝ) : ℝ :=
  (Real.exp (-a * x) + 1)⁻¹

/-- Defining formula for `eosKernel`. -/
theorem eosKernel_def (a : ℝ) :
    eosKernel a = fun x ↦ (Real.exp (-a * x) + 1)⁻¹ := rfl

/-- Pointwise evaluation of `eosKernel`. -/
@[simp]
theorem eosKernel_apply (a x : ℝ) :
    eosKernel a x = (Real.exp (-a * x) + 1)⁻¹ := rfl

/-- The EOS map $F(x) = x + b - (e^{-ax} + 1)^{-1}$ (`\eqref{e2}`). -/
@[expose] noncomputable def eosMap (a b x : ℝ) : ℝ :=
  intervalMap b (eosKernel a) x

/-- Defining formula for `eosMap`. -/
theorem eosMap_def (a b : ℝ) :
    eosMap a b = intervalMap b (eosKernel a) := rfl

/-- Pointwise evaluation of `eosMap`. -/
@[simp]
theorem eosMap_apply (a b x : ℝ) :
    eosMap a b x = x + b - (Real.exp (-a * x) + 1)⁻¹ := rfl

/-- Positivity and strict upper bound $0 < g(x) < 1$ for `eosKernel`. -/
theorem eosKernel_mem_Ioo (a x : ℝ) : eosKernel a x ∈ Set.Ioo 0 1 := by
  have hexp : 0 < Real.exp (-a * x) := Real.exp_pos (-a * x)
  rw [eosKernel_apply, Set.mem_Ioo]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- One-dimensional two-predator-one-prey map $f_{PP}(x) = x + B - \frac{k}{1 + e^x}$. -/
@[expose] noncomputable def predatorPreyMap (B k x : ℝ) : ℝ :=
  x + B - k / (1 + Real.exp x)

/-- Defining formula for `predatorPreyMap`. -/
theorem predatorPreyMap_def (B k : ℝ) :
    predatorPreyMap B k = fun x ↦ x + B - k / (1 + Real.exp x) := rfl

/-- Pointwise evaluation of `predatorPreyMap`. -/
@[simp]
theorem predatorPreyMap_apply (B k x : ℝ) :
    predatorPreyMap B k x = x + B - k / (1 + Real.exp x) := rfl

/-- Linear rescaling conjugacy $f_{PP}(kz) = k F(z)$ with $a = -k$ and $b = B/k$. -/
theorem predatorPreyMap_semiconj {B k z : ℝ} (hk : k ≠ 0) :
    predatorPreyMap B k (k * z) = k * eosMap (-k) (B / k) z := by
  have hden : 1 + Real.exp (k * z) ≠ 0 := by positivity
  simp only [predatorPreyMap_apply, eosMap_apply, neg_neg]
  field_simp
  ring

/-- Multiplicative weights update map $f_{MW}(y) = \frac{y}{y + (1 - y) \exp(a(y - b))}$
(`\eqref{e2f}`). -/
@[expose] noncomputable def mwuMap (a b y : ℝ) : ℝ :=
  y / (y + (1 - y) * Real.exp (a * (y - b)))

/-- Defining formula for `mwuMap`. -/
theorem mwuMap_def (a b : ℝ) :
    mwuMap a b = fun y ↦ y / (y + (1 - y) * Real.exp (a * (y - b))) := rfl

/-- Pointwise evaluation of `mwuMap`. -/
@[simp]
theorem mwuMap_apply (a b y : ℝ) :
    mwuMap a b y = y / (y + (1 - y) * Real.exp (a * (y - b))) := rfl

/-- Logit coordinate transformation $x = \frac{1}{a} \log \frac{y}{1 - y}$ on $(0, 1)$. -/
@[expose] noncomputable def logitCoord (a y : ℝ) : ℝ :=
  (1 / a) * Real.log (y / (1 - y))

/-- Defining formula for `logitCoord`. -/
theorem logitCoord_def (a : ℝ) :
    logitCoord a = fun y ↦ (1 / a) * Real.log (y / (1 - y)) := rfl

/-- Pointwise evaluation of `logitCoord`. -/
@[simp]
theorem logitCoord_apply (a y : ℝ) :
    logitCoord a y = (1 / a) * Real.log (y / (1 - y)) := rfl

/-- Right-inverse identity $g\bigl(\frac{1}{a}\log\frac{y}{1-y}\bigr) = y$ for $a > 0$ and
$y \in (0, 1)$. -/
theorem eosKernel_logitCoord {a y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioo 0 1) :
    eosKernel a (logitCoord a y) = y := by
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hratio : 0 < y / (1 - y) := div_pos hy0 hy1
  have harg : -a * logitCoord a y = -Real.log (y / (1 - y)) := by
    rw [logitCoord_apply]; field_simp
  rw [eosKernel_apply, harg, Real.exp_neg, Real.exp_log hratio, inv_div]
  field_simp; ring

/-- Left-inverse identity $\frac{1}{a}\log\frac{g(x)}{1 - g(x)} = x$ for $a > 0$ and
$x \in \mathbb{R}$. -/
theorem logitCoord_eosKernel {a x : ℝ} (ha : 0 < a) :
    logitCoord a (eosKernel a x) = x := by
  set t := Real.exp (-a * x)
  have ht : 0 < t := Real.exp_pos (-a * x)
  have h1 : eosKernel a x = (t + 1)⁻¹ := rfl
  have h2 : 1 - eosKernel a x = t / (t + 1) := by rw [h1]; field_simp; ring
  have hratio : eosKernel a x / (1 - eosKernel a x) = Real.exp (a * x) := by
    calc eosKernel a x / (1 - eosKernel a x) = (t + 1)⁻¹ / (1 - (t + 1)⁻¹) := by rw [h1]
      _ = Real.exp (a * x) := by
        have ht1 : t + 1 ≠ 0 := by linarith
        have h1' : (t + 1)⁻¹ / (1 - (t + 1)⁻¹) = t⁻¹ := by
          have hsub : 1 - (t + 1)⁻¹ = t / (t + 1) := by field_simp; ring
          rw [hsub, div_div_eq_mul_div, inv_mul_cancel₀ ht1, one_div]
        rw [h1']; dsimp [t]; rw [← Real.exp_neg]; congr 1; ring
  rw [logitCoord_apply, hratio, Real.log_exp]
  field_simp

/-- Invariance of $(0, 1)$ under the multiplicative weights update map $f_{MW}$. -/
theorem mwuMap_mem_Ioo {a y : ℝ} (b : ℝ) (hy : y ∈ Set.Ioo 0 1) :
    mwuMap a b y ∈ Set.Ioo 0 1 := by
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hexp : 0 < Real.exp (a * (y - b)) := Real.exp_pos _
  have hden : y < y + (1 - y) * Real.exp (a * (y - b)) := by nlinarith
  rw [mwuMap_apply, Set.mem_Ioo]
  exact ⟨div_pos hy0 (by linarith), (div_lt_one (by linarith)).mpr hden⟩

/-- Forward invariance of $[0, 1]$ under the multiplicative weights update map $f_{MW}$. -/
theorem mwuMap_mapsTo_Icc (a b : ℝ) :
    Set.MapsTo (mwuMap a b) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [mwuMap_apply]
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · simp [mwuMap_apply]
    · exact Ioo_subset_Icc_self (mwuMap_mem_Ioo b ⟨hy0, hy1⟩)

/-- Logit conjugacy
$F\bigl(\frac{1}{a}\log\frac{y}{1-y}\bigr) = \frac{1}{a}\log\frac{f_{MW}(y)}{1-f_{MW}(y)}$
on $(0, 1)$ (`\eqref{e2f}`). -/
theorem logitCoord_mwuMap {a y : ℝ} (b : ℝ) (ha : 0 < a) (hy : y ∈ Set.Ioo 0 1) :
    logitCoord a (mwuMap a b y) = eosMap a b (logitCoord a y) := by
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  set E := Real.exp (a * (y - b))
  have hE : 0 < E := Real.exp_pos _
  set D := y + (1 - y) * E
  have hD : 0 < D := by nlinarith
  have hratio : mwuMap a b y / (1 - mwuMap a b y) = (y / (1 - y)) * Real.exp (-a * (y - b)) := by
    rw [mwuMap_apply]
    change (y / D) / (1 - y / D) = (y / (1 - y)) * Real.exp (-a * (y - b))
    have hD_sub : 1 - y / D = (1 - y) * E / D := by field_simp; dsimp [D]; ring
    rw [hD_sub, div_div_div_cancel_right₀ hD.ne', div_mul_eq_div_div, div_eq_mul_inv,
      ← Real.exp_neg]
    congr 2; ring
  rw [logitCoord_apply, hratio, Real.log_mul (div_pos hy0 hy1).ne' (Real.exp_ne_zero _),
    Real.log_exp, eosMap_apply, ← eosKernel_apply, eosKernel_logitCoord ha hy, logitCoord_apply]
  field_simp; ring

/-- Semiconjugacy $f_{MW}(g(x)) = g(F(x))$ for all $a, b, x \in \mathbb{R}$. -/
theorem mwuMap_eosKernel (a b x : ℝ) :
    mwuMap a b (eosKernel a x) = eosKernel a (eosMap a b x) := by
  set t := Real.exp (-a * x)
  have ht : 0 < t := Real.exp_pos _
  set y := (t + 1)⁻¹
  have hy_eq : eosKernel a x = y := rfl
  have h1y : 1 - y = t / (t + 1) := by dsimp [y]; field_simp; ring
  set E := Real.exp (a * (y - b))
  have hE : 0 < E := Real.exp_pos _
  have htE : t * E = Real.exp (-a * eosMap a b x) := by
    dsimp [t, E, y]
    rw [← Real.exp_add]
    congr 1; ring
  have hrew : Real.exp (-a * eosMap a b x) = t * E := htE.symm
  rw [hy_eq, mwuMap_apply, h1y, eosKernel_apply, hrew]
  dsimp [y]
  have ht1 : t + 1 ≠ 0 := by positivity
  have hsum : (t + 1)⁻¹ + t / (t + 1) * E = (t * E + 1) / (t + 1) := by field_simp; ring
  rw [hsum, div_div_eq_mul_div, inv_mul_cancel₀ ht1, one_div]

/-! ### 2. Odd-half symmetry and comparison with the piecewise rotation $G$ -/

/-- Odd-half symmetry $g(-x) + g(x) = 1$ for the logistic kernel (`\eqref{seceos}`). -/
theorem eosKernel_neg_add_self (a x : ℝ) :
    eosKernel a (-x) + eosKernel a x = 1 := by
  set t := Real.exp (-a * x)
  have ht : 0 < t := Real.exp_pos _
  have hneg : Real.exp (-a * (-x)) = t⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  rw [eosKernel_apply, eosKernel_apply, hneg]
  change (t⁻¹ + 1)⁻¹ + (t + 1)⁻¹ = 1
  field_simp; ring

/-- Exact difference $F(x) - G(x) = \frac{\mathrm{sgn}(x)}{e^{a|x|} + 1}$ for $x \ne 0$
(`\eqref{e5}`). -/
theorem eosMap_sub_idealPiecewiseRotation_of_ne_zero {x : ℝ} (a b : ℝ) (hx : x ≠ 0) :
    eosMap a b x - idealPiecewiseRotation b x = Real.sign x / (Real.exp (a * |x|) + 1) := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [idealPiecewiseRotation_of_neg hx_neg, eosMap_apply, Real.sign_of_neg hx_neg,
      abs_of_neg hx_neg, show -a * x = a * (-x) by ring]
    ring
  · rw [idealPiecewiseRotation_of_nonneg hx_pos.le, eosMap_apply, Real.sign_of_pos hx_pos,
      abs_of_pos hx_pos]
    set t := Real.exp (a * x)
    have ht : 0 < t := Real.exp_pos _
    have hneg : Real.exp (-a * x) = t⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [hneg]
    change x + b - (t⁻¹ + 1)⁻¹ - (x + b - 1) = 1 / (t + 1)
    field_simp; ring

/-- Exponential proximity bound $|F(x) - G(x)| \le e^{-a\delta}$ for $|x| \ge \delta > 0$
(`\eqref{e6}`). -/
theorem abs_eosMap_sub_idealPiecewiseRotation_le {a δ x : ℝ} (b : ℝ) (ha : 0 < a) (hδ : 0 < δ)
    (hx : δ ≤ |x|) :
    |eosMap a b x - idealPiecewiseRotation b x| ≤ Real.exp (-a * δ) := by
  have hx_ne : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ hx)
  rw [eosMap_sub_idealPiecewiseRotation_of_ne_zero a b hx_ne, abs_div]
  have habs_sign : |Real.sign x| = 1 := by
    rcases lt_or_gt_of_ne hx_ne with hn | hp
    · rw [Real.sign_of_neg hn, abs_neg, abs_one]
    · rw [Real.sign_of_pos hp, abs_one]
  have hden_pos : 0 < Real.exp (a * |x|) + 1 := by positivity
  rw [habs_sign, abs_of_pos hden_pos, show -a * δ = -(a * δ) by ring, Real.exp_neg, one_div]
  refine inv_anti₀ (Real.exp_pos _) ?_
  have hexp_le : Real.exp (a * δ) ≤ Real.exp (a * |x|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha.le)
  linarith

/-! ### 3. Derivatives, negative Schwarzian, and critical points -/

/-- Smoothness $C^m$ of `eosKernel a` on $\mathbb{R}$ for every $m : \mathbb{N}^\infty_\omega$. -/
theorem contDiff_eosKernel (a : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (eosKernel a) := by
  rw [eosKernel_def]
  refine (ContDiff.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) contDiff_const).inv
    fun x ↦ ?_
  dsimp; linarith [Real.exp_pos (-a * x)]

/-- Smoothness $C^m$ of `eosMap a b` on $\mathbb{R}$. -/
theorem contDiff_eosMap (a b : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (eosMap a b) := by
  rw [eosMap_def, intervalMap_def]
  exact (contDiff_id.add contDiff_const).sub (contDiff_eosKernel a m)

private theorem hasDerivAt_eosKernel (a x : ℝ) :
    HasDerivAt (eosKernel a) (a * Real.exp (-a * x) / (Real.exp (-a * x) + 1) ^ 2) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) x := by
    simpa using (hasDerivAt_id x).const_mul (-a)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u) + 1) (Real.exp (-a * x) * (-a)) x :=
    (Real.hasDerivAt_exp (-a * x) |>.comp x hlin).add_const 1
  have hden : Real.exp (-a * x) + 1 ≠ 0 := by positivity
  have hinv : HasDerivAt (fun u : ℝ ↦ (Real.exp (-a * u) + 1)⁻¹)
      (-(Real.exp (-a * x) * (-a)) / (Real.exp (-a * x) + 1) ^ 2) x :=
    hexp.inv hden
  have heq : -(Real.exp (-a * x) * (-a)) / (Real.exp (-a * x) + 1) ^ 2 =
      a * Real.exp (-a * x) / (Real.exp (-a * x) + 1) ^ 2 := by ring
  exact heq ▸ hinv

/-- First derivative $g'(x) = \frac{a e^{-ax}}{(e^{-ax} + 1)^2}$ of `eosKernel`. -/
theorem deriv_eosKernel (a x : ℝ) :
    deriv (eosKernel a) x = a * Real.exp (-a * x) / (Real.exp (-a * x) + 1) ^ 2 :=
  (hasDerivAt_eosKernel a x).deriv

/-- First derivative $F'(x) = 1 - \frac{a e^{-ax}}{(e^{-ax} + 1)^2}$ of `eosMap`. -/
theorem deriv_eosMap (a b x : ℝ) :
    deriv (eosMap a b) x = 1 - a * Real.exp (-a * x) / (Real.exp (-a * x) + 1) ^ 2 := by
  have hd : HasDerivAt (fun u ↦ u + b - eosKernel a u)
      (1 - a * Real.exp (-a * x) / (Real.exp (-a * x) + 1) ^ 2) x :=
    ((hasDerivAt_id x).add_const b).sub (hasDerivAt_eosKernel a x)
  exact hd.deriv

private theorem hasDerivAt_deriv_eosMap (a b x : ℝ) :
    HasDerivAt (deriv (eosMap a b))
      (a ^ 2 * Real.exp (-a * x) * (1 - Real.exp (-a * x)) / (Real.exp (-a * x) + 1) ^ 3) x := by
  rw [show deriv (eosMap a b) =
      fun u : ℝ ↦ 1 - a * Real.exp (-a * u) / (Real.exp (-a * u) + 1) ^ 2 from
    funext (deriv_eosMap a b)]
  have hlin : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) x := by
    simpa using (hasDerivAt_id x).const_mul (-a)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u)) (Real.exp (-a * x) * (-a)) x :=
    (Real.hasDerivAt_exp (-a * x)).comp x hlin
  have hden_ne : (Real.exp (-a * x) + 1) ^ 2 ≠ 0 := by positivity
  have hsub := (hasDerivAt_const x (1 : ℝ)).sub
    ((hexp.const_mul a).div ((hexp.add_const 1).pow 2) hden_ne)
  have heq : 0 - (a * (Real.exp (-a * x) * (-a)) * (Real.exp (-a * x) + 1) ^ 2 -
      a * Real.exp (-a * x) * (↑(2 : ℕ) * (Real.exp (-a * x) + 1) ^ 1 *
        (Real.exp (-a * x) * (-a)))) / ((Real.exp (-a * x) + 1) ^ 2) ^ 2 =
      a ^ 2 * Real.exp (-a * x) * (1 - Real.exp (-a * x)) / (Real.exp (-a * x) + 1) ^ 3 := by
    set t := Real.exp (-a * x)
    have ht1 : t + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring
  exact heq ▸ hsub

/-- Second derivative $F''(x) = \frac{a^2 e^{-ax}(1 - e^{-ax})}{(e^{-ax} + 1)^3}$ of `eosMap`. -/
theorem iteratedDeriv_two_eosMap (a b x : ℝ) :
    iteratedDeriv 2 (eosMap a b) x =
      a ^ 2 * Real.exp (-a * x) * (1 - Real.exp (-a * x)) / (Real.exp (-a * x) + 1) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_eosMap a b x).deriv

/-- Third derivative $F'''(x) = \frac{a^3 e^{-ax}(4 e^{-ax} - e^{-2ax} - 1)}{(e^{-ax} + 1)^4}$ of
`eosMap`. -/
theorem iteratedDeriv_three_eosMap (a b x : ℝ) :
    iteratedDeriv 3 (eosMap a b) x =
      a ^ 3 * Real.exp (-a * x) * (4 * Real.exp (-a * x) - Real.exp (-a * x) ^ 2 - 1) /
        (Real.exp (-a * x) + 1) ^ 4 := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 (eosMap a b) = fun u : ℝ ↦
      a ^ 2 * Real.exp (-a * u) * (1 - Real.exp (-a * u)) / (Real.exp (-a * u) + 1) ^ 3 from
    funext (iteratedDeriv_two_eosMap a b)]
  have hlin : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) x := by
    simpa using (hasDerivAt_id x).const_mul (-a)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u)) (Real.exp (-a * x) * (-a)) x :=
    (Real.hasDerivAt_exp (-a * x)).comp x hlin
  have hnum := (hexp.const_mul (a ^ 2)).mul ((hasDerivAt_const x (1 : ℝ)).sub hexp)
  have hden_ne : (Real.exp (-a * x) + 1) ^ 3 ≠ 0 := by positivity
  have hq := hnum.div ((hexp.add_const 1).pow 3) hden_ne
  have heq : ((a ^ 2 * (Real.exp (-a * x) * (-a)) * (1 - Real.exp (-a * x)) +
      a ^ 2 * Real.exp (-a * x) * (0 - Real.exp (-a * x) * (-a))) * (Real.exp (-a * x) + 1) ^ 3 -
      a ^ 2 * Real.exp (-a * x) * (1 - Real.exp (-a * x)) *
        (↑(3 : ℕ) * (Real.exp (-a * x) + 1) ^ 2 * (Real.exp (-a * x) * (-a)))) /
      ((Real.exp (-a * x) + 1) ^ 3) ^ 2 =
      a ^ 3 * Real.exp (-a * x) * (4 * Real.exp (-a * x) - Real.exp (-a * x) ^ 2 - 1) /
        (Real.exp (-a * x) + 1) ^ 4 := by
    set t := Real.exp (-a * x)
    have ht1 : t + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring
  exact heq ▸ hq.deriv

/-- Negative Schwarzian derivative of EOS maps on $\mathbb{R}$ for all $a > 4$. -/
theorem hasNegSchwarzianOn_eosMap {a : ℝ} (b : ℝ) (ha : 4 < a) :
    HasNegSchwarzianOn (eosMap a b) Set.univ := by
  rw [hasNegSchwarzianOn_iff]
  refine ⟨fun x _ ↦ (contDiff_eosMap a b 3).contDiffAt, fun x _ hderiv ↦ ?_⟩
  rw [schwarzian_eq_common_denom]
  have hden_pos : 0 < 2 * deriv (eosMap a b) x ^ 2 := by positivity
  refine div_neg_of_neg_of_pos ?_ hden_pos
  rw [deriv_eosMap, iteratedDeriv_two_eosMap, iteratedDeriv_three_eosMap]
  set t := Real.exp (-a * x)
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t + 1 ≠ 0 := by positivity
  have hid :
      2 * (a ^ 3 * t * (4 * t - t ^ 2 - 1) / (t + 1) ^ 4) * (1 - a * t / (t + 1) ^ 2) -
          3 * (a ^ 2 * t * (1 - t) / (t + 1) ^ 3) ^ 2 =
        -(a ^ 3 * t / (t + 1) ^ 4) * (2 * (t - 1) ^ 2 + (a - 4) * t) := by
    field_simp; ring
  rw [hid]
  have h1 : 0 < a ^ 3 * t / (t + 1) ^ 4 := by positivity
  have h2 : 0 < 2 * (t - 1) ^ 2 + (a - 4) * t := by
    have hsq : 0 ≤ 2 * (t - 1) ^ 2 := by positivity
    have hlin : 0 < (a - 4) * t := mul_pos (by linarith) ht
    linarith
  nlinarith

/-- Larger root $t_+ = \frac{a - 2 + \sqrt{a(a - 4)}}{2}$ of $(t + 1)^2 - a t = 0$ for $a > 4$. -/
noncomputable def eosCritRoot (a : ℝ) : ℝ :=
  (a - 2 + Real.sqrt (a * (a - 4))) / 2

/-- Positive critical point $y_+ = \frac{1}{a} \log t_+$ of the EOS map for $a > 4$. -/
noncomputable def eosCritPlus (a : ℝ) : ℝ :=
  (1 / a) * Real.log (eosCritRoot a)

/-- Negative critical point $y_- = -y_+$ of the EOS map for $a > 4$. -/
noncomputable def eosCritMinus (a : ℝ) : ℝ :=
  -eosCritPlus a

/-- Quadratic relation $(t_+ + 1)^2 = a t_+$ and bounds $a - 3 < t_+ < a - 2$ for $a > 4$. -/
theorem eosCritRoot_spec {a : ℝ} (ha : 4 < a) :
    (eosCritRoot a + 1) ^ 2 = a * eosCritRoot a ∧
      a - 3 < eosCritRoot a ∧ eosCritRoot a < a - 2 := by
  have hrad : 0 ≤ a * (a - 4) := by nlinarith
  set s := Real.sqrt (a * (a - 4))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = a * (a - 4) := Real.sq_sqrt hrad
  refine ⟨?_, ?_, ?_⟩
  · dsimp [eosCritRoot]; nlinarith
  · dsimp [eosCritRoot]
    have hlow : a - 4 < s := by nlinarith
    linarith
  · dsimp [eosCritRoot]
    have hhigh : s < a - 2 := by nlinarith
    linarith

/-- Critical point estimate `\eqref{e4}`: $\frac{1}{a}\log(a - 3) < y_+ < \frac{1}{a}\log(a - 2)$
for $a > 4$. -/
theorem eosCritPlus_bounds {a : ℝ} (ha : 4 < a) :
    (1 / a) * Real.log (a - 3) < eosCritPlus a ∧
      eosCritPlus a < (1 / a) * Real.log (a - 2) := by
  obtain ⟨_, hlow, hhigh⟩ := eosCritRoot_spec ha
  have ha3 : 0 < a - 3 := by linarith
  have ha_inv : 0 < 1 / a := one_div_pos.mpr (by linarith)
  refine ⟨mul_lt_mul_of_pos_left (Real.log_lt_log ha3 hlow) ha_inv,
    mul_lt_mul_of_pos_left (Real.log_lt_log (lt_trans ha3 hlow) hhigh) ha_inv⟩

/-- Positivity $0 < y_+$ of the EOS critical point for $a > 4$. -/
theorem eosCritPlus_pos {a : ℝ} (ha : 4 < a) : 0 < eosCritPlus a := by
  obtain ⟨_, hlow, _⟩ := eosCritRoot_spec ha
  exact mul_pos (one_div_pos.mpr (by linarith)) (Real.log_pos (by linarith))

/-- Derivative characterization of `eosKernel a` around $y_- < 0 < y_+$ for $a > 4$. -/
theorem deriv_eosKernel_crit_cases {a : ℝ} (ha : 4 < a) :
    deriv (eosKernel a) (eosCritMinus a) = 1 ∧
      deriv (eosKernel a) (eosCritPlus a) = 1 ∧
      (∀ x < eosCritMinus a, 0 < deriv (eosKernel a) x ∧ deriv (eosKernel a) x < 1) ∧
      (∀ x > eosCritPlus a, 0 < deriv (eosKernel a) x ∧ deriv (eosKernel a) x < 1) ∧
      (∀ x ∈ Set.Ioo (eosCritMinus a) (eosCritPlus a), 1 < deriv (eosKernel a) x) := by
  obtain ⟨hquad, hlow, _⟩ := eosCritRoot_spec ha
  set r := eosCritRoot a
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have ha0 : 0 < a := by linarith
  have hexp_plus : Real.exp (-a * eosCritPlus a) = r⁻¹ := by
    have harg : -a * eosCritPlus a = -Real.log r := by
      dsimp [r]; rw [eosCritPlus]; field_simp
    rw [harg, Real.exp_neg, Real.exp_log hr0]
  have hexp_minus : Real.exp (-a * eosCritMinus a) = r := by
    have harg : -a * eosCritMinus a = Real.log r := by
      dsimp [r]; rw [eosCritMinus, eosCritPlus]; field_simp
    rw [harg, Real.exp_log hr0]
  have hd_minus : deriv (eosKernel a) (eosCritMinus a) = 1 := by
    rw [deriv_eosKernel, hexp_minus, hquad]; field_simp
  have hd_plus : deriv (eosKernel a) (eosCritPlus a) = 1 := by
    rw [deriv_eosKernel, hexp_plus,
      show (r⁻¹ + 1) ^ 2 = (r + 1) ^ 2 / r ^ 2 by field_simp; ring, hquad]
    field_simp
  have hfactor : ∀ t : ℝ, a * t - (t + 1) ^ 2 = (r - t) * (t - r⁻¹) := by
    intro t
    have hsum : r + r⁻¹ = a - 2 := by
      have : r * (r + r⁻¹) = r * (a - 2) := by
        calc r * (r + r⁻¹) = r ^ 2 + 1 := by field_simp
          _ = (r + 1) ^ 2 - 2 * r := by ring
          _ = a * r - 2 * r := by rw [hquad]
          _ = r * (a - 2) := by ring
      exact mul_left_cancel₀ hr0.ne' this
    calc a * t - (t + 1) ^ 2 = (a - 2) * t - t ^ 2 - 1 := by ring
      _ = (r + r⁻¹) * t - t ^ 2 - 1 := by rw [hsum]
      _ = (r - t) * (t - r⁻¹) := by
        have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
        linarith
  refine ⟨hd_minus, hd_plus, ?_, ?_, ?_⟩
  · intro x hx
    rw [deriv_eosKernel]
    set t := Real.exp (-a * x)
    have ht : 0 < t := Real.exp_pos _
    have hr_lt_t : r < t := by
      rw [← hexp_minus]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hx (neg_lt_zero.mpr ha0))
    have hrinv_lt_t : r⁻¹ < t := lt_trans (inv_lt_one_of_one_lt₀ hr1) (lt_trans hr1 hr_lt_t)
    have hnum : a * t - (t + 1) ^ 2 < 0 := by
      rw [hfactor]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hr_lt_t) (sub_pos.mpr hrinv_lt_t)
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  · intro x hx
    rw [deriv_eosKernel]
    set t := Real.exp (-a * x)
    have ht : 0 < t := Real.exp_pos _
    have ht_lt_rinv : t < r⁻¹ := by
      rw [← hexp_plus]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hx (neg_lt_zero.mpr ha0))
    have ht_lt_r : t < r := lt_trans ht_lt_rinv (lt_trans (inv_lt_one_of_one_lt₀ hr1) hr1)
    have hnum : a * t - (t + 1) ^ 2 < 0 := by
      rw [hfactor]; exact mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt_r) (sub_neg.mpr ht_lt_rinv)
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  · intro x hx
    rw [deriv_eosKernel]
    set t := Real.exp (-a * x)
    have ht : 0 < t := Real.exp_pos _
    have ht_lt_r : t < r := by
      rw [← hexp_minus]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hx.1 (neg_lt_zero.mpr ha0))
    have hrinv_lt_t : r⁻¹ < t := by
      rw [← hexp_plus]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hx.2 (neg_lt_zero.mpr ha0))
    have hnum : 0 < a * t - (t + 1) ^ 2 := by
      rw [hfactor]; exact mul_pos (sub_pos.mpr ht_lt_r) (sub_pos.mpr hrinv_lt_t)
    exact (one_lt_div (by positivity)).mpr (by linarith)

/-- Characterization of critical points of `eosMap a b` for $a > 4$:
$F'(x) = 0 \iff x = y_- \lor x = y_+$. -/
theorem deriv_eosMap_eq_zero_iff {a : ℝ} (b : ℝ) (ha : 4 < a) (x : ℝ) :
    deriv (eosMap a b) x = 0 ↔ x = eosCritMinus a ∨ x = eosCritPlus a := by
  have hdiff : deriv (eosMap a b) x = 1 - deriv (eosKernel a) x := by
    rw [deriv_eosMap, deriv_eosKernel]
  rw [hdiff, sub_eq_zero, eq_comm]
  obtain ⟨hm, hp, hl, hr, hmid⟩ := deriv_eosKernel_crit_cases ha
  constructor
  · intro hx
    rcases lt_trichotomy x (eosCritMinus a) with hx1 | rfl | hx2
    · exact False.elim ((hl x hx1).2.ne hx)
    · exact Or.inl rfl
    · rcases lt_trichotomy x (eosCritPlus a) with hx3 | rfl | hx4
      · exact False.elim ((hmid x ⟨hx2, hx3⟩).ne' hx)
      · exact Or.inr rfl
      · exact False.elim ((hr x hx4).2.ne hx)
  · rintro (rfl | rfl) <;> assumption

/-- Bounds `\eqref{e7}` on $F(y_+) - G(y_+)$: $\frac{1}{a - 1} < F(y_+) - G(y_+) < \frac{1}{a - 2}$
for $a > 4$. -/
theorem eosMap_critPlus_bounds {a : ℝ} (b : ℝ) (ha : 4 < a) :
    1 / (a - 1) < eosMap a b (eosCritPlus a) - idealPiecewiseRotation b (eosCritPlus a) ∧
      eosMap a b (eosCritPlus a) - idealPiecewiseRotation b (eosCritPlus a) < 1 / (a - 2) := by
  obtain ⟨_, hlow, hhigh⟩ := eosCritRoot_spec ha
  have hyp_pos : 0 < eosCritPlus a := eosCritPlus_pos ha
  have hroot_pos : 0 < eosCritRoot a := by linarith
  have hexp : Real.exp (a * |eosCritPlus a|) = eosCritRoot a := by
    rw [abs_of_pos hyp_pos,
      show a * eosCritPlus a = Real.log (eosCritRoot a) by rw [eosCritPlus]; field_simp,
      Real.exp_log hroot_pos]
  rw [eosMap_sub_idealPiecewiseRotation_of_ne_zero a b hyp_pos.ne', Real.sign_of_pos hyp_pos, hexp]
  exact ⟨one_div_lt_one_div_of_lt (by linarith) (by linarith),
    one_div_lt_one_div_of_lt (by linarith) (by linarith)⟩

/-! ### 4. Membership of EOS maps in $\mathfrak{F}$ -/

private theorem log_sub_two_div_lt {a : ℝ} (ha : 4 < a) :
    (1 / a) * Real.log (a - 2) < 2 / Real.sqrt a := by
  have ha_pos : 0 < a := by linarith
  have ha2_pos : 0 < a - 2 := by linarith
  have hs_pos : 0 < Real.sqrt (a - 2) := Real.sqrt_pos.mpr ha2_pos
  have hlog : Real.log (a - 2) < 2 * Real.sqrt a := by
    have h1 : Real.log (a - 2) = 2 * Real.log (Real.sqrt (a - 2)) := by
      rw [← Real.sq_sqrt ha2_pos.le, Real.log_pow]; norm_num
    have h2 : Real.log (Real.sqrt (a - 2)) ≤ Real.sqrt (a - 2) - 1 :=
      Real.log_le_sub_one_of_pos hs_pos
    have h3 : Real.sqrt (a - 2) ≤ Real.sqrt a := Real.sqrt_le_sqrt (by linarith)
    linarith
  calc (1 / a) * Real.log (a - 2) < (1 / a) * (2 * Real.sqrt a) :=
        mul_lt_mul_of_pos_left hlog (one_div_pos.mpr ha_pos)
    _ = 2 / Real.sqrt a := by
        have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_pos.le
        field_simp; nlinarith

/-- **Section 4 main theorem**: for every rational rotation number $b = k/n$ with $0 < k < n$ and
$\gcd(k, n) = 1$, there exists $a_0 > 4$ such that for every $a \ge a_0$ there exists
$\varepsilon > 0$ for which the EOS map with parameters $(a, b)$ belongs to $\mathfrak{F}$. -/
theorem exists_eosMap_isRotationMimickingMap {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    ∃ a₀ : ℝ, 4 < a₀ ∧ ∀ a ≥ a₀, ∃ ε > 0,
      IsRotationMimickingMap k n (eosKernel a) (eosCritMinus a) (eosCritPlus a) ε := by
  obtain ⟨hn_ge2, hn_pos, hb_ge, h1b_ge⟩ := unit_fraction_rotation_bounds hk hkn
  set b : ℝ := (k : ℝ) / (n : ℝ)
  refine ⟨max 6 (max ((16 * (n : ℝ)) ^ 2) (16 * (n : ℝ) ^ 3)),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun a ha0 ↦ ?_⟩
  have ha6 : 6 ≤ a := le_trans (le_max_left _ _) ha0
  have ha4 : 4 < a := by linarith
  have ha_sq : (16 * (n : ℝ)) ^ 2 ≤ a :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha0
  have ha_cube : 16 * (n : ℝ) ^ 3 ≤ a :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha0
  have hsqrt_ge : 16 * (n : ℝ) ≤ Real.sqrt a := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * (n : ℝ))]
    exact Real.sqrt_le_sqrt ha_sq
  have hyp_pos : 0 < eosCritPlus a := eosCritPlus_pos ha4
  have hyp_lt_8n : eosCritPlus a < 1 / (8 * (n : ℝ)) := by
    have h1 := (eosCritPlus_bounds ha4).2
    have h2 := log_sub_two_div_lt ha4
    have h3 : 2 / Real.sqrt a ≤ 1 / (8 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have he7 := eosMap_critPlus_bounds b ha4
  have h1g_eq : 1 - eosKernel a (eosCritPlus a) =
      eosMap a b (eosCritPlus a) - idealPiecewiseRotation b (eosCritPlus a) := by
    rw [idealPiecewiseRotation_of_nonneg hyp_pos.le, eosMap_apply, eosKernel_apply]; ring
  have hn3 : 8 ≤ (n : ℝ) ^ 3 := by nlinarith
  have h1g_lt_4n : 1 - eosKernel a (eosCritPlus a) < 1 / (4 * (n : ℝ)) := by
    rw [h1g_eq]
    exact lt_trans he7.2 (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))
  have h1g_gt_inv_a : 1 / a < 1 - eosKernel a (eosCritPlus a) := by
    rw [h1g_eq]
    exact lt_trans (one_div_lt_one_div_of_lt (by linarith) (by linarith)) he7.1
  have hM_gt_inv_a : 1 / a < 1 / (2 * (n : ℝ)) -
      (1 - eosKernel a (eosCritPlus a) + eosCritPlus a) := by
    have hsub : 1 / (2 * (n : ℝ)) - (1 / (4 * (n : ℝ)) + 1 / (8 * (n : ℝ))) =
        1 / (8 * (n : ℝ)) := by field_simp; ring
    have h1 : 1 / (8 * (n : ℝ)) <
        1 / (2 * (n : ℝ)) - (1 - eosKernel a (eosCritPlus a) + eosCritPlus a) := by linarith
    exact lt_trans (one_div_lt_one_div_of_lt (by positivity) (by nlinarith)) h1
  have htail : ∀ x < -(1 / (2 * (n : ℝ))), eosKernel a x < (1 / a) / (2 * (n : ℝ)) := by
    intro x hx
    set u := a / (2 * (n : ℝ))
    have hu_pos : 0 < u := by positivity
    have h_ax : u < -a * x := by
      have : 1 / (2 * (n : ℝ)) < -x := by linarith
      calc u = a * (1 / (2 * (n : ℝ))) := by ring
        _ < a * (-x) := mul_lt_mul_of_pos_left this (by linarith)
        _ = -a * x := by ring
    have hexp_sq : u ^ 2 / 2 < Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
    have hkern_lt : eosKernel a x < (Real.exp u)⁻¹ := by
      rw [eosKernel_apply]
      refine inv_strictAnti₀ (Real.exp_pos _) ?_
      have : Real.exp u < Real.exp (-a * x) := Real.exp_lt_exp.mpr h_ax
      linarith
    have hquad_le : (Real.exp u)⁻¹ ≤ (1 / a) / (2 * (n : ℝ)) := by
      have h1 : (Real.exp u)⁻¹ < 2 / u ^ 2 := by
        calc (Real.exp u)⁻¹ < (u ^ 2 / 2)⁻¹ := inv_strictAnti₀ (by positivity) hexp_sq
          _ = 2 / u ^ 2 := by field_simp
      have h2 : 2 / u ^ 2 ≤ (1 / a) / (2 * (n : ℝ)) := by
        calc 2 / u ^ 2 = 8 * (n : ℝ) ^ 2 / a ^ 2 := by dsimp [u]; field_simp; ring
          _ ≤ 1 / (2 * (n : ℝ) * a) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have : 16 * (n : ℝ) ^ 3 * a ≤ a ^ 2 := by nlinarith
              nlinarith
          _ = (1 / a) / (2 * (n : ℝ)) := by field_simp
      linarith
    exact lt_of_lt_of_le hkern_lt hquad_le
  have hsmall_n : ∀ z : ℝ, 1 / (n : ℝ) ≤ z → eosKernel a (-z) < 1 / (n : ℝ) := by
    intro z hz
    have harg : a / (n : ℝ) ≤ -a * (-z) := by
      calc a / (n : ℝ) = a * (1 / (n : ℝ)) := by ring
        _ ≤ a * z := mul_le_mul_of_nonneg_left hz (by linarith)
        _ = -a * (-z) := by ring
    have hexp : 1 + a / (n : ℝ) ≤ Real.exp (-a * (-z)) :=
      le_trans (by linarith [Real.add_one_le_exp (a / (n : ℝ))]) (Real.exp_le_exp.mpr harg)
    have hn_lt : (n : ℝ) < Real.exp (-a * (-z)) + 1 := by
      have hn_lt_div : (n : ℝ) < a / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr (by nlinarith)
      linarith
    calc eosKernel a (-z) = (Real.exp (-a * (-z)) + 1)⁻¹ := rfl
      _ < (n : ℝ)⁻¹ := inv_strictAnti₀ hn_pos hn_lt
      _ = 1 / (n : ℝ) := (one_div _).symm
  have hgb1 : eosKernel a (b - 1) < b := by
    have heq : b - 1 = -(1 - b) := by ring
    rw [heq]
    exact lt_of_lt_of_le (hsmall_n (1 - b) h1b_ge) hb_ge
  have hgb : b < eosKernel a b := by
    have hneg_lt : eosKernel a (-b) < 1 - b := lt_of_lt_of_le (hsmall_n b hb_ge) h1b_ge
    linarith [eosKernel_neg_add_self a b]
  have hdc := deriv_eosKernel_crit_cases ha4
  exact of_symmetric_kernel_bounds hk hkn hcop (eosKernel_mem_Ioo a) (contDiff_eosKernel a 3)
    (hasNegSchwarzianOn_eosMap b ha4) (eosKernel_neg_add_self a) hyp_pos hyp_lt_8n
    hdc.1 hdc.2.1 hdc.2.2.1 hdc.2.2.2.1 hdc.2.2.2.2
    (τ := 1 / a) h1g_gt_inv_a hM_gt_inv_a (one_div_pos.mpr (by linarith)) htail hgb1 hgb

/-! ### 5. Section 5 exact algebraic symmetries, $\widetilde{F}$, and Farey neighbor identities -/

/-- Parameter reflection symmetry $-F_{a, b}(-x) = F_{a, 1 - b}(x)$ (Section 5). -/
theorem eosMap_neg_conj (a b x : ℝ) :
    -eosMap a b (-x) = eosMap a (1 - b) x := by
  simp only [eosMap_apply, ← eosKernel_apply]
  linarith [eosKernel_neg_add_self a x]

/-- Odd-reflection sum identity $F(x) + F(-x) = 2b - 1$ (Section 5). -/
theorem eosMap_add_neg (a b x : ℝ) :
    eosMap a b x + eosMap a b (-x) = 2 * b - 1 := by
  simp only [eosMap_apply, ← eosKernel_apply]
  linarith [eosKernel_neg_add_self a x]

/-- Piecewise-linearized EOS map $\widetilde{F}$, defined as $F$ on $[-1/n, 1/n]$ and $G$
elsewhere (Section 5). -/
@[expose] noncomputable def piecewiseLinearizedEosMap (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)) then eosMap a b x
  else idealPiecewiseRotation b x

/-- Defining formula for `piecewiseLinearizedEosMap`. -/
theorem piecewiseLinearizedEosMap_def (a b : ℝ) (n : ℕ) :
    piecewiseLinearizedEosMap a b n = fun x ↦
      if x ∈ Set.Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)) then eosMap a b x
      else idealPiecewiseRotation b x := rfl

/-- Evaluation of `piecewiseLinearizedEosMap` on $[-1/n, 1/n]$. -/
theorem piecewiseLinearizedEosMap_of_mem {a b x : ℝ} {n : ℕ}
    (hx : x ∈ Set.Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) :
    piecewiseLinearizedEosMap a b n x = eosMap a b x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `piecewiseLinearizedEosMap` outside $[-1/n, 1/n]$. -/
theorem piecewiseLinearizedEosMap_of_not_mem {a b x : ℝ} {n : ℕ}
    (hx : x ∉ Set.Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) :
    piecewiseLinearizedEosMap a b n x = idealPiecewiseRotation b x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Odd-reflection sum identity $\widetilde{F}(x) + \widetilde{F}(-x) = 2b - 1$ for the
piecewise-linearized EOS map on all of $\mathbb{R}$ (`rotation-arXiv.tex:776-780`). -/
theorem piecewiseLinearizedEosMap_add_neg (a b : ℝ) (n : ℕ) (x : ℝ) :
    piecewiseLinearizedEosMap a b n x + piecewiseLinearizedEosMap a b n (-x) = 2 * b - 1 := by
  by_cases hx : x ∈ Set.Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))
  · have hneg : -x ∈ Set.Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)) :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [piecewiseLinearizedEosMap_of_mem hx, piecewiseLinearizedEosMap_of_mem hneg,
      eosMap_add_neg]
  · have hneg : -x ∉ Set.Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)) := fun h ↦
      hx ⟨by linarith [h.2], by linarith [h.1]⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx ⟨neg_nonpos.mpr (by positivity), by positivity⟩
    rw [piecewiseLinearizedEosMap_of_not_mem hx, piecewiseLinearizedEosMap_of_not_mem hneg]
    rcases lt_or_gt_of_ne hx0 with hxn | hxp
    · rw [idealPiecewiseRotation_of_neg hxn,
        idealPiecewiseRotation_of_nonneg (neg_pos.mpr hxn).le]
      ring
    · rw [idealPiecewiseRotation_of_nonneg hxp.le,
        idealPiecewiseRotation_of_neg (neg_lt_zero.mpr hxp)]
      ring

/-- Exponential approximation $|F(x) - \widetilde{F}(x)| \le e^{-a/n}$ on $\mathbb{R}$ for $a > 0$
and $n \ge 1$ (Section 5). -/
theorem abs_eosMap_sub_piecewiseLinearizedEosMap_le {a : ℝ} (b : ℝ) {n : ℕ}
    (ha : 0 < a) (hn : 0 < n) (x : ℝ) :
    |eosMap a b x - piecewiseLinearizedEosMap a b n x| ≤ Real.exp (-a / (n : ℝ)) := by
  by_cases hx : x ∈ Set.Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))
  · rw [piecewiseLinearizedEosMap_of_mem hx, sub_self, abs_zero]
    exact (Real.exp_pos _).le
  · rw [piecewiseLinearizedEosMap_of_not_mem hx]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have habs : 1 / (n : ℝ) ≤ |x| := by
      rcases hx with hx_lt | hx_gt
      · rw [abs_of_neg (lt_trans hx_lt (neg_lt_zero.mpr (by positivity)))]
        linarith
      · rw [abs_of_pos (lt_trans (by positivity) hx_gt)]
        linarith
    have hbound := abs_eosMap_sub_idealPiecewiseRotation_le b ha
      (by positivity : 0 < 1 / (n : ℝ)) habs
    have harg : -a * (1 / (n : ℝ)) = -a / (n : ℝ) := by ring
    rwa [harg] at hbound

/-- Farey neighbor determinant and coprimality identity: if $km = in + 1$ or $km + 1 = in$, then
$|km - in| = 1$ and $\gcd(i, m) = 1$ (Section 5). -/
theorem farey_neighbor_det_and_coprime {k n i m : ℕ}
    (h : k * m = i * n + 1 ∨ k * m + 1 = i * n) :
    |(k : ℤ) * (m : ℤ) - (i : ℤ) * (n : ℤ)| = 1 ∧ Nat.Coprime i m := by
  refine ⟨?_, ?_⟩
  · rcases h with h1 | h2
    · have hz : (k : ℤ) * (m : ℤ) = (i : ℤ) * (n : ℤ) + 1 := by exact_mod_cast h1
      rw [hz, add_sub_cancel_left, abs_one]
    · have hz : (k : ℤ) * (m : ℤ) + 1 = (i : ℤ) * (n : ℤ) := by exact_mod_cast h2
      have hdiff : (k : ℤ) * (m : ℤ) - (i : ℤ) * (n : ℤ) = -1 := by linarith
      rw [hdiff, abs_neg, abs_one]
  · rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd i m
    have hdi : d ∣ i * n := dvd_mul_of_dvd_left (Nat.gcd_dvd_left i m) n
    have hdm : d ∣ k * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_right i m) k
    have hd1 : d ∣ 1 := by
      rcases h with h1 | h2
      · rw [h1] at hdm
        exact (Nat.dvd_add_right hdi).mp hdm
      · rw [← h2] at hdi
        exact (Nat.dvd_add_right hdm).mp hdi
    exact Nat.dvd_one.mp hd1

end Papers.arxiv_2411_01495
