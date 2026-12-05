module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Papers.arxiv_2401_17679.CaseAlphaOne
public import Papers.arxiv_2401_17679.LSCFailure
import Papers.arxiv_2401_17679.AlphaOneScaling
import Papers.arxiv_2401_17679.ContinuedFractionBridge
import Papers.arxiv_2401_17679.MMYComparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Global and Local Minima of $B_\alpha$ for $g < \alpha \le 1$

Formalization of Section 5, Subsection 5.1 (`BCM.tex:1002-1076`) and
Theorem 1.6 (`\label{Bingo}`, `BCM.tex:307-312`) of Bakhtawar–Carminati–Marmi
(`arXiv:2401.17679v2`) under standard Lean axioms only:

1. **Theorem 1.6 (`\label{Bingo}`, `BCM.tex:307-312, 1007-1066`)**: for all $\alpha \in (g, 1]$,
   $B_\alpha(g) = B_1(g)$ (`brjunoFun_eq_brjunoFun_one_goldenInv`), $B_\alpha(g) \le B_\alpha(x)$
   for all $x \in \mathbb{R}$ (`brjunoFun_ge_goldenInv`, `brjunoFun_iInf_Icc_eq_goldenInv`), and
   $B_\alpha$ satisfies the uniform Hölder-$1/2$ cusp lower bound at $g$ on $(0, 1)$
   (`brjunoFun_cusp_min_goldenInv`).
2. **Corollary 5.2 — Literal Disproof & Sharp Repair**:
   - **Disproof (`not_cor_5_2_localMin`, `not_cor_5_2_literal`)**: the literal condition
     $A_\alpha^k(\nu) \neq \alpha$ ($k \le |S|$) fails to rule out jump discontinuities of
     $A_\alpha$ at $x^{-1} - \alpha + 1 \in \mathbb{Z}$ (where $A_\alpha(x) = 1 - \alpha$
     rather than $\alpha$);
     taking $\hat\alpha_2 = (1 + (2 + g)^{-1})^{-1} \in (g, 1)$ and
     $\nu = (1 + \hat\alpha_2)^{-1} = [0; 1, 1, 2, g]$ gives
     $A_{\hat\alpha_2}^k(\nu) \neq \hat\alpha_2$ for all $k \in \mathbb{N}$ while
     $\liminf_{x \to \nu^+} B_{\hat\alpha_2}(x) < B_{\hat\alpha_2}(\nu)$.
   - **Sharp repair (`brjunoFun_cusp_min_of_orbit_eq_goldenInv`)**: replacing the non-value
     condition with the non-jump conditions $\nu - \alpha + 1 \notin \mathbb{Z}$ and
     $x_j(\nu)^{-1} - \alpha + 1 \notin \mathbb{Z}$ for $j < K$ with $x_K(\nu) = g$ guarantees
     smoothness of $x_K$ near $\nu$ with nonzero derivative, yielding a local cusp-like minimum.
   - **Verified cases**: unconditional rational-parameter corollary for all noble numbers
     (`brjunoFun_cusp_min_rat_of_isNobleNumber`) via MMY Lemma 1.8
     (`exists_alphaOrbit_eq_goldenInv_of_isNobleNumber`), and the explicit example $\nu = g^2$ for
     all $\alpha \in (g, 1]$ (`brjunoFun_cusp_min_goldenInv_sq`,
     `isLocalMin_brjunoFun_goldenInv_sq`).

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`, Section 5):
- Lemma 5.1 (`\label{Bing1}`, `BCM.tex:1011-1016`): `brjunoFun_one_le_brjunoFun` (in
  `MMYComparison`).
- Theorem 1.6 (`\label{Bingo}`, `BCM.tex:307-312, 1007-1066`):
  `brjunoFun_eq_brjunoFun_one_goldenInv`, `brjunoFun_ge_goldenInv`,
  `brjunoFun_isMinOn_Icc_goldenInv`, `brjunoFun_iInf_Icc_eq_goldenInv`,
  `brjunoFun_cusp_min_goldenInv`.
- Corollary 5.2 (`\label{immediate}`, `BCM.tex:1068-1074`): `not_cor_5_2_localMin`,
  `not_cor_5_2_literal`, `brjunoFun_cusp_min_of_orbit_eq_goldenInv`,
  `isLocalMin_brjunoFun_of_orbit_eq_goldenInv`, `brjunoFun_cusp_min_rat_of_isNobleNumber`,
  `brjunoFun_cusp_min_goldenInv_sq`, `isLocalMin_brjunoFun_goldenInv_sq`.

## Formalization notes

In `BCM.tex:1068-1074`, Corollary 5.2 states $A_\alpha^k(\nu) \neq \alpha$ for $k \le |S|$; because
$A_\alpha$ jumps at $x^{-1} - \alpha + 1 \in \mathbb{Z}$ (where $A_\alpha(x) = 1 - \alpha < \alpha$
while $\alpha$ is only the right-hand limit), this condition is non-vacuously satisfied by
`cor52Alpha = counterexampleAlpha 2` and `cor52Nu = (1 + cor52Alpha)⁻¹`, which is refuted in
`not_cor_5_2_localMin` and `not_cor_5_2_literal` and repaired via non-jump smoothness in
`brjunoFun_cusp_min_of_orbit_eq_goldenInv`.
-/

public section

open Filter Finset Function Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Theorem 1.6 (`\label{Bingo}`, Sec 5.1): Global Minimum & Cusp at $g$ ($g < \alpha \le 1$) -/

section Theorem16

/-- **Theorem 1.6**: $B_\alpha(g) = B_1(g)$ for all $\alpha \in (g, 1]$. -/
theorem brjunoFun_eq_brjunoFun_one_goldenInv {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    brjunoFun α goldenInv = brjunoFun 1 goldenInv := by
  rw [brjunoFun_goldenInv hα0 hα1, brjunoFun_one_goldenInv]

/-- **Theorem 1.6 (`\label{Bingo}`, Lemma 5.1 `\label{Bing1}`)**: $B_\alpha(g) \le B_\alpha(x)$ for
all $\alpha \in (g, 1]$ and all $x \in \mathbb{R}$. -/
theorem brjunoFun_ge_goldenInv {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) (x : ℝ) :
    brjunoFun α goldenInv ≤ brjunoFun α x := by
  rw [brjunoFun_eq_brjunoFun_one_goldenInv hα0 hα1]
  exact (brjunoFun_one_ge_goldenInv x).trans
    (brjunoFun_one_le_brjunoFun (one_half_lt_goldenInv.trans hα0).le hα1 x)

/-- **Theorem 1.6**: $g$ minimizes $B_\alpha$ on $[0, \alpha]$ for all
$\alpha \in (g, 1]$. -/
theorem brjunoFun_isMinOn_Icc_goldenInv {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    IsMinOn (brjunoFun α) (Icc (0 : ℝ) α) goldenInv :=
  fun x _ ↦ brjunoFun_ge_goldenInv hα0 hα1 x

/-- **Theorem 1.6 (`\label{Bingo}`, Section 5.1)**: $\inf_{x \in [0, \alpha]} B_\alpha(x) =
B_\alpha(g)$ for all $\alpha \in (g, 1]$. -/
theorem brjunoFun_iInf_Icc_eq_goldenInv {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    ⨅ x ∈ Icc (0 : ℝ) α, brjunoFun α x = brjunoFun α goldenInv :=
  le_antisymm (biInf_le (brjunoFun α) ⟨goldenInv_pos.le, hα0.le⟩)
    (le_iInf fun x ↦ le_iInf fun _ ↦ brjunoFun_ge_goldenInv hα0 hα1 x)

/-- **Theorem 1.6 (uniform cusp bound at $g$)**: for all $\alpha \in (g, 1]$, $B_\alpha$ has a
uniform Hölder-$1/2$ cusp lower bound at $g$ on $(0, 1)$. -/
theorem brjunoFun_cusp_min_goldenInv {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ioo (0 : ℝ) 1,
      brjunoFun α goldenInv + ENNReal.ofReal (c * Real.sqrt |x - goldenInv|) ≤ brjunoFun α x := by
  obtain ⟨c, hc, hcusp⟩ := brjunoFun_one_cusp_min_goldenInv
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  rw [brjunoFun_eq_brjunoFun_one_goldenInv hα0 hα1]
  exact (hcusp x hx).trans (brjunoFun_one_le_brjunoFun (one_half_lt_goldenInv.trans hα0).le hα1 x)

end Theorem16

/-! ### Corollary 5.2: Disproof of Literal Statement -/

section Corollary52Disproof

private lemma irrational_goldenInv : Irrational goldenInv := by
  rw [goldenInv_eq_goldenRatio_sub_one]
  simpa [sub_eq_add_neg] using Real.goldenRatio_irrational.add_intCast (-1)

private lemma brjunoFun_goldenInv_ne_top' {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    brjunoFun α goldenInv ≠ ⊤ := brjunoFun_goldenInv hα0 hα1 ▸ ENNReal.ofReal_ne_top

private lemma brjunoFun_one_goldenInv_ne_top' : brjunoFun 1 goldenInv ≠ ⊤ :=
  brjunoFun_goldenInv_ne_top' goldenInv_lt_one le_rfl

/-- Parameter $\hat\alpha_2 = (1 + (2 + g)^{-1})^{-1} \in (g, 1)$ used to refute the literal
statement of Corollary 5.2. -/
noncomputable def cor52Alpha : ℝ := counterexampleAlpha 2

theorem cor52Alpha_def : cor52Alpha = counterexampleAlpha 2 := by rfl

theorem cor52Alpha_mem_Ioo : goldenInv < cor52Alpha ∧ cor52Alpha < 1 :=
  ⟨goldenInv_lt_counterexampleAlpha le_rfl, counterexampleAlpha_lt_one 2⟩

/-- Noble number $\nu_* = (1 + \hat\alpha_2)^{-1} = [0; 1, 1, 2, g]$ refuting the literal
statement of Corollary 5.2. -/
noncomputable def cor52Nu : ℝ := (1 + cor52Alpha)⁻¹

theorem cor52Nu_def : cor52Nu = (1 + cor52Alpha)⁻¹ := by rfl

theorem cor52Nu_mem_Ioo : 0 < cor52Nu ∧ cor52Nu < cor52Alpha := by
  have ha := cor52Alpha_mem_Ioo
  have h12 : (1 : ℝ) / 2 < cor52Alpha := one_half_lt_goldenInv.trans ha.1
  have hpos : 0 < cor52Nu := by rw [cor52Nu_def]; positivity
  refine ⟨hpos, ?_⟩
  have hsq : goldenInv ^ 2 < cor52Alpha ^ 2 := by nlinarith [goldenInv_pos, ha.1]
  have hmul : 1 < cor52Alpha * (1 + cor52Alpha) := by nlinarith [goldenInv_sq]
  rw [cor52Nu_def, ← one_div, div_lt_iff₀ (by linarith)]
  linarith

theorem cor52Nu_eq_block :
    cor52Nu = (([1, 1, 2] : List ℕ).map (Nat.cast : ℕ → ℝ)).foldr
      GenContFract.gaussBranch goldenInv := by
  rw [cor52Nu_def, cor52Alpha_def, counterexampleAlpha_def]
  simp [GenContFract.gaussBranch_eq_inv]

theorem isNobleNumber_cor52Nu : IsNobleNumber cor52Nu :=
  (isNobleNumber_iff_exists_block cor52Nu).mpr ⟨0, [1, 1, 2], fun d hd ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num, by simpa using cor52Nu_eq_block⟩

private lemma alphaGaussMap_cor52Alpha_cor52Nu :
    alphaGaussMap cor52Alpha cor52Nu = 1 - cor52Alpha := by
  have ha := cor52Alpha_mem_Ioo; have hnu := cor52Nu_mem_Ioo
  rw [alphaGaussMap_of_ne_zero hnu.1.ne', cor52Nu_def, inv_inv]
  have hfl : ⌊1 + cor52Alpha - cor52Alpha + 1⌋ = 2 := by
    rw [show (1 + cor52Alpha - cor52Alpha + 1 : ℝ) = (2 : ℤ) by norm_num, Int.floor_intCast]
  rw [hfl, Int.cast_ofNat, abs_of_neg (by linarith [ha.2])]; ring

private lemma alphaGaussMap_cor52Alpha_one_sub :
    alphaGaussMap cor52Alpha (1 - cor52Alpha) = goldenInv := by
  have ha := cor52Alpha_mem_Ioo
  have h1sub : 1 - cor52Alpha = (3 + goldenInv)⁻¹ := by
    rw [cor52Alpha_def, one_sub_counterexampleAlpha 2]; congr 1; push_cast; ring
  have hpos : 0 < 1 - cor52Alpha := sub_pos.mpr ha.2
  rw [alphaGaussMap_of_ne_zero hpos.ne', h1sub, inv_inv]
  have hfl : ⌊3 + goldenInv - cor52Alpha + 1⌋ = 3 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ha.2, goldenInv_pos], by norm_num; linarith [ha.1]⟩
  rw [hfl, Int.cast_ofNat, add_sub_cancel_left, abs_of_pos goldenInv_pos]

/-- Orbit of `cor52Nu` under `A_{cor52Alpha}`: `x₀ = cor52Nu`, `x₁ = 1 - cor52Alpha`,
`x_k = g` for all `k ≥ 2`. -/
private lemma alphaOrbit_cor52Alpha_cor52Nu (k : ℕ) :
    (k = 0 ∧ alphaOrbit cor52Alpha cor52Nu k = cor52Nu) ∨
      (k = 1 ∧ alphaOrbit cor52Alpha cor52Nu k = 1 - cor52Alpha) ∨
      (2 ≤ k ∧ alphaOrbit cor52Alpha cor52Nu k = goldenInv) := by
  have ha := cor52Alpha_mem_Ioo; have hnu := cor52Nu_mem_Ioo
  induction k with
  | zero =>
    exact Or.inl ⟨rfl, by rw [alphaOrbit_zero]; exact alphaMod_eq_self ha.2.le hnu.1.le hnu.2⟩
  | succ k ih =>
    rcases ih with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨hk2, hk⟩
    · exact Or.inr (Or.inl ⟨rfl, by rw [alphaOrbit_succ, hk, alphaGaussMap_cor52Alpha_cor52Nu]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by
        rw [alphaOrbit_succ, hk, alphaGaussMap_cor52Alpha_one_sub]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by
        rw [alphaOrbit_succ, hk, alphaGaussMap_goldenInv ha.1 ha.2.le]⟩)

theorem alphaOrbit_cor52Alpha_cor52Nu_ne (k : ℕ) :
    alphaOrbit cor52Alpha cor52Nu k ≠ cor52Alpha := by
  have ha := cor52Alpha_mem_Ioo; have hnu := cor52Nu_mem_Ioo
  have h12 : (1 : ℝ) / 2 < cor52Alpha := one_half_lt_goldenInv.trans ha.1
  rcases alphaOrbit_cor52Alpha_cor52Nu k with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ <;>
    rw [hk] <;> linarith

theorem iterate_alphaGaussMap_cor52Alpha_cor52Nu_ne (k : ℕ) :
    (alphaGaussMap cor52Alpha)^[k] cor52Nu ≠ cor52Alpha := by
  have ha := cor52Alpha_mem_Ioo; have hnu := cor52Nu_mem_Ioo
  rw [← alphaOrbit_eq_iterate ha.2.le hnu.1.le hnu.2 k]
  exact alphaOrbit_cor52Alpha_cor52Nu_ne k

/-- Non-vacuity of the literal hypotheses of Corollary 5.2: `(cor52Alpha,
[1, 1, 2])` satisfies every literal assumption. -/
theorem cor_5_2_literal_nonvacuous :
    ∃ (α : ℝ) (S : List ℕ), goldenInv < α ∧ α < 1 ∧ (∀ d ∈ S, 1 ≤ d) ∧
      let ν := (S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch goldenInv
      ∀ k ≤ S.length, (alphaGaussMap α)^[k] ν ≠ α :=
  ⟨cor52Alpha, [1, 1, 2], cor52Alpha_mem_Ioo.1, cor52Alpha_mem_Ioo.2, fun d hd ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num,
    fun k _ ↦ by
      rw [← cor52Nu_eq_block]; exact iterate_alphaGaussMap_cor52Alpha_cor52Nu_ne k⟩

private lemma liminf_le_limsup_comp' {f : ℝ → ℝ≥0∞} {l : Filter ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop l) : Filter.liminf f l ≤ Filter.limsup (fun n ↦ f (u n)) atTop :=
  (Filter.liminf_le_of_le (u := f) (by isBoundedDefault) fun _ hb ↦
    Filter.le_liminf_of_le (u := fun n ↦ f (u n)) (by isBoundedDefault) (hu.eventually hb)).trans
    Filter.liminf_le_limsup

private lemma limsup_add_mul_le' {u v w : ℕ → ℝ≥0∞} {u₀ v₀ w₀ : ℝ≥0∞}
    (hu₀ : u₀ ≠ ⊤) (hv₀ : v₀ ≠ ⊤) (hw₀ : w₀ ≠ ⊤) (hu : Tendsto u atTop (𝓝 u₀))
    (hv : Tendsto v atTop (𝓝 v₀)) (hw : Filter.limsup w atTop ≤ w₀) :
    Filter.limsup (fun n ↦ u n + v n * w n) atTop ≤ u₀ + v₀ * w₀ := by
  have hε (ε : ℝ) (hε_pos : 0 < ε) : Filter.limsup (fun n ↦ u n + v n * w n) atTop ≤
      (u₀ + ENNReal.ofReal ε) + (v₀ + ENNReal.ofReal ε) * (w₀ + ENNReal.ofReal ε) := by
    have hε0 := (ENNReal.ofReal_pos.mpr hε_pos).ne'
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hu.eventually (Iio_mem_nhds (ENNReal.lt_add_right hu₀ hε0)),
      hv.eventually (Iio_mem_nhds (ENNReal.lt_add_right hv₀ hε0)),
      Filter.eventually_lt_of_limsup_lt (hw.trans_lt (ENNReal.lt_add_right hw₀ hε0))]
      with n hnu hnv hnw
    exact add_le_add hnu.le (mul_le_mul' hnv.le hnw.le)
  have h_add (c : ℝ≥0∞) : Tendsto (fun ε : ℝ ↦ c + ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 c) := by
    have h := (tendsto_const_nhds (x := c)).add
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
    rw [ENNReal.ofReal_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ((h_add u₀).add (ENNReal.Tendsto.mul (h_add v₀) (Or.inr hw₀) (h_add w₀)
    (Or.inr hv₀))) (eventually_nhdsWithin_of_forall hε)

private lemma brjunoFun_cor52Alpha_cor52Nu_eval :
    brjunoFun cor52Alpha cor52Nu =
      ENNReal.ofReal (-Real.log cor52Nu) + ENNReal.ofReal cor52Nu *
        ENNReal.ofReal (Real.log (3 + goldenInv) +
          (3 + goldenInv)⁻¹ * (brjunoFun 1 goldenInv).toReal) ∧
      brjunoFun cor52Alpha cor52Nu ≠ ⊤ := by
  have ha := cor52Alpha_mem_Ioo; have hnu := cor52Nu_mem_Ioo
  have hhalf : 1 / 2 < cor52Alpha := one_half_lt_goldenInv.trans ha.1
  have h1sub : 1 - cor52Alpha = (3 + goldenInv)⁻¹ := by
    rw [cor52Alpha_def, one_sub_counterexampleAlpha 2]; congr 1; push_cast; ring
  have h1pos : 0 < 1 - cor52Alpha := sub_pos.mpr ha.2
  have h3g_pos : 0 < 3 + goldenInv := by linarith [goldenInv_pos]
  have hBg : brjunoFun cor52Alpha goldenInv = ENNReal.ofReal (brjunoFun 1 goldenInv).toReal := by
    rw [brjunoFun_eq_brjunoFun_one_goldenInv ha.1 ha.2.le,
      ENNReal.ofReal_toReal brjunoFun_one_goldenInv_ne_top']
  have hB1sub : brjunoFun cor52Alpha (1 - cor52Alpha) =
      ENNReal.ofReal (Real.log (3 + goldenInv) +
        (3 + goldenInv)⁻¹ * (brjunoFun 1 goldenInv).toReal) := by
    rw [brjunoFun_eq_add_mul hhalf ha.2.le h1pos (by linarith),
      alphaGaussMap_cor52Alpha_one_sub, hBg, h1sub, Real.log_inv, neg_neg,
      ← ENNReal.ofReal_mul (inv_pos.mpr h3g_pos).le,
      ← ENNReal.ofReal_add (Real.log_nonneg (by linarith [goldenInv_pos]))
        (mul_nonneg (inv_pos.mpr h3g_pos).le ENNReal.toReal_nonneg)]
  have hBnu : brjunoFun cor52Alpha cor52Nu =
      ENNReal.ofReal (-Real.log cor52Nu) + ENNReal.ofReal cor52Nu *
        ENNReal.ofReal (Real.log (3 + goldenInv) +
          (3 + goldenInv)⁻¹ * (brjunoFun 1 goldenInv).toReal) := by
    rw [brjunoFun_eq_add_mul hhalf ha.2.le hnu.1 hnu.2, alphaGaussMap_cor52Alpha_cor52Nu, hB1sub]
  exact ⟨hBnu, hBnu ▸ ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩⟩

private lemma alphaGaussMap_cor52_nat_add {t : ℝ} (n : ℕ) (ht0 : 0 < t)
    (htα : t < cor52Alpha) : alphaGaussMap cor52Alpha (((n : ℝ) + t)⁻¹) = t := by
  have ha := cor52Alpha_mem_Ioo
  rw [alphaGaussMap_of_ne_zero (inv_pos.mpr (by positivity : 0 < (n : ℝ) + t)).ne', inv_inv,
    show (n : ℝ) + t - cor52Alpha + 1 = (t - cor52Alpha + 1) + ((n : ℤ) : ℝ) by
      push_cast; ring,
    Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩, zero_add,
    Int.cast_natCast, add_sub_cancel_left, abs_of_pos ht0]

private lemma cor52_gap_ineq :
    -Real.log cor52Alpha + cor52Alpha * (-3 * Real.log goldenInv) <
      Real.log (3 + goldenInv) + (3 + goldenInv)⁻¹ * (brjunoFun 1 goldenInv).toReal := by
  obtain ⟨hg_lo, hg_hi⟩ := goldenInv_bounds
  have hg_pos := goldenInv_pos
  have ha_def : cor52Alpha = (2 + goldenInv) / (3 + goldenInv) := by
    have h2g0 : (2 : ℝ) + goldenInv ≠ 0 := by positivity
    have h3g0 : (3 : ℝ) + goldenInv ≠ 0 := by positivity
    rw [cor52Alpha_def, counterexampleAlpha_def]; push_cast; field_simp; ring
  have ha_lo : (0.723606 : ℝ) < cor52Alpha := by
    rw [ha_def, lt_div_iff₀ (by positivity : 0 < 3 + goldenInv)]; linarith
  have ha_hi : cor52Alpha < 0.723608 := by
    rw [ha_def, div_lt_iff₀ (by positivity : 0 < 3 + goldenInv)]; linarith
  have hinv_a : cor52Alpha⁻¹ = (3 + goldenInv) / (2 + goldenInv) := by
    rw [ha_def, inv_div]
  have hlog_inv_a : -Real.log cor52Alpha < 0.32353 := by
    have hinv_hi : cor52Alpha⁻¹ < 1.38197 := by
      rw [hinv_a, div_lt_iff₀ (by positivity : 0 < 2 + goldenInv)]; linarith
    have hb := (log_div_bounds (inv_pos.mpr (goldenInv_pos.trans cor52Alpha_mem_Ioo.1))
      (by norm_num : (0 : ℝ) < 25 / 18)).2
    have h25 : Real.log (25 / 18 : ℝ) = 2 * Real.log 5 - Real.log 2 - 2 * Real.log 3 := by
      rw [show (25 / 18 : ℝ) = 5 ^ 2 / (2 * 3 ^ 2) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; norm_num; ring
    rw [Real.log_inv] at hb; rw [h25] at hb
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  have hbg2 : -3 * Real.log goldenInv < 1.443642 := by
    rw [← brjuno_goldenInv_sq_toReal_eq]; exact brjuno_goldenInv_sq_toReal_bounds.2
  have hbg2_nn : 0 ≤ -3 * Real.log goldenInv := by
    rw [← brjuno_goldenInv_sq_toReal_eq]; exact ENNReal.toReal_nonneg
  have hmul_lhs : cor52Alpha * (-3 * Real.log goldenInv) < 0.723608 * 1.443642 :=
    mul_lt_mul'' ha_hi hbg2 (goldenInv_pos.trans cor52Alpha_mem_Ioo.1).le hbg2_nn
  have hlog_3g : (1.28591 : ℝ) < Real.log (3 + goldenInv) := by
    have hb := (log_div_bounds (by linarith : 0 < 3 + goldenInv)
      (by norm_num : (0 : ℝ) < 18 / 5)).1
    have h18 : Real.log (18 / 5 : ℝ) = Real.log 2 + 2 * Real.log 3 - Real.log 5 := by
      rw [show (18 / 5 : ℝ) = (2 * 3 ^ 2) / 5 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hdiv : (18 / 5 : ℝ) / (3 + goldenInv) ≤ (18 / 5 : ℝ) / (3 + 0.61803395) := by
      gcongr
    rw [h18] at hb
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  have h3g_inv : (0.27639 : ℝ) < (3 + goldenInv)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
  have hbg_gt : (1.25982 : ℝ) < (brjunoFun 1 goldenInv).toReal := brjuno_goldenInv_toReal_bounds.1
  have hmul_rhs : (0.27639 : ℝ) * 1.25982 < (3 + goldenInv)⁻¹ * (brjunoFun 1 goldenInv).toReal :=
    mul_lt_mul'' h3g_inv hbg_gt (by norm_num) (by norm_num)
  linarith

/-- **Corollary 5.2 — Local Minimum Disproof**: `cor52Nu` is NOT a local
minimum of `brjunoFun cor52Alpha`, even though `cor52Nu` is noble and `A_{cor52Alpha}^k(cor52Nu)
≠ cor52Alpha` for every `k : ℕ`. -/
theorem not_cor_5_2_localMin : ¬ IsLocalMin (brjunoFun cor52Alpha) cor52Nu := by
  intro hloc
  change ∀ᶠ x in nhds cor52Nu, brjunoFun cor52Alpha cor52Nu ≤ brjunoFun cor52Alpha x at hloc
  have ha := cor52Alpha_mem_Ioo; have hnu := cor52Nu_mem_Ioo
  have hhalf : 1 / 2 < cor52Alpha := one_half_lt_goldenInv.trans ha.1
  let u : ℕ → ℝ := gApprox
  let w : ℕ → ℝ := fun n ↦ (2 + u n)⁻¹
  let y : ℕ → ℝ := fun n ↦ (1 + w n)⁻¹
  let x : ℕ → ℝ := fun n ↦ (1 + y n)⁻¹
  have hu_pos (n : ℕ) : 0 < u n := by
    rw [show u n = gApprox n from rfl, gApprox_def]
    exact GenContFract.infEvalInt_zero_pos fun i hi ↦ by split_ifs <;> omega
  have hu_lt (n : ℕ) : u n < goldenInv := gApprox_lt_goldenInv n
  have hw_pos (n : ℕ) : 0 < w n := by have := hu_pos n; dsimp [w]; positivity
  have hw_lt (n : ℕ) : w n < cor52Alpha := by
    have := hu_pos n
    exact (by dsimp [w]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith :
      w n < 1 / 2).trans hhalf
  have hy_pos (n : ℕ) : 0 < y n := by have := hw_pos n; dsimp [y]; positivity
  have hy_lt (n : ℕ) : y n < cor52Alpha := by
    have := hu_pos n; rw [cor52Alpha_def, counterexampleAlpha_def]
    have h2u_pos : (0 : ℝ) < 2 + u n := by linarith
    have hinv_lt : (2 + u n)⁻¹ > (2 + goldenInv)⁻¹ :=
      inv_strictAnti₀ h2u_pos (by linarith [hu_lt n])
    have hden_gt : 1 + ((2 : ℕ) + goldenInv)⁻¹ < 1 + (2 + u n)⁻¹ := by
      push_cast; linarith
    have hden_pos : (0 : ℝ) < 1 + ((2 : ℕ) + goldenInv)⁻¹ := by
      push_cast
      linarith [goldenInv_pos, inv_pos.mpr (by linarith [goldenInv_pos] : (0 : ℝ) < 2 + goldenInv)]
    exact inv_strictAnti₀ hden_pos hden_gt
  have hx_pos (n : ℕ) : 0 < x n := by have := hy_pos n; dsimp [x]; positivity
  have hx_lt (n : ℕ) : x n < cor52Alpha := by
    have hy_gt : 1 / 2 < y n := by
      have := hw_lt n; have := hw_pos n; dsimp [y]
      rw [lt_inv_comm₀ (by norm_num) (by positivity)]
      linarith [ha.2]
    have hx_lt23 : x n < 2 / 3 := by
      dsimp [x]
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith
    have ha_def : cor52Alpha = (2 + goldenInv) / (3 + goldenInv) := by
      have h2g0 : (2 : ℝ) + goldenInv ≠ 0 := by linarith [goldenInv_pos]
      rw [cor52Alpha_def, counterexampleAlpha_def]; push_cast
      rw [show (1 : ℝ) + (2 + goldenInv)⁻¹ = (3 + goldenInv) / (2 + goldenInv) by
        field_simp [h2g0]; ring, inv_div]
    have h23_lt : (2 / 3 : ℝ) < cor52Alpha := by
      rw [ha_def, lt_div_iff₀ (by linarith [goldenInv_pos] : 0 < 3 + goldenInv)]
      linarith [goldenInv_pos]
    exact hx_lt23.trans h23_lt
  have hBx (n : ℕ) : brjunoFun cor52Alpha (x n) =
      ENNReal.ofReal (-Real.log (x n) + x n * (-Real.log (y n) + y n * Real.log (2 + u n))) +
        ENNReal.ofReal (x n * (y n * w n)) * brjunoFun cor52Alpha (u n) := by
    have h1 := brjunoFun_eq_add_mul hhalf ha.2.le (hx_pos n) (hx_lt n)
    have h2 := brjunoFun_eq_add_mul hhalf ha.2.le (hy_pos n) (hy_lt n)
    have h3 := brjunoFun_eq_add_mul hhalf ha.2.le (hw_pos n) (hw_lt n)
    rw [show alphaGaussMap cor52Alpha (x n) = y n from by
      have h := alphaGaussMap_cor52_nat_add 1 (hy_pos n) (hy_lt n)
      rw [Nat.cast_one] at h; exact h] at h1
    rw [show alphaGaussMap cor52Alpha (y n) = w n from by
      have h := alphaGaussMap_cor52_nat_add 1 (hw_pos n) (hw_lt n)
      rw [Nat.cast_one] at h; exact h] at h2
    rw [show alphaGaussMap cor52Alpha (w n) = u n from by
      have h := alphaGaussMap_cor52_nat_add 2 (hu_pos n) ((hu_lt n).trans ha.1)
      rw [Nat.cast_ofNat] at h; exact h] at h3
    have hlog_x : 0 ≤ -Real.log (x n) :=
      neg_nonneg.mpr (Real.log_nonpos (hx_pos n).le ((hx_lt n).trans ha.2).le)
    have hlog_y : 0 ≤ -Real.log (y n) :=
      neg_nonneg.mpr (Real.log_nonpos (hy_pos n).le ((hy_lt n).trans ha.2).le)
    have hlog_u : 0 ≤ Real.log (2 + u n) := Real.log_nonneg (by linarith [hu_pos n])
    have hw_log : -Real.log (w n) = Real.log (2 + u n) := by
      dsimp [w]; rw [Real.log_inv, neg_neg]
    rw [h3, hw_log] at h2; rw [h2] at h1; rw [h1]
    simp only [mul_add, ← add_assoc, ← ENNReal.ofReal_mul (hy_pos n).le,
      ← ENNReal.ofReal_mul (hx_pos n).le, ← mul_assoc]
    rw [← ENNReal.ofReal_add hlog_x (mul_nonneg (hx_pos n).le hlog_y),
      ← ENNReal.ofReal_add (add_nonneg hlog_x (mul_nonneg (hx_pos n).le hlog_y))
        (mul_nonneg (mul_nonneg (hx_pos n).le (hy_pos n).le) hlog_u)]
  have ht_u : Tendsto u atTop (𝓝 goldenInv) := tendsto_gApprox
  have ht_w : Tendsto w atTop (𝓝 ((2 + goldenInv)⁻¹)) :=
    (tendsto_const_nhds.add ht_u).inv₀ (by linarith [goldenInv_pos])
  have ht_y : Tendsto y atTop (𝓝 cor52Alpha) := by
    simpa [y, cor52Alpha_def, counterexampleAlpha_def] using
      (tendsto_const_nhds.add ht_w).inv₀ (by have := goldenInv_pos; positivity)
  have ht_x : Tendsto x atTop (𝓝 cor52Nu) := by
    simpa [x, cor52Nu_def] using (tendsto_const_nhds.add ht_y).inv₀ (by positivity)
  have h2g : (2 + goldenInv)⁻¹ = goldenInv ^ 2 := by
    have hsq := goldenInv_sq
    exact inv_eq_of_mul_eq_one_right (by linear_combination (1 + goldenInv) * hsq)
  have ht_pre : Tendsto (fun n ↦ ENNReal.ofReal
      (-Real.log (x n) + x n * (-Real.log (y n) + y n * Real.log (2 + u n)))) atTop
      (𝓝 (ENNReal.ofReal (-Real.log cor52Nu +
        cor52Nu * (-Real.log cor52Alpha + cor52Alpha * Real.log (2 + goldenInv))))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((((Real.continuousAt_log hnu.1.ne').neg).tendsto.comp ht_x).add
        (ht_x.mul ((((Real.continuousAt_log (goldenInv_pos.trans ha.1).ne').neg).tendsto.comp
          ht_y).add (ht_y.mul ((Real.continuousAt_log
            (by linarith [goldenInv_pos] : 2 + goldenInv ≠ 0)).tendsto.comp
            (tendsto_const_nhds.add ht_u))))))
  have ht_coef : Tendsto (fun n ↦ ENNReal.ofReal (x n * (y n * w n))) atTop
      (𝓝 (ENNReal.ofReal (cor52Nu * (cor52Alpha * (2 + goldenInv)⁻¹)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht_x.mul (ht_y.mul ht_w))
  have hBg_ne := brjunoFun_goldenInv_ne_top' ha.1 ha.2.le
  have hBx' : (fun n ↦ brjunoFun cor52Alpha (x n)) =
      (fun n ↦ ENNReal.ofReal
        (-Real.log (x n) + x n * (-Real.log (y n) + y n * Real.log (2 + u n))) +
        ENNReal.ofReal (x n * (y n * w n)) * brjunoFun cor52Alpha (u n)) :=
    funext hBx
  have hlim_le : Filter.liminf (brjunoFun cor52Alpha) (𝓝 cor52Nu) ≤
      ENNReal.ofReal (-Real.log cor52Nu +
        cor52Nu * (-Real.log cor52Alpha + cor52Alpha * Real.log (2 + goldenInv))) +
        ENNReal.ofReal (cor52Nu * (cor52Alpha * (2 + goldenInv)⁻¹)) *
          brjunoFun cor52Alpha goldenInv := by
    refine (liminf_le_limsup_comp' ht_x).trans ?_
    rw [hBx']
    exact limsup_add_mul_le' ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hBg_ne
      ht_pre ht_coef (limsup_brjunoFun_gApprox_le ha.1 ha.2)
  have hlim_lt : ENNReal.ofReal (-Real.log cor52Nu +
      cor52Nu * (-Real.log cor52Alpha + cor52Alpha * Real.log (2 + goldenInv))) +
      ENNReal.ofReal (cor52Nu * (cor52Alpha * (2 + goldenInv)⁻¹)) * brjunoFun cor52Alpha goldenInv <
      brjunoFun cor52Alpha cor52Nu := by
    have hL_id : -Real.log cor52Alpha + cor52Alpha * Real.log (2 + goldenInv) +
        cor52Alpha * ((2 + goldenInv)⁻¹ * (brjunoFun 1 goldenInv).toReal) =
        -Real.log cor52Alpha + cor52Alpha * (-3 * Real.log goldenInv) := by
      have h3g : Real.log (2 + goldenInv) + (2 + goldenInv)⁻¹ * (brjunoFun 1 goldenInv).toReal =
          -3 * Real.log goldenInv := by
        have h2g_eq : 2 + goldenInv = (goldenInv ^ 2)⁻¹ := by rw [← h2g, inv_inv]
        rw [h2g, h2g_eq, Real.log_inv, Real.log_pow, brjuno_goldenInv_toReal_eq,
          one_sub_goldenInv]
        push_cast; field_simp [goldenInv_pos.ne']; ring
      linear_combination cor52Alpha * h3g
    have h2g_pos : (0 : ℝ) < 2 + goldenInv := by linarith [goldenInv_pos]
    have h3g_pos : (0 : ℝ) < 3 + goldenInv := by linarith [goldenInv_pos]
    have hcoef_nn : 0 ≤ cor52Nu * (cor52Alpha * (2 + goldenInv)⁻¹) :=
      mul_nonneg hnu.1.le (mul_nonneg (goldenInv_pos.trans ha.1).le (inv_pos.mpr h2g_pos).le)
    have hrhs := brjunoFun_cor52Alpha_cor52Nu_eval.1
    rw [brjunoFun_eq_brjunoFun_one_goldenInv ha.1 ha.2.le,
      ← ENNReal.ofReal_toReal brjunoFun_one_goldenInv_ne_top',
      ← ENNReal.ofReal_mul hcoef_nn,
      ← ENNReal.ofReal_add (add_nonneg (neg_nonneg.mpr (Real.log_nonpos hnu.1.le
        (hnu.2.trans ha.2).le)) (mul_nonneg hnu.1.le (add_nonneg (neg_nonneg.mpr
        (Real.log_nonpos (goldenInv_pos.trans ha.1).le ha.2.le)) (mul_nonneg
        (goldenInv_pos.trans ha.1).le (Real.log_nonneg (by linarith [goldenInv_pos]))))))
        (mul_nonneg hcoef_nn ENNReal.toReal_nonneg),
      show -Real.log cor52Nu +
        cor52Nu * (-Real.log cor52Alpha + cor52Alpha * Real.log (2 + goldenInv)) +
        cor52Nu * (cor52Alpha * (2 + goldenInv)⁻¹) * (brjunoFun 1 goldenInv).toReal =
        -Real.log cor52Nu + cor52Nu *
          (-Real.log cor52Alpha + cor52Alpha * (-3 * Real.log goldenInv)) by
        linear_combination cor52Nu * hL_id, hrhs,
      ← ENNReal.ofReal_mul hnu.1.le,
      ← ENNReal.ofReal_add (neg_nonneg.mpr (Real.log_nonpos hnu.1.le (hnu.2.trans ha.2).le))
        (mul_nonneg hnu.1.le (add_nonneg (Real.log_nonneg (by linarith [goldenInv_pos]))
          (mul_nonneg (inv_pos.mpr h3g_pos).le ENNReal.toReal_nonneg)))]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_pos_of_nonneg
      (neg_pos.mpr (Real.log_neg hnu.1 (hnu.2.trans ha.2))) (mul_nonneg hnu.1.le
        (add_nonneg (Real.log_nonneg (by linarith [goldenInv_pos]))
          (mul_nonneg (inv_pos.mpr h3g_pos).le ENNReal.toReal_nonneg))))).mpr
      (by nlinarith [cor52_gap_ineq, hnu.1])
  exact not_le_of_gt (hlim_le.trans_lt hlim_lt)
    (Filter.le_liminf_of_le (by isBoundedDefault) (hloc.mono fun _ h ↦ h))

/-- **Corollary 5.2 — Literal Statement Disproof**: both the local minimum
claim and the cusp-like minimum claim fail under the literal hypothesis $A_\alpha^k(\nu) \neq
\alpha$ ($k \le |S|$). -/
theorem not_cor_5_2_literal :
    ¬ (∀ (α : ℝ), goldenInv < α → α < 1 → ∀ (S : List ℕ), (∀ d ∈ S, 1 ≤ d) →
      let ν := (S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch goldenInv
      (∀ k ≤ S.length, (alphaGaussMap α)^[k] ν ≠ α) → IsLocalMin (brjunoFun α) ν) ∧
    ¬ (∀ (α : ℝ), goldenInv < α → α < 1 → ∀ (S : List ℕ), (∀ d ∈ S, 1 ≤ d) →
      let ν := (S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch goldenInv
      (∀ k ≤ S.length, (alphaGaussMap α)^[k] ν ≠ α) →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in nhds ν,
          brjunoFun α ν + ENNReal.ofReal (c * Real.sqrt |x - ν|) ≤ brjunoFun α x) := by
  have hbase : ¬ (∀ (α : ℝ), goldenInv < α → α < 1 → ∀ (S : List ℕ), (∀ d ∈ S, 1 ≤ d) →
      let ν := (S.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch goldenInv
      (∀ k ≤ S.length, (alphaGaussMap α)^[k] ν ≠ α) → IsLocalMin (brjunoFun α) ν) := by
    intro h
    obtain ⟨α, S, hα0, hα1, hS, hne⟩ := cor_5_2_literal_nonvacuous
    have hlm := h cor52Alpha cor52Alpha_mem_Ioo.1 cor52Alpha_mem_Ioo.2 [1, 1, 2]
      (fun d hd ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> norm_num)
      (fun k _ ↦ by
        rw [← cor52Nu_eq_block]; exact iterate_alphaGaussMap_cor52Alpha_cor52Nu_ne k)
    rw [← cor52Nu_eq_block] at hlm
    exact not_cor_5_2_localMin hlm
  refine ⟨hbase, fun hcusp ↦ hbase fun α hα0 hα1 S hS hne ↦ ?_⟩
  obtain ⟨c, hc, hle⟩ := hcusp α hα0 hα1 S hS hne
  exact hle.mono fun x hx ↦ le_self_add.trans hx

end Corollary52Disproof

/-! ### Corollary 5.2: Sharp Smoothness Repair & Verified Cases -/

section Corollary52Repair

private lemma alphaMod_lt_of_gt_half' {α : ℝ} (hα0 : 1 / 2 < α) (x : ℝ) :
    alphaMod α x < α := by
  rw [alphaMod_of_ge_half hα0.le, abs_lt]
  have hlo : (⌊x - α + 1⌋ : ℝ) ≤ x - α + 1 := Int.floor_le _
  have hhi : x - α + 1 < (⌊x - α + 1⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor <;> linarith

private lemma brjunoFun_alphaMod_eq {α : ℝ} (hα0 : 1 / 2 < α) (hα1 : α ≤ 1) (x : ℝ) :
    brjunoFun α x = brjunoFun α (alphaMod α x) := by
  by_cases hx : Irrational x
  · have hm : Irrational (alphaMod α x) := irrational_alphaMod hx
    have heq : alphaMod α (alphaMod α x) = alphaMod α x :=
      alphaMod_eq_self hα1 (alphaMod_nonneg α x) (alphaMod_lt_of_gt_half' hα0 x)
    have horb : ∀ j : ℕ, alphaOrbit α (alphaMod α x) j = alphaOrbit α x j := by
      intro j; induction j with
      | zero => simpa [alphaOrbit_zero] using heq
      | succ j ih => simp [ih]
    have hbeta : ∀ j : ℕ, alphaBeta α (alphaMod α x) j = alphaBeta α x j := by
      intro j; induction j with
      | zero => simp
      | succ j ih => simp [ih, horb]
    rw [brjunoFun_of_irrational hx, brjunoFun_of_irrational hm]
    congr 1 with j; rw [hbeta, horb]
  · have hm : ¬ Irrational (alphaMod α x) := by
      rw [alphaMod_of_ge_half hα0.le]
      simp only [Irrational, Set.mem_range, not_not] at hx
      rcases hx with ⟨q, rfl⟩
      rcases le_total 0 ((q : ℝ) - (⌊(q : ℝ) - α + 1⌋ : ℝ)) with h | h
      · rw [abs_of_nonneg h]
        simp
      · rw [abs_of_nonpos h, neg_sub]
        simp
    rw [brjunoFun_of_not_irrational hx, brjunoFun_of_not_irrational hm]

private lemma brjunoFun_eq_partialSum_add_any {α : ℝ} (hα0 : 1 / 2 < α) (hα1 : α ≤ 1)
    {x : ℝ} (hx : Irrational x) (m : ℕ) :
    brjunoFun α x =
      ENNReal.ofReal (brjunoPartialSum α x m) +
        ENNReal.ofReal (alphaBeta α x (m + 1)) * brjunoFun α (alphaOrbit α x (m + 1)) := by
  have hm_irr : Irrational (alphaMod α x) := irrational_alphaMod hx
  have hm_pos : 0 < alphaMod α x := lt_of_le_of_ne (alphaMod_nonneg α x) hm_irr.ne_zero.symm
  have hm_lt : alphaMod α x < α := alphaMod_lt_of_gt_half' hα0 x
  have heq_m : alphaMod α (alphaMod α x) = alphaMod α x :=
    alphaMod_eq_self hα1 hm_pos.le hm_lt
  have horb : ∀ j : ℕ, alphaOrbit α (alphaMod α x) j = alphaOrbit α x j := by
    intro j; induction j with
    | zero => simpa [alphaOrbit_zero] using heq_m
    | succ j ih => simp [ih]
  have hbeta : ∀ j : ℕ, alphaBeta α (alphaMod α x) j = alphaBeta α x j := by
    intro j; induction j with
    | zero => simp
    | succ j ih => simp [ih, horb]
  have hps : brjunoPartialSum α (alphaMod α x) m = brjunoPartialSum α x m := by
    simp only [brjunoPartialSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hbeta, horb]
  have hs := brjunoFun_eq_partialSum_add hα0.le hα1 hm_irr hm_pos hm_lt m
  rw [← brjunoFun_alphaMod_eq hα0 hα1 x, hps, hbeta,
    ← alphaOrbit_eq_iterate hα1 hm_pos.le hm_lt (m + 1), horb] at hs
  exact hs

private lemma alphaOrbit_rat_of_rat (α : ℝ) (q : ℚ) (k : ℕ) :
    ∃ r : ℚ, alphaOrbit α (q : ℝ) k = (r : ℝ) := by
  induction k with
  | zero =>
    rw [alphaOrbit_zero, alphaMod_def]
    set m : ℤ := ⌊(q : ℝ) - alphaBar α + 1⌋
    rcases le_total 0 ((q : ℝ) - (m : ℝ)) with h | h
    · exact ⟨q - m, by rw [abs_of_nonneg h]; push_cast; rfl⟩
    · exact ⟨m - q, by rw [abs_of_nonpos h]; push_cast; ring⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    rw [alphaOrbit_succ, hr]
    by_cases hr0 : r = 0
    · exact ⟨0, by simp [hr0]⟩
    · have hr0' : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
      rw [alphaGaussMap_of_ne_zero hr0']
      set m : ℤ := ⌊(r : ℝ)⁻¹ - α + 1⌋
      rcases le_total 0 ((r : ℝ)⁻¹ - (m : ℝ)) with h | h
      · exact ⟨r⁻¹ - m, by rw [abs_of_nonneg h]; push_cast; rfl⟩
      · exact ⟨m - r⁻¹, by rw [abs_of_nonpos h]; push_cast; ring⟩

private lemma irrational_of_alphaOrbit_irrational {α ν : ℝ} {K : ℕ}
    (hK : Irrational (alphaOrbit α ν K)) : Irrational ν := by
  by_contra hnot
  simp only [Irrational, Set.mem_range, not_not] at hnot
  rcases hnot with ⟨q, rfl⟩
  obtain ⟨r, hr⟩ := alphaOrbit_rat_of_rat α q K
  exact hK.ne_rat r hr

private lemma contDiffAt_alphaMod_of_not_int' {α y : ℝ} (hα0 : 1 / 2 ≤ α)
    (hy_int : ∀ m : ℤ, y ≠ m) (hyα_int : ∀ m : ℤ, y - α + 1 ≠ m) :
    ContDiffAt ℝ ⊤ (alphaMod α) y ∧ deriv (alphaMod α) y ≠ 0 := by
  set m : ℤ := ⌊y - α + 1⌋
  have hlo : (m : ℝ) < y - α + 1 := lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hyα_int m))
  have hhi : y - α + 1 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hfl_eq : ∀ z ∈ Ioo ((m : ℝ) + α - 1) ((m : ℝ) + α), ⌊z - α + 1⌋ = m := fun z hz ↦
    Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rcases lt_or_gt_of_ne (hy_int m) with hlt | hgt
  · have hopen : IsOpen (Ioo ((m : ℝ) + α - 1) ((m : ℝ) + α) ∩ Iio (m : ℝ)) :=
      isOpen_Ioo.inter isOpen_Iio
    have hymem : y ∈ Ioo ((m : ℝ) + α - 1) ((m : ℝ) + α) ∩ Iio (m : ℝ) :=
      ⟨⟨by linarith, by linarith⟩, hlt⟩
    have hcongr : alphaMod α =ᶠ[nhds y] fun z ↦ (m : ℝ) - z :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hymem) fun z hz ↦ by
        rw [alphaMod_of_ge_half hα0, hfl_eq z hz.1, abs_of_neg (sub_neg.mpr hz.2), neg_sub]
    refine ⟨(contDiffAt_const.sub contDiffAt_id).congr_of_eventuallyEq hcongr, ?_⟩
    have hd := ((hasDerivAt_const y (m : ℝ)).sub (hasDerivAt_id y)).congr_of_eventuallyEq hcongr
    rw [hd.deriv]; norm_num
  · have hopen : IsOpen (Ioo ((m : ℝ) + α - 1) ((m : ℝ) + α) ∩ Ioi (m : ℝ)) :=
      isOpen_Ioo.inter isOpen_Ioi
    have hymem : y ∈ Ioo ((m : ℝ) + α - 1) ((m : ℝ) + α) ∩ Ioi (m : ℝ) :=
      ⟨⟨by linarith, by linarith⟩, hgt⟩
    have hcongr : alphaMod α =ᶠ[nhds y] fun z ↦ z - (m : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hymem) fun z hz ↦ by
        rw [alphaMod_of_ge_half hα0, hfl_eq z hz.1, abs_of_pos (sub_pos.mpr hz.2)]
    refine ⟨(contDiffAt_id.sub contDiffAt_const).congr_of_eventuallyEq hcongr, ?_⟩
    have hd := ((hasDerivAt_id y).sub (hasDerivAt_const y (m : ℝ))).congr_of_eventuallyEq hcongr
    rw [hd.deriv]; norm_num

private lemma contDiffAt_alphaGaussMap_of_not_int {α y : ℝ} (hα0 : 1 / 2 ≤
    α) (hy_irr : Irrational y)
    (hyα_int : ∀ m : ℤ, y⁻¹ - α + 1 ≠ m) :
    ContDiffAt ℝ ⊤ (alphaGaussMap α) y ∧ deriv (alphaGaussMap α) y ≠ 0 := by
  have ⟨hmod_cd, hmod_d⟩ := contDiffAt_alphaMod_of_not_int' hα0
    (fun m h ↦ hy_irr.inv ⟨m, by simpa using h.symm⟩) hyα_int
  have hinv_cd : ContDiffAt ℝ ⊤ (fun z : ℝ ↦ z⁻¹) y := contDiffAt_id.inv hy_irr.ne_zero
  have hcomp_cd : ContDiffAt ℝ ⊤ (fun z : ℝ ↦ alphaMod α z⁻¹) y := hmod_cd.comp y hinv_cd
  have hcongr : alphaGaussMap α =ᶠ[nhds y] fun z : ℝ ↦ alphaMod α z⁻¹ :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hy_irr.ne_zero) fun z hz ↦ by
      rw [alphaGaussMap_of_ne_zero hz, alphaMod_of_ge_half hα0]
  have hd_mod : HasDerivAt (alphaMod α) (deriv (alphaMod α) y⁻¹) y⁻¹ :=
    (hmod_cd.differentiableAt (by simp)).hasDerivAt
  have hd_inv : HasDerivAt (fun z : ℝ ↦ z⁻¹) (-(y ^ 2)⁻¹) y := hasDerivAt_inv hy_irr.ne_zero
  have hd_comp := (hd_mod.comp y hd_inv).congr_of_eventuallyEq hcongr
  refine ⟨hcomp_cd.congr_of_eventuallyEq hcongr, ?_⟩
  rw [hd_comp.deriv]
  exact mul_ne_zero hmod_d (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hy_irr.ne_zero)))

private lemma contDiffAt_alphaOrbit_of_not_jump {α ν : ℝ} {K : ℕ} (hα0 : 1 / 2 ≤ α)
    (hν_irr : Irrational ν) (hν_mod : ∀ m : ℤ, ν - α + 1 ≠ m)
    (hjump : ∀ j < K, ∀ m : ℤ, (alphaOrbit α ν j)⁻¹ - α + 1 ≠ m) :
    ∀ j ≤ K, ContDiffAt ℝ ⊤ (fun z ↦ alphaOrbit α z j) ν ∧
      deriv (fun z ↦ alphaOrbit α z j) ν ≠ 0 := by
  intro j hj
  induction j with
  | zero =>
    simpa [alphaOrbit_zero] using contDiffAt_alphaMod_of_not_int' hα0
      (fun m h ↦ hν_irr ⟨m, by simpa using h.symm⟩) hν_mod
  | succ j ih =>
    obtain ⟨hj_cd, hj_d⟩ := ih (Nat.le_of_succ_le hj)
    have hstep := contDiffAt_alphaGaussMap_of_not_int hα0 (irrational_alphaOrbit hν_irr j)
      (hjump j (Nat.lt_of_succ_le hj))
    simp only [alphaOrbit_succ]
    refine ⟨hstep.1.comp ν hj_cd, ?_⟩
    have hd1 : HasDerivAt (alphaGaussMap α) (deriv (alphaGaussMap α) (alphaOrbit α ν j))
        (alphaOrbit α ν j) := (hstep.1.differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (fun z ↦ alphaOrbit α z j) (deriv (fun z ↦ alphaOrbit α z j) ν) ν :=
      (hj_cd.differentiableAt (by simp)).hasDerivAt
    have hcomp : deriv (fun z ↦ alphaGaussMap α (alphaOrbit α z j)) ν =
        deriv (alphaGaussMap α) (alphaOrbit α ν j) * deriv (fun z ↦ alphaOrbit α z j) ν :=
      (hd1.comp ν hd2).deriv
    rw [hcomp]
    exact mul_ne_zero hstep.2 hj_d

private lemma contDiffAt_alphaBeta_of_not_jump {α ν : ℝ} {K : ℕ} (hα0 : 1 / 2 ≤ α)
    (hν_irr : Irrational ν) (hν_mod : ∀ m : ℤ, ν - α + 1 ≠ m)
    (hjump : ∀ j < K, ∀ m : ℤ, (alphaOrbit α ν j)⁻¹ - α + 1 ≠ m) :
    ∀ j ≤ K, ContDiffAt ℝ ⊤ (fun z ↦ alphaBeta α z j) ν := by
  intro j hj
  induction j with
  | zero => simpa [alphaBeta_zero] using contDiffAt_const
  | succ j ih =>
    simpa [alphaBeta_succ] using (ih (Nat.le_of_succ_le hj)).mul
      (contDiffAt_alphaOrbit_of_not_jump hα0 hν_irr hν_mod hjump j (Nat.le_of_succ_le hj)).1

private lemma contDiffAt_brjunoPartialSum_of_not_jump {α ν : ℝ} {m : ℕ} (hα0 : 1 / 2 ≤ α)
    (hν_irr : Irrational ν) (hν_mod : ∀ m : ℤ, ν - α + 1 ≠ m)
    (hjump : ∀ j < m + 1, ∀ k : ℤ, (alphaOrbit α ν j)⁻¹ - α + 1 ≠ k) :
    ContDiffAt ℝ ⊤ (fun z ↦ brjunoPartialSum α z m) ν := by
  have hsum : ContDiffAt ℝ ⊤ (fun z ↦ ∑ j ∈ Finset.range (m + 1),
      alphaBeta α z j * (-Real.log (alphaOrbit α z j))) ν := by
    refine ContDiffAt.sum fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have horb := (contDiffAt_alphaOrbit_of_not_jump hα0 hν_irr hν_mod hjump j (by omega)).1
    have hbeta := contDiffAt_alphaBeta_of_not_jump hα0 hν_irr hν_mod hjump j (by omega)
    have hlog :=
      ((Real.contDiffAt_log.mpr (irrational_alphaOrbit hν_irr j).ne_zero).comp ν horb).neg
    exact hbeta.mul hlog
  simpa [brjunoPartialSum_def, one_div, Real.log_inv] using hsum

private lemma lipschitz_on_Icc_around {f : ℝ → ℝ} {ν r : ℝ} (hr : 0 < r)
    (hcd : ContDiffOn ℝ ⊤ f (Ioo (ν - 2 * r) (ν + 2 * r))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ Icc (ν - r) (ν + r), |f y - f ν| ≤ L * |y - ν| := by
  have hsub : Icc (ν - r) (ν + r) ⊆ Ioo (ν - 2 * r) (ν + 2 * r) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcont : ContinuousOn (deriv f) (Icc (ν - r) (ν + r)) :=
    (hcd.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono hsub
  obtain ⟨yM, _, hyM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hcont.norm
  refine ⟨‖deriv f yM‖, norm_nonneg _, fun y hy ↦ ?_⟩
  have hdiff : ∀ z ∈ Icc (ν - r) (ν + r), DifferentiableAt ℝ f z := fun z hz ↦
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hz))
  simpa [Real.norm_eq_abs] using
    (convex_Icc (ν - r) (ν + r)).norm_image_sub_le_of_norm_deriv_le
      hdiff (fun z hz ↦ hyM hz) ⟨by linarith, by linarith⟩ hy

private lemma mvt_abs_lower_around {f : ℝ → ℝ} {ν r d : ℝ} (hr : 0 < r)
    (hcd : ContDiffOn ℝ ⊤ f (Ioo (ν - 2 * r) (ν + 2 * r)))
    (hd : ∀ t ∈ Icc (ν - r) (ν + r), d ≤ |deriv f t|) :
    ∀ y ∈ Icc (ν - r) (ν + r), d * |y - ν| ≤ |f y - f ν| := by
  have hsub : Icc (ν - r) (ν + r) ⊆ Ioo (ν - 2 * r) (ν + 2 * r) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdiff : ∀ t ∈ Icc (ν - r) (ν + r), HasDerivAt f (deriv f t) t := fun t ht ↦
    ((hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds (hsub ht))).hasDerivAt
  intro y hy
  rcases lt_trichotomy y ν with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      (fun t ht ↦
        (hdiff t ⟨by linarith [hy.1, ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hdiff t ⟨by linarith [hy.1, ht.1], by linarith [ht.2]⟩)
    have hc_mem : c ∈ Icc (ν - r) (ν + r) := ⟨by linarith [hy.1, hc.1], by linarith [hc.2]⟩
    have hc_abs := hd c hc_mem
    rw [hslope, abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hlt.ne.symm)),
      abs_sub_comm (f ν) (f y), abs_sub_comm ν y] at hc_abs
    exact hc_abs
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hgt
      (fun t ht ↦
        (hdiff t ⟨by linarith [ht.1], by linarith [hy.2, ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hdiff t ⟨by linarith [ht.1], by linarith [hy.2, ht.2]⟩)
    have hc_mem : c ∈ Icc (ν - r) (ν + r) := ⟨by linarith [hc.1], by linarith [hy.2, hc.2]⟩
    have hc_abs := hd c hc_mem
    rw [hslope, abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hgt.ne.symm))] at hc_abs
    exact hc_abs

private lemma open_ball_around_of_mem_nhds {x : ℝ} {U : Set ℝ} (hU : U ∈ nhds x) :
    ∃ r : ℝ, 0 < r ∧ Ioo (x - r) (x + r) ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨r, hr, fun y hy ↦ hsub (by simpa [Real.dist_eq, abs_sub_lt_iff] using
    ⟨by linarith [hy.2], by linarith [hy.1]⟩)⟩

/-- **Corollary 5.2 (`\label{immediate}`, sharp repair)**: if $g < \alpha \le 1$,
$\nu - \alpha + 1 \notin \mathbb{Z}$, $x_j(\nu)^{-1} - \alpha + 1 \notin \mathbb{Z}$ for all
$j < K$ (non-jump / smoothness conditions on $A_\alpha^k$ at $\nu$), and $x_K(\nu) = g$, then $\nu$
is a local cusp-like minimum of $B_\alpha$. -/
theorem brjunoFun_cusp_min_of_orbit_eq_goldenInv {α ν : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1)
    (K : ℕ) (hν_mod : ∀ m : ℤ, ν - α + 1 ≠ m)
    (hjump : ∀ j < K, ∀ m : ℤ, (alphaOrbit α ν j)⁻¹ - α + 1 ≠ m)
    (hK : alphaOrbit α ν K = goldenInv) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in nhds ν,
      brjunoFun α ν + ENNReal.ofReal (c * Real.sqrt |x - ν|) ≤ brjunoFun α x := by
  have hν_irr : Irrational ν := irrational_of_alphaOrbit_irrational (hK ▸ irrational_goldenInv)
  have hhalf : 1 / 2 < α := one_half_lt_goldenInv.trans hα0
  have hBg_ne : brjunoFun α goldenInv ≠ ⊤ := brjunoFun_goldenInv_ne_top' hα0 hα1
  obtain ⟨c₀, hc₀, hcusp⟩ := brjunoFun_cusp_min_goldenInv hα0 hα1
  obtain ⟨hK_cd, hK_d⟩ := contDiffAt_alphaOrbit_of_not_jump hhalf.le hν_irr hν_mod hjump K le_rfl
  obtain ⟨U_K, hU_K_nhds, hU_K_cd⟩ := hK_cd.contDiffOn le_rfl fun _ ↦ rfl
  let orbK : ℝ → ℝ := fun z ↦ alphaOrbit α z K
  have hK_cont_d : ContinuousAt (deriv orbK) ν :=
    ((hU_K_cd.mono interior_subset).continuousOn_deriv_of_isOpen isOpen_interior
      (by simp)).continuousAt (interior_mem_nhds.mpr hU_K_nhds)
  have hK_d_nhds : ∀ᶠ z in nhds ν, |deriv orbK ν| / 2 ≤ |deriv orbK z| := by
    have hd_pos : 0 < ‖deriv orbK ν‖ := norm_pos_iff.mpr hK_d
    have hball := hK_cont_d.norm.eventually (Ioi_mem_nhds (half_lt_self hd_pos))
    exact hball.mono fun z hz ↦ le_of_lt (by simpa [Real.norm_eq_abs] using hz)
  have hK_mem_nhds : ∀ᶠ z in nhds ν, orbK z ∈ Ioo (0 : ℝ) 1 := by
    have hcont : ContinuousAt orbK ν := hK_cd.continuousAt
    rw [ContinuousAt, show orbK ν = goldenInv from hK] at hcont
    exact hcont.eventually (isOpen_Ioo.mem_nhds ⟨goldenInv_pos, goldenInv_lt_one⟩)
  cases K with
  | zero =>
    obtain ⟨r₂, hr₂, hsub_K⟩ := open_ball_around_of_mem_nhds
      (inter_mem (interior_mem_nhds.mpr hU_K_nhds) (inter_mem hK_d_nhds hK_mem_nhds))
    let r : ℝ := r₂ / 2
    have hr : 0 < r := half_pos hr₂
    have h2r : 2 * r = r₂ := by dsimp [r]; ring
    have hcd_r : ContDiffOn ℝ ⊤ orbK (Ioo (ν - 2 * r) (ν + 2 * r)) :=
      hU_K_cd.mono fun z hz ↦ interior_subset (hsub_K (h2r ▸ hz)).1
    have hd_r : ∀ t ∈ Icc (ν - r) (ν + r), |deriv orbK ν| / 2 ≤ |deriv orbK t| := fun t ht ↦
      (hsub_K ⟨by dsimp [r] at ht; linarith [ht.1, hr₂],
        by dsimp [r] at ht; linarith [ht.2, hr₂]⟩).2.1
    have hmvt := mvt_abs_lower_around hr hcd_r hd_r
    let d := |deriv orbK ν| / 2
    have hd_pos : 0 < d := half_pos (abs_pos.mpr hK_d)
    refine ⟨c₀ * Real.sqrt d, mul_pos hc₀ (Real.sqrt_pos.mpr hd_pos),
      Filter.eventually_of_mem (Ioo_mem_nhds (sub_lt_self ν hr) (lt_add_of_pos_right ν hr))
        fun z hz ↦ ?_⟩
    by_cases hz_irr : Irrational z
    · have hz_Icc : z ∈ Icc (ν - r) (ν + r) := ⟨hz.1.le, hz.2.le⟩
      have horb_mem : orbK z ∈ Ioo (0 : ℝ) 1 :=
        (hsub_K ⟨by dsimp [r] at hz; linarith [hz.1, hr₂],
          by dsimp [r] at hz; linarith [hz.2, hr₂]⟩).2.2
      have hsqrt_le : Real.sqrt (d * |z - ν|) ≤ Real.sqrt |orbK z - goldenInv| := by
        rw [← hK]; exact Real.sqrt_le_sqrt (hmvt z hz_Icc)
      have hsqrt_mul : Real.sqrt d * Real.sqrt |z - ν| ≤ Real.sqrt |orbK z - goldenInv| := by
        simpa [Real.sqrt_mul hd_pos.le] using hsqrt_le
      have hscale : c₀ * Real.sqrt d * Real.sqrt |z - ν| ≤ c₀ * Real.sqrt |orbK z - goldenInv| := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_mul hc₀.le
      have hBν_eq : brjunoFun α ν = brjunoFun α goldenInv := by
        rw [brjunoFun_alphaMod_eq hhalf hα1 ν, ← alphaOrbit_zero α ν, hK]
      have hBz_eq : brjunoFun α z = brjunoFun α (orbK z) := by
        rw [brjunoFun_alphaMod_eq hhalf hα1 z]; dsimp only [orbK]; rw [alphaOrbit_zero]
      rw [hBν_eq, hBz_eq]
      exact (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hscale)).trans (hcusp (orbK z) horb_mem)
    · rw [brjunoFun_of_not_irrational hz_irr]; exact le_top
  | succ m =>
    let FS : ℝ → ℝ := fun z ↦ brjunoPartialSum α z m
    let βS : ℝ → ℝ := fun z ↦ alphaBeta α z (m + 1)
    have hFS_cd := contDiffAt_brjunoPartialSum_of_not_jump hhalf.le hν_irr hν_mod hjump
    have hβS_cd := contDiffAt_alphaBeta_of_not_jump hhalf.le hν_irr hν_mod hjump (m + 1) le_rfl
    obtain ⟨U_F, hU_F_nhds, hU_F_cd⟩ := hFS_cd.contDiffOn le_rfl fun _ ↦ rfl
    obtain ⟨U_β, hU_β_nhds, hU_β_cd⟩ := hβS_cd.contDiffOn le_rfl fun _ ↦ rfl
    have hβν_pos : 0 < βS ν := alphaBeta_pos_of_orbit_ne_zero
      fun k _ ↦ (irrational_alphaOrbit hν_irr k).ne_zero
    have hβ_nhds : ∀ᶠ z in nhds ν, βS ν / 2 ≤ βS z :=
      (hβS_cd.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hβν_pos))).mono
        fun _ h ↦ le_of_lt h
    obtain ⟨r₂, hr₂, hsub⟩ := open_ball_around_of_mem_nhds
      (inter_mem (interior_mem_nhds.mpr hU_K_nhds)
        (inter_mem (interior_mem_nhds.mpr hU_F_nhds)
          (inter_mem (interior_mem_nhds.mpr hU_β_nhds)
            (inter_mem hK_d_nhds (inter_mem hK_mem_nhds hβ_nhds)))))
    let r : ℝ := r₂ / 2
    have hr : 0 < r := half_pos hr₂
    have h2r : 2 * r = r₂ := by dsimp [r]; ring
    have hcd_K : ContDiffOn ℝ ⊤ orbK (Ioo (ν - 2 * r) (ν + 2 * r)) :=
      hU_K_cd.mono fun z hz ↦ interior_subset (hsub (h2r ▸ hz)).1
    have hcd_F : ContDiffOn ℝ ⊤ FS (Ioo (ν - 2 * r) (ν + 2 * r)) :=
      hU_F_cd.mono fun z hz ↦ interior_subset (hsub (h2r ▸ hz)).2.1
    have hcd_β : ContDiffOn ℝ ⊤ βS (Ioo (ν - 2 * r) (ν + 2 * r)) :=
      hU_β_cd.mono fun z hz ↦ interior_subset (hsub (h2r ▸ hz)).2.2.1
    obtain ⟨LF, hLF, hF_lip⟩ := lipschitz_on_Icc_around hr hcd_F
    obtain ⟨Lβ, hLβ, hβ_lip⟩ := lipschitz_on_Icc_around hr hcd_β
    have hmvt := mvt_abs_lower_around hr hcd_K fun t ht ↦
      (hsub ⟨by dsimp [r] at ht; linarith [ht.1, hr₂],
        by dsimp [r] at ht; linarith [ht.2, hr₂]⟩).2.2.2.1
    let d := |deriv orbK ν| / 2
    have hd_pos : 0 < d := half_pos (abs_pos.mpr hK_d)
    let c₁ := (βS ν / 4) * (c₀ * Real.sqrt d)
    have hc₁_pos : 0 < c₁ := by positivity
    let C := (brjunoFun α goldenInv).toReal
    have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
    let M : ℝ := LF + Lβ * C + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min r ((c₁ / M) ^ 2)
    have hδ_pos : 0 < δ := lt_min hr (sq_pos_of_pos (div_pos hc₁_pos hM_pos))
    have hBν_eq : brjunoFun α ν =
        ENNReal.ofReal (FS ν) + ENNReal.ofReal (βS ν) * brjunoFun α goldenInv := by
      have h := brjunoFun_eq_partialSum_add_any hhalf hα1 hν_irr m
      rw [hK] at h; exact h
    have hBν_ne : brjunoFun α ν ≠ ⊤ := hBν_eq ▸ ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBg_ne⟩
    have hBν_real : (brjunoFun α ν).toReal = FS ν + βS ν * C := by
      rw [hBν_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBg_ne),
        ENNReal.toReal_ofReal (brjunoPartialSum_nonneg hhalf.le hα1 hν_irr m),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hβν_pos.le]
    refine ⟨c₁, hc₁_pos,
      Filter.eventually_of_mem (Ioo_mem_nhds (sub_lt_self ν hδ_pos) (lt_add_of_pos_right ν hδ_pos))
        fun z hz ↦ ?_⟩
    by_cases hz_irr : Irrational z
    · have hz_Icc : z ∈ Icc (ν - r) (ν + r) :=
        ⟨by linarith [hz.1, min_le_left r ((c₁ / M) ^ 2)],
         by linarith [hz.2, min_le_left r ((c₁ / M) ^ 2)]⟩
      have hz_r₂ : z ∈ Ioo (ν - r₂) (ν + r₂) :=
        ⟨by dsimp [r] at hz_Icc; linarith [hz_Icc.1, hr₂],
         by dsimp [r] at hz_Icc; linarith [hz_Icc.2, hr₂]⟩
      have hprop := hsub hz_r₂
      have horb_mem : orbK z ∈ Ioo (0 : ℝ) 1 := hprop.2.2.2.2.1
      have hβz_ge : βS ν / 2 ≤ βS z := hprop.2.2.2.2.2
      have hβz_pos : 0 < βS z := lt_of_lt_of_le (half_pos hβν_pos) hβz_ge
      have hBz_eq := brjunoFun_eq_partialSum_add_any hhalf hα1 hz_irr m
      change brjunoFun α z = ENNReal.ofReal (FS z) + ENNReal.ofReal (βS z) * brjunoFun α (orbK z)
        at hBz_eq
      by_cases htop : brjunoFun α (orbK z) = ⊤
      · rw [hBz_eq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hβz_pos).ne', add_top]
        exact le_top
      · have hBz_ne : brjunoFun α z ≠ ⊤ := hBz_eq ▸ ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop⟩
        have hBz_real : (brjunoFun α z).toReal = FS z + βS z * (brjunoFun α (orbK z)).toReal := by
          rw [hBz_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop),
            ENNReal.toReal_ofReal (brjunoPartialSum_nonneg hhalf.le hα1 hz_irr m),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hβz_pos.le]
        have hcusp_real : c₀ * Real.sqrt |orbK z - goldenInv| ≤
            (brjunoFun α (orbK z)).toReal - C := by
          have hc_mem := hcusp (orbK z) horb_mem
          rw [← ENNReal.ofReal_toReal hBg_ne, ← ENNReal.ofReal_toReal htop,
            ← ENNReal.ofReal_add ENNReal.toReal_nonneg
              (mul_nonneg hc₀.le (Real.sqrt_nonneg _)),
            ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hc_mem
          linarith
        have hsqrt_mul : Real.sqrt d * Real.sqrt |z - ν| ≤ Real.sqrt |orbK z - goldenInv| := by
          rw [← Real.sqrt_mul hd_pos.le, ← hK]; exact Real.sqrt_le_sqrt (hmvt z hz_Icc)
        have hterm2 : (2 * c₁) * Real.sqrt |z - ν| ≤
            βS z * ((brjunoFun α (orbK z)).toReal - C) := by
          have hstep1 : 2 * c₁ * Real.sqrt |z - ν| ≤
              (βS ν / 2) * (c₀ * Real.sqrt |orbK z - goldenInv|) := by
            calc 2 * c₁ * Real.sqrt |z - ν|
                = (βS ν / 2) * (c₀ * (Real.sqrt d * Real.sqrt |z - ν|)) := by dsimp [c₁]; ring
              _ ≤ (βS ν / 2) * (c₀ * Real.sqrt |orbK z - goldenInv|) := by gcongr
          exact hstep1.trans ((mul_le_mul_of_nonneg_right hβz_ge
            (mul_nonneg hc₀.le (Real.sqrt_nonneg _))).trans
            (mul_le_mul_of_nonneg_left hcusp_real hβz_pos.le))
        have hF_diff := (abs_sub_le_iff.mp (hF_lip z hz_Icc)).2
        have hβ_diff := (abs_sub_le_iff.mp (hβ_lip z hz_Icc)).2
        have hsqrt_bound : M * |z - ν| ≤ c₁ * Real.sqrt |z - ν| := by
          have hδ2 : δ ≤ (c₁ / M) ^ 2 := min_le_right _ _
          have hsq : Real.sqrt |z - ν| ≤ c₁ / M := Real.sqrt_le_iff.mpr ⟨by positivity,
            abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
          calc M * |z - ν| = M * Real.sqrt |z - ν| * Real.sqrt |z - ν| := by
                rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
            _ ≤ M * (c₁ / M) * Real.sqrt |z - ν| := by gcongr
            _ = c₁ * Real.sqrt |z - ν| := by field_simp [hM_pos.ne']
        have hterm3 : -(Lβ * C * |z - ν|) ≤ (βS z - βS ν) * C := by nlinarith
        have hreal_ineq : c₁ * Real.sqrt |z - ν| ≤
            (brjunoFun α z).toReal - (brjunoFun α ν).toReal := by
          rw [hBz_real, hBν_real]; nlinarith [abs_nonneg (z - ν)]
        rw [← ENNReal.ofReal_toReal hBν_ne, ← ENNReal.ofReal_toReal hBz_ne,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg
            (mul_nonneg hc₁_pos.le (Real.sqrt_nonneg _)),
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
        linarith
    · rw [brjunoFun_of_not_irrational hz_irr]; exact le_top

private lemma brjunoFun_ne_top_of_orbit_eq_goldenInv {α ν : ℝ} (hα0 : goldenInv < α)
    (hα1 : α ≤ 1) (K : ℕ) (hK : alphaOrbit α ν K = goldenInv) : brjunoFun α ν ≠ ⊤ := by
  have hν_irr : Irrational ν := irrational_of_alphaOrbit_irrational (hK ▸ irrational_goldenInv)
  have hhalf : 1 / 2 < α := one_half_lt_goldenInv.trans hα0
  have hBg_ne : brjunoFun α goldenInv ≠ ⊤ := brjunoFun_goldenInv_ne_top' hα0 hα1
  cases K with
  | zero =>
    rw [brjunoFun_alphaMod_eq hhalf hα1 ν, ← alphaOrbit_zero α ν, hK]
    exact hBg_ne
  | succ m =>
    have h := brjunoFun_eq_partialSum_add_any hhalf hα1 hν_irr m
    rw [hK] at h
    exact h ▸ ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBg_ne⟩

/-- Subtraction / `rpow` form of the repaired Corollary 5.2 cusp lower bound:
$c |x - \nu|^{1/2} \le B_\alpha(x) - B_\alpha(\nu)$ near $\nu$. -/
theorem brjunoFun_cusp_min_rpow_of_orbit_eq_goldenInv {α ν : ℝ} (hα0 : goldenInv < α)
    (hα1 : α ≤ 1) (K : ℕ) (hν_mod : ∀ m : ℤ, ν - α + 1 ≠ m)
    (hjump : ∀ j < K, ∀ m : ℤ, (alphaOrbit α ν j)⁻¹ - α + 1 ≠ m)
    (hK : alphaOrbit α ν K = goldenInv) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in nhds ν,
      ENNReal.ofReal (c * |x - ν| ^ (1 / 2 : ℝ)) ≤ brjunoFun α x - brjunoFun α ν := by
  obtain ⟨c, hc, hle⟩ := brjunoFun_cusp_min_of_orbit_eq_goldenInv hα0 hα1 K hν_mod hjump hK
  have hBν_ne := brjunoFun_ne_top_of_orbit_eq_goldenInv hα0 hα1 K hK
  refine ⟨c, hc, hle.mono fun x hx ↦ ?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact ENNReal.le_sub_of_add_le_left hBν_ne hx

/-- Local minimum conclusion under the sharp non-jump hypotheses of Corollary 5.2. -/
theorem isLocalMin_brjunoFun_of_orbit_eq_goldenInv {α ν : ℝ} (hα0 : goldenInv < α)
    (hα1 : α ≤ 1) (K : ℕ) (hν_mod : ∀ m : ℤ, ν - α + 1 ≠ m)
    (hjump : ∀ j < K, ∀ m : ℤ, (alphaOrbit α ν j)⁻¹ - α + 1 ≠ m)
    (hK : alphaOrbit α ν K = goldenInv) :
    IsLocalMin (brjunoFun α) ν := by
  obtain ⟨_, _, hle⟩ := brjunoFun_cusp_min_of_orbit_eq_goldenInv hα0 hα1 K hν_mod hjump hK
  exact hle.mono fun _ hx ↦ le_self_add.trans hx

private lemma alphaSign_eq_one_or_neg_one' (α x : ℝ) (n : ℕ) :
    alphaSign α x n = 1 ∨ alphaSign α x n = -1 := by
  cases n <;> simp only [alphaSign_zero, alphaSign_succ] <;> split_ifs <;> simp

private lemma alphaGaussMap_goldenInv_sq {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    alphaGaussMap α (goldenInv ^ 2) = goldenInv := by
  have hg2_pos : 0 < goldenInv ^ 2 := pow_pos goldenInv_pos 2
  have hinv : (goldenInv ^ 2)⁻¹ = 2 + goldenInv := by
    have hsq := goldenInv_sq
    exact (eq_inv_of_mul_eq_one_right (by linear_combination (1 + goldenInv) * hsq)).symm
  rw [alphaGaussMap_of_ne_zero hg2_pos.ne', hinv]
  have hfl : ⌊2 + goldenInv - α + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hα1, goldenInv_pos], by norm_num; linarith [hα0]⟩
  rw [hfl, Int.cast_ofNat, add_sub_cancel_left, abs_of_pos goldenInv_pos]

private lemma isNobleNumber_irrational {ν : ℝ} (hν : IsNobleNumber ν) : Irrational ν := by
  rw [isNobleNumber_iff] at hν
  rcases hν with ⟨k, hk⟩
  by_contra hnot
  simp only [Irrational, Set.mem_range, not_not] at hnot
  rcases hnot with ⟨q, rfl⟩
  have hrat_mod : ∃ r : ℚ, alphaMod 1 (q : ℝ) = (r : ℝ) := by
    simpa [alphaOrbit_zero] using alphaOrbit_rat_of_rat 1 q 0
  obtain ⟨r, hr⟩ := hrat_mod
  have hrat_it : ∀ m : ℕ, ∃ s : ℚ, (alphaGaussMap 1)^[m] (r : ℝ) = (s : ℝ) := by
    intro m; induction m with
    | zero => exact ⟨r, rfl⟩
    | succ m ih =>
      obtain ⟨s, hs⟩ := ih
      rw [Function.iterate_succ_apply', hs]
      by_cases hs0 : s = 0
      · exact ⟨0, by simp [hs0]⟩
      · have hs0' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0
        rw [alphaGaussMap_of_ne_zero hs0']
        set z : ℤ := ⌊(s : ℝ)⁻¹ - 1 + 1⌋
        rcases le_total 0 ((s : ℝ)⁻¹ - (z : ℝ)) with h | h
        · exact ⟨s⁻¹ - z, by rw [abs_of_nonneg h]; push_cast; rfl⟩
        · exact ⟨z - s⁻¹, by rw [abs_of_nonpos h]; push_cast; ring⟩
  obtain ⟨s, hs⟩ := hrat_it k
  rw [hr, hs] at hk
  exact irrational_goldenInv ⟨s, hk⟩

/-- Every noble number hits $g$ along its $\alpha$-continued fraction orbit for all
$\alpha \in (g, 1]$. -/
theorem exists_alphaOrbit_eq_goldenInv_of_isNobleNumber {α ν : ℝ} (hα0 : goldenInv < α)
    (hα1 : α ≤ 1) (hν : IsNobleNumber ν) :
    ∃ K : ℕ, alphaOrbit α ν K = goldenInv := by
  have hν_irr := isNobleNumber_irrational hν
  rw [isNobleNumber_iff] at hν
  rcases hν with ⟨M, hM⟩
  have hmod1_irr : Irrational (alphaMod 1 ν) := irrational_alphaMod hν_irr
  have hmod1_mem : 0 ≤ alphaMod 1 ν ∧ alphaMod 1 ν < 1 :=
    ⟨alphaMod_nonneg 1 ν, alphaMod_lt_of_gt_half' (by norm_num) ν⟩
  have horb1_mod : ∀ k : ℕ, alphaOrbit 1 (alphaMod 1 ν) k = alphaOrbit 1 ν k := by
    intro k; induction k with
    | zero =>
      rw [alphaOrbit_zero, alphaOrbit_zero, alphaMod_eq_self le_rfl hmod1_mem.1 hmod1_mem.2]
    | succ k ih => rw [alphaOrbit_succ, alphaOrbit_succ, ih]
  have horb1_tail : ∀ r : ℕ, alphaOrbit 1 ν (M + r) = goldenInv := by
    intro r; induction r with
    | zero =>
      rw [add_zero, ← horb1_mod M, alphaOrbit_eq_iterate le_rfl hmod1_mem.1 hmod1_mem.2, hM]
    | succ r ih =>
      rw [← add_assoc, alphaOrbit_succ, ih, alphaGaussMap_goldenInv goldenInv_lt_one le_rfl]
  have horb1_ge : ∀ m : ℕ, M ≤ m → alphaOrbit 1 ν m = goldenInv := fun m hm ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm; exact horb1_tail r
  have hm_ge : M + 1 ≤ mmyIndex α ν (M + 1) := (mmyIndex_strictMono α ν).id_le (M + 1)
  have hhalf_le := (one_half_lt_goldenInv.trans hα0).le
  rcases alphaSign_eq_one_or_neg_one' α ν (M + 1) with hs | hs
  · refine ⟨M + 1, ?_⟩
    rw [(mmyIndex_invariant_of_sign_one hhalf_le hα1 hν_irr (M + 1) hs).1]
    exact horb1_ge _ (by omega)
  · refine ⟨M + 2, ?_⟩
    have hinv := mmyIndex_invariant_of_sign_neg_one hhalf_le hα1 hν_irr (M + 1) hs
    have horb_g2 : alphaOrbit α ν (M + 1) = goldenInv ^ 2 := by
      rw [hinv.2.2.2.1, horb1_ge _ (by omega), one_sub_goldenInv]
    rw [alphaOrbit_succ, horb_g2, alphaGaussMap_goldenInv_sq hα0 hα1]

/-- **Corollary 5.2 (rational-$\alpha$ unconditional form)**: for every rational
$q \in \mathbb{Q} \cap (g, 1]$ and every noble number $\nu$, $\nu$ is a local cusp-like minimum of
$B_q$. -/
theorem brjunoFun_cusp_min_rat_of_isNobleNumber (q : ℚ) (hq0 : goldenInv < (q : ℝ))
    (hq1 : (q : ℝ) ≤ 1) {ν : ℝ} (hν : IsNobleNumber ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in nhds ν,
      brjunoFun (q : ℝ) ν + ENNReal.ofReal (c * Real.sqrt |x - ν|) ≤ brjunoFun (q : ℝ) x := by
  have hν_irr := isNobleNumber_irrational hν
  obtain ⟨K, hK⟩ := exists_alphaOrbit_eq_goldenInv_of_isNobleNumber hq0 hq1 hν
  refine brjunoFun_cusp_min_of_orbit_eq_goldenInv hq0 hq1 K ?_ ?_ hK
  · intro m heq; exact hν_irr ⟨q + m - 1, by push_cast; rw [← heq]; ring⟩
  · intro j _ m heq
    exact (irrational_alphaOrbit hν_irr j).inv ⟨q + m - 1, by push_cast; rw [← heq]; ring⟩

/-- Every noble number $\nu$ is a local minimum of $B_q$ for all $q \in \mathbb{Q} \cap (g, 1]$. -/
theorem isLocalMin_brjunoFun_rat_of_isNobleNumber (q : ℚ) (hq0 : goldenInv < (q : ℝ))
    (hq1 : (q : ℝ) ≤ 1) {ν : ℝ} (hν : IsNobleNumber ν) :
    IsLocalMin (brjunoFun (q : ℝ)) ν := by
  obtain ⟨_, _, hle⟩ := brjunoFun_cusp_min_rat_of_isNobleNumber q hq0 hq1 hν
  exact hle.mono fun _ hx ↦ le_self_add.trans hx

/-- **Corollary 5.2 (explicit example $\nu = g^2$)**: for every $\alpha \in (g, 1]$, $g^2$ is a
local cusp-like minimum of $B_\alpha$. -/
theorem brjunoFun_cusp_min_goldenInv_sq {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in nhds (goldenInv ^ 2),
      brjunoFun α (goldenInv ^ 2) + ENNReal.ofReal (c * Real.sqrt |x - goldenInv ^ 2|) ≤
        brjunoFun α x := by
  have hhalf : 1 / 2 < α := one_half_lt_goldenInv.trans hα0
  have hg2_pos : 0 < goldenInv ^ 2 := sq_pos_of_pos goldenInv_pos
  have hg2_lt : goldenInv ^ 2 < α := goldenInv_sq_lt_one_half.trans hhalf
  have hinv : (goldenInv ^ 2)⁻¹ = 2 + goldenInv := by
    have hsq := goldenInv_sq
    exact (eq_inv_of_mul_eq_one_right (by linear_combination (1 + goldenInv) * hsq)).symm
  refine brjunoFun_cusp_min_of_orbit_eq_goldenInv hα0 hα1 1 ?_ ?_ ?_
  · intro m heq
    have hm_gt : (0 : ℝ) < m := by linarith
    have hm_lt : (m : ℝ) < 1 := by linarith
    have hm0 : (0 : ℤ) < m := by exact_mod_cast hm_gt
    have hm1 : m < (1 : ℤ) := by exact_mod_cast hm_lt
    omega
  · intro j hj m heq
    obtain rfl : j = 0 := by omega
    rw [alphaOrbit_zero, alphaMod_eq_self hα1 hg2_pos.le hg2_lt, hinv] at heq
    have hm_gt : (2 : ℝ) < m := by linarith [goldenInv_pos, hα1]
    have hm_lt : (m : ℝ) < 3 := by linarith [hα0]
    have hm2 : (2 : ℤ) < m := by exact_mod_cast hm_gt
    have hm3 : m < (3 : ℤ) := by exact_mod_cast hm_lt
    omega
  · rw [alphaOrbit_succ, alphaOrbit_zero, alphaMod_eq_self hα1 hg2_pos.le hg2_lt,
      alphaGaussMap_goldenInv_sq hα0 hα1]

/-- **Corollary 5.2 (explicit example $\nu = g^2$)**: for every $\alpha \in (g, 1]$, $g^2$ is a
local minimum of $B_\alpha$. -/
theorem isLocalMin_brjunoFun_goldenInv_sq {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    IsLocalMin (brjunoFun α) (goldenInv ^ 2) := by
  obtain ⟨_, _, hle⟩ := brjunoFun_cusp_min_goldenInv_sq hα0 hα1
  exact hle.mono fun _ hx ↦ le_self_add.trans hx

end Corollary52Repair

end Papers.arxiv_2401_17679
