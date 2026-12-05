module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idan Sorin, Michael Tulchinsky, "Infinite
   Bifurcations in Thomas system", arXiv:2408.09525 (v1), https://arxiv.org/abs/2408.09525v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2408_09525.GlobalStability
public import Papers.arxiv_2408_09525.HopfBifurcations

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Supercritical Pitchfork and Infinite Double Saddle-Node Bifurcations (`0 < b < 1`)

Formalization of §2.2 (`The case b < 1`, `main.tex:114–130`) of Sorin and Tulchinsky,
`arXiv:2408.09525v1`, unified with the Hopf threshold sequence from `HopfBifurcations`:

1. **Supercritical pitchfork at `b = 1` (`main.tex:116–120`)**:
   - Local normal-form pitchfork unfolding (`thomas_pitchfork_at_one`, wired to
     `Bifurcation.exists_pitchfork_subcritical` as `b` decreases below `1`) and global branch
     `pitchforkRoot b ∈ Ioo 0 π` for every `b ∈ Ioo 0 1`.
   - Exact cubic Taylor bounds on `Real.sinc` (`one_sub_sinc_div_sq_bounds`), proving
     `(1 - Real.sinc x) / (x ^ 2 / 6) → 1` as `x → 0` and the pitchfork scaling
     `pitchforkRoot b / √(6 * (1 - b)) → 1` as `b → 1⁻` (`main.tex:116`).
   - **Sign repair on `main.tex:120`**: public counterexample
     `not_re_thomasEig1_neg_iff_sub_cos_div_two` (at `x* = 5π / 6`, `b = sin x* / x* ∈ (0, 1)`) to
     the prose typo `-(sin(x*)/x* - cos(x*)/2) < 0`, paired with a non-vacuity witness and
     the sharp equivalence `(thomasEig1 b (Real.cos x*)).re < 0 ↔ -(Real.sin x* / x* +
     Real.cos x* / 2) < 0`.
   - Exact stability dichotomy along the pitchfork branches: Hurwitz local exponential stability
     (`ODE.IsLocallyExpStable`) for `x* ∈ Ioo 0 (hopfRoot 0)` (`b ∈ Ioo (hopfParam 0) 1`) and
     Lyapunov instability (`¬ ODE.IsLyapunovStable`) for `x* ∈ Ioo (hopfRoot 0) π`
     (`b ∈ Ioo 0 (hopfParam 0)`).
2. **Infinite double saddle-node bifurcations and lobe stability (`main.tex:120–129`)**:
   - In every positive lobe `[2(k+1)π, (2(k+1)+1)π]` (`k : ℕ`), `Real.sinc` attains a unique
     critical point and strict global maximum `sincMaxLobe k ∈ (2(k+1)π, 2(k+1)π + π/2)` with
     positive critical value `saddleNodeParam k = Real.sinc (sincMaxLobe k) =
     Real.cos (sincMaxLobe k) = 1 / √(1 + sincMaxLobe k ^ 2)` (`saddleNodeParam 0 ∈ (1/9, 1/6)`
     enclosing `b ≈ 0.128`, `StrictAnti saddleNodeParam`, `saddleNodeParam k → 0`).
   - Wiring of `(saddleNodeParam k, ± sincMaxLobe k)` to `Bifurcation.exists_saddleNode_subcritical`
     (`thomas_double_saddleNode_at_lobe`).
   - Global 4-equilibrium lobe structure for every `b ∈ Ioo 0 (saddleNodeParam k)`: unique inner
     root `innerLobeRoot k b ∈ (2(k+1)π, sincMaxLobe k)` (`λ₀ > 0`, Lyapunov unstable) and unique
     outer root `outerLobeRoot k b ∈ (sincMaxLobe k, (2(k+1)+1)π)` (`λ₀ < 0`, locally exponentially
     stable for `b ∈ Ioo (hopfParam (k + 1)) (saddleNodeParam k)` and Lyapunov unstable past the
     `(k + 1)`-th Hopf bifurcation `b ∈ Ioo 0 (hopfParam (k + 1))`).
   - Unbounded growth of the number of distinct diagonal equilibria (`≥ 4 * N + 7` for
     `b ∈ Ioo 0 (saddleNodeParam N)`).

## Main declarations

- `Papers.arxiv_2408_09525.thomasScalarEq`, `Papers.arxiv_2408_09525.thomas_pitchfork_at_one`
- `Papers.arxiv_2408_09525.pitchforkRoot`,
  `Papers.arxiv_2408_09525.tendsto_sinc_taylor_at_zero`,
  `Papers.arxiv_2408_09525.tendsto_pitchforkRoot_div_sqrt`
- `Papers.arxiv_2408_09525.not_re_thomasEig1_neg_iff_sub_cos_div_two`,
  `Papers.arxiv_2408_09525.re_thomasEig1_neg_iff_add_cos_div_two`
- `Papers.arxiv_2408_09525.isLocallyExpStable_thomasDiag_of_mem_Ioo_hopfRoot_zero`,
  `Papers.arxiv_2408_09525.not_isLyapunovStable_thomasDiag_of_mem_Ioo_hopfRoot_zero_pi`
- `Papers.arxiv_2408_09525.sincMaxLobe`, `Papers.arxiv_2408_09525.saddleNodeParam`,
  `Papers.arxiv_2408_09525.strictAnti_saddleNodeParam`,
  `Papers.arxiv_2408_09525.tendsto_saddleNodeParam_atTop`,
  `Papers.arxiv_2408_09525.thomas_double_saddleNode_at_lobe`
- `Papers.arxiv_2408_09525.innerLobeRoot`, `Papers.arxiv_2408_09525.outerLobeRoot`,
  `Papers.arxiv_2408_09525.lobe_four_equilibria_and_stability`,
  `Papers.arxiv_2408_09525.exists_finset_diagonal_equilibria_card_ge`

## Source correspondence

- `main.tex` (`arXiv:2408.09525v1`):
  - `§2.2` (`main.tex:116–120`): `thomas_pitchfork_at_one`, `pitchforkRoot`,
    `tendsto_sinc_taylor_at_zero`, `tendsto_pitchforkRoot_div_sqrt`,
    `re_thomasEig1_neg_iff_add_cos_div_two`,
    `isLocallyExpStable_thomasDiag_of_mem_Ioo_hopfRoot_zero`.
  - `§2.2` & Figure 1 (`main.tex:120–129`): `sincMaxLobe`, `saddleNodeParam`,
    `saddleNodeParam_zero_mem_Ioo`, `thomas_double_saddleNode_at_lobe`,
    `lobe_four_equilibria_and_stability`, `exists_finset_diagonal_equilibria_card_ge`.

## Formalization Notes

- `main.tex:120` writes `-(b + c/2) < 0` iff `-(sin(x*)/x* - cos(x*)/2) < 0` (flipping the `+` sign
  before `cos(x*)/2`, whereas `main.tex:138` uses the intended `b = -c/2`; note `main.tex:116` also
  has a display typo `bx ≈ x + x^3/6` immediately followed by the intended `x ≈ ±√(6(1-b))`).
  Refuted at `x* = 5π/6` by `not_re_thomasEig1_neg_iff_sub_cos_div_two` and repaired by
  `re_thomasEig1_neg_iff_add_cos_div_two`. Documented in `README.md#formalization-notes`.
-/

public section

open Bifurcation Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2408_09525

/-! ### 1. Scalar Diagonal Equilibrium Equation and `sinc` Numerator Derivative -/

/-- Scalar bifurcation function `f(b, x) = sin x - b x` governing diagonal equilibria `thomasDiag x`
(`Eq. (2)`, `main.tex:63`). -/
noncomputable def thomasScalarEq (p : ℝ × ℝ) : ℝ :=
  Real.sin p.2 - p.1 * p.2

theorem thomasScalarEq_def (p : ℝ × ℝ) :
    thomasScalarEq p = Real.sin p.2 - p.1 * p.2 := by rfl

@[simp, grind =]
theorem thomasScalarEq_apply (b x : ℝ) :
    thomasScalarEq (b, x) = Real.sin x - b * x := by rfl

theorem thomasField_thomasDiag_eq_zero_iff_thomasScalarEq (b x : ℝ) :
    thomasField b (thomasDiag x) = 0 ↔ thomasScalarEq (b, x) = 0 := by
  rw [thomasField_thomasDiag_eq_zero_iff, thomasScalarEq_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem thomasScalarEq_eq_zero_iff_sinc {b x : ℝ} (hx : x ≠ 0) :
    thomasScalarEq (b, x) = 0 ↔ Real.sinc x = b := by
  rw [thomasScalarEq_apply, Real.sinc_of_ne_zero hx, div_eq_iff hx]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Numerator `x * cos x - sin x` of `deriv Real.sinc x = (x * cos x - sin x) / x²`. -/
noncomputable def sincDerivNum (x : ℝ) : ℝ :=
  x * Real.cos x - Real.sin x

theorem sincDerivNum_def (x : ℝ) :
    sincDerivNum x = x * Real.cos x - Real.sin x := by rfl

private lemma hasDerivAt_sincDerivNum (x : ℝ) :
    HasDerivAt sincDerivNum (-x * Real.sin x) x := by
  have h1 := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
  have h2 := h1.sub (Real.hasDerivAt_sin x)
  exact h2.congr_deriv (by dsimp; ring)

private lemma hasDerivAt_sinc_of_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.sinc (sincDerivNum x / x ^ 2) x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ Real.sin y / y) (sincDerivNum x / x ^ 2) x := by
    have hd := (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx
    exact hd.congr_deriv (by simp [sincDerivNum_def]; ring)
  have heq : (fun y : ℝ ↦ Real.sin y / y) =ᶠ[𝓝 x] Real.sinc := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (Real.sinc_of_ne_zero hy).symm
  exact hdiv.congr_of_eventuallyEq heq.symm

private lemma strictAntiOn_sincDerivNum_lobe (k : ℕ) :
    StrictAntiOn sincDerivNum
      (Icc (2 * (k : ℝ) * Real.pi) (2 * (k : ℝ) * Real.pi + Real.pi)) := by
  have hcont : ContinuousOn sincDerivNum
      (Icc (2 * (k : ℝ) * Real.pi) (2 * (k : ℝ) * Real.pi + Real.pi)) := by
    rw [funext sincDerivNum_def]; fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_sincDerivNum x).deriv]
  have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx_pos : 0 < x := by nlinarith [hx.1]
  let y : ℝ := x - 2 * (k : ℝ) * Real.pi
  have hshift : x = y + (k : ℝ) * (2 * Real.pi) := by dsimp [y]; ring
  have hsin_pos : 0 < Real.sin x := by
    rw [hshift, Real.sin_add_nat_mul_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by dsimp [y]; linarith [hx.1])
      (by dsimp [y]; linarith [hx.2])
  nlinarith

private lemma sincDerivNum_neg_on_first_lobe {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    sincDerivNum x < 0 := by
  have hanti := strictAntiOn_sincDerivNum_lobe 0
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add] at hanti
  have hlt := hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  simpa [sincDerivNum_def] using hlt

private lemma strictAntiOn_sinc_zero_pi : StrictAntiOn Real.sinc (Icc 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) Real.continuous_sinc.continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_sinc_of_ne hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos (sincDerivNum_neg_on_first_lobe hx) (sq_pos_of_pos hx.1)

/-! ### 2. Supercritical Pitchfork Bifurcation at `b = 1` and Taylor Asymptotics (`§2.2`) -/

/-- **Local Normal-Form Pitchfork Unfolding at `(b, x) = (1, 0)` (`main.tex:116–120`)**: wired to
`Bifurcation.exists_pitchfork_subcritical` (1-to-3 symmetric equilibrium branching as `b` decreases
below `1`, with curve second derivative `μ''(0) = -1 / 3 < 0`). -/
theorem thomas_pitchfork_at_one :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      ∃ bCurve : ℝ → ℝ, ContDiffOn ℝ (2 : ℕ∞) bCurve (Ioo (-ε) ε) ∧
        bCurve 0 = 1 ∧ deriv bCurve 0 = 0 ∧ deriv (deriv bCurve) 0 = -1 / 3 ∧
        (∀ x ∈ Ioo (-ε) ε, x ≠ 0 → bCurve x < 1) ∧
        (∀ b ∈ Ico 1 (1 + η), {x ∈ Ioo (-ε) ε | thomasField b (thomasDiag x) = 0} = {0}) ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ b ∈ Ioo (1 - η₀) 1, ∃ xPos ∈ Ioo 0 ε,
          {x ∈ Ioo (-ε) ε | thomasField b (thomasDiag x) = 0} = {0, -xPos, xPos}) := by
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞ω) thomasScalarEq := by
    change ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ ↦ Real.sin p.2 - p.1 * p.2
    fun_prop
  have hf_slice : ∀ b : ℝ, (fun u : ℝ ↦ thomasScalarEq (b, u)) = fun u ↦ Real.sin u - b * u :=
    fun _ ↦ rfl
  have hd1_b : ∀ b : ℝ, deriv (fun u ↦ thomasScalarEq (b, u)) = fun u ↦ Real.cos u - b := by
    intro b; ext u
    rw [hf_slice]
    exact (((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).const_mul b)).congr_deriv
      (by ring)).deriv
  have hd1_0 : deriv (fun u ↦ thomasScalarEq (1, u)) 0 = 0 := by
    rw [hd1_b]; simp
  have htrans_val : deriv (fun b ↦ deriv (fun u ↦ thomasScalarEq (b, u)) 0) 1 = -1 := by
    have hfun : (fun b ↦ deriv (fun u ↦ thomasScalarEq (b, u)) 0) = fun b ↦ 1 - b := by
      ext b; rw [hd1_b]; simp
    rw [hfun]; simp
  have hd2_1 : deriv (deriv (fun u ↦ thomasScalarEq (1, u))) = fun u ↦ -Real.sin u := by
    ext u
    rw [hd1_b]; simp
  have huu0 : deriv (deriv (fun u ↦ thomasScalarEq (1, u))) 0 = 0 := by
    rw [hd2_1]; simp
  have huuu_val : iteratedDeriv 3 (fun u ↦ thomasScalarEq (1, u)) 0 = -1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2_1]; simp
  have hpitch : -iteratedDeriv 3 (fun u ↦ thomasScalarEq (1, u)) 0 /
      (3 * deriv (fun b ↦ deriv (fun u ↦ thomasScalarEq (b, u)) 0) 1) < 0 := by
    rw [huuu_val, htrans_val]; norm_num
  obtain ⟨ε, hε, η, hη, -, bCurve, hbC, hbC0, hdb1, hdb2, -, hb_lt, htriv, ⟨η₀, hη₀, htwo⟩⟩ :=
    Bifurcation.exists_pitchfork_subcritical (Ω := Set.univ) (μ₀ := 1) (k := 2)
      isOpen_univ (mem_univ _) le_rfl (hf_cd.of_le le_top).contDiffOn
      (fun b _ ↦ by simp [thomasScalarEq_apply]) hd1_0 (by rw [htrans_val]; norm_num) huu0 hpitch
  rw [huuu_val, htrans_val] at hdb2
  have hdb2' : deriv (deriv bCurve) 0 = -1 / 3 := by linarith
  refine ⟨ε, hε, η, hη, bCurve, hbC, hbC0, hdb1, hdb2', hb_lt, ?_, ⟨η₀, hη₀, ?_⟩⟩
  · intro b hb
    simpa only [thomasField_thomasDiag_eq_zero_iff_thomasScalarEq] using htriv b hb
  · intro b hb
    obtain ⟨u₁, hu₁, u₂, hu₂, hset⟩ := htwo b hb
    have hodd : ∀ u ∈ Ioo (-ε) ε, thomasScalarEq (b, -u) = -thomasScalarEq (b, u) := fun u _ ↦ by
      simp [thomasScalarEq_apply, Real.sin_neg]; ring
    have hsym := Bifurcation.pitchfork_roots_neg_eq_of_odd hodd hset
    refine ⟨u₂, hu₂, ?_⟩
    rw [← hsym]
    simpa only [thomasField_thomasDiag_eq_zero_iff_thomasScalarEq] using hset

/-- For every `b ∈ Ioo 0 1`, there exists a unique positive diagonal equilibrium coordinate
`x* ∈ Ioo 0 π` solving `thomasField b (thomasDiag x*) = 0`. -/
theorem existsUnique_pitchforkRoot {b : ℝ} (hb : b ∈ Ioo 0 1) :
    ∃! x : ℝ, x ∈ Ioo 0 Real.pi ∧ thomasField b (thomasDiag x) = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs0 : Real.sinc 0 = 1 := Real.sinc_zero
  have hspi : Real.sinc Real.pi = 0 := by
    rw [Real.sinc_of_ne_zero hpi.ne', Real.sin_pi, zero_div]
  have hmem : b ∈ Real.sinc '' Icc 0 Real.pi := by
    have hivt := intermediate_value_Icc' hpi.le Real.continuous_sinc.continuousOn
    rw [hspi, hs0] at hivt
    exact hivt ⟨hb.1.le, hb.2.le⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_eq⟩ := hmem
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_Icc.1 fun h ↦ by
    rw [← h, hs0] at hx₀_eq; linarith [hb.2]
  have hx₀_lt : x₀ < Real.pi := lt_of_le_of_ne hx₀_Icc.2 fun h ↦ by
    rw [h, hspi] at hx₀_eq; linarith [hb.1]
  have hx₀_sol : thomasField b (thomasDiag x₀) = 0 := by
    rwa [thomasField_thomasDiag_eq_zero_iff_thomasScalarEq,
      thomasScalarEq_eq_zero_iff_sinc hx₀_pos.ne']
  refine ⟨x₀, ⟨⟨hx₀_pos, hx₀_lt⟩, hx₀_sol⟩, fun y ⟨hy_Ioo, hy_sol⟩ ↦ ?_⟩
  have hy_eq : Real.sinc y = b :=
    (thomasScalarEq_eq_zero_iff_sinc hy_Ioo.1.ne').mp
      ((thomasField_thomasDiag_eq_zero_iff_thomasScalarEq b y).mp hy_sol)
  exact strictAntiOn_sinc_zero_pi.injOn ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩ hx₀_Icc (hy_eq.trans hx₀_eq.symm)

/-- The primary positive diagonal equilibrium branch `pitchforkRoot b ∈ (0, π)` for `b ∈ (0, 1)`
(`0` outside `(0, 1)`). -/
noncomputable def pitchforkRoot (b : ℝ) : ℝ := by
  classical
  exact if hb : b ∈ Ioo 0 1 then Classical.choose (existsUnique_pitchforkRoot hb) else 0

theorem pitchforkRoot_eq_zero_of_notMem {b : ℝ} (hb : b ∉ Ioo 0 1) :
    pitchforkRoot b = 0 := by
  dsimp only [pitchforkRoot]
  split
  · next h => exact absurd h hb
  · rfl

theorem pitchforkRoot_spec {b : ℝ} (hb : b ∈ Ioo 0 1) :
    pitchforkRoot b ∈ Ioo 0 Real.pi ∧ thomasField b (thomasDiag (pitchforkRoot b)) = 0 ∧
      thomasField b (-thomasDiag (pitchforkRoot b)) = 0 := by
  have hdef : pitchforkRoot b = Classical.choose (existsUnique_pitchforkRoot hb) := by
    dsimp only [pitchforkRoot]
    split
    · rfl
    · next h => exact absurd hb h
  obtain ⟨hIoo, hsol⟩ := (Classical.choose_spec (existsUnique_pitchforkRoot hb)).1
  rw [← hdef] at hIoo hsol
  exact ⟨hIoo, hsol, by rw [thomasField_neg, hsol, neg_zero]⟩

theorem sinc_pitchforkRoot {b : ℝ} (hb : b ∈ Ioo 0 1) :
    Real.sinc (pitchforkRoot b) = b := by
  obtain ⟨hIoo, hsol, -⟩ := pitchforkRoot_spec hb
  exact (thomasScalarEq_eq_zero_iff_sinc hIoo.1.ne').mp
    ((thomasField_thomasDiag_eq_zero_iff_thomasScalarEq b (pitchforkRoot b)).mp hsol)

private lemma sin_alternating_bounds_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x ∧ Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have h1 : ∀ t ≥ (0 : ℝ), 0 ≤ t - Real.sin t := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u - Real.sin u) (1 - Real.cos s) s :=
      fun s ↦ (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
    have hm : MonotoneOn (fun s : ℝ ↦ s - Real.sin s) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s _ ↦ by
        rw [(hd s).deriv]
        linarith [Real.cos_le_one s]
    simpa using hm h0_mem ht ht
  have h2 : ∀ t ≥ (0 : ℝ), 0 ≤ t ^ 2 / 2 - (1 - Real.cos t) := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - (1 - Real.cos u))
        (s - Real.sin s) s := fun s ↦ by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s :=
        ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by push_cast; ring)
      have hc : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin s) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)
      exact hsq.sub hc
    have hm : MonotoneOn (fun u : ℝ ↦ u ^ 2 / 2 - (1 - Real.cos u)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ by
        rw [(hd s).deriv]; exact h1 s (interior_subset hs)
    simpa using hm h0_mem ht ht
  have h3 : ∀ t ≥ (0 : ℝ), 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.sin u - (u - u ^ 3 / 6))
        (s ^ 2 / 2 - (1 - Real.cos s)) s := fun s ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6) (1 - s ^ 2 / 2) s := by
        have hc3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (s ^ 2 / 2) s :=
          ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by push_cast; ring)
        exact (hasDerivAt_id s).sub hc3
      exact ((Real.hasDerivAt_sin s).sub hp).congr_deriv (by ring)
    have hm : MonotoneOn (fun u : ℝ ↦ Real.sin u - (u - u ^ 3 / 6)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ by
        rw [(hd s).deriv]; exact h2 s (interior_subset hs)
    simpa using hm h0_mem ht ht
  have h4 : ∀ t ≥ (0 : ℝ), 0 ≤ t ^ 4 / 24 - (t ^ 2 / 2 - (1 - Real.cos t)) := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 4 / 24 - (u ^ 2 / 2 - (1 - Real.cos u)))
        (Real.sin s - (s - s ^ 3 / 6)) s := fun s ↦ by
      have hp4 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 24) (s ^ 3 / 6) s :=
        ((hasDerivAt_pow 4 s).div_const 24).congr_deriv (by push_cast; ring)
      have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - (1 - Real.cos u)) (s - Real.sin s) s := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s :=
          ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by push_cast; ring)
        have hc : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin s) s :=
          ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)
        exact hsq.sub hc
      exact (hp4.sub hp2).congr_deriv (by ring)
    have hm : MonotoneOn (fun u : ℝ ↦ u ^ 4 / 24 - (u ^ 2 / 2 - (1 - Real.cos u))) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ by
        rw [(hd s).deriv]; exact h3 s (interior_subset hs)
    simpa using hm h0_mem ht ht
  have h5 : 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := by
    have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
        (s ^ 4 / 24 - (s ^ 2 / 2 - (1 - Real.cos s))) s := fun s ↦ by
      have hp5 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - s ^ 2 / 2 + s ^ 4 / 24) s := by
        have hc3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (s ^ 2 / 2) s :=
          ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by push_cast; ring)
        have hc5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 120) (s ^ 4 / 24) s :=
          ((hasDerivAt_pow 5 s).div_const 120).congr_deriv (by push_cast; ring)
        exact ((hasDerivAt_id s).sub hc3).add hc5
      exact (hp5.sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)
    have hm : MonotoneOn (fun u : ℝ ↦ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ by
        rw [(hd s).deriv]; exact h4 s (interior_subset hs)
    simpa using hm h0_mem hx hx
  exact ⟨by linarith [h3 x hx], by linarith⟩

/-- Two-sided explicit Taylor remainder bounds for `Real.sinc`: for every `x ≠ 0`,
`1 - x ^ 2 / 20 ≤ (1 - Real.sinc x) / (x ^ 2 / 6) ≤ 1`. -/
theorem one_sub_sinc_div_sq_bounds {x : ℝ} (hx : x ≠ 0) :
    1 - x ^ 2 / 20 ≤ (1 - Real.sinc x) / (x ^ 2 / 6) ∧
      (1 - Real.sinc x) / (x ^ 2 / 6) ≤ 1 := by
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have hsinc_eq : Real.sinc x = Real.sinc |x| := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.sinc_neg]
  obtain ⟨hlo, hhi⟩ := sin_alternating_bounds_nonneg habs_pos.le
  rw [hsinc_eq, Real.sinc_of_ne_zero habs_pos.ne']
  have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hpos6 : 0 < x ^ 2 / 6 := by positivity
  have hmul : |x| * (1 - Real.sin |x| / |x|) = |x| - Real.sin |x| := by
    field_simp [habs_pos.ne']
  constructor
  · rw [le_div_iff₀ hpos6]
    refine le_of_mul_le_mul_left ?_ habs_pos
    rw [hmul, hsq]
    linarith [hhi]
  · rw [div_le_iff₀ hpos6, one_mul]
    refine le_of_mul_le_mul_left ?_ habs_pos
    rw [hmul, hsq]
    linarith [hlo]

/-- Cubic Taylor limit `(1 - Real.sinc x) / (x ^ 2 / 6) → 1` as `x → 0` (`x ≠ 0`,
`main.tex:116`). -/
theorem tendsto_sinc_taylor_at_zero :
    Tendsto (fun x : ℝ ↦ (1 - Real.sinc x) / (x ^ 2 / 6)) (𝓝[≠] 0) (𝓝 1) := by
  have hlo : Tendsto (fun x : ℝ ↦ 1 - x ^ 2 / 20) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ ↦ 1 - x ^ 2 / 20) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx using (one_sub_sinc_div_sq_bounds hx).1
  · filter_upwards [self_mem_nhdsWithin] with x hx using (one_sub_sinc_div_sq_bounds hx).2

/-- **Pitchfork Square-Root Scaling (`main.tex:116`)**: `pitchforkRoot b / √(6 * (1 - b)) → 1` as
`b → 1⁻` (`x* ≈ ±√(6(1 - b))`). -/
theorem tendsto_pitchforkRoot_div_sqrt :
    Tendsto (fun b : ℝ ↦ pitchforkRoot b / Real.sqrt (6 * (1 - b))) (𝓝[<] 1) (𝓝 1) := by
  have hmem : ∀ᶠ b : ℝ in 𝓝[<] 1, b ∈ Ioo (0 : ℝ) 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with b hbPos hbLt
    exact ⟨hbPos, hbLt⟩
  have htend_zero : Tendsto pitchforkRoot (𝓝[<] 1) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hg_tend : Tendsto (fun b : ℝ ↦ Real.sqrt (30 * (1 - b))) (𝓝[<] 1) (𝓝 0) := by
        have hc : Continuous (fun b : ℝ ↦ Real.sqrt (30 * (1 - b))) := by fun_prop
        simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (hmem.mono fun b hb ↦ (pitchforkRoot_spec hb).1.1.le)
        (hmem.mono fun b hb ↦ ?_) hg_tend
      obtain ⟨hIoo, -⟩ := pitchforkRoot_spec hb
      have hpos : 0 < pitchforkRoot b := hIoo.1
      have hbds := (one_sub_sinc_div_sq_bounds hpos.ne').1
      rw [sinc_pitchforkRoot hb] at hbds
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hx4 : pitchforkRoot b < 4 := hIoo.2.trans hpi4
      have hpos6 : 0 < pitchforkRoot b ^ 2 / 6 := by positivity
      rw [le_div_iff₀ hpos6] at hbds
      have hsq16 : pitchforkRoot b ^ 2 < 16 := by nlinarith [hpos, hx4]
      have hsq_le : pitchforkRoot b ^ 2 ≤ 30 * (1 - b) := by nlinarith [hsq16, hpos6, hbds]
      simpa [Real.sqrt_sq hpos.le] using Real.sqrt_le_sqrt hsq_le
    · exact hmem.mono fun b hb ↦ (pitchforkRoot_spec hb).1.1.ne'
  have hcomp := tendsto_sinc_taylor_at_zero.comp htend_zero
  have hinv := hcomp.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hsqrt : Tendsto (fun b : ℝ ↦ Real.sqrt ((pitchforkRoot b ^ 2 / 6) /
      (1 - Real.sinc (pitchforkRoot b)))) (𝓝[<] 1) (𝓝 1) := by
    have h1 := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hinv
    rw [Real.sqrt_one] at h1
    refine h1.congr fun b ↦ ?_
    simp only [Function.comp_apply, inv_div]
  have hcongr : (fun b : ℝ ↦ Real.sqrt ((pitchforkRoot b ^ 2 / 6) /
      (1 - Real.sinc (pitchforkRoot b)))) =ᶠ[𝓝[<] 1]
      fun b ↦ pitchforkRoot b / Real.sqrt (6 * (1 - b)) :=
    hmem.mono fun b hb ↦ by
      dsimp only
      obtain ⟨hIoo, -⟩ := pitchforkRoot_spec hb
      rw [sinc_pitchforkRoot hb, div_div, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hIoo.1.le]
  exact hsqrt.congr' hcongr

/-! ### 3. Sign Repair on `main.tex:120` and Pitchfork Branch Stability -/

/-- **Counterexample (`main.tex:120`)**: at `x* = 5π / 6` and `b = sin(x*) / x* = 3 / (5π) ∈
(0, 1)`, `thomasDiag x*` is a nonzero diagonal equilibrium of `thomasField b` (`b < 1`) at which
`(thomasEig1 b (Real.cos x*)).re > 0` (`-(b + c/2) > 0`), whereas the mistyped expression
`-(Real.sin x* / x* - Real.cos x* / 2)` on `main.tex:120` is strictly negative (`< 0`). -/
theorem not_re_thomasEig1_neg_iff_sub_cos_div_two :
    let xStar : ℝ := 5 * Real.pi / 6
    let b : ℝ := Real.sin xStar / xStar
    0 < b ∧ b < 1 ∧ xStar ≠ 0 ∧ thomasField b (thomasDiag xStar) = 0 ∧
      ¬ ((thomasEig1 b (Real.cos xStar)).re < 0 ↔
        -(Real.sin xStar / xStar - Real.cos xStar / 2) < 0) := by
  intro xStar b
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hx_pos : 0 < xStar := by dsimp [xStar]; linarith
  have hsub : xStar = Real.pi - Real.pi / 6 := by dsimp [xStar]; ring
  have hsin : Real.sin xStar = 1 / 2 := by
    rw [hsub, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hcos : Real.cos xStar = -(Real.sqrt 3 / 2) := by
    rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hb_val : b = 3 / (5 * Real.pi) := by
    dsimp [b, xStar]; rw [hsin]; field_simp [Real.pi_ne_zero]; ring
  have hb_pos : 0 < b := by rw [hb_val]; positivity
  have hb_lt1 : b < 1 := by
    rw [hb_val, div_lt_one (by positivity)]; linarith
  have hsol : thomasField b (thomasDiag xStar) = 0 := by
    rw [thomasField_thomasDiag_eq_zero_iff]
    dsimp [b]
    exact div_mul_cancel₀ _ hx_pos.ne'
  refine ⟨hb_pos, hb_lt1, hx_pos.ne', hsol, ?_⟩
  rw [thomasEig1_re]
  have hs3_gt : 3 / 2 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hre_pos : 0 < -(b + Real.cos xStar / 2) := by
    rw [hb_val, hcos]
    have hlt_b : 3 / (5 * Real.pi) < 1 / 5 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hmistyped_neg : -(Real.sin xStar / xStar - Real.cos xStar / 2) < 0 := by
    change -(b - Real.cos xStar / 2) < 0
    rw [hcos]
    have hs3_pos : 0 < Real.sqrt 3 := by positivity
    linarith
  intro hiff
  linarith [hiff.mpr hmistyped_neg]

/-- Standing-hypothesis non-vacuity witness for §2.2 (`0 < b < 1`, `x* > 0`, `thomasField b
(thomasDiag x*) = 0` with Hurwitz stable eigenvalues). -/
theorem pitchfork_standing_witness :
    ∃ b xStar : ℝ, 0 < b ∧ b < 1 ∧ 0 < xStar ∧
      thomasField b (thomasDiag xStar) = 0 ∧
      thomasEig0 b (Real.cos xStar) < 0 ∧
      (thomasEig1 b (Real.cos xStar)).re < 0 := by
  let xStar : ℝ := Real.pi / 3
  let b : ℝ := Real.sin xStar / xStar
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hx_pos : 0 < xStar := by dsimp [xStar]; positivity
  have hb_pos : 0 < b := div_pos (by dsimp [xStar]; rw [Real.sin_pi_div_three]; positivity) hx_pos
  have hb_lt1 : b < 1 := by
    dsimp [b]
    rw [ ← Real.sinc_of_ne_zero hx_pos.ne']
    have hlt := strictAntiOn_sinc_zero_pi ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hx_pos.le, by dsimp [xStar]; linarith⟩ hx_pos
    simpa using hlt
  refine ⟨b, xStar, hb_pos, hb_lt1, hx_pos, ?_, ?_, ?_⟩
  · rw [thomasField_thomasDiag_eq_zero_iff]; dsimp [b]; exact div_mul_cancel₀ _ hx_pos.ne'
  · rw [thomasEig0_apply]
    dsimp [b]
    have hneg := sincDerivNum_neg_on_first_lobe ⟨hx_pos, by dsimp [xStar]; linarith⟩
    rw [sincDerivNum_def] at hneg
    have hdiv := div_neg_of_neg_of_pos hneg hx_pos
    rwa [sub_div, mul_div_cancel_left₀ _ hx_pos.ne'] at hdiv
  · rw [thomasEig1_re]
    have hcos : Real.cos xStar = 1 / 2 := by dsimp [xStar]; exact Real.cos_pi_div_three
    linarith

/-- **Sharp Repaired Equivalence (`main.tex:120`)**: at any nonzero diagonal equilibrium
`thomasField b (thomasDiag x*) = 0` (`x* ≠ 0`), `(thomasEig1 b (Real.cos x*)).re < 0` iff
`-(Real.sin x* / x* + Real.cos x* / 2) < 0` (equivalently `hopfScalarEq x* / x* < 0`). -/
theorem re_thomasEig1_neg_iff_add_cos_div_two {b xStar : ℝ} (hx : xStar ≠ 0)
    (hsol : thomasField b (thomasDiag xStar) = 0) :
    ((thomasEig1 b (Real.cos xStar)).re < 0 ↔
      -(Real.sin xStar / xStar + Real.cos xStar / 2) < 0) ∧
    (thomasEig1 b (Real.cos xStar)).re = hopfScalarEq xStar / xStar := by
  have hb_eq : b = Real.sin xStar / xStar := by
    rw [thomasField_thomasDiag_eq_zero_iff] at hsol
    exact eq_div_of_mul_eq hx hsol
  rw [thomasEig1_re, hb_eq]
  refine ⟨Iff.rfl, ?_⟩
  rw [hopfScalarEq_def]
  field_simp [hx]
  ring

/-- **Hurwitz Exponential Stability on `(0, hopfRoot 0)` (`main.tex:119–120`)**: for every
`x* ∈ Ioo 0 (hopfRoot 0)` and `b = Real.sin x* / x*`, both symmetric diagonal equilibria
`± thomasDiag x*` have Hurwitz-stable Jacobians and are locally exponentially stable for
`thomasField b`. -/
theorem isLocallyExpStable_thomasDiag_of_mem_Ioo_hopfRoot_zero {b xStar : ℝ}
    (hx : xStar ∈ Ioo 0 (hopfRoot 0)) (hsol : thomasField b (thomasDiag xStar) = 0) :
    thomasEig0 b (Real.cos xStar) < 0 ∧
      (thomasEig1 b (Real.cos xStar)).re < 0 ∧
      (thomasJacobian b (thomasDiag xStar)).IsHurwitzStable ∧
      ODE.IsLocallyExpStable (thomasField b) (thomasDiag xStar) ∧
      ODE.IsLocallyExpStable (thomasField b) (-thomasDiag xStar) := by
  have hpi_lt : hopfRoot 0 < Real.pi := by
    simpa using (hopfRoot_mem_Ioo 0).2
  have hb_eq : b = Real.sin xStar / xStar :=
    eq_div_of_mul_eq hx.1.ne' ((thomasField_thomasDiag_eq_zero_iff b xStar).mp hsol)
  have heig0 : thomasEig0 b (Real.cos xStar) < 0 := by
    rw [thomasEig0_apply, hb_eq]
    have hneg := sincDerivNum_neg_on_first_lobe ⟨hx.1, hx.2.trans hpi_lt⟩
    rw [sincDerivNum_def] at hneg
    have hdiv := div_neg_of_neg_of_pos hneg hx.1
    rwa [sub_div, mul_div_cancel_left₀ _ hx.1.ne'] at hdiv
  have heig1 : (thomasEig1 b (Real.cos xStar)).re < 0 := by
    rw [(re_thomasEig1_neg_iff_add_cos_div_two hx.1.ne' hsol).2]
    have hh_neg : hopfScalarEq xStar < 0 :=
      hopfScalarEq_neg_of_mem_Ioo 0 (by simpa using hx)
    exact div_neg_of_neg_of_pos hh_neg hx.1
  have hhurw_pos : (thomasJacobian b (thomasDiag xStar)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    rw [aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff] at hz
    rcases hz with rfl | rfl | rfl
    · rw [Complex.ofReal_re]; exact heig0
    · exact heig1
    · rw [thomasEig2_re, ← thomasEig1_re]; exact heig1
  have hhurw_neg : (thomasJacobian b (-thomasDiag xStar)).IsHurwitzStable := by
    rw [← thomasDiag_neg]
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    rw [aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff, Real.cos_neg] at hz
    rcases hz with rfl | rfl | rfl
    · rw [Complex.ofReal_re]; exact heig0
    · exact heig1
    · rw [thomasEig2_re, ← thomasEig1_re]; exact heig1
  have hsol_neg : thomasField b (-thomasDiag xStar) = 0 := by
    rw [thomasField_neg, hsol, neg_zero]
  exact ⟨heig0, heig1, hhurw_pos,
    ODE.isLocallyExpStable_of_hasFDerivAt_matrix_isHurwitzStable hsol
      (hasFDerivAt_thomasField b (thomasDiag xStar)) hhurw_pos,
    ODE.isLocallyExpStable_of_hasFDerivAt_matrix_isHurwitzStable hsol_neg
      (hasFDerivAt_thomasField b (-thomasDiag xStar)) hhurw_neg⟩

/-- **Loss of Stability Past the Primary Hopf Point (`main.tex:122`)**: for every
`x* ∈ Ioo (hopfRoot 0) π` and `b = Real.sin x* / x*`, `Re λ₁,₂ > 0` and both symmetric diagonal
equilibria `± thomasDiag x*` are Lyapunov unstable. -/
theorem not_isLyapunovStable_thomasDiag_of_mem_Ioo_hopfRoot_zero_pi {b xStar : ℝ}
    (hx : xStar ∈ Ioo (hopfRoot 0) Real.pi) (hsol : thomasField b (thomasDiag xStar) = 0) :
    0 < (thomasEig1 b (Real.cos xStar)).re ∧
      ¬ ODE.IsLyapunovStable (thomasField b) (thomasDiag xStar) ∧
      ¬ ODE.IsLyapunovStable (thomasField b) (-thomasDiag xStar) := by
  have hx_pos : 0 < xStar := (hopfRoot_pos 0).trans hx.1
  have heig1 : 0 < (thomasEig1 b (Real.cos xStar)).re := by
    rw [(re_thomasEig1_neg_iff_add_cos_div_two hx_pos.ne' hsol).2]
    exact div_pos (hopfScalarEq_pos_of_mem_Ioo 0 (by simpa using hx)) hx_pos
  have hroot_pos : Polynomial.aeval (thomasEig1 b (Real.cos xStar))
      (thomasJacobian b (thomasDiag xStar)).charpoly = 0 := by
    rw [aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff]
    exact Or.inr (Or.inl rfl)
  have hroot_neg : Polynomial.aeval (thomasEig1 b (Real.cos xStar))
      (thomasJacobian b (-thomasDiag xStar)).charpoly = 0 := by
    rw [← thomasDiag_neg, aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff, Real.cos_neg]
    exact Or.inr (Or.inl rfl)
  have hsol_neg : thomasField b (-thomasDiag xStar) = 0 := by
    rw [thomasField_neg, hsol, neg_zero]
  exact ⟨heig1,
    ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos hsol
      (contDiff_thomasField b (n := 1)).contDiffAt (hasFDerivAt_thomasField b _)
      ⟨_, hroot_pos, heig1⟩,
    ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos hsol_neg
      (contDiff_thomasField b (n := 1)).contDiffAt (hasFDerivAt_thomasField b _)
      ⟨_, hroot_neg, heig1⟩⟩

/-! ### 4. Infinite Positive Local Maxima of `sinc` and Double Saddle-Node Bifurcations -/

/-- Left endpoint `2 * (k + 1) * π` of the `k`-th positive `sinc` lobe (`k : ℕ`). -/
noncomputable def sincLobeLeft (k : ℕ) : ℝ :=
  2 * ((k : ℝ) + 1) * Real.pi

theorem sincLobeLeft_def (k : ℕ) :
    sincLobeLeft k = 2 * ((k : ℝ) + 1) * Real.pi := by rfl

theorem sincLobeLeft_pos (k : ℕ) : 0 < sincLobeLeft k := by
  dsimp [sincLobeLeft]; positivity

private lemma strictAntiOn_sincDerivNum_sincLobeLeft (k : ℕ) :
    StrictAntiOn sincDerivNum (Icc (sincLobeLeft k) (sincLobeLeft k + Real.pi)) := by
  have heq : sincLobeLeft k = 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [sincLobeLeft]; push_cast; ring
  rw [heq]
  exact strictAntiOn_sincDerivNum_lobe (k + 1)

/-- Unique critical point `m_k ∈ (2(k+1)π, 2(k+1)π + π/2)` of `Real.sinc` in the `k`-th positive
lobe `[2(k+1)π, (2(k+1)+1)π]` (`k : ℕ`). -/
theorem existsUnique_sincMaxLobe (k : ℕ) :
    ∃! x : ℝ, x ∈ Icc (sincLobeLeft k) (sincLobeLeft k + Real.pi) ∧ sincDerivNum x = 0 := by
  let a : ℝ := sincLobeLeft k
  let m : ℝ := sincLobeLeft k + Real.pi / 2
  let c : ℝ := sincLobeLeft k + Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < a := sincLobeLeft_pos k
  have ham : a < m := by dsimp [a, m]; linarith
  have hmc : m < c := by dsimp [m, c]; linarith
  have ha_shift : a = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp [a, sincLobeLeft]; push_cast; ring
  have hm_shift : m = Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp [m, sincLobeLeft]; push_cast; ring
  have ha_val : sincDerivNum a = a := by
    rw [sincDerivNum_def, ha_shift, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
      Real.cos_zero, Real.sin_zero, ← ha_shift]
    ring
  have hm_val : sincDerivNum m = -1 := by
    rw [sincDerivNum_def, hm_shift, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hanti : StrictAntiOn sincDerivNum (Icc a c) :=
    strictAntiOn_sincDerivNum_sincLobeLeft k
  have hcont : ContinuousOn sincDerivNum (Icc a m) := by
    rw [funext sincDerivNum_def]; fun_prop
  have hmem : (0 : ℝ) ∈ sincDerivNum '' Icc a m := by
    have hivt := intermediate_value_Icc' ham.le hcont
    rw [hm_val, ha_val] at hivt
    exact hivt ⟨by norm_num, ha_pos.le⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_eq⟩ := hmem
  have hx₀_ac : x₀ ∈ Icc a c := ⟨hx₀_Icc.1, hx₀_Icc.2.trans hmc.le⟩
  exact ⟨x₀, ⟨hx₀_ac, hx₀_eq⟩, fun y ⟨hy_ac, hy_eq⟩ ↦
    hanti.injOn hy_ac hx₀_ac (hy_eq.trans hx₀_eq.symm)⟩

/-- The `k`-th positive local-maximum abscissa `sincMaxLobe k ∈ (2(k+1)π, 2(k+1)π + π/2)` of
`Real.sinc` (`k : ℕ`, `main.tex:122`). -/
noncomputable def sincMaxLobe (k : ℕ) : ℝ :=
  Classical.choose (existsUnique_sincMaxLobe k)

theorem sincMaxLobe_def (k : ℕ) :
    sincMaxLobe k = Classical.choose (existsUnique_sincMaxLobe k) := by rfl

@[simp]
theorem sincDerivNum_sincMaxLobe (k : ℕ) : sincDerivNum (sincMaxLobe k) = 0 :=
  (Classical.choose_spec (existsUnique_sincMaxLobe k)).1.2

theorem sincMaxLobe_mem_Ioo (k : ℕ) :
    sincMaxLobe k ∈ Ioo (sincLobeLeft k) (sincLobeLeft k + Real.pi / 2) := by
  obtain ⟨hIcc, heq⟩ := (Classical.choose_spec (existsUnique_sincMaxLobe k)).1
  rw [← sincMaxLobe_def] at hIcc heq
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < sincLobeLeft k := sincLobeLeft_pos k
  have ha_shift : sincLobeLeft k = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp [sincLobeLeft]; push_cast; ring
  have hm_shift : sincLobeLeft k + Real.pi / 2 =
      Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp [sincLobeLeft]; push_cast; ring
  have ha_val : sincDerivNum (sincLobeLeft k) = sincLobeLeft k := by
    rw [sincDerivNum_def, ha_shift, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
      Real.cos_zero, Real.sin_zero, ← ha_shift]; ring
  have hm_val : sincDerivNum (sincLobeLeft k + Real.pi / 2) = -1 := by
    rw [sincDerivNum_def, hm_shift, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hanti := strictAntiOn_sincDerivNum_sincLobeLeft k
  refine ⟨lt_of_le_of_ne hIcc.1 fun h ↦ ?_, ?_⟩
  · rw [← h, ha_val] at heq; linarith
  · by_contra hge
    push Not at hge
    have hle := hanti.antitoneOn ⟨by linarith, by linarith⟩ hIcc hge
    rw [hm_val, heq] at hle
    norm_num at hle

theorem sincMaxLobe_pos (k : ℕ) : 0 < sincMaxLobe k :=
  (sincLobeLeft_pos k).trans (sincMaxLobe_mem_Ioo k).1

theorem strictMono_sincMaxLobe : StrictMono sincMaxLobe :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := (sincMaxLobe_mem_Ioo k).2
    have h2 := (sincMaxLobe_mem_Ioo (k + 1)).1
    dsimp [sincLobeLeft] at h1 h2
    push_cast at h2
    linarith [Real.pi_pos]

theorem tendsto_sincMaxLobe_atTop : Tendsto sincMaxLobe atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ (sincMaxLobe_mem_Ioo k).1.le) ?_
  have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  exact (h1.const_mul_atTop zero_lt_two).atTop_mul_const Real.pi_pos

/-- The `k`-th saddle-node bifurcation parameter `saddleNodeParam k = Real.sinc (sincMaxLobe k) > 0`
(`main.tex:120–128`). -/
noncomputable def saddleNodeParam (k : ℕ) : ℝ :=
  Real.sinc (sincMaxLobe k)

theorem saddleNodeParam_def (k : ℕ) :
    saddleNodeParam k = Real.sinc (sincMaxLobe k) := by rfl

theorem saddleNodeParam_eq_cos (k : ℕ) :
    saddleNodeParam k = Real.cos (sincMaxLobe k) := by
  have hm_pos := sincMaxLobe_pos k
  have hnum := sincDerivNum_sincMaxLobe k
  rw [sincDerivNum_def] at hnum
  rw [saddleNodeParam_def, Real.sinc_of_ne_zero hm_pos.ne', div_eq_iff hm_pos.ne']
  linarith

theorem saddleNodeParam_pos (k : ℕ) : 0 < saddleNodeParam k := by
  rw [saddleNodeParam_eq_cos]
  have hm := sincMaxLobe_mem_Ioo k
  let y : ℝ := sincMaxLobe k - sincLobeLeft k
  have hshift : sincMaxLobe k = y + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp [y, sincLobeLeft]; push_cast; ring
  rw [hshift, Real.cos_add_nat_mul_two_pi]
  exact Real.cos_pos_of_mem_Ioo ⟨by dsimp [y]; linarith [hm.1, Real.pi_pos],
    by dsimp [y]; linarith [hm.2]⟩

theorem saddleNodeParam_eq_inv_sqrt (k : ℕ) :
    saddleNodeParam k = 1 / Real.sqrt (1 + sincMaxLobe k ^ 2) := by
  have hsq := Real.cos_sq_add_sin_sq (sincMaxLobe k)
  have hnum := sincDerivNum_sincMaxLobe k
  rw [sincDerivNum_def] at hnum
  have hsin : Real.sin (sincMaxLobe k) = sincMaxLobe k * saddleNodeParam k := by
    rw [saddleNodeParam_eq_cos]; linarith
  rw [← saddleNodeParam_eq_cos, hsin] at hsq
  have hfac : saddleNodeParam k ^ 2 * (1 + sincMaxLobe k ^ 2) = 1 := by linarith
  have hprod : saddleNodeParam k * Real.sqrt (1 + sincMaxLobe k ^ 2) = 1 := by
    calc saddleNodeParam k * Real.sqrt (1 + sincMaxLobe k ^ 2)
        = Real.sqrt (saddleNodeParam k ^ 2 * (1 + sincMaxLobe k ^ 2)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (saddleNodeParam_pos k).le]
      _ = Real.sqrt 1 := by rw [hfac]
      _ = 1 := Real.sqrt_one
  rw [eq_div_iff (by positivity)]
  linarith

/-- Strict decrease of the saddle-node bifurcation parameter sequence `saddleNodeParam`. -/
theorem strictAnti_saddleNodeParam : StrictAnti saddleNodeParam := fun j k hjk ↦ by
  rw [saddleNodeParam_eq_inv_sqrt j, saddleNodeParam_eq_inv_sqrt k]
  have hlt := strictMono_sincMaxLobe hjk
  have hj_pos := sincMaxLobe_pos j
  exact one_div_lt_one_div_of_lt (by positivity)
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))

/-- `saddleNodeParam k → 0` as `k → ∞` (`main.tex:122`). -/
theorem tendsto_saddleNodeParam_atTop : Tendsto saddleNodeParam atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (saddleNodeParam_pos k).le) (fun k ↦ ?_)
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sincMaxLobe_atTop)
  rw [saddleNodeParam_eq_inv_sqrt]
  have hm_pos := sincMaxLobe_pos k
  have hle : sincMaxLobe k ≤ Real.sqrt (1 + sincMaxLobe k ^ 2) :=
    (Real.sqrt_sq hm_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  exact one_div_le_one_div_of_le hm_pos hle

/-- Analytical enclosure of the first positive saddle-node bifurcation parameter
`saddleNodeParam 0 ∈ (1 / 9, 1 / 6)` (`saddleNodeParam 0 ≈ 0.128`, `main.tex:120, 127`). -/
theorem saddleNodeParam_zero_mem_Ioo :
    saddleNodeParam 0 ∈ Ioo (1 / 9) (1 / 6) := by
  rw [saddleNodeParam_eq_inv_sqrt]
  have hm := sincMaxLobe_mem_Ioo 0
  simp only [sincLobeLeft_def, Nat.cast_zero, zero_add, mul_one] at hm
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : (Real.pi : ℝ) < 3.15 := Real.pi_lt_d2
  have hm_gt : 6 < sincMaxLobe 0 := by linarith [hm.1]
  have hm_lt : sincMaxLobe 0 < 8 := by linarith [hm.2]
  have hsqrt_gt : 6 < Real.sqrt (1 + sincMaxLobe 0 ^ 2) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by nlinarith))
  have hsqrt_lt : Real.sqrt (1 + sincMaxLobe 0 ^ 2) < 9 :=
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith : 1 + sincMaxLobe 0 ^ 2 < 9 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9))
  exact ⟨one_div_lt_one_div_of_lt (by positivity) hsqrt_lt,
    one_div_lt_one_div_of_lt (by norm_num) hsqrt_gt⟩

/-- `Real.sinc` is strictly increasing on `[sincLobeLeft k, sincMaxLobe k]` and strictly decreasing
on `[sincMaxLobe k, sincLobeLeft k + π]`, making `sincMaxLobe k` the unique strict global maximum of
`Real.sinc` on the `k`-th positive lobe. -/
theorem strictMonoOn_and_strictAntiOn_sinc_lobe (k : ℕ) :
    StrictMonoOn Real.sinc (Icc (sincLobeLeft k) (sincMaxLobe k)) ∧
      StrictAntiOn Real.sinc (Icc (sincMaxLobe k) (sincLobeLeft k + Real.pi)) ∧
      (∀ x ∈ Icc (sincLobeLeft k) (sincLobeLeft k + Real.pi),
        x ≠ sincMaxLobe k → Real.sinc x < saddleNodeParam k) := by
  have hm := sincMaxLobe_mem_Ioo k
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos := sincLobeLeft_pos k
  have hanti_num := strictAntiOn_sincDerivNum_sincLobeLeft k
  have hm_Icc : sincMaxLobe k ∈ Icc (sincLobeLeft k) (sincLobeLeft k + Real.pi) :=
    ⟨hm.1.le, by linarith [hm.2]⟩
  have hmono : StrictMonoOn Real.sinc (Icc (sincLobeLeft k) (sincMaxLobe k)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) Real.continuous_sinc.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := ha_pos.trans hx.1
      rw [(hasDerivAt_sinc_of_ne hx_pos.ne').deriv]
      have hnum_pos : 0 < sincDerivNum x := by
        have hlt := hanti_num ⟨hx.1.le, hx.2.le.trans hm_Icc.2⟩ hm_Icc hx.2
        rwa [sincDerivNum_sincMaxLobe] at hlt
      exact div_pos hnum_pos (sq_pos_of_pos hx_pos)
  have hanti : StrictAntiOn Real.sinc (Icc (sincMaxLobe k) (sincLobeLeft k + Real.pi)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) Real.continuous_sinc.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := (sincMaxLobe_pos k).trans hx.1
      rw [(hasDerivAt_sinc_of_ne hx_pos.ne').deriv]
      have hnum_neg : sincDerivNum x < 0 := by
        have hlt := hanti_num hm_Icc ⟨hm_Icc.1.trans hx.1.le, hx.2.le⟩ hx.1
        rwa [sincDerivNum_sincMaxLobe] at hlt
      exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hx_pos)
  refine ⟨hmono, hanti, fun x hx hne ↦ ?_⟩
  rw [saddleNodeParam_def]
  rcases lt_trichotomy x (sincMaxLobe k) with hlt | rfl | hgt
  · exact hmono ⟨hx.1, hlt.le⟩ ⟨hm.1.le, le_rfl⟩ hlt
  · exact absurd rfl hne
  · exact hanti ⟨le_rfl, hm_Icc.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-- **Local Double Saddle-Node Unfolding (`main.tex:122`)**: at `b = saddleNodeParam k` (`k : ℕ`),
both symmetric diagonal tangency points `+sincMaxLobe k` and `-sincMaxLobe k` have `λ₀ = 0` and
undergo left-opening (`b < saddleNodeParam k`) saddle-node bifurcations via
`Bifurcation.exists_saddleNode_subcritical`. -/
theorem thomas_double_saddleNode_at_lobe (k : ℕ) :
    thomasEig0 (saddleNodeParam k) (Real.cos (sincMaxLobe k)) = 0 ∧
      (∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
        (∀ b ∈ Ioo (saddleNodeParam k) (saddleNodeParam k + η),
          ∀ x ∈ Ioo (sincMaxLobe k - ε) (sincMaxLobe k + ε),
            thomasField b (thomasDiag x) ≠ 0) ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ b ∈ Ioo (saddleNodeParam k - η₀) (saddleNodeParam k),
          ∃ x₁ ∈ Ioo (sincMaxLobe k - ε) (sincMaxLobe k),
            ∃ x₂ ∈ Ioo (sincMaxLobe k) (sincMaxLobe k + ε),
              {x ∈ Ioo (sincMaxLobe k - ε) (sincMaxLobe k + ε) |
                thomasField b (thomasDiag x) = 0} = {x₁, x₂} ∧
              {x ∈ Ioo (-sincMaxLobe k - ε) (-sincMaxLobe k + ε) |
                thomasField b (thomasDiag x) = 0} = {-x₂, -x₁})) := by
  let b₀ := saddleNodeParam k
  let m₀ := sincMaxLobe k
  have hm_pos := sincMaxLobe_pos k
  have hb_pos := saddleNodeParam_pos k
  have heig0 : thomasEig0 b₀ (Real.cos m₀) = 0 := by
    rw [thomasEig0_apply, ← saddleNodeParam_eq_cos]; ring
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞ω) thomasScalarEq := by
    change ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ ↦ Real.sin p.2 - p.1 * p.2
    fun_prop
  have hf0 : thomasScalarEq (b₀, m₀) = 0 :=
    (thomasScalarEq_eq_zero_iff_sinc hm_pos.ne').mpr rfl
  have hd_x : ∀ x : ℝ, deriv (fun y ↦ thomasScalarEq (b₀, y)) x = Real.cos x - b₀ := fun x ↦ by
    change deriv (fun y ↦ Real.sin y - b₀ * y) x = Real.cos x - b₀
    exact (((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).const_mul b₀)).congr_deriv
      (by ring)).deriv
  have hx0 : deriv (fun y ↦ thomasScalarEq (b₀, y)) m₀ = 0 := by
    rw [hd_x, ← saddleNodeParam_eq_cos]; ring
  have hμ : deriv (fun b ↦ thomasScalarEq (b, m₀)) b₀ = -m₀ := by
    change deriv (fun b ↦ Real.sin m₀ - b * m₀) b₀ = -m₀
    simp
  have hxx : deriv (deriv (fun y ↦ thomasScalarEq (b₀, y))) m₀ = -Real.sin m₀ := by
    have hfun : deriv (fun y ↦ thomasScalarEq (b₀, y)) = fun y ↦ Real.cos y - b₀ := funext hd_x
    rw [hfun]; simp
  have hsin_pos : 0 < Real.sin m₀ := by
    have hnum := sincDerivNum_sincMaxLobe k
    rw [sincDerivNum_def, ← saddleNodeParam_eq_cos] at hnum
    have : Real.sin m₀ = m₀ * b₀ := by linarith
    rw [this]; positivity
  have hturn : -deriv (deriv (fun y ↦ thomasScalarEq (b₀, y))) m₀ /
      deriv (fun b ↦ thomasScalarEq (b, m₀)) b₀ < 0 := by
    rw [hxx, hμ, neg_neg]
    exact div_neg_of_pos_of_neg hsin_pos (neg_neg_of_pos hm_pos)
  obtain ⟨ε, hε, η, hη, -, -, -, -, -, -, -, hnone, -, ⟨η₀, hη₀, htwo⟩, -⟩ :=
    Bifurcation.exists_saddleNode_subcritical (Ω := Set.univ) (μ₀ := b₀) (x₀ := m₀) (k := 2)
      isOpen_univ (mem_univ _) le_rfl (hf_cd.of_le le_top).contDiffOn
      hf0 hx0 (by rw [hμ]; linarith) hturn
  refine ⟨heig0, ε, hε, η, hη, ?_, ⟨η₀, hη₀, ?_⟩⟩
  · intro b hb x hx hsol
    exact hnone b hb x hx ((thomasField_thomasDiag_eq_zero_iff_thomasScalarEq b x).mp hsol)
  · intro b hb
    obtain ⟨x₁, hx₁, x₂, hx₂, hset⟩ := htwo b hb
    refine ⟨x₁, hx₁, x₂, hx₂, ?_, ?_⟩
    · simpa only [thomasField_thomasDiag_eq_zero_iff_thomasScalarEq] using hset
    · ext y
      simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      have hneg_iff : y ∈ Ioo (-m₀ - ε) (-m₀ + ε) ∧ thomasField b (thomasDiag y) = 0 ↔
          -y ∈ {x ∈ Ioo (m₀ - ε) (m₀ + ε) | thomasScalarEq (b, x) = 0} := by
        rw [thomasField_thomasDiag_eq_zero_iff_thomasScalarEq]
        refine ⟨fun ⟨hy, hsy⟩ ↦ ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩,
          fun ⟨hy, hsy⟩ ↦ ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩⟩
        · simp [thomasScalarEq_apply, Real.sin_neg] at hsy ⊢; linarith
        · simp [thomasScalarEq_apply, Real.sin_neg] at hsy ⊢; linarith
      rw [hneg_iff, hset]
      simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (h1 | h2)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (rfl | rfl)
        · exact Or.inr (neg_neg x₂)
        · exact Or.inl (neg_neg x₁)

/-! ### 5. Global 4-Equilibrium Lobe Structure, Stability Window, and Unbounded Multiplicity -/

/-- For every `k : ℕ` and `b ∈ Ioo 0 (saddleNodeParam k)`, there exist a unique inner root in
`(sincLobeLeft k, sincMaxLobe k)` and a unique outer root in
`(sincMaxLobe k, sincLobeLeft k + π)`. -/
theorem existsUnique_inner_and_outer_lobe_roots (k : ℕ) {b : ℝ}
    (hb : b ∈ Ioo 0 (saddleNodeParam k)) :
    (∃! x : ℝ, x ∈ Ioo (sincLobeLeft k) (sincMaxLobe k) ∧
      thomasField b (thomasDiag x) = 0) ∧
    (∃! x : ℝ, x ∈ Ioo (sincMaxLobe k) (sincLobeLeft k + Real.pi) ∧
      thomasField b (thomasDiag x) = 0) := by
  obtain ⟨hmono, hanti, -⟩ := strictMonoOn_and_strictAntiOn_sinc_lobe k
  have hm := sincMaxLobe_mem_Ioo k
  have ha_pos := sincLobeLeft_pos k
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_sinc : Real.sinc (sincLobeLeft k) = 0 := by
    have ha_shift : sincLobeLeft k = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [sincLobeLeft]; push_cast; ring
    rw [Real.sinc_of_ne_zero ha_pos.ne', ha_shift, Real.sin_add_nat_mul_two_pi, Real.sin_zero,
      zero_div]
  have hc_sinc : Real.sinc (sincLobeLeft k + Real.pi) = 0 := by
    have hc_pos : 0 < sincLobeLeft k + Real.pi := by positivity
    have hc_shift : sincLobeLeft k + Real.pi = Real.pi + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [sincLobeLeft]; push_cast; ring
    rw [Real.sinc_of_ne_zero hc_pos.ne', hc_shift, Real.sin_add_nat_mul_two_pi, Real.sin_pi,
      zero_div]
  constructor
  · have hmem : b ∈ Real.sinc '' Icc (sincLobeLeft k) (sincMaxLobe k) := by
      have hivt := intermediate_value_Icc hm.1.le Real.continuous_sinc.continuousOn
      rw [ha_sinc, ← saddleNodeParam_def] at hivt
      exact hivt ⟨hb.1.le, hb.2.le⟩
    obtain ⟨x₁, hx₁_Icc, hx₁_eq⟩ := hmem
    have hx₁_Ioo : x₁ ∈ Ioo (sincLobeLeft k) (sincMaxLobe k) :=
      ⟨lt_of_le_of_ne hx₁_Icc.1 fun h ↦ by rw [← h, ha_sinc] at hx₁_eq; linarith [hb.1],
        lt_of_le_of_ne hx₁_Icc.2 fun h ↦ by
          rw [h, ← saddleNodeParam_def] at hx₁_eq; linarith [hb.2]⟩
    have hx₁_pos : 0 < x₁ := ha_pos.trans hx₁_Ioo.1
    have hx₁_sol : thomasField b (thomasDiag x₁) = 0 := by
      rwa [thomasField_thomasDiag_eq_zero_iff_thomasScalarEq,
        thomasScalarEq_eq_zero_iff_sinc hx₁_pos.ne']
    refine ⟨x₁, ⟨hx₁_Ioo, hx₁_sol⟩, fun y ⟨hy_Ioo, hy_sol⟩ ↦ ?_⟩
    have hy_eq : Real.sinc y = b :=
      (thomasScalarEq_eq_zero_iff_sinc (ha_pos.trans hy_Ioo.1).ne').mp
        ((thomasField_thomasDiag_eq_zero_iff_thomasScalarEq b y).mp hy_sol)
    exact hmono.injOn ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩ hx₁_Icc (hy_eq.trans hx₁_eq.symm)
  · have hm_lt_c : sincMaxLobe k < sincLobeLeft k + Real.pi := by linarith [hm.2]
    have hmem : b ∈ Real.sinc '' Icc (sincMaxLobe k) (sincLobeLeft k + Real.pi) := by
      have hivt := intermediate_value_Icc' hm_lt_c.le Real.continuous_sinc.continuousOn
      rw [hc_sinc, ← saddleNodeParam_def] at hivt
      exact hivt ⟨hb.1.le, hb.2.le⟩
    obtain ⟨x₂, hx₂_Icc, hx₂_eq⟩ := hmem
    have hx₂_Ioo : x₂ ∈ Ioo (sincMaxLobe k) (sincLobeLeft k + Real.pi) :=
      ⟨lt_of_le_of_ne hx₂_Icc.1 fun h ↦ by
          rw [← h, ← saddleNodeParam_def] at hx₂_eq; linarith [hb.2],
        lt_of_le_of_ne hx₂_Icc.2 fun h ↦ by rw [h, hc_sinc] at hx₂_eq; linarith [hb.1]⟩
    have hx₂_pos : 0 < x₂ := (sincMaxLobe_pos k).trans hx₂_Ioo.1
    have hx₂_sol : thomasField b (thomasDiag x₂) = 0 := by
      rwa [thomasField_thomasDiag_eq_zero_iff_thomasScalarEq,
        thomasScalarEq_eq_zero_iff_sinc hx₂_pos.ne']
    refine ⟨x₂, ⟨hx₂_Ioo, hx₂_sol⟩, fun y ⟨hy_Ioo, hy_sol⟩ ↦ ?_⟩
    have hy_eq : Real.sinc y = b :=
      (thomasScalarEq_eq_zero_iff_sinc ((sincMaxLobe_pos k).trans hy_Ioo.1).ne').mp
        ((thomasField_thomasDiag_eq_zero_iff_thomasScalarEq b y).mp hy_sol)
    exact hanti.injOn ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩ hx₂_Icc (hy_eq.trans hx₂_eq.symm)

/-- Inner diagonal equilibrium coordinate in the `k`-th lobe for `b ∈ Ioo 0 (saddleNodeParam k)`. -/
noncomputable def innerLobeRoot (k : ℕ) (b : ℝ) : ℝ := by
  classical
  exact if hb : b ∈ Ioo 0 (saddleNodeParam k) then
    Classical.choose (existsUnique_inner_and_outer_lobe_roots k hb).1
  else 0

theorem innerLobeRoot_eq_zero_of_notMem (k : ℕ) {b : ℝ}
    (hb : b ∉ Ioo 0 (saddleNodeParam k)) : innerLobeRoot k b = 0 := by
  dsimp only [innerLobeRoot]
  split
  · next h => exact absurd h hb
  · rfl

/-- Outer diagonal equilibrium coordinate in the `k`-th lobe for `b ∈ Ioo 0 (saddleNodeParam k)`. -/
noncomputable def outerLobeRoot (k : ℕ) (b : ℝ) : ℝ := by
  classical
  exact if hb : b ∈ Ioo 0 (saddleNodeParam k) then
    Classical.choose (existsUnique_inner_and_outer_lobe_roots k hb).2
  else 0

theorem outerLobeRoot_eq_zero_of_notMem (k : ℕ) {b : ℝ}
    (hb : b ∉ Ioo 0 (saddleNodeParam k)) : outerLobeRoot k b = 0 := by
  dsimp only [outerLobeRoot]
  split
  · next h => exact absurd h hb
  · rfl

/-- Strict ordering `hopfParam (k + 1) < saddleNodeParam k`: in every lobe `k`, the `(k + 1)`-th
Hopf bifurcation occurs strictly below the `k`-th double saddle-node bifurcation (`main.tex:122,
138`). -/
theorem hopfParam_succ_lt_saddleNodeParam (k : ℕ) :
    hopfParam (k + 1) < saddleNodeParam k := by
  obtain ⟨-, hanti, -⟩ := strictMonoOn_and_strictAntiOn_sinc_lobe k
  have hm := sincMaxLobe_mem_Ioo k
  have hhopf := hopfRoot_mem_Ioo (k + 1)
  have hlobe : 2 * ((k + 1 : ℕ) : ℝ) * Real.pi = sincLobeLeft k := by
    dsimp [sincLobeLeft]; push_cast; ring
  rw [hlobe] at hhopf
  have hsinc_hopf : Real.sinc (hopfRoot (k + 1)) = hopfParam (k + 1) := by
    rw [Real.sinc_of_ne_zero (hopfRoot_pos (k + 1)).ne', sin_hopfRoot_eq,
      mul_div_cancel_right₀ _ (hopfRoot_pos (k + 1)).ne']
  rw [← hsinc_hopf, saddleNodeParam_def]
  exact hanti ⟨le_rfl, by linarith [hm.2, Real.pi_pos]⟩
    ⟨(hm.2.trans hhopf.1).le, hhopf.2.le⟩ (hm.2.trans hhopf.1)

/-- **Complete Lobe 4-Equilibrium Creation and Stability Lifecycle (`main.tex:122–138`)**:
for every `k : ℕ` and `b ∈ Ioo 0 (saddleNodeParam k)`:
1. `± thomasDiag (innerLobeRoot k b)` and `± thomasDiag (outerLobeRoot k b)` are 4 distinct
   equilibria of `thomasField b`.
2. The inner pair has `λ₀ > 0` and is Lyapunov unstable (`¬ ODE.IsLyapunovStable`).
3. The outer pair has `λ₀ < 0`; it is Hurwitz locally exponentially stable
   (`ODE.IsLocallyExpStable`) for `b ∈ Ioo (hopfParam (k + 1)) (saddleNodeParam k)` and loses
   Lyapunov stability past the `(k + 1)`-th Hopf point (`b ∈ Ioo 0 (hopfParam (k + 1))`). -/
theorem lobe_four_equilibria_and_stability (k : ℕ) {b : ℝ}
    (hb : b ∈ Ioo 0 (saddleNodeParam k)) :
    let xIn := innerLobeRoot k b
    let xOut := outerLobeRoot k b
    xIn ∈ Ioo (sincLobeLeft k) (sincMaxLobe k) ∧
      xOut ∈ Ioo (sincMaxLobe k) (sincLobeLeft k + Real.pi) ∧
      thomasField b (thomasDiag xIn) = 0 ∧
      thomasField b (-thomasDiag xIn) = 0 ∧
      thomasField b (thomasDiag xOut) = 0 ∧
      thomasField b (-thomasDiag xOut) = 0 ∧
      0 < thomasEig0 b (Real.cos xIn) ∧
      ¬ ODE.IsLyapunovStable (thomasField b) (thomasDiag xIn) ∧
      ¬ ODE.IsLyapunovStable (thomasField b) (-thomasDiag xIn) ∧
      thomasEig0 b (Real.cos xOut) < 0 ∧
      (hopfParam (k + 1) < b →
        ODE.IsLocallyExpStable (thomasField b) (thomasDiag xOut) ∧
          ODE.IsLocallyExpStable (thomasField b) (-thomasDiag xOut)) ∧
      (b < hopfParam (k + 1) →
        ¬ ODE.IsLyapunovStable (thomasField b) (thomasDiag xOut) ∧
          ¬ ODE.IsLyapunovStable (thomasField b) (-thomasDiag xOut)) := by
  intro xIn xOut
  have hxIn_def : xIn = Classical.choose (existsUnique_inner_and_outer_lobe_roots k hb).1 := by
    dsimp only [xIn, innerLobeRoot]; split
    · rfl
    · next h => exact absurd hb h
  have hxOut_def : xOut = Classical.choose (existsUnique_inner_and_outer_lobe_roots k hb).2 := by
    dsimp only [xOut, outerLobeRoot]; split
    · rfl
    · next h => exact absurd hb h
  obtain ⟨hxIn_Ioo, hxIn_sol⟩ :=
    (Classical.choose_spec (existsUnique_inner_and_outer_lobe_roots k hb).1).1
  obtain ⟨hxOut_Ioo, hxOut_sol⟩ :=
    (Classical.choose_spec (existsUnique_inner_and_outer_lobe_roots k hb).2).1
  rw [← hxIn_def] at hxIn_Ioo hxIn_sol
  rw [← hxOut_def] at hxOut_Ioo hxOut_sol
  have hxIn_pos : 0 < xIn := (sincLobeLeft_pos k).trans hxIn_Ioo.1
  have hxOut_pos : 0 < xOut := (sincMaxLobe_pos k).trans hxOut_Ioo.1
  have hxIn_neg_sol : thomasField b (-thomasDiag xIn) = 0 := by
    rw [thomasField_neg, hxIn_sol, neg_zero]
  have hxOut_neg_sol : thomasField b (-thomasDiag xOut) = 0 := by
    rw [thomasField_neg, hxOut_sol, neg_zero]
  have hanti_num := strictAntiOn_sincDerivNum_sincLobeLeft k
  have hm := sincMaxLobe_mem_Ioo k
  have hm_Icc : sincMaxLobe k ∈ Icc (sincLobeLeft k) (sincLobeLeft k + Real.pi) :=
    ⟨hm.1.le, by linarith [hm.2, Real.pi_pos]⟩
  have heig0_in : 0 < thomasEig0 b (Real.cos xIn) := by
    have hb_in : b = Real.sin xIn / xIn :=
      eq_div_of_mul_eq hxIn_pos.ne' ((thomasField_thomasDiag_eq_zero_iff b xIn).mp hxIn_sol)
    have hnum_pos : 0 < sincDerivNum xIn := by
      have hlt := hanti_num ⟨hxIn_Ioo.1.le, hxIn_Ioo.2.le.trans hm_Icc.2⟩ hm_Icc hxIn_Ioo.2
      rwa [sincDerivNum_sincMaxLobe] at hlt
    rw [thomasEig0_apply, hb_in]
    rw [sincDerivNum_def] at hnum_pos
    have hdiv := div_pos hnum_pos hxIn_pos
    rwa [sub_div, mul_div_cancel_left₀ _ hxIn_pos.ne'] at hdiv
  have heig0_out : thomasEig0 b (Real.cos xOut) < 0 := by
    have hb_out : b = Real.sin xOut / xOut :=
      eq_div_of_mul_eq hxOut_pos.ne' ((thomasField_thomasDiag_eq_zero_iff b xOut).mp hxOut_sol)
    have hnum_neg : sincDerivNum xOut < 0 := by
      have hlt := hanti_num hm_Icc ⟨hm_Icc.1.trans hxOut_Ioo.1.le, hxOut_Ioo.2.le⟩ hxOut_Ioo.1
      rwa [sincDerivNum_sincMaxLobe] at hlt
    rw [thomasEig0_apply, hb_out]
    rw [sincDerivNum_def] at hnum_neg
    have hdiv := div_neg_of_neg_of_pos hnum_neg hxOut_pos
    rwa [sub_div, mul_div_cancel_left₀ _ hxOut_pos.ne'] at hdiv
  have hones_ne : thomasDiag 1 ≠ 0 := fun h ↦ by
    have h0 : (1 : ℝ) = 0 := by simpa using congrFun h 0
    norm_num at h0
  have hunstab_in_pos : ¬ ODE.IsLyapunovStable (thomasField b) (thomasDiag xIn) :=
    ODE.not_isLyapunovStable_of_contDiffAt_matrix_mulVec_pos hxIn_sol
      (contDiff_thomasField b (n := 1)).contDiffAt (hasFDerivAt_thomasField b _)
      ⟨thomasEig0 b (Real.cos xIn), thomasDiag 1, heig0_in, hones_ne,
        thomasJacobian_thomasDiag_mulVec_ones b xIn⟩
  have hunstab_in_neg : ¬ ODE.IsLyapunovStable (thomasField b) (-thomasDiag xIn) :=
    ODE.not_isLyapunovStable_of_contDiffAt_matrix_mulVec_pos hxIn_neg_sol
      (contDiff_thomasField b (n := 1)).contDiffAt (hasFDerivAt_thomasField b _)
      ⟨thomasEig0 b (Real.cos xIn), thomasDiag 1, heig0_in, hones_ne, by
        simpa [← thomasDiag_neg, Real.cos_neg] using
          thomasJacobian_thomasDiag_mulVec_ones b (-xIn)⟩
  obtain ⟨-, hanti_sinc, -⟩ := strictMonoOn_and_strictAntiOn_sinc_lobe k
  have hsinc_out : Real.sinc xOut = b :=
    (thomasScalarEq_eq_zero_iff_sinc hxOut_pos.ne').mp
      ((thomasField_thomasDiag_eq_zero_iff_thomasScalarEq b xOut).mp hxOut_sol)
  have hsinc_hopf : Real.sinc (hopfRoot (k + 1)) = hopfParam (k + 1) := by
    rw [Real.sinc_of_ne_zero (hopfRoot_pos (k + 1)).ne', sin_hopfRoot_eq,
      mul_div_cancel_right₀ _ (hopfRoot_pos (k + 1)).ne']
  have hhopf_Ioo := hopfRoot_mem_Ioo (k + 1)
  have hlobe : 2 * ((k + 1 : ℕ) : ℝ) * Real.pi = sincLobeLeft k := by
    dsimp [sincLobeLeft]; push_cast; ring
  rw [hlobe] at hhopf_Ioo
  have hhopf_Icc : hopfRoot (k + 1) ∈ Icc (sincMaxLobe k) (sincLobeLeft k + Real.pi) :=
    ⟨(hm.2.trans hhopf_Ioo.1).le, hhopf_Ioo.2.le⟩
  have hxOut_Icc : xOut ∈ Icc (sincMaxLobe k) (sincLobeLeft k + Real.pi) :=
    ⟨hxOut_Ioo.1.le, hxOut_Ioo.2.le⟩
  refine ⟨hxIn_Ioo, hxOut_Ioo, hxIn_sol, hxIn_neg_sol, hxOut_sol, hxOut_neg_sol, heig0_in,
    hunstab_in_pos, hunstab_in_neg, heig0_out, ?_, ?_⟩
  · intro hb_gt
    have hxOut_lt_hopf : xOut < hopfRoot (k + 1) := by
      by_contra hge
      push Not at hge
      have hle := hanti_sinc.antitoneOn hhopf_Icc hxOut_Icc hge
      rw [hsinc_out, hsinc_hopf] at hle
      linarith
    have heig1_out : (thomasEig1 b (Real.cos xOut)).re < 0 := by
      rw [(re_thomasEig1_neg_iff_add_cos_div_two hxOut_pos.ne' hxOut_sol).2]
      have hh_neg : hopfScalarEq xOut < 0 :=
        hopfScalarEq_neg_of_mem_Ioo (k + 1)
          ⟨by rw [hlobe]; exact hm.1.trans hxOut_Ioo.1, hxOut_lt_hopf⟩
      exact div_neg_of_neg_of_pos hh_neg hxOut_pos
    have hhurw_pos : (thomasJacobian b (thomasDiag xOut)).IsHurwitzStable := by
      rw [Matrix.isHurwitzStable_iff]
      intro z hz
      rw [aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff] at hz
      rcases hz with rfl | rfl | rfl
      · rw [Complex.ofReal_re]; exact heig0_out
      · exact heig1_out
      · rw [thomasEig2_re, ← thomasEig1_re]; exact heig1_out
    have hhurw_neg : (thomasJacobian b (-thomasDiag xOut)).IsHurwitzStable := by
      rw [← thomasDiag_neg, Matrix.isHurwitzStable_iff]
      intro z hz
      rw [aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff, Real.cos_neg] at hz
      rcases hz with rfl | rfl | rfl
      · rw [Complex.ofReal_re]; exact heig0_out
      · exact heig1_out
      · rw [thomasEig2_re, ← thomasEig1_re]; exact heig1_out
    exact ⟨ODE.isLocallyExpStable_of_hasFDerivAt_matrix_isHurwitzStable hxOut_sol
        (hasFDerivAt_thomasField b _) hhurw_pos,
      ODE.isLocallyExpStable_of_hasFDerivAt_matrix_isHurwitzStable hxOut_neg_sol
        (hasFDerivAt_thomasField b _) hhurw_neg⟩
  · intro hb_lt
    have hhopf_lt_xOut : hopfRoot (k + 1) < xOut := by
      by_contra hle
      push Not at hle
      have hge := hanti_sinc.antitoneOn hxOut_Icc hhopf_Icc hle
      rw [hsinc_out, hsinc_hopf] at hge
      linarith
    have heig1_pos : 0 < (thomasEig1 b (Real.cos xOut)).re := by
      rw [(re_thomasEig1_neg_iff_add_cos_div_two hxOut_pos.ne' hxOut_sol).2]
      exact div_pos
        (hopfScalarEq_pos_of_mem_Ioo (k + 1) ⟨hhopf_lt_xOut, by rw [hlobe]; exact hxOut_Ioo.2⟩)
        hxOut_pos
    have hroot_pos : Polynomial.aeval (thomasEig1 b (Real.cos xOut))
        (thomasJacobian b (thomasDiag xOut)).charpoly = 0 := by
      rw [aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff]
      exact Or.inr (Or.inl rfl)
    have hroot_neg : Polynomial.aeval (thomasEig1 b (Real.cos xOut))
        (thomasJacobian b (-thomasDiag xOut)).charpoly = 0 := by
      rw [← thomasDiag_neg, aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff, Real.cos_neg]
      exact Or.inr (Or.inl rfl)
    exact ⟨ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos hxOut_sol
        (contDiff_thomasField b (n := 1)).contDiffAt (hasFDerivAt_thomasField b _)
        ⟨_, hroot_pos, heig1_pos⟩,
      ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos hxOut_neg_sol
        (contDiff_thomasField b (n := 1)).contDiffAt (hasFDerivAt_thomasField b _)
        ⟨_, hroot_neg, heig1_pos⟩⟩

/-- **Unbounded Growth of Diagonal Equilibria as `b → 0⁺` (`main.tex:63, 120, 122`)**: for every
`N : ℕ` and every `b ∈ Ioo 0 (saddleNodeParam N)`, `thomasField b` possesses a `Finset` of at least
`4 * N + 7` distinct diagonal equilibria (`0`, `± pitchforkRoot b`, and `4` equilibria in each lobe
`0 ≤ k ≤ N`). -/
theorem exists_finset_diagonal_equilibria_card_ge (N : ℕ) {b : ℝ}
    (hb : b ∈ Ioo 0 (saddleNodeParam N)) :
    ∃ S : Finset (Fin 3 → ℝ), 4 * N + 7 ≤ S.card ∧
      ∀ u ∈ S, (∃ x : ℝ, u = thomasDiag x) ∧ thomasField b u = 0 := by
  classical
  have hs_lt1 : saddleNodeParam N < 1 := by
    have hm := sincMaxLobe_pos N
    have hgt : 1 < Real.sqrt (1 + sincMaxLobe N ^ 2) :=
      Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by nlinarith))
    rw [saddleNodeParam_eq_inv_sqrt]
    exact div_lt_one (by positivity) |>.mpr hgt
  have hb01 : b ∈ Ioo 0 1 := ⟨hb.1, hb.2.trans hs_lt1⟩
  have hbk : ∀ k ∈ Finset.range (N + 1), b ∈ Ioo 0 (saddleNodeParam k) := fun k hk ↦ by
    have hle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨hb.1, hb.2.trans_le (strictAnti_saddleNodeParam.antitone hle)⟩
  let lobePair : ℕ → Finset ℝ := fun k ↦ {innerLobeRoot k b, outerLobeRoot k b}
  let lobeUnion : Finset ℝ := (Finset.range (N + 1)).biUnion lobePair
  let posCoords : Finset ℝ := insert (pitchforkRoot b) lobeUnion
  let negCoords : Finset ℝ := posCoords.image Neg.neg
  let allCoords : Finset ℝ := insert 0 (posCoords ∪ negCoords)
  have hlobe_spec : ∀ k ∈ Finset.range (N + 1),
      innerLobeRoot k b ∈ Ioo (sincLobeLeft k) (sincMaxLobe k) ∧
        outerLobeRoot k b ∈ Ioo (sincMaxLobe k) (sincLobeLeft k + Real.pi) ∧
        thomasField b (thomasDiag (innerLobeRoot k b)) = 0 ∧
        thomasField b (thomasDiag (outerLobeRoot k b)) = 0 := fun k hk ↦ by
    have h := lobe_four_equilibria_and_stability k (hbk k hk)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  have hdisj_lobes : (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint lobePair := by
    intro j hj k hk hjk
    change Disjoint (lobePair j) (lobePair k)
    rw [Finset.disjoint_left]
    intro x hxj hxk
    have hlt_lobe : ∀ p q : ℕ, q ∈ Finset.range (N + 1) → p < q →
        ∀ u ∈ lobePair p, ∀ v ∈ lobePair q, u < v := by
      intro p q hq_mem hpq u hu v hv
      have hp_mem : p ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (lt_trans hpq (Finset.mem_range.mp hq_mem))
      obtain ⟨hpi_in, hpi_out, -⟩ := hlobe_spec p hp_mem
      obtain ⟨hqi_in, hqi_out, -⟩ := hlobe_spec q hq_mem
      have hu_lt : u < sincLobeLeft p + Real.pi := by
        simp only [lobePair, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (hpi_in.2.trans hpi_out.1).trans hpi_out.2
        · exact hpi_out.2
      have hv_gt : sincLobeLeft q < v := by
        simp only [lobePair, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hqi_in.1
        · exact (sincMaxLobe_mem_Ioo q).1.trans hqi_out.1
      have hpq_real : ((p : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hpq
      have hgap : sincLobeLeft p + Real.pi < sincLobeLeft q := by
        dsimp [sincLobeLeft]
        nlinarith [Real.pi_pos]
      exact (hu_lt.trans hgap).trans hv_gt
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact (hlt_lobe j k hk hlt x hxj x hxk).false
    · exact hjk rfl
    · exact (hlt_lobe k j hj hgt x hxk x hxj).false
  have hcard_union : lobeUnion.card = 2 * (N + 1) := by
    rw [Finset.card_biUnion hdisj_lobes]
    have hpair : ∀ k ∈ Finset.range (N + 1), (lobePair k).card = 2 := fun k hk ↦ by
      obtain ⟨hin, hout, -⟩ := hlobe_spec k hk
      exact Finset.card_pair (hin.2.trans hout.1).ne
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hpitch_not_mem : pitchforkRoot b ∉ lobeUnion := by
    intro hmem
    obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨hin, hout, -⟩ := hlobe_spec k hk
    have hp_lt : pitchforkRoot b < Real.pi := (pitchforkRoot_spec hb01).1.2
    have hleft_gt : Real.pi < sincLobeLeft k := by
      dsimp [sincLobeLeft]
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [Real.pi_pos]
    simp only [lobePair, Finset.mem_insert, Finset.mem_singleton] at hxk
    rcases hxk with h1 | h2 <;> linarith [hin.1, hout.1, (sincMaxLobe_mem_Ioo k).1]
  have hcard_pos : posCoords.card = 2 * N + 3 := by
    rw [Finset.card_insert_of_notMem hpitch_not_mem, hcard_union]
    omega
  have hpos_spec : ∀ x ∈ posCoords, 0 < x ∧ thomasField b (thomasDiag x) = 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_u
    · exact ⟨(pitchforkRoot_spec hb01).1.1, (pitchforkRoot_spec hb01).2.1⟩
    · obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx_u
      obtain ⟨hin, hout, hsin, hsout⟩ := hlobe_spec k hk
      simp only [lobePair, Finset.mem_insert, Finset.mem_singleton] at hxk
      rcases hxk with rfl | rfl
      · exact ⟨(sincLobeLeft_pos k).trans hin.1, hsin⟩
      · exact ⟨(sincMaxLobe_pos k).trans hout.1, hsout⟩
  have hdisj_pn : Disjoint posCoords negCoords := by
    rw [Finset.disjoint_left]
    intro x hxp hxn
    obtain ⟨y, hyp, rfl⟩ := Finset.mem_image.mp hxn
    linarith [(hpos_spec (-y) hxp).1, (hpos_spec y hyp).1]
  have h0_not_mem : (0 : ℝ) ∉ posCoords ∪ negCoords := by
    intro h0
    rcases Finset.mem_union.mp h0 with h0p | h0n
    · exact (hpos_spec 0 h0p).1.ne rfl
    · obtain ⟨y, hyp, hy0⟩ := Finset.mem_image.mp h0n
      exact (hpos_spec y hyp).1.ne' (neg_eq_zero.mp hy0)
  have hcard_all : allCoords.card = 4 * N + 7 := by
    rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_union_of_disjoint hdisj_pn,
      Finset.card_image_of_injective _ neg_injective, hcard_pos]
    omega
  have hdiag_inj : Function.Injective thomasDiag := fun x y hxy ↦ by
    simpa using congrFun hxy 0
  refine ⟨allCoords.image thomasDiag, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hdiag_inj, hcard_all]
  · intro u hu
    obtain ⟨x, hx_mem, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨⟨x, rfl⟩, ?_⟩
    rcases Finset.mem_insert.mp hx_mem with rfl | hx_pn
    · rw [thomasDiag_zero, thomasField_zero_vec]
    · rcases Finset.mem_union.mp hx_pn with hxp | hxn
      · exact (hpos_spec x hxp).2
      · obtain ⟨y, hyp, rfl⟩ := Finset.mem_image.mp hxn
        rw [thomasDiag_neg, thomasField_neg, (hpos_spec y hyp).2, neg_zero]

end Papers.arxiv_2408_09525
