module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.VirasoroCoadjoint
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2410_01302.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinitesimal Symmetries, Gauge Generators, and Virasoro Stabilisers

Formalisation of §2.4–2.6 of Blau and Youmans (`arXiv:2410.01302v1`) under standard Lean axioms:
Fefferman–Graham (FG) gauge-preserving vector fields, asymptotic triviality rigidity, residual
bulk symmetry vector fields and their Barnich–Troessaert (BT) bracket isomorphism with the Witt
algebra, $\mathfrak{sl}(2,\mathbb{R})$ gauge generators, Cartan's magic formula and coframe
rotation decomposition, and Killing isometries vs. Virasoro stabilisers for non-degenerate and
degenerate constant potentials $L_{0,n} = n^2/4$.

## Main declarations

- `metricLieDeriv_fg_00`, `metricLieDeriv_fg_01`, `metricLieDeriv_fg_10`,
  `metricLieDeriv_fg_gauge_iff`, `hasDerivAt_fg_phiPart`, `fg_gauge_phiPart_eq`,
  `fg_gauge_rigidity_of_circle_vanish`, `fg_gauge_rigidity_of_atTop_vanish`, `fg_gauge_rigidity`.
- `fgKillVec_preserves_fg_gauge`, `metricLieDeriv_fgKillVec_11`,
  `fgKillVec_unique_of_Killing_bc`, `fgKillVec_add`, `fgKillVec_smul`,
  `lieBracket_fgKillVec_sub_eq_variation`, `fgKillBTBracket_eq`.
- `fgGaugeGen_add`, `fgGaugeGen_smul`, `covariantDeriv_fgConn_fgGaugeGen`,
  `fgGaugeGen_unique_of_covariantDeriv`, `curvature_fgConn`,
  `covariantDeriv_interiorConn_sub_lieDerivConn`,
  `lieDerivConn_eq_covariantDeriv_interiorConn_of_flat`,
  `fgGaugeGen_eq_interiorConn_add_so2InfMat`.
- `fgGaugeGen_commutator_add_witt`, `not_fgGaugeGen_commutator_sub_eq`, `not_fgGaugeBTBracket_eq`,
  `fgGaugeBTBracketRepaired` (`fgGaugeBTBracketRepaired_def`, `fgGaugeBTBracketRepaired_apply`),
  `fgGaugeBTBracketRepaired_eq`, `neg_fgGaugeGen_is_lie_hom`.
- `isKilling_fgKillVec_iff`, `virasoroInf_const_one`, `fgKillVec_const_one`,
  `virasoroInf_const_periodic_eq_const`, `degStab0`, `degStab1`, `degStab2` (with `_def`,
  `_apply`, `contDiff_*`, `periodic_*`), `virasoroInf_degStab0`, `virasoroInf_degStab1`,
  `virasoroInf_degStab2`, `virasoroInf_degenerate_eq_linear_comb`, `fgKillVec_degStab1`,
  `fgKillVec_degStab2`, `fgKillVec_degStab1_shifted`, `fgKillVec_degStab2_shifted`,
  `not_fgKillVec_degStab1_unshifted_coth`, `wittBracket_degStab0_degStab1`,
  `wittBracket_degStab0_degStab2`, `wittBracket_degStab1_degStab2`,
  `fgKillBTBracket_eq_lieBracket_of_stabiliser`, `lieBracket_fgKillVec_of_stabiliser`.

## Source correspondence

- `main.tex` §2.4 (`sub:diffbc`, lines 1191–1354): eqs. (2.40)–(2.47) / `eq:FG_cond_metric`,
  `eq:xi_FG`, `eq:Killing`, `eq:xi`, `eq:dxil`, `eq:BT_bracket`, `eq:btv1`.
- `main.tex` §2.5 (`sec:Fred`, lines 1357–1461): eqs. (2.44)–(2.53) / `eq:Xvl`, `eq:delta_L`,
  `eq:btv2`, `eq:XLR`.
- `main.tex` §2.6 (`sec:Isom`, lines 1464–1553): eqs. (2.54)–(2.57) / `eq:delta_v_L_Isom`,
  `eq:xi0`, `eq:xi12`.

## Formalization notes

- §2.5 eqs. (2.47)–(2.49) (`main.tex:1389–1415`): under the Witt bracket
  $[v, w] = v w' - v' w$ fixed by eq. (2.56) (`main.tex:1517`), the gauge generators satisfy
  $[X_v(L), X_w(L)] + X_{[v,w]}(L) = -\delta_{X_v(L)} X_w(L) + \delta_{X_w(L)} X_v(L)$
  (`fgGaugeGen_commutator_add_witt`), so `not_fgGaugeGen_commutator_sub_eq` and
  `not_fgGaugeBTBracket_eq` refute the literal sign in eqs. (2.47) and (2.49); reversing the
  variation signs in `fgGaugeBTBracketRepaired` yields
  $[\![X_v(L), X_w(L)]\!]_{\mathrm{rep}} = -X_{[v,w]}(L)$ (`fgGaugeBTBracketRepaired_eq`),
  making $v \mapsto -X_v(L)$ a Lie algebra homomorphism (`neg_fgGaugeGen_is_lie_hom`).
- §2.6 eq. (2.55) (`main.tex:1508–1512`): the formula writes $\coth(\rho)$ for the unshifted FG
  radial coordinate $\rho$, omitting the coordinate shift $\rho = \rho_0 + \log(n/2)$ from §2.3
  (`main.tex:930`). `not_fgKillVec_degStab1_unshifted_coth` refutes the literal unshifted identity
  at $n = 1, \rho = 1, \varphi = 0$, while `fgKillVec_degStab1_shifted` and
  `fgKillVec_degStab2_shifted` establish the exact $\coth(\rho_0)$ formulas in the shifted radial
  coordinate $\rho_0$.
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open scoped ContDiff Matrix.Norms.Operator Topology

/-! ### Private Helpers -/

private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1
  | 0 => .inl rfl
  | 1 => .inr rfl

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

@[simp] private lemma mat2_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl
@[simp] private lemma mat2_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl
@[simp] private lemma mat2_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl
@[simp] private lemma mat2_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

private def matEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  ⟨⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    LinearMap.continuous_of_finiteDimensional _⟩

private lemma partialRho_matrix_apply {X : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {p : ℝ × ℝ} (hX : DifferentiableAt ℝ (fun r ↦ X (r, p.2)) p.1) (i j : Fin 2) :
    partialRho X p i j = partialRho (fun q ↦ X q i j) p := by
  rw [partialRho_def, partialRho_def]
  exact ((matEntryCLM i j).hasFDerivAt.comp_hasDerivAt p.1 hX.hasDerivAt).deriv.symm

private lemma partialPhi_matrix_apply {X : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {p : ℝ × ℝ} (hX : DifferentiableAt ℝ (fun φ ↦ X (p.1, φ)) p.2) (i j : Fin 2) :
    partialPhi X p i j = partialPhi (fun q ↦ X q i j) p := by
  rw [partialPhi_def, partialPhi_def]
  exact ((matEntryCLM i j).hasFDerivAt.comp_hasDerivAt p.2 hX.hasDerivAt).deriv.symm

private lemma fgMetricGφφ_eq_exp_mul (L : ℝ → ℝ) (ρ φ : ℝ) :
    fgMetricGφφ L ρ φ = Real.exp (-2 * ρ) * (Real.exp (2 * ρ) - L φ) ^ 2 := by
  simp only [fgMetricGφφ_def, neg_mul, Real.exp_neg, two_mul, Real.exp_add]
  field_simp [Real.exp_ne_zero ρ]

private lemma fgMetricGφφ_ne_zero_iff (L : ℝ → ℝ) (ρ φ : ℝ) :
    fgMetricGφφ L ρ φ ≠ 0 ↔ Real.exp (2 * ρ) - L φ ≠ 0 := by
  rw [fgMetricGφφ_eq_exp_mul, mul_ne_zero_iff, sq_eq_zero_iff.ne]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Real.exp_ne_zero _, h⟩⟩

private lemma const_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f 0 x) : f a = f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) fun x hx ↦ hf x ⟨hx.1.le, hx.2.le⟩
    linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]

private lemma const_of_hasDerivAt_zero_on_Ioi {f : ℝ → ℝ} {R : ℝ}
    (hf : ∀ r : ℝ, R < r → HasDerivAt f 0 r) {a b : ℝ} (ha : R < a) (hb : R < b) :
    f a = f b := (le_total a b).elim
  (fun h ↦ const_of_hasDerivAt_zero_Icc h fun x hx ↦ hf x (ha.trans_le hx.1))
  (fun h ↦ (const_of_hasDerivAt_zero_Icc h fun x hx ↦ hf x (hb.trans_le hx.1)).symm)

private lemma eq_const_of_hasDerivAt_zero_on_Ioi_tendsto {f : ℝ → ℝ} {R c : ℝ}
    (hf : ∀ r : ℝ, R < r → HasDerivAt f 0 r) (htend : Tendsto f atTop (𝓝 c))
    {ρ : ℝ} (hρ : R < ρ) : f ρ = c :=
  tendsto_nhds_unique (tendsto_nhds_of_eventually_eq (by
    filter_upwards [eventually_gt_atTop R] with r hr
    exact const_of_hasDerivAt_zero_on_Ioi hf hr hρ)) htend

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x := by
  simpa [Function.comp_def, smul_eq_mul] using
    (Real.hasDerivAt_exp (c * x)).scomp x (by simpa using (hasDerivAt_id x).const_mul c)

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
  simpa [neg_one_mul] using hasDerivAt_exp_mul (-1) x

private lemma hasDerivAt_cos_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-c * Real.sin (c * x)) x := by
  simpa [Function.comp_def, smul_eq_mul, mul_neg, neg_mul] using
    (Real.hasDerivAt_cos (c * x)).scomp x (by simpa using (hasDerivAt_id x).const_mul c)

private lemma hasDerivAt_sin_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (c * Real.cos (c * x)) x := by
  simpa [Function.comp_def, smul_eq_mul] using
    (Real.hasDerivAt_sin (c * x)).scomp x (by simpa using (hasDerivAt_id x).const_mul c)

private lemma eq_const_mul_exp_of_partialRho {f : ℝ × ℝ → ℝ} (c : ℝ)
    (hf : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun r ↦ f (r, p.2)) p.1)
    (hode : ∀ p : ℝ × ℝ, partialRho f p = c * f p) (p : ℝ × ℝ) :
    Real.exp (-c * p.1) * f p = f (0, p.2) := by
  have hdiff : Differentiable ℝ (fun r ↦ Real.exp (-c * r) * f (r, p.2)) := fun r ↦
    (hasDerivAt_exp_mul (-c) r).differentiableAt.mul (hf (r, p.2))
  have hderiv0 : ∀ r : ℝ, deriv (fun t ↦ Real.exp (-c * t) * f (t, p.2)) r = 0 := fun r ↦ by
    have hfr : HasDerivAt (fun t ↦ f (t, p.2)) (c * f (r, p.2)) r := by
      have h := hode (r, p.2); rw [partialRho_def] at h; rw [← h]; exact (hf (r, p.2)).hasDerivAt
    convert ((hasDerivAt_exp_mul (-c) r).fun_mul hfr).deriv using 1; ring
  simpa using is_const_of_deriv_eq_zero hdiff hderiv0 p.1 0

private lemma hasDerivAt_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv] at hf
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hf.2.2.differentiable (by decide)) x).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_two_of_contDiff_three {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (x : ℝ) : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
  have h2 : ContDiff ℝ 1 (iteratedDeriv 2 f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (contDiff_succ_iff_deriv.mp (contDiff_succ_iff_deriv.mp hf).2.2).2.2
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2)]
  exact ((h2.differentiable (by decide)) x).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (((iteratedDeriv_eq_iterate (f := f) ▸ hf.iterate_deriv n).differentiable
    (by decide)) x).hasDerivAt

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) + 1 from rfl, contDiffAt_succ_iff_hasFDerivAt] at hf
  obtain ⟨f', ⟨u, hu, hfu⟩, hf'cd⟩ := hf
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
    (hf'cd.differentiableAt (by decide))).congr_of_eventuallyEq (by
      filter_upwards [hu] with y hy; exact (hfu y hy).hasDerivAt.deriv)

private lemma iteratedDeriv_const_zero (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    iteratedDeriv n (fun _ : ℝ ↦ c) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iteratedDeriv_succ', show deriv (fun _ : ℝ ↦ c) = 0 from funext fun y ↦ deriv_const y c]
  clear hn; induction m generalizing x with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, show iteratedDeriv k 0 = 0 from funext ih]; simp

private lemma deriv_add_eq {v₁ v₂ : ℝ → ℝ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂) :
    (∀ x, deriv (v₁ + v₂) x = deriv v₁ x + deriv v₂ x) ∧
      (∀ x, iteratedDeriv 2 (v₁ + v₂) x = iteratedDeriv 2 v₁ x + iteratedDeriv 2 v₂ x) :=
  let hd1 x := ((hv₁.differentiable (by decide) x).hasDerivAt.add
    (hv₂.differentiable (by decide) x).hasDerivAt).deriv
  ⟨hd1, fun x ↦ by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, funext hd1]
    exact ((hasDerivAt_deriv_of_contDiff_two hv₁ x).fun_add
      (hasDerivAt_deriv_of_contDiff_two hv₂ x)).deriv⟩

private lemma deriv_smul_eq (c : ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    (∀ x, deriv (c • v) x = c * deriv v x) ∧
      (∀ x, iteratedDeriv 2 (c • v) x = c * iteratedDeriv 2 v x) :=
  let hd1 x := ((hv.differentiable (by decide) x).hasDerivAt.const_smul c).deriv
  ⟨hd1, fun x ↦ by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, funext hd1]
    exact ((hasDerivAt_deriv_of_contDiff_two hv x).const_mul c).deriv⟩

private lemma hasDerivAt_mat2 {a b c d : ℝ → ℝ} {a' b' c' d' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) :
    HasDerivAt (fun t ↦ mat2 (a t) (b t) (c t) (d t)) (mat2 a' b' c' d') x := by
  have hdec (p q r s : ℝ) : mat2 p q r s = p • mat2 1 0 0 0 + q • mat2 0 1 0 0 +
      r • mat2 0 0 1 0 + s • mat2 0 0 0 1 := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
  rw [funext fun t ↦ hdec (a t) (b t) (c t) (d t), hdec a' b' c' d']
  exact (((ha.smul_const (mat2 1 0 0 0)).fun_add (hb.smul_const (mat2 0 1 0 0))).fun_add
    (hc.smul_const (mat2 0 0 1 0))).fun_add (hd.smul_const (mat2 0 0 0 1))

private lemma iteratedDeriv_two_wittBracket {v w : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : ℝ) :
    iteratedDeriv 2 (Dynamics.wittBracket v w) x =
      v x * iteratedDeriv 3 w x + deriv v x * iteratedDeriv 2 w x -
        iteratedDeriv 2 v x * deriv w x - iteratedDeriv 3 v x * w x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (Dynamics.wittBracket v w) = fun y ↦
    v y * iteratedDeriv 2 w y - iteratedDeriv 2 v y * w y from
      funext (Dynamics.deriv_wittBracket hv hw)]
  rw [(((hv.differentiable (by decide) x).hasDerivAt.fun_mul
    (hasDerivAt_iteratedDeriv_infty hw 2 x)).fun_sub
    ((hasDerivAt_iteratedDeriv_infty hv 2 x).fun_mul
      (hw.differentiable (by decide) x).hasDerivAt)).deriv]; ring

private lemma periodic_deriv_of_periodic {T : ℝ} {f : ℝ → ℝ} (hf : Periodic f T) :
    Periodic (deriv f) T := fun x ↦ by
  rw [← deriv_comp_add_const f T x, show (fun y ↦ f (y + T)) = f from funext hf]

private lemma ode_second_order_sin_cos_unique {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) {κ : ℝ}
    (hκ : 0 < κ) (hode : ∀ x : ℝ, iteratedDeriv 2 w x + κ ^ 2 * w x = 0) :
    ∀ x : ℝ, w x = w 0 * Real.cos (κ * x) + (deriv w 0 / κ) * Real.sin (κ * x) := by
  let a : ℝ := w 0; let b : ℝ := deriv w 0 / κ
  let u : ℝ → ℝ := fun x ↦ a * Real.cos (κ * x) + b * Real.sin (κ * x)
  let u' : ℝ → ℝ := fun x ↦ -κ * a * Real.sin (κ * x) + κ * b * Real.cos (κ * x)
  have hu x : HasDerivAt u (u' x) x := by
    convert ((hasDerivAt_cos_mul κ x).const_mul a).fun_add
      ((hasDerivAt_sin_mul κ x).const_mul b) using 1; ring
  have hu' x : HasDerivAt u' (-κ ^ 2 * u x) x := by
    convert ((hasDerivAt_sin_mul κ x).const_mul (-κ * a)).fun_add
      ((hasDerivAt_cos_mul κ x).const_mul (κ * b)) using 1; simp only [u]; ring
  have hE x : HasDerivAt (fun t ↦ κ ^ 2 * (w t - u t) ^ 2 + (deriv w t - u' t) ^ 2) 0 x := by
    have hw2 : HasDerivAt (deriv w) (-κ ^ 2 * w x) x := by
      simpa only [show iteratedDeriv 2 w x = -κ ^ 2 * w x from by linarith [hode x]] using
        hasDerivAt_deriv_of_contDiff_two hw x
    have hd := ((hw.differentiable (by decide) x).hasDerivAt).fun_sub (hu x)
    have hd' : HasDerivAt (fun t ↦ deriv w t - u' t) (-κ ^ 2 * (w x - u x)) x := by
      convert hw2.fun_sub (hu' x) using 1; ring
    convert ((hd.fun_pow 2).const_mul (κ ^ 2)).fun_add (hd'.fun_pow 2) using 1; ring
  intro x
  have hEx := is_const_of_deriv_eq_zero (fun r ↦ (hE r).differentiableAt)
    (fun r ↦ (hE r).deriv) x 0
  have hE0 : κ ^ 2 * (w 0 - u 0) ^ 2 + (deriv w 0 - u' 0) ^ 2 = 0 := by
    simp [u, u', a, b, mul_div_cancel₀ _ hκ.ne']
  have hdx : (w x - u x) ^ 2 = 0 := (mul_eq_zero.mp (by
    linarith [hEx, hE0, mul_nonneg (sq_nonneg κ) (sq_nonneg (w x - u x)),
      sq_nonneg (deriv w x - u' x)])).resolve_left (pow_ne_zero 2 hκ.ne')
  linarith [sq_eq_zero_iff.mp hdx]

/-! ### 1. §2.4 Diffeomorphism Symmetries and Virasoro Coadjoint Orbits -/

/-- Exact $(0, 0)$-component of the Lie derivative of the Fefferman–Graham metric along `ξ`. -/
theorem metricLieDeriv_fg_00 (ξ : CylVecField) (L : ℝ → ℝ) (p : ℝ × ℝ) :
    metricLieDeriv ξ (fgMetricTensor L) p 0 0 = 2 * partialRho ξ.rhoPart p := by
  simp [metricLieDeriv_00, partialRho_def, partialPhi_def]

/-- Exact $(0, 1)$-component of the Lie derivative of the Fefferman–Graham metric along `ξ`. -/
theorem metricLieDeriv_fg_01 (ξ : CylVecField) (L : ℝ → ℝ) (p : ℝ × ℝ) :
    metricLieDeriv ξ (fgMetricTensor L) p 0 1 =
      partialPhi ξ.rhoPart p + partialRho ξ.phiPart p * fgMetricGφφ L p.1 p.2 := by
  simp [metricLieDeriv_01, partialRho_def, partialPhi_def]

/-- Exact $(1, 0)$-component of the Lie derivative of the Fefferman–Graham metric along `ξ`. -/
theorem metricLieDeriv_fg_10 (ξ : CylVecField) (L : ℝ → ℝ) (p : ℝ × ℝ) :
    metricLieDeriv ξ (fgMetricTensor L) p 1 0 =
      partialPhi ξ.rhoPart p + partialRho ξ.phiPart p * fgMetricGφφ L p.1 p.2 := by
  simp [metricLieDeriv_10, partialRho_def, partialPhi_def]

/-- Characterization of infinitesimal diffeomorphisms preserving the Fefferman–Graham gauge. -/
theorem metricLieDeriv_fg_gauge_iff (ξ : CylVecField) (L : ℝ → ℝ) (p : ℝ × ℝ)
    (hg : fgMetricGφφ L p.1 p.2 ≠ 0) :
    metricLieDeriv ξ (fgMetricTensor L) p 0 0 = 0 ∧
        metricLieDeriv ξ (fgMetricTensor L) p 0 1 = 0 ↔
      partialRho ξ.rhoPart p = 0 ∧
        partialRho ξ.phiPart p = -(partialPhi ξ.rhoPart p) / fgMetricGφφ L p.1 p.2 := by
  rw [metricLieDeriv_fg_00, metricLieDeriv_fg_01]
  exact ⟨fun ⟨h00, h01⟩ ↦ ⟨by linarith, (eq_div_iff hg).mpr (by linarith)⟩,
    fun ⟨hr, hp⟩ ↦ ⟨by rw [hr, mul_zero], by rw [hp, div_mul_cancel₀ _ hg]; ring⟩⟩

/-- Radial antiderivative identity for the angular component of an FG-preserving vector field. -/
theorem hasDerivAt_fg_phiPart (L σ v : ℝ → ℝ) {ρ φ : ℝ} (hρ : Real.exp (2 * ρ) ≠ L φ) :
    HasDerivAt (fun r ↦ v φ + deriv σ φ / (2 * (Real.exp (2 * r) - L φ)))
      (-deriv σ φ / fgMetricGφφ L ρ φ) ρ := by
  have hden : HasDerivAt (fun r ↦ 2 * (Real.exp (2 * r) - L φ)) (4 * Real.exp (2 * ρ)) ρ := by
    convert ((hasDerivAt_exp_mul 2 ρ).sub_const (L φ)).const_mul (2 : ℝ) using 1; ring
  have hne : 2 * (Real.exp (2 * ρ) - L φ) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hρ)
  have htot := (hasDerivAt_const ρ (v φ)).fun_add ((hden.fun_inv hne).const_mul (deriv σ φ))
  rw [show (fun r ↦ v φ + deriv σ φ * (2 * (Real.exp (2 * r) - L φ))⁻¹) =
    fun r ↦ v φ + deriv σ φ / (2 * (Real.exp (2 * r) - L φ)) from
      funext fun _ ↦ by rw [div_eq_mul_inv]] at htot
  convert htot using 1; rw [fgMetricGφφ_eq_exp_mul, neg_mul, Real.exp_neg]
  field_simp [hne, Real.exp_ne_zero (2 * ρ)]; ring

private lemma fg_gauge_phiPart_eq_of_partialPhi (ξ : CylVecField) (L σ v : ℝ → ℝ)
    {R ρ φ : ℝ} (hρ : R < ρ) (hdom : ∀ r : ℝ, R < r → Real.exp (2 * r) ≠ L φ)
    (hdiff : ∀ r : ℝ, R < r → DifferentiableAt ℝ (fun t ↦ ξ.phiPart (t, φ)) r)
    (hphi : ∀ r : ℝ, R < r → partialPhi ξ.rhoPart (r, φ) = deriv σ φ)
    (h01 : ∀ r : ℝ, R < r → metricLieDeriv ξ (fgMetricTensor L) (r, φ) 0 1 = 0)
    (htend : Tendsto (fun r ↦ ξ.phiPart (r, φ)) atTop (𝓝 (v φ))) :
    ξ.phiPart (ρ, φ) = v φ + deriv σ φ / (2 * (Real.exp (2 * ρ) - L φ)) := by
  let G : ℝ → ℝ := fun r ↦ v φ + deriv σ φ / (2 * (Real.exp (2 * r) - L φ))
  have hderiv_diff : ∀ r : ℝ, R < r → HasDerivAt (fun t ↦ ξ.phiPart (t, φ) - G t) 0 r :=
    fun r hr ↦ by
      have hGφφ := (fgMetricGφφ_ne_zero_iff L r φ).mpr (sub_ne_zero.mpr (hdom r hr))
      have h01r := h01 r hr; rw [metricLieDeriv_fg_01, hphi r hr] at h01r
      have hpr : partialRho ξ.phiPart (r, φ) = -deriv σ φ / fgMetricGφφ L r φ :=
        (eq_div_iff hGφφ).mpr (by linarith)
      have hξr : HasDerivAt (fun t ↦ ξ.phiPart (t, φ)) (-deriv σ φ / fgMetricGφφ L r φ) r := by
        rw [← hpr, partialRho_def]; exact (hdiff r hr).hasDerivAt
      simpa [sub_self] using hξr.fun_sub (hasDerivAt_fg_phiPart L σ v (hdom r hr))
  have hG_tend : Tendsto G atTop (𝓝 (v φ)) := by
    have hsub := tendsto_atTop_add_const_right atTop (-L φ)
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    simpa [G, Function.comp_def, sub_eq_add_neg] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (hsub.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  linarith [eq_const_of_hasDerivAt_zero_on_Ioi_tendsto hderiv_diff
    (by simpa [sub_self] using htend.sub hG_tend) hρ]

/-- Explicit integration of the angular FG gauge condition from asymptotic boundary data. -/
theorem fg_gauge_phiPart_eq (ξ : CylVecField) (L σ v : ℝ → ℝ) {R ρ φ : ℝ} (hρ : R < ρ)
    (hdom : ∀ r : ℝ, R < r → Real.exp (2 * r) ≠ L φ)
    (hdiff : ∀ r : ℝ, R < r → DifferentiableAt ℝ (fun t ↦ ξ.phiPart (t, φ)) r)
    (hrho : ∀ p : ℝ × ℝ, R < p.1 → ξ.rhoPart p = σ p.2)
    (h01 : ∀ r : ℝ, R < r → metricLieDeriv ξ (fgMetricTensor L) (r, φ) 0 1 = 0)
    (htend : Tendsto (fun r ↦ ξ.phiPart (r, φ)) atTop (𝓝 (v φ))) :
    ξ.phiPart (ρ, φ) = v φ + deriv σ φ / (2 * (Real.exp (2 * ρ) - L φ)) :=
  fg_gauge_phiPart_eq_of_partialPhi ξ L σ v hρ hdom hdiff (fun r hr ↦ by
    rw [partialPhi_def,
      show (fun φ' ↦ ξ.rhoPart (r, φ')) = σ from funext fun φ' ↦ hrho (r, φ') hr]) h01 htend

private lemma fg_gauge_hasDerivAt_zero_ray (ξ : CylVecField) (L : ℝ → ℝ) (R : ℝ)
    (hdiff : ∀ p : ℝ × ℝ, R < p.1 →
      DifferentiableAt ℝ (fun r ↦ ξ.rhoPart (r, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun r ↦ ξ.phiPart (r, p.2)) p.1)
    (hG : ∀ p : ℝ × ℝ, R < p.1 → fgMetricGφφ L p.1 p.2 ≠ 0)
    (hfg : ∀ p : ℝ × ℝ, R < p.1 →
      metricLieDeriv ξ (fgMetricTensor L) p 0 0 = 0 ∧
      metricLieDeriv ξ (fgMetricTensor L) p 0 1 = 0) :
    (∀ φ r : ℝ, R < r → HasDerivAt (fun t ↦ ξ.rhoPart (t, φ)) 0 r) ∧
      ((∀ p : ℝ × ℝ, R < p.1 → ξ.rhoPart p = 0) →
        ∀ φ r : ℝ, R < r → HasDerivAt (fun t ↦ ξ.phiPart (t, φ)) 0 r) := by
  refine ⟨fun φ r hr ↦ ?_, fun hrho φ r hr ↦ ?_⟩
  · rw [← ((metricLieDeriv_fg_gauge_iff ξ L (r, φ) (hG (r, φ) hr)).mp (hfg (r, φ) hr)).1,
      partialRho_def]; exact (hdiff (r, φ) hr).1.hasDerivAt
  · have h1 := ((metricLieDeriv_fg_gauge_iff ξ L (r, φ) (hG (r, φ) hr)).mp (hfg (r, φ) hr)).2
    have hφ : partialPhi ξ.rhoPart (r, φ) = 0 := by
      rw [partialPhi_def, show (fun φ' ↦ ξ.rhoPart (r, φ')) = fun _ ↦ (0 : ℝ) from
        funext fun φ' ↦ hrho (r, φ') hr, deriv_const]
    rw [hφ, neg_zero, zero_div] at h1; rw [← h1, partialRho_def]
    exact (hdiff (r, φ) hr).2.hasDerivAt

/-- Rigidity of FG-preserving vector fields vanishing on a finite constant-$\rho$ circle. -/
theorem fg_gauge_rigidity_of_circle_vanish (ξ : CylVecField) (L : ℝ → ℝ) (R ρ₀ : ℝ)
    (hR₀ : R < ρ₀)
    (hdiff : ∀ p : ℝ × ℝ, R < p.1 →
      DifferentiableAt ℝ (fun r ↦ ξ.rhoPart (r, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun r ↦ ξ.phiPart (r, p.2)) p.1)
    (hG : ∀ p : ℝ × ℝ, R < p.1 → fgMetricGφφ L p.1 p.2 ≠ 0)
    (hfg : ∀ p : ℝ × ℝ, R < p.1 →
      metricLieDeriv ξ (fgMetricTensor L) p 0 0 = 0 ∧
      metricLieDeriv ξ (fgMetricTensor L) p 0 1 = 0)
    (hvan : ∀ φ : ℝ, ξ.rhoPart (ρ₀, φ) = 0 ∧ ξ.phiPart (ρ₀, φ) = 0) :
    ∀ p : ℝ × ℝ, R < p.1 → ξ.rhoPart p = 0 ∧ ξ.phiPart p = 0 := by
  have ⟨hd_r, hd_φ⟩ := fg_gauge_hasDerivAt_zero_ray ξ L R hdiff hG hfg
  have hrho p (hp : R < p.1) : ξ.rhoPart p = 0 := by
    simpa [(hvan p.2).1] using const_of_hasDerivAt_zero_on_Ioi (hd_r p.2) hp hR₀
  exact fun p hp ↦ ⟨hrho p hp, by
    simpa [(hvan p.2).2] using const_of_hasDerivAt_zero_on_Ioi (hd_φ hrho p.2) hp hR₀⟩

/-- Rigidity of FG-preserving vector fields vanishing asymptotically as $\rho \to +\infty$. -/
theorem fg_gauge_rigidity_of_atTop_vanish (ξ : CylVecField) (L : ℝ → ℝ) (R : ℝ)
    (hdiff : ∀ p : ℝ × ℝ, R < p.1 →
      DifferentiableAt ℝ (fun r ↦ ξ.rhoPart (r, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun r ↦ ξ.phiPart (r, p.2)) p.1)
    (hG : ∀ p : ℝ × ℝ, R < p.1 → fgMetricGφφ L p.1 p.2 ≠ 0)
    (hfg : ∀ p : ℝ × ℝ, R < p.1 →
      metricLieDeriv ξ (fgMetricTensor L) p 0 0 = 0 ∧
      metricLieDeriv ξ (fgMetricTensor L) p 0 1 = 0)
    (htend : ∀ φ : ℝ,
      Tendsto (fun ρ ↦ ξ.rhoPart (ρ, φ)) atTop (𝓝 0) ∧
      Tendsto (fun ρ ↦ ξ.phiPart (ρ, φ)) atTop (𝓝 0)) :
    ∀ p : ℝ × ℝ, R < p.1 → ξ.rhoPart p = 0 ∧ ξ.phiPart p = 0 := by
  have ⟨hd_r, hd_φ⟩ := fg_gauge_hasDerivAt_zero_ray ξ L R hdiff hG hfg
  have hrho p (hp : R < p.1) : ξ.rhoPart p = 0 :=
    eq_const_of_hasDerivAt_zero_on_Ioi_tendsto (hd_r p.2) (htend p.2).1 hp
  exact fun p hp ↦ ⟨hrho p hp,
    eq_const_of_hasDerivAt_zero_on_Ioi_tendsto (hd_φ hrho p.2) (htend p.2).2 hp⟩

/-- Combined asymptotically trivial diffeomorphism rigidity in the Fefferman–Graham gauge. -/
theorem fg_gauge_rigidity (ξ : CylVecField) (L : ℝ → ℝ) (R : ℝ)
    (hdiff : ∀ p : ℝ × ℝ, R < p.1 →
      DifferentiableAt ℝ (fun r ↦ ξ.rhoPart (r, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun r ↦ ξ.phiPart (r, p.2)) p.1)
    (hG : ∀ p : ℝ × ℝ, R < p.1 → fgMetricGφφ L p.1 p.2 ≠ 0)
    (hfg : ∀ p : ℝ × ℝ, R < p.1 →
      metricLieDeriv ξ (fgMetricTensor L) p 0 0 = 0 ∧
      metricLieDeriv ξ (fgMetricTensor L) p 0 1 = 0)
    (hvan : (∃ ρ₀ : ℝ, R < ρ₀ ∧ ∀ φ : ℝ, ξ.rhoPart (ρ₀, φ) = 0 ∧ ξ.phiPart (ρ₀, φ) = 0) ∨
      (∀ φ : ℝ, Tendsto (fun ρ ↦ ξ.rhoPart (ρ, φ)) atTop (𝓝 0) ∧
        Tendsto (fun ρ ↦ ξ.phiPart (ρ, φ)) atTop (𝓝 0))) :
    ∀ p : ℝ × ℝ, R < p.1 → ξ.rhoPart p = 0 ∧ ξ.phiPart p = 0 := by
  rcases hvan with ⟨ρ₀, hR₀, hc⟩ | ht
  · exact fg_gauge_rigidity_of_circle_vanish ξ L R ρ₀ hR₀ hdiff hG hfg hc
  · exact fg_gauge_rigidity_of_atTop_vanish ξ L R hdiff hG hfg ht

private lemma partialRho_fgKillVec_rhoPart (L v : ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho (fgKillVec L v).rhoPart p = 0 := by
  rw [partialRho_def, show (fun r ↦ (fgKillVec L v).rhoPart (r, p.2)) =
    fun _ ↦ -deriv v p.2 from funext fun r ↦ fgKillVec_rhoPart L v (r, p.2), deriv_const]

private lemma partialPhi_fgKillVec_rhoPart (L v : ℝ → ℝ) (p : ℝ × ℝ) (hv : ContDiff ℝ 2 v) :
    partialPhi (fgKillVec L v).rhoPart p = -iteratedDeriv 2 v p.2 := by
  rw [partialPhi_def, show (fun φ ↦ (fgKillVec L v).rhoPart (p.1, φ)) =
    fun φ ↦ -deriv v φ from funext fun φ ↦ fgKillVec_rhoPart L v (p.1, φ)]
  exact (hasDerivAt_deriv_of_contDiff_two hv p.2).fun_neg.deriv

private lemma partialRho_fgKillVec_phiPart (L v : ℝ → ℝ) (p : ℝ × ℝ)
    (hdom : Real.exp (2 * p.1) - L p.2 ≠ 0) :
    partialRho (fgKillVec L v).phiPart p =
      iteratedDeriv 2 v p.2 * Real.exp (2 * p.1) / (Real.exp (2 * p.1) - L p.2) ^ 2 := by
  rw [partialRho_def, show (fun r ↦ (fgKillVec L v).phiPart (r, p.2)) = fun r ↦
    v p.2 - iteratedDeriv 2 v p.2 * (2 * (Real.exp (2 * r) - L p.2))⁻¹ from funext fun r ↦ by
      rw [fgKillVec_phiPart, div_eq_mul_inv]]
  have hden : HasDerivAt (fun r ↦ 2 * (Real.exp (2 * r) - L p.2)) (4 * Real.exp (2 * p.1)) p.1 :=
    by convert ((hasDerivAt_exp_mul 2 p.1).sub_const (L p.2)).const_mul (2 : ℝ) using 1; ring
  have hne : 2 * (Real.exp (2 * p.1) - L p.2) ≠ 0 := mul_ne_zero two_ne_zero hdom
  rw [((hasDerivAt_const p.1 (v p.2)).fun_sub
    ((hden.fun_inv hne).const_mul (iteratedDeriv 2 v p.2))).deriv]
  field_simp [hne, hdom]; ring

private lemma partialPhi_fgKillVec_phiPart (L v : ℝ → ℝ) (p : ℝ × ℝ) (hv : ContDiff ℝ 3 v)
    (hL : DifferentiableAt ℝ L p.2) (hdom : Real.exp (2 * p.1) - L p.2 ≠ 0) :
    partialPhi (fgKillVec L v).phiPart p =
      deriv v p.2 - iteratedDeriv 3 v p.2 / (2 * (Real.exp (2 * p.1) - L p.2)) -
        iteratedDeriv 2 v p.2 * deriv L p.2 / (2 * (Real.exp (2 * p.1) - L p.2) ^ 2) := by
  rw [partialPhi_def, show (fun φ ↦ (fgKillVec L v).phiPart (p.1, φ)) =
    fun φ ↦ v φ - iteratedDeriv 2 v φ / (2 * (Real.exp (2 * p.1) - L φ)) from
      funext fun φ ↦ fgKillVec_phiPart L v (p.1, φ)]
  have hden : HasDerivAt (fun φ ↦ 2 * (Real.exp (2 * p.1) - L φ)) (-2 * deriv L p.2) p.2 := by
    convert ((hasDerivAt_const p.2 _).fun_sub hL.hasDerivAt).const_mul (2 : ℝ) using 1; ring
  have hne : 2 * (Real.exp (2 * p.1) - L p.2) ≠ 0 := mul_ne_zero two_ne_zero hdom
  rw [(((hv.differentiable (by decide)) p.2).hasDerivAt.fun_sub
    ((hasDerivAt_iteratedDeriv_two_of_contDiff_three hv p.2).fun_div hden hne)).deriv]
  field_simp [hne, hdom]; ring

/-- The asymptotic symmetry vector field `fgKillVec L v` preserves the Fefferman–Graham gauge. -/
theorem fgKillVec_preserves_fg_gauge (L v : ℝ → ℝ) (p : ℝ × ℝ) (hv : ContDiff ℝ 3 v)
    (hdom : Real.exp (2 * p.1) - L p.2 ≠ 0) :
    metricLieDeriv (fgKillVec L v) (fgMetricTensor L) p 0 0 = 0 ∧
      metricLieDeriv (fgKillVec L v) (fgMetricTensor L) p 0 1 = 0 ∧
      metricLieDeriv (fgKillVec L v) (fgMetricTensor L) p 1 0 = 0 := by
  have h01 : partialPhi (fgKillVec L v).rhoPart p +
      partialRho (fgKillVec L v).phiPart p * fgMetricGφφ L p.1 p.2 = 0 := by
    rw [partialPhi_fgKillVec_rhoPart L v p (hv.of_le (by decide)),
      partialRho_fgKillVec_phiPart L v p hdom, fgMetricGφφ_eq_exp_mul, neg_mul, Real.exp_neg]
    field_simp [hdom, Real.exp_ne_zero (2 * p.1)]; ring
  refine ⟨by rw [metricLieDeriv_fg_00, partialRho_fgKillVec_rhoPart, mul_zero], ?_, ?_⟩ <;>
    simp only [metricLieDeriv_fg_01, metricLieDeriv_fg_10, h01]

private lemma partialRho_fgMetric_11 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho (fun q ↦ fgMetricTensor L q 1 1) p = 2 * (Real.exp p.1 - L p.2 * Real.exp (-p.1)) *
      (Real.exp p.1 + L p.2 * Real.exp (-p.1)) := by
  rw [partialRho_def, show (fun r ↦ fgMetricTensor L (r, p.2) 1 1) = fun r ↦
    (Real.exp r - L p.2 * Real.exp (-r)) ^ 2 from funext fun r ↦ by simp [fgMetricGφφ_def]]
  simpa [mul_assoc, neg_mul, one_mul, sub_neg_eq_add] using (((Real.hasDerivAt_exp p.1).fun_sub
    ((hasDerivAt_exp_mul (-1) p.1).const_mul (L p.2))).fun_pow 2).deriv

private lemma partialPhi_fgMetric_11 (L : ℝ → ℝ) (p : ℝ × ℝ) (hL : DifferentiableAt ℝ L p.2) :
    partialPhi (fun q ↦ fgMetricTensor L q 1 1) p =
      -2 * deriv L p.2 * Real.exp (-p.1) * (Real.exp p.1 - L p.2 * Real.exp (-p.1)) := by
  rw [partialPhi_def, show (fun φ ↦ fgMetricTensor L (p.1, φ) 1 1) = fun φ ↦
    (Real.exp p.1 - L φ * Real.exp (-p.1)) ^ 2 from funext fun φ ↦ by simp [fgMetricGφφ_def]]
  convert (((hasDerivAt_const p.2 (Real.exp p.1)).fun_sub
    (hL.hasDerivAt.mul_const (Real.exp (-p.1)))).fun_pow 2).deriv using 1; ring

private lemma fg_gauge_metricLieDeriv_11_formula (L σ v : ℝ → ℝ) (p : ℝ × ℝ)
    (hdom : Real.exp (2 * p.1) - L p.2 ≠ 0) (hL : DifferentiableAt ℝ L p.2) (ξ : CylVecField)
    (hr : ξ.rhoPart p = σ p.2)
    (hp : ξ.phiPart p = v p.2 + deriv σ p.2 / (2 * (Real.exp (2 * p.1) - L p.2)))
    (hpφ : partialPhi ξ.phiPart p =
      deriv v p.2 + deriv (deriv σ) p.2 / (2 * (Real.exp (2 * p.1) - L p.2)) +
        deriv σ p.2 * deriv L p.2 / (2 * (Real.exp (2 * p.1) - L p.2) ^ 2)) :
    metricLieDeriv ξ (fgMetricTensor L) p 1 1 =
      (1 - Real.exp (-2 * p.1) * L p.2) *
        (2 * (σ p.2 + deriv v p.2) * Real.exp (2 * p.1) +
          (2 * σ p.2 * L p.2 - 2 * v p.2 * deriv L p.2 -
            2 * L p.2 * deriv v p.2 + deriv (deriv σ) p.2)) := by
  rw [metricLieDeriv_11, partialRho_fgMetric_11 L p, partialPhi_fgMetric_11 L p hL, hr, hp, hpφ]
  simp only [fgMetricTensor_01, fgMetricTensor_10, fgMetricTensor_11, add_zero, mul_zero,
    fgMetricGφφ_def]
  have he2 : Real.exp (2 * p.1) = Real.exp p.1 ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hdom' : Real.exp p.1 ^ 2 - L p.2 ≠ 0 := by rwa [← he2]
  simp only [neg_mul, Real.exp_neg, he2]; field_simp [hdom', Real.exp_ne_zero p.1]; ring

/-- Boundary metric variation $(\mathcal{L}_{\xi_v(L)} g(L))_{\varphi\varphi}$ generating the
infinitesimal Virasoro coadjoint action. -/
theorem metricLieDeriv_fgKillVec_11 (L v : ℝ → ℝ) (p : ℝ × ℝ) (hv : ContDiff ℝ 3 v)
    (hL : DifferentiableAt ℝ L p.2) (hdom : Real.exp (2 * p.1) - L p.2 ≠ 0) :
    metricLieDeriv (fgKillVec L v) (fgMetricTensor L) p 1 1 =
      -2 * virasoroInf v L p.2 * (1 - Real.exp (-2 * p.1) * L p.2) := by
  have hd1 φ : deriv (fun φ' ↦ -deriv v φ') φ = -iteratedDeriv 2 v φ :=
    (hasDerivAt_deriv_of_contDiff_two (hv.of_le (by decide)) φ).fun_neg.deriv
  have hd2 : deriv (deriv (fun φ ↦ -deriv v φ)) p.2 = -iteratedDeriv 3 v p.2 := by
    rw [funext hd1]; exact (hasDerivAt_iteratedDeriv_two_of_contDiff_three hv p.2).fun_neg.deriv
  rw [fg_gauge_metricLieDeriv_11_formula L (fun φ ↦ -deriv v φ) v p hdom hL (fgKillVec L v)
    (fgKillVec_rhoPart L v p) (by rw [fgKillVec_phiPart, hd1 p.2]; ring)
    (by rw [partialPhi_fgKillVec_phiPart L v p hv hL hdom, hd1 p.2, hd2]; ring),
    virasoroInf_apply, hd2]
  ring

/-- Uniqueness of the FG residual symmetry vector field $\xi_v(L)$ and induced variation
$\delta_v L$ from boundary conditions. -/
theorem fgKillVec_unique_of_Killing_bc (ξ : CylVecField) (L v δL : ℝ → ℝ)
    (hv : ContDiff ℝ 3 v) (hL : Differentiable ℝ L)
    (hreg : ∀ p : ℝ × ℝ, |L p.2| < Real.exp (2 * p.1) →
      ContDiffAt ℝ 2 ξ.rhoPart p ∧ DifferentiableAt ℝ (fun r ↦ ξ.phiPart (r, p.2)) p.1)
    (hfg : ∀ p : ℝ × ℝ, |L p.2| < Real.exp (2 * p.1) →
      metricLieDeriv ξ (fgMetricTensor L) p 0 0 = 0 ∧
      metricLieDeriv ξ (fgMetricTensor L) p 0 1 = 0)
    (h11 : ∀ p : ℝ × ℝ, |L p.2| < Real.exp (2 * p.1) →
      metricLieDeriv ξ (fgMetricTensor L) p 1 1 =
        -2 * δL p.2 * (1 - Real.exp (-2 * p.1) * L p.2))
    (htend : ∀ φ : ℝ, Tendsto (fun ρ ↦ ξ.phiPart (ρ, φ)) atTop (𝓝 (v φ))) :
    (∀ p : ℝ × ℝ, |L p.2| < Real.exp (2 * p.1) → ξ.rhoPart p = -deriv v p.2) ∧
      δL = virasoroInf v L ∧
      (∀ p : ℝ × ℝ, |L p.2| < Real.exp (2 * p.1) →
        ξ.rhoPart p = (fgKillVec L v).rhoPart p ∧ ξ.phiPart p = (fgKillVec L v).phiPart p) := by
  let R₀ : ℝ → ℝ := fun φ ↦ Real.log (|L φ| + 1) / 2
  have hR₀_mem r φ (hr : R₀ φ ≤ r) : |L φ| < Real.exp (2 * r) := by
    have hexp : Real.exp (2 * R₀ φ) = |L φ| + 1 := by
      simp only [R₀]; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity)]
    linarith [Real.exp_le_exp.mpr (by linarith : 2 * R₀ φ ≤ 2 * r)]
  let σ : ℝ → ℝ := fun φ ↦ ξ.rhoPart (R₀ φ, φ)
  have hrho_eq p (hp : |L p.2| < Real.exp (2 * p.1)) : ξ.rhoPart p = σ p.2 := by
    have hderiv r (hr : min p.1 (R₀ p.2) ≤ r) : HasDerivAt (fun t ↦ ξ.rhoPart (t, p.2)) 0 r := by
      have hdom : |L p.2| < Real.exp (2 * r) := (min_le_iff.mp hr).elim
        (fun h1 ↦ hp.trans_le (Real.exp_le_exp.mpr (by linarith))) (hR₀_mem r p.2)
      have h0 := (metricLieDeriv_fg_gauge_iff ξ L (r, p.2) ((fgMetricGφφ_ne_zero_iff L r p.2).mpr
        (by linarith [le_abs_self (L p.2)]))).mp (hfg (r, p.2) hdom) |>.1
      rw [← h0, partialRho_def]
      exact (((hreg (r, p.2) hdom).1.comp₂ contDiffAt_id contDiffAt_const).differentiableAt
        (by decide)).hasDerivAt
    exact (const_of_hasDerivAt_zero_Icc (min_le_left _ _) fun r hx ↦ hderiv r hx.1).symm.trans
      (const_of_hasDerivAt_zero_Icc (min_le_right _ _) fun r hx ↦ hderiv r hx.1)
  have hσ_cd φ₀ : ContDiffAt ℝ 2 σ φ₀ := by
    have hr₀ := hR₀_mem (R₀ φ₀ + 1) φ₀ (by linarith)
    have hr₁ := ((hreg (R₀ φ₀ + 1, φ₀) hr₀).1.comp₂ contDiffAt_const contDiffAt_id)
    exact hr₁.congr_of_eventuallyEq (by
      filter_upwards [hL.continuous.abs.continuousAt.eventually (gt_mem_nhds hr₀)] with φ hφ
      exact (hrho_eq (R₀ φ₀ + 1, φ) hφ).symm)
  have hphi_eq p (hp : |L p.2| < Real.exp (2 * p.1)) :
      ξ.phiPart p = v p.2 + deriv σ p.2 / (2 * (Real.exp (2 * p.1) - L p.2)) := by
    let a : ℝ := (|L p.2| + Real.exp (2 * p.1)) / 2
    have hexpR : Real.exp (2 * (Real.log a / 2)) = a := by
      rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by dsimp [a]; positivity)]
    have hray r (hr : Real.log a / 2 < r) : |L p.2| < Real.exp (2 * r) := by
      have : a < Real.exp (2 * r) := hexpR ▸ Real.exp_lt_exp.mpr (by linarith)
      dsimp [a] at this; linarith
    have hexp : Real.exp (2 * (Real.log a / 2)) < Real.exp (2 * p.1) := by
      rw [hexpR]; dsimp [a]; linarith
    have hp1 : Real.log a / 2 < p.1 := by linarith [Real.exp_lt_exp.mp hexp]
    refine fg_gauge_phiPart_eq_of_partialPhi ξ L σ v hp1
      (fun r hr ↦ by linarith [le_abs_self (L p.2), hray r hr])
      (fun r hr ↦ (hreg (r, p.2) (hray r hr)).2) (fun r hr ↦ by
        rw [partialPhi_def, (show (fun φ' ↦ ξ.rhoPart (r, φ')) =ᶠ[𝓝 p.2] σ from by
          filter_upwards [hL.continuous.abs.continuousAt.eventually
            (gt_mem_nhds (hray r hr))] with φ' hφ'; exact hrho_eq (r, φ') hφ').deriv_eq])
      (fun r hr ↦ (hfg (r, p.2) (hray r hr)).2) (htend p.2)
  have hphi_deriv p (hp : |L p.2| < Real.exp (2 * p.1)) : partialPhi ξ.phiPart p =
      deriv v p.2 + deriv (deriv σ) p.2 / (2 * (Real.exp (2 * p.1) - L p.2)) +
        deriv σ p.2 * deriv L p.2 / (2 * (Real.exp (2 * p.1) - L p.2) ^ 2) := by
    rw [partialPhi_def, (show (fun φ' ↦ ξ.phiPart (p.1, φ')) =ᶠ[𝓝 p.2]
      fun φ' ↦ v φ' + deriv σ φ' / (2 * (Real.exp (2 * p.1) - L φ')) from by
        filter_upwards [hL.continuous.abs.continuousAt.eventually (gt_mem_nhds hp)] with φ' hφ'
        exact hphi_eq (p.1, φ') hφ').deriv_eq]
    have hdom : Real.exp (2 * p.1) - L p.2 ≠ 0 := by linarith [le_abs_self (L p.2)]
    have hne : 2 * (Real.exp (2 * p.1) - L p.2) ≠ 0 := mul_ne_zero two_ne_zero hdom
    have hden : HasDerivAt (fun φ' ↦ 2 * (Real.exp (2 * p.1) - L φ')) (-2 * deriv L p.2) p.2 :=
      by convert ((hasDerivAt_const p.2 _).fun_sub (hL p.2).hasDerivAt).const_mul (2 : ℝ)
        using 1; ring
    rw [(((hv.differentiable (by decide)) p.2).hasDerivAt.fun_add
      ((differentiableAt_deriv_of_contDiffAt_two (hσ_cd p.2)).hasDerivAt.fun_div hden hne)).deriv]
    field_simp [hne, hdom]; ring
  have hlin φ r (hr : |L φ| < Real.exp (2 * r)) : 2 * (σ φ + deriv v φ) * Real.exp (2 * r) +
      (2 * σ φ * L φ - 2 * v φ * deriv L φ - 2 * L φ * deriv v φ + deriv (deriv σ) φ) =
        -2 * δL φ := by
    have hdom : Real.exp (2 * r) - L φ ≠ 0 := by linarith [le_abs_self (L φ)]
    have h11r := h11 (r, φ) hr
    rw [fg_gauge_metricLieDeriv_11_formula L σ v (r, φ) hdom (hL φ) ξ
      (hrho_eq (r, φ) hr) (hphi_eq (r, φ) hr) (hphi_deriv (r, φ) hr)] at h11r
    have hfac : 1 - Real.exp (-2 * r) * L φ ≠ 0 :=
      (show 1 - Real.exp (-2 * r) * L φ = Real.exp (-2 * r) * (Real.exp (2 * r) - L φ) from by
        rw [mul_sub, ← Real.exp_add]; simp) ▸ mul_ne_zero (Real.exp_ne_zero _) hdom
    exact mul_right_cancel₀ hfac (by linear_combination h11r)
  have hσ_eq φ : σ φ = -deriv v φ := by
    have h0 := hlin φ (R₀ φ) (hR₀_mem (R₀ φ) φ le_rfl)
    have h1 := hlin φ (R₀ φ + 1) (hR₀_mem (R₀ φ + 1) φ (by linarith))
    linarith [(mul_eq_zero.mp (by linarith :
      (σ φ + deriv v φ) * (Real.exp (2 * (R₀ φ + 1)) - Real.exp (2 * R₀ φ)) = 0)).resolve_right
        (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith)).ne')]
  have hd1 : deriv σ = fun x ↦ -iteratedDeriv 2 v x := funext fun x ↦ by
    rw [funext hσ_eq]
    exact (hasDerivAt_deriv_of_contDiff_two (hv.of_le (by decide)) x).fun_neg.deriv
  refine ⟨fun p hp ↦ by rw [hrho_eq p hp, hσ_eq p.2], funext fun φ ↦ ?_, fun p hp ↦
    ⟨by rw [hrho_eq p hp, hσ_eq p.2, fgKillVec_rhoPart],
     by rw [hphi_eq p hp, hd1, fgKillVec_phiPart]; ring⟩⟩
  have h0 := hlin φ (R₀ φ) (hR₀_mem (R₀ φ) φ le_rfl)
  rw [hσ_eq φ, hd1, (hasDerivAt_iteratedDeriv_two_of_contDiff_three hv φ).fun_neg.deriv] at h0
  rw [virasoroInf_apply]; linarith

/-- Additivity of `fgKillVec L v` in the boundary vector field `v`. -/
theorem fgKillVec_add (L v₁ v₂ : ℝ → ℝ) (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂) :
    fgKillVec L (v₁ + v₂) = fgKillVec L v₁ + fgKillVec L v₂ := by
  have ⟨hd1, hd2⟩ := deriv_add_eq hv₁ hv₂
  ext p <;> simp [hd1 p.2, hd2 p.2] <;> ring

/-- Scalar homogeneity of `fgKillVec L v` in the boundary vector field `v`. -/
theorem fgKillVec_smul (L : ℝ → ℝ) (c : ℝ) (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v) :
    fgKillVec L (c • v) = c • fgKillVec L v := by
  have ⟨hd1, hd2⟩ := deriv_smul_eq c hv; ext p <;> simp [hd1 p.2, hd2 p.2]; ring

/-- Non-closure discrepancy of the ordinary coordinate Lie bracket of `fgKillVec L v` and
`fgKillVec L w`. -/
theorem lieBracket_fgKillVec_sub_eq_variation (L v w : ℝ → ℝ) (p : ℝ × ℝ)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hL : DifferentiableAt ℝ L p.2) (hdom : Real.exp (2 * p.1) - L p.2 ≠ 0) :
    (CylVecField.lieBracket (fgKillVec L v) (fgKillVec L w) -
        fgKillVec L (Dynamics.wittBracket v w)).rhoPart p =
      (fgKillVecVariation L v w - fgKillVecVariation L w v).rhoPart p ∧
    (CylVecField.lieBracket (fgKillVec L v) (fgKillVec L w) -
        fgKillVec L (Dynamics.wittBracket v w)).phiPart p =
      (fgKillVecVariation L v w - fgKillVecVariation L w v).phiPart p := by
  simp only [CylVecField.sub_rhoPart, CylVecField.sub_phiPart, Pi.sub_apply,
    CylVecField.lieBracket_rhoPart, CylVecField.lieBracket_phiPart,
    fgKillVecVariation_rhoPart, fgKillVecVariation_phiPart, sub_zero]
  rw [partialRho_fgKillVec_rhoPart L w p, partialRho_fgKillVec_rhoPart L v p,
    partialPhi_fgKillVec_rhoPart L w p (hw.of_le (by decide)),
    partialPhi_fgKillVec_rhoPart L v p (hv.of_le (by decide)),
    partialRho_fgKillVec_phiPart L w p hdom, partialRho_fgKillVec_phiPart L v p hdom,
    partialPhi_fgKillVec_phiPart L w p (hw.of_le (by decide)) hL hdom,
    partialPhi_fgKillVec_phiPart L v p (hv.of_le (by decide)) hL hdom]
  simp only [fgKillVec_rhoPart, fgKillVec_phiPart, Dynamics.deriv_wittBracket hv hw,
    iteratedDeriv_two_wittBracket hv hw, Dynamics.wittBracket_apply, virasoroInf_apply]
  constructor <;> (field_simp [hdom]; ring)

/-- Barnich–Troessaert (BT) bracket isomorphism between $\{\xi_v(L)\}$ and the Witt Lie algebra
`Dynamics.wittBracket`. -/
theorem fgKillBTBracket_eq (L v w : ℝ → ℝ) (p : ℝ × ℝ)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hL : DifferentiableAt ℝ L p.2) (hdom : Real.exp (2 * p.1) - L p.2 ≠ 0) :
    (fgKillBTBracket L v w).rhoPart p = (fgKillVec L (Dynamics.wittBracket v w)).rhoPart p ∧
    (fgKillBTBracket L v w).phiPart p = (fgKillVec L (Dynamics.wittBracket v w)).phiPart p := by
  have h := lieBracket_fgKillVec_sub_eq_variation L v w p hv hw hL hdom
  simp only [fgKillBTBracket_def, CylVecField.add_rhoPart, CylVecField.add_phiPart,
    CylVecField.sub_rhoPart, CylVecField.sub_phiPart, Pi.add_apply, Pi.sub_apply] at h ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ### 2. §2.5 Gauge Generators, Cartan Formula, and Repaired Gauge BT Bracket -/

/-- Additivity of the residual FG gauge generator `fgGaugeGen L v` in `v`. -/
theorem fgGaugeGen_add (L v₁ v₂ : ℝ → ℝ) (p : ℝ × ℝ)
    (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂) :
    fgGaugeGen L (v₁ + v₂) p = fgGaugeGen L v₁ p + fgGaugeGen L v₂ p := by
  have ⟨hd1, hd2⟩ := deriv_add_eq hv₁ hv₂; ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [hd1 p.2, hd2 p.2] <;> ring

/-- Scalar homogeneity of the residual FG gauge generator `fgGaugeGen L v` in `v`. -/
theorem fgGaugeGen_smul (L : ℝ → ℝ) (c : ℝ) (v : ℝ → ℝ) (p : ℝ × ℝ) (hv : ContDiff ℝ 2 v) :
    fgGaugeGen L (c • v) p = c • fgGaugeGen L v p := by
  have ⟨hd1, hd2⟩ := deriv_smul_eq c hv; ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [hd1 p.2, hd2 p.2] <;> ring

/-- Covariant derivative $d_{A(L)} X_v(L)$ along the FG connection `fgConn L`. -/
theorem covariantDeriv_fgConn_fgGaugeGen (L v : ℝ → ℝ) (p : ℝ × ℝ)
    (hv : ContDiff ℝ 3 v) (hL : DifferentiableAt ℝ L p.2) :
    ((fgConn L).covariantDeriv (fgGaugeGen L v)).rhoPart p = 0 ∧
      ((fgConn L).covariantDeriv (fgGaugeGen L v)).phiPart p =
        Matrix.of fun i j ↦ match i, j with
          | 0, 1 => -(Real.exp (-p.1)) * virasoroInf v L p.2
          | _, _ => 0 := by
  have hp_r : partialRho (fgGaugeGen L v) p = mat2 0
      ((1 / 2 : ℝ) * Real.exp (-p.1) * (iteratedDeriv 2 v p.2 + 2 * L p.2 * v p.2))
      (v p.2 * Real.exp p.1) 0 := by
    have hfn : (fun r ↦ fgGaugeGen L v (r, p.2)) = fun r ↦ mat2 (-(deriv v p.2) / 2)
        (-(1 / 2 : ℝ) * Real.exp (-r) * (iteratedDeriv 2 v p.2 + 2 * L p.2 * v p.2))
        (v p.2 * Real.exp r) (deriv v p.2 / 2) := funext fun r ↦ by
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
    rw [partialRho_def, hfn]
    exact (hasDerivAt_mat2 (hasDerivAt_const p.1 _) (by convert
      ((hasDerivAt_exp_neg p.1).const_mul (-(1 / 2 : ℝ))).mul_const _ using 1; ring)
      ((Real.hasDerivAt_exp p.1).const_mul (v p.2)) (hasDerivAt_const p.1 _)).deriv
  have hp_φ : partialPhi (fgGaugeGen L v) p = mat2 (-(iteratedDeriv 2 v p.2) / 2)
      (-(1 / 2 : ℝ) * Real.exp (-p.1) *
        (iteratedDeriv 3 v p.2 + 2 * deriv L p.2 * v p.2 + 2 * L p.2 * deriv v p.2))
      (deriv v p.2 * Real.exp p.1) (iteratedDeriv 2 v p.2 / 2) := by
    have hfn : (fun φ ↦ fgGaugeGen L v (p.1, φ)) = fun φ ↦ mat2 (-(deriv v φ) / 2)
        (-(1 / 2 : ℝ) * Real.exp (-p.1) * (iteratedDeriv 2 v φ + 2 * L φ * v φ))
        (v φ * Real.exp p.1) (deriv v φ / 2) := funext fun φ ↦ by
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
    rw [partialPhi_def, hfn]
    have hv0 := ((hv.differentiable (by decide)) p.2).hasDerivAt
    have hv1 := hasDerivAt_deriv_of_contDiff_two (hv.of_le (by decide)) p.2
    have hb : HasDerivAt (fun φ ↦ -(1 / 2 : ℝ) * Real.exp (-p.1) *
        (iteratedDeriv 2 v φ + 2 * L φ * v φ)) (-(1 / 2 : ℝ) * Real.exp (-p.1) *
          (iteratedDeriv 3 v p.2 + 2 * deriv L p.2 * v p.2 + 2 * L p.2 * deriv v p.2)) p.2 :=
      by convert ((hasDerivAt_iteratedDeriv_two_of_contDiff_three hv p.2).fun_add
        ((hL.hasDerivAt.const_mul 2).fun_mul hv0)).const_mul _ using 1; ring
    exact (hasDerivAt_mat2 (hv1.fun_neg.div_const 2) hb (hv0.mul_const _)
      (hv1.div_const 2)).deriv
  constructor <;> ext i j
  · simp only [ConnForm.covariantDeriv_rhoPart, hp_r, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [fgGaugeGen_00, fgGaugeGen_01, fgGaugeGen_10, fgGaugeGen_11] <;> ring
  · simp only [ConnForm.covariantDeriv_phiPart, hp_φ, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, virasoroInf_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [fgGaugeGen_00, fgGaugeGen_01, fgGaugeGen_10, fgGaugeGen_11, Real.exp_neg] <;>
      field_simp [Real.exp_ne_zero p.1] <;> ring

/-- Converse uniqueness of the FG gauge generator `fgGaugeGen L v` from preservation of the
Fefferman–Graham connection form. -/
theorem fgGaugeGen_unique_of_covariantDeriv (L δL : ℝ → ℝ)
    (X : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hL : Differentiable ℝ L)
    (hX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun r ↦ X (r, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun φ ↦ X (p.1, φ)) p.2)
    (htr : ∀ p : ℝ × ℝ, Matrix.trace (X p) = 0)
    (hrho : ∀ p : ℝ × ℝ, ((fgConn L).covariantDeriv X).rhoPart p = 0)
    (hphi : ∀ p : ℝ × ℝ, ((fgConn L).covariantDeriv X).phiPart p =
      Matrix.of fun i j ↦ match i, j with
        | 0, 1 => -(Real.exp (-p.1)) * δL p.2
        | _, _ => 0) :
    (∀ p : ℝ × ℝ, Real.exp (-p.1) * X p 1 0 = X (0, p.2) 1 0) ∧
      X = fgGaugeGen L (fun φ ↦ X (0, φ) 1 0) ∧
      δL = virasoroInf (fun φ ↦ X (0, φ) 1 0) L := by
  let v : ℝ → ℝ := fun φ ↦ X (0, φ) 1 0
  have hXr i j (p : ℝ × ℝ) := (matEntryCLM i j).differentiableAt.comp p.1 (hX p).1
  have hXφ i j (p : ℝ × ℝ) := (matEntryCLM i j).differentiableAt.comp p.2 (hX p).2
  have h00_const (p : ℝ × ℝ) : X p 0 0 = X (0, p.2) 0 0 := by
    simpa using eq_const_mul_exp_of_partialRho 0 (fun q ↦ hXr 0 0 q) (fun q ↦ by
      have hr := congr_fun (congr_fun (hrho q) 0) 0
      simp only [ConnForm.covariantDeriv_rhoPart, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_two, fgConn_rhoPart_00, fgConn_rhoPart_01,
        fgConn_rhoPart_10, Matrix.zero_apply, partialRho_matrix_apply (hX q).1 0 0] at hr
      linarith) p
  have h10_eq (p : ℝ × ℝ) : Real.exp (-p.1) * X p 1 0 = v p.2 := by
    simpa [v] using eq_const_mul_exp_of_partialRho 1 (fun q ↦ hXr 1 0 q) (fun q ↦ by
      have hr := congr_fun (congr_fun (hrho q) 1) 0
      simp only [ConnForm.covariantDeriv_rhoPart, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_two, fgConn_rhoPart_00, fgConn_rhoPart_10,
        fgConn_rhoPart_11, Matrix.zero_apply, partialRho_matrix_apply (hX q).1 1 0] at hr
      linarith) p
  have h01_eq (p : ℝ × ℝ) : Real.exp p.1 * X p 0 1 = X (0, p.2) 0 1 := by
    simpa using eq_const_mul_exp_of_partialRho (-1) (fun q ↦ hXr 0 1 q) (fun q ↦ by
      have hr := congr_fun (congr_fun (hrho q) 0) 1
      simp only [ConnForm.covariantDeriv_rhoPart, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_two, fgConn_rhoPart_00, fgConn_rhoPart_01,
        fgConn_rhoPart_11, Matrix.zero_apply, partialRho_matrix_apply (hX q).1 0 1] at hr
      linarith) p
  have h11_eq (p : ℝ × ℝ) : X p 1 1 = -X p 0 0 := by
    have ht := htr p; simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht; linarith
  have hX00_eq φ : X (0, φ) 0 0 = -deriv v φ / 2 := by
    have h10 := congr_fun (congr_fun (hphi (0, φ)) 1) 0
    simp only [ConnForm.covariantDeriv_phiPart, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, fgConn_phiPart_00, fgConn_phiPart_10, fgConn_phiPart_11,
      Matrix.of_apply, Real.exp_zero, h11_eq (0, φ)] at h10
    rw [partialPhi_matrix_apply (hX (0, φ)).2 1 0, partialPhi_def] at h10
    dsimp only at h10; linarith [show deriv (fun φ' ↦ X (0, φ') 1 0) φ = deriv v φ from rfl]
  have hderiv_v_diff : Differentiable ℝ (deriv v) := fun φ ↦ by
    rw [show deriv v = fun φ' ↦ -2 * X (0, φ') 0 0 from funext fun φ' ↦ by linarith [hX00_eq φ']]
    exact (hXφ 0 0 (0, φ)).const_mul (-2 : ℝ)
  have hX01_eq φ : X (0, φ) 0 1 = -(1 / 2 : ℝ) * (iteratedDeriv 2 v φ + 2 * L φ * v φ) := by
    have h00 := congr_fun (congr_fun (hphi (0, φ)) 0) 0
    simp only [ConnForm.covariantDeriv_phiPart, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, fgConn_phiPart_00, fgConn_phiPart_01, fgConn_phiPart_10,
      Matrix.of_apply, Real.exp_zero, neg_zero] at h00
    rw [partialPhi_matrix_apply (hX (0, φ)).2 0 0, partialPhi_def] at h00
    have hd : deriv (fun φ' ↦ X (0, φ') 0 0) φ = -iteratedDeriv 2 v φ / 2 := by
      rw [show (fun φ' ↦ X (0, φ') 0 0) = fun φ' ↦ -deriv v φ' / 2 from funext hX00_eq,
        iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hderiv_v_diff φ).hasDerivAt.fun_neg.div_const 2).deriv
    dsimp only at h00; rw [hd] at h00; dsimp only [v] at *; linarith
  have hX_eq : X = fgGaugeGen L v := by
    ext p i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · rw [fgGaugeGen_00, h00_const p, hX00_eq p.2]
    · have h01 := h01_eq p; rw [hX01_eq p.2] at h01
      rw [fgGaugeGen_01, Real.exp_neg]; field_simp [Real.exp_ne_zero p.1]; linarith
    · have h10 := h10_eq p; rw [Real.exp_neg] at h10
      rw [fgGaugeGen_10]; field_simp [Real.exp_ne_zero p.1] at h10; linarith
    · rw [fgGaugeGen_11, h11_eq p, h00_const p, hX00_eq p.2]; ring
  have hδL : δL = virasoroInf v L := funext fun φ ↦ by
    have h01 := congr_fun (congr_fun (hphi (0, φ)) 0) 1
    simp only [ConnForm.covariantDeriv_phiPart, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, fgConn_phiPart_00, fgConn_phiPart_01, fgConn_phiPart_11,
      Matrix.of_apply, Real.exp_zero, neg_zero] at h01
    rw [partialPhi_matrix_apply (hX (0, φ)).2 0 1, partialPhi_def] at h01
    have hd2_diff : Differentiable ℝ (iteratedDeriv 2 v) := fun y ↦ by
      rw [show iteratedDeriv 2 v = fun z ↦ -2 * X (0, z) 0 1 - 2 * L z * v z from
        funext fun z ↦ by linarith [hX01_eq z]]
      exact ((hXφ 0 1 (0, y)).const_mul (-2 : ℝ)).fun_sub
        (((hL y).const_mul 2).fun_mul (hXφ 1 0 (0, y)))
    have hd01 : deriv (fun φ' ↦ X (0, φ') 0 1) φ =
        -(1 / 2 : ℝ) * (iteratedDeriv 3 v φ + 2 * deriv L φ * v φ + 2 * L φ * deriv v φ) := by
      have hv2 : HasDerivAt (iteratedDeriv 2 v) (iteratedDeriv 3 v φ) φ := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2)]
        exact (hd2_diff φ).hasDerivAt
      have hv' : HasDerivAt v (deriv v φ) φ := (hXφ 1 0 (0, φ)).hasDerivAt
      rw [show (fun φ' ↦ X (0, φ') 0 1) = fun φ' ↦ -(1 / 2 : ℝ) *
        (iteratedDeriv 2 v φ' + 2 * L φ' * v φ') from funext hX01_eq]
      convert ((hv2.fun_add (((hL φ).hasDerivAt.const_mul 2).fun_mul hv')).const_mul
        (-(1 / 2 : ℝ))).deriv using 1; ring
    dsimp only at h01; rw [hd01, h11_eq (0, φ), hX00_eq φ] at h01
    rw [virasoroInf_apply]; linarith
  exact ⟨h10_eq, hX_eq, hδL⟩

/-- Flatness $F_{A(L)} = 0$ of the Fefferman–Graham connection `fgConn L`. -/
theorem curvature_fgConn (L : ℝ → ℝ) (p : ℝ × ℝ) : (fgConn L).curvature p = 0 := by
  have hp_r : partialRho (fgConn L).phiPart p =
      mat2 0 (L p.2 * Real.exp (-p.1)) (Real.exp p.1) 0 := by
    have hfn : (fun r ↦ (fgConn L).phiPart (r, p.2)) =
        fun r ↦ mat2 0 (-L p.2 * Real.exp (-r)) (Real.exp r) 0 := funext fun r ↦ by
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
    rw [partialRho_def, hfn]
    exact (hasDerivAt_mat2 (hasDerivAt_const p.1 _) (by
      convert (hasDerivAt_exp_neg p.1).const_mul (-L p.2) using 1; ring)
      (Real.hasDerivAt_exp p.1) (hasDerivAt_const p.1 _)).deriv
  have hp_φ : partialPhi (fgConn L).rhoPart p = 0 := by
    rw [partialPhi_def, show (fun φ ↦ (fgConn L).rhoPart (p.1, φ)) =
      fun _ ↦ (fgConn L).rhoPart p from funext fun φ ↦ by
        ext i j; rcases fin2_cases i with rfl | rfl <;>
          rcases fin2_cases j with rfl | rfl <;> simp, deriv_const]
  rw [ConnForm.curvature_def, hp_r, hp_φ]; ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Exact Cartan magic formula discrepancy $d_A(\iota_\xi A) - \mathcal{L}_\xi A$ in terms of
the curvature $F_A$. -/
theorem covariantDeriv_interiorConn_sub_lieDerivConn (ξ : CylVecField) (A : ConnForm)
    (p : ℝ × ℝ)
    (hξ_r : DifferentiableAt ℝ (fun r ↦ ξ.rhoPart (r, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun φ ↦ ξ.rhoPart (p.1, φ)) p.2)
    (hξ_φ : DifferentiableAt ℝ (fun r ↦ ξ.phiPart (r, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun φ ↦ ξ.phiPart (p.1, φ)) p.2)
    (hA_r : DifferentiableAt ℝ (fun r ↦ A.rhoPart (r, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun φ ↦ A.rhoPart (p.1, φ)) p.2)
    (hA_φ : DifferentiableAt ℝ (fun r ↦ A.phiPart (r, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun φ ↦ A.phiPart (p.1, φ)) p.2) :
    (A.covariantDeriv (ξ.interiorConn A)).rhoPart p - (ξ.lieDerivConn A).rhoPart p =
        ξ.phiPart p • A.curvature p ∧
      (A.covariantDeriv (ξ.interiorConn A)).phiPart p - (ξ.lieDerivConn A).phiPart p =
        -(ξ.rhoPart p) • A.curvature p := by
  have hint_r : DifferentiableAt ℝ (fun r ↦ ξ.interiorConn A (r, p.2)) p.1 :=
    (funext fun r ↦ (ξ.interiorConn_def A (r, p.2)).symm) ▸
      (hξ_r.1.smul hA_r.1).add (hξ_φ.1.smul hA_φ.1)
  have hint_φ : DifferentiableAt ℝ (fun φ ↦ ξ.interiorConn A (p.1, φ)) p.2 :=
    (funext fun φ ↦ (ξ.interiorConn_def A (p.1, φ)).symm) ▸
      (hξ_r.2.smul hA_r.2).add (hξ_φ.2.smul hA_φ.2)
  have hm i j {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
      HasDerivAt (fun t ↦ f t i j) (deriv (fun t ↦ f t i j) x) x :=
    (((matEntryCLM i j).differentiableAt.comp x hf).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).hasDerivAt
  have hprod {r q : ℝ → ℝ} {M N : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ} (i j : Fin 2)
      (hr : DifferentiableAt ℝ r x) (hq : DifferentiableAt ℝ q x)
      (hM : DifferentiableAt ℝ M x) (hN : DifferentiableAt ℝ N x) :
      deriv (fun t ↦ (r t • M t + q t • N t) i j) x =
        (deriv r x * M x i j + r x * deriv (fun t ↦ M t i j) x) +
        (deriv q x * N x i j + q x * deriv (fun t ↦ N t i j) x) := by
    rw [show (fun t ↦ (r t • M t + q t • N t) i j) = fun t ↦ r t * M t i j + q t * N t i j
      from funext fun t ↦ by simp]
    exact ((hr.hasDerivAt.fun_mul (hm i j hM)).fun_add (hq.hasDerivAt.fun_mul (hm i j hN))).deriv
  constructor <;> ext i j
  · simp only [Matrix.sub_apply, ConnForm.covariantDeriv_rhoPart, Matrix.add_apply,
      CylVecField.lieDerivConn_rhoPart, Matrix.smul_apply, smul_eq_mul, ConnForm.curvature_def]
    rw [partialRho_matrix_apply hint_r i j, partialRho_matrix_apply hA_r.1 i j,
      partialPhi_matrix_apply hA_r.2 i j, partialRho_matrix_apply hA_φ.1 i j, partialRho_def,
      show (fun ρ ↦ ξ.interiorConn A (ρ, p.2) i j) = fun ρ ↦ (ξ.rhoPart (ρ, p.2) •
        A.rhoPart (ρ, p.2) + ξ.phiPart (ρ, p.2) • A.phiPart (ρ, p.2)) i j from funext fun ρ ↦ by
          rw [CylVecField.interiorConn_def], hprod i j hξ_r.1 hξ_φ.1 hA_r.1 hA_φ.1]
    simp only [partialRho_def, CylVecField.interiorConn_def, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> ring
  · simp only [Matrix.sub_apply, ConnForm.covariantDeriv_phiPart, Matrix.add_apply,
      CylVecField.lieDerivConn_phiPart, Matrix.smul_apply, smul_eq_mul, ConnForm.curvature_def]
    rw [partialPhi_matrix_apply hint_φ i j, partialRho_matrix_apply hA_φ.1 i j,
      partialPhi_matrix_apply hA_φ.2 i j, partialPhi_matrix_apply hA_r.2 i j, partialPhi_def,
      show (fun φ ↦ ξ.interiorConn A (p.1, φ) i j) = fun φ ↦ (ξ.rhoPart (p.1, φ) •
        A.rhoPart (p.1, φ) + ξ.phiPart (p.1, φ) • A.phiPart (p.1, φ)) i j from funext fun φ ↦ by
          rw [CylVecField.interiorConn_def], hprod i j hξ_r.2 hξ_φ.2 hA_r.2 hA_φ.2]
    simp only [partialPhi_def, CylVecField.interiorConn_def, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> ring

/-- Cartan's magic formula $\mathcal{L}_\xi A = d_A(\iota_\xi A)$ for a flat connection
$F_A = 0$. -/
theorem lieDerivConn_eq_covariantDeriv_interiorConn_of_flat (ξ : CylVecField) (A : ConnForm)
    (p : ℝ × ℝ) (hξ_r : Differentiable ℝ ξ.rhoPart) (hξ_φ : Differentiable ℝ ξ.phiPart)
    (hA_r : Differentiable ℝ A.rhoPart) (hA_φ : Differentiable ℝ A.phiPart)
    (hflat : A.curvature p = 0) :
    (ξ.lieDerivConn A).rhoPart p = (A.covariantDeriv (ξ.interiorConn A)).rhoPart p ∧
      (ξ.lieDerivConn A).phiPart p = (A.covariantDeriv (ξ.interiorConn A)).phiPart p := by
  have cp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ × ℝ → W)
      (hf : Differentiable ℝ f) :
      DifferentiableAt ℝ (fun r ↦ f (r, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun φ ↦ f (p.1, φ)) p.2 :=
    ⟨(hf p).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2)),
      (hf p).comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)⟩
  have h := covariantDeriv_interiorConn_sub_lieDerivConn ξ A p
    (cp ξ.rhoPart hξ_r) (cp ξ.phiPart hξ_φ) (cp A.rhoPart hA_r) (cp A.phiPart hA_φ)
  rw [hflat, smul_zero, smul_zero, sub_eq_zero, sub_eq_zero] at h; exact ⟨h.1.symm, h.2.symm⟩

/-- Decomposition of `fgGaugeGen L v` into the Cartan contraction $\iota_{\xi_v(L)} A(L)$ and an
infinitesimal $\mathfrak{so}(2)$ coframe rotation. -/
theorem fgGaugeGen_eq_interiorConn_add_so2InfMat (L v : ℝ → ℝ) (p : ℝ × ℝ)
    (hdom : Real.exp p.1 - L p.2 * Real.exp (-p.1) ≠ 0) :
    fgGaugeGen L v p =
      (fgKillVec L v).interiorConn (fgConn L) p + so2InfMat (coframeRotAngle L v p) := by
  have he2 : Real.exp (2 * p.1) = Real.exp p.1 ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hdom' : Real.exp p.1 - L p.2 * (Real.exp p.1)⁻¹ ≠ 0 := by rwa [← Real.exp_neg]
  have hD : Real.exp p.1 ^ 2 - L p.2 ≠ 0 :=
    (show Real.exp p.1 ^ 2 - L p.2 = Real.exp p.1 * (Real.exp p.1 - L p.2 * (Real.exp p.1)⁻¹)
      from by field_simp [Real.exp_ne_zero p.1]) ▸ mul_ne_zero (Real.exp_ne_zero p.1) hdom'
  ext i j
  simp only [CylVecField.interiorConn_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    coframeRotAngle_def]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [fgGaugeGen_00, fgGaugeGen_01, fgGaugeGen_10, fgGaugeGen_11, fgKillVec_rhoPart,
      fgKillVec_phiPart, fgConn_rhoPart_00, fgConn_rhoPart_01, fgConn_rhoPart_10,
      fgConn_rhoPart_11, fgConn_phiPart_00, fgConn_phiPart_01, fgConn_phiPart_10,
      fgConn_phiPart_11, so2InfMat_00, so2InfMat_01, so2InfMat_10, so2InfMat_11, Real.exp_neg,
      he2] <;> field_simp [hD, hdom', Real.exp_ne_zero p.1] <;> ring

/-- Exact commutator relation $[X_v(L), X_w(L)] + X_{[v,w]}(L) = -\delta_{X_v} X_w +
\delta_{X_w} X_v$ for FG gauge generators. -/
theorem fgGaugeGen_commutator_add_witt (L v w : ℝ → ℝ) (p : ℝ × ℝ)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    (fgGaugeGen L v p * fgGaugeGen L w p - fgGaugeGen L w p * fgGaugeGen L v p) +
        fgGaugeGen L (Dynamics.wittBracket v w) p =
      -(fgGaugeGenVariation L v w p) + fgGaugeGenVariation L w v p := by
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_two, fgGaugeGen_00, fgGaugeGen_01, fgGaugeGen_10, fgGaugeGen_11,
      fgGaugeGenVariation_00, fgGaugeGenVariation_01, fgGaugeGenVariation_10,
      fgGaugeGenVariation_11, Dynamics.deriv_wittBracket hv hw,
      iteratedDeriv_two_wittBracket hv hw, Dynamics.wittBracket_apply, virasoroInf_apply,
      Real.exp_neg] <;>
    field_simp [Real.exp_ne_zero p.1] <;> ring

/-- Refutation of the sign of $X_{[v,w]}(L)$ in the commutator identity of §2.5 at the genuine
witness $L = 0$, $v(\varphi) = \sin\varphi$, $w(\varphi) = 1$, $p = (0, 0)$. -/
theorem not_fgGaugeGen_commutator_sub_eq :
    fgGaugeGen (fun _ ↦ 0) Real.sin (0, 0) * fgGaugeGen (fun _ ↦ 0) (fun _ ↦ 1) (0, 0) -
        fgGaugeGen (fun _ ↦ 0) (fun _ ↦ 1) (0, 0) * fgGaugeGen (fun _ ↦ 0) Real.sin (0, 0) -
        fgGaugeGen (fun _ ↦ 0) (Dynamics.wittBracket Real.sin (fun _ ↦ 1)) (0, 0) ≠
      -(fgGaugeGenVariation (fun _ ↦ 0) Real.sin (fun _ ↦ 1) (0, 0)) +
        fgGaugeGenVariation (fun _ ↦ 0) (fun _ ↦ 1) Real.sin (0, 0) := by
  intro h; have h10 := congr_fun (congr_fun h 1) 0
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
    Fin.sum_univ_two, fgGaugeGen_00, fgGaugeGen_10, fgGaugeGen_11, fgGaugeGenVariation_10,
    Dynamics.wittBracket_apply, Real.deriv_sin, Real.cos_zero, deriv_const, Real.sin_zero,
    Real.exp_zero] at h10
  norm_num at h10

/-- Refutation of the literal Barnich–Troessaert gauge bracket equality (both signs) in §2.5 at
the genuine witness $L = 0$, $v(\varphi) = \sin\varphi$, $w(\varphi) = 1$, $p = (0, 0)$. -/
theorem not_fgGaugeBTBracket_eq :
    fgGaugeBTBracket (fun _ ↦ 0) Real.sin (fun _ ↦ 1) (0, 0) ≠
        fgGaugeGen (fun _ ↦ 0) (Dynamics.wittBracket Real.sin (fun _ ↦ 1)) (0, 0) ∧
      fgGaugeBTBracket (fun _ ↦ 0) Real.sin (fun _ ↦ 1) (0, 0) ≠
        -fgGaugeGen (fun _ ↦ 0) (Dynamics.wittBracket Real.sin (fun _ ↦ 1)) (0, 0) := by
  have hd2_sin : iteratedDeriv 2 Real.sin 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin]; simp
  have hd3_sin : iteratedDeriv 3 Real.sin 0 = -1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one, Real.deriv_sin, funext fun x ↦ Real.deriv_cos (x := x)]; simp
  have hd2_one := iteratedDeriv_const_zero 1 (by decide : 1 ≤ 2) 0
  have hd2_wb : iteratedDeriv 2 (Dynamics.wittBracket Real.sin (fun _ ↦ 1)) 0 = 1 := by
    rw [iteratedDeriv_two_wittBracket Real.contDiff_sin contDiff_const]; simp [hd3_sin, hd2_one]
  constructor <;> intro h
  · have h10 := congr_fun (congr_fun h 1) 0
    simp only [fgGaugeBTBracket_def, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, fgGaugeGen_00, fgGaugeGen_10, fgGaugeGen_11, fgGaugeGenVariation_10,
      Dynamics.wittBracket_apply, Real.deriv_sin, Real.cos_zero, deriv_const, Real.sin_zero,
      Real.exp_zero] at h10
    norm_num at h10
  · have h01 := congr_fun (congr_fun h 0) 1
    simp only [fgGaugeBTBracket_def, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.mul_apply, Fin.sum_univ_two, fgGaugeGen_00, fgGaugeGen_01, fgGaugeGen_11,
      fgGaugeGenVariation_01, virasoroInf_apply, Dynamics.wittBracket_apply, Real.deriv_sin,
      Real.cos_zero, deriv_const, hd2_sin, hd3_sin, hd2_wb, hd2_one, Real.sin_zero,
      Real.exp_zero, Real.exp_neg] at h01
    norm_num at h01

/-- Repaired Barnich–Troessaert bracket of residual FG gauge generators, reversing the signs of
the connection-dependence variation terms relative to `fgGaugeBTBracket`. -/
noncomputable def fgGaugeBTBracketRepaired (L v w : ℝ → ℝ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (fgGaugeGen L v p * fgGaugeGen L w p - fgGaugeGen L w p * fgGaugeGen L v p) +
    fgGaugeGenVariation L v w p - fgGaugeGenVariation L w v p

/-- Unapplied defining equation for `fgGaugeBTBracketRepaired`. -/
theorem fgGaugeBTBracketRepaired_def (L v w : ℝ → ℝ) :
    fgGaugeBTBracketRepaired L v w = fun p ↦
      (fgGaugeGen L v p * fgGaugeGen L w p - fgGaugeGen L w p * fgGaugeGen L v p) +
        fgGaugeGenVariation L v w p - fgGaugeGenVariation L w v p := by rfl

/-- Pointwise evaluation formula for `fgGaugeBTBracketRepaired`. -/
@[simp] theorem fgGaugeBTBracketRepaired_apply (L v w : ℝ → ℝ) (p : ℝ × ℝ) :
    fgGaugeBTBracketRepaired L v w p =
      (fgGaugeGen L v p * fgGaugeGen L w p - fgGaugeGen L w p * fgGaugeGen L v p) +
        fgGaugeGenVariation L v w p - fgGaugeGenVariation L w v p := by rfl

/-- Exact closure of the repaired gauge Barnich–Troessaert bracket onto $-X_{[v,w]}(L)$. -/
theorem fgGaugeBTBracketRepaired_eq (L v w : ℝ → ℝ) (p : ℝ × ℝ)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    fgGaugeBTBracketRepaired L v w p = -fgGaugeGen L (Dynamics.wittBracket v w) p := by
  rw [fgGaugeBTBracketRepaired_apply]; ext i j
  have hij := congr_fun (congr_fun (fgGaugeGen_commutator_add_witt L v w p hv hw) i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hij ⊢; linarith

/-- The negated gauge generator assignment $v \mapsto -X_v(L)$ is linear and maps the Witt
bracket `Dynamics.wittBracket` to the repaired gauge BT bracket. -/
theorem neg_fgGaugeGen_is_lie_hom (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (∀ v₁ v₂ : ℝ → ℝ, ContDiff ℝ ∞ v₁ → ContDiff ℝ ∞ v₂ →
      -fgGaugeGen L (v₁ + v₂) p = -fgGaugeGen L v₁ p + -fgGaugeGen L v₂ p) ∧
    (∀ (c : ℝ) (v : ℝ → ℝ), ContDiff ℝ ∞ v →
      -fgGaugeGen L (c • v) p = c • (-fgGaugeGen L v p)) ∧
    (∀ v w : ℝ → ℝ, ContDiff ℝ ∞ v → ContDiff ℝ ∞ w →
      ((-fgGaugeGen L v p * -fgGaugeGen L w p - -fgGaugeGen L w p * -fgGaugeGen L v p) +
          fgGaugeGenVariation L v w p - fgGaugeGenVariation L w v p) =
        -fgGaugeGen L (Dynamics.wittBracket v w) p) := by
  refine ⟨fun v₁ v₂ hv₁ hv₂ ↦ ?_, fun c v hv ↦ ?_, fun v w hv hw ↦ ?_⟩
  · rw [fgGaugeGen_add L v₁ v₂ p (hv₁.of_le (by decide)) (hv₂.of_le (by decide)), neg_add]
  · rw [fgGaugeGen_smul L c v p (hv.of_le (by decide)), smul_neg]
  · simpa only [fgGaugeBTBracketRepaired_apply, neg_mul, mul_neg, neg_neg] using
      fgGaugeBTBracketRepaired_eq L v w p hv hw

/-! ### 3. §2.6 Isometries and Virasoro Stabilisers -/

/-- Equivalence between `fgKillVec L v` being a Killing vector field of the FG metric and `v`
stabilising `L` under the infinitesimal Virasoro coadjoint action. -/
theorem isKilling_fgKillVec_iff (L v : ℝ → ℝ) (p : ℝ × ℝ) (hv : ContDiff ℝ 3 v)
    (hL : DifferentiableAt ℝ L p.2) (hdom : Real.exp (2 * p.1) ≠ L p.2) :
    metricLieDeriv (fgKillVec L v) (fgMetricTensor L) p = 0 ↔ virasoroInf v L p.2 = 0 := by
  have hsub : Real.exp (2 * p.1) - L p.2 ≠ 0 := sub_ne_zero.mpr hdom
  have hfg := fgKillVec_preserves_fg_gauge L v p hv hsub
  have h11 := metricLieDeriv_fgKillVec_11 L v p hv hL hsub
  have hfac : 1 - Real.exp (-2 * p.1) * L p.2 ≠ 0 :=
    (show 1 - Real.exp (-2 * p.1) * L p.2 = Real.exp (-2 * p.1) * (Real.exp (2 * p.1) - L p.2)
      from by rw [mul_sub, ← Real.exp_add]; simp) ▸ mul_ne_zero (Real.exp_ne_zero _) hsub
  refine ⟨fun hkill ↦ ?_, fun hvir ↦ ?_⟩
  · have h11z := congr_fun (congr_fun hkill 1) 1
    rw [Matrix.zero_apply, h11] at h11z
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h11z).resolve_right hfac)).resolve_left (by norm_num)
  · ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    exacts [hfg.1, hfg.2.1, hfg.2.2,
      by rw [Matrix.zero_apply, h11, hvir, mul_zero, zero_mul]]

/-- The constant vector field `v = 1` stabilises every constant potential `L₀`. -/
theorem virasoroInf_const_one (L₀ φ : ℝ) : virasoroInf (fun _ ↦ 1) (fun _ ↦ L₀) φ = 0 := by
  rw [virasoroInf_apply, deriv_const, deriv_const, iteratedDeriv_const_zero 1 (by decide) φ]
  ring

/-- The constant vector field `v = 1` generates $\partial_\varphi$ in FG coordinates. -/
theorem fgKillVec_const_one (L₀ : ℝ) :
    fgKillVec (fun _ ↦ L₀) (fun _ ↦ 1) = ⟨fun _ ↦ 0, fun _ ↦ 1⟩ := by
  ext p <;>
    simp [fgKillVec_rhoPart, fgKillVec_phiPart, iteratedDeriv_const_zero 1 (by decide : 1 ≤ 2)]

/-- Uniqueness of constant periodic Virasoro stabilisers for non-degenerate constant potentials
$L_0 \neq n^2 / 4$ ($n \ge 1$). -/
theorem virasoroInf_const_periodic_eq_const (L₀ : ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hper : Periodic v (2 * Real.pi)) (hstab : ∀ φ : ℝ, virasoroInf v (fun _ ↦ L₀) φ = 0)
    (hnondeg : ∀ n : ℕ, 1 ≤ n → L₀ ≠ (n : ℝ) ^ 2 / 4) (φ : ℝ) :
    v φ = v 0 := by
  let w : ℝ → ℝ := deriv v
  have hw : ContDiff ℝ ∞ w := (contDiff_infty_iff_deriv.mp hv).2
  have hwp : Periodic w (2 * Real.pi) := periodic_deriv_of_periodic hper
  have hw'p : Periodic (deriv w) (2 * Real.pi) := periodic_deriv_of_periodic hwp
  have hode : ∀ x : ℝ, iteratedDeriv 2 w x + 4 * L₀ * w x = 0 := fun x ↦ by
    have hs := hstab x; rw [virasoroInf_apply, deriv_const, mul_zero, add_zero] at hs
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ'] at hs; linarith
  have hw_zero : ∀ x : ℝ, w x = 0 := by
    rcases le_or_gt L₀ 0 with hle | hgt
    · have hdw_zero c : deriv w c = 0 := by_contra fun hne ↦ by
        let g x := w x * deriv w x
        let h x := deriv w x ^ 2 - 4 * L₀ * w x ^ 2
        have hg x : HasDerivAt g (h x) x := by
          have hw1 : HasDerivAt (deriv w) (-4 * L₀ * w x) x := by
            simpa only [show iteratedDeriv 2 w x = -4 * L₀ * w x from by linarith [hode x]]
              using hasDerivAt_deriv_of_contDiff_two (hw.of_le (by decide)) x
          convert ((hw.differentiable (by decide) x).hasDerivAt).fun_mul hw1 using 1
          dsimp [h]; ring
        have hcont : Continuous h := ((hw.continuous_deriv (by decide)).pow 2).sub
          (continuous_const.mul ((hw.continuous).pow 2))
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg x)
          (hcont.intervalIntegrable c (c + 2 * Real.pi))
        have hpos : 0 < ∫ x in c..(c + 2 * Real.pi), h x := intervalIntegral.integral_pos
          (by linarith [Real.two_pi_pos]) hcont.continuousOn
          (fun x _ ↦ by dsimp [h]; nlinarith [sq_nonneg (w x), sq_nonneg (deriv w x)])
          ⟨c, ⟨le_rfl, by linarith [Real.two_pi_pos]⟩,
            by dsimp [h]; nlinarith [sq_nonneg (w c), sq_pos_iff.mpr hne]⟩
        simp only [g, hwp c, hw'p c, sub_self] at hint; linarith
      have hw_const x : w x = w 0 :=
        is_const_of_deriv_eq_zero (hw.differentiable (by decide)) hdw_zero x 0
      have hw0 : w 0 = 0 := by
        have hF x : HasDerivAt (fun t ↦ v t - w 0 * t) 0 x := by
          have hFx := (hv.differentiable (by decide) x).hasDerivAt.fun_sub
            ((hasDerivAt_id x).const_mul (w 0))
          rwa [show deriv v x - w 0 * 1 = 0 by
            rw [show deriv v x = w x from rfl, hw_const x]; ring] at hFx
        have hc := is_const_of_deriv_eq_zero (fun x ↦ (hF x).differentiableAt)
          (fun x ↦ (hF x).deriv) (2 * Real.pi) 0
        have hp0 : v (2 * Real.pi) = v 0 := by simpa using hper 0
        exact (mul_eq_zero.mp (by linarith)).resolve_right Real.two_pi_pos.ne'
      exact fun x ↦ by rw [hw_const x, hw0]
    · let κ := Real.sqrt (4 * L₀)
      have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by linarith)
      have hκ_sq : κ ^ 2 = 4 * L₀ := Real.sq_sqrt (by linarith)
      have hw_sol := ode_second_order_sin_cos_unique (hw.of_le (by decide)) hκ_pos
        (fun x ↦ by rw [hκ_sq]; exact hode x)
      let a := w 0; let b := deriv w 0 / κ
      have hdw_sol x : deriv w x = -κ * a * Real.sin (κ * x) + κ * b * Real.cos (κ * x) := by
        rw [show w = fun t ↦ a * Real.cos (κ * t) + b * Real.sin (κ * t) from funext hw_sol,
          (((hasDerivAt_cos_mul κ x).const_mul a).fun_add
            ((hasDerivAt_sin_mul κ x).const_mul b)).deriv]; ring
      have hper1 : a * Real.cos (2 * Real.pi * κ) + b * Real.sin (2 * Real.pi * κ) = a := by
        have h := hwp 0; rwa [zero_add, hw_sol (2 * Real.pi), mul_comm κ] at h
      have hper2 : -a * Real.sin (2 * Real.pi * κ) + b * Real.cos (2 * Real.pi * κ) = b := by
        have h := hw'p 0; rw [zero_add, hdw_sol (2 * Real.pi), hdw_sol 0, mul_comm κ] at h
        simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add] at h
        exact mul_left_cancel₀ hκ_pos.ne' (by linear_combination h)
      let D := (1 - Real.cos (2 * Real.pi * κ)) ^ 2 + Real.sin (2 * Real.pi * κ) ^ 2
      have hD_ne : D ≠ 0 := fun hD0 ↦ by
        have hc : 1 - Real.cos (2 * Real.pi * κ) = 0 := sq_eq_zero_iff.mp (by
          linarith [show D = 0 from hD0, sq_nonneg (1 - Real.cos (2 * Real.pi * κ)),
            sq_nonneg (Real.sin (2 * Real.pi * κ))])
        have hcos : Real.cos (2 * (Real.pi * κ)) = 1 := by rw [← mul_assoc]; linarith
        rw [Real.cos_two_mul, Real.cos_sq'] at hcos
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linarith))
        have hκ_eq : κ = k := mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
        have hk_pos : 0 < k := Int.cast_pos.mp (hκ_eq ▸ hκ_pos)
        have hn : (k.toNat : ℝ) = κ := by rw [hκ_eq]; exact_mod_cast Int.toNat_of_nonneg hk_pos.le
        exact hnondeg k.toNat (by omega) (by rw [hn, hκ_sq]; ring)
      have haD : a * D = 0 := by
        dsimp [D]; linear_combination -(1 - Real.cos (2 * Real.pi * κ)) * hper1 -
          Real.sin (2 * Real.pi * κ) * hper2
      have hbD : b * D = 0 := by
        dsimp [D]; linear_combination Real.sin (2 * Real.pi * κ) * hper1 -
          (1 - Real.cos (2 * Real.pi * κ)) * hper2
      have ha0 : a = 0 := (mul_eq_zero.mp haD).resolve_right hD_ne
      have hb0 : b = 0 := (mul_eq_zero.mp hbD).resolve_right hD_ne
      exact fun x ↦ by
        rw [hw_sol x, show w 0 = a from rfl, show deriv w 0 / κ = b from rfl, ha0, hb0]; ring
  exact is_const_of_deriv_eq_zero (hv.differentiable (by decide)) hw_zero φ 0

/-- First basis stabiliser $v_0(\varphi) = 1$ for constant potentials $L_{0,n} = n^2/4$. -/
def degStab0 : ℝ → ℝ := fun _ ↦ 1

/-- Second basis stabiliser $v_1(\varphi) = \cos(n\varphi)$ for $L_{0,n} = n^2/4$. -/
noncomputable def degStab1 (n : ℕ) : ℝ → ℝ := fun φ ↦ Real.cos ((n : ℝ) * φ)

/-- Third basis stabiliser $v_2(\varphi) = \sin(n\varphi)$ for $L_{0,n} = n^2/4$. -/
noncomputable def degStab2 (n : ℕ) : ℝ → ℝ := fun φ ↦ Real.sin ((n : ℝ) * φ)

/-- Unapplied defining equation for `degStab0`. -/
theorem degStab0_def : degStab0 = fun _ : ℝ ↦ (1 : ℝ) := by rfl

/-- Pointwise evaluation of `degStab0`. -/
@[simp] theorem degStab0_apply (φ : ℝ) : degStab0 φ = 1 := by rfl

/-- Unapplied defining equation for `degStab1`. -/
theorem degStab1_def (n : ℕ) : degStab1 n = fun φ : ℝ ↦ Real.cos ((n : ℝ) * φ) := by rfl

/-- Pointwise evaluation of `degStab1`. -/
@[simp] theorem degStab1_apply (n : ℕ) (φ : ℝ) : degStab1 n φ = Real.cos ((n : ℝ) * φ) := by rfl

/-- Unapplied defining equation for `degStab2`. -/
theorem degStab2_def (n : ℕ) : degStab2 n = fun φ : ℝ ↦ Real.sin ((n : ℝ) * φ) := by rfl

/-- Pointwise evaluation of `degStab2`. -/
@[simp] theorem degStab2_apply (n : ℕ) (φ : ℝ) : degStab2 n φ = Real.sin ((n : ℝ) * φ) := by rfl

/-- Smoothness of `degStab0`. -/
theorem contDiff_degStab0 : ContDiff ℝ ∞ degStab0 := contDiff_const

/-- Smoothness of `degStab1 n`. -/
theorem contDiff_degStab1 (n : ℕ) : ContDiff ℝ ∞ (degStab1 n) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- Smoothness of `degStab2 n`. -/
theorem contDiff_degStab2 (n : ℕ) : ContDiff ℝ ∞ (degStab2 n) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- $2\pi$-periodicity of `degStab0`. -/
theorem periodic_degStab0 : Periodic degStab0 (2 * Real.pi) := fun _ ↦ rfl

/-- $2\pi$-periodicity of `degStab1 n`. -/
theorem periodic_degStab1 (n : ℕ) : Periodic (degStab1 n) (2 * Real.pi) := fun φ ↦ by
  simp only [degStab1_apply, mul_add]; exact Real.cos_add_nat_mul_two_pi _ n

/-- $2\pi$-periodicity of `degStab2 n`. -/
theorem periodic_degStab2 (n : ℕ) : Periodic (degStab2 n) (2 * Real.pi) := fun φ ↦ by
  simp only [degStab2_apply, mul_add]; exact Real.sin_add_nat_mul_two_pi _ n

private lemma deriv_degStab1 (n : ℕ) (φ : ℝ) :
    deriv (degStab1 n) φ = -(n : ℝ) * Real.sin ((n : ℝ) * φ) := by
  rw [degStab1_def]; exact (hasDerivAt_cos_mul n φ).deriv

private lemma deriv_degStab2 (n : ℕ) (φ : ℝ) :
    deriv (degStab2 n) φ = (n : ℝ) * Real.cos ((n : ℝ) * φ) := by
  rw [degStab2_def]; exact (hasDerivAt_sin_mul n φ).deriv

private lemma iteratedDeriv_two_degStab1 (n : ℕ) (φ : ℝ) :
    iteratedDeriv 2 (degStab1 n) φ = -(n : ℝ) ^ 2 * Real.cos ((n : ℝ) * φ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_degStab1 n)]
  convert ((hasDerivAt_sin_mul n φ).const_mul (-(n : ℝ))).deriv using 1; ring

private lemma iteratedDeriv_two_degStab2 (n : ℕ) (φ : ℝ) :
    iteratedDeriv 2 (degStab2 n) φ = -(n : ℝ) ^ 2 * Real.sin ((n : ℝ) * φ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_degStab2 n)]
  convert ((hasDerivAt_cos_mul n φ).const_mul (n : ℝ)).deriv using 1; ring

/-- `degStab0` stabilises every constant potential $L_0$. -/
theorem virasoroInf_degStab0 (L₀ φ : ℝ) : virasoroInf degStab0 (fun _ ↦ L₀) φ = 0 := by
  rw [degStab0_def]; exact virasoroInf_const_one L₀ φ

/-- `degStab1 n` stabilises the degenerate potential $L_{0,n} = n^2/4$. -/
theorem virasoroInf_degStab1 (n : ℕ) (φ : ℝ) :
    virasoroInf (degStab1 n) (fun _ ↦ (n : ℝ) ^ 2 / 4) φ = 0 := by
  have hd3 : iteratedDeriv 3 (degStab1 n) φ = (n : ℝ) ^ 3 * Real.sin ((n : ℝ) * φ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2),
      funext (iteratedDeriv_two_degStab1 n)]
    convert ((hasDerivAt_cos_mul n φ).const_mul (-(n : ℝ) ^ 2)).deriv using 1; ring
  rw [virasoroInf_apply, deriv_degStab1, deriv_const, hd3]; ring

/-- `degStab2 n` stabilises the degenerate potential $L_{0,n} = n^2/4$. -/
theorem virasoroInf_degStab2 (n : ℕ) (φ : ℝ) :
    virasoroInf (degStab2 n) (fun _ ↦ (n : ℝ) ^ 2 / 4) φ = 0 := by
  have hd3 : iteratedDeriv 3 (degStab2 n) φ = -(n : ℝ) ^ 3 * Real.cos ((n : ℝ) * φ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2),
      funext (iteratedDeriv_two_degStab2 n)]
    convert ((hasDerivAt_sin_mul n φ).const_mul (-(n : ℝ) ^ 2)).deriv using 1; ring
  rw [virasoroInf_apply, deriv_degStab2, deriv_const, hd3]; ring

/-- Classification of smooth Virasoro stabilisers of $L_{0,n} = n^2/4$ ($n \ge 1$) as linear
combinations of `degStab0`, `degStab1 n`, and `degStab2 n` (in particular, all solutions are
automatically $2\pi$-periodic). -/
theorem virasoroInf_degenerate_eq_linear_comb {n : ℕ} (hn : 1 ≤ n) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hstab : ∀ φ : ℝ, virasoroInf v (fun _ ↦ (n : ℝ) ^ 2 / 4) φ = 0) :
    ∃ c₀ c₁ c₂ : ℝ, v = c₀ • degStab0 + c₁ • degStab1 n + c₂ • degStab2 n := by
  let w : ℝ → ℝ := deriv v
  have hw : ContDiff ℝ ∞ w := (contDiff_infty_iff_deriv.mp hv).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hode : ∀ x : ℝ, iteratedDeriv 2 w x + (n : ℝ) ^ 2 * w x = 0 := fun x ↦ by
    have hs := hstab x; have h3 : iteratedDeriv 3 v x = iteratedDeriv 2 w x := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ']
    rw [virasoroInf_apply, deriv_const, mul_zero, add_zero, h3] at hs; linarith
  have hw_sol := ode_second_order_sin_cos_unique (hw.of_le (by decide)) hn_pos hode
  let c₁ : ℝ := -(deriv w 0) / (n : ℝ) ^ 2; let c₂ : ℝ := w 0 / (n : ℝ)
  let c₀ : ℝ := v 0 - c₁
  let V : ℝ → ℝ := c₀ • degStab0 + c₁ • degStab1 n + c₂ • degStab2 n
  have hV φ : HasDerivAt V (w φ) φ := by
    change HasDerivAt (fun x ↦ c₀ * 1 + c₁ * Real.cos ((n : ℝ) * x) +
      c₂ * Real.sin ((n : ℝ) * x)) (w φ) φ
    have hd := (hasDerivAt_const φ (c₀ * 1)).fun_add ((hasDerivAt_cos_mul n φ).const_mul c₁)
    convert hd.fun_add ((hasDerivAt_sin_mul n φ).const_mul c₂) using 1
    rw [hw_sol φ]; dsimp [c₁, c₂]; field_simp [hn_pos.ne']; ring
  have hconst := is_const_of_deriv_eq_zero
    (fun φ ↦ (hv.differentiable (by decide) φ).fun_sub (hV φ).differentiableAt) fun φ ↦ by
      rw [((hv.differentiable (by decide) φ).hasDerivAt.fun_sub (hV φ)).deriv, sub_self]
  exact ⟨c₀, c₁, c₂, funext fun φ ↦ by
    have h0 := hconst φ 0; dsimp [V] at h0 ⊢; simp [c₀] at h0 ⊢; linarith⟩

private lemma fgKillVec_degStab_phiPart_aux (n : ℕ) (ρ a : ℝ)
    (hdom : Real.exp (2 * ρ) - (n : ℝ) ^ 2 / 4 ≠ 0) :
    a - (-((n : ℝ) ^ 2) * a) / (2 * (Real.exp (2 * ρ) - (n : ℝ) ^ 2 / 4)) =
      a * ((Real.exp (2 * ρ) + (n : ℝ) ^ 2 / 4) / (Real.exp (2 * ρ) - (n : ℝ) ^ 2 / 4)) := by
  have h4 : 4 * Real.exp (2 * ρ) - (n : ℝ) ^ 2 ≠ 0 := fun h ↦ hdom (by linarith)
  rw [show 2 * (Real.exp (2 * ρ) - (n : ℝ) ^ 2 / 4) = (4 * Real.exp (2 * ρ) - (n : ℝ) ^ 2) / 2
      by ring,
    show Real.exp (2 * ρ) - (n : ℝ) ^ 2 / 4 = (4 * Real.exp (2 * ρ) - (n : ℝ) ^ 2) / 4 by ring]
  field_simp [h4]; ring

/-- Unshifted FG Killing vector field components for `degStab1 n` at $L_{0,n} = n^2/4$. -/
theorem fgKillVec_degStab1 (n : ℕ) (p : ℝ × ℝ) (hdom : Real.exp (2 * p.1) - (n : ℝ) ^ 2 / 4 ≠ 0) :
    (fgKillVec (fun _ ↦ (n : ℝ) ^ 2 / 4) (degStab1 n)).rhoPart p =
        (n : ℝ) * Real.sin ((n : ℝ) * p.2) ∧
      (fgKillVec (fun _ ↦ (n : ℝ) ^ 2 / 4) (degStab1 n)).phiPart p =
        Real.cos ((n : ℝ) * p.2) *
          ((Real.exp (2 * p.1) + (n : ℝ) ^ 2 / 4) / (Real.exp (2 * p.1) - (n : ℝ) ^ 2 / 4)) := by
  simp only [fgKillVec_rhoPart, fgKillVec_phiPart, deriv_degStab1, iteratedDeriv_two_degStab1,
    degStab1_apply]; exact ⟨by ring, fgKillVec_degStab_phiPart_aux n p.1 _ hdom⟩

/-- Unshifted FG Killing vector field components for `degStab2 n` at $L_{0,n} = n^2/4$. -/
theorem fgKillVec_degStab2 (n : ℕ) (p : ℝ × ℝ) (hdom : Real.exp (2 * p.1) - (n : ℝ) ^ 2 / 4 ≠ 0) :
    (fgKillVec (fun _ ↦ (n : ℝ) ^ 2 / 4) (degStab2 n)).rhoPart p =
        -(n : ℝ) * Real.cos ((n : ℝ) * p.2) ∧
      (fgKillVec (fun _ ↦ (n : ℝ) ^ 2 / 4) (degStab2 n)).phiPart p =
        Real.sin ((n : ℝ) * p.2) *
          ((Real.exp (2 * p.1) + (n : ℝ) ^ 2 / 4) / (Real.exp (2 * p.1) - (n : ℝ) ^ 2 / 4)) := by
  simp only [fgKillVec_rhoPart, fgKillVec_phiPart, deriv_degStab2, iteratedDeriv_two_degStab2,
    degStab2_apply]; exact ⟨by ring, fgKillVec_degStab_phiPart_aux n p.1 _ hdom⟩

private lemma exp_shift_log_div_two {n : ℕ} (hn : 1 ≤ n) (ρ₀ : ℝ) :
    Real.exp (2 * (ρ₀ + Real.log ((n : ℝ) / 2))) = Real.exp (2 * ρ₀) * ((n : ℝ) ^ 2 / 4) := by
  rw [mul_add, Real.exp_add, show (2 : ℝ) * Real.log ((n : ℝ) / 2) =
    Real.log (((n : ℝ) / 2) ^ 2) from by rw [Real.log_pow]; ring,
    Real.exp_log (pow_pos (by positivity) 2)]; ring

private lemma exp_ratio_eq_coth (ρ₀ : ℝ) (hρ₀ : ρ₀ ≠ 0) :
    (Real.exp (2 * ρ₀) + 1) / (Real.exp (2 * ρ₀) - 1) = Real.cosh ρ₀ / Real.sinh ρ₀ := by
  have hden : Real.exp ρ₀ ^ 2 - 1 ≠ 0 := fun h ↦ hρ₀ (by
    have hexp : Real.exp (2 * ρ₀) = 1 := by rw [two_mul, Real.exp_add, ← sq]; linarith
    rw [Real.exp_eq_one_iff] at hexp; linarith)
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, two_mul, Real.exp_add, ← sq]
  field_simp [hden, Real.sinh_ne_zero.mpr hρ₀, Real.exp_ne_zero ρ₀]

private lemma shifted_exp_ratio_coth {n : ℕ} (hn : 1 ≤ n) {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) :
    Real.exp (2 * (ρ₀ + Real.log ((n : ℝ) / 2))) - (n : ℝ) ^ 2 / 4 ≠ 0 ∧
      (Real.exp (2 * (ρ₀ + Real.log ((n : ℝ) / 2))) + (n : ℝ) ^ 2 / 4) /
          (Real.exp (2 * (ρ₀ + Real.log ((n : ℝ) / 2))) - (n : ℝ) ^ 2 / 4) =
        Real.cosh ρ₀ / Real.sinh ρ₀ := by
  have hn_ne : (n : ℝ) ^ 2 / 4 ≠ 0 := by positivity
  have hden0 : Real.exp (2 * ρ₀) - 1 ≠ 0 :=
    fun h ↦ hρ₀ (by rw [sub_eq_zero, Real.exp_eq_one_iff] at h; linarith)
  rw [exp_shift_log_div_two hn ρ₀, ← exp_ratio_eq_coth ρ₀ hρ₀]
  exact ⟨fun h ↦ hden0 (mul_right_cancel₀ hn_ne (by linarith)), by field_simp [hn_ne, hden0]⟩

/-- Shifted polar formula matching $\coth(\rho_0)$ for `fgKillVec` of `degStab1 n` under
$\rho = \rho_0 + \log(n/2)$. -/
theorem fgKillVec_degStab1_shifted {n : ℕ} (hn : 1 ≤ n) {ρ₀ φ : ℝ} (hρ₀ : ρ₀ ≠ 0) :
    (fgKillVec (fun _ ↦ (n : ℝ) ^ 2 / 4) (degStab1 n)).rhoPart
        (ρ₀ + Real.log ((n : ℝ) / 2), φ) =
      (n : ℝ) * Real.sin ((n : ℝ) * φ) ∧
    (fgKillVec (fun _ ↦ (n : ℝ) ^ 2 / 4) (degStab1 n)).phiPart
        (ρ₀ + Real.log ((n : ℝ) / 2), φ) =
      Real.cos ((n : ℝ) * φ) * Real.cosh ρ₀ / Real.sinh ρ₀ := by
  obtain ⟨hdom, hrat⟩ := shifted_exp_ratio_coth hn hρ₀
  have ⟨h1, h2⟩ := fgKillVec_degStab1 n (ρ₀ + Real.log ((n : ℝ) / 2), φ) hdom
  exact ⟨h1, by rw [h2, hrat]; ring⟩

/-- Shifted polar formula matching $\coth(\rho_0)$ for `fgKillVec` of `degStab2 n` under
$\rho = \rho_0 + \log(n/2)$. -/
theorem fgKillVec_degStab2_shifted {n : ℕ} (hn : 1 ≤ n) {ρ₀ φ : ℝ} (hρ₀ : ρ₀ ≠ 0) :
    (fgKillVec (fun _ ↦ (n : ℝ) ^ 2 / 4) (degStab2 n)).rhoPart
        (ρ₀ + Real.log ((n : ℝ) / 2), φ) =
      -(n : ℝ) * Real.cos ((n : ℝ) * φ) ∧
    (fgKillVec (fun _ ↦ (n : ℝ) ^ 2 / 4) (degStab2 n)).phiPart
        (ρ₀ + Real.log ((n : ℝ) / 2), φ) =
      Real.sin ((n : ℝ) * φ) * Real.cosh ρ₀ / Real.sinh ρ₀ := by
  obtain ⟨hdom, hrat⟩ := shifted_exp_ratio_coth hn hρ₀
  have ⟨h1, h2⟩ := fgKillVec_degStab2 n (ρ₀ + Real.log ((n : ℝ) / 2), φ) hdom
  exact ⟨h1, by rw [h2, hrat]; ring⟩

/-- Refutation of the unshifted $\coth(\rho)$ coordinate formula in §2.6 at
$n = 1$, $\rho = 1$, $\varphi = 0$. -/
theorem not_fgKillVec_degStab1_unshifted_coth :
    (fgKillVec (fun _ ↦ (1 : ℝ) ^ 2 / 4) (degStab1 1)).phiPart (1, 0) ≠
      Real.cos ((1 : ℝ) * 0) * Real.cosh 1 / Real.sinh 1 := by
  have he1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have he2 : 4 < Real.exp 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hdom : Real.exp (2 * ((1, 0) : ℝ × ℝ).1) - ((1 : ℕ) : ℝ) ^ 2 / 4 ≠ 0 := by simp; linarith
  have h1 := (fgKillVec_degStab1 1 (1, 0) hdom).2
  simp only [Nat.cast_one, mul_zero, Real.cos_zero, one_mul, mul_one, one_pow] at h1 ⊢
  rw [h1, ← exp_ratio_eq_coth 1 one_ne_zero, mul_one]
  intro h; have hmul := (div_eq_div_iff (by linarith) (by linarith)).mp h
  exact Real.exp_ne_zero 2 (by linarith)

/-- First $\mathfrak{sl}(2, \mathbb{R})$ Witt bracket relation $[v_0, v_1] = -n v_2$. -/
theorem wittBracket_degStab0_degStab1 (n : ℕ) :
    Dynamics.wittBracket degStab0 (degStab1 n) = -(n : ℝ) • degStab2 n := by
  ext φ; simp only [Dynamics.wittBracket_apply, degStab0_apply, degStab1_apply, Pi.smul_apply,
    smul_eq_mul, degStab2_apply, deriv_degStab1,
    show deriv degStab0 φ = 0 from by rw [degStab0_def]; exact deriv_const φ 1]; ring

/-- Second $\mathfrak{sl}(2, \mathbb{R})$ Witt bracket relation $[v_0, v_2] = n v_1$. -/
theorem wittBracket_degStab0_degStab2 (n : ℕ) :
    Dynamics.wittBracket degStab0 (degStab2 n) = (n : ℝ) • degStab1 n := by
  ext φ; simp only [Dynamics.wittBracket_apply, degStab0_apply, degStab2_apply, Pi.smul_apply,
    smul_eq_mul, degStab1_apply, deriv_degStab2,
    show deriv degStab0 φ = 0 from by rw [degStab0_def]; exact deriv_const φ 1]; ring

/-- Third $\mathfrak{sl}(2, \mathbb{R})$ Witt bracket relation $[v_1, v_2] = n v_0$. -/
theorem wittBracket_degStab1_degStab2 (n : ℕ) :
    Dynamics.wittBracket (degStab1 n) (degStab2 n) = (n : ℝ) • degStab0 := by
  ext φ; simp only [Dynamics.wittBracket_apply, degStab1_apply, degStab2_apply, Pi.smul_apply,
    smul_eq_mul, degStab0_apply, deriv_degStab1, deriv_degStab2]
  linear_combination (n : ℝ) * Real.cos_sq_add_sin_sq ((n : ℝ) * φ)

/-- On Virasoro stabilisers of $L$, the Barnich–Troessaert bracket agrees with the ordinary
coordinate Lie bracket. -/
theorem fgKillBTBracket_eq_lieBracket_of_stabiliser (L v w : ℝ → ℝ) (p : ℝ × ℝ)
    (hv : virasoroInf v L p.2 = 0) (hw : virasoroInf w L p.2 = 0) :
    (fgKillBTBracket L v w).rhoPart p =
        (CylVecField.lieBracket (fgKillVec L v) (fgKillVec L w)).rhoPart p ∧
      (fgKillBTBracket L v w).phiPart p =
        (CylVecField.lieBracket (fgKillVec L v) (fgKillVec L w)).phiPart p := by
  simp only [fgKillBTBracket_def, CylVecField.add_rhoPart, CylVecField.add_phiPart,
    CylVecField.sub_rhoPart, CylVecField.sub_phiPart, Pi.add_apply, Pi.sub_apply,
    fgKillVecVariation_rhoPart, fgKillVecVariation_phiPart, hv, hw, mul_zero, neg_zero,
    zero_div, sub_zero, add_zero, and_self]

/-- Combined $\mathfrak{sl}(2,\mathbb{R})$ Killing algebra closure: for smooth stabilisers
`v, w` of `L`, both the BT bracket and ordinary Lie bracket coincide with `fgKillVec L [v, w]`. -/
theorem lieBracket_fgKillVec_of_stabiliser (L v w : ℝ → ℝ) (p : ℝ × ℝ)
    (hv_smooth : ContDiff ℝ ∞ v) (hw_smooth : ContDiff ℝ ∞ w)
    (hL : DifferentiableAt ℝ L p.2) (hdom : Real.exp (2 * p.1) - L p.2 ≠ 0)
    (hv : virasoroInf v L p.2 = 0) (hw : virasoroInf w L p.2 = 0) :
    (fgKillBTBracket L v w).rhoPart p =
        (CylVecField.lieBracket (fgKillVec L v) (fgKillVec L w)).rhoPart p ∧
      (fgKillBTBracket L v w).phiPart p =
        (CylVecField.lieBracket (fgKillVec L v) (fgKillVec L w)).phiPart p ∧
      (CylVecField.lieBracket (fgKillVec L v) (fgKillVec L w)).rhoPart p =
        (fgKillVec L (Dynamics.wittBracket v w)).rhoPart p ∧
      (CylVecField.lieBracket (fgKillVec L v) (fgKillVec L w)).phiPart p =
        (fgKillVec L (Dynamics.wittBracket v w)).phiPart p := by
  have ⟨h1a, h1b⟩ := fgKillBTBracket_eq_lieBracket_of_stabiliser L v w p hv hw
  have ⟨h2a, h2b⟩ := fgKillBTBracket_eq L v w p hv_smooth hw_smooth hL hdom
  exact ⟨h1a, h1b, h1a.symm.trans h2a, h1b.symm.trans h2b⟩

end Papers.arxiv_2410_01302
