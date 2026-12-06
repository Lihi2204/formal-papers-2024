module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v1), https://arxiv.org/abs/2406.07425v1, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07425.RecursionOperators.GeneralIntegro

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Rational and Affine Jet Forms and Derivative Expansions

This module defines the canonical rational-in-$u_{xx}$ (`ratJet`) and affine-in-$u_{xx}$
(`affJet`) second-order jet templates used across the classification in Proposition 2 of
`arXiv:2406.07425v1` under standard Lean axioms, together with
their smoothness, partial-derivative, and first- and second-order flow-derivative formulas:

- `ratJet P B Q₀ Q₁ u₀ u₁ u₂ := P u₁ / (u₂ + B u₁) + Q₀ u₁ + u₀ * Q₁ u₁`
- `affJet L N _ u₁ u₂ := L u₁ * u₂ + N u₁`
- partial derivatives `partialU_*`, `partialUx_*`, `partialUxx_*` and smoothness lemmas;
- first and second spatial derivatives of `evalSecondOrder (ratJet ...)` and
  `evalSecondOrder (affJet ...)`, and first spatial derivatives of `partial* (ratJet ...)`;
- `exists_jet_profile` realizing arbitrary fourth-order jet values via `jetPoly5`.

## Main declarations

- `Papers.arxiv_2406_07425.ratJet`, `Papers.arxiv_2406_07425.affJet`
- `Papers.arxiv_2406_07425.contDiffAt_ratJet`,
  `Papers.arxiv_2406_07425.partialU_ratJet`,
  `Papers.arxiv_2406_07425.partialUx_ratJet`,
  `Papers.arxiv_2406_07425.partialUxx_ratJet`
- `Papers.arxiv_2406_07425.contDiffAt_affJet`,
  `Papers.arxiv_2406_07425.partialU_affJet`,
  `Papers.arxiv_2406_07425.partialUx_affJet`,
  `Papers.arxiv_2406_07425.partialUxx_affJet`
- `Papers.arxiv_2406_07425.exists_jet_profile`
- `Papers.arxiv_2406_07425.deriv_evalSecondOrder_ratJet`,
  `Papers.arxiv_2406_07425.iteratedDeriv2_evalSecondOrder_ratJet`,
  `Papers.arxiv_2406_07425.deriv_evalSecondOrder_affJet`,
  `Papers.arxiv_2406_07425.iteratedDeriv2_evalSecondOrder_affJet`,
  `Papers.arxiv_2406_07425.deriv_partialUxx_ratJet`,
  `Papers.arxiv_2406_07425.deriv_partialUx_ratJet`,
  `Papers.arxiv_2406_07425.deriv_partialU_ratJet`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`), Section 2,
  Proposition 2 (`\label{Prop-R-Diff-2}`, lines 531–717): shared jet calculus primitives for
  the Möbius-rational evolution equations and their differential/nonlocal operator factors.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07425

/-! ### Rational and affine second-order jet templates -/

/-- Second-order jet template $P(u_x)/(u_{xx} + B(u_x)) + Q_0(u_x) + u \cdot Q_1(u_x)$
covering all evolution right-hand sides and local operator coefficients in Proposition 2. -/
noncomputable def ratJet (P B Q₀ Q₁ : ℝ → ℝ) (u₀ u₁ u₂ : ℝ) : ℝ :=
  P u₁ / (u₂ + B u₁) + Q₀ u₁ + u₀ * Q₁ u₁

theorem ratJet_def (P B Q₀ Q₁ : ℝ → ℝ) :
    ratJet P B Q₀ Q₁ = fun u₀ u₁ u₂ ↦ P u₁ / (u₂ + B u₁) + Q₀ u₁ + u₀ * Q₁ u₁ := by
  rfl

@[simp, grind =]
theorem ratJet_apply (P B Q₀ Q₁ : ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    ratJet P B Q₀ Q₁ u₀ u₁ u₂ = P u₁ / (u₂ + B u₁) + Q₀ u₁ + u₀ * Q₁ u₁ := by
  rfl

/-- Second-order jet template $L(u_x) u_{xx} + N(u_x)$ affine in $u_{xx}$ for cosymmetry
factors $\Lambda(u_x, u_{xx})$ in Proposition 2. -/
noncomputable def affJet (L N : ℝ → ℝ) (_ u₁ u₂ : ℝ) : ℝ :=
  L u₁ * u₂ + N u₁

theorem affJet_def (L N : ℝ → ℝ) :
    affJet L N = fun _ u₁ u₂ ↦ L u₁ * u₂ + N u₁ := by
  rfl

@[simp, grind =]
theorem affJet_apply (L N : ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    affJet L N u₀ u₁ u₂ = L u₁ * u₂ + N u₁ := by
  rfl

/-! ### Private one-dimensional calculus helpers -/

private theorem contDiffAt_deriv_of_succ {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (deriv f) x := by
  rw [show deriv f = fun y ↦ fderiv ℝ f y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact (hf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const

private theorem contDiffAt_iteratedDeriv2_of_add2 {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 2) f x) : ContDiffAt ℝ n (iteratedDeriv 2 f) x := by
  rw [show iteratedDeriv 2 f = deriv (deriv f) from
    funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact contDiffAt_deriv_of_succ (contDiffAt_deriv_of_succ hf)

private theorem hasDerivAt_iteratedDeriv_at {k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f x) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hk : ContDiffAt ℝ 1 (iteratedDeriv k f) x := by
    induction k generalizing f with
    | zero => simpa [iteratedDeriv_zero] using hf
    | succ k ih =>
      rw [show iteratedDeriv (k + 1) f = iteratedDeriv k (deriv f) from
        funext fun y ↦ by rw [iteratedDeriv_succ']]
      exact ih (contDiffAt_deriv_of_succ hf)
  rw [← show deriv (iteratedDeriv k f) x = iteratedDeriv (k + 1) f x by rw [iteratedDeriv_succ]]
  exact (hk.differentiableAt (by norm_num)).hasDerivAt

private theorem deriv_mul_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) :
    deriv (fun y ↦ a y * b y) x = deriv a x * b x + a x * deriv b x :=
  (((ha.differentiableAt (by norm_num)).hasDerivAt).mul
    ((hb.differentiableAt (by norm_num)).hasDerivAt)).deriv

private theorem deriv_add_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) :
    deriv (fun y ↦ a y + b y) x = deriv a x + deriv b x :=
  (((ha.differentiableAt (by norm_num)).hasDerivAt).add
    ((hb.differentiableAt (by norm_num)).hasDerivAt)).deriv

private theorem deriv_div_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) (hbx : b x ≠ 0) :
    deriv (fun y ↦ a y / b y) x = (deriv a x * b x - a x * deriv b x) / b x ^ 2 :=
  (((ha.differentiableAt (by norm_num)).hasDerivAt).div
    ((hb.differentiableAt (by norm_num)).hasDerivAt) hbx).deriv

private theorem iteratedDeriv2_mul_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    iteratedDeriv 2 (fun y ↦ a y * b y) x =
      iteratedDeriv 2 a x * b x + 2 * deriv a x * deriv b x + a x * iteratedDeriv 2 b x := by
  have hev : deriv (fun y ↦ a y * b y) =ᶠ[nhds x] fun y ↦ deriv a y * b y + a y * deriv b y := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with y hya hyb
    exact deriv_mul_at (hya.of_le (by norm_num)) (hyb.of_le (by norm_num))
  have ha' := contDiffAt_deriv_of_succ ha
  have hb' := contDiffAt_deriv_of_succ hb
  have ha0 := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hb0 := hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_add_at (ha'.mul hb0) (ha0.mul hb'), deriv_mul_at ha' hb0, deriv_mul_at ha0 hb',
    show deriv (deriv a) x = iteratedDeriv 2 a x by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv b) x = iteratedDeriv 2 b x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

private theorem iteratedDeriv2_add_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    iteratedDeriv 2 (fun y ↦ a y + b y) x = iteratedDeriv 2 a x + iteratedDeriv 2 b x := by
  have hev : deriv (fun y ↦ a y + b y) =ᶠ[nhds x] fun y ↦ deriv a y + deriv b y := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with y hya hyb
    exact deriv_add_at (hya.of_le (by norm_num)) (hyb.of_le (by norm_num))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_add_at (contDiffAt_deriv_of_succ ha) (contDiffAt_deriv_of_succ hb),
    show deriv (deriv a) x = iteratedDeriv 2 a x by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv b) x = iteratedDeriv 2 b x by rw [iteratedDeriv_succ, iteratedDeriv_one]]

private theorem iteratedDeriv2_div_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) (hbx : b x ≠ 0) :
    iteratedDeriv 2 (fun y ↦ a y / b y) x =
      (iteratedDeriv 2 a x * b x ^ 2 - a x * b x * iteratedDeriv 2 b x -
        2 * deriv a x * b x * deriv b x + 2 * a x * deriv b x ^ 2) / b x ^ 3 := by
  have hev : deriv (fun y ↦ a y / b y) =ᶠ[nhds x]
      fun y ↦ (deriv a y * b y - a y * deriv b y) / b y ^ 2 := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num),
      hb.continuousAt.eventually (isOpen_ne.mem_nhds hbx)] with y hya hyb hyne
    exact deriv_div_at (hya.of_le (by norm_num)) (hyb.of_le (by norm_num)) hyne
  have ha' := contDiffAt_deriv_of_succ ha
  have hb' := contDiffAt_deriv_of_succ hb
  have ha0 := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hb0 := hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hd_num : deriv (fun y ↦ deriv a y * b y - a y * deriv b y) x =
      iteratedDeriv 2 a x * b x - a x * iteratedDeriv 2 b x := by
    have hd := (((ha'.differentiableAt (by norm_num)).hasDerivAt.mul
      (hb0.differentiableAt (by norm_num)).hasDerivAt).sub
      ((ha0.differentiableAt (by norm_num)).hasDerivAt.mul
      (hb'.differentiableAt (by norm_num)).hasDerivAt)).deriv
    rw [show deriv a * b - a * deriv b = fun y ↦ deriv a y * b y - a y * deriv b y from rfl,
      show deriv (deriv a) x = iteratedDeriv 2 a x by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv b) x = iteratedDeriv 2 b x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      at hd
    linarith
  have hd_den : deriv (fun y ↦ b y ^ 2) x = 2 * b x * deriv b x := by
    rw [show (fun y ↦ b y ^ 2) = fun y ↦ b y * b y from funext fun y ↦ sq (b y),
      deriv_mul_at hb0 hb0]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_div_at ((ha'.mul hb0).sub (ha0.mul hb')) (hb0.pow 2) (pow_ne_zero 2 hbx),
    hd_num, hd_den]
  field_simp
  ring

private theorem deriv_comp_u1 {f u : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 1 f (deriv u x)) (hu : ContDiffAt ℝ 3 u x) :
    deriv (fun y ↦ f (deriv u y)) x = deriv f (deriv u x) * iteratedDeriv 2 u x := by
  have h1 := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hu2 : ContDiffAt ℝ ((1 : ℕ) + 1) u x := hu.of_le (by norm_num)
  have h2 : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_at (k := 1) hu2
  exact (h1.comp x h2).deriv

private theorem iteratedDeriv2_comp_u1 {f u : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f (deriv u x)) (hu : ContDiffAt ℝ 4 u x) :
    iteratedDeriv 2 (fun y ↦ f (deriv u y)) x =
      iteratedDeriv 2 f (deriv u x) * iteratedDeriv 2 u x ^ 2 +
        deriv f (deriv u x) * iteratedDeriv 3 u x := by
  have hu1_cd := contDiffAt_deriv_of_succ hu
  have hev : deriv (fun y ↦ f (deriv u y)) =ᶠ[nhds x]
      fun y ↦ deriv f (deriv u y) * iteratedDeriv 2 u y := by
    filter_upwards [hu1_cd.continuousAt.eventually (hf.eventually (by norm_num)),
      hu.eventually (by norm_num)] with y hyf hyu
    exact deriv_comp_u1 (hyf.of_le (by norm_num)) (hyu.of_le (by norm_num))
  have hf' : ContDiffAt ℝ 1 (fun y ↦ deriv f (deriv u y)) x :=
    (contDiffAt_deriv_of_succ hf).comp x (hu1_cd.of_le (by norm_num))
  have hu2_cd : ContDiffAt ℝ 1 (iteratedDeriv 2 u) x :=
    (contDiffAt_iteratedDeriv2_of_add2 hu).of_le (by norm_num)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, deriv_mul_at hf' hu2_cd,
    deriv_comp_u1 (contDiffAt_deriv_of_succ hf) (hu.of_le (by norm_num)),
    (hasDerivAt_iteratedDeriv_at (k := 2) (hu.of_le (by norm_num))).deriv,
    show deriv (deriv f) (deriv u x) = iteratedDeriv 2 f (deriv u x) by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

private theorem iteratedDeriv_u2_derivs {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 4 u x) :
    deriv (iteratedDeriv 2 u) x = iteratedDeriv 3 u x ∧
      iteratedDeriv 2 (iteratedDeriv 2 u) x = iteratedDeriv 4 u x := by
  refine ⟨(hasDerivAt_iteratedDeriv_at (k := 2) (hu.of_le (by norm_num))).deriv, ?_⟩
  rw [show iteratedDeriv 2 (iteratedDeriv 2 u) x = deriv (deriv (iteratedDeriv 2 u)) x by
        rw [iteratedDeriv_succ, iteratedDeriv_one],
    iteratedDeriv_succ.symm, (hasDerivAt_iteratedDeriv_at (k := 3) hu).deriv]

/-! ### Smoothness and partial derivatives of `ratJet` and `affJet` -/

/-- Smoothness of `ratJet P B Q₀ Q₁` at a jet point $p$ where $u_2 + B(u_1) \ne 0$. -/
theorem contDiffAt_ratJet {n : ℕ} {P B Q₀ Q₁ : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hP : ContDiffAt ℝ n P p.2.1) (hB : ContDiffAt ℝ n B p.2.1)
    (hQ₀ : ContDiffAt ℝ n Q₀ p.2.1) (hQ₁ : ContDiffAt ℝ n Q₁ p.2.1) (hne : p.2.2 + B p.2.1 ≠ 0) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ ratJet P B Q₀ Q₁ q.1 q.2.1 q.2.2) p := by
  simp only [ratJet_apply]
  exact (((hP.comp p contDiffAt_snd.fst).div (contDiffAt_snd.snd.add (hB.comp p contDiffAt_snd.fst))
    hne).add (hQ₀.comp p contDiffAt_snd.fst)).add
      (contDiffAt_fst.mul (hQ₁.comp p contDiffAt_snd.fst))

/-- Partial derivative $\partial_{u} (\mathrm{ratJet}\, P\, B\, Q_0\, Q_1) = Q_1(u_1)$. -/
theorem partialU_ratJet (P B Q₀ Q₁ : ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    partialU (ratJet P B Q₀ Q₁) u₀ u₁ u₂ = Q₁ u₁ := by
  rw [partialU_apply]
  simp only [ratJet_apply]
  exact (((hasDerivAt_const u₀ (P u₁ / (u₂ + B u₁))).add
    (hasDerivAt_const u₀ (Q₀ u₁))).add ((hasDerivAt_id u₀).mul_const (Q₁ u₁))).deriv.trans
      (by ring)

/-- Partial derivative $\partial_{u_x} (\mathrm{ratJet}\, P\, B\, Q_0\, Q_1)$. -/
theorem partialUx_ratJet {P B Q₀ Q₁ : ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hP : ContDiffAt ℝ 1 P u₁) (hB : ContDiffAt ℝ 1 B u₁)
    (hQ₀ : ContDiffAt ℝ 1 Q₀ u₁) (hQ₁ : ContDiffAt ℝ 1 Q₁ u₁) (hne : u₂ + B u₁ ≠ 0) :
    partialUx (ratJet P B Q₀ Q₁) u₀ u₁ u₂ =
      (deriv P u₁ * (u₂ + B u₁) - P u₁ * deriv B u₁) / (u₂ + B u₁) ^ 2 +
        deriv Q₀ u₁ + u₀ * deriv Q₁ u₁ := by
  rw [partialUx_apply]
  simp only [ratJet_apply]
  have hdP := (hP.differentiableAt (by norm_num)).hasDerivAt
  have hdB := (hB.differentiableAt (by norm_num)).hasDerivAt
  have hdQ₀ := (hQ₀.differentiableAt (by norm_num)).hasDerivAt
  have hdQ₁ := (hQ₁.differentiableAt (by norm_num)).hasDerivAt
  refine (((hdP.div ((hasDerivAt_const u₁ u₂).add hdB) hne).add hdQ₀).add
    (hdQ₁.const_mul u₀)).deriv.trans ?_
  dsimp only [Pi.add_apply]
  ring

/-- Partial derivative $\partial_{u_{xx}} (\mathrm{ratJet}\, P\, B\, Q_0\, Q_1)$ away from
$u_2 + B(u_1) = 0$. -/
theorem partialUxx_ratJet {P B Q₀ Q₁ : ℝ → ℝ} {u₀ u₁ u₂ : ℝ} (hne : u₂ + B u₁ ≠ 0) :
    partialUxx (ratJet P B Q₀ Q₁) u₀ u₁ u₂ = -P u₁ / (u₂ + B u₁) ^ 2 := by
  rw [partialUxx_apply]
  rw [show (fun w ↦ ratJet P B Q₀ Q₁ u₀ u₁ w) =
      fun w ↦ P u₁ / (w + B u₁) + (Q₀ u₁ + u₀ * Q₁ u₁) from
      funext fun w ↦ by simp [ratJet_apply, add_assoc],
    deriv_add_const, deriv_div_at (a := fun _ ↦ P u₁) (b := fun w ↦ w + B u₁)
      contDiffAt_const (contDiffAt_id.add contDiffAt_const) hne]
  simp [neg_div]

/-- Smoothness of `affJet L N` at any jet point $p$. -/
theorem contDiffAt_affJet {n : ℕ} {L N : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ n L p.2.1) (hN : ContDiffAt ℝ n N p.2.1) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ affJet L N q.1 q.2.1 q.2.2) p := by
  simp only [affJet_apply]
  exact ((hL.comp p contDiffAt_snd.fst).mul contDiffAt_snd.snd).add (hN.comp p contDiffAt_snd.fst)

/-- Partial derivative $\partial_u (\mathrm{affJet}\, L\, N) = 0$. -/
theorem partialU_affJet (L N : ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    partialU (affJet L N) u₀ u₁ u₂ = 0 := by
  rw [partialU_apply]
  simp [affJet_apply]

/-- Partial derivative $\partial_{u_x} (\mathrm{affJet}\, L\, N) = L'(u_1) u_2 + N'(u_1)$. -/
theorem partialUx_affJet {L N : ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (hL : ContDiffAt ℝ 1 L u₁) (hN : ContDiffAt ℝ 1 N u₁) :
    partialUx (affJet L N) u₀ u₁ u₂ = deriv L u₁ * u₂ + deriv N u₁ := by
  rw [partialUx_apply]
  simp only [affJet_apply]
  exact (((hL.differentiableAt (by norm_num)).hasDerivAt.mul_const u₂).add
    (hN.differentiableAt (by norm_num)).hasDerivAt).deriv

/-- Partial derivative $\partial_{u_{xx}} (\mathrm{affJet}\, L\, N) = L(u_1)$. -/
theorem partialUxx_affJet (L N : ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    partialUxx (affJet L N) u₀ u₁ u₂ = L u₁ := by
  rw [partialUxx_apply]
  rw [show (fun w ↦ affJet L N u₀ u₁ w) = fun w ↦ L u₁ * w + N u₁ from
      funext fun w ↦ affJet_apply L N u₀ u₁ w,
    deriv_add_const, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]

/-- Existence of a $C^4$ profile $u : \mathbb{R} \to \mathbb{R}$ realizing prescribed jet values
$(u_0, u_1, u_2, u_3, u_4)$ at $x$. -/
theorem exists_jet_profile (x u₀ u₁ u₂ u₃ u₄ : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 4 u ∧ u x = u₀ ∧ deriv u x = u₁ ∧
      iteratedDeriv 2 u x = u₂ ∧ iteratedDeriv 3 u x = u₃ ∧ iteratedDeriv 4 u x = u₄ :=
  ⟨jetPoly5 x u₀ u₁ u₂ u₃ u₄ 0, contDiff_jetPoly5 x u₀ u₁ u₂ u₃ u₄ 0, by simp⟩

/-! ### First and second spatial derivatives along `ratJet` and `affJet` -/

/-- First spatial derivative of `evalSecondOrder (ratJet P B Q₀ Q₁) u` at $x$. -/
theorem deriv_evalSecondOrder_ratJet {P B Q₀ Q₁ : ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hP : ContDiffAt ℝ 1 P (deriv u x)) (hB : ContDiffAt ℝ 1 B (deriv u x))
    (hQ₀ : ContDiffAt ℝ 1 Q₀ (deriv u x)) (hQ₁ : ContDiffAt ℝ 1 Q₁ (deriv u x))
    (hu : ContDiffAt ℝ 3 u x) (hne : iteratedDeriv 2 u x + B (deriv u x) ≠ 0) :
    deriv (evalSecondOrder (ratJet P B Q₀ Q₁) u) x =
      Q₁ (deriv u x) * deriv u x +
        ((deriv P (deriv u x) * (iteratedDeriv 2 u x + B (deriv u x)) -
            P (deriv u x) * deriv B (deriv u x)) /
          (iteratedDeriv 2 u x + B (deriv u x)) ^ 2 +
          deriv Q₀ (deriv u x) + u x * deriv Q₁ (deriv u x)) * iteratedDeriv 2 u x +
        (-P (deriv u x) / (iteratedDeriv 2 u x + B (deriv u x)) ^ 2) * iteratedDeriv 3 u x := by
  rw [deriv_evalSecondOrder_at (contDiffAt_ratJet hP hB hQ₀ hQ₁ hne) hu,
    partialU_ratJet, partialUx_ratJet hP hB hQ₀ hQ₁ hne, partialUxx_ratJet hne]

/-- Second spatial derivative of `evalSecondOrder (ratJet P B Q₀ Q₁) u` at $x$. -/
theorem iteratedDeriv2_evalSecondOrder_ratJet {P B Q₀ Q₁ : ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hP : ContDiffAt ℝ 2 P (deriv u x)) (hB : ContDiffAt ℝ 2 B (deriv u x))
    (hQ₀ : ContDiffAt ℝ 2 Q₀ (deriv u x)) (hQ₁ : ContDiffAt ℝ 2 Q₁ (deriv u x))
    (hu : ContDiffAt ℝ 4 u x) (hne : iteratedDeriv 2 u x + B (deriv u x) ≠ 0) :
    iteratedDeriv 2 (evalSecondOrder (ratJet P B Q₀ Q₁) u) x =
      let u₁ := deriv u x
      let u₂ := iteratedDeriv 2 u x
      let u₃ := iteratedDeriv 3 u x
      let u₄ := iteratedDeriv 4 u x
      let D := u₂ + B u₁
      let b' := u₃ + deriv B u₁ * u₂
      let a' := deriv P u₁ * u₂
      let a'' := iteratedDeriv 2 P u₁ * u₂ ^ 2 + deriv P u₁ * u₃
      let b'' := u₄ + (iteratedDeriv 2 B u₁ * u₂ ^ 2 + deriv B u₁ * u₃)
      (a'' * D ^ 2 - P u₁ * D * b'' - 2 * a' * D * b' + 2 * P u₁ * b' ^ 2) / D ^ 3 +
        (iteratedDeriv 2 Q₀ u₁ * u₂ ^ 2 + deriv Q₀ u₁ * u₃) +
        (u₂ * Q₁ u₁ + 2 * u₁ * (deriv Q₁ u₁ * u₂) +
          u x * (iteratedDeriv 2 Q₁ u₁ * u₂ ^ 2 + deriv Q₁ u₁ * u₃)) := by
  have hu1_cd := (contDiffAt_deriv_of_succ hu).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hu2_cd := contDiffAt_iteratedDeriv2_of_add2 hu
  have hPu : ContDiffAt ℝ 2 (fun y ↦ P (deriv u y)) x := hP.comp x hu1_cd
  have hBu : ContDiffAt ℝ 2 (fun y ↦ B (deriv u y)) x := hB.comp x hu1_cd
  have hQ0u : ContDiffAt ℝ 2 (fun y ↦ Q₀ (deriv u y)) x := hQ₀.comp x hu1_cd
  have hQ1u : ContDiffAt ℝ 2 (fun y ↦ Q₁ (deriv u y)) x := hQ₁.comp x hu1_cd
  have hD_cd : ContDiffAt ℝ 2 (fun y ↦ iteratedDeriv 2 u y + B (deriv u y)) x := hu2_cd.add hBu
  have hfrac_cd : ContDiffAt ℝ 2
      (fun y ↦ P (deriv u y) / (iteratedDeriv 2 u y + B (deriv u y))) x := hPu.div hD_cd hne
  have hsum1_cd : ContDiffAt ℝ 2
      (fun y ↦ P (deriv u y) / (iteratedDeriv 2 u y + B (deriv u y)) + Q₀ (deriv u y)) x :=
    hfrac_cd.add hQ0u
  have hmul_cd : ContDiffAt ℝ 2 (fun y ↦ u y * Q₁ (deriv u y)) x :=
    (hu.of_le (by norm_num)).mul hQ1u
  obtain ⟨hd3, hd4⟩ := iteratedDeriv_u2_derivs hu
  rw [show evalSecondOrder (ratJet P B Q₀ Q₁) u =
        fun y ↦ (P (deriv u y) / (iteratedDeriv 2 u y + B (deriv u y)) + Q₀ (deriv u y)) +
          u y * Q₁ (deriv u y) from funext fun y ↦ by simp [evalSecondOrder_apply, ratJet_apply],
    iteratedDeriv2_add_at hsum1_cd hmul_cd, iteratedDeriv2_add_at hfrac_cd hQ0u,
    iteratedDeriv2_div_at hPu hD_cd hne, iteratedDeriv2_comp_u1 hQ₀ hu,
    iteratedDeriv2_mul_at (hu.of_le (by norm_num)) hQ1u,
    deriv_comp_u1 (hP.of_le (by norm_num)) (hu.of_le (by norm_num)),
    iteratedDeriv2_comp_u1 hP hu,
    deriv_add_at (hu2_cd.of_le (by norm_num)) (hBu.of_le (by norm_num)),
    iteratedDeriv2_add_at hu2_cd hBu,
    deriv_comp_u1 (hB.of_le (by norm_num)) (hu.of_le (by norm_num)),
    iteratedDeriv2_comp_u1 hB hu,
    deriv_comp_u1 (hQ₁.of_le (by norm_num)) (hu.of_le (by norm_num)),
    iteratedDeriv2_comp_u1 hQ₁ hu, hd3, hd4]

/-- First spatial derivative of `evalSecondOrder (affJet L N) u` at $x$. -/
theorem deriv_evalSecondOrder_affJet {L N : ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hL : ContDiffAt ℝ 1 L (deriv u x)) (hN : ContDiffAt ℝ 1 N (deriv u x))
    (hu : ContDiffAt ℝ 3 u x) :
    deriv (evalSecondOrder (affJet L N) u) x =
      (deriv L (deriv u x) * iteratedDeriv 2 u x + deriv N (deriv u x)) * iteratedDeriv 2 u x +
        L (deriv u x) * iteratedDeriv 3 u x := by
  rw [deriv_evalSecondOrder_at (contDiffAt_affJet hL hN) hu,
    partialU_affJet, partialUx_affJet hL hN, partialUxx_affJet]
  ring

/-- Second spatial derivative of `evalSecondOrder (affJet L N) u` at $x$. -/
theorem iteratedDeriv2_evalSecondOrder_affJet {L N : ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hL : ContDiffAt ℝ 2 L (deriv u x)) (hN : ContDiffAt ℝ 2 N (deriv u x))
    (hu : ContDiffAt ℝ 4 u x) :
    iteratedDeriv 2 (evalSecondOrder (affJet L N) u) x =
      (iteratedDeriv 2 L (deriv u x) * iteratedDeriv 2 u x ^ 2 +
          deriv L (deriv u x) * iteratedDeriv 3 u x) * iteratedDeriv 2 u x +
        2 * (deriv L (deriv u x) * iteratedDeriv 2 u x) * iteratedDeriv 3 u x +
        L (deriv u x) * iteratedDeriv 4 u x +
        (iteratedDeriv 2 N (deriv u x) * iteratedDeriv 2 u x ^ 2 +
          deriv N (deriv u x) * iteratedDeriv 3 u x) := by
  have hu1_cd := (contDiffAt_deriv_of_succ hu).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hu2_cd := contDiffAt_iteratedDeriv2_of_add2 hu
  have hLu : ContDiffAt ℝ 2 (fun y ↦ L (deriv u y)) x := hL.comp x hu1_cd
  have hNu : ContDiffAt ℝ 2 (fun y ↦ N (deriv u y)) x := hN.comp x hu1_cd
  obtain ⟨hd3, hd4⟩ := iteratedDeriv_u2_derivs hu
  rw [show evalSecondOrder (affJet L N) u =
        fun y ↦ L (deriv u y) * iteratedDeriv 2 u y + N (deriv u y) from
      funext fun y ↦ by simp [evalSecondOrder_apply, affJet_apply],
    iteratedDeriv2_add_at (hLu.mul hu2_cd) hNu, iteratedDeriv2_mul_at hLu hu2_cd,
    deriv_comp_u1 (hL.of_le (by norm_num)) (hu.of_le (by norm_num)),
    iteratedDeriv2_comp_u1 hL hu, iteratedDeriv2_comp_u1 hN hu, hd3, hd4]

/-- Spatial derivative of `partialUxx (ratJet P B Q₀ Q₁)` along a $C^3$ profile $u$. -/
theorem deriv_partialUxx_ratJet {P B Q₀ Q₁ : ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hP : ContDiffAt ℝ 1 P (deriv u x)) (hB : ContDiffAt ℝ 1 B (deriv u x))
    (hu : ContDiffAt ℝ 3 u x) (hne : iteratedDeriv 2 u x + B (deriv u x) ≠ 0) :
    deriv (fun y ↦ partialUxx (ratJet P B Q₀ Q₁) (u y) (deriv u y) (iteratedDeriv 2 u y)) x =
      (-deriv P (deriv u x) * iteratedDeriv 2 u x * (iteratedDeriv 2 u x + B (deriv u x)) +
        2 * P (deriv u x) * (iteratedDeriv 3 u x + deriv B (deriv u x) * iteratedDeriv 2 u x)) /
        (iteratedDeriv 2 u x + B (deriv u x)) ^ 3 := by
  have hu1_cd := contDiffAt_deriv_of_succ hu
  have hu2_cd := contDiffAt_iteratedDeriv2_of_add2 hu
  have hBu : ContDiffAt ℝ 1 (fun y ↦ B (deriv u y)) x := hB.comp x (hu1_cd.of_le (by norm_num))
  have hPu : ContDiffAt ℝ 1 (fun y ↦ P (deriv u y)) x := hP.comp x (hu1_cd.of_le (by norm_num))
  have hD_cd : ContDiffAt ℝ 1 (fun y ↦ iteratedDeriv 2 u y + B (deriv u y)) x := hu2_cd.add hBu
  have hev :
      (fun y ↦ partialUxx (ratJet P B Q₀ Q₁) (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
      fun y ↦ -P (deriv u y) / (iteratedDeriv 2 u y + B (deriv u y)) ^ 2 := by
    filter_upwards [hD_cd.continuousAt.eventually (isOpen_ne.mem_nhds hne)] with y hy
    exact partialUxx_ratJet hy
  have hden_d : deriv (fun y ↦ (iteratedDeriv 2 u y + B (deriv u y)) ^ 2) x =
      2 * (iteratedDeriv 2 u x + B (deriv u x)) *
        (iteratedDeriv 3 u x + deriv B (deriv u x) * iteratedDeriv 2 u x) := by
    rw [show (fun y ↦ (iteratedDeriv 2 u y + B (deriv u y)) ^ 2) =
        fun y ↦ (iteratedDeriv 2 u y + B (deriv u y)) * (iteratedDeriv 2 u y + B (deriv u y)) from
        funext fun y ↦ sq _,
      deriv_mul_at hD_cd hD_cd,
      show deriv (fun y ↦ iteratedDeriv 2 u y + B (deriv u y)) x =
        iteratedDeriv 3 u x + deriv B (deriv u x) * iteratedDeriv 2 u x by
        rw [deriv_add_at hu2_cd hBu, deriv_comp_u1 hB hu,
          (hasDerivAt_iteratedDeriv_at (k := 2) hu).deriv]]
    ring
  rw [hev.deriv_eq, deriv_div_at (a := fun y ↦ -P (deriv u y))
    (b := fun y ↦ (iteratedDeriv 2 u y + B (deriv u y)) ^ 2)
    hPu.neg (hD_cd.pow 2) (pow_ne_zero 2 hne), hden_d,
    show deriv (fun y ↦ -P (deriv u y)) x = -deriv P (deriv u x) * iteratedDeriv 2 u x by
      rw [deriv.fun_neg, deriv_comp_u1 hP hu]; ring]
  field_simp [hne]
  ring

/-- Spatial derivative of `partialUx (ratJet P B Q₀ Q₁)` along a $C^3$ profile $u$. -/
theorem deriv_partialUx_ratJet {P B Q₀ Q₁ : ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hP : ContDiffAt ℝ 2 P (deriv u x)) (hB : ContDiffAt ℝ 2 B (deriv u x))
    (hQ₀ : ContDiffAt ℝ 2 Q₀ (deriv u x)) (hQ₁ : ContDiffAt ℝ 2 Q₁ (deriv u x))
    (hu : ContDiffAt ℝ 3 u x) (hne : iteratedDeriv 2 u x + B (deriv u x) ≠ 0) :
    deriv (fun y ↦ partialUx (ratJet P B Q₀ Q₁) (u y) (deriv u y) (iteratedDeriv 2 u y)) x =
      let w := deriv u x
      let u₂ := iteratedDeriv 2 u x
      let u₃ := iteratedDeriv 3 u x
      let D := u₂ + B w
      let b' := u₃ + deriv B w * u₂
      ((iteratedDeriv 2 P w * u₂ * D + deriv P w * b' -
          (deriv P w * u₂ * deriv B w + P w * iteratedDeriv 2 B w * u₂)) * D -
        2 * (deriv P w * D - P w * deriv B w) * b') / D ^ 3 +
        iteratedDeriv 2 Q₀ w * u₂ + w * deriv Q₁ w + u x * (iteratedDeriv 2 Q₁ w * u₂) := by
  have hu1_cd := (contDiffAt_deriv_of_succ hu).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 2)
  have hu2_cd := contDiffAt_iteratedDeriv2_of_add2 hu
  have hPu : ContDiffAt ℝ 2 (fun y ↦ P (deriv u y)) x := hP.comp x hu1_cd
  have hBu : ContDiffAt ℝ 2 (fun y ↦ B (deriv u y)) x := hB.comp x hu1_cd
  have hD_cd : ContDiffAt ℝ 1 (fun y ↦ iteratedDeriv 2 u y + B (deriv u y)) x :=
    hu2_cd.add (hBu.of_le (by norm_num))
  have hev :
      (fun y ↦ partialUx (ratJet P B Q₀ Q₁) (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
      fun y ↦ (deriv P (deriv u y) * (iteratedDeriv 2 u y + B (deriv u y)) -
          P (deriv u y) * deriv B (deriv u y)) / (iteratedDeriv 2 u y + B (deriv u y)) ^ 2 +
        deriv Q₀ (deriv u y) + u y * deriv Q₁ (deriv u y) := by
    filter_upwards [hu1_cd.continuousAt.eventually (hP.eventually (by norm_num)),
      hu1_cd.continuousAt.eventually (hB.eventually (by norm_num)),
      hu1_cd.continuousAt.eventually (hQ₀.eventually (by norm_num)),
      hu1_cd.continuousAt.eventually (hQ₁.eventually (by norm_num)),
      hD_cd.continuousAt.eventually (isOpen_ne.mem_nhds hne)] with y hyP hyB hyQ0 hyQ1 hyne
    exact partialUx_ratJet (hyP.of_le (by norm_num)) (hyB.of_le (by norm_num))
      (hyQ0.of_le (by norm_num)) (hyQ1.of_le (by norm_num)) hyne
  have hP'u : ContDiffAt ℝ 1 (fun y ↦ deriv P (deriv u y)) x :=
    (contDiffAt_deriv_of_succ hP).comp x (hu1_cd.of_le (by norm_num))
  have hB'u : ContDiffAt ℝ 1 (fun y ↦ deriv B (deriv u y)) x :=
    (contDiffAt_deriv_of_succ hB).comp x (hu1_cd.of_le (by norm_num))
  have hQ0'u : ContDiffAt ℝ 1 (fun y ↦ deriv Q₀ (deriv u y)) x :=
    (contDiffAt_deriv_of_succ hQ₀).comp x (hu1_cd.of_le (by norm_num))
  have hQ1'u : ContDiffAt ℝ 1 (fun y ↦ deriv Q₁ (deriv u y)) x :=
    (contDiffAt_deriv_of_succ hQ₁).comp x (hu1_cd.of_le (by norm_num))
  have hnum_cd : ContDiffAt ℝ 1 (fun y ↦ deriv P (deriv u y) *
      (iteratedDeriv 2 u y + B (deriv u y)) - P (deriv u y) * deriv B (deriv u y)) x :=
    (hP'u.mul hD_cd).sub ((hPu.of_le (by norm_num)).mul hB'u)
  have hfrac_cd : ContDiffAt ℝ 1 (fun y ↦ (deriv P (deriv u y) *
      (iteratedDeriv 2 u y + B (deriv u y)) - P (deriv u y) * deriv B (deriv u y)) /
      (iteratedDeriv 2 u y + B (deriv u y)) ^ 2) x :=
    hnum_cd.div (hD_cd.pow 2) (pow_ne_zero 2 hne)
  have hd_num : deriv (fun y ↦ deriv P (deriv u y) * (iteratedDeriv 2 u y + B (deriv u y)) -
      P (deriv u y) * deriv B (deriv u y)) x =
      iteratedDeriv 2 P (deriv u x) * iteratedDeriv 2 u x *
          (iteratedDeriv 2 u x + B (deriv u x)) +
        deriv P (deriv u x) * (iteratedDeriv 3 u x + deriv B (deriv u x) * iteratedDeriv 2 u x) -
        (deriv P (deriv u x) * iteratedDeriv 2 u x * deriv B (deriv u x) +
          P (deriv u x) * iteratedDeriv 2 B (deriv u x) * iteratedDeriv 2 u x) := by
    have h1 := ((hP'u.mul hD_cd).differentiableAt (by norm_num)).hasDerivAt.sub
      (((hPu.of_le (by norm_num)).mul hB'u).differentiableAt (by norm_num)).hasDerivAt
    have hP'd : deriv (fun y ↦ deriv P (deriv u y)) x =
        iteratedDeriv 2 P (deriv u x) * iteratedDeriv 2 u x := by
      rw [deriv_comp_u1 (contDiffAt_deriv_of_succ hP) hu,
        show deriv (deriv P) (deriv u x) = iteratedDeriv 2 P (deriv u x) by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
    have hB'd : deriv (fun y ↦ deriv B (deriv u y)) x =
        iteratedDeriv 2 B (deriv u x) * iteratedDeriv 2 u x := by
      rw [deriv_comp_u1 (contDiffAt_deriv_of_succ hB) hu,
        show deriv (deriv B) (deriv u x) = iteratedDeriv 2 B (deriv u x) by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
    have hDd : deriv (fun y ↦ iteratedDeriv 2 u y + B (deriv u y)) x =
        iteratedDeriv 3 u x + deriv B (deriv u x) * iteratedDeriv 2 u x := by
      rw [deriv_add_at hu2_cd (hBu.of_le (by norm_num)),
        (hasDerivAt_iteratedDeriv_at (k := 2) hu).deriv, deriv_comp_u1 (hB.of_le (by norm_num)) hu]
    rw [show deriv (fun y ↦ deriv P (deriv u y) * (iteratedDeriv 2 u y + B (deriv u y)) -
          P (deriv u y) * deriv B (deriv u y)) x =
        deriv (fun y ↦ deriv P (deriv u y) * (iteratedDeriv 2 u y + B (deriv u y))) x -
        deriv (fun y ↦ P (deriv u y) * deriv B (deriv u y)) x from h1.deriv,
      deriv_mul_at hP'u hD_cd, deriv_mul_at (hPu.of_le (by norm_num)) hB'u,
      hP'd, hB'd, hDd, deriv_comp_u1 (hP.of_le (by norm_num)) hu]
    ring
  have hd_den : deriv (fun y ↦ (iteratedDeriv 2 u y + B (deriv u y)) ^ 2) x =
      2 * (iteratedDeriv 2 u x + B (deriv u x)) *
        (iteratedDeriv 3 u x + deriv B (deriv u x) * iteratedDeriv 2 u x) := by
    rw [show (fun y ↦ (iteratedDeriv 2 u y + B (deriv u y)) ^ 2) =
        fun y ↦ (iteratedDeriv 2 u y + B (deriv u y)) * (iteratedDeriv 2 u y + B (deriv u y)) from
        funext fun y ↦ sq _,
      deriv_mul_at hD_cd hD_cd,
      show deriv (fun y ↦ iteratedDeriv 2 u y + B (deriv u y)) x =
        iteratedDeriv 3 u x + deriv B (deriv u x) * iteratedDeriv 2 u x by
        rw [deriv_add_at hu2_cd (hBu.of_le (by norm_num)),
          (hasDerivAt_iteratedDeriv_at (k := 2) hu).deriv,
          deriv_comp_u1 (hB.of_le (by norm_num)) hu]]
    ring
  rw [hev.deriv_eq,
    deriv_add_at (b := fun y ↦ u y * deriv Q₁ (deriv u y))
      (hfrac_cd.add hQ0'u) ((hu.of_le (by norm_num)).mul hQ1'u),
    deriv_add_at hfrac_cd hQ0'u,
    deriv_div_at hnum_cd (hD_cd.pow 2) (pow_ne_zero 2 hne), hd_num, hd_den,
    deriv_mul_at (hu.of_le (by norm_num)) hQ1'u,
    deriv_comp_u1 (contDiffAt_deriv_of_succ hQ₀) hu,
    deriv_comp_u1 (contDiffAt_deriv_of_succ hQ₁) hu,
    show deriv (deriv Q₀) (deriv u x) = iteratedDeriv 2 Q₀ (deriv u x) by
      rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv Q₁) (deriv u x) = iteratedDeriv 2 Q₁ (deriv u x) by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
  field_simp [hne]
  ring

/-- Spatial derivative of `partialU (ratJet P B Q₀ Q₁)` along a $C^3$ profile $u$. -/
theorem deriv_partialU_ratJet {P B Q₀ Q₁ : ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hQ₁ : ContDiffAt ℝ 1 Q₁ (deriv u x)) (hu : ContDiffAt ℝ 3 u x) :
    deriv (fun y ↦ partialU (ratJet P B Q₀ Q₁) (u y) (deriv u y) (iteratedDeriv 2 u y)) x =
      deriv Q₁ (deriv u x) * iteratedDeriv 2 u x := by
  rw [show (fun y ↦ partialU (ratJet P B Q₀ Q₁) (u y) (deriv u y) (iteratedDeriv 2 u y)) =
      fun y ↦ Q₁ (deriv u y) from funext fun y ↦ partialU_ratJet P B Q₀ Q₁ _ _ _,
    deriv_comp_u1 hQ₁ hu]

end Papers.arxiv_2406_07425
