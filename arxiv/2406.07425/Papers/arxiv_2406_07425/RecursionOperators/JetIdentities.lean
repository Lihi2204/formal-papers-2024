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

public import Papers.arxiv_2406_07425.RecursionOperators.JetBasics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Symbolic Jet Identities for Rational and Affine Recursion Operators

This module establishes the symbolic commutator and residual reduction identities for the
`ratJet` / `affJet` operator families appearing in Proposition 2 of
`arXiv:2406.07425v1` under standard Lean axioms:

- `diffCommCoeff2_eq_zero_of_sqrt_rat`: structural vanishing of the $\psi_{xx}$ commutator
  coefficient whenever $G_1[u] = k_1 s(u_x)/(u_{xx} + B(u_x))$ and
  $\partial_{u_{xx}} F = s(u_x)^2/(u_{xx} + B(u_x))^2$;
- `diffComm_ratB`: exact rational expressions for `diffCommCoeff1` and `diffCommCoeff0` when
  $F = \mathrm{ratJet}\, P\, B\, Q_0\, 0$, $G_1 = \mathrm{ratJet}\, K_1\, B\, 0\, 0$, and
  $G_0 = \mathrm{ratJet}\, P_1\, B\, G_{00}\, 0$;
- `integro_rat0`: exact formulas for `diffCommCoeff1`, `integroCommCoeff0`,
  `integroSymmResidual`, and `integroCosymmResidual` in the $B = 0$ setting (Proposition 2,
  Cases 1, 3.1, and 3.2);
- `integro_ratB_affB`: exact formulas for the nonlocal component of `integroCommCoeff0`,
  `integroSymmResidual`, and `integroCosymmResidual` in the $B \ne 0$, $\Lambda = L(u_x)(u_{xx}
  + B(u_x))$ setting (Proposition 2, Case 2).

## Main declarations

- `Papers.arxiv_2406_07425.diffCommCoeff2_eq_zero_of_sqrt_rat`
- `Papers.arxiv_2406_07425.diffComm_ratB`
- `Papers.arxiv_2406_07425.integro_rat0`
- `Papers.arxiv_2406_07425.integro_ratB_affB`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`), Section 2,
  Proposition 2 (`\label{Prop-R-Diff-2}`, lines 531–717): symbolic reductions used across
  Cases 1, 2, 3.1, 3.2, and 4.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07425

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

private theorem neg_mul_derivs {L P : ℝ → ℝ} {w : ℝ}
    (hL : ContDiffAt ℝ 2 L w) (hP : ContDiffAt ℝ 2 P w) :
    ContDiffAt ℝ 2 (fun z ↦ -L z * P z) w ∧
      deriv (fun z ↦ -L z * P z) w = -deriv L w * P w - L w * deriv P w ∧
      iteratedDeriv 2 (fun z ↦ -L z * P z) w =
        -iteratedDeriv 2 L w * P w - 2 * deriv L w * deriv P w - L w * iteratedDeriv 2 P w := by
  have hL1 := hL.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hP1 := hP.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  refine ⟨hL.neg.mul hP, ?_, ?_⟩
  · rw [show (fun z ↦ -L z * P z) = fun z ↦ (-L z) * P z from rfl, deriv_mul_at hL1.neg hP1,
      deriv.fun_neg]
    ring
  · rw [show (fun z ↦ -L z * P z) = fun z ↦ (-L z) * P z from rfl,
      iteratedDeriv2_mul_at hL.neg hP, deriv.fun_neg,
      show iteratedDeriv 2 (fun z ↦ -L z) w = -iteratedDeriv 2 L w by
        rw [iteratedDeriv_succ, iteratedDeriv_one,
          show deriv (fun z ↦ -L z) = fun z ↦ -deriv L z from funext fun z ↦ deriv.fun_neg,
          deriv.fun_neg, show deriv (deriv L) w = iteratedDeriv 2 L w by
            rw [iteratedDeriv_succ, iteratedDeriv_one]]]
    ring

/-! ### Symbolic commutator and nonlocal residual identities -/

/-- Structural vanishing of `diffCommCoeff2` when $G_1[u] = k_1 s(u_x)/(u_{xx} + B(u_x))$
and $\partial_{u_{xx}} F = s(u_x)^2/(u_{xx} + B(u_x))^2$ near $x$. -/
theorem diffCommCoeff2_eq_zero_of_sqrt_rat {F G₁ G₀ : ℝ → ℝ → ℝ → ℝ}
    {s B : ℝ → ℝ} {k₁ : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hs : ContDiffAt ℝ 1 s (deriv u x)) (hB : ContDiffAt ℝ 1 B (deriv u x))
    (hu : ContDiffAt ℝ 3 u x) (hne : iteratedDeriv 2 u x + B (deriv u x) ≠ 0)
    (hG1 : ∀ y, evalSecondOrder G₁ u y = k₁ * s (deriv u y) / (iteratedDeriv 2 u y + B (deriv u y)))
    (hFuxx : ∀ᶠ y in nhds x, partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y) =
      s (deriv u y) ^ 2 / (iteratedDeriv 2 u y + B (deriv u y)) ^ 2) :
    diffCommCoeff2 F ⟨G₁, G₀⟩ u x = 0 := by
  rw [diffCommCoeff2_apply]
  by_cases hk₁ : k₁ = 0
  · have hg0 : evalSecondOrder G₁ u = fun _ ↦ 0 := funext fun y ↦ by rw [hG1 y, hk₁]; simp
    rw [hg0]
    simp
  · have hg_cd : ContDiffAt ℝ 1 (evalSecondOrder G₁ u) x := by
      rw [show evalSecondOrder G₁ u =
        evalSecondOrder (ratJet (fun w ↦ k₁ * s w) B (fun _ ↦ 0) (fun _ ↦ 0)) u from
        funext fun y ↦ by simpa [evalSecondOrder_apply, ratJet_apply] using hG1 y]
      exact contDiffAt_evalSecondOrder
        (contDiffAt_ratJet (contDiffAt_const.mul hs) hB contDiffAt_const contDiffAt_const hne) hu
    have hev : (fun y ↦ partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
        fun y ↦ (1 / k₁ ^ 2) * (evalSecondOrder G₁ u y * evalSecondOrder G₁ u y) := by
      filter_upwards [hFuxx] with y hy
      rw [hy, hG1 y]
      field_simp
    have hd_sq : deriv (fun y ↦ (1 / k₁ ^ 2) *
          (evalSecondOrder G₁ u y * evalSecondOrder G₁ u y)) x =
        (1 / k₁ ^ 2) * (2 * evalSecondOrder G₁ u x * deriv (evalSecondOrder G₁ u) x) := by
      rw [deriv_const_mul _ ((hg_cd.mul hg_cd).differentiableAt (by norm_num)),
        deriv_mul_at hg_cd hg_cd]
      ring
    rw [hev.deriv_eq, hd_sq, hFuxx.self_of_nhds, hG1 x]
    field_simp
    ring

/-- Symbolic reduction of `diffCommCoeff1` and `diffCommCoeff0` for the Möbius-rational family
$F = \mathrm{ratJet}\, P\, B\, Q_0\, 0$, $G_1 = \mathrm{ratJet}\, K_1\, B\, 0\, 0$, and
$G_0 = \mathrm{ratJet}\, P_1\, B\, G_{00}\, 0$. -/
theorem diffComm_ratB {P B Q₀ K₁ P₁ G₀₀ u : ℝ → ℝ} {x : ℝ}
    (hP : ContDiffAt ℝ 2 P (deriv u x)) (hB : ContDiffAt ℝ 2 B (deriv u x))
    (hQ₀ : ContDiffAt ℝ 2 Q₀ (deriv u x)) (hK₁ : ContDiffAt ℝ 2 K₁ (deriv u x))
    (hP₁ : ContDiffAt ℝ 2 P₁ (deriv u x)) (hG₀₀ : ContDiffAt ℝ 2 G₀₀ (deriv u x))
    (hu : ContDiffAt ℝ 4 u x) (hne : iteratedDeriv 2 u x + B (deriv u x) ≠ 0) :
    let Z : ℝ → ℝ := fun _ ↦ 0
    let F := ratJet P B Q₀ Z
    let G₁ := ratJet K₁ B Z Z
    let G₀ := ratJet P₁ B G₀₀ Z
    let w := deriv u x
    let u₂ := iteratedDeriv 2 u x
    let u₃ := iteratedDeriv 3 u x
    let D := u₂ + B w
    diffCommCoeff1 F ⟨G₁, G₀⟩ u x =
      ((-u₂ * B w * K₁ w * iteratedDeriv 2 Q₀ w - 2 * u₂ * P w * deriv G₀₀ w) * D ^ 2 +
        (-u₂ ^ 2 * P w * iteratedDeriv 2 K₁ w - u₂ * B w * K₁ w * iteratedDeriv 2 P w +
          u₂ * K₁ w * P w * iteratedDeriv 2 B w + 2 * u₂ * P w * deriv B w * deriv K₁ w -
          2 * u₂ * P w * deriv P₁ w) * D +
        2 * u₂ * (B w * K₁ w * deriv B w * deriv P w - B w * P w * deriv B w * deriv K₁ w -
          K₁ w * P w * deriv B w ^ 2 + P w * P₁ w * deriv B w) +
        u₃ * ((2 * P w * deriv K₁ w - K₁ w * deriv P w) * D +
          2 * (P w * P₁ w - K₁ w * P w * deriv B w +
            B w * K₁ w * deriv P w - B w * P w * deriv K₁ w))) / D ^ 4 ∧
    diffCommCoeff0 F ⟨G₁, G₀⟩ u x =
      ((-P w * iteratedDeriv 2 G₀₀ w + P₁ w * iteratedDeriv 2 Q₀ w) * u₂ ^ 2 * D ^ 2 +
        (P₁ w * iteratedDeriv 2 P w - P w * iteratedDeriv 2 P₁ w) * u₂ ^ 2 * D +
        2 * (P w * deriv P₁ w - P₁ w * deriv P w) * u₂ * (u₃ + deriv B w * u₂)) / D ^ 4 := by
  intro Z F G₁ G₀ w u₂ u₃ D
  have hu3 := hu.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hP1 := hP.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hB1 := hB.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hQ01 := hQ₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hK11 := hK₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hP11 := hP₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hG001 := hG₀₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hZ1 : ContDiffAt ℝ 1 Z (deriv u x) := contDiffAt_const
  have hZ2 : ContDiffAt ℝ 2 Z (deriv u x) := contDiffAt_const
  have hF1 := deriv_evalSecondOrder_ratJet hP1 hB1 hQ01 hZ1 hu3 hne
  have hF2 := iteratedDeriv2_evalSecondOrder_ratJet hP hB hQ₀ hZ2 hu hne
  have hG1_1 := deriv_evalSecondOrder_ratJet hK11 hB1 hZ1 hZ1 hu3 hne
  have hG1_2 := iteratedDeriv2_evalSecondOrder_ratJet hK₁ hB hZ2 hZ2 hu hne
  have hG0_1 := deriv_evalSecondOrder_ratJet hP11 hB1 hG001 hZ1 hu3 hne
  have hG0_2 := iteratedDeriv2_evalSecondOrder_ratJet hP₁ hB hG₀₀ hZ2 hu hne
  have hdFux := deriv_partialUx_ratJet hP hB hQ₀ hZ2 hu3 hne
  have hdFu := deriv_partialU_ratJet (P := P) (B := B) (Q₀ := Q₀) hZ1 hu3
  dsimp only at hF2 hG1_2 hG0_2 hdFux
  rw [diffCommCoeff1_apply, diffCommCoeff0_apply]
  simp only [dtAlongFlow2_apply]
  dsimp only [F, G₁, G₀]
  rw [hdFux, hdFu, hF1, hF2, hG1_1, hG1_2, hG0_1, hG0_2,
    partialU_ratJet, partialU_ratJet,
    partialUx_ratJet hP1 hB1 hQ01 hZ1 hne,
    partialUx_ratJet hK11 hB1 hZ1 hZ1 hne,
    partialUx_ratJet hP11 hB1 hG001 hZ1 hne,
    partialUxx_ratJet hne, partialUxx_ratJet hne, partialUxx_ratJet hne]
  simp only [evalSecondOrder_apply, ratJet_apply, Z, deriv_const', iteratedDeriv_const, ite_self]
  constructor <;> · dsimp only [w, u₂, u₃, D]; field_simp [hne]; ring

/-- Symbolic reduction of `diffCommCoeff1`, `integroCommCoeff0`, `integroSymmResidual`, and
`integroCosymmResidual` in the $B = 0$ setting (Proposition 2, Cases 1, 3.1, and 3.2). -/
theorem integro_rat0 {P Q₀ Q₁ K₁ G₀₀ J L u : ℝ → ℝ} {x : ℝ}
    (hP : ContDiffAt ℝ 2 P (deriv u x)) (hQ₀ : ContDiffAt ℝ 2 Q₀ (deriv u x))
    (hQ₁ : ContDiffAt ℝ 2 Q₁ (deriv u x)) (hK₁ : ContDiffAt ℝ 2 K₁ (deriv u x))
    (hG₀₀ : ContDiffAt ℝ 2 G₀₀ (deriv u x)) (hJ : ContDiffAt ℝ 2 J (deriv u x))
    (hL : ContDiffAt ℝ 2 L (deriv u x)) (hu : ContDiffAt ℝ 4 u x) (hu2 : iteratedDeriv 2 u x ≠ 0) :
    let Z : ℝ → ℝ := fun _ ↦ 0
    let F := ratJet P Z Q₀ Q₁
    let R : IntegroDiffOp :=
      ⟨ratJet K₁ Z Z Z, ratJet Z Z G₀₀ Z, fun _ u₁ _ ↦ J u₁, affJet L Z⟩
    let u₁ := deriv u x
    let u₂ := iteratedDeriv 2 u x
    let u₃ := iteratedDeriv 3 u x
    diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x =
      (u₁ * u₂ ^ 2 * K₁ u₁ * deriv Q₁ u₁ - u₁ * u₂ ^ 2 * Q₁ u₁ * deriv K₁ u₁ +
        u₂ ^ 2 * K₁ u₁ * Q₁ u₁ - 2 * u₂ ^ 2 * P u₁ * deriv G₀₀ u₁ -
        u₂ ^ 2 * P u₁ * iteratedDeriv 2 K₁ u₁ - u₃ * K₁ u₁ * deriv P u₁ +
        2 * u₃ * P u₁ * deriv K₁ u₁) / u₂ ^ 3 ∧
    integroCommCoeff0 F R u x =
      -u₁ * Q₁ u₁ * deriv G₀₀ u₁ - J u₁ * L u₁ * deriv P u₁ - 2 * J u₁ * P u₁ * deriv L u₁ -
        K₁ u₁ * deriv Q₁ u₁ - 2 * L u₁ * P u₁ * deriv J u₁ - P u₁ * iteratedDeriv 2 G₀₀ u₁ ∧
    integroSymmResidual F R u x =
      u₁ * Q₁ u₁ * deriv J u₁ - J u₁ * Q₁ u₁ + P u₁ * iteratedDeriv 2 J u₁ ∧
    integroCosymmResidual F R u x =
      u₂ * (u₁ * L u₁ * deriv Q₁ u₁ + u₁ * Q₁ u₁ * deriv L u₁ + 2 * L u₁ * Q₁ u₁ -
        L u₁ * iteratedDeriv 2 P u₁ - P u₁ * iteratedDeriv 2 L u₁ -
        2 * deriv L u₁ * deriv P u₁) := by
  intro Z F R u₁ u₂ u₃
  have hu3 := hu.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hu1_cd := (contDiffAt_deriv_of_succ hu).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hu2_cd := contDiffAt_iteratedDeriv2_of_add2 hu
  have hP1 := hP.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hQ01 := hQ₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hQ11 := hQ₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hK11 := hK₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hG001 := hG₀₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hJ1 := hJ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hL1 := hL.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hZ1 : ContDiffAt ℝ 1 Z u₁ := contDiffAt_const
  have hZ2 : ContDiffAt ℝ 2 Z u₁ := contDiffAt_const
  have hne : u₂ + Z u₁ ≠ 0 := by simpa [Z] using hu2
  have hF1 := deriv_evalSecondOrder_ratJet hP1 hZ1 hQ01 hQ11 hu3 hne
  have hF2 := iteratedDeriv2_evalSecondOrder_ratJet hP hZ2 hQ₀ hQ₁ hu hne
  have hG1_1 := deriv_evalSecondOrder_ratJet hK11 hZ1 hZ1 hZ1 hu3 hne
  have hG1_2 := iteratedDeriv2_evalSecondOrder_ratJet hK₁ hZ2 hZ2 hZ2 hu hne
  have hG0_1 := deriv_evalSecondOrder_ratJet hZ1 hZ1 hG001 hZ1 hu3 hne
  have hG0_2 := iteratedDeriv2_evalSecondOrder_ratJet hZ2 hZ2 hG₀₀ hZ2 hu hne
  have hdFux := deriv_partialUx_ratJet hP hZ2 hQ₀ hQ₁ hu3 hne
  have hdFu := deriv_partialU_ratJet (P := P) (B := Z) (Q₀ := Q₀) hQ11 hu3
  have hdFuxx := deriv_partialUxx_ratJet (Q₀ := Q₀) (Q₁ := Q₁) hP1 hZ1 hu3 hne
  dsimp only at hF2 hG1_2 hG0_2 hdFux
  have hJ1d : deriv (fun y ↦ J (deriv u y)) x = deriv J u₁ * u₂ := deriv_comp_u1 hJ1 hu3
  have hJ2d : iteratedDeriv 2 (fun y ↦ J (deriv u y)) x =
      iteratedDeriv 2 J u₁ * u₂ ^ 2 + deriv J u₁ * u₃ := iteratedDeriv2_comp_u1 hJ hu
  have hJu1 : ContDiffAt ℝ 1 (fun y ↦ J (deriv u y)) x := hJ1.comp x (hu1_cd.of_le (by norm_num))
  have hLu1 : ContDiffAt ℝ 1 (fun y ↦ L (deriv u y)) x := hL1.comp x (hu1_cd.of_le (by norm_num))
  have hIL_d : deriv (fun y ↦ J (deriv u y) * (L (deriv u y) * iteratedDeriv 2 u y)) x =
      deriv J u₁ * u₂ * (L u₁ * u₂) + J u₁ * (deriv L u₁ * u₂ * u₂ + L u₁ * u₃) := by
    have hLmu : ContDiffAt ℝ 1 (fun y ↦ L (deriv u y) * iteratedDeriv 2 u y) x :=
      hLu1.mul (hu2_cd.of_le (by norm_num))
    rw [deriv_mul_at hJu1 hLmu, hJ1d,
      show deriv (fun y ↦ L (deriv u y) * iteratedDeriv 2 u y) x =
        deriv L u₁ * u₂ * u₂ + L u₁ * u₃ by
        rw [deriv_mul_at hLu1 (hu2_cd.of_le (by norm_num)),
          deriv_comp_u1 hL1 hu3, (hasDerivAt_iteratedDeriv_at (k := 2) hu3).deriv]]
  have hLFuxx_eq : (fun y ↦ evalSecondOrder R.cosymmFactor u y *
      partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
      evalSecondOrder (ratJet (fun w ↦ -L w * P w) Z Z Z) u := by
    filter_upwards [(hu2_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousAt.eventually
      (isOpen_ne.mem_nhds hu2)] with y hy
    simp only [R, F, evalSecondOrder_apply, affJet_apply, Z, add_zero]
    rw [partialUxx_ratJet (by simpa [Z] using hy)]
    simp only [ratJet_apply, add_zero]
    field_simp [hy]
    ring
  obtain ⟨hLP_cd2, hLP_d1, hLP_d2⟩ := neg_mul_derivs hL hP
  have hLP_eval2 := iteratedDeriv2_evalSecondOrder_ratJet hLP_cd2 hZ2 hZ2 hZ2 hu hne
  dsimp only at hLP_eval2
  rw [hLP_d1, hLP_d2] at hLP_eval2
  have hLFux_eq : (fun y ↦ evalSecondOrder R.cosymmFactor u y *
      partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
      fun y ↦ L (deriv u y) * deriv P (deriv u y) +
        (L (deriv u y) * deriv Q₀ (deriv u y) + u y * (L (deriv u y) * deriv Q₁ (deriv u y))) *
          iteratedDeriv 2 u y := by
    filter_upwards [hu1_cd.continuousAt.eventually (hP.eventually (by norm_num)),
      hu1_cd.continuousAt.eventually (hQ₀.eventually (by norm_num)),
      hu1_cd.continuousAt.eventually (hQ₁.eventually (by norm_num)),
      (hu2_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousAt.eventually
        (isOpen_ne.mem_nhds hu2)] with y hyP hyQ0 hyQ1 hy2
    simp only [R, F, evalSecondOrder_apply, affJet_apply, Z, add_zero]
    rw [partialUx_ratJet (hyP.of_le (by norm_num)) contDiffAt_const
      (hyQ0.of_le (by norm_num)) (hyQ1.of_le (by norm_num)) (by simpa [Z] using hy2)]
    simp only [deriv_const', add_zero, mul_zero, sub_zero]
    field_simp [hy2]
    ring
  have hP'u : ContDiffAt ℝ 1 (fun y ↦ deriv P (deriv u y)) x :=
    (contDiffAt_deriv_of_succ hP).comp x (hu1_cd.of_le (by norm_num))
  have hQ0'u : ContDiffAt ℝ 1 (fun y ↦ deriv Q₀ (deriv u y)) x :=
    (contDiffAt_deriv_of_succ hQ₀).comp x (hu1_cd.of_le (by norm_num))
  have hQ1'u : ContDiffAt ℝ 1 (fun y ↦ deriv Q₁ (deriv u y)) x :=
    (contDiffAt_deriv_of_succ hQ₁).comp x (hu1_cd.of_le (by norm_num))
  have hLFux_d : deriv (fun y ↦ evalSecondOrder R.cosymmFactor u y *
      partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x =
      (deriv L u₁ * u₂) * deriv P u₁ + L u₁ * (iteratedDeriv 2 P u₁ * u₂) +
        (((deriv L u₁ * u₂) * deriv Q₀ u₁ + L u₁ * (iteratedDeriv 2 Q₀ u₁ * u₂)) +
          (u₁ * (L u₁ * deriv Q₁ u₁) + u x * ((deriv L u₁ * u₂) * deriv Q₁ u₁ +
            L u₁ * (iteratedDeriv 2 Q₁ u₁ * u₂)))) * u₂ +
        (L u₁ * deriv Q₀ u₁ + u x * (L u₁ * deriv Q₁ u₁)) * u₃ := by
    rw [hLFux_eq.deriv_eq,
      deriv_add_at (hLu1.mul hP'u)
        (((hLu1.mul hQ0'u).add ((hu.of_le (by norm_num)).mul (hLu1.mul hQ1'u))).mul
          (hu2_cd.of_le (by norm_num))),
      deriv_mul_at hLu1 hP'u,
      deriv_mul_at ((hLu1.mul hQ0'u).add ((hu.of_le (by norm_num)).mul (hLu1.mul hQ1'u)))
        (hu2_cd.of_le (by norm_num)),
      deriv_add_at (hLu1.mul hQ0'u) ((hu.of_le (by norm_num)).mul (hLu1.mul hQ1'u)),
      deriv_mul_at hLu1 hQ0'u,
      deriv_mul_at (hu.of_le (by norm_num)) (hLu1.mul hQ1'u),
      deriv_mul_at hLu1 hQ1'u,
      deriv_comp_u1 hL1 hu3, deriv_comp_u1 (contDiffAt_deriv_of_succ hP) hu3,
      deriv_comp_u1 (contDiffAt_deriv_of_succ hQ₀) hu3,
      deriv_comp_u1 (contDiffAt_deriv_of_succ hQ₁) hu3,
      (hasDerivAt_iteratedDeriv_at (k := 2) hu3).deriv,
      show deriv (deriv P) u₁ = iteratedDeriv 2 P u₁ by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv Q₀) u₁ = iteratedDeriv 2 Q₀ u₁ by
        rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv Q₁) u₁ = iteratedDeriv 2 Q₁ u₁ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
    dsimp only [u₁, u₂, u₃]
    ring
  have hRJ_cd : ∀ G : ℝ → ℝ → ℝ → ℝ, (∀ u₀ u₁ u₂, G u₀ u₁ u₂ = J u₁) →
      partialU G (u x) u₁ u₂ = 0 ∧ partialUx G (u x) u₁ u₂ = deriv J u₁ ∧
        partialUxx G (u x) u₁ u₂ = 0 := by
    intro G hG
    refine ⟨?_, ?_, ?_⟩
    · rw [partialU_apply]; simp [hG]
    · rw [partialUx_apply, show (fun w ↦ G (u x) w u₂) = J from funext fun w ↦ hG _ w _]
    · rw [partialUxx_apply]; simp [hG]
  obtain ⟨hJu, hJux, hJuxx⟩ := hRJ_cd R.symmFactor fun _ _ _ ↦ rfl
  have hSymmCosymm_eq :
      (fun y ↦ evalSecondOrder R.symmFactor u y * evalSecondOrder R.cosymmFactor u y) =
      fun y ↦ J (deriv u y) * (L (deriv u y) * iteratedDeriv 2 u y) :=
    funext fun y ↦ by simp [R, evalSecondOrder_apply, affJet_apply, Z]
  have hSymm_eq : evalSecondOrder R.symmFactor u = fun y ↦ J (deriv u y) :=
    funext fun y ↦ by simp [R, evalSecondOrder_apply]
  rw [diffCommCoeff1_apply, integroCommCoeff0_apply, diffCommCoeff0_apply,
    integroSymmResidual_apply, integroCosymmResidual_apply]
  simp only [dtAlongFlow2_apply, frechetDeriv2_apply]
  rw [hLFuxx_eq.iteratedDeriv_eq 2, hLFux_d, hLP_eval2, hSymmCosymm_eq, hSymm_eq]
  dsimp only [R, F]
  rw [hIL_d, hdFux, hdFu, hdFuxx, hF1, hF2, hG1_1, hG1_2, hG0_1, hG0_2, hJ1d, hJ2d,
    partialU_ratJet, partialU_ratJet, partialU_ratJet,
    partialUx_ratJet hP1 hZ1 hQ01 hQ11 hne,
    partialUx_ratJet hK11 hZ1 hZ1 hZ1 hne,
    partialUx_ratJet hZ1 hZ1 hG001 hZ1 hne,
    partialUxx_ratJet hne, partialUxx_ratJet hne, partialUxx_ratJet hne,
    partialU_affJet, partialUx_affJet hL1 hZ1, partialUxx_affJet,
    hJu, hJux, hJuxx]
  simp only [evalSecondOrder_apply, affJet_apply, ratJet_apply, Z, deriv_const',
    iteratedDeriv_const, ite_self]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · dsimp only [u₁, u₂, u₃]; field_simp [hu2]; ring

/-- Symbolic reduction of the nonlocal local-coefficient shift, symmetry residual, and
cosymmetry residual in the $B \ne 0$, $\Lambda = L(u_x)(u_{xx} + B(u_x))$ setting (Proposition 2,
Case 2). -/
theorem integro_ratB_affB {P B Q₀ J L u : ℝ → ℝ} {x : ℝ}
    (hP : ContDiffAt ℝ 2 P (deriv u x)) (hB : ContDiffAt ℝ 2 B (deriv u x))
    (hQ₀ : ContDiffAt ℝ 2 Q₀ (deriv u x)) (hJ : ContDiffAt ℝ 2 J (deriv u x))
    (hL : ContDiffAt ℝ 2 L (deriv u x)) (hu : ContDiffAt ℝ 4 u x)
    (hne : iteratedDeriv 2 u x + B (deriv u x) ≠ 0) :
    let Z : ℝ → ℝ := fun _ ↦ 0
    let F := ratJet P B Q₀ Z
    let N := fun w ↦ L w * B w
    let I : ℝ → ℝ → ℝ → ℝ := fun _ u₁ _ ↦ J u₁
    let Lam := affJet L N
    let u₁ := deriv u x
    let u₂ := iteratedDeriv 2 u x
    let u₃ := iteratedDeriv 3 u x
    let D := u₂ + B u₁
    2 * partialUxx F (u x) u₁ u₂ *
        deriv (fun y ↦ evalSecondOrder I u y * evalSecondOrder Lam u y) x +
      evalSecondOrder I u x * evalSecondOrder Lam u x *
        deriv (fun y ↦ partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x =
      -u₂ * (J u₁ * L u₁ * deriv P u₁ + 2 * J u₁ * P u₁ * deriv L u₁ +
        2 * L u₁ * P u₁ * deriv J u₁) / D ∧
    dtAlongFlow2 F I u x - frechetDeriv2 F u (evalSecondOrder I u) x =
      u₂ ^ 2 * P u₁ * iteratedDeriv 2 J u₁ / D ^ 2 ∧
    dtAlongFlow2 F Lam u x +
      iteratedDeriv 2 (fun y ↦ evalSecondOrder Lam u y *
        partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x -
      deriv (fun y ↦ evalSecondOrder Lam u y *
        partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x +
      evalSecondOrder Lam u x * partialU F (u x) u₁ u₂ =
      -(u₂ ^ 3 * (B u₁ * L u₁ * iteratedDeriv 2 Q₀ u₁ + L u₁ * iteratedDeriv 2 P u₁ +
          P u₁ * iteratedDeriv 2 L u₁ + 2 * deriv L u₁ * deriv P u₁) +
        u₂ ^ 2 * (2 * B u₁ ^ 2 * L u₁ * iteratedDeriv 2 Q₀ u₁ +
          2 * B u₁ * L u₁ * iteratedDeriv 2 P u₁ + B u₁ * P u₁ * iteratedDeriv 2 L u₁ +
          2 * B u₁ * deriv L u₁ * deriv P u₁ - L u₁ * P u₁ * iteratedDeriv 2 B u₁ -
          2 * L u₁ * deriv B u₁ * deriv P u₁ - 2 * P u₁ * deriv B u₁ * deriv L u₁) +
        u₂ * (B u₁ ^ 3 * L u₁ * iteratedDeriv 2 Q₀ u₁ +
          B u₁ ^ 2 * L u₁ * iteratedDeriv 2 P u₁ - B u₁ * L u₁ * P u₁ * iteratedDeriv 2 B u₁ -
          2 * B u₁ * L u₁ * deriv B u₁ * deriv P u₁ + 2 * L u₁ * P u₁ * deriv B u₁ ^ 2) +
        u₃ * (2 * B u₁ * P u₁ * deriv L u₁ + 2 * L u₁ * P u₁ * deriv B u₁)) / D ^ 2 := by
  intro Z F N I Lam u₁ u₂ u₃ D
  have hu3 := hu.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hu1_cd := (contDiffAt_deriv_of_succ hu).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hu2_cd := contDiffAt_iteratedDeriv2_of_add2 hu
  have hP1 := hP.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hB1 := hB.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hQ01 := hQ₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hJ1 := hJ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hL1 := hL.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hN : ContDiffAt ℝ 2 N u₁ := hL.mul hB
  have hN1 := hN.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hZ1 : ContDiffAt ℝ 1 Z u₁ := contDiffAt_const
  have hZ2 : ContDiffAt ℝ 2 Z u₁ := contDiffAt_const
  have hBu : ContDiffAt ℝ 2 (fun y ↦ B (deriv u y)) x := hB.comp x hu1_cd
  have hF1 := deriv_evalSecondOrder_ratJet hP1 hB1 hQ01 hZ1 hu3 hne
  have hF2 := iteratedDeriv2_evalSecondOrder_ratJet hP hB hQ₀ hZ2 hu hne
  have hdFuxx := deriv_partialUxx_ratJet (Q₀ := Q₀) (Q₁ := Z) hP1 hB1 hu3 hne
  dsimp only at hF2
  have hIu_eq : evalSecondOrder I u = fun y ↦ J (deriv u y) :=
    funext fun y ↦ by simp [evalSecondOrder_apply, I]
  have hIu_cd : ContDiffAt ℝ 1 (evalSecondOrder I u) x := by
    rw [hIu_eq]
    have hJu : ContDiffAt ℝ 1 (fun y ↦ J (deriv u y)) x := hJ1.comp x (hu1_cd.of_le (by norm_num))
    exact hJu
  have hLamu_cd : ContDiffAt ℝ 1 (evalSecondOrder Lam u) x :=
    contDiffAt_evalSecondOrder (contDiffAt_affJet hL1 hN1) hu3
  have hIL_d := deriv_mul_at hIu_cd hLamu_cd
  have hJ1d : deriv (evalSecondOrder I u) x = deriv J u₁ * u₂ := by
    rw [hIu_eq]; exact deriv_comp_u1 hJ1 hu3
  have hJ2d : iteratedDeriv 2 (evalSecondOrder I u) x =
      iteratedDeriv 2 J u₁ * u₂ ^ 2 + deriv J u₁ * u₃ := by
    rw [hIu_eq]; exact iteratedDeriv2_comp_u1 hJ hu
  have hLam1d := deriv_evalSecondOrder_affJet hL1 hN1 hu3
  have hNd : deriv N u₁ = deriv L u₁ * B u₁ + L u₁ * deriv B u₁ := by
    rw [show N = fun w ↦ L w * B w from rfl, deriv_mul_at hL1 hB1]
  have hLFuxx_eq : (fun y ↦ evalSecondOrder Lam u y *
      partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
      evalSecondOrder (ratJet (fun w ↦ -L w * P w) B Z Z) u := by
    filter_upwards [(hu2_cd.add hBu).continuousAt.eventually (isOpen_ne.mem_nhds hne)] with y hy
    simp only [Lam, F, evalSecondOrder_apply, affJet_apply, N]
    rw [partialUxx_ratJet hy]
    simp only [ratJet_apply]
    field_simp [hy]
    ring
  obtain ⟨hLP_cd2, hLP_d1, hLP_d2⟩ := neg_mul_derivs hL hP
  have hLP_eval2 := iteratedDeriv2_evalSecondOrder_ratJet hLP_cd2 hB hZ2 hZ2 hu hne
  dsimp only at hLP_eval2
  rw [hLP_d1, hLP_d2] at hLP_eval2
  have hLFux_eq : (fun y ↦ evalSecondOrder Lam u y *
      partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
      fun y ↦ evalSecondOrder (affJet (fun w ↦ L w * deriv Q₀ w)
        (fun w ↦ L w * deriv P w + L w * B w * deriv Q₀ w)) u y +
        evalSecondOrder (ratJet (fun w ↦ -L w * P w * deriv B w) B Z Z) u y := by
    filter_upwards [hu1_cd.continuousAt.eventually (hP.eventually (by norm_num)),
      hu1_cd.continuousAt.eventually (hB.eventually (by norm_num)),
      hu1_cd.continuousAt.eventually (hQ₀.eventually (by norm_num)),
      (hu2_cd.add hBu).continuousAt.eventually (isOpen_ne.mem_nhds hne)]
      with y hyP hyB hyQ0 hyne
    simp only [Lam, F, evalSecondOrder_apply, affJet_apply, ratJet_apply, N]
    rw [partialUx_ratJet (hyP.of_le (by norm_num)) (hyB.of_le (by norm_num))
      (hyQ0.of_le (by norm_num)) contDiffAt_const hyne]
    simp only [Z, deriv_const', mul_zero, add_zero]
    field_simp [hyne]
    ring
  have hLQ0'_cd1 : ContDiffAt ℝ 1 (fun w ↦ L w * deriv Q₀ w) u₁ :=
    hL1.mul (contDiffAt_deriv_of_succ hQ₀)
  have hLP'B_cd1 : ContDiffAt ℝ 1 (fun w ↦ L w * deriv P w + L w * B w * deriv Q₀ w) u₁ :=
    (hL1.mul (contDiffAt_deriv_of_succ hP)).add ((hL1.mul hB1).mul (contDiffAt_deriv_of_succ hQ₀))
  have hLPB'_cd1 : ContDiffAt ℝ 1 (fun w ↦ -L w * P w * deriv B w) u₁ :=
    (hL1.neg.mul hP1).mul (contDiffAt_deriv_of_succ hB)
  have hA1_cd1 : ContDiffAt ℝ 1 (evalSecondOrder (affJet (fun w ↦ L w * deriv Q₀ w)
      (fun w ↦ L w * deriv P w + L w * B w * deriv Q₀ w)) u) x :=
    contDiffAt_evalSecondOrder (contDiffAt_affJet hLQ0'_cd1 hLP'B_cd1) hu3
  have hR1_cd1 : ContDiffAt ℝ 1
      (evalSecondOrder (ratJet (fun w ↦ -L w * P w * deriv B w) B Z Z) u) x :=
    contDiffAt_evalSecondOrder (contDiffAt_ratJet hLPB'_cd1 hB1 hZ1 hZ1 hne) hu3
  have hLFux_d : deriv (fun y ↦ evalSecondOrder Lam u y *
      partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x =
      deriv (evalSecondOrder (affJet (fun w ↦ L w * deriv Q₀ w)
        (fun w ↦ L w * deriv P w + L w * B w * deriv Q₀ w)) u) x +
      deriv (evalSecondOrder (ratJet (fun w ↦ -L w * P w * deriv B w) B Z Z) u) x := by
    rw [hLFux_eq.deriv_eq, deriv_add_at hA1_cd1 hR1_cd1]
  have hA1_d := deriv_evalSecondOrder_affJet hLQ0'_cd1 hLP'B_cd1 hu3
  have hR1_d := deriv_evalSecondOrder_ratJet hLPB'_cd1 hB1 hZ1 hZ1 hu3 hne
  have hd_LQ0' : deriv (fun w ↦ L w * deriv Q₀ w) u₁ =
      deriv L u₁ * deriv Q₀ u₁ + L u₁ * iteratedDeriv 2 Q₀ u₁ := by
    rw [deriv_mul_at hL1 (contDiffAt_deriv_of_succ hQ₀), iteratedDeriv_succ, iteratedDeriv_one]
  have hd_LP'B : deriv (fun w ↦ L w * deriv P w + L w * B w * deriv Q₀ w) u₁ =
      deriv L u₁ * deriv P u₁ + L u₁ * iteratedDeriv 2 P u₁ +
      ((deriv L u₁ * B u₁ + L u₁ * deriv B u₁) * deriv Q₀ u₁ +
        L u₁ * B u₁ * iteratedDeriv 2 Q₀ u₁) := by
    rw [deriv_add_at (a := fun w ↦ L w * deriv P w)
        (b := fun w ↦ L w * B w * deriv Q₀ w)
        (hL1.mul (contDiffAt_deriv_of_succ hP))
        ((hL1.mul hB1).mul (contDiffAt_deriv_of_succ hQ₀)),
      deriv_mul_at hL1 (contDiffAt_deriv_of_succ hP),
      deriv_mul_at (hL1.mul hB1) (contDiffAt_deriv_of_succ hQ₀),
      deriv_mul_at hL1 hB1,
      show deriv (deriv P) u₁ = iteratedDeriv 2 P u₁ by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv Q₀) u₁ = iteratedDeriv 2 Q₀ u₁ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have hd_LPB' : deriv (fun w ↦ -L w * P w * deriv B w) u₁ =
      (-deriv L u₁ * P u₁ - L u₁ * deriv P u₁) * deriv B u₁ +
        (-L u₁ * P u₁) * iteratedDeriv 2 B u₁ := by
    rw [deriv_mul_at (hL1.neg.mul hP1) (contDiffAt_deriv_of_succ hB),
      show (fun w ↦ -L w * P w) = fun w ↦ (-L w) * P w from rfl, deriv_mul_at hL1.neg hP1,
      deriv.fun_neg,
      show deriv (deriv B) u₁ = iteratedDeriv 2 B u₁ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    ring
  rw [hd_LQ0', hd_LP'B] at hA1_d
  rw [hd_LPB'] at hR1_d
  have hIu_partials : partialU I (u x) u₁ u₂ = 0 ∧ partialUx I (u x) u₁ u₂ = deriv J u₁ ∧
      partialUxx I (u x) u₁ u₂ = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [partialU_apply]; simp [I]
    · rw [partialUx_apply]
    · rw [partialUxx_apply]; simp [I]
  rw [hLFuxx_eq.iteratedDeriv_eq 2, hLFux_d, hA1_d, hR1_d, hLP_eval2, hIL_d]
  simp only [dtAlongFlow2_apply, frechetDeriv2_apply, evalSecondOrder_apply]
  rw [partialU_ratJet, partialUx_ratJet hP1 hB1 hQ01 hZ1 hne, partialUxx_ratJet hne,
    partialU_affJet, partialUx_affJet hL1 hN1, partialUxx_affJet,
    hIu_partials.1, hIu_partials.2.1, hIu_partials.2.2,
    hF1, hF2, hdFuxx, hJ1d, hJ2d, hLam1d, hNd]
  simp only [F, Lam, N, ratJet_apply, affJet_apply, Z, deriv_const', iteratedDeriv_const,
    ite_self]
  refine ⟨?_, ?_, ?_⟩ <;> · dsimp only [u₁, u₂, u₃, D]; field_simp [hne]; ring

end Papers.arxiv_2406_07425
