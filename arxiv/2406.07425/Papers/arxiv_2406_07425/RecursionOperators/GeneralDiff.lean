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

public import Papers.arxiv_2406_07425.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# General Differential Recursion Operators and Symmetry Mapping

This module establishes the jet commutator expansion, coefficient characterization, and
symmetry-mapping theorem for first-order differential recursion operators
$R[u] = G_1(u, u_x, u_{xx}) D_x + G_0(u, u_x, u_{xx})$ in `arXiv:2406.07425v1` under standard Lean
axioms:

- the three jet commutator coefficients `diffCommCoeff2`, `diffCommCoeff1`, and `diffCommCoeff0`
  in $[F_*[u], R[u]](\psi) - (\left. D_t R \right|_{E=0}[u])(\psi)$;
- shared smoothness and chain-rule calculus lemmas for `evalSecondOrder`, `partialU`, `partialUx`,
  and `partialUxx`;
- the exact local expansion `diffRecursion_commutator_eq` and the necessary-and-sufficient
  characterization `isDiffRecursionOpOn_iff_coeffs`;
- the symmetry-mapping theorem `IsDiffRecursionOpOn.maps_linearized_sol` showing that if $R$ is a
  differential recursion operator and $\psi$ solves $L_E[u](\psi) = 0$ near $(t, x)$, then
  $L_E[u](R[u]\psi)(t, x) = 0$.

## Main declarations

- `Papers.arxiv_2406_07425.diffCommCoeff2`, `Papers.arxiv_2406_07425.diffCommCoeff1`,
  `Papers.arxiv_2406_07425.diffCommCoeff0`
- `Papers.arxiv_2406_07425.contDiffAt_evalSecondOrder`,
  `Papers.arxiv_2406_07425.contDiffAt_partialU`,
  `Papers.arxiv_2406_07425.contDiffAt_partialUx`,
  `Papers.arxiv_2406_07425.contDiffAt_partialUxx`,
  `Papers.arxiv_2406_07425.deriv_evalSecondOrder_at`
- `Papers.arxiv_2406_07425.diffRecursion_commutator_eq`,
  `Papers.arxiv_2406_07425.isDiffRecursionOpOn_iff_coeffs`,
  `Papers.arxiv_2406_07425.IsDiffRecursionOpOn.maps_linearized_sol`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`), Section 2, lines 509–525: commutator condition $[L_E, R[u]]
  = \left. D_t R \right|_{E=0}$
  expanded as `diffCommCoeff2`, `diffCommCoeff1`, `diffCommCoeff0`,
  `isDiffRecursionOpOn_iff_coeffs`, and `IsDiffRecursionOpOn.maps_linearized_sol`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07425

open Set

/-! ### Differential recursion operator commutator coefficients -/

/-- Coefficient of $\psi_{xx}$ in
$[F_*[u], R[u]](\psi) - (\left. D_t R \right|_{E=0}[u])(\psi)$
for $R[u] = G_1[u] D_x + G_0[u]$. -/
noncomputable def diffCommCoeff2 (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder R.g1 u) x -
    evalSecondOrder R.g1 u x *
      deriv (fun y ↦ partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x

theorem diffCommCoeff2_def (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp) (u : ℝ → ℝ) :
    diffCommCoeff2 F R u = fun x ↦
      2 * partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
          deriv (evalSecondOrder R.g1 u) x -
        evalSecondOrder R.g1 u x *
          deriv (fun y ↦ partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x := by
  rfl

@[simp, grind =]
theorem diffCommCoeff2_apply (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp) (u : ℝ → ℝ) (x : ℝ) :
    diffCommCoeff2 F R u x =
      2 * partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder R.g1 u) x -
        evalSecondOrder R.g1 u x *
          deriv (fun y ↦ partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x := by
  rfl

/-- Coefficient of $\psi_x$ in
$[F_*[u], R[u]](\psi) - (\left. D_t R \right|_{E=0}[u])(\psi)$
for $R[u] = G_1[u] D_x + G_0[u]$. -/
noncomputable def diffCommCoeff1 (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  partialUx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder R.g1 u) x +
    partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
      iteratedDeriv 2 (evalSecondOrder R.g1 u) x +
    2 * partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder R.g0 u) x -
    evalSecondOrder R.g1 u x *
      deriv (fun y ↦ partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x -
    dtAlongFlow2 F R.g1 u x

theorem diffCommCoeff1_def (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp) (u : ℝ → ℝ) :
    diffCommCoeff1 F R u = fun x ↦
      partialUx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder R.g1 u) x +
        partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
          iteratedDeriv 2 (evalSecondOrder R.g1 u) x +
        2 * partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
          deriv (evalSecondOrder R.g0 u) x -
        evalSecondOrder R.g1 u x *
          deriv (fun y ↦ partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x -
        dtAlongFlow2 F R.g1 u x := by
  rfl

@[simp, grind =]
theorem diffCommCoeff1_apply (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp) (u : ℝ → ℝ) (x : ℝ) :
    diffCommCoeff1 F R u x =
      partialUx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder R.g1 u) x +
        partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
          iteratedDeriv 2 (evalSecondOrder R.g1 u) x +
        2 * partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
          deriv (evalSecondOrder R.g0 u) x -
        evalSecondOrder R.g1 u x *
          deriv (fun y ↦ partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x -
        dtAlongFlow2 F R.g1 u x := by
  rfl

/-- Coefficient of $\psi$ in
$[F_*[u], R[u]](\psi) - (\left. D_t R \right|_{E=0}[u])(\psi)$
for $R[u] = G_1[u] D_x + G_0[u]$. -/
noncomputable def diffCommCoeff0 (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  partialUx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder R.g0 u) x +
    partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
      iteratedDeriv 2 (evalSecondOrder R.g0 u) x -
    evalSecondOrder R.g1 u x *
      deriv (fun y ↦ partialU F (u y) (deriv u y) (iteratedDeriv 2 u y)) x -
    dtAlongFlow2 F R.g0 u x

theorem diffCommCoeff0_def (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp) (u : ℝ → ℝ) :
    diffCommCoeff0 F R u = fun x ↦
      partialUx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder R.g0 u) x +
        partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
          iteratedDeriv 2 (evalSecondOrder R.g0 u) x -
        evalSecondOrder R.g1 u x *
          deriv (fun y ↦ partialU F (u y) (deriv u y) (iteratedDeriv 2 u y)) x -
        dtAlongFlow2 F R.g0 u x := by
  rfl

@[simp, grind =]
theorem diffCommCoeff0_apply (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp) (u : ℝ → ℝ) (x : ℝ) :
    diffCommCoeff0 F R u x =
      partialUx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder R.g0 u) x +
        partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
          iteratedDeriv 2 (evalSecondOrder R.g0 u) x -
        evalSecondOrder R.g1 u x *
          deriv (fun y ↦ partialU F (u y) (deriv u y) (iteratedDeriv 2 u y)) x -
        dtAlongFlow2 F R.g0 u x := by
  rfl

/-! ### Private one-dimensional and multivariable calculus helpers -/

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

private theorem contDiffAt_partialCurve {n : ℕ} {g : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hg : ContDiffAt ℝ (n + 1) g p) (v : ℝ × ℝ × ℝ) (γ : ℝ × ℝ × ℝ → ℝ → ℝ × ℝ × ℝ)
    (t₀ : ℝ × ℝ × ℝ → ℝ) (hγ0 : ∀ q, γ q (t₀ q) = q) (hγd : ∀ q, HasDerivAt (γ q) v (t₀ q)) :
    ContDiffAt ℝ n (fun q ↦ deriv (fun w ↦ g (γ q w)) (t₀ q)) p := by
  have hev : (fun q ↦ deriv (fun w ↦ g (γ q w)) (t₀ q)) =ᶠ[nhds p] fun q ↦ fderiv ℝ g q v := by
    filter_upwards [hg.eventually (by simp)] with q hq
    exact (HasFDerivAt.comp_hasDerivAt (t₀ q)
      ((hγ0 q).symm ▸ (hq.differentiableAt (by simp)).hasFDerivAt) (hγd q)).deriv
  exact ((hg.fderiv_right (by exact_mod_cast le_rfl)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

/-! ### Smoothness and chain-rule API for `evalSecondOrder` and partial derivatives -/

/-- If $G$ is $C^n$ at $(u(x), u'(x), u''(x))$ and $u$ is $C^{n+2}$ at $x$, then
`evalSecondOrder G u` is $C^n$ at $x$. -/
theorem contDiffAt_evalSecondOrder {n : ℕ} {G : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hG : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
      (u x, deriv u x, iteratedDeriv 2 u x)) (hu : ContDiffAt ℝ (n + 2) u x) :
    ContDiffAt ℝ n (evalSecondOrder G u) x := by
  rw [evalSecondOrder_def]
  exact hG.comp x ((hu.of_le (by exact_mod_cast Nat.le_add_right n 2)).prodMk
    (((contDiffAt_deriv_of_succ hu).of_le (by exact_mod_cast Nat.le_succ n)).prodMk
      (contDiffAt_iteratedDeriv2_of_add2 hu)))

/-- If $F$ is $C^{n+1}$ at $p$, then `partialU F` is $C^n$ at $p$. -/
theorem contDiffAt_partialU {n : ℕ} {F : ℝ → ℝ → ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ (n + 1) (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ partialU F q.1 q.2.1 q.2.2) p := by
  simpa [partialU_apply] using contDiffAt_partialCurve hF (1, 0, 0) (fun q w ↦ (w, q.2.1, q.2.2))
    (fun q ↦ q.1) (fun _ ↦ rfl) fun q ↦
      (hasDerivAt_id q.1).prodMk ((hasDerivAt_const q.1 q.2.1).prodMk (hasDerivAt_const q.1 q.2.2))

/-- If $F$ is $C^{n+1}$ at $p$, then `partialUx F` is $C^n$ at $p$. -/
theorem contDiffAt_partialUx {n : ℕ} {F : ℝ → ℝ → ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ (n + 1) (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ partialUx F q.1 q.2.1 q.2.2) p := by
  simpa [partialUx_apply] using contDiffAt_partialCurve hF (0, 1, 0) (fun q w ↦ (q.1, w, q.2.2))
    (fun q ↦ q.2.1) (fun _ ↦ rfl) fun q ↦
      (hasDerivAt_const q.2.1 q.1).prodMk
        ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2))

/-- If $F$ is $C^{n+1}$ at $p$, then `partialUxx F` is $C^n$ at $p$. -/
theorem contDiffAt_partialUxx {n : ℕ} {F : ℝ → ℝ → ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ (n + 1) (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ partialUxx F q.1 q.2.1 q.2.2) p := by
  simpa [partialUxx_apply] using contDiffAt_partialCurve hF (0, 0, 1) (fun q w ↦ (q.1, q.2.1, w))
    (fun q ↦ q.2.2) (fun _ ↦ rfl) fun q ↦
      (hasDerivAt_const q.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))

/-- Chain rule for `deriv (evalSecondOrder G u) x` when $G$ is $C^1$ at $(u(x), u'(x), u''(x))$
and $u$ is $C^3$ at $x$. -/
theorem deriv_evalSecondOrder_at {G : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hG : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
      (u x, deriv u x, iteratedDeriv 2 u x)) (hu : ContDiffAt ℝ 3 u x) :
    deriv (evalSecondOrder G u) x =
      partialU G (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv u x +
        partialUx G (u x) (deriv u x) (iteratedDeriv 2 u x) * iteratedDeriv 2 u x +
        partialUxx G (u x) (deriv u x) (iteratedDeriv 2 u x) * iteratedDeriv 3 u x := by
  have hu0 : HasDerivAt u (deriv u x) x := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_at (k := 0) (hu.of_le (by norm_num) : ContDiffAt ℝ ((0 : ℕ) + 1) u x)
  have hu1 : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_at (k := 1) (hu.of_le (by norm_num) : ContDiffAt ℝ ((1 : ℕ) + 1) u x)
  simpa [evalSecondOrder_def, partialU_apply, partialUx_apply, partialUxx_apply] using
    (hasDerivAt_comp3 (hG.differentiableAt (by norm_num)) hu0 hu1
      (hasDerivAt_iteratedDeriv_at (k := 2) hu)).deriv

/-! ### Commutator expansion, characterization, and symmetry mapping -/

/-- Exact local expansion of
$[F_*[u], R[u]](\psi)(x) - (\left. D_t R \right|_{E=0}[u])(\psi)(x)$
in terms of $\psi''(x)$, $\psi'(x)$, and $\psi(x)$. -/
theorem diffRecursion_commutator_eq (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp)
    {u ψ : ℝ → ℝ} (hu : ContDiff ℝ 4 u) (hψ : ContDiff ℝ 3 ψ) {x : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (u x, deriv u x, iteratedDeriv 2 u x))
    (hg1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ R.g1 p.1 p.2.1 p.2.2)
      (u x, deriv u x, iteratedDeriv 2 u x))
    (hg0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ R.g0 p.1 p.2.1 p.2.2)
      (u x, deriv u x, iteratedDeriv 2 u x)) :
    frechetDeriv2 F u (R.apply u ψ) x - R.apply u (frechetDeriv2 F u ψ) x -
        R.dtApply F u ψ x =
      diffCommCoeff2 F R u x * iteratedDeriv 2 ψ x +
        diffCommCoeff1 F R u x * deriv ψ x + diffCommCoeff0 F R u x * ψ x := by
  have hu4 := hu.contDiffAt (x := x)
  have hψ3 := hψ.contDiffAt (x := x)
  have hG1 := contDiffAt_evalSecondOrder hg1 hu4
  have hG0 := contDiffAt_evalSecondOrder hg0 hu4
  have hu3 := hu4.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hFu := contDiffAt_evalSecondOrder (contDiffAt_partialU hF) hu3
  have hFux := contDiffAt_evalSecondOrder (contDiffAt_partialUx hF) hu3
  have hFuxx := contDiffAt_evalSecondOrder (contDiffAt_partialUxx hF) hu3
  have hψ0 := hψ3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hψ1 := contDiffAt_deriv_of_succ hψ3
  have hψ2 := (contDiffAt_iteratedDeriv2_of_add2 hψ3).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hd2_ψ : deriv (deriv ψ) x = iteratedDeriv 2 ψ x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hR_d1 : deriv (R.apply u ψ) x =
      deriv (evalSecondOrder R.g1 u) x * deriv ψ x +
        evalSecondOrder R.g1 u x * iteratedDeriv 2 ψ x +
        deriv (evalSecondOrder R.g0 u) x * ψ x + evalSecondOrder R.g0 u x * deriv ψ x := by
    rw [FirstOrderDiffOp.apply_def,
      deriv_add_at ((hG1.of_le (by norm_num)).mul (hψ1.of_le (by norm_num)))
        ((hG0.of_le (by norm_num)).mul (hψ0.of_le (by norm_num))),
      deriv_mul_at (hG1.of_le (by norm_num)) (hψ1.of_le (by norm_num)),
      deriv_mul_at (hG0.of_le (by norm_num)) (hψ0.of_le (by norm_num)), hd2_ψ]
    ring
  have hR_d2 : iteratedDeriv 2 (R.apply u ψ) x =
      iteratedDeriv 2 (evalSecondOrder R.g1 u) x * deriv ψ x +
        2 * deriv (evalSecondOrder R.g1 u) x * iteratedDeriv 2 ψ x +
        evalSecondOrder R.g1 u x * iteratedDeriv 3 ψ x +
        iteratedDeriv 2 (evalSecondOrder R.g0 u) x * ψ x +
        2 * deriv (evalSecondOrder R.g0 u) x * deriv ψ x +
        evalSecondOrder R.g0 u x * iteratedDeriv 2 ψ x := by
    rw [FirstOrderDiffOp.apply_def, iteratedDeriv2_add_at (hG1.mul hψ1) (hG0.mul hψ0),
      iteratedDeriv2_mul_at hG1 hψ1, iteratedDeriv2_mul_at hG0 hψ0, hd2_ψ,
      show iteratedDeriv 2 (deriv ψ) x = iteratedDeriv 3 ψ x by rw [← iteratedDeriv_succ']]
    ring
  have hFlin_d1 : deriv (frechetDeriv2 F u ψ) x =
      deriv (evalSecondOrder (partialU F) u) x * ψ x +
        evalSecondOrder (partialU F) u x * deriv ψ x +
        deriv (evalSecondOrder (partialUx F) u) x * deriv ψ x +
        evalSecondOrder (partialUx F) u x * iteratedDeriv 2 ψ x +
        deriv (evalSecondOrder (partialUxx F) u) x * iteratedDeriv 2 ψ x +
        evalSecondOrder (partialUxx F) u x * iteratedDeriv 3 ψ x := by
    rw [show frechetDeriv2 F u ψ = fun y ↦ (evalSecondOrder (partialU F) u y * ψ y +
          evalSecondOrder (partialUx F) u y * deriv ψ y) +
          evalSecondOrder (partialUxx F) u y * iteratedDeriv 2 ψ y from
        funext fun y ↦ by simp [frechetDeriv2_apply, evalSecondOrder_apply],
      deriv_add_at ((hFu.mul (hψ0.of_le (by norm_num))).add (hFux.mul (hψ1.of_le (by norm_num))))
        (hFuxx.mul hψ2),
      deriv_add_at (hFu.mul (hψ0.of_le (by norm_num))) (hFux.mul (hψ1.of_le (by norm_num))),
      deriv_mul_at hFu (hψ0.of_le (by norm_num)), deriv_mul_at hFux (hψ1.of_le (by norm_num)),
      deriv_mul_at hFuxx hψ2, hd2_ψ,
      show deriv (iteratedDeriv 2 ψ) x = iteratedDeriv 3 ψ x by rw [← iteratedDeriv_succ]]
    ring
  simp only [frechetDeriv2_apply, FirstOrderDiffOp.apply_eval, FirstOrderDiffOp.dtApply_eval,
    diffCommCoeff2_apply, diffCommCoeff1_apply, diffCommCoeff0_apply]
  rw [hR_d1, hR_d2, hFlin_d1,
    show (fun y ↦ partialU F (u y) (deriv u y) (iteratedDeriv 2 u y)) =
      evalSecondOrder (partialU F) u from funext fun y ↦ (evalSecondOrder_apply _ u y).symm,
    show (fun y ↦ partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =
      evalSecondOrder (partialUx F) u from funext fun y ↦ (evalSecondOrder_apply _ u y).symm,
    show (fun y ↦ partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =
      evalSecondOrder (partialUxx F) u from funext fun y ↦ (evalSecondOrder_apply _ u y).symm]
  simp only [evalSecondOrder_apply]
  ring

/-- A first-order differential operator $R = G_1 D_x + G_0$ is a recursion operator on $U$ if
and only if its three jet commutator coefficients `diffCommCoeff2`, `diffCommCoeff1`, and
`diffCommCoeff0` vanish along every $C^4$ profile mapping into $U$. -/
theorem isDiffRecursionOpOn_iff_coeffs (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp)
    (U : Set (ℝ × ℝ × ℝ))
    (hF : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p)
    (hg1 : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) p)
    (hg0 : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) p) :
    IsDiffRecursionOpOn F R U ↔
      ∀ u : ℝ → ℝ, ContDiff ℝ 4 u → ∀ x : ℝ, (u x, deriv u x, iteratedDeriv 2 u x) ∈ U →
        diffCommCoeff2 F R u x = 0 ∧ diffCommCoeff1 F R u x = 0 ∧ diffCommCoeff0 F R u x = 0 := by
  rw [isDiffRecursionOpOn_iff]
  refine ⟨fun hR u hu x hxU ↦ ?_, fun hcoeffs u hu ψ hψ x hxU ↦ ?_⟩
  · have htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ →
        diffCommCoeff2 F R u x * iteratedDeriv 2 ψ x +
          diffCommCoeff1 F R u x * deriv ψ x + diffCommCoeff0 F R u x * ψ x = 0 := fun ψ hψ ↦ by
      rw [← diffRecursion_commutator_eq F R hu hψ (hF _ hxU) (hg1 _ hxU) (hg0 _ hxU),
        hR u hu ψ hψ x hxU, sub_self]
    exact ⟨by simpa using htest (jetPoly5 x 0 0 1 0 0 0) (contDiff_jetPoly5 x 0 0 1 0 0 0),
      by simpa using htest (jetPoly5 x 0 1 0 0 0 0) (contDiff_jetPoly5 x 0 1 0 0 0 0),
      by simpa using htest (jetPoly5 x 1 0 0 0 0 0) (contDiff_jetPoly5 x 1 0 0 0 0 0)⟩
  · obtain ⟨hc2, hc1, hc0⟩ := hcoeffs u hu x hxU
    have hcomm := diffRecursion_commutator_eq F R hu hψ (hF _ hxU) (hg1 _ hxU) (hg0 _ hxU)
    rw [hc2, hc1, hc0] at hcomm
    linarith

private theorem deriv_snd_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    deriv (fun y ↦ f (p.1, y)) p.2 = fderiv ℝ f p (0, 1) :=
  (HasFDerivAt.comp_hasDerivAt p.2 ((hf.differentiable (by simp) p).hasFDerivAt)
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv

private theorem deriv_fst_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    deriv (fun τ ↦ f (τ, p.2)) p.1 = fderiv ℝ f p (1, 0) :=
  (HasFDerivAt.comp_hasDerivAt p.1 ((hf.differentiable (by simp) p).hasFDerivAt)
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv

private theorem contDiff_deriv_snd {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f (p.1, y)) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f (p.1, y)) p.2) = fun p ↦ fderiv ℝ f p (0, 1) from
    funext (deriv_snd_fderiv (hf.of_le (by simp)))]
  exact (hf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const

private theorem mixed_deriv_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    deriv (fun τ ↦ deriv (fun y ↦ f (τ, y)) x) t =
      deriv (fun y ↦ deriv (fun τ ↦ f (τ, y)) t) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h2' := ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0) (t, x)).hasFDerivAt
  have hdir : ∀ (v w : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (s₀ : ℝ), γ s₀ = (t, x) → HasDerivAt γ w s₀ →
      deriv (fun s ↦ fderiv ℝ f (γ s) v) s₀ = fderiv ℝ (fderiv ℝ f) (t, x) w v := by
    intro v w γ s₀ hγ0 hγd
    have h := (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ s₀)
      (hγ0.symm ▸ h2')).comp_hasDerivAt s₀ hγd).deriv
    dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.compSL_apply] at h
    rwa [hγ0] at h
  rw [show (fun τ ↦ deriv (fun y ↦ f (τ, y)) x) = fun τ ↦ fderiv ℝ f (τ, x) (0, 1) from
        funext fun τ ↦ deriv_snd_fderiv hf1 (τ, x),
      show (fun y ↦ deriv (fun τ ↦ f (τ, y)) t) = fun y ↦ fderiv ℝ f (t, y) (1, 0) from
        funext fun y ↦ deriv_fst_fderiv hf1 (t, y),
      hdir (0, 1) (1, 0) (fun τ ↦ (τ, x)) t rfl ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)),
      hdir (1, 0) (0, 1) (fun y ↦ (t, y)) x rfl ((hasDerivAt_const x t).prodMk (hasDerivAt_id x)),
      (ContDiffAt.isSymmSndFDerivAt (x := (t, x)) (hf.contDiffAt (x := (t, x)))
        (by norm_num)).eq (1, 0) (0, 1)]

/-- Symmetry-mapping property of a first-order differential recursion operator: if
$R$ is a differential recursion operator on $U$ for $u_t = F(u, u_x, u_{xx})$, $u$ is a $C^4$
spacetime solution whose jet lies in $U$ at $(t, x)$, and $\psi$ solves the linearized equation
$L_E[u](\psi) = 0$ on a neighborhood of $(t, x)$, then $L_E[u](R[u]\psi)(t, x) = 0$. -/
theorem IsDiffRecursionOpOn.maps_linearized_sol {F : ℝ → ℝ → ℝ → ℝ} {R : FirstOrderDiffOp}
    {U : Set (ℝ × ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {u ψ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hR : IsDiffRecursionOpOn F R U)
    (hg1 : ∀ p ∈ U, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) p)
    (hg0 : ∀ p ∈ U, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) p)
    (hu : ContDiff ℝ 4 (Function.uncurry u)) (hψ : ContDiff ℝ 3 (Function.uncurry ψ))
    (hΩ : Ω ∈ nhds (t, x)) (hsol : IsSecondOrderSolOn F u Ω)
    (hlin : ∀ p ∈ Ω, linearizeE F u ψ p.1 p.2 = 0)
    (hxU : (u t x, deriv (u t) x, iteratedDeriv 2 (u t) x) ∈ U) :
    linearizeE F u (fun τ y ↦ R.apply (u τ) (ψ τ) y) t x = 0 := by
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by norm_num)
  have hψ2 : ContDiff ℝ 2 (Function.uncurry ψ) := hψ.of_le (by norm_num)
  have hux_cd := contDiff_deriv_snd (n := 3) hu
  have huxx_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) =
        fun p ↦ deriv (fun y ↦ deriv (u p.1) y) p.2 from
      funext fun p ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact contDiff_deriv_snd (n := 2) hux_cd
  have hψx_cd := contDiff_deriv_snd (n := 2) hψ
  have hd_fst : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ 1 g →
      HasDerivAt (fun τ ↦ g (τ, x)) (deriv (fun τ ↦ g (τ, x)) t) t := fun hg ↦
    ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t).hasDerivAt
  have hnhds_x : ∀ᶠ y in nhds x, (t, y) ∈ Ω :=
    (Continuous.prodMk_right t).continuousAt.preimage_mem_nhds hΩ
  rw [isSecondOrderSolOn_iff] at hsol
  rw [isDiffRecursionOpOn_iff] at hR
  have hut_ev : (fun y ↦ deriv (fun τ ↦ u τ y) t) =ᶠ[nhds x] evalSecondOrder F (u t) := by
    filter_upwards [hnhds_x] with y hy
    exact (hsol (t, y) hy).2.2
  have hψt_ev : (fun y ↦ deriv (fun τ ↦ ψ τ y) t) =ᶠ[nhds x]
      frechetDeriv2 F (u t) (ψ t) := by
    filter_upwards [hnhds_x] with y hy
    have hl := hlin (t, y) hy
    rw [linearizeE_apply] at hl
    exact sub_eq_zero.mp hl
  have hdu0 : HasDerivAt (fun τ ↦ u τ x) (evalSecondOrder F (u t) x) t := by
    have h := hd_fst (hu.of_le (by norm_num))
    dsimp only [Function.uncurry_apply_pair] at h
    rwa [(hsol (t, x) (mem_of_mem_nhds hΩ)).2.2] at h
  have hmixed_step : ∀ {w : ℝ → ℝ → ℝ} {rhs : ℝ → ℝ},
      ContDiff ℝ 2 (Function.uncurry w) → ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) →
      (fun y ↦ deriv (fun τ ↦ w τ y) t) =ᶠ[nhds x] rhs →
      HasDerivAt (fun τ ↦ deriv (w τ) x) (deriv rhs x) t := by
    intro w rhs hw2 hwx hev
    have h := hd_fst hwx
    dsimp only [Function.uncurry_apply_pair] at h
    rw [show deriv (fun τ ↦ deriv (w τ) x) t =
        deriv (fun τ ↦ deriv (fun y ↦ Function.uncurry w (τ, y)) x) t from rfl,
      mixed_deriv_comm hw2 t x] at h
    dsimp only [Function.uncurry_apply_pair] at h
    rwa [hev.deriv_eq] at h
  have hdu1 := hmixed_step hu2 (hux_cd.of_le (by norm_num)) hut_ev
  have hdu2 : HasDerivAt (fun τ ↦ iteratedDeriv 2 (u τ) x)
      (iteratedDeriv 2 (evalSecondOrder F (u t)) x) t := by
    have h := hd_fst (huxx_cd.of_le (by norm_num))
    dsimp only at h
    have hc1 : deriv (fun τ ↦ iteratedDeriv 2 (u τ) x) t =
        deriv (fun y ↦ deriv (fun τ ↦ deriv (u τ) y) t) x := by
      rw [show deriv (fun τ ↦ iteratedDeriv 2 (u τ) x) t =
          deriv (fun τ ↦ deriv (fun y ↦ deriv (u τ) y) x) t from
        by congr 1; ext τ; rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact mixed_deriv_comm (hux_cd.of_le (by norm_num)) t x
    have heq_y : (fun y ↦ deriv (fun τ ↦ deriv (u τ) y) t) =
        fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y :=
      funext fun y ↦ mixed_deriv_comm hu2 t y
    rw [hc1, heq_y, hut_ev.deriv.deriv_eq, ← iteratedDeriv_one, ← iteratedDeriv_succ'] at h
    exact h
  have hG_t : ∀ G : ℝ → ℝ → ℝ → ℝ,
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2)
        (u t x, deriv (u t) x, iteratedDeriv 2 (u t) x) →
      HasDerivAt (fun τ ↦ evalSecondOrder G (u τ) x) (dtAlongFlow2 F G (u t) x) t :=
    fun G hG ↦ by
      have hGd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2)
          (u t x, deriv (u t) x, iteratedDeriv 2 (u t) x) :=
        hG.differentiableAt one_ne_zero
      simpa [evalSecondOrder_apply, dtAlongFlow2_apply, partialU_apply, partialUx_apply,
        partialUxx_apply] using hasDerivAt_comp3 (x := t) hGd hdu0 hdu1 hdu2
  have hdψ0 : HasDerivAt (fun τ ↦ ψ τ x) (frechetDeriv2 F (u t) (ψ t) x) t := by
    have h := hd_fst (hψ.of_le (by norm_num))
    dsimp only [Function.uncurry_apply_pair] at h
    rwa [hψt_ev.eq_of_nhds] at h
  have hdψ1 := hmixed_step hψ2 (hψx_cd.of_le (by norm_num)) hψt_ev
  have hR_t : HasDerivAt (fun τ ↦ R.apply (u τ) (ψ τ) x)
      (dtAlongFlow2 F R.g1 (u t) x * deriv (ψ t) x +
        evalSecondOrder R.g1 (u t) x * deriv (frechetDeriv2 F (u t) (ψ t)) x +
        dtAlongFlow2 F R.g0 (u t) x * ψ t x +
        evalSecondOrder R.g0 (u t) x * frechetDeriv2 F (u t) (ψ t) x) t := by
    convert ((hG_t R.g1 (hg1 _ hxU)).mul hdψ1).add ((hG_t R.g0 (hg0 _ hxU)).mul hdψ0) using 1
    · ext τ; simp [FirstOrderDiffOp.apply_eval]
    · ring
  rw [linearizeE_apply, hR_t.deriv]
  have hcomm := hR (u t) (hu.comp (contDiff_const.prodMk contDiff_id))
    (ψ t) (hψ.comp (contDiff_const.prodMk contDiff_id)) x hxU
  rw [FirstOrderDiffOp.apply_eval, FirstOrderDiffOp.dtApply_eval] at hcomm
  linarith

end Papers.arxiv_2406_07425
