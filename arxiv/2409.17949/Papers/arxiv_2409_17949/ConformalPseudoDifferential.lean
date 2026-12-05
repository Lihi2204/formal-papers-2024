module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso García-Parrado, "The
   $\mathcal{C}$-connection and the 4-dimensional Einstein spaces", arXiv:2409.17949,
   https://arxiv.org/abs/2409.17949, DOI: https://doi.org/10.1016/j.geomphys.2025.105419.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17949.WeylConnection
public import Papers.arxiv_2409_17949.ConformalEinstein
public import Papers.arxiv_2409_17949.BachTensor

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Conformal Pseudo-Differential of Tensor Concomitants

Formalization of Subsection 3.2 of Alfonso García-Parrado,
*The $\mathcal{C}$-connection and the 4-dimensional Einstein spaces* (`arXiv:2409.17949v1`):

1. **Covariant and contravariant conformal pseudo-differentials**:
   - `covariantConformalDiff` $D_b^{s,(0,p)}$ (`p ≥ 1`) with shift $M^c{}_{ba}(\Lambda, g, p,
     s)$ and conformal covariance `covariantConformalDiff_conformalScale`.
   - `contravariantConformalDiff` $D_b^{s,(p,0)}$ (`p ≥ 1`) with shift
     $\bar{M}^c{}_{ba}(\Lambda, g, p, s)$ and conformal covariance
     `contravariantConformalDiff_conformalScale`.
2. **Mixed $(p,q)$ conformal pseudo-differential**:
   - `paperMixedConformalDiff`: literal formula in Equations (28) and (30)–(32), which divides by
     `p` in both $\bar{M}$ and $M$.
   - `weylScalarKronecker11` and `not_paperMixedConformalDiff_conformalScale_weylScalarKronecker11`:
     concrete counterexample on the curved 4D Lorentzian spacetime `conformalAds2H2Metric` showing
     that the literal `(1,1)` formula with `p = 1` in both denominators doubles the weight shift
     on a weight-`4` concomitant `(C · C) δ^a_b`.
   - `mixedConformalDiff` and `mixedConformalDiff_conformalScale`: sharp repaired $(p,q)$
     conformal pseudo-differential distributing the weight $s$ across all $p + q > 0$ slots
     (equivalently $\mathcal{C}_a K + s \Lambda_a K$), reducing to `covariantConformalDiff` when
     `p = 0`, `contravariantConformalDiff` when `q = 0`, and the $\mathcal{C}$-connection
     covariant derivative when `s = 0`.

## Main declarations

- `covariantShiftOp`, `contravariantShiftOp`, `covariantConformalDiff`,
  `covariantConformalDiff_conformalScale`, `contravariantConformalDiff`,
  `contravariantConformalDiff_conformalScale`.
- `paperMixedConformalDiff`, `mixedConformalDiff`, `mixedConformalDiff_zero_left`,
  `mixedConformalDiff_zero_right`, `mixedConformalDiff_weight_zero`,
  `mixedConformalDiff_conformalScale`.
- `weylScalarKronecker11`, `not_paperMixedConformalDiff_conformalScale_weylScalarKronecker11`.

## Source correspondence

`main.tex` (`arXiv:2409.17949v1`), Section 3.2:
- `\label{eq:conformal-Dsp}`, `\label{eq:define-Dsp}`: `covariantShiftOp`,
  `covariantConformalDiff`, `covariantConformalDiff_conformalScale`.
- `\label{eq:conformal-barDsp}`, `\label{eq:define-barDsp}`: `contravariantShiftOp`,
  `contravariantConformalDiff`, `contravariantConformalDiff_conformalScale`.
- `\label{theo::dspq-diff}`, `\label{eq:dspq-diff}`: `paperMixedConformalDiff`,
  `mixedConformalDiff`, `mixedConformalDiff_conformalScale`.

## Formalization Notes

See `README.md#formalization-notes` (Section 3.2, Equations (28) and (30)–(32)): the mixed
$(p,q)$ formula divides by `p` rather than `p + q` in both $\bar{M}$ and $M$, which is undefined
for `p = 0` and gives weight `s + q(s + 2p)/p` instead of `s` when `q ≥ 1` and `s + 2p ≠ 0`.
`not_paperMixedConformalDiff_conformalScale_weylScalarKronecker11` refutes the literal formula, and
`mixedConformalDiff_conformalScale` establishes the sharp corrected Theorem 2 for all
`(p, q) ≠ (0, 0)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Lorentzian Manifold
open Set TauCeti.Manifold ContMDiffNondegenerateMetric TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2409_17949

noncomputable section

/-! ### Subsection 3.2: Conformal Pseudo-Differentials of Tensors -/

section TensorConformalDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The **covariant shift operator** `M(Λ, g, r, s)(b)(w) = ((s + r)/r) Λ_b w + Λ_w b - g(b, w) Λ^♯`
(`M^c_{ba}(Λ, g, p, s)` in `\label{eq:define-M}`). -/
def covariantShiftOp (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (r : ℕ) (s : ℤ) (x : M) (b w : TangentSpace I x) : TangentSpace I x :=
  (((s : ℝ) / (r : ℝ)) * (lambdaForm g) x b) • w +
    g.conformalTransitionTensor (lambdaForm g) x b w

theorem covariantShiftOp_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (r : ℕ) (s : ℤ) (x : M) (b w : TangentSpace I x) :
    covariantShiftOp g r s x b w =
      (((s : ℝ) / (r : ℝ)) * (lambdaForm g) x b) • w +
        g.conformalTransitionTensor (lambdaForm g) x b w := by rfl

/-- Explicit expansion of `covariantShiftOp` matching
`((s + r)/r) Λ_b δ_a^c + Λ_a δ_b^c - g_{ab} Λ^c`
in Equation (20). -/
theorem covariantShiftOp_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {r : ℕ} (hr : r ≠ 0) (s : ℤ) (x : M) (b w : TangentSpace I x) :
    covariantShiftOp g r s x b w =
      ((((s : ℝ) + (r : ℝ)) / (r : ℝ)) * (lambdaForm g) x b) • w +
        (lambdaForm g) x w • b -
        g x b w • g.sharp x ((lambdaForm g) x) := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hdiv : ((s : ℝ) + (r : ℝ)) / (r : ℝ) = (s : ℝ) / (r : ℝ) + 1 := by field_simp
  rw [covariantShiftOp_def, conformalTransitionTensor_apply, hdiv, add_mul, one_mul, add_smul]
  module

/-- The **contravariant shift operator**
`\bar{M}(Λ, g, r, s)(b)(η)(u) = ((s - r)/r) Λ_b η(u) - Λ_u η(b) + g(b, u) η(Λ^♯)`
(`\bar{M}^c_{ba}(Λ, g, p, s)` in `\label{eq:define-barM}`). -/
def contravariantShiftOp (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (r : ℕ) (s : ℤ) (x : M) (b : TangentSpace I x) (η : TangentSpace I x →L[ℝ] ℝ) :
    TangentSpace I x →L[ℝ] ℝ :=
  (((s : ℝ) / (r : ℝ)) * (lambdaForm g) x b) • η -
    η.comp (g.conformalTransitionTensor (lambdaForm g) x b)

theorem contravariantShiftOp_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (r : ℕ) (s : ℤ) (x : M) (b : TangentSpace I x)
    (η : TangentSpace I x →L[ℝ] ℝ) (u : TangentSpace I x) :
    contravariantShiftOp g r s x b η u =
      ((s : ℝ) / (r : ℝ)) * (lambdaForm g) x b * η u -
        η (g.conformalTransitionTensor (lambdaForm g) x b u) := by
  simp [contravariantShiftOp]

/-- Explicit expansion of `contravariantShiftOp` matching
`((s - r)/r) Λ_b δ_a^c - Λ_a δ_b^c + g_{ab} Λ^c` in Equation (27). -/
theorem contravariantShiftOp_apply_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {r : ℕ} (hr : r ≠ 0) (s : ℤ) (x : M) (b : TangentSpace I x)
    (η : TangentSpace I x →L[ℝ] ℝ) (u : TangentSpace I x) :
    contravariantShiftOp g r s x b η u =
      (((s : ℝ) - (r : ℝ)) / (r : ℝ)) * (lambdaForm g) x b * η u -
        (lambdaForm g) x u * η b +
        g x b u * η (g.sharp x ((lambdaForm g) x)) := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [contravariantShiftOp_apply, conformalTransitionTensor_apply]
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  have hdiv : ((s : ℝ) - (r : ℝ)) / (r : ℝ) = (s : ℝ) / (r : ℝ) - 1 := by field_simp
  rw [hdiv]; ring

omit [T2Space M] in
private lemma conformalTransitionTensor_conformalScale_eq
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (η : (y : M) → TangentSpace I y →L[ℝ] ℝ) (x : M) (b w : TangentSpace I x) :
    (g₀.conformalScale Θ hΘ hΘ_pos).conformalTransitionTensor η x b w =
      g₀.conformalTransitionTensor η x b w := by
  simp only [conformalTransitionTensor_apply, conformalScale_apply, sharp_conformalScale,
    smul_smul]
  congr 1; congr 1
  field_simp [pow_ne_zero 2 (hΘ_pos x).ne']
  exact mul_div_cancel_left₀ _ (hΘ_pos x).ne'

/-- Conformal shift decomposition of `covariantShiftOp` under `g = g₀.conformalScale Θ hΘ hΘ_pos`
in dimension `4`:
`covariantShiftOp g r s x b w = covariantShiftOp g₀ r s x b w + ((s/r) Υ_x(b)) w + Γ_Υ(b, w)`. -/
theorem covariantShiftOp_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) (r : ℕ) (s : ℤ) {x : M}
    (hW : (g₀.conformalScale Θ hΘ hΘ_pos).weylScalar x ≠ 0)
    (b w : TangentSpace I x) :
    covariantShiftOp (g₀.conformalScale Θ hΘ hΘ_pos) r s x b w =
      covariantShiftOp g₀ r s x b w +
        (((s : ℝ) / (r : ℝ)) * logDerivForm (I := I) Θ x b) • w +
        g₀.conformalTransitionTensor (logDerivForm (I := I) Θ) x b w := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ
  have hΛ : (lambdaForm g) x = (lambdaForm g₀) x + Υ x := by
    have hsub := (logDerivForm_eq_lambdaForm_sub g₀) Θ hΘ hΘ_pos hdim hW
    ext u; have hu := congr($hsub u); simp only [_root_.sub_apply] at hu
    simp only [_root_.add_apply]; linarith
  rw [covariantShiftOp_def, covariantShiftOp_def,
    conformalTransitionTensor_conformalScale_eq g₀ Θ hΘ hΘ_pos (lambdaForm g) x]
  have hct : g₀.conformalTransitionTensor (lambdaForm g) x b w =
      g₀.conformalTransitionTensor (lambdaForm g₀) x b w +
        g₀.conformalTransitionTensor Υ x b w := by
    simp only [conformalTransitionTensor_apply, hΛ, _root_.add_apply,
      ContinuousLinearMap.toLinearMap_add, map_add]
    module
  rw [hct, hΛ]; simp only [_root_.add_apply, mul_add, add_smul]; abel

/-- Conformal shift decomposition of `contravariantShiftOp` under
`g = g₀.conformalScale Θ hΘ hΘ_pos` in dimension `4`:
`contravariantShiftOp g r s x b η u =`
`  contravariantShiftOp g₀ r s x b η u + ((s/r) Υ_x(b)) η u - η(Γ_Υ(b, u))`. -/
theorem contravariantShiftOp_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) (r : ℕ) (s : ℤ) {x : M}
    (hW : (g₀.conformalScale Θ hΘ hΘ_pos).weylScalar x ≠ 0)
    (b : TangentSpace I x) (η : TangentSpace I x →L[ℝ] ℝ) (u : TangentSpace I x) :
    contravariantShiftOp (g₀.conformalScale Θ hΘ hΘ_pos) r s x b η u =
      contravariantShiftOp g₀ r s x b η u +
        ((s : ℝ) / (r : ℝ)) * logDerivForm (I := I) Θ x b * η u -
        η (g₀.conformalTransitionTensor (logDerivForm (I := I) Θ) x b u) := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ
  have hΛ : (lambdaForm g) x = (lambdaForm g₀) x + Υ x := by
    have hsub := (logDerivForm_eq_lambdaForm_sub g₀) Θ hΘ hΘ_pos hdim hW
    ext w; have hw := congr($hsub w); simp only [_root_.sub_apply] at hw
    simp only [_root_.add_apply]; linarith
  rw [contravariantShiftOp_apply, contravariantShiftOp_apply,
    conformalTransitionTensor_conformalScale_eq g₀ Θ hΘ hΘ_pos (lambdaForm g) x]
  have hct : g₀.conformalTransitionTensor (lambdaForm g) x b u =
      g₀.conformalTransitionTensor (lambdaForm g₀) x b u +
        g₀.conformalTransitionTensor Υ x b u := by
    simp only [conformalTransitionTensor_apply, hΛ, _root_.add_apply,
      ContinuousLinearMap.toLinearMap_add, map_add]
    module
  rw [hct, hΛ]; simp only [_root_.add_apply, map_add]; ring

/-- Conformal transformation law of `covDerivCovTensor g.leviCivitaConnection` on a weight-`s`
conformally covariant `(0, p)` tensor field `K₀ = Θ^s K` (`g = Θ^2 g₀`). -/
theorem covDerivCovTensor_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    {p : ℕ} (s : ℤ)
    {K₀ K : (x : M) → (Fin p → TangentSpace I x) → ℝ} {x : M}
    (b : TangentSpace I x) (v : Fin p → TangentSpace I x)
    (hK_mdiff : MDiffAt (fun y ↦ K y (fun j ↦ extendVec (I := I) (v j) y)) x)
    (hK_lin : ∀ (j : Fin p) (w : Fin p → TangentSpace I x) (u₁ u₂ : TangentSpace I x),
      K x (Function.update w j (u₁ + u₂)) =
        K x (Function.update w j u₁) + K x (Function.update w j u₂))
    (hK_cov : ∀ᶠ y in 𝓝 x, ∀ w, K₀ y w = Θ y ^ s * K y w) :
    covDerivCovTensor g₀.leviCivitaConnection K₀ x b v =
      Θ x ^ s *
        (covDerivCovTensor (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection K x b v +
          (s : ℝ) * logDerivForm (I := I) Θ x b * K x v +
          ∑ j : Fin p,
            K x (Function.update v j
              (g₀.conformalTransitionTensor (logDerivForm (I := I) Θ) x b (v j)))) := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ
  have hΘx : MDiffAt Θ x := (hΘ x).mdifferentiableAt (by simp)
  have hev : (fun y ↦ K₀ y (fun j ↦ extendVec (I := I) (v j) y)) =ᶠ[𝓝 x]
      fun y ↦ Θ y ^ s * K y (fun j ↦ extendVec (I := I) (v j) y) :=
    hK_cov.mono fun y hy ↦ hy _
  have hK₀x : K₀ x = fun w ↦ Θ x ^ s * K x w := funext fun w ↦ hK_cov.self_of_nhds w
  rw [covDerivCovTensor_def, hev.mvfderiv_eq,
    mvfderiv_zpow_mul_eq_logDerivForm s hΘx (hΘ_pos x).ne' hK_mdiff]
  simp only [smul_apply, _root_.add_apply, smul_eq_mul, extendVec_apply_self, hK₀x]
  rw [covDerivCovTensor_def]
  have hsum :
      ∑ j : Fin p,
        K x (Function.update v j (g.leviCivitaConnection (extendVec (I := I) (v j)) x b)) =
      (∑ j : Fin p,
        K x (Function.update v j (g₀.leviCivitaConnection (extendVec (I := I) (v j)) x b))) +
      ∑ j : Fin p,
        K x (Function.update v j (g₀.conformalTransitionTensor Υ x b (v j))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlc := g₀.leviCivitaConnection_of_conformalScale Θ hΘ hΘ_pos
      ((extendVec_contMDiff (I := I) (v j) x).mdifferentiableAt (by simp)) b
    rw [g.weylConnection_apply, extendVec_apply_self,
      conformalTransitionTensor_conformalScale_eq g₀ Θ hΘ hΘ_pos Υ x] at hlc
    have hsymm_ct : g₀.conformalTransitionTensor Υ x (v j) b =
        g₀.conformalTransitionTensor Υ x b (v j) := by
      simp only [conformalTransitionTensor_apply, g₀.apply_comm x (v j) b]; module
    rw [hsymm_ct] at hlc
    have hstep : g.leviCivitaConnection (extendVec (I := I) (v j)) x b =
        g₀.leviCivitaConnection (extendVec (I := I) (v j)) x b +
          g₀.conformalTransitionTensor Υ x b (v j) := eq_add_of_sub_eq hlc.symm
    change K x (Function.update v j (g.leviCivitaConnection (extendVec (I := I) (v j)) x b)) = _
    rw [hstep, hK_lin]
  rw [hsum, ← Finset.mul_sum]; ring

/-- **The covariant conformal pseudo-differential** `D_b^{s,(0,p)}`
acting on a `(0, p)` tensor field `K` (`p ≥ 1`) of conformal weight `s ∈ ℤ`, adding the
covariant shift `M(Λ, g, p, s)_b v_j` on each slot. -/
def covariantConformalDiff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p : ℕ} (s : ℤ) (K : (x : M) → (Fin p → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x) (v : Fin p → TangentSpace I x) : ℝ :=
  covDerivCovTensor g.leviCivitaConnection K x b v +
    ∑ j : Fin p, K x (Function.update v j (covariantShiftOp g p s x b (v j)))

theorem covariantConformalDiff_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p : ℕ} (s : ℤ) (K : (x : M) → (Fin p → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x) (v : Fin p → TangentSpace I x) :
    covariantConformalDiff g s K x b v =
      covDerivCovTensor g.leviCivitaConnection K x b v +
        ∑ j : Fin p, K x (Function.update v j (covariantShiftOp g p s x b (v j))) := by rfl

/-- **Conformal covariance of `covariantConformalDiff`**: in dimension
`4`, when `p ≠ 0` and `(Θ^2 g₀).weylScalar x ≠ 0`, if `K₀ =ᶠ[𝓝 x] Θ^s K` is `Fin p`-multilinear
at `x`, then `D_{g₀}^{s,(0,p)} K₀(x) = Θ(x)^s D_{Θ^2 g₀}^{s,(0,p)} K(x)`. -/
theorem covariantConformalDiff_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) {p : ℕ} (hp : p ≠ 0) (s : ℤ)
    {K₀ K : (x : M) → (Fin p → TangentSpace I x) → ℝ} {x : M}
    (hW : (g₀.conformalScale Θ hΘ hΘ_pos).weylScalar x ≠ 0)
    (b : TangentSpace I x) (v : Fin p → TangentSpace I x)
    (hK_mdiff : MDiffAt (fun y ↦ K y (fun j ↦ extendVec (I := I) (v j) y)) x)
    (hK_lin : ∀ (j : Fin p) (w : Fin p → TangentSpace I x) (u₁ u₂ : TangentSpace I x),
      K x (Function.update w j (u₁ + u₂)) =
        K x (Function.update w j u₁) + K x (Function.update w j u₂))
    (hK_smul : ∀ (j : Fin p) (w : Fin p → TangentSpace I x) (c : ℝ) (u : TangentSpace I x),
      K x (Function.update w j (c • u)) = c * K x (Function.update w j u))
    (hK_cov : ∀ᶠ y in 𝓝 x, ∀ w, K₀ y w = Θ y ^ s * K y w) :
    covariantConformalDiff g₀ s K₀ x b v =
      Θ x ^ s * covariantConformalDiff (g₀.conformalScale Θ hΘ hΘ_pos) s K x b v := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hK₀x : K₀ x = fun w ↦ Θ x ^ s * K x w := funext fun w ↦ hK_cov.self_of_nhds w
  rw [covariantConformalDiff_apply, covariantConformalDiff_apply,
    covDerivCovTensor_conformalScale g₀ Θ hΘ hΘ_pos s b v hK_mdiff hK_lin hK_cov]
  simp only [hK₀x, ← Finset.mul_sum]
  have hshift :
      ∑ j : Fin p, K x (Function.update v j (covariantShiftOp g p s x b (v j))) =
      (∑ j : Fin p, K x (Function.update v j (covariantShiftOp g₀ p s x b (v j)))) +
        (s : ℝ) * Υ x b * K x v +
        ∑ j : Fin p, K x (Function.update v j (g₀.conformalTransitionTensor Υ x b (v j))) := by
    have hterm (j : Fin p) :
        K x (Function.update v j (covariantShiftOp g p s x b (v j))) =
          K x (Function.update v j (covariantShiftOp g₀ p s x b (v j))) +
            ((s : ℝ) / (p : ℝ)) * Υ x b * K x v +
            K x (Function.update v j (g₀.conformalTransitionTensor Υ x b (v j))) := by
      rw [covariantShiftOp_conformalScale g₀ Θ hΘ hΘ_pos hdim p s hW b (v j),
        hK_lin, hK_lin, hK_smul, Function.update_eq_self]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hcancel : (p : ℝ) * ((s : ℝ) / (p : ℝ)) = (s : ℝ) := by field_simp
    rw [hcancel]
  rw [hshift]; ring

omit [T2Space M] in
/-- Conformal transformation law of `g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)` on
a smooth 1-form `Ω` under `g = g₀.conformalScale Θ hΘ hΘ_pos`:
`(∇^g_b Ω)_x(u) = (∇^{g₀}_b Ω)_x(u) - Ω_x(Γ_Υ(b, u))`. -/
private lemma hom_trivial_leviCivita_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    {Ω : (y : M) → TangentSpace I y →L[ℝ] ℝ}
    (hΩ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (Ω y)))
    (x : M) (b u : TangentSpace I x) :
    (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection.hom
        (CovariantDerivative.trivial ℝ) Ω x b u =
      g₀.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Ω x b u -
        Ω x (g₀.conformalTransitionTensor (logDerivForm (I := I) Θ) x b u) := by
  have h := g₀.hom_trivial_of_conformalScale Θ hΘ hΘ_pos
    ((hΩ x).mdifferentiableAt (by simp)) b u
  rw [conformalTransitionTensor_conformalScale_eq] at h
  linarith

/-- Conformal transformation law of `covDerivTensor g.leviCivitaConnection` on a weight-`s`
conformally covariant `(p, q)` tensor field `K₀ = Θ^s K` (`g = Θ^2 g₀`). -/
theorem covDerivTensor_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    {p q : ℕ} (s : ℤ)
    {K₀ K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ}
    {x : M} (b : TangentSpace I x)
    (α : Fin p → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x)
    (hK_mdiff : MDiffAt (fun y ↦ K y (fun i ↦ extendCovec (I := I) (α i) y)
      (fun j ↦ extendVec (I := I) (v j) y)) x)
    (hK_lin₁ : ∀ (i : Fin p) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (η₁ η₂ : TangentSpace I x →L[ℝ] ℝ),
      K x (Function.update β i (η₁ + η₂)) w =
        K x (Function.update β i η₁) w + K x (Function.update β i η₂) w)
    (hK_neg₁ : ∀ (i : Fin p) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (η : TangentSpace I x →L[ℝ] ℝ),
      K x (Function.update β i (-η)) w = -K x (Function.update β i η) w)
    (hK_lin₂ : ∀ (j : Fin q) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (u₁ u₂ : TangentSpace I x),
      K x β (Function.update w j (u₁ + u₂)) =
        K x β (Function.update w j u₁) + K x β (Function.update w j u₂))
    (hK_cov : ∀ᶠ y in 𝓝 x, ∀ β w, K₀ y β w = Θ y ^ s * K y β w) :
    covDerivTensor g₀.leviCivitaConnection K₀ x b α v =
      Θ x ^ s *
        (covDerivTensor (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection K x b α v +
          (s : ℝ) * logDerivForm (I := I) Θ x b * K x α v -
          ∑ i : Fin p,
            K x (Function.update α i
              ((α i).comp (g₀.conformalTransitionTensor (logDerivForm (I := I) Θ) x b))) v +
          ∑ j : Fin q,
            K x α (Function.update v j
              (g₀.conformalTransitionTensor (logDerivForm (I := I) Θ) x b (v j)))) := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ
  have hΘx : MDiffAt Θ x := (hΘ x).mdifferentiableAt (by simp)
  have hev : (fun y ↦ K₀ y (fun i ↦ extendCovec (I := I) (α i) y)
        (fun j ↦ extendVec (I := I) (v j) y)) =ᶠ[𝓝 x]
      fun y ↦ Θ y ^ s * K y (fun i ↦ extendCovec (I := I) (α i) y)
        (fun j ↦ extendVec (I := I) (v j) y) :=
    hK_cov.mono fun y hy ↦ hy _ _
  have hK₀x : K₀ x = fun β w ↦ Θ x ^ s * K x β w :=
    funext fun β ↦ funext fun w ↦ hK_cov.self_of_nhds β w
  rw [covDerivTensor_def, hev.mvfderiv_eq,
    mvfderiv_zpow_mul_eq_logDerivForm s hΘx (hΘ_pos x).ne' hK_mdiff]
  simp only [smul_apply, _root_.add_apply, smul_eq_mul, extendCovec_apply_self,
    extendVec_apply_self, hK₀x]
  rw [covDerivTensor_def]
  have hsum₁ :
      ∑ i : Fin p,
        K x (Function.update α i
          (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
            (extendCovec (I := I) (α i)) x b)) v =
      (∑ i : Fin p,
        K x (Function.update α i
          (g₀.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
            (extendCovec (I := I) (α i)) x b)) v) -
      ∑ i : Fin p,
        K x (Function.update α i
          ((α i).comp (g₀.conformalTransitionTensor Υ x b))) v := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hhom : g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
          (extendCovec (I := I) (α i)) x b =
        g₀.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
          (extendCovec (I := I) (α i)) x b -
          (α i).comp (g₀.conformalTransitionTensor Υ x b) := by
      ext u
      have hu := hom_trivial_leviCivita_conformalScale g₀ Θ hΘ hΘ_pos
        (extendCovec_contMDiff (I := I) (α i)) x b u
      rw [extendCovec_apply_self] at hu; exact hu
    rw [hhom, sub_eq_add_neg, hK_lin₁, hK_neg₁]; ring
  have hsum₂ :
      ∑ j : Fin q,
        K x α (Function.update v j (g.leviCivitaConnection (extendVec (I := I) (v j)) x b)) =
      (∑ j : Fin q,
        K x α (Function.update v j (g₀.leviCivitaConnection (extendVec (I := I) (v j)) x b))) +
      ∑ j : Fin q,
        K x α (Function.update v j (g₀.conformalTransitionTensor Υ x b (v j))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlc := g₀.leviCivitaConnection_of_conformalScale Θ hΘ hΘ_pos
      ((extendVec_contMDiff (I := I) (v j) x).mdifferentiableAt (by simp)) b
    rw [g.weylConnection_apply, extendVec_apply_self,
      conformalTransitionTensor_conformalScale_eq g₀ Θ hΘ hΘ_pos Υ x] at hlc
    have hsymm_ct : g₀.conformalTransitionTensor Υ x (v j) b =
        g₀.conformalTransitionTensor Υ x b (v j) := by
      simp only [conformalTransitionTensor_apply, g₀.apply_comm x (v j) b]; module
    rw [hsymm_ct] at hlc
    have hstep : g.leviCivitaConnection (extendVec (I := I) (v j)) x b =
        g₀.leviCivitaConnection (extendVec (I := I) (v j)) x b +
          g₀.conformalTransitionTensor Υ x b (v j) := eq_add_of_sub_eq hlc.symm
    change K x α (Function.update v j (g.leviCivitaConnection (extendVec (I := I) (v j)) x b)) = _
    rw [hstep, hK_lin₂]
  rw [hsum₁, hsum₂, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- **The contravariant conformal pseudo-differential** `D_b^{s,(p,0)}`
acting on a `(p, 0)` tensor field `K` (`p ≥ 1`) of conformal weight `s ∈ ℤ`, adding the
contravariant shift `\bar{M}(Λ, g, p, s)_b α_j` on each slot. -/
def contravariantConformalDiff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p : ℕ} (s : ℤ) (K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (x : M) (b : TangentSpace I x) (α : Fin p → TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  covDerivTensor g.leviCivitaConnection (fun y β (_ : Fin 0 → TangentSpace I y) ↦ K y β)
      x b α Fin.elim0 +
    ∑ i : Fin p, K x (Function.update α i (contravariantShiftOp g p s x b (α i)))

theorem contravariantConformalDiff_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p : ℕ} (s : ℤ) (K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (x : M) (b : TangentSpace I x) (α : Fin p → TangentSpace I x →L[ℝ] ℝ) :
    contravariantConformalDiff g s K x b α =
      covDerivTensor g.leviCivitaConnection (fun y β (_ : Fin 0 → TangentSpace I y) ↦ K y β)
          x b α Fin.elim0 +
        ∑ i : Fin p, K x (Function.update α i (contravariantShiftOp g p s x b (α i))) := by rfl

/-- **Repaired mixed `(p, q)` conformal pseudo-differential** `D_b^{s,(p,q)}` distributing the
weight `s` equally across
all `r = p + q > 0` tensor indices (equivalently `𝒞_b K + s Λ_b K`). -/
def mixedConformalDiff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p q : ℕ} (s : ℤ)
    (K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x)
    (α : Fin p → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x) : ℝ :=
  covDerivTensor g.leviCivitaConnection K x b α v +
    ∑ i : Fin p, K x (Function.update α i (contravariantShiftOp g (p + q) s x b (α i))) v +
    ∑ j : Fin q, K x α (Function.update v j (covariantShiftOp g (p + q) s x b (v j)))

theorem mixedConformalDiff_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p q : ℕ} (s : ℤ)
    (K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x)
    (α : Fin p → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x) :
    mixedConformalDiff g s K x b α v =
      covDerivTensor g.leviCivitaConnection K x b α v +
        ∑ i : Fin p, K x (Function.update α i (contravariantShiftOp g (p + q) s x b (α i))) v +
        ∑ j : Fin q, K x α (Function.update v j (covariantShiftOp g (p + q) s x b (v j))) := by
  rfl

/-- **Literal mixed `(p, q)` formula from Equations (28) and (30)–(32)** of `arXiv:2409.17949v1`,
which divides by `p` (rather than `p + q`) in both `\bar{M}` and `M`. -/
def paperMixedConformalDiff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p q : ℕ} (s : ℤ)
    (K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x)
    (α : Fin p → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x) : ℝ :=
  covDerivTensor g.leviCivitaConnection K x b α v +
    ∑ i : Fin p, K x (Function.update α i (contravariantShiftOp g p s x b (α i))) v +
    ∑ j : Fin q, K x α (Function.update v j (covariantShiftOp g p s x b (v j)))

theorem paperMixedConformalDiff_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p q : ℕ} (s : ℤ)
    (K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x)
    (α : Fin p → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x) :
    paperMixedConformalDiff g s K x b α v =
      covDerivTensor g.leviCivitaConnection K x b α v +
        ∑ i : Fin p, K x (Function.update α i (contravariantShiftOp g p s x b (α i))) v +
        ∑ j : Fin q, K x α (Function.update v j (covariantShiftOp g p s x b (v j))) := by
  rfl

/-- When `p = 0`, `mixedConformalDiff` reduces identically to `covariantConformalDiff`. -/
theorem mixedConformalDiff_zero_left (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {q : ℕ} (s : ℤ)
    (K : (x : M) → (Fin 0 → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x)
    (α : Fin 0 → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x) :
    mixedConformalDiff g s K x b α v =
      covariantConformalDiff g s (fun y w ↦ K y (fun i ↦ Fin.elim0 i) w) x b v := by
  have hα : α = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
  subst hα
  rw [mixedConformalDiff_apply, covDerivTensor_zero_left, covariantConformalDiff_apply]
  simp

/-- When `q = 0`, `mixedConformalDiff` reduces identically to `contravariantConformalDiff`. -/
theorem mixedConformalDiff_zero_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p : ℕ} (s : ℤ)
    (K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → (Fin 0 → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x)
    (α : Fin p → TangentSpace I x →L[ℝ] ℝ) (v : Fin 0 → TangentSpace I x) :
    mixedConformalDiff g s K x b α v =
      contravariantConformalDiff g s (fun y β ↦ K y β Fin.elim0) x b α := by
  have hv : v = fun j ↦ Fin.elim0 j := funext fun j ↦ Fin.elim0 j
  subst hv
  have hfun : (fun y ↦ K y (fun i ↦ extendCovec (I := I) (α i) y)
      (fun j : Fin 0 ↦ extendVec (I := I) (Fin.elim0 (α := TangentSpace I x) j) y)) =
      fun y ↦ K y (fun i ↦ extendCovec (I := I) (α i) y) Fin.elim0 := by
    funext y; congr 1; funext j; exact Fin.elim0 j
  simp [mixedConformalDiff_apply, contravariantConformalDiff_apply, covDerivTensor_def, hfun]

/-- At conformal weight `s = 0`, `mixedConformalDiff` coincides with the covariant derivative
`covDerivTensor (cConnection g)` of the $\mathcal{C}$-connection. -/
theorem mixedConformalDiff_weight_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {p q : ℕ}
    (K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x)
    (α : Fin p → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x)
    (hK_lin₁ : ∀ (i : Fin p) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (η₁ η₂ : TangentSpace I x →L[ℝ] ℝ),
      K x (Function.update β i (η₁ + η₂)) w =
        K x (Function.update β i η₁) w + K x (Function.update β i η₂) w)
    (hK_neg₁ : ∀ (i : Fin p) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (η : TangentSpace I x →L[ℝ] ℝ),
      K x (Function.update β i (-η)) w = -K x (Function.update β i η) w)
    (hK_lin₂ : ∀ (j : Fin q) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (u₁ u₂ : TangentSpace I x),
      K x β (Function.update w j (u₁ + u₂)) =
        K x β (Function.update w j u₁) + K x β (Function.update w j u₂))
    (hK_neg₂ : ∀ (j : Fin q) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (u : TangentSpace I x),
      K x β (Function.update w j (-u)) = -K x β (Function.update w j u)) :
    mixedConformalDiff g 0 K x b α v =
      covDerivTensor (cConnection g) K x b α v := by
  have hsum₁ :
      (∑ i : Fin p,
        K x (Function.update α i
          (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
            (extendCovec (I := I) (α i)) x b)) v) -
      (∑ i : Fin p,
        K x (Function.update α i (contravariantShiftOp g (p + q) 0 x b (α i))) v) =
      ∑ i : Fin p,
        K x (Function.update α i
          ((cConnection g).hom (CovariantDerivative.trivial ℝ)
            (extendCovec (I := I) (α i)) x b)) v := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hhom : (cConnection g).hom (CovariantDerivative.trivial ℝ)
          (extendCovec (I := I) (α i)) x b =
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
          (extendCovec (I := I) (α i)) x b -
          contravariantShiftOp g (p + q) 0 x b (α i) := by
      ext u
      have hΩx := ((extendCovec_contMDiff (I := I) (α i)) x).mdifferentiableAt (by simp)
      have hUx : MDiffAt (T% (extendVec (I := I) u)) x :=
        (extendVec_contMDiff (I := I) u x).mdifferentiableAt (by simp)
      have h1 := (cConnection g).hom_apply (CovariantDerivative.trivial ℝ) hΩx hUx b
      have h2 := g.leviCivitaConnection.hom_apply (CovariantDerivative.trivial ℝ) hΩx hUx b
      rw [CovariantDerivative.trivial_apply] at h1 h2
      have hcb := congr($((cConnection_apply_of_mdiffAt g) hUx) b)
      rw [g.weylConnection_apply] at hcb
      rw [extendVec_apply_self] at h1 h2 hcb
      rw [extendCovec_apply_self] at h1 h2
      rw [hcb, map_sub] at h1
      have hsymm_ct : g.conformalTransitionTensor (lambdaForm g) x u b =
          g.conformalTransitionTensor (lambdaForm g) x b u := by
        simp only [conformalTransitionTensor_apply, g.apply_comm x u b]; module
      rw [hsymm_ct] at h1
      have hsh : contravariantShiftOp g (p + q) 0 x b (α i) u =
          -(α i (g.conformalTransitionTensor (lambdaForm g) x b u)) := by
        simp [contravariantShiftOp]
      rw [_root_.sub_apply, hsh]
      linarith
    have hsub1 : ∀ (η₁ η₂ : TangentSpace I x →L[ℝ] ℝ),
        K x (Function.update α i (η₁ - η₂)) v =
          K x (Function.update α i η₁) v - K x (Function.update α i η₂) v := by
      intro η₁ η₂
      rw [sub_eq_add_neg, hK_lin₁, hK_neg₁, sub_eq_add_neg]
    rw [hhom, hsub1]
  have hsum₂ :
      (∑ j : Fin q,
        K x α (Function.update v j (g.leviCivitaConnection (extendVec (I := I) (v j)) x b))) -
      (∑ j : Fin q,
        K x α (Function.update v j (covariantShiftOp g (p + q) 0 x b (v j)))) =
      ∑ j : Fin q,
        K x α (Function.update v j ((cConnection g) (extendVec (I := I) (v j)) x b)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hVj : MDiffAt (T% (extendVec (I := I) (v j))) x :=
      (extendVec_contMDiff (I := I) (v j) x).mdifferentiableAt (by simp)
    have hc := congr($((cConnection_apply_of_mdiffAt g) hVj) b)
    rw [g.weylConnection_apply, extendVec_apply_self] at hc
    have hsymm_ct : g.conformalTransitionTensor (lambdaForm g) x (v j) b =
        g.conformalTransitionTensor (lambdaForm g) x b (v j) := by
      simp only [conformalTransitionTensor_apply, g.apply_comm x (v j) b]; module
    have hshift : covariantShiftOp g (p + q) 0 x b (v j) =
        g.conformalTransitionTensor (lambdaForm g) x b (v j) := by
      simp [covariantShiftOp_def]
    have hsub2 : ∀ (u₁ u₂ : TangentSpace I x),
        K x α (Function.update v j (u₁ - u₂)) =
          K x α (Function.update v j u₁) - K x α (Function.update v j u₂) := by
      intro u₁ u₂
      rw [sub_eq_add_neg, hK_lin₂, hK_neg₂, sub_eq_add_neg]
    rw [hshift, hc, hsymm_ct, hsub2]
  rw [mixedConformalDiff_apply, covDerivTensor_def, covDerivTensor_def]
  linarith

/-- **Repaired Theorem 2**: in dimension `4`, for every `(p, q)` with
`p + q ≠ 0` and every weight `s ∈ ℤ`, at any point `x` where `(Θ^2 g₀).weylScalar x ≠ 0`, if
`K₀ =ᶠ[𝓝 x] Θ^s K` is `(p, q)`-multilinear at `x`, then
`D_{g₀}^{s,(p,q)} K₀(x) = Θ(x)^s D_{Θ^2 g₀}^{s,(p,q)} K(x)`. -/
theorem mixedConformalDiff_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) {p q : ℕ} (hpq : p + q ≠ 0) (s : ℤ)
    {K₀ K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ}
    {x : M} (hW : (g₀.conformalScale Θ hΘ hΘ_pos).weylScalar x ≠ 0)
    (b : TangentSpace I x)
    (α : Fin p → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x)
    (hK_mdiff : MDiffAt (fun y ↦ K y (fun i ↦ extendCovec (I := I) (α i) y)
      (fun j ↦ extendVec (I := I) (v j) y)) x)
    (hK_lin₁ : ∀ (i : Fin p) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (η₁ η₂ : TangentSpace I x →L[ℝ] ℝ),
      K x (Function.update β i (η₁ + η₂)) w =
        K x (Function.update β i η₁) w + K x (Function.update β i η₂) w)
    (hK_neg₁ : ∀ (i : Fin p) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (η : TangentSpace I x →L[ℝ] ℝ),
      K x (Function.update β i (-η)) w = -K x (Function.update β i η) w)
    (hK_smul₁ : ∀ (i : Fin p) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (c : ℝ) (η : TangentSpace I x →L[ℝ] ℝ),
      K x (Function.update β i (c • η)) w = c * K x (Function.update β i η) w)
    (hK_lin₂ : ∀ (j : Fin q) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (u₁ u₂ : TangentSpace I x),
      K x β (Function.update w j (u₁ + u₂)) =
        K x β (Function.update w j u₁) + K x β (Function.update w j u₂))
    (hK_smul₂ : ∀ (j : Fin q) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (w : Fin q → TangentSpace I x) (c : ℝ) (u : TangentSpace I x),
      K x β (Function.update w j (c • u)) = c * K x β (Function.update w j u))
    (hK_cov : ∀ᶠ y in 𝓝 x, ∀ β w, K₀ y β w = Θ y ^ s * K y β w) :
    mixedConformalDiff g₀ s K₀ x b α v =
      Θ x ^ s * mixedConformalDiff (g₀.conformalScale Θ hΘ hΘ_pos) s K x b α v := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ
  have hpq' : ((p + q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpq
  have hpq'' : (p : ℝ) + (q : ℝ) ≠ 0 := by exact_mod_cast hpq
  have hK₀x : K₀ x = fun β w ↦ Θ x ^ s * K x β w :=
    funext fun β ↦ funext fun w ↦ hK_cov.self_of_nhds β w
  rw [mixedConformalDiff_apply, mixedConformalDiff_apply,
    covDerivTensor_conformalScale g₀ Θ hΘ hΘ_pos s b α v hK_mdiff hK_lin₁ hK_neg₁ hK_lin₂ hK_cov]
  simp only [hK₀x, ← Finset.mul_sum]
  have hshift₁ :
      ∑ i : Fin p, K x (Function.update α i (contravariantShiftOp g (p + q) s x b (α i))) v =
      (∑ i : Fin p, K x (Function.update α i (contravariantShiftOp g₀ (p + q) s x b (α i))) v) +
        (p : ℝ) * (((s : ℝ) / ((p + q : ℕ) : ℝ)) * Υ x b) * K x α v -
        ∑ i : Fin p, K x (Function.update α i
          ((α i).comp (g₀.conformalTransitionTensor Υ x b))) v := by
    have hterm (i : Fin p) :
        K x (Function.update α i (contravariantShiftOp g (p + q) s x b (α i))) v =
          K x (Function.update α i (contravariantShiftOp g₀ (p + q) s x b (α i))) v +
            (((s : ℝ) / ((p + q : ℕ) : ℝ)) * Υ x b) * K x α v -
            K x (Function.update α i ((α i).comp (g₀.conformalTransitionTensor Υ x b))) v := by
      have hdecomp : contravariantShiftOp g (p + q) s x b (α i) =
          contravariantShiftOp g₀ (p + q) s x b (α i) +
            (((s : ℝ) / ((p + q : ℕ) : ℝ)) * Υ x b) • (α i) -
            (α i).comp (g₀.conformalTransitionTensor Υ x b) := by
        ext u
        exact contravariantShiftOp_conformalScale g₀ Θ hΘ hΘ_pos hdim (p + q) s hW b (α i) u
      rw [hdecomp, sub_eq_add_neg, hK_lin₁, hK_lin₁, hK_smul₁, hK_neg₁, Function.update_eq_self]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hshift₂ :
      ∑ j : Fin q, K x α (Function.update v j (covariantShiftOp g (p + q) s x b (v j))) =
      (∑ j : Fin q, K x α (Function.update v j (covariantShiftOp g₀ (p + q) s x b (v j)))) +
        (q : ℝ) * (((s : ℝ) / ((p + q : ℕ) : ℝ)) * Υ x b) * K x α v +
        ∑ j : Fin q, K x α (Function.update v j (g₀.conformalTransitionTensor Υ x b (v j))) := by
    have hterm (j : Fin q) :
        K x α (Function.update v j (covariantShiftOp g (p + q) s x b (v j))) =
          K x α (Function.update v j (covariantShiftOp g₀ (p + q) s x b (v j))) +
            (((s : ℝ) / ((p + q : ℕ) : ℝ)) * Υ x b) * K x α v +
            K x α (Function.update v j (g₀.conformalTransitionTensor Υ x b (v j))) := by
      rw [covariantShiftOp_conformalScale g₀ Θ hΘ hΘ_pos hdim (p + q) s hW b (v j),
        hK_lin₂, hK_lin₂, hK_smul₂, Function.update_eq_self]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcancel :
      (p : ℝ) * (((s : ℝ) / ((p + q : ℕ) : ℝ)) * Υ x b) +
        (q : ℝ) * (((s : ℝ) / ((p + q : ℕ) : ℝ)) * Υ x b) =
      (s : ℝ) * Υ x b := by
    push_cast; field_simp
  dsimp only [g, Υ] at hshift₁ hshift₂ ⊢
  rw [hshift₁, hshift₂]
  have hlin :
      Θ x ^ s *
          (covDerivTensor (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection K x b α v +
            (s : ℝ) * logDerivForm (I := I) Θ x b * K x α v -
            ∑ i : Fin p, K x (Function.update α i
              ((α i).comp (g₀.conformalTransitionTensor (logDerivForm (I := I) Θ) x b))) v +
            ∑ j : Fin q, K x α (Function.update v j
              (g₀.conformalTransitionTensor (logDerivForm (I := I) Θ) x b (v j)))) +
        Θ x ^ s *
          ∑ i : Fin p, K x (Function.update α i (contravariantShiftOp g₀ (p + q) s x b (α i))) v +
        Θ x ^ s *
          ∑ j : Fin q, K x α (Function.update v j (covariantShiftOp g₀ (p + q) s x b (v j))) =
      Θ x ^ s *
          (covDerivTensor (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection K x b α v +
            (∑ i : Fin p,
                K x (Function.update α i (contravariantShiftOp g₀ (p + q) s x b (α i))) v +
              (p : ℝ) * (((s : ℝ) / ((p + q : ℕ) : ℝ)) * logDerivForm (I := I) Θ x b) * K x α v -
              ∑ i : Fin p, K x (Function.update α i
                ((α i).comp (g₀.conformalTransitionTensor (logDerivForm (I := I) Θ) x b))) v) +
            (∑ j : Fin q, K x α (Function.update v j (covariantShiftOp g₀ (p + q) s x b (v j))) +
              (q : ℝ) * (((s : ℝ) / ((p + q : ℕ) : ℝ)) * logDerivForm (I := I) Θ x b) * K x α v +
              ∑ j : Fin q, K x α (Function.update v j
                (g₀.conformalTransitionTensor (logDerivForm (I := I) Θ) x b (v j)))) -
            ((p : ℝ) * (((s : ℝ) / ((p + q : ℕ) : ℝ)) * logDerivForm (I := I) Θ x b) +
              (q : ℝ) * (((s : ℝ) / ((p + q : ℕ) : ℝ)) * logDerivForm (I := I) Θ x b) -
              (s : ℝ) * logDerivForm (I := I) Θ x b) * K x α v) := by
    ring
  rw [hlin, hcancel, sub_self, zero_mul, sub_zero]

/-- **Conformal covariance of `contravariantConformalDiff`**:
in dimension `4`, when `p ≠ 0` and `(Θ^2 g₀).weylScalar x ≠ 0`, if `K₀ =ᶠ[𝓝 x] Θ^s K` is
`Fin p`-multilinear at `x`, then `D_{g₀}^{s,(p,0)} K₀(x) = Θ(x)^s D_{Θ^2 g₀}^{s,(p,0)} K(x)`. -/
theorem contravariantConformalDiff_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) {p : ℕ} (hp : p ≠ 0) (s : ℤ)
    {K₀ K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → ℝ} {x : M}
    (hW : (g₀.conformalScale Θ hΘ hΘ_pos).weylScalar x ≠ 0)
    (b : TangentSpace I x) (α : Fin p → TangentSpace I x →L[ℝ] ℝ)
    (hK_mdiff : MDiffAt (fun y ↦ K y (fun i ↦ extendCovec (I := I) (α i) y)) x)
    (hK_lin : ∀ (i : Fin p) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (η₁ η₂ : TangentSpace I x →L[ℝ] ℝ),
      K x (Function.update β i (η₁ + η₂)) =
        K x (Function.update β i η₁) + K x (Function.update β i η₂))
    (hK_neg : ∀ (i : Fin p) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (η : TangentSpace I x →L[ℝ] ℝ),
      K x (Function.update β i (-η)) = -K x (Function.update β i η))
    (hK_smul : ∀ (i : Fin p) (β : Fin p → TangentSpace I x →L[ℝ] ℝ)
      (c : ℝ) (η : TangentSpace I x →L[ℝ] ℝ),
      K x (Function.update β i (c • η)) = c * K x (Function.update β i η))
    (hK_cov : ∀ᶠ y in 𝓝 x, ∀ β, K₀ y β = Θ y ^ s * K y β) :
    contravariantConformalDiff g₀ s K₀ x b α =
      Θ x ^ s * contravariantConformalDiff (g₀.conformalScale Θ hΘ hΘ_pos) s K x b α := by
  have h := mixedConformalDiff_conformalScale (q := 0) g₀ Θ hΘ hΘ_pos hdim (by omega) s hW b α
    Fin.elim0 hK_mdiff
    (fun i β _ η₁ η₂ ↦ hK_lin i β η₁ η₂)
    (fun i β _ η ↦ hK_neg i β η)
    (fun i β _ c η ↦ hK_smul i β c η)
    (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    (hK_cov.mono fun y hy β _ ↦ hy β)
  rw [mixedConformalDiff_zero_right, mixedConformalDiff_zero_right] at h
  exact h

end TensorConformalDiff

/-! ### 3. Counterexample to Literal Equations (28) and (30)–(32) for Mixed Tensors -/

section MixedCounterexample

/-- The `(1, 1)` metric concomitant `K_g(x)(α, v) = (C · C)_g(x) α_0(v_0)`, which is conformally
covariant of weight `s = 4` in dimension `4`. -/
def weylScalarKronecker11
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (α : Fin 1 → TangentSpace I x →L[ℝ] ℝ) (v : Fin 1 → TangentSpace I x) : ℝ :=
  g.weylScalar x * α 0 (v 0)

theorem weylScalarKronecker11_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (α : Fin 1 → TangentSpace I x →L[ℝ] ℝ) (v : Fin 1 → TangentSpace I x) :
    weylScalarKronecker11 g x α v = g.weylScalar x * α 0 (v 0) := by rfl

/-- In dimension `4`, `weylScalarKronecker11` is conformally covariant of weight `4`:
`weylScalarKronecker11 g₀ x α v = Θ(x)^4 * weylScalarKronecker11 (Θ^2 g₀) x α v`. -/
theorem weylScalarKronecker11_conformalScale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) (x : M)
    (α : Fin 1 → TangentSpace I x →L[ℝ] ℝ) (v : Fin 1 → TangentSpace I x) :
    weylScalarKronecker11 g₀ x α v =
      Θ x ^ (4 : ℤ) * weylScalarKronecker11 (g₀.conformalScale Θ hΘ hΘ_pos) x α v := by
  simp only [weylScalarKronecker11_apply, zpow_ofNat,
    g₀.weylScalar_conformalScale Θ hΘ hΘ_pos (by omega) x]
  ring

/-- **Counterexample to the literal `(1, 1)` formula in Equations (28) and (30)–(32)**:
on the curved 4D Lorentzian Weyl-nondegenerate spacetime `g = conformalAds2H2Metric = e^{2 x_0} g₀`
(`g₀ = ads2H2Metric 1 1`), the weight-`4` concomitant `K = weylScalarKronecker11` satisfies
`K_{g₀} = Θ^4 K_g` (`Θ(x) = e^{x_0}`), yet at `x = 0` along `e₀`,
`paperMixedConformalDiff g₀ 4 (weylScalarKronecker11 g₀) 0 e₀ ![dx₀] ![e₀] = 0`, whereas
`Θ(0)^4 * paperMixedConformalDiff g 4 (weylScalarKronecker11 g) 0 e₀ ![dx₀] ![e₀] = 4 W₀ ≠ 0`. -/
theorem not_paperMixedConformalDiff_conformalScale_weylScalarKronecker11 :
    let g₀ := ads2H2Metric 1 1
    let Θ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.exp (EuclideanSpace.proj (0 : Fin 4) x)
    let hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ :=
      ((EuclideanSpace.proj (0 : Fin 4)).contDiff.exp).contMDiff
    let hΘ_pos : ∀ y, 0 < Θ y := fun y ↦ Real.exp_pos (EuclideanSpace.proj (0 : Fin 4) y)
    let g := g₀.conformalScale Θ hΘ hΘ_pos
    let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4)) :=
      EuclideanSpace.single (0 : Fin 4) 1
    let dx₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ :=
      EuclideanSpace.proj (0 : Fin 4)
    paperMixedConformalDiff g₀ 4 (weylScalarKronecker11 g₀) 0 e₀ ![dx₀] ![e₀] ≠
      Θ 0 ^ (4 : ℤ) * paperMixedConformalDiff g 4 (weylScalarKronecker11 g) 0 e₀ ![dx₀] ![e₀] := by
  intro g₀ Θ hΘ hΘ_pos g e₀ dx₀
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hW_pos : 0 < g₀.weylScalar 0 := by
    rw [ContMDiffNondegenerateMetric.weylScalar_def, weylQuadScalar_ads2H2Metric_one_one]
    norm_num
  have hW_ne : g.weylScalar 0 ≠ 0 := by
    have h := g₀.weylScalar_conformalScale Θ hΘ hΘ_pos (by omega) 0
    have hΘ₀ : Θ 0 = 1 := by simp [Θ]
    rw [hΘ₀, one_pow, one_mul] at h
    rw [← h]; exact hW_pos.ne'
  have hmdiff_ext :
      MDiffAt (fun y ↦ weylScalarKronecker11 g y
        (fun i ↦ extendCovec (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (![dx₀] i) y)
        (fun j ↦ extendVec (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (![e₀] j) y)) 0 := by
    have hWS : MDiffAt g.weylScalar 0 := (g.contMDiff_weylScalar 0).mdifferentiableAt (by simp)
    have hΩx := ((extendCovec_contMDiff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (![dx₀] 0))
      0).mdifferentiableAt (by simp)
    have hVx : MDiffAt (T% (extendVec (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (![e₀] 0))) 0 :=
      (extendVec_contMDiff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (![e₀] 0) 0).mdifferentiableAt
        (by simp)
    have hev : MDiffAt (fun y ↦
        (extendCovec (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (![dx₀] 0) y)
          (extendVec (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (![e₀] 0) y)) 0 := by
      simpa [mdifferentiableAt_section] using hΩx.clm_bundle_apply hVx
    exact hWS.mul hev
  -- Repaired `mixedConformalDiff` holds with equality for `s = 4`, `(p, q) = (1, 1)`
  have hrep := mixedConformalDiff_conformalScale (p := 1) (q := 1)
    g₀ Θ hΘ hΘ_pos hdim (by decide) 4 hW_ne e₀ ![dx₀] ![e₀] hmdiff_ext
    (fun i β w η₁ η₂ ↦ by fin_cases i; simp [weylScalarKronecker11_apply, mul_add])
    (fun i β w η ↦ by fin_cases i; simp [weylScalarKronecker11_apply])
    (fun i β w c η ↦ by fin_cases i; simp [weylScalarKronecker11_apply]; ring)
    (fun j β w u₁ u₂ ↦ by fin_cases j; simp [weylScalarKronecker11_apply, mul_add])
    (fun j β w c u ↦ by fin_cases j; simp [weylScalarKronecker11_apply]; ring)
    (Eventually.of_forall fun y β w ↦
      weylScalarKronecker11_conformalScale g₀ Θ hΘ hΘ_pos hdim y β w)
  -- Compare `paperMixedConformalDiff` vs `mixedConformalDiff` on `g₀` and `g`
  have hΛ₀ : (lambdaForm g₀) 0 = 0 := lambdaForm_ads2H2Metric_eq_zero 1 1 0
  have hdiff₀ : paperMixedConformalDiff g₀ 4 (weylScalarKronecker11 g₀) 0 e₀ ![dx₀] ![e₀] =
      mixedConformalDiff g₀ 4 (weylScalarKronecker11 g₀) 0 e₀ ![dx₀] ![e₀] := by
    have hc1 : contravariantShiftOp g₀ 1 4 0 e₀ dx₀ = 0 := by
      ext u; simp [contravariantShiftOp_apply, conformalTransitionTensor_apply, hΛ₀]
    have hc2 : contravariantShiftOp g₀ 2 4 0 e₀ dx₀ = 0 := by
      ext u; simp [contravariantShiftOp_apply, conformalTransitionTensor_apply, hΛ₀]
    simp [paperMixedConformalDiff_apply, mixedConformalDiff_apply, hc1, hc2,
      covariantShiftOp_def, conformalTransitionTensor_apply, hΛ₀]
  have hΛg_e₀ : (lambdaForm g) 0 e₀ = 1 := by
    have hg_eq : g = conformalAds2H2Metric := conformalAds2H2Metric_def.symm
    rw [hg_eq, lambdaForm_conformalAds2H2Metric_apply]
    simp
  have hdiff_g : paperMixedConformalDiff g 4 (weylScalarKronecker11 g) 0 e₀ ![dx₀] ![e₀] =
      mixedConformalDiff g 4 (weylScalarKronecker11 g) 0 e₀ ![dx₀] ![e₀] +
        4 * weylScalarKronecker11 g 0 ![dx₀] ![e₀] := by
    rw [paperMixedConformalDiff_apply, mixedConformalDiff_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Function.update_self, weylScalarKronecker11_apply, contravariantShiftOp_apply,
      covariantShiftOp_def, map_add, map_smul, smul_eq_mul, hΛg_e₀]
    norm_num; ring
  have hΘ₀ : Θ 0 = 1 := by simp [Θ]
  have hK_val : weylScalarKronecker11 g 0 ![dx₀] ![e₀] = g₀.weylScalar 0 := by
    have h := weylScalarKronecker11_conformalScale g₀ Θ hΘ hΘ_pos hdim 0 ![dx₀] ![e₀]
    rw [hΘ₀, one_zpow, one_mul] at h
    have hdx_e₀ : (![dx₀] 0) (![e₀] 0) = 1 := by
      change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp 0 = 1
      simp
    simp only [weylScalarKronecker11_apply, hdx_e₀, mul_one] at h ⊢
    exact h.symm
  rw [hdiff₀, hdiff_g, hrep, hΘ₀, one_zpow, one_mul, hK_val]
  linarith

end MixedCounterexample

end

end Papers.arxiv_2409_17949
