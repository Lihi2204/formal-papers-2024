module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05291.WilsonDiracOctants
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Three-Dimensional Wilson–Dirac Divergence Primitive and Shell Flux

Formalization of the exact three-dimensional divergence primitive and cubic shell Stokes reduction
for the folded octant integrand of $g_0(k_x, k_y, k_z)$ from Section III (`arXiv:2403.05291v3`,
"Model calculation"):
1. Radial norm `rho3`, shifted mass term `wOct`, primitive phase `octantPhi`, and flux component
   `octantFluxComp` with divergence identity $\sum_{i=1}^3 \partial_i F_i = \text{octantIntegrand}$.
2. Face flux integrals (`faceFluxX`, `faceFluxY`, `faceFluxZ`), coordinate permutation identities,
   and exact shell-set Stokes formula `integral_shellSet_eq_fluxDiff`.

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix MeasureTheory Set
open scoped Real

/-! #### Exact 3D Divergence Primitive and Shell-Flux Stokes Reduction -/

/-- Euclidean norm $\rho(u_x, u_y, u_z) = \sqrt{u_x^2 + u_y^2 + u_z^2}$ in sine coordinates. -/
noncomputable def rho3 (ux uy uz : ℝ) : ℝ :=
  Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2)

theorem rho3_def (ux uy uz : ℝ) :
    rho3 ux uy uz = Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2) := by rfl

/-- Shifted mass parameter $w(u_x, u_y, u_z) = m + \sum_{i=1}^3 s_i \sqrt{1 - u_i^2}$ in octant
`(s₁, s₂, s₃)`. -/
noncomputable def wOct (m s₁ s₂ s₃ ux uy uz : ℝ) : ℝ :=
  m + s₁ * Real.sqrt (1 - ux ^ 2) + s₂ * Real.sqrt (1 - uy ^ 2) + s₃ * Real.sqrt (1 - uz ^ 2)

theorem wOct_def (m s₁ s₂ s₃ ux uy uz : ℝ) :
    wOct m s₁ s₂ s₃ ux uy uz =
      m + s₁ * Real.sqrt (1 - ux ^ 2) + s₂ * Real.sqrt (1 - uy ^ 2) +
        s₃ * Real.sqrt (1 - uz ^ 2) := by rfl

/-- Primitive phase angle function $\varphi(t, m, s, u)$ appearing in the 3D divergence
primitive. -/
noncomputable def octantPhi (t m s₁ s₂ s₃ ux uy uz : ℝ) : ℝ :=
  let w := wOct m s₁ s₂ s₃ ux uy uz
  let ρ := rho3 ux uy uz
  Real.arctan (w / (|t| * ρ)) + (|t| * ρ * w) / (w ^ 2 + t ^ 2 * ρ ^ 2)

theorem octantPhi_def (t m s₁ s₂ s₃ ux uy uz : ℝ) :
    octantPhi t m s₁ s₂ s₃ ux uy uz =
      let w := wOct m s₁ s₂ s₃ ux uy uz
      let ρ := rho3 ux uy uz
      Real.arctan (w / (|t| * ρ)) + (|t| * ρ * w) / (w ^ 2 + t ^ 2 * ρ ^ 2) := by rfl

/-- Component of the 3D divergence vector field whose divergence equals `octantIntegrand`. -/
noncomputable def octantFluxComp (t m s₁ s₂ s₃ ux uy uz comp : ℝ) : ℝ :=
  -(Real.sign t / (4 * Real.pi ^ 2)) * octantPhi t m s₁ s₂ s₃ ux uy uz *
    (comp / rho3 ux uy uz ^ 3)

theorem octantFluxComp_def (t m s₁ s₂ s₃ ux uy uz comp : ℝ) :
    octantFluxComp t m s₁ s₂ s₃ ux uy uz comp =
      -(Real.sign t / (4 * Real.pi ^ 2)) * octantPhi t m s₁ s₂ s₃ ux uy uz *
        (comp / rho3 ux uy uz ^ 3) := by rfl

private noncomputable def octantFluxDeriv1 (t m s₁ s₂ s₃ x y z : ℝ) : ℝ :=
  let w := wOct m s₁ s₂ s₃ x y z
  let ρ := rho3 x y z
  let D := w ^ 2 + t ^ 2 * ρ ^ 2
  (-(Real.sign t / (4 * Real.pi ^ 2))) *
    ((-2 * |t| ^ 3 * x * ρ / D ^ 2 * (s₁ * ρ ^ 2 / Real.sqrt (1 - x ^ 2) + w)) *
        (x / ρ ^ 3) +
      octantPhi t m s₁ s₂ s₃ x y z * ((ρ ^ 2 - 3 * x ^ 2) / ρ ^ 5))

private lemma hasDerivAt_octantFluxComp_fst {t m s₁ s₂ s₃ x y z : ℝ}
    (ht : t ≠ 0) (hx : x ∈ Ioo (-1) 1) (hrho_sq : 0 < x ^ 2 + y ^ 2 + z ^ 2)
    (hD : 0 < wOct m s₁ s₂ s₃ x y z ^ 2 + t ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)) :
    HasDerivAt (fun x' ↦ octantFluxComp t m s₁ s₂ s₃ x' y z x')
      (octantFluxDeriv1 t m s₁ s₂ s₃ x y z) x := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hrho_pos : 0 < rho3 x y z := Real.sqrt_pos.mpr hrho_sq
  have hsq_rho : rho3 x y z ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hrho_sq.le
  have hsq_1x : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
  have habs_t : |t| ^ 2 = t ^ 2 := sq_abs t
  have hD_pos : 0 < wOct m s₁ s₂ s₃ x y z ^ 2 + t ^ 2 * rho3 x y z ^ 2 := by rwa [hsq_rho]
  have hrho_deriv : HasDerivAt (fun x' ↦ rho3 x' y z) (x / rho3 x y z) x := by
    refine (((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const (z ^ 2)).sqrt
      hrho_sq.ne' |>.congr_deriv ?_
    simp only [rho3, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hrho_pos.ne']
  have h1 : HasDerivAt (fun x' : ℝ ↦ 1 - x' ^ 2) (0 - 2 * x) x := by
    refine ((hasDerivAt_pow 2 x).const_sub (1 : ℝ)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hw_deriv : HasDerivAt (fun x' ↦ wOct m s₁ s₂ s₃ x' y z)
      (-s₁ * x / Real.sqrt (1 - x ^ 2)) x := by
    refine (((((h1.sqrt h1x.ne').const_mul s₁).const_add m).add_const
      (s₂ * Real.sqrt (1 - y ^ 2))).add_const
      (s₃ * Real.sqrt (1 - z ^ 2))).congr_deriv ?_
    have hsx_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x
    field_simp [hsx_pos.ne']; ring
  set w := wOct m s₁ s₂ s₃ x y z; set ρ := rho3 x y z; set D := w ^ 2 + t ^ 2 * ρ ^ 2
  have htrho_ne : |t| * ρ ≠ 0 := mul_ne_zero (abs_ne_zero.mpr ht) hrho_pos.ne'
  have hξ := hw_deriv.div (hrho_deriv.const_mul |t|) htrho_ne
  have hatan := (Real.hasDerivAt_arctan (w / (|t| * ρ))).comp x hξ
  have hnum := (hrho_deriv.const_mul |t|).mul hw_deriv
  have hden : HasDerivAt (fun x' ↦ wOct m s₁ s₂ s₃ x' y z ^ 2 + t ^ 2 * rho3 x' y z ^ 2)
      (2 * w * (-s₁ * x / Real.sqrt (1 - x ^ 2)) + t ^ 2 * (2 * ρ * (x / ρ))) x := by
    refine ((hw_deriv.pow 2).add ((hrho_deriv.pow 2).const_mul (t ^ 2))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hrat := hnum.div hden hD_pos.ne'
  have hsx_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
  have hatan' : HasDerivAt (fun x' ↦ Real.arctan (wOct m s₁ s₂ s₃ x' y z / (|t| * rho3 x' y z)))
      ((-s₁ * x / Real.sqrt (1 - x ^ 2) * (|t| * ρ) - w * (|t| * (x / ρ))) / D) x := by
    refine hatan.congr_deriv ?_
    have h1ξ : 1 + (w / (|t| * ρ)) ^ 2 = D / (|t| * ρ) ^ 2 := by
      field_simp [htrho_ne]; dsimp only [D]; rw [habs_t]; ring
    rw [h1ξ]; dsimp only [w, ρ]; field_simp [htrho_ne, hD_pos.ne', hrho_pos.ne']
  have hphi : HasDerivAt (fun x' ↦ octantPhi t m s₁ s₂ s₃ x' y z)
      (-2 * |t| ^ 3 * x * ρ / D ^ 2 * (s₁ * ρ ^ 2 / Real.sqrt (1 - x ^ 2) + w)) x := by
    refine (hatan'.add hrat).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    change ((-s₁ * x / Real.sqrt (1 - x ^ 2) * (|t| * ρ) - w * (|t| * (x / ρ))) / D +
      ((|t| * (x / ρ) * w + |t| * ρ * (-s₁ * x / Real.sqrt (1 - x ^ 2))) * D -
        (|t| * ρ * w) * (2 * w * (-s₁ * x / Real.sqrt (1 - x ^ 2)) + t ^ 2 * (2 * ρ * (x / ρ)))) /
        D ^ 2) = _
    field_simp [htrho_ne, hsx_ne, hD_pos.ne', hrho_pos.ne']
    rw [habs_t]; dsimp only [D]; ring
  have hvec : HasDerivAt (fun x' ↦ x' / rho3 x' y z ^ 3) ((ρ ^ 2 - 3 * x ^ 2) / ρ ^ 5) x := by
    refine ((hasDerivAt_id x).div (hrho_deriv.pow 3) (pow_ne_zero 3 hrho_pos.ne')).congr_deriv ?_
    dsimp only [id_eq, Pi.pow_apply]
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    change (1 * ρ ^ 3 - x * (3 * ρ ^ 2 * (x / ρ))) / (ρ ^ 3) ^ 2 = (ρ ^ 2 - 3 * x ^ 2) / ρ ^ 5
    field_simp [hrho_pos.ne']
  have hfun : (fun x' ↦ octantFluxComp t m s₁ s₂ s₃ x' y z x') =
      fun x' ↦ (-(Real.sign t / (4 * Real.pi ^ 2))) *
        (octantPhi t m s₁ s₂ s₃ x' y z * (x' / rho3 x' y z ^ 3)) := by
    ext x'; simp only [octantFluxComp, mul_assoc]
  rw [hfun]
  refine ((hphi.mul hvec).const_mul (-(Real.sign t / (4 * Real.pi ^ 2)))).congr_deriv ?_
  simp only [octantFluxDeriv1, w, ρ, D]

private lemma octantFluxDeriv_sum_eq {t m s₁ s₂ s₃ x y z : ℝ}
    (ht : t ≠ 0) (hx : x ∈ Ioo (-1) 1) (hy : y ∈ Ioo (-1) 1) (hz : z ∈ Ioo (-1) 1)
    (hrho_sq : 0 < x ^ 2 + y ^ 2 + z ^ 2)
    (hD : 0 < wOct m s₁ s₂ s₃ x y z ^ 2 + t ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)) :
    octantFluxDeriv1 t m s₁ s₂ s₃ x y z +
      octantFluxDeriv1 t m s₂ s₁ s₃ y x z +
      octantFluxDeriv1 t m s₃ s₁ s₂ z x y =
    octantIntegrand t m s₁ s₂ s₃ x y z := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hrho_pos : 0 < rho3 x y z := Real.sqrt_pos.mpr hrho_sq
  have hrho_yxz : rho3 y x z = rho3 x y z := by simp only [rho3]; congr 1; ring
  have hrho_zxy : rho3 z x y = rho3 x y z := by simp only [rho3]; congr 1; ring
  have hw_yxz : wOct m s₂ s₁ s₃ y x z = wOct m s₁ s₂ s₃ x y z := by simp only [wOct]; ring
  have hw_zxy : wOct m s₃ s₁ s₂ z x y = wOct m s₁ s₂ s₃ x y z := by simp only [wOct]; ring
  have hphi_yxz : octantPhi t m s₂ s₁ s₃ y x z = octantPhi t m s₁ s₂ s₃ x y z := by
    simp only [octantPhi, hrho_yxz, hw_yxz]
  have hphi_zxy : octantPhi t m s₃ s₁ s₂ z x y = octantPhi t m s₁ s₂ s₃ x y z := by
    simp only [octantPhi, hrho_zxy, hw_zxy]
  simp only [octantFluxDeriv1, octantIntegrand_def]
  rw [hrho_yxz, hrho_zxy, hw_yxz, hw_zxy, hphi_yxz, hphi_zxy]
  set w := wOct m s₁ s₂ s₃ x y z; set ρ := rho3 x y z; set D := w ^ 2 + t ^ 2 * ρ ^ 2
  have hsq_rho : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hrho_sq.le
  have hsq_1x : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
  have hsq_1y : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1y.le
  have hsq_1z : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z.le
  have hD_pos : 0 < D := by simp only [D, hsq_rho]; exact hD
  have hD_rhs : (m + s₁ * Real.sqrt (1 - x ^ 2) + s₂ * Real.sqrt (1 - y ^ 2) +
      s₃ * Real.sqrt (1 - z ^ 2)) ^ 2 + t ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) = D := by
    dsimp only [D, w, wOct]; rw [hsq_rho]
  rw [hD_rhs]
  have hsx_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
  have hsy_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1y).ne'
  have hsz_ne : Real.sqrt (1 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
  have hw_eq : w = m + s₁ * Real.sqrt (1 - x ^ 2) +
      s₂ * Real.sqrt (1 - y ^ 2) + s₃ * Real.sqrt (1 - z ^ 2) := rfl
  have ht_sign : Real.sign t * |t| = t := by
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
    · simp
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
  have ht3 : Real.sign t * |t| ^ 3 = t ^ 3 := by
    calc Real.sign t * |t| ^ 3 = (Real.sign t * |t|) * |t| ^ 2 := by ring
      _ = t * t ^ 2 := by rw [ht_sign, sq_abs]
      _ = t ^ 3 := by ring
  set sx := Real.sqrt (1 - x ^ 2); set sy := Real.sqrt (1 - y ^ 2); set sz := Real.sqrt (1 - z ^ 2)
  have hphi_zero :
      octantPhi t m s₁ s₂ s₃ x y z * ((ρ ^ 2 - 3 * x ^ 2) / ρ ^ 5) +
      octantPhi t m s₁ s₂ s₃ x y z * ((ρ ^ 2 - 3 * y ^ 2) / ρ ^ 5) +
      octantPhi t m s₁ s₂ s₃ x y z * ((ρ ^ 2 - 3 * z ^ 2) / ρ ^ 5) = 0 := by
    have hsum : (ρ ^ 2 - 3 * x ^ 2) + (ρ ^ 2 - 3 * y ^ 2) + (ρ ^ 2 - 3 * z ^ 2) = 0 := by
      rw [hsq_rho]; ring
    calc _ = octantPhi t m s₁ s₂ s₃ x y z *
          (((ρ ^ 2 - 3 * x ^ 2) + (ρ ^ 2 - 3 * y ^ 2) + (ρ ^ 2 - 3 * z ^ 2)) / ρ ^ 5) := by ring
      _ = 0 := by rw [hsum, zero_div, mul_zero]
  have hterm_x : s₁ * sx + s₁ * x ^ 2 / sx = s₁ / sx := by
    field_simp [hsx_ne]; linear_combination s₁ * hsq_1x
  have hterm_y : s₂ * sy + s₂ * y ^ 2 / sy = s₂ / sy := by
    field_simp [hsy_ne]; linear_combination s₂ * hsq_1y
  have hterm_z : s₃ * sz + s₃ * z ^ 2 / sz = s₃ / sz := by
    field_simp [hsz_ne]; linear_combination s₃ * hsq_1z
  have hnum_id :
      (-(Real.sign t / (4 * Real.pi ^ 2))) *
        ((-2 * |t| ^ 3 * x * ρ / D ^ 2 * (s₁ * ρ ^ 2 / sx + w)) * (x / ρ ^ 3)) +
      (-(Real.sign t / (4 * Real.pi ^ 2))) *
        ((-2 * |t| ^ 3 * y * ρ / D ^ 2 * (s₂ * ρ ^ 2 / sy + w)) * (y / ρ ^ 3)) +
      (-(Real.sign t / (4 * Real.pi ^ 2))) *
        ((-2 * |t| ^ 3 * z * ρ / D ^ 2 * (s₃ * ρ ^ 2 / sz + w)) * (z / ρ ^ 3)) =
      (t ^ 3 / (2 * Real.pi ^ 2)) * (m + s₁ / sx + s₂ / sy + s₃ / sz) / D ^ 2 := by
    have hmain :
        ((x ^ 2 * (s₁ * ρ ^ 2 / sx + w) + y ^ 2 * (s₂ * ρ ^ 2 / sy + w) +
          z ^ 2 * (s₃ * ρ ^ 2 / sz + w)) / ρ ^ 2) =
        m + s₁ / sx + s₂ / sy + s₃ / sz := by
      have hr : x ^ 2 + y ^ 2 + z ^ 2 = ρ ^ 2 := hsq_rho.symm
      calc _ = ((x ^ 2 + y ^ 2 + z ^ 2) * w +
            ρ ^ 2 * (s₁ * x ^ 2 / sx + s₂ * y ^ 2 / sy + s₃ * z ^ 2 / sz)) / ρ ^ 2 := by ring
        _ = (ρ ^ 2 * (w + s₁ * x ^ 2 / sx + s₂ * y ^ 2 / sy + s₃ * z ^ 2 / sz)) / ρ ^ 2 := by
            rw [hr]; ring
        _ = w + s₁ * x ^ 2 / sx + s₂ * y ^ 2 / sy + s₃ * z ^ 2 / sz := by
            field_simp [hrho_pos.ne']
        _ = m + (s₁ * sx + s₁ * x ^ 2 / sx) + (s₂ * sy + s₂ * y ^ 2 / sy) +
            (s₃ * sz + s₃ * z ^ 2 / sz) := by rw [hw_eq]; ring
        _ = m + s₁ / sx + s₂ / sy + s₃ / sz := by rw [hterm_x, hterm_y, hterm_z]
    calc _ = (Real.sign t * |t| ^ 3 / (2 * Real.pi ^ 2)) *
          ((x ^ 2 * (s₁ * ρ ^ 2 / sx + w) + y ^ 2 * (s₂ * ρ ^ 2 / sy + w) +
            z ^ 2 * (s₃ * ρ ^ 2 / sz + w)) / ρ ^ 2) / D ^ 2 := by
            field_simp [Real.pi_ne_zero, hD_pos.ne', hrho_pos.ne', hsx_ne, hsy_ne, hsz_ne]
            ring
      _ = (t ^ 3 / (2 * Real.pi ^ 2)) * (m + s₁ / sx + s₂ / sy + s₃ / sz) / D ^ 2 := by
            rw [ht3, hmain]
  calc _ = (-(Real.sign t / (4 * Real.pi ^ 2))) *
          ((-2 * |t| ^ 3 * x * ρ / D ^ 2 * (s₁ * ρ ^ 2 / sx + w)) * (x / ρ ^ 3)) +
        (-(Real.sign t / (4 * Real.pi ^ 2))) *
          ((-2 * |t| ^ 3 * y * ρ / D ^ 2 * (s₂ * ρ ^ 2 / sy + w)) * (y / ρ ^ 3)) +
        (-(Real.sign t / (4 * Real.pi ^ 2))) *
          ((-2 * |t| ^ 3 * z * ρ / D ^ 2 * (s₃ * ρ ^ 2 / sz + w)) * (z / ρ ^ 3)) +
        (-(Real.sign t / (4 * Real.pi ^ 2))) *
          (octantPhi t m s₁ s₂ s₃ x y z * ((ρ ^ 2 - 3 * x ^ 2) / ρ ^ 5) +
           octantPhi t m s₁ s₂ s₃ x y z * ((ρ ^ 2 - 3 * y ^ 2) / ρ ^ 5) +
           octantPhi t m s₁ s₂ s₃ x y z * ((ρ ^ 2 - 3 * z ^ 2) / ρ ^ 5)) := by ring
    _ = (t ^ 3 / (2 * Real.pi ^ 2)) * (m + s₁ / sx + s₂ / sy + s₃ / sz) / D ^ 2 := by
          rw [hphi_zero, mul_zero, add_zero, hnum_id]

private lemma intervalIntegral_swap_of_continuousOn {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, g x y) = ∫ y in a₂..b₂, ∫ x in a₁..b₁, g x y := by
  simp only [intervalIntegral.integral_of_le hab₁, intervalIntegral.integral_of_le hab₂,
    ← integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.integral_integral_swap ?_
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) volume :=
    hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint' : Integrable (Function.uncurry g)
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint
  exact hint'

private lemma continuousOn_intervalIntegral_of_continuousOn {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {s : Set X} (hs : IsCompact s) {c d : ℝ} (hcd : c ≤ d)
    {g : X → ℝ → ℝ} (hg : ContinuousOn (fun q : X × ℝ ↦ g q.1 q.2) (s ×ˢ Icc c d)) :
    ContinuousOn (fun x ↦ ∫ y in c..d, g x y) s := by
  intro x₀ hx₀
  obtain ⟨C, hC⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hconv (x : X) : (∫ y in c..d, g x y) = ∫ y in Icc c d, g x y := by
    rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  change Filter.Tendsto (fun x ↦ ∫ y in c..d, g x y) (nhdsWithin x₀ s)
    (nhds (∫ y in c..d, g x₀ y))
  simp_rw [hconv]
  have hs_lt : volume (Icc c d) < ⊤ := (isCompact_Icc (a := c) (b := d)).measure_lt_top
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := nhdsWithin x₀ s)
    (fun _ ↦ C) ?_ ?_ (integrableOn_const (hs := hs_lt.ne)) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hg.comp (f := fun y : ℝ ↦ (x, y)) (Continuous.continuousOn (continuous_const.prodMk
      continuous_id)) (fun y hy ↦ ⟨hx, hy⟩)).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun y hy ↦ hC (x, y) ⟨hx, hy⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    exact ((hg.comp (f := fun x : X ↦ (x, y)) (Continuous.continuousOn (continuous_id.prodMk
      continuous_const)) (fun x hx ↦ ⟨hx, hy⟩)) x₀ hx₀).tendsto

private lemma continuousOn_octantFluxDeriv1 {t m s₁ s₂ s₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ))
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1)
    (ha₁ : -1 < a₁) (hb₁ : b₁ < 1) (ha₂ : -1 < a₂) (hb₂ : b₂ < 1) (ha₃ : -1 < a₃) (hb₃ : b₃ < 1)
    (hrho : ∀ u ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃, 0 < u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) :
    ContinuousOn (fun u : ℝ × ℝ × ℝ ↦ octantFluxDeriv1 t m s₁ s₂ s₃ u.1 u.2.1 u.2.2)
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃) := by
  let K := Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃
  obtain ⟨c₀, hc₀, hmin⟩ := octantDenom_min_pos ht hm hs₁ hs₂ hs₃
  have hK_Q : K ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun u hu ↦
    ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
     ⟨by linarith [hu.2.1.1], by linarith [hu.2.1.2]⟩,
     ⟨by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩⟩
  have hD_ne : ∀ u ∈ K, (wOct m s₁ s₂ s₃ u.1 u.2.1 u.2.2 ^ 2 +
      t ^ 2 * rho3 u.1 u.2.1 u.2.2 ^ 2) ^ 2 ≠ 0 := fun u hu ↦ by
    simp only [rho3_def, wOct_def]
    rw [Real.sq_sqrt (hrho u hu).le]; exact (lt_of_lt_of_le hc₀ (hmin u (hK_Q hu))).ne'
  have hD1_ne : ∀ u ∈ K, wOct m s₁ s₂ s₃ u.1 u.2.1 u.2.2 ^ 2 +
      t ^ 2 * rho3 u.1 u.2.1 u.2.2 ^ 2 ≠ 0 := fun u hu ↦ by
    simp only [rho3_def]
    rw [Real.sq_sqrt (hrho u hu).le]
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_ne_zero ht) (hrho u hu))).ne'
  have hrho_ne : ∀ u ∈ K, rho3 u.1 u.2.1 u.2.2 ≠ 0 :=
    fun u hu ↦ (Real.sqrt_pos.mpr (hrho u hu)).ne'
  have hsx_ne : ∀ u ∈ K, Real.sqrt (1 - u.1 ^ 2) ≠ 0 :=
    fun u hu ↦ (Real.sqrt_pos.mpr (by nlinarith [hu.1.1, hu.1.2])).ne'
  have hx_cont : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦ u.1) K := continuous_fst.continuousOn
  have hy_cont : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦ u.2.1) K :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hz_cont : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦ u.2.2) K :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hsx_cont : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦ Real.sqrt (1 - u.1 ^ 2)) K :=
    (continuousOn_const.sub (hx_cont.pow 2)).sqrt
  have hsy_cont : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦ Real.sqrt (1 - u.2.1 ^ 2)) K :=
    (continuousOn_const.sub (hy_cont.pow 2)).sqrt
  have hsz_cont : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦ Real.sqrt (1 - u.2.2 ^ 2)) K :=
    (continuousOn_const.sub (hz_cont.pow 2)).sqrt
  have hw_cont : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦ wOct m s₁ s₂ s₃ u.1 u.2.1 u.2.2) K := by
    simp only [wOct_def]
    exact ((continuousOn_const.add (continuousOn_const.mul hsx_cont)).add
      (continuousOn_const.mul hsy_cont)).add (continuousOn_const.mul hsz_cont)
  have hrho_cont : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦ rho3 u.1 u.2.1 u.2.2) K := by
    simp only [rho3_def]
    exact (((hx_cont.pow 2).add (hy_cont.pow 2)).add (hz_cont.pow 2)).sqrt
  have hD_cont : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦
      wOct m s₁ s₂ s₃ u.1 u.2.1 u.2.2 ^ 2 + t ^ 2 * rho3 u.1 u.2.1 u.2.2 ^ 2) K :=
    (hw_cont.pow 2).add (continuousOn_const.mul (hrho_cont.pow 2))
  have hphi_cont : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦
      octantPhi t m s₁ s₂ s₃ u.1 u.2.1 u.2.2) K := by
    simp only [octantPhi_def]
    refine ContinuousOn.add ?_ ?_
    · exact Real.continuous_arctan.comp_continuousOn (hw_cont.div (continuousOn_const.mul hrho_cont)
        (fun u hu ↦ mul_ne_zero (abs_ne_zero.mpr ht) (hrho_ne u hu)))
    · exact ((continuousOn_const.mul hrho_cont).mul hw_cont).div hD_cont hD1_ne
  unfold octantFluxDeriv1
  refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
  · refine ContinuousOn.mul ?_ (hx_cont.div (hrho_cont.pow 3)
      (fun u hu ↦ pow_ne_zero 3 (hrho_ne u hu)))
    refine ContinuousOn.mul ?_
      (((continuousOn_const.mul (hrho_cont.pow 2)).div hsx_cont hsx_ne).add hw_cont)
    exact (((continuousOn_const.mul hx_cont).mul hrho_cont).div (hD_cont.pow 2) hD_ne)
  · exact hphi_cont.mul (((hrho_cont.pow 2).sub (continuousOn_const.mul (hx_cont.pow 2))).div
      (hrho_cont.pow 5) (fun u hu ↦ pow_ne_zero 5 (hrho_ne u hu)))

private lemma integral_box_div_eq {t m s₁ s₂ s₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ))
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1)
    (ha₁ : -1 < a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ < 1)
    (ha₂ : -1 < a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ < 1)
    (ha₃ : -1 < a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ < 1)
    (hrho : ∀ u ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃, 0 < u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) :
    (∫ u in Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃,
        octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2) =
      (∫ y in a₂..b₂, ∫ z in a₃..b₃,
        (octantFluxComp t m s₁ s₂ s₃ b₁ y z b₁ - octantFluxComp t m s₁ s₂ s₃ a₁ y z a₁)) +
      (∫ x in a₁..b₁, ∫ z in a₃..b₃,
        (octantFluxComp t m s₁ s₂ s₃ x b₂ z b₂ - octantFluxComp t m s₁ s₂ s₃ x a₂ z a₂)) +
      (∫ x in a₁..b₁, ∫ y in a₂..b₂,
        (octantFluxComp t m s₁ s₂ s₃ x y b₃ b₃ - octantFluxComp t m s₁ s₂ s₃ x y a₃ a₃)) := by
  let K := Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃
  let B := Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃
  obtain ⟨c₀, hc₀, hmin⟩ := octantDenom_min_pos ht hm hs₁ hs₂ hs₃
  have hK_Q : K ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun u hu ↦
    ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
     ⟨by linarith [hu.2.1.1], by linarith [hu.2.1.2]⟩,
     ⟨by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩⟩
  have hD_pos_of_K {x y z : ℝ} (hu : (x, y, z) ∈ K) :
      0 < wOct m s₁ s₂ s₃ x y z ^ 2 + t ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    have hsq := lt_of_lt_of_le hc₀ (hmin (x, y, z) (hK_Q hu))
    dsimp only at hsq
    have hnn : 0 ≤ wOct m s₁ s₂ s₃ x y z ^ 2 + t ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by positivity
    exact lt_of_le_of_ne hnn fun heq ↦ by
      dsimp only [wOct] at heq; rw [← heq] at hsq; norm_num at hsq
  have hcont1 := continuousOn_octantFluxDeriv1 ht hm hs₁ hs₂ hs₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hrho
  have hcont2 : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦
      octantFluxDeriv1 t m s₂ s₁ s₃ u.2.1 u.1 u.2.2) K :=
    (continuousOn_octantFluxDeriv1 ht hm hs₂ hs₁ hs₃ ha₂ hb₂ ha₁ hb₁ ha₃ hb₃
      (fun v hv ↦ by linarith [hrho (v.2.1, v.1, v.2.2) ⟨hv.2.1, hv.1, hv.2.2⟩])).comp
      (f := fun u : ℝ × ℝ × ℝ ↦ (u.2.1, u.1, u.2.2))
      (Continuous.continuousOn (by fun_prop)) (fun u hu ↦ ⟨hu.2.1, hu.1, hu.2.2⟩)
  have hcont3 : ContinuousOn (fun u : ℝ × ℝ × ℝ ↦
      octantFluxDeriv1 t m s₃ s₁ s₂ u.2.2 u.1 u.2.1) K :=
    (continuousOn_octantFluxDeriv1 ht hm hs₃ hs₁ hs₂ ha₃ hb₃ ha₁ hb₁ ha₂ hb₂
      (fun v hv ↦ by linarith [hrho (v.2.1, v.2.2, v.1) ⟨hv.2.1, hv.2.2, hv.1⟩])).comp
      (f := fun u : ℝ × ℝ × ℝ ↦ (u.2.2, u.1, u.2.1))
      (Continuous.continuousOn (by fun_prop)) (fun u hu ↦ ⟨hu.2.2, hu.1, hu.2.1⟩)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hint1_K := hcont1.integrableOn_compact (μ := volume) hK_comp
  have hint2_K := hcont2.integrableOn_compact (μ := volume) hK_comp
  have hint3_K := hcont3.integrableOn_compact (μ := volume) hK_comp
  have hB_K : B ⊆ K :=
    Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hcongr_B :
      (∫ u in B, octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2) =
      ∫ u in B, (octantFluxDeriv1 t m s₁ s₂ s₃ u.1 u.2.1 u.2.2 +
        octantFluxDeriv1 t m s₂ s₁ s₃ u.2.1 u.1 u.2.2 +
        octantFluxDeriv1 t m s₃ s₁ s₂ u.2.2 u.1 u.2.1) := by
    refine setIntegral_congr_fun
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)) fun u hu ↦ ?_
    have huK := hB_K hu
    exact (octantFluxDeriv_sum_eq ht ⟨by linarith [huK.1.1], by linarith [huK.1.2]⟩
      ⟨by linarith [huK.2.1.1], by linarith [huK.2.1.2]⟩
      ⟨by linarith [huK.2.2.1], by linarith [huK.2.2.2]⟩ (hrho u huK) (hD_pos_of_K huK)).symm
  rw [hcongr_B]
  have hi1 : Integrable (fun u : ℝ × ℝ × ℝ ↦ octantFluxDeriv1 t m s₁ s₂ s₃ u.1 u.2.1 u.2.2)
      (volume.restrict B) := hint1_K.mono_set hB_K
  have hi2 : Integrable (fun u : ℝ × ℝ × ℝ ↦ octantFluxDeriv1 t m s₂ s₁ s₃ u.2.1 u.1 u.2.2)
      (volume.restrict B) := hint2_K.mono_set hB_K
  have hi3 : Integrable (fun u : ℝ × ℝ × ℝ ↦ octantFluxDeriv1 t m s₃ s₁ s₂ u.2.2 u.1 u.2.1)
      (volume.restrict B) := hint3_K.mono_set hB_K
  have hi12 : Integrable (fun u : ℝ × ℝ × ℝ ↦ octantFluxDeriv1 t m s₁ s₂ s₃ u.1 u.2.1 u.2.2 +
      octantFluxDeriv1 t m s₂ s₁ s₃ u.2.1 u.1 u.2.2) (volume.restrict B) := hi1.add hi2
  rw [integral_add hi12 hi3, integral_add hi1 hi2]
  have hrest_K : volume.restrict K =
      (volume.restrict (Icc a₁ b₁)).prod
        ((volume.restrict (Icc a₂ b₂)).prod (volume.restrict (Icc a₃ b₃))) := by
    simp only [K, Measure.volume_eq_prod, Measure.prod_restrict]
  have hIoc_Icc (g : ℝ × ℝ × ℝ → ℝ) : (∫ u in B, g u) = ∫ u in K, g u := by
    have hae2 : (Ioc a₂ b₂ ×ˢ Ioc a₃ b₃ : Set (ℝ × ℝ)) =ᵐ[volume]
        (Icc a₂ b₂ ×ˢ Icc a₃ b₃ : Set (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc
    have hae3 : B =ᵐ[volume] K := by
      change (Ioc a₁ b₁ ×ˢ (Ioc a₂ b₂ ×ˢ Ioc a₃ b₃) : Set (ℝ × ℝ × ℝ)) =ᵐ[volume]
        (Icc a₁ b₁ ×ˢ (Icc a₂ b₂ ×ˢ Icc a₃ b₃) : Set (ℝ × ℝ × ℝ))
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc hae2
    rw [Measure.restrict_congr_set hae3]
  rw [hIoc_Icc, hIoc_Icc, hIoc_Icc]
  have hiter (g : ℝ × ℝ × ℝ → ℝ) (hg : IntegrableOn g K) :
      (∫ u in K, g u) = ∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, g (x, y, z) := by
    have hg' : Integrable g ((volume.restrict (Icc a₁ b₁)).prod
        ((volume.restrict (Icc a₂ b₂)).prod (volume.restrict (Icc a₃ b₃)))) := by
      unfold IntegrableOn at hg; rwa [hrest_K] at hg
    rw [hrest_K, MeasureTheory.integral_prod _ hg']
    have hcongr :
        (∫ x in Icc a₁ b₁, ∫ p : ℝ × ℝ, g (x, p)
            ∂(volume.restrict (Icc a₂ b₂)).prod (volume.restrict (Icc a₃ b₃))) =
        ∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, ∫ z in Icc a₃ b₃, g (x, y, z) := by
      refine integral_congr_ae ?_
      filter_upwards [hg'.prod_right_ae] with x hx
      exact MeasureTheory.integral_prod _ hx
    rw [hcongr]
    simp only [intervalIntegral.integral_of_le hab₁, intervalIntegral.integral_of_le hab₂,
      intervalIntegral.integral_of_le hab₃, integral_Icc_eq_integral_Ioc]
  rw [hiter _ hint1_K, hiter _ hint2_K, hiter _ hint3_K]
  congr 1
  · congr 1
    · have hswap1 :
          (∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, octantFluxDeriv1 t m s₁ s₂ s₃ x y z) =
          ∫ y in a₂..b₂, ∫ z in a₃..b₃, ∫ x in a₁..b₁, octantFluxDeriv1 t m s₁ s₂ s₃ x y z := by
        rw [intervalIntegral_swap_of_continuousOn hab₁ hab₂
          (continuousOn_intervalIntegral_of_continuousOn
            ((isCompact_Icc (a := a₁) (b := b₁)).prod (isCompact_Icc (a := a₂) (b := b₂))) hab₃
            (hcont1.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2))
              (Continuous.continuousOn (s := (Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃) (by fun_prop))
              (fun q hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩)))]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hab₂] at hy
        exact intervalIntegral_swap_of_continuousOn hab₁ hab₃
          (hcont1.comp (f := fun p : ℝ × ℝ ↦ (p.1, y, p.2))
            (Continuous.continuousOn (s := Icc a₁ b₁ ×ˢ Icc a₃ b₃) (by fun_prop))
            (fun p hp ↦ ⟨hp.1, hy, hp.2⟩))
      rw [hswap1]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_; rw [uIcc_of_le hab₂] at hy
      refine intervalIntegral.integral_congr fun z hz ↦ ?_; rw [uIcc_of_le hab₃] at hz
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x' ↦ octantFluxComp t m s₁ s₂ s₃ x' y z x') (fun x hx ↦ ?_) ?_
      · rw [uIcc_of_le hab₁] at hx
        exact hasDerivAt_octantFluxComp_fst ht ⟨by linarith [hx.1], by linarith [hx.2]⟩
          (hrho (x, y, z) ⟨hx, hy, hz⟩) (hD_pos_of_K ⟨hx, hy, hz⟩)
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab₁]
        exact ((hcont1.comp (f := fun x : ℝ ↦ (x, y, z))
          (Continuous.continuousOn (s := Icc a₁ b₁) (by fun_prop))
          (fun x hx ↦ ⟨hx, hy, hz⟩)).integrableOn_compact
            (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_; rw [uIcc_of_le hab₁] at hx
      rw [intervalIntegral_swap_of_continuousOn hab₂ hab₃
        (hcont2.comp (f := fun p : ℝ × ℝ ↦ (x, p.1, p.2))
          (Continuous.continuousOn (s := Icc a₂ b₂ ×ˢ Icc a₃ b₃) (by fun_prop))
          (fun p hp ↦ ⟨hx, hp.1, hp.2⟩))]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_; rw [uIcc_of_le hab₃] at hz
      have hfun_eq (y : ℝ) : octantFluxComp t m s₁ s₂ s₃ x y z y =
          octantFluxComp t m s₂ s₁ s₃ y x z y := by
        simp only [octantFluxComp, octantPhi, rho3, wOct]
        have h1 : x ^ 2 + y ^ 2 + z ^ 2 = y ^ 2 + x ^ 2 + z ^ 2 := by ring
        have h2 : m + s₁ * Real.sqrt (1 - x ^ 2) + s₂ * Real.sqrt (1 - y ^ 2) +
            s₃ * Real.sqrt (1 - z ^ 2) =
            m + s₂ * Real.sqrt (1 - y ^ 2) + s₁ * Real.sqrt (1 - x ^ 2) +
            s₃ * Real.sqrt (1 - z ^ 2) := by ring
        rw [h1, h2]
      rw [hfun_eq b₂, hfun_eq a₂]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y' ↦ octantFluxComp t m s₂ s₁ s₃ y' x z y') (fun y hy ↦ ?_) ?_
      · rw [uIcc_of_le hab₂] at hy
        have hD : 0 < wOct m s₂ s₁ s₃ y x z ^ 2 + t ^ 2 * (y ^ 2 + x ^ 2 + z ^ 2) := by
          have hw : wOct m s₂ s₁ s₃ y x z = wOct m s₁ s₂ s₃ x y z := by simp only [wOct]; ring
          rw [hw]; convert hD_pos_of_K ⟨hx, hy, hz⟩ using 2; ring
        exact hasDerivAt_octantFluxComp_fst ht ⟨by linarith [hy.1], by linarith [hy.2]⟩
          (by linarith [hrho (x, y, z) ⟨hx, hy, hz⟩]) hD
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab₂]
        exact ((hcont2.comp (f := fun y : ℝ ↦ (x, y, z))
          (Continuous.continuousOn (s := Icc a₂ b₂) (by fun_prop))
          (fun y hy ↦ ⟨hx, hy, hz⟩)).integrableOn_compact
            (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_; rw [uIcc_of_le hab₁] at hx
    refine intervalIntegral.integral_congr fun y hy ↦ ?_; rw [uIcc_of_le hab₂] at hy
    have hfun_eq (z : ℝ) : octantFluxComp t m s₁ s₂ s₃ x y z z =
        octantFluxComp t m s₃ s₁ s₂ z x y z := by
      simp only [octantFluxComp, octantPhi, rho3, wOct]
      have h1 : x ^ 2 + y ^ 2 + z ^ 2 = z ^ 2 + x ^ 2 + y ^ 2 := by ring
      have h2 : m + s₁ * Real.sqrt (1 - x ^ 2) + s₂ * Real.sqrt (1 - y ^ 2) +
          s₃ * Real.sqrt (1 - z ^ 2) =
          m + s₃ * Real.sqrt (1 - z ^ 2) + s₁ * Real.sqrt (1 - x ^ 2) +
          s₂ * Real.sqrt (1 - y ^ 2) := by ring
      rw [h1, h2]
    rw [hfun_eq b₃, hfun_eq a₃]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z' ↦ octantFluxComp t m s₃ s₁ s₂ z' x y z') (fun z hz ↦ ?_) ?_
    · rw [uIcc_of_le hab₃] at hz
      have hD : 0 < wOct m s₃ s₁ s₂ z x y ^ 2 + t ^ 2 * (z ^ 2 + x ^ 2 + y ^ 2) := by
        have hw : wOct m s₃ s₁ s₂ z x y = wOct m s₁ s₂ s₃ x y z := by simp only [wOct]; ring
        rw [hw]; convert hD_pos_of_K ⟨hx, hy, hz⟩ using 2; ring
      exact hasDerivAt_octantFluxComp_fst ht ⟨by linarith [hz.1], by linarith [hz.2]⟩
        (by linarith [hrho (x, y, z) ⟨hx, hy, hz⟩]) hD
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab₃]
      exact ((hcont3.comp (f := fun z : ℝ ↦ (x, y, z))
        (Continuous.continuousOn (s := Icc a₃ b₃) (by fun_prop))
        (fun z hz ↦ ⟨hx, hy, hz⟩)).integrableOn_compact
          (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Pair of opposite $x$-face fluxes of the octant divergence field on $[-r, r]^2$. -/
noncomputable def faceFluxX (t m s₁ s₂ s₃ r : ℝ) : ℝ :=
  ∫ y in (-r)..r, ∫ z in (-r)..r,
    (octantFluxComp t m s₁ s₂ s₃ r y z r - octantFluxComp t m s₁ s₂ s₃ (-r) y z (-r))

theorem faceFluxX_def (t m s₁ s₂ s₃ r : ℝ) :
    faceFluxX t m s₁ s₂ s₃ r =
      ∫ y in (-r)..r, ∫ z in (-r)..r,
        (octantFluxComp t m s₁ s₂ s₃ r y z r - octantFluxComp t m s₁ s₂ s₃ (-r) y z (-r)) := by rfl

/-- Pair of opposite $y$-face fluxes of the octant divergence field on $[-r, r]^2$. -/
noncomputable def faceFluxY (t m s₁ s₂ s₃ r : ℝ) : ℝ :=
  ∫ x in (-r)..r, ∫ z in (-r)..r,
    (octantFluxComp t m s₁ s₂ s₃ x r z r - octantFluxComp t m s₁ s₂ s₃ x (-r) z (-r))

theorem faceFluxY_def (t m s₁ s₂ s₃ r : ℝ) :
    faceFluxY t m s₁ s₂ s₃ r =
      ∫ x in (-r)..r, ∫ z in (-r)..r,
        (octantFluxComp t m s₁ s₂ s₃ x r z r - octantFluxComp t m s₁ s₂ s₃ x (-r) z (-r)) := by rfl

/-- Pair of opposite $z$-face fluxes of the octant divergence field on $[-r, r]^2$. -/
noncomputable def faceFluxZ (t m s₁ s₂ s₃ r : ℝ) : ℝ :=
  ∫ x in (-r)..r, ∫ y in (-r)..r,
    (octantFluxComp t m s₁ s₂ s₃ x y r r - octantFluxComp t m s₁ s₂ s₃ x y (-r) (-r))

theorem faceFluxZ_def (t m s₁ s₂ s₃ r : ℝ) :
    faceFluxZ t m s₁ s₂ s₃ r =
      ∫ x in (-r)..r, ∫ y in (-r)..r,
        (octantFluxComp t m s₁ s₂ s₃ x y r r - octantFluxComp t m s₁ s₂ s₃ x y (-r) (-r)) := by rfl

/-- Symmetry relating $y$-face flux to $x$-face flux under swapping $(s_1, s_2)$. -/
theorem faceFluxY_eq (t m s₁ s₂ s₃ r : ℝ) :
    faceFluxY t m s₁ s₂ s₃ r = faceFluxX t m s₂ s₁ s₃ r := by
  refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
  simp only [octantFluxComp, octantPhi, rho3, wOct]
  have h1 : x ^ 2 + r ^ 2 + z ^ 2 = r ^ 2 + x ^ 2 + z ^ 2 := by ring
  have h3 : x ^ 2 + (-r) ^ 2 + z ^ 2 = (-r) ^ 2 + x ^ 2 + z ^ 2 := by ring
  have h4 : m + s₁ * Real.sqrt (1 - x ^ 2) + s₂ * Real.sqrt (1 - r ^ 2) +
      s₃ * Real.sqrt (1 - z ^ 2) =
      m + s₂ * Real.sqrt (1 - r ^ 2) + s₁ * Real.sqrt (1 - x ^ 2) +
      s₃ * Real.sqrt (1 - z ^ 2) := by ring
  have h5 : m + s₁ * Real.sqrt (1 - x ^ 2) + s₂ * Real.sqrt (1 - (-r) ^ 2) +
      s₃ * Real.sqrt (1 - z ^ 2) =
      m + s₂ * Real.sqrt (1 - (-r) ^ 2) + s₁ * Real.sqrt (1 - x ^ 2) +
      s₃ * Real.sqrt (1 - z ^ 2) := by ring
  rw [h1, h3, h4, h5]

/-- Symmetry relating $z$-face flux to $x$-face flux under cycling $(s_1, s_2, s_3)$. -/
theorem faceFluxZ_eq (t m s₁ s₂ s₃ r : ℝ) :
    faceFluxZ t m s₁ s₂ s₃ r = faceFluxX t m s₃ s₁ s₂ r := by
  refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [octantFluxComp, octantPhi, rho3, wOct]
  have h1 : x ^ 2 + y ^ 2 + r ^ 2 = r ^ 2 + x ^ 2 + y ^ 2 := by ring
  have h3 : x ^ 2 + y ^ 2 + (-r) ^ 2 = (-r) ^ 2 + x ^ 2 + y ^ 2 := by ring
  have h4 : m + s₁ * Real.sqrt (1 - x ^ 2) + s₂ * Real.sqrt (1 - y ^ 2) +
      s₃ * Real.sqrt (1 - r ^ 2) =
      m + s₃ * Real.sqrt (1 - r ^ 2) + s₁ * Real.sqrt (1 - x ^ 2) +
      s₂ * Real.sqrt (1 - y ^ 2) := by ring
  have h5 : m + s₁ * Real.sqrt (1 - x ^ 2) + s₂ * Real.sqrt (1 - y ^ 2) +
      s₃ * Real.sqrt (1 - (-r) ^ 2) =
      m + s₃ * Real.sqrt (1 - (-r) ^ 2) + s₁ * Real.sqrt (1 - x ^ 2) +
      s₂ * Real.sqrt (1 - y ^ 2) := by ring
  rw [h1, h3, h4, h5]

/-- Exact Stokes identity expressing the integral of `octantIntegrand` over the cubic shell
`[-b, b]^3 \ [-δ, δ]^3` as the outer minus inner face-flux difference. -/
theorem integral_shellSet_eq_fluxDiff {t m s₁ s₂ s₃ b δ : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ))
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1)
    (hδ0 : 0 < δ) (hδb : δ < b) (hb1 : b < 1) :
    (∫ u in shellSet b δ, octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2) =
      (faceFluxX t m s₁ s₂ s₃ b + faceFluxY t m s₁ s₂ s₃ b + faceFluxZ t m s₁ s₂ s₃ b) -
      (faceFluxX t m s₁ s₂ s₃ δ + faceFluxY t m s₁ s₂ s₃ δ + faceFluxZ t m s₁ s₂ s₃ δ) := by
  let Ib := Ioc (-b) b; let Iδ := Ioc (-δ) δ; let IL := Ioc (-b) (-δ); let IR := Ioc δ b
  let B₁ := IL ×ˢ Ib ×ˢ Ib; let B₂ := IR ×ˢ Ib ×ˢ Ib
  let B₃ := Iδ ×ˢ IL ×ˢ Ib; let B₄ := Iδ ×ˢ IR ×ˢ Ib
  let B₅ := Iδ ×ˢ Iδ ×ˢ IL; let B₆ := Iδ ×ˢ Iδ ×ˢ IR
  have hpart : shellSet b δ = B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ := by
    ext ⟨x, y, z⟩
    simp only [shellSet_def, cubeIoc_def, B₁, B₂, B₃, B₄, B₅, B₆, Ib, Iδ, IL, IR,
      mem_sdiff, mem_prod, mem_Ioc, mem_union]
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, hnot⟩
      rcases le_or_gt x (-δ) with hxL | hx_gt
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hx1, hxL⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩))))
      · rcases lt_or_ge δ x with hxR | hx_le
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hxR, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩))))
        · rcases le_or_gt y (-δ) with hyL | hy_gt
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hx_gt, hx_le⟩, ⟨hy1, hyL⟩, ⟨hz1, hz2⟩⟩)))
          · rcases lt_or_ge δ y with hyR | hy_le
            · exact Or.inl (Or.inl (Or.inr ⟨⟨hx_gt, hx_le⟩, ⟨hyR, hy2⟩, ⟨hz1, hz2⟩⟩))
            · rcases le_or_gt z (-δ) with hzL | hz_gt
              · exact Or.inl (Or.inr ⟨⟨hx_gt, hx_le⟩, ⟨hy_gt, hy_le⟩, ⟨hz1, hzL⟩⟩)
              · refine Or.inr ⟨⟨hx_gt, hx_le⟩, ⟨hy_gt, hy_le⟩, ⟨?_, hz2⟩⟩
                by_contra hle; push Not at hle
                exact hnot ⟨⟨hx_gt, hx_le⟩, ⟨hy_gt, hy_le⟩, ⟨hz_gt, hle⟩⟩
    · intro h
      rcases h with (((((h | h) | h) | h) | h) | h)
      · exact ⟨⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2.1, h.2.2⟩,
          fun ⟨hx', _, _⟩ ↦ by linarith [hx'.1, h.1.2]⟩
      · exact ⟨⟨⟨by linarith [h.1.1], h.1.2⟩, h.2.1, h.2.2⟩,
          fun ⟨hx', _, _⟩ ↦ by linarith [hx'.2, h.1.1]⟩
      · exact ⟨⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨h.2.1.1, by linarith [h.2.1.2]⟩,
          h.2.2⟩, fun ⟨_, hy', _⟩ ↦ by linarith [hy'.1, h.2.1.2]⟩
      · exact ⟨⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1.1], h.2.1.2⟩,
          h.2.2⟩, fun ⟨_, hy', _⟩ ↦ by linarith [hy'.2, h.2.1.1]⟩
      · exact ⟨⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
          ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩,
          ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩, fun ⟨_, _, hz'⟩ ↦ by linarith [hz'.1, h.2.2.2]⟩
      · exact ⟨⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
          ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩,
          ⟨by linarith [h.2.2.1], h.2.2.2⟩⟩, fun ⟨_, _, hz'⟩ ↦ by linarith [hz'.2, h.2.2.1]⟩
  have hint_all : IntegrableOn (fun u : ℝ × ℝ × ℝ ↦ octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2)
      (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) := by
    rw [← hpart]
    exact (octantIntegrand_integrableOn ht hm hs₁ hs₂ hs₃).mono_set fun u hu ↦ by
      rw [shellSet_def, cubeIoc_def] at hu
      rcases hu with ⟨⟨hx, hy, hz⟩, _⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  have hm_box {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ} :
      MeasurableSet (Ioc x₁ x₂ ×ˢ Ioc y₁ y₂ ×ˢ Ioc z₁ z₂) :=
    measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  rw [hpart,
    setIntegral_union (Set.disjoint_left.mpr fun u h12345 h6 ↦ by
      rcases h12345 with (((h1 | h2) | h3) | h4) | h5
      · linarith [h1.1.2, h6.1.1]
      · linarith [h2.1.1, h6.1.2]
      · linarith [h3.2.1.2, h6.2.1.1]
      · linarith [h4.2.1.1, h6.2.1.2]
      · linarith [h5.2.2.2, h6.2.2.1]) hm_box
      (hint_all.mono_set Set.subset_union_left) (hint_all.mono_set Set.subset_union_right),
    setIntegral_union (Set.disjoint_left.mpr fun u h1234 h5 ↦ by
      rcases h1234 with ((h1 | h2) | h3) | h4
      · linarith [h1.1.2, h5.1.1]
      · linarith [h2.1.1, h5.1.2]
      · linarith [h3.2.1.2, h5.2.1.1]
      · linarith [h4.2.1.1, h5.2.1.2]) hm_box
      ((hint_all.mono_set Set.subset_union_left).mono_set Set.subset_union_left)
      ((hint_all.mono_set Set.subset_union_left).mono_set Set.subset_union_right),
    setIntegral_union (Set.disjoint_left.mpr fun u h123 h4 ↦ by
      rcases h123 with (h1 | h2) | h3
      · linarith [h1.1.2, h4.1.1]
      · linarith [h2.1.1, h4.1.2]
      · linarith [h3.2.1.2, h4.2.1.1]) hm_box
      (((hint_all.mono_set Set.subset_union_left).mono_set Set.subset_union_left).mono_set
        Set.subset_union_left)
      (((hint_all.mono_set Set.subset_union_left).mono_set Set.subset_union_left).mono_set
        Set.subset_union_right),
    setIntegral_union (Set.disjoint_left.mpr fun u h12 h3 ↦ by
      rcases h12 with h1 | h2
      · linarith [h1.1.2, h3.1.1]
      · linarith [h2.1.1, h3.1.2]) hm_box
      ((((hint_all.mono_set Set.subset_union_left).mono_set Set.subset_union_left).mono_set
        Set.subset_union_left).mono_set Set.subset_union_left)
      ((((hint_all.mono_set Set.subset_union_left).mono_set Set.subset_union_left).mono_set
        Set.subset_union_left).mono_set Set.subset_union_right),
    setIntegral_union (Set.disjoint_left.mpr fun u h1 h2 ↦ by linarith [h1.1.2, h2.1.1]) hm_box
      (((((hint_all.mono_set Set.subset_union_left).mono_set Set.subset_union_left).mono_set
        Set.subset_union_left).mono_set Set.subset_union_left).mono_set Set.subset_union_left)
      (((((hint_all.mono_set Set.subset_union_left).mono_set Set.subset_union_left).mono_set
        Set.subset_union_left).mono_set Set.subset_union_left).mono_set Set.subset_union_right)]
  dsimp only [B₁, B₂, B₃, B₄, B₅, B₆, Ib, Iδ, IL, IR]
  rw [integral_box_div_eq ht hm hs₁ hs₂ hs₃ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hb1 (by linarith) (by linarith) hb1
      (fun u hu ↦ by nlinarith [hu.1.2, sq_nonneg u.2.1, sq_nonneg u.2.2]),
    integral_box_div_eq ht hm hs₁ hs₂ hs₃ (by linarith) (by linarith) hb1
      (by linarith) (by linarith) hb1 (by linarith) (by linarith) hb1
      (fun u hu ↦ by nlinarith [hu.1.1, sq_nonneg u.2.1, sq_nonneg u.2.2]),
    integral_box_div_eq ht hm hs₁ hs₂ hs₃ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hb1
      (fun u hu ↦ by nlinarith [hu.2.1.2, sq_nonneg u.1, sq_nonneg u.2.2]),
    integral_box_div_eq ht hm hs₁ hs₂ hs₃ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hb1 (by linarith) (by linarith) hb1
      (fun u hu ↦ by nlinarith [hu.2.1.1, sq_nonneg u.1, sq_nonneg u.2.2]),
    integral_box_div_eq ht hm hs₁ hs₂ hs₃ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun u hu ↦ by nlinarith [hu.2.2.2, sq_nonneg u.1, sq_nonneg u.2.1]),
    integral_box_div_eq ht hm hs₁ hs₂ hs₃ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hb1
      (fun u hu ↦ by nlinarith [hu.2.2.1, sq_nonneg u.1, sq_nonneg u.2.1])]
  have hsplit (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-b) b)) :
      (∫ u in (-b)..b, f u) =
        (∫ u in (-b)..(-δ), f u) + (∫ u in (-δ)..δ, f u) + (∫ u in δ..b, f u) := by
    have hi1 : IntervalIntegrable f volume (-b) (-δ) :=
      (hf.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable f volume (-δ) δ :=
      (hf.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc
        (by linarith)
    have hi3 : IntervalIntegrable f volume δ b :=
      (hf.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hcont_face (p₁ p₂ p₃ c : ℝ) (hc : c ≠ 0) :
      ContinuousOn (fun q : ℝ × ℝ ↦ octantFluxComp t m p₁ p₂ p₃ c q.1 q.2 c)
        (Icc (-b) b ×ˢ Icc (-b) b) := by
    let S := Icc (-b) b ×ˢ Icc (-b) b
    have hrho_pos : ∀ q : ℝ × ℝ, 0 < c ^ 2 + q.1 ^ 2 + q.2 ^ 2 := fun q ↦
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg _))
        (sq_nonneg _)
    have hrho_ne : ∀ q ∈ S, rho3 c q.1 q.2 ≠ 0 :=
      fun q _ ↦ (Real.sqrt_pos.mpr (hrho_pos q)).ne'
    have hD_ne : ∀ q ∈ S,
        wOct m p₁ p₂ p₃ c q.1 q.2 ^ 2 + t ^ 2 * rho3 c q.1 q.2 ^ 2 ≠ 0 := fun q _ ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sq_pos_of_ne_zero ht) (sq_pos_of_pos (Real.sqrt_pos.mpr (hrho_pos q))))).ne'
    have hq1 : ContinuousOn (fun q : ℝ × ℝ ↦ q.1) S := continuous_fst.continuousOn
    have hq2 : ContinuousOn (fun q : ℝ × ℝ ↦ q.2) S := continuous_snd.continuousOn
    have hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ wOct m p₁ p₂ p₃ c q.1 q.2) S := by
      simp only [wOct_def]
      exact (((continuousOn_const.add continuousOn_const).add (continuousOn_const.mul
        ((continuousOn_const.sub (hq1.pow 2)).sqrt))).add
        (continuousOn_const.mul ((continuousOn_const.sub (hq2.pow 2)).sqrt)))
    have hrho_cont : ContinuousOn (fun q : ℝ × ℝ ↦ rho3 c q.1 q.2) S := by
      simp only [rho3_def]
      exact (((continuousOn_const.add (hq1.pow 2)).add (hq2.pow 2)).sqrt)
    have hphi_cont : ContinuousOn (fun q : ℝ × ℝ ↦ octantPhi t m p₁ p₂ p₃ c q.1 q.2) S := by
      simp only [octantPhi_def]
      refine ContinuousOn.add ?_ ?_
      · exact Real.continuous_arctan.comp_continuousOn
          (hw_cont.div (continuousOn_const.mul hrho_cont)
            (fun q hq ↦ mul_ne_zero (abs_ne_zero.mpr ht) (hrho_ne q hq)))
      · exact ((continuousOn_const.mul hrho_cont).mul hw_cont).div
          ((hw_cont.pow 2).add (continuousOn_const.mul (hrho_cont.pow 2))) hD_ne
    simp only [octantFluxComp_def]
    exact (continuousOn_const.mul hphi_cont).mul
      (continuousOn_const.div (hrho_cont.pow 3) (fun q hq ↦ pow_ne_zero 3 (hrho_ne q hq)))
  have h1d_split (g : ℝ → ℝ → ℝ)
      (hg : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc (-b) b ×ˢ Icc (-b) b)) :
      (∫ u in (-b)..b, ∫ v in (-b)..b, g u v) =
        (∫ u in (-b)..(-δ), ∫ v in (-b)..b, g u v) +
        (∫ u in δ..b, ∫ v in (-b)..b, g u v) +
        (∫ u in (-δ)..δ, ∫ v in (-b)..(-δ), g u v) +
        (∫ u in (-δ)..δ, ∫ v in δ..b, g u v) +
        (∫ u in (-δ)..δ, ∫ v in (-δ)..δ, g u v) := by
    have houter : ContinuousOn (fun u ↦ ∫ v in (-b)..b, g u v) (Icc (-b) b) :=
      continuousOn_intervalIntegral_of_continuousOn isCompact_Icc (by linarith) hg
    rw [hsplit (fun u ↦ ∫ v in (-b)..b, g u v) houter]
    have hsub_c (lo hi : ℝ) (hlh : lo ≤ hi) (hlo : -b ≤ lo) (hhi : hi ≤ b) :
        ContinuousOn (fun u ↦ ∫ v in lo..hi, g u v) (Icc (-δ) δ) :=
      continuousOn_intervalIntegral_of_continuousOn isCompact_Icc hlh
        (hg.mono (Set.prod_mono (Icc_subset_Icc (by linarith) (by linarith))
          (Icc_subset_Icc hlo hhi)))
    have hcongr : (∫ u in (-δ)..δ, ∫ v in (-b)..b, g u v) =
        ∫ u in (-δ)..δ,
          ((∫ v in (-b)..(-δ), g u v) + (∫ v in (-δ)..δ, g u v) + (∫ v in δ..b, g u v)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le (by linarith)] at hu
        exact hsplit (g u) (hg.comp (f := fun v : ℝ ↦ (u, v))
          (Continuous.continuousOn (by fun_prop))
          (fun v hv ↦ ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hv⟩))
    rw [hcongr,
      intervalIntegral.integral_add
        (((hsub_c (-b) (-δ) (by linarith) le_rfl (by linarith)).intervalIntegrable_of_Icc
            (by linarith)).add
          ((hsub_c (-δ) δ (by linarith) (by linarith) (by linarith)).intervalIntegrable_of_Icc
            (by linarith)))
        ((hsub_c δ b (by linarith) (by linarith) le_rfl).intervalIntegrable_of_Icc (by linarith)),
      intervalIntegral.integral_add
        ((hsub_c (-b) (-δ) (by linarith) le_rfl (by linarith)).intervalIntegrable_of_Icc
          (by linarith))
        ((hsub_c (-δ) δ (by linarith) (by linarith) (by linarith)).intervalIntegrable_of_Icc
          (by linarith))]
    ring
  have h1d_split3 (g : ℝ → ℝ → ℝ)
      (hg : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc (-b) b ×ˢ Icc (-b) b)) :
      (∫ u in (-b)..b, ∫ v in (-b)..b, g u v) =
        (∫ u in (-b)..(-δ), ∫ v in (-b)..b, g u v) +
        (∫ u in δ..b, ∫ v in (-b)..b, g u v) +
        (∫ u in (-δ)..δ, ∫ v in (-b)..b, g u v) := by
    rw [hsplit (fun u ↦ ∫ v in (-b)..b, g u v)
      (continuousOn_intervalIntegral_of_continuousOn isCompact_Icc (by linarith) hg)]; ring
  have hX_δ := h1d_split
    (fun y z ↦ octantFluxComp t m s₁ s₂ s₃ δ y z δ - octantFluxComp t m s₁ s₂ s₃ (-δ) y z (-δ))
    ((hcont_face s₁ s₂ s₃ δ hδ0.ne').sub (hcont_face s₁ s₂ s₃ (-δ) (neg_ne_zero.mpr hδ0.ne')))
  have hY_cont (c : ℝ) (hc : c ≠ 0) :
      ContinuousOn (fun q : ℝ × ℝ ↦ octantFluxComp t m s₁ s₂ s₃ q.1 c q.2 c)
        (Icc (-b) b ×ˢ Icc (-b) b) := by
    have heq : (fun q : ℝ × ℝ ↦ octantFluxComp t m s₁ s₂ s₃ q.1 c q.2 c) =
        fun q : ℝ × ℝ ↦ octantFluxComp t m s₂ s₁ s₃ c q.1 q.2 c := by
      ext q; simp only [octantFluxComp, octantPhi, rho3, wOct]
      have h1 : q.1 ^ 2 + c ^ 2 + q.2 ^ 2 = c ^ 2 + q.1 ^ 2 + q.2 ^ 2 := by ring
      have h2 : m + s₁ * Real.sqrt (1 - q.1 ^ 2) + s₂ * Real.sqrt (1 - c ^ 2) +
          s₃ * Real.sqrt (1 - q.2 ^ 2) =
          m + s₂ * Real.sqrt (1 - c ^ 2) + s₁ * Real.sqrt (1 - q.1 ^ 2) +
          s₃ * Real.sqrt (1 - q.2 ^ 2) := by ring
      rw [h1, h2]
    rw [heq]; exact hcont_face s₂ s₁ s₃ c hc
  have hZ_cont (c : ℝ) (hc : c ≠ 0) :
      ContinuousOn (fun q : ℝ × ℝ ↦ octantFluxComp t m s₁ s₂ s₃ q.1 q.2 c c)
        (Icc (-b) b ×ˢ Icc (-b) b) := by
    have heq : (fun q : ℝ × ℝ ↦ octantFluxComp t m s₁ s₂ s₃ q.1 q.2 c c) =
        fun q : ℝ × ℝ ↦ octantFluxComp t m s₃ s₁ s₂ c q.1 q.2 c := by
      ext q; simp only [octantFluxComp, octantPhi, rho3, wOct]
      have h1 : q.1 ^ 2 + q.2 ^ 2 + c ^ 2 = c ^ 2 + q.1 ^ 2 + q.2 ^ 2 := by ring
      have h2 : m + s₁ * Real.sqrt (1 - q.1 ^ 2) + s₂ * Real.sqrt (1 - q.2 ^ 2) +
          s₃ * Real.sqrt (1 - c ^ 2) =
          m + s₃ * Real.sqrt (1 - c ^ 2) + s₁ * Real.sqrt (1 - q.1 ^ 2) +
          s₂ * Real.sqrt (1 - q.2 ^ 2) := by ring
      rw [h1, h2]
    rw [heq]; exact hcont_face s₃ s₁ s₂ c hc
  have hY_b := h1d_split3
    (fun x z ↦ octantFluxComp t m s₁ s₂ s₃ x b z b - octantFluxComp t m s₁ s₂ s₃ x (-b) z (-b))
    ((hY_cont b (by linarith)).sub (hY_cont (-b) (by linarith)))
  have hY_δ :
      (∫ x in (-δ)..δ, ∫ z in (-b)..b,
        octantFluxComp t m s₁ s₂ s₃ x δ z δ - octantFluxComp t m s₁ s₂ s₃ x (-δ) z (-δ)) =
      (∫ x in (-δ)..δ, ∫ z in (-b)..(-δ),
        octantFluxComp t m s₁ s₂ s₃ x δ z δ - octantFluxComp t m s₁ s₂ s₃ x (-δ) z (-δ)) +
      (∫ x in (-δ)..δ, ∫ z in δ..b,
        octantFluxComp t m s₁ s₂ s₃ x δ z δ - octantFluxComp t m s₁ s₂ s₃ x (-δ) z (-δ)) +
      (∫ x in (-δ)..δ, ∫ z in (-δ)..δ,
        octantFluxComp t m s₁ s₂ s₃ x δ z δ - octantFluxComp t m s₁ s₂ s₃ x (-δ) z (-δ)) := by
    have hg := (hY_cont δ hδ0.ne').sub (hY_cont (-δ) (neg_ne_zero.mpr hδ0.ne'))
    have hsub_c (lo hi : ℝ) (hlh : lo ≤ hi) (hlo : -b ≤ lo) (hhi : hi ≤ b) :
        ContinuousOn (fun x ↦ ∫ z in lo..hi,
          octantFluxComp t m s₁ s₂ s₃ x δ z δ - octantFluxComp t m s₁ s₂ s₃ x (-δ) z (-δ))
          (Icc (-δ) δ) :=
      continuousOn_intervalIntegral_of_continuousOn isCompact_Icc hlh
        (hg.mono (Set.prod_mono (Icc_subset_Icc (by linarith) (by linarith))
          (Icc_subset_Icc hlo hhi)))
    have hcongr :
        (∫ x in (-δ)..δ, ∫ z in (-b)..b,
          octantFluxComp t m s₁ s₂ s₃ x δ z δ - octantFluxComp t m s₁ s₂ s₃ x (-δ) z (-δ)) =
        ∫ x in (-δ)..δ,
          ((∫ z in (-b)..(-δ),
              octantFluxComp t m s₁ s₂ s₃ x δ z δ - octantFluxComp t m s₁ s₂ s₃ x (-δ) z (-δ)) +
           (∫ z in (-δ)..δ,
              octantFluxComp t m s₁ s₂ s₃ x δ z δ - octantFluxComp t m s₁ s₂ s₃ x (-δ) z (-δ)) +
           (∫ z in δ..b,
              octantFluxComp t m s₁ s₂ s₃ x δ z δ - octantFluxComp t m s₁ s₂ s₃ x (-δ) z (-δ))) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by linarith)] at hx
        exact hsplit _ (hg.comp (f := fun z : ℝ ↦ (x, z))
          (Continuous.continuousOn (by fun_prop))
          (fun z hz ↦ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hz⟩))
    rw [hcongr,
      intervalIntegral.integral_add
        (((hsub_c (-b) (-δ) (by linarith) le_rfl (by linarith)).intervalIntegrable_of_Icc
            (μ := volume) (by linarith)).add
          ((hsub_c (-δ) δ (by linarith) (by linarith) (by linarith)).intervalIntegrable_of_Icc
            (μ := volume) (by linarith)))
        ((hsub_c δ b (by linarith) (by linarith) le_rfl).intervalIntegrable_of_Icc
          (μ := volume) (by linarith)),
      intervalIntegral.integral_add
        ((hsub_c (-b) (-δ) (by linarith) le_rfl (by linarith)).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
        ((hsub_c (-δ) δ (by linarith) (by linarith) (by linarith)).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))]
    ring
  have hZ_b := h1d_split
    (fun x y ↦ octantFluxComp t m s₁ s₂ s₃ x y b b - octantFluxComp t m s₁ s₂ s₃ x y (-b) (-b))
    ((hZ_cont b (by linarith)).sub (hZ_cont (-b) (by linarith)))
  have hpair_box (F : ℝ → ℝ → ℝ → ℝ)
      (hF : ∀ c ≠ 0, ContinuousOn (fun q : ℝ × ℝ ↦ F c q.1 q.2) (Icc (-b) b ×ˢ Icc (-b) b))
      (lo₁ hi₁ lo₂ hi₂ : ℝ) (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂)
      (hlo₁ : -b ≤ lo₁) (hhi₁ : hi₁ ≤ b) (hlo₂ : -b ≤ lo₂) (hhi₂ : hi₂ ≤ b) :
      ((∫ u in lo₁..hi₁, ∫ v in lo₂..hi₂, F (-δ) u v - F (-b) u v) +
        ∫ u in lo₁..hi₁, ∫ v in lo₂..hi₂, F b u v - F δ u v) =
      (∫ u in lo₁..hi₁, ∫ v in lo₂..hi₂, F b u v - F (-b) u v) -
      (∫ u in lo₁..hi₁, ∫ v in lo₂..hi₂, F δ u v - F (-δ) u v) := by
    have hi (c : ℝ) (hc : c ≠ 0) :
        IntervalIntegrable (fun u ↦ ∫ v in lo₂..hi₂, F c u v) volume lo₁ hi₁ :=
      (continuousOn_intervalIntegral_of_continuousOn isCompact_Icc h₂
        ((hF c hc).mono (Set.prod_mono (Icc_subset_Icc hlo₁ hhi₁)
          (Icc_subset_Icc hlo₂ hhi₂)))).intervalIntegrable_of_Icc h₁
    have hsub_int (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
        (∫ u in lo₁..hi₁, ∫ v in lo₂..hi₂, F c₁ u v - F c₂ u v) =
        (∫ u in lo₁..hi₁, ∫ v in lo₂..hi₂, F c₁ u v) -
        (∫ u in lo₁..hi₁, ∫ v in lo₂..hi₂, F c₂ u v) := by
      rw [← intervalIntegral.integral_sub (hi c₁ hc₁) (hi c₂ hc₂)]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le h₁] at hu
      have h1d (c : ℝ) (hc : c ≠ 0) : IntervalIntegrable (fun v ↦ F c u v) volume lo₂ hi₂ :=
        ((hF c hc).comp (f := fun v : ℝ ↦ (u, v)) (Continuous.continuousOn (by fun_prop))
          (fun v hv ↦ ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
            ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩)).intervalIntegrable_of_Icc h₂
      exact intervalIntegral.integral_sub (h1d c₁ hc₁) (h1d c₂ hc₂)
    rw [hsub_int (-δ) (-b) (neg_ne_zero.mpr hδ0.ne') (by linarith),
      hsub_int b δ (by linarith) hδ0.ne',
      hsub_int b (-b) (by linarith) (by linarith),
      hsub_int δ (-δ) hδ0.ne' (neg_ne_zero.mpr hδ0.ne')]
    ring
  have hpair_X := hpair_box (fun c y z ↦ octantFluxComp t m s₁ s₂ s₃ c y z c)
    (hcont_face s₁ s₂ s₃) (-b) b (-b) b (by linarith) (by linarith) le_rfl le_rfl le_rfl le_rfl
  have hpair_Y := hpair_box (fun c x z ↦ octantFluxComp t m s₁ s₂ s₃ x c z c)
    hY_cont (-δ) δ (-b) b (by linarith) (by linarith) (by linarith) (by linarith) le_rfl le_rfl
  have hpair_Z := hpair_box (fun c x y ↦ octantFluxComp t m s₁ s₂ s₃ x y c c)
    hZ_cont (-δ) δ (-δ) δ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  simp only [faceFluxX, faceFluxY, faceFluxZ]
  linarith [hX_δ, hY_b, hY_δ, hZ_b, hpair_X, hpair_Y, hpair_Z]

/-- Uniform pointwise bound $|\varphi(t, m, s, u)| \le \pi/2 + 1/2$ for the primitive phase
function. -/
theorem abs_octantPhi_le (t m s₁ s₂ s₃ x y z : ℝ) :
    |octantPhi t m s₁ s₂ s₃ x y z| ≤ Real.pi / 2 + 1 / 2 := by
  unfold octantPhi
  set w := wOct m s₁ s₂ s₃ x y z; set ρ := rho3 x y z
  have h1 : |Real.arctan (w / (|t| * ρ))| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have h2 : |(|t| * ρ * w) / (w ^ 2 + t ^ 2 * ρ ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 + t ^ 2 * ρ ^ 2)]
    by_cases h0 : w ^ 2 + t ^ 2 * ρ ^ 2 = 0
    · simp [h0]
    · have hpos : 0 < w ^ 2 + t ^ 2 * ρ ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      rw [div_le_div_iff₀ hpos (by norm_num)]
      have hsq : 0 ≤ (|w| - |t| * ρ) ^ 2 := sq_nonneg _
      have habs_t : |t| ^ 2 = t ^ 2 := sq_abs t
      have habs_w : |w| ^ 2 = w ^ 2 := sq_abs w
      have habs_prod : |(|t| * ρ * w)| = |t| * ρ * |w| := by
        dsimp only [ρ, rho3]
        rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [habs_prod]; nlinarith [Real.sqrt_nonneg (x ^ 2 + y ^ 2 + z ^ 2)]
  linarith [abs_add_le (Real.arctan (w / (|t| * ρ))) ((|t| * ρ * w) / (w ^ 2 + t ^ 2 * ρ ^ 2))]

end Papers.arxiv_2403_05291
