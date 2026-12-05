module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Darlla, Ö. Yeşiltaş, J. Furtado,
   "Massless fermions in black string spacetime", arXiv:2403.17604 (v1),
   https://arxiv.org/abs/2403.17604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17604.Defs
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ParabolicCylinder
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential

/-!
# Near-Point Parabolic Cylinder Solutions and Exterior Non-Real QNM Spectrum

Formalizes Section 3.1 (`arXiv:2403.17604v1`) for massless Weyl fermions in Lemos black string
spacetime around a regular radial point `a`:

* Weber parameters and solutions `nearPointOmega`, `nearPointGamma`, `nearPointNu`,
  `nearPointUpsilon`, `nearPointSolY1`, `nearPointSolY2`, affine ODE satisfaction, and
  `ℂ`-linear independence over `ℝ → ℂ`.
* Figure 3 check at `α = 0.5, μ = 1, m = 1, k = 2, E = 10, r = 200` (`a ∈ {0.1, 0.2, 0.3}`).
* Exterior QNM theorem: for `α > 0, μ > 0, a > horizonRadius α μ`, a degree-24 Bernstein
  certificate (`BPoly`) yields `(nearPointNu ...).im ≠ 0` and `(nearPointUpsilon ...).im ≠ 0`.
* Interior-horizon IVT witness at `α = 1, μ = 5/4, a = 1, m = 0, k = 3, E ∈ [3, 4]`.
-/

public section

namespace Papers.arxiv_2403_17604

open Complex

/-! ### Computable `BPoly` Evaluator and Degree-24 Bernstein Positivity Checker -/

private abbrev TPoly := List Int

private def tAdd : TPoly → TPoly → TPoly
  | [], q => q | a :: p, [] => a :: p | a :: p, b :: q => (a + b) :: tAdd p q
private def tNeg : TPoly → TPoly | [] => [] | a :: p => (-a) :: tNeg p
private def tScale (c : Int) : TPoly → TPoly | [] => [] | a :: p => (c * a) :: tScale c p
private def tMul : TPoly → TPoly → TPoly
  | [], _ => [] | a :: p, q => tAdd (tScale a q) (0 :: tMul p q)
private def tTrim : TPoly → TPoly
  | [] => [] | c :: cs => match tTrim cs with | [] => if c == 0 then [] else [c] | r => c :: r
private def tPad : Nat → TPoly → TPoly
  | 0, p => p | n + 1, [] => 0 :: tPad n [] | n + 1, c :: cs => c :: tPad n cs
private def toBernsteinStep (acc : TPoly) (c : Int) : TPoly :=
  match acc with | [] => [c] | a :: as => (c + a) :: tAdd as acc
private def toBernsteinAux : TPoly → TPoly → TPoly
  | acc, [] => acc | acc, c :: cs => toBernsteinAux (toBernsteinStep acc c) cs
private def toBernsteinV (p : TPoly) : TPoly := toBernsteinAux [] p

private abbrev BPoly := List (Nat × Nat × TPoly)

private def bInsert (ie ip : Nat) (p : TPoly) : BPoly → BPoly
  | [] => [(ie, ip, p)]
  | (je, jp, q) :: ys =>
    if ie == je && ip == jp then (je, jp, tTrim (tAdd p q)) :: ys
    else if ie < je || (ie == je && ip < jp) then (ie, ip, p) :: (je, jp, q) :: ys
    else (je, jp, q) :: bInsert ie ip p ys
private def bAdd : BPoly → BPoly → BPoly
  | [], ys => ys | (ie, ip, p) :: xs, ys => bInsert ie ip p (bAdd xs ys)
private def bNeg : BPoly → BPoly | [] => [] | (ie, ip, p) :: xs => (ie, ip, tNeg p) :: bNeg xs
private def bMulTerm (ie ip : Nat) (p : TPoly) : BPoly → BPoly
  | [] => [] | (je, jp, q) :: ys => (ie + je, ip + jp, tTrim (tMul p q)) :: bMulTerm ie ip p ys
private def bMul : BPoly → BPoly → BPoly
  | [], _ => [] | (ie, ip, p) :: xs, ys => bAdd (bMulTerm ie ip p ys) (bMul xs ys)

private def pairMul (x y : BPoly × BPoly) : BPoly × BPoly :=
  let bpP2t : BPoly := [(0, 1, [0, 1])]
  (bAdd (bMul x.1 y.1) (bNeg (bMul bpP2t (bMul x.2 y.2))), bAdd (bMul x.1 y.2) (bMul x.2 y.1))

private def bpC1r : BPoly := [(0, 0, [9, -6, -3]), (0, 1, [0, 4]), (1, 0, [4])]
private def bpC1i : BPoly := [(0, 0, [6, -6])]
private def bpC2r : BPoly := [(0, 0, [-54, 54, -6, 6]), (0, 1, [0, -12, -4]), (1, 0, [-24, 8])]
private def bpC2i : BPoly := [(0, 0, [-27, 18, 9])]
private def bpC3r : BPoly :=
  [(0, 0, [972, -1296, 360, 0, -36]), (0, 1, [0, 144, 0, 16]), (1, 0, [432, -288, 16])]
private def bpC3i : BPoly := [(0, 0, [405, -351, -9, -45])]
private def bpW : BPoly × BPoly :=
  let c2sq := pairMul (bpC2r, bpC2i) (bpC2r, bpC2i)
  let c1c3 := pairMul (bpC1r, bpC1i) (bpC3r, bpC3i)
  (bAdd c2sq.1 (bNeg c1c3.1), bAdd c2sq.2 (bNeg c1c3.2))
private def bpC3bar : BPoly × BPoly := (bpC3r, bNeg bpC3i)
private def bpQnmNum : BPoly :=
  (pairMul (pairMul bpW bpW) (pairMul bpC3bar (pairMul bpC3bar bpC3bar))).1

private def intNonneg : Int → Bool | .ofNat _ => true | .negSucc _ => false
private def intPos : Int → Bool | .ofNat (_ + 1) => true | _ => false
private def bernsteinAllPos (D : Nat) (xs : BPoly) : Bool :=
  xs.all (fun (_, _, p) ↦ (toBernsteinV (tPad (D + 1) p)).all intNonneg) &&
  xs.any (fun (ie, ip, p) ↦ ie == 0 && ip == 0 && (toBernsteinV (tPad (D + 1) p)).any intPos)

private theorem bpQnmNum_bernstein_pos : bernsteinAllPos 24 bpQnmNum = true := by decide

noncomputable section

/-! ### Section 1: Near-Point Weber Parameters and Parabolic Cylinder Solutions -/

/-- Principal fourth root of `-1`: `(-1 : ℂ) ^ (1 / 4 : ℂ) = exp (I * π / 4)`. -/
theorem neg_one_cpow_quarter : (-1 : ℂ) ^ (1 / 4 : ℂ) = exp (I * Real.pi / 4) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have hlog : Complex.log (-1 : ℂ) = (Real.pi : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, Complex.arg_neg_one]
  rw [hlog]; congr 1; ring

/-- Near-point scaling factor `ω = exp (I * π / 4) * 2^(1/2) * C₃^(1/4)` (`main.tex:236–237`). -/
def nearPointOmega (α μ m k E a : ℝ) : ℂ :=
  exp (I * Real.pi / 4) * (2 : ℂ) ^ (1 / 2 : ℂ) * (nearPointC3 α μ m k E a) ^ (1 / 4 : ℂ)

/-- Definitional expansion of `nearPointOmega`. -/
theorem nearPointOmega_def (α μ m k E a : ℝ) : nearPointOmega α μ m k E a =
    exp (I * Real.pi / 4) * (2 : ℂ) ^ (1 / 2 : ℂ) *
      (nearPointC3 α μ m k E a) ^ (1 / 4 : ℂ) := by rfl

/-- Principal-branch expression `nearPointOmega = (-1)^(1/4) * √2 * C₃^(1/4)`. -/
theorem nearPointOmega_eq_principal_neg_one (α μ m k E a : ℝ) :
    nearPointOmega α μ m k E a =
      (-1 : ℂ) ^ (1 / 4 : ℂ) * (Real.sqrt 2 : ℂ) * (nearPointC3 α μ m k E a) ^ (1 / 4 : ℂ) := by
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow zero_le_two]; norm_num
  rw [nearPointOmega_def, neg_one_cpow_quarter, h2]

/-- Quartic identity `nearPointOmega ^ 4 = -4 * C₃`. -/
theorem nearPointOmega_pow_four (α μ m k E a : ℝ) :
    nearPointOmega α μ m k E a ^ 4 = -4 * nearPointC3 α μ m k E a := by
  rw [nearPointOmega_def]; exact Complex.omega_pow_four_principal (nearPointC3 α μ m k E a)

/-- Nonvanishing of `nearPointOmega` whenever `nearPointC3 ≠ 0`. -/
theorem nearPointOmega_ne_zero {α μ m k E a : ℝ} (hC₃ : nearPointC3 α μ m k E a ≠ 0) :
    nearPointOmega α μ m k E a ≠ 0 := by
  rw [nearPointOmega_def]; exact Complex.omega_principal_ne_zero hC₃

/-- Near-point shift parameter `γ` (`main.tex:244`). -/
def nearPointGamma (α μ m k E a : ℝ) : ℂ :=
  -(exp (I * Real.pi / 4) * (-nearPointC2 α μ m k E a + 2 * (a : ℂ) * nearPointC3 α μ m k E a)) /
    ((2 : ℂ) ^ (1 / 2 : ℂ) * (nearPointC3 α μ m k E a) ^ (3 / 4 : ℂ))

/-- Definitional expansion of `nearPointGamma`. -/
theorem nearPointGamma_def (α μ m k E a : ℝ) : nearPointGamma α μ m k E a =
    -(exp (I * Real.pi / 4) *
        (-nearPointC2 α μ m k E a + 2 * (a : ℂ) * nearPointC3 α μ m k E a)) /
      ((2 : ℂ) ^ (1 / 2 : ℂ) * (nearPointC3 α μ m k E a) ^ (3 / 4 : ℂ)) := by rfl

/-- Algebraic identification `nearPointGamma = ω * (C₂ - 2 a C₃) / (2 C₃)` for `C₃ ≠ 0`. -/
theorem nearPointGamma_eq_affine {α μ m k E a : ℝ} (hC₃ : nearPointC3 α μ m k E a ≠ 0) :
    nearPointGamma α μ m k E a = nearPointOmega α μ m k E a *
      (nearPointC2 α μ m k E a - 2 * (a : ℂ) * nearPointC3 α μ m k E a) /
      (2 * nearPointC3 α μ m k E a) := by
  rw [nearPointGamma_def, nearPointOmega_def]; set C₃ := nearPointC3 α μ m k E a
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]; norm_num
  have hC : C₃ ^ (1 / 4 : ℂ) * C₃ ^ (3 / 4 : ℂ) = C₃ := by
    rw [← Complex.cpow_add _ _ hC₃]; norm_num
  have h2ne : (2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hC34 : C₃ ^ (3 / 4 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hC₃)
  rw [div_eq_div_iff (mul_ne_zero h2ne hC34) (mul_ne_zero (by norm_num) hC₃)]
  calc -(exp (I * Real.pi / 4) * (-nearPointC2 α μ m k E a + 2 * (a : ℂ) * C₃)) * (2 * C₃)
      = exp (I * Real.pi / 4) * (nearPointC2 α μ m k E a - 2 * (a : ℂ) * C₃) *
          ((2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ (1 / 2 : ℂ) *
            (C₃ ^ (1 / 4 : ℂ) * C₃ ^ (3 / 4 : ℂ))) := by rw [h2, hC]; ring
    _ = _ := by ring

/-- Weber index `ν` for the first parabolic cylinder basis function (`main.tex:243`). -/
def nearPointNu (α μ m k E a : ℝ) : ℂ :=
  (I * nearPointC2 α μ m k E a ^ 2 - 4 * I * nearPointC1 α μ m k E a * nearPointC3 α μ m k E a -
      4 * (nearPointC3 α μ m k E a) ^ (3 / 2 : ℂ)) /
    (8 * (nearPointC3 α μ m k E a) ^ (3 / 2 : ℂ))

/-- Definitional expansion of `nearPointNu`. -/
theorem nearPointNu_def (α μ m k E a : ℝ) : nearPointNu α μ m k E a =
    (I * nearPointC2 α μ m k E a ^ 2 - 4 * I * nearPointC1 α μ m k E a * nearPointC3 α μ m k E a -
        4 * (nearPointC3 α μ m k E a) ^ (3 / 2 : ℂ)) /
      (8 * (nearPointC3 α μ m k E a) ^ (3 / 2 : ℂ)) := by rfl

/-- Companion Weber index `υ` (`main.tex:245`). -/
def nearPointUpsilon (α μ m k E a : ℝ) : ℂ :=
  (-I * nearPointC2 α μ m k E a ^ 2 + 4 * I * nearPointC1 α μ m k E a * nearPointC3 α μ m k E a -
      4 * (nearPointC3 α μ m k E a) ^ (3 / 2 : ℂ)) /
    (8 * (nearPointC3 α μ m k E a) ^ (3 / 2 : ℂ))

/-- Definitional expansion of `nearPointUpsilon`. -/
theorem nearPointUpsilon_def (α μ m k E a : ℝ) : nearPointUpsilon α μ m k E a =
    (-I * nearPointC2 α μ m k E a ^ 2 +
        4 * I * nearPointC1 α μ m k E a * nearPointC3 α μ m k E a -
        4 * (nearPointC3 α μ m k E a) ^ (3 / 2 : ℂ)) /
      (8 * (nearPointC3 α μ m k E a) ^ (3 / 2 : ℂ)) := by rfl

/-- Identification of `nearPointNu` with the affine-Weber principal-branch formula for `C₃ ≠ 0`. -/
theorem nearPointNu_eq_principal {α μ m k E a : ℝ} (hC₃ : nearPointC3 α μ m k E a ≠ 0) :
    -1 / 2 + (nearPointC1 α μ m k E a -
        nearPointC2 α μ m k E a ^ 2 / (4 * nearPointC3 α μ m k E a)) /
        nearPointOmega α μ m k E a ^ 2 = nearPointNu α μ m k E a := by
  rw [nearPointOmega_def, nearPointNu_def]
  exact Complex.nu_principal_eq (nearPointC1 α μ m k E a) (nearPointC2 α μ m k E a) hC₃

/-- Companion index symmetry `nearPointUpsilon = -nearPointNu - 1` whenever `C₃ ≠ 0`. -/
theorem nearPointUpsilon_eq_neg_sub_one {α μ m k E a : ℝ} (hC₃ : nearPointC3 α μ m k E a ≠ 0) :
    nearPointUpsilon α μ m k E a = -nearPointNu α μ m k E a - 1 := by
  have h32 : (nearPointC3 α μ m k E a) ^ (3 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hC₃)
  rw [nearPointUpsilon_def, nearPointNu_def]; field_simp [h32]; ring

/-- Near-point general parabolic cylinder solution `Y₁(r)` (`main.tex:236–237`). -/
def nearPointSolY1 (α μ m k E a : ℝ) (c₁ c₂ : ℂ) (r : ℝ) : ℂ :=
  c₁ * Complex.parabolicCylinderD (nearPointNu α μ m k E a)
      (nearPointGamma α μ m k E a + nearPointOmega α μ m k E a * (r : ℂ)) +
    c₂ * Complex.parabolicCylinderD (nearPointUpsilon α μ m k E a)
      (I * nearPointGamma α μ m k E a + I * nearPointOmega α μ m k E a * (r : ℂ))

/-- Function-level defining formula for `nearPointSolY1`. -/
theorem nearPointSolY1_def (α μ m k E a : ℝ) (c₁ c₂ : ℂ) :
    nearPointSolY1 α μ m k E a c₁ c₂ = fun r : ℝ ↦
      c₁ * Complex.parabolicCylinderD (nearPointNu α μ m k E a)
          (nearPointGamma α μ m k E a + nearPointOmega α μ m k E a * (r : ℂ)) +
        c₂ * Complex.parabolicCylinderD (nearPointUpsilon α μ m k E a)
          (I * nearPointGamma α μ m k E a + I * nearPointOmega α μ m k E a * (r : ℂ)) := by rfl

/-- Pointwise defining formula for `nearPointSolY1`. -/
theorem nearPointSolY1_apply (α μ m k E a : ℝ) (c₁ c₂ : ℂ) (r : ℝ) :
    nearPointSolY1 α μ m k E a c₁ c₂ r =
      c₁ * Complex.parabolicCylinderD (nearPointNu α μ m k E a)
          (nearPointGamma α μ m k E a + nearPointOmega α μ m k E a * (r : ℂ)) +
        c₂ * Complex.parabolicCylinderD (nearPointUpsilon α μ m k E a)
          (I * nearPointGamma α μ m k E a + I * nearPointOmega α μ m k E a * (r : ℂ)) := by rfl

/-- Near-point general parabolic cylinder solution `Y₂(r)` by `(m, k) ↦ (-m, -k)`
(`main.tex:258–260`). -/
def nearPointSolY2 (α μ m k E a : ℝ) (c₃ c₄ : ℂ) (r : ℝ) : ℂ :=
  nearPointSolY1 α μ (-m) (-k) E a c₃ c₄ r

/-- Function-level defining formula for `nearPointSolY2`. -/
theorem nearPointSolY2_def (α μ m k E a : ℝ) (c₃ c₄ : ℂ) :
    nearPointSolY2 α μ m k E a c₃ c₄ = nearPointSolY1 α μ (-m) (-k) E a c₃ c₄ := by rfl

/-- Pointwise expansion of `nearPointSolY2` matching `main.tex:258–260`. -/
theorem nearPointSolY2_apply (α μ m k E a : ℝ) (c₃ c₄ : ℂ) (r : ℝ) :
    nearPointSolY2 α μ m k E a c₃ c₄ r =
      c₃ * Complex.parabolicCylinderD (nearPointNu α μ (-m) (-k) E a)
          (nearPointGamma α μ (-m) (-k) E a + nearPointOmega α μ (-m) (-k) E a * (r : ℂ)) +
        c₄ * Complex.parabolicCylinderD (nearPointUpsilon α μ (-m) (-k) E a)
          (I * nearPointGamma α μ (-m) (-k) E a +
            I * nearPointOmega α μ (-m) (-k) E a * (r : ℂ)) := by rfl

/-- `nearPointSolY1` solves `Y''(r) + nearPointQuadPotential α μ m k E a r * Y(r) = 0` on `ℝ`
whenever `nearPointC3 α μ m k E a ≠ 0`. -/
theorem nearPointSolY1_ode {α μ m k E a : ℝ} (hC₃ : nearPointC3 α μ m k E a ≠ 0)
    (c₁ c₂ : ℂ) (r : ℝ) :
    deriv (deriv (nearPointSolY1 α μ m k E a c₁ c₂)) r +
      nearPointQuadPotential α μ m k E a r * nearPointSolY1 α μ m k E a c₁ c₂ r = 0 := by
  have hfun : nearPointSolY1 α μ m k E a c₁ c₂ = fun t : ℝ ↦
      c₁ * Complex.parabolicCylinderD
          (-1 / 2 + (nearPointC1 α μ m k E a - nearPointC2 α μ m k E a ^ 2 /
              (4 * nearPointC3 α μ m k E a)) / nearPointOmega α μ m k E a ^ 2)
          (nearPointOmega α μ m k E a * (nearPointC2 α μ m k E a -
              2 * (a : ℂ) * nearPointC3 α μ m k E a) / (2 * nearPointC3 α μ m k E a) +
            nearPointOmega α μ m k E a * (t : ℂ)) +
        c₂ * Complex.parabolicCylinderD
          (-(-1 / 2 + (nearPointC1 α μ m k E a - nearPointC2 α μ m k E a ^ 2 /
              (4 * nearPointC3 α μ m k E a)) / nearPointOmega α μ m k E a ^ 2) - 1)
          (I * (nearPointOmega α μ m k E a * (nearPointC2 α μ m k E a -
              2 * (a : ℂ) * nearPointC3 α μ m k E a) / (2 * nearPointC3 α μ m k E a) +
            nearPointOmega α μ m k E a * (t : ℂ))) := by
    ext t; rw [nearPointSolY1_apply, nearPointNu_eq_principal hC₃,
      nearPointUpsilon_eq_neg_sub_one hC₃, nearPointGamma_eq_affine hC₃]; congr 2; ring_nf
  rw [hfun, nearPointQuadPotential_def]
  exact Complex.parabolicCylinderD_affine_linearComb_real_ode
    hC₃ (nearPointOmega_pow_four α μ m k E a) c₁ c₂ r

/-- `nearPointSolY2` solves `Y''(r) + nearPointQuadPotential α μ (-m) (-k) E a r * Y(r) = 0` on
`ℝ` whenever `nearPointC3 α μ (-m) (-k) E a ≠ 0`. -/
theorem nearPointSolY2_ode {α μ m k E a : ℝ} (hC₃ : nearPointC3 α μ (-m) (-k) E a ≠ 0)
    (c₃ c₄ : ℂ) (r : ℝ) :
    deriv (deriv (nearPointSolY2 α μ m k E a c₃ c₄)) r +
      nearPointQuadPotential α μ (-m) (-k) E a r * nearPointSolY2 α μ m k E a c₃ c₄ r = 0 := by
  rw [nearPointSolY2_def]; exact nearPointSolY1_ode hC₃ c₃ c₄ r

/-- `ℂ`-linear independence of the two Weber basis solutions in `nearPointSolY1` over `ℝ → ℂ`
whenever `nearPointC3 α μ m k E a ≠ 0`. -/
theorem linearIndependent_nearPointSolY1 {α μ m k E a : ℝ}
    (hC₃ : nearPointC3 α μ m k E a ≠ 0) :
    LinearIndependent ℂ ![nearPointSolY1 α μ m k E a 1 0, nearPointSolY1 α μ m k E a 0 1] := by
  have hvec : ![nearPointSolY1 α μ m k E a 1 0, nearPointSolY1 α μ m k E a 0 1] =
      ![fun r : ℝ ↦ Complex.parabolicCylinderD (nearPointNu α μ m k E a)
          (nearPointGamma α μ m k E a + nearPointOmega α μ m k E a * (r : ℂ)),
        fun r : ℝ ↦ Complex.parabolicCylinderD (-nearPointNu α μ m k E a - 1)
          (I * (nearPointGamma α μ m k E a + nearPointOmega α μ m k E a * (r : ℂ)))] := by
    ext i r; fin_cases i
    · simp [nearPointSolY1_apply]
    · dsimp; rw [nearPointSolY1_apply, nearPointUpsilon_eq_neg_sub_one hC₃]
      simp [mul_add, mul_assoc]
  rw [hvec]
  exact Complex.linearIndependent_parabolicCylinderD_affine_real
    (nearPointNu α μ m k E a) (nearPointGamma α μ m k E a) (nearPointOmega_ne_zero hC₃)

/-- `ℂ`-linear independence of the two Weber basis solutions in `nearPointSolY2` over `ℝ → ℂ`
whenever `nearPointC3 α μ (-m) (-k) E a ≠ 0`. -/
theorem linearIndependent_nearPointSolY2 {α μ m k E a : ℝ}
    (hC₃ : nearPointC3 α μ (-m) (-k) E a ≠ 0) :
    LinearIndependent ℂ ![nearPointSolY2 α μ m k E a 1 0, nearPointSolY2 α μ m k E a 0 1] := by
  simpa [nearPointSolY2_def] using linearIndependent_nearPointSolY1 hC₃

/-! ### Section 2: Negative-Lapse Real Formulas and Figure 3 Ordering -/

private lemma ofReal_cpow_half_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; norm_num

private lemma ofReal_cpow_half_of_neg {x : ℝ} (hx : x < 0) :
    (x : ℂ) ^ (1 / 2 : ℂ) = I * (Real.sqrt (-x) : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne)]
  have hlog : Complex.log (x : ℂ) = (Real.log (-x) : ℂ) + (Real.pi : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.log_re, abs_of_neg hx]
    · simp [Complex.log_im, Complex.arg_ofReal_of_neg hx]
  have hexp : Complex.exp ((Real.log (-x) : ℂ) * (1 / 2 : ℂ)) = (Real.sqrt (-x) : ℂ) := by
    rw [show (Real.log (-x) : ℂ) * (1 / 2 : ℂ) = ((Real.log (-x) * (1 / 2) : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (neg_pos.mpr hx)]
  rw [show Complex.log (x : ℂ) * (1 / 2 : ℂ) =
      (Real.log (-x) : ℂ) * (1 / 2 : ℂ) + (Real.pi : ℂ) / 2 * I by rw [hlog]; ring,
    Complex.exp_add, hexp, Complex.exp_pi_div_two_mul_I, mul_comm]

private lemma ofReal_cpow_three_halves_of_neg {x : ℝ} (hx : x < 0) :
    (x : ℂ) ^ (3 / 2 : ℂ) = -I * (((-x) * Real.sqrt (-x) : ℝ) : ℂ) := by
  rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, Complex.cpow_add _ _
    (Complex.ofReal_ne_zero.mpr hx.ne), Complex.cpow_one, ofReal_cpow_half_of_neg hx]
  push_cast; ring

private lemma div_mul_I_sqrt {A : ℝ} (hA : A < 0) (z y : ℂ) :
    z / (y * (I * (Real.sqrt (-A) : ℂ))) = z * I * (Real.sqrt (-A) : ℂ) / (y * (A : ℂ)) := by
  by_cases hy : y = 0
  · simp [hy]
  · have hq : Real.sqrt (-A) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hA)).ne'
    have hsq : (Real.sqrt (-A) : ℂ) ^ 2 = ((-A : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (neg_pos.mpr hA).le]
    field_simp [hy, Complex.ofReal_ne_zero.mpr hq, Complex.ofReal_ne_zero.mpr hA.ne,
      Complex.I_ne_zero]
    rw [hsq, I_sq]; push_cast; ring

private lemma nearPointC1_of_lapse_neg {α μ m k E a : ℝ} (hA : blackStringLapse α μ a < 0) :
    nearPointC1 α μ m k E a =
      (((α ^ 3 * a ^ 4 * (E ^ 2 + (k - α * m) ^ 2) + 12 * α ^ 4 * a ^ 3 * μ -
          2 * a * μ * (k - α * m) *
            (3 * α * Real.sqrt (-blackStringLapse α μ a) + 2 * k - 2 * α * m) -
          12 * α * μ ^ 2) / (α * (a ^ 4 * α ^ 3 - 4 * a * μ) ^ 2) : ℝ) : ℂ) := by
  rw [nearPointC1_def, ofReal_cpow_half_of_neg hA]
  have hI : -3 * I * (α : ℂ) * (I * (Real.sqrt (-blackStringLapse α μ a) : ℂ)) =
      ((3 * α * Real.sqrt (-blackStringLapse α μ a) : ℝ) : ℂ) := by
    ring_nf; rw [I_sq]; push_cast; ring
  rw [hI]; push_cast; rfl

private lemma nearPointC2_of_lapse_neg {α μ m k E a : ℝ} (hA : blackStringLapse α μ a < 0) :
    let q := Real.sqrt (-blackStringLapse α μ a)
    let A := blackStringLapse α μ a
    nearPointC2 α μ m k E a =
      (((3 * ((a ^ 3 * α ^ 3 - 2 * μ) * (α * m - k)) * q /
            (a ^ 3 * α * (a ^ 3 * α ^ 3 - 4 * μ) * A)) + 2 / a ^ 3 -
          3 * ((a ^ 6 * α ^ 6 + 6 * a ^ 3 * α ^ 3 * μ - 4 * μ ^ 2) * (α * m - k)) * q /
            (a ^ 3 * α * (a ^ 3 * α ^ 3 - 4 * μ) ^ 2 * A) -
          4 * (a ^ 3 * α ^ 3 - μ) * (k ^ 2 - 2 * α * k * m + α ^ 2 * m ^ 2) /
            (a ^ 2 * α * (a ^ 3 * α ^ 3 - 4 * μ) ^ 2) -
          2 * (a ^ 3 * α ^ 3 + 2 * μ) * (a ^ 6 * α ^ 6 + 2 * a ^ 4 * α ^ 2 * E ^ 2 +
            16 * a ^ 3 * α ^ 3 * μ - 8 * μ ^ 2) / (a ^ 4 * α ^ 3 - 4 * a * μ) ^ 3 : ℝ) : ℂ) := by
  rw [nearPointC2_def, ofReal_cpow_half_of_neg hA, div_mul_I_sqrt hA, div_mul_I_sqrt hA]
  push_cast; ring_nf; rw [I_sq]; ring

private lemma nearPointC3_of_lapse_neg {α μ m k E a : ℝ} (hA : blackStringLapse α μ a < 0) :
    let q := Real.sqrt (-blackStringLapse α μ a)
    let A := blackStringLapse α μ a
    nearPointC3 α μ m k E a =
      ((-3 / a ^ 4 +
          2 * α ^ 2 * E ^ 2 * (5 * a ^ 6 * α ^ 6 + 32 * a ^ 3 * α ^ 3 * μ + 8 * μ ^ 2) /
            (a ^ 3 * α ^ 3 - 4 * μ) ^ 4 +
          2 * (5 * a ^ 6 * α ^ 6 - 4 * a ^ 3 * α ^ 3 * μ + 8 * μ ^ 2) *
              (k ^ 2 - 2 * α * k * m + α ^ 2 * m ^ 2) /
            (a ^ 3 * α * (a ^ 3 * α ^ 3 - 4 * μ) ^ 3) -
          6 * ((a ^ 6 * α ^ 6 - 3 * a ^ 3 * α ^ 3 * μ + 5 * μ ^ 2) * (α * m - k)) * q /
            (a ^ 4 * α * (a ^ 3 * α ^ 3 - 4 * μ) ^ 2 * A) +
          6 * ((a ^ 9 * α ^ 9 + 14 * a ^ 6 * α ^ 6 * μ - 7 * a ^ 3 * α ^ 3 * μ ^ 2 +
                10 * μ ^ 3) * (α * m - k)) * q /
            (a ^ 4 * α * (a ^ 3 * α ^ 3 - 4 * μ) ^ 3 * A) +
          3 * (a ^ 12 * α ^ 12 + 44 * a ^ 9 * α ^ 9 * μ + 144 * a ^ 6 * α ^ 6 * μ ^ 2 -
                64 * a ^ 3 * α ^ 3 * μ ^ 3 + 64 * μ ^ 4) /
            (a ^ 4 * (a ^ 3 * α ^ 3 - 4 * μ) ^ 4) : ℝ) : ℂ) := by
  rw [nearPointC3_def, ofReal_cpow_half_of_neg hA, div_mul_I_sqrt hA, div_mul_I_sqrt hA]
  push_cast; ring_nf; rw [I_sq]; ring

private lemma sqrt_bounds {x l u : ℝ} (hu : 0 < u) (hl2 : l ^ 2 < x) (hu2 : x < u ^ 2) :
    l < Real.sqrt x ∧ Real.sqrt x < u := ⟨Real.lt_sqrt_of_sq_lt hl2, Real.sqrt_lt' hu |>.mpr hu2⟩

private lemma quad_ofReal_re (c₁ c₂ c₃ r a : ℝ) :
    ((c₁ : ℂ) + (c₂ : ℂ) * ((r : ℂ) - (a : ℂ)) + (c₃ : ℂ) * ((r : ℂ) - (a : ℂ)) ^ 2).re =
      c₁ + c₂ * (r - a) + c₃ * (r - a) ^ 2 := by norm_cast

/-- Quantitative verification of Figure 3 (`fig3.eps.png`, caption L252): at
`α = 0.5, μ = 1, m = 1, k = 2, E = 10` (`r = 200`, `a ∈ {0.1, 0.2, 0.3}`), all three quadratic
coefficients satisfy `C₃.re < 0` and the real potentials satisfy
`U_{0.1}(200).re < U_{0.2}(200).re < U_{0.3}(200).re < 0`. -/
theorem fig3_potential_ordering :
    (nearPointC3 0.5 1 1 2 10 0.1).re < 0 ∧ (nearPointC3 0.5 1 1 2 10 0.2).re < 0 ∧
      (nearPointC3 0.5 1 1 2 10 0.3).re < 0 ∧
      (nearPointQuadPotential 0.5 1 1 2 10 0.1 200).re <
        (nearPointQuadPotential 0.5 1 1 2 10 0.2 200).re ∧
      (nearPointQuadPotential 0.5 1 1 2 10 0.2 200).re <
        (nearPointQuadPotential 0.5 1 1 2 10 0.3 200).re ∧
      (nearPointQuadPotential 0.5 1 1 2 10 0.3 200).re < 0 := by
  have hA1 : blackStringLapse 0.5 1 0.1 < 0 := by rw [blackStringLapse_def]; norm_num
  have hA2 : blackStringLapse 0.5 1 0.2 < 0 := by rw [blackStringLapse_def]; norm_num
  have hA3 : blackStringLapse 0.5 1 0.3 < 0 := by rw [blackStringLapse_def]; norm_num
  have hq1 := sqrt_bounds (x := -blackStringLapse 0.5 1 0.1) (l := 178 / 20) (u := 179 / 20)
    (by norm_num) (by rw [blackStringLapse_def]; norm_num) (by rw [blackStringLapse_def]; norm_num)
  have hq2 := sqrt_bounds (x := -blackStringLapse 0.5 1 0.2) (l := 63 / 10) (u := 64 / 10)
    (by norm_num) (by rw [blackStringLapse_def]; norm_num) (by rw [blackStringLapse_def]; norm_num)
  have hq3 := sqrt_bounds (x := -blackStringLapse 0.5 1 0.3) (l := 309 / 60) (u := 310 / 60)
    (by norm_num) (by rw [blackStringLapse_def]; norm_num) (by rw [blackStringLapse_def]; norm_num)
  norm_num [blackStringLapse_def] at hq1 hq2 hq3
  have hc3_1 : (nearPointC3 0.5 1 1 2 10 0.1).re < 0 := by
    rw [nearPointC3_of_lapse_neg hA1, Complex.ofReal_re]
    norm_num [blackStringLapse_def]; linarith [hq1.1, hq1.2]
  have hc3_2 : (nearPointC3 0.5 1 1 2 10 0.2).re < 0 := by
    rw [nearPointC3_of_lapse_neg hA2, Complex.ofReal_re]
    norm_num [blackStringLapse_def]; linarith [hq2.1, hq2.2]
  have hc3_3 : (nearPointC3 0.5 1 1 2 10 0.3).re < 0 := by
    rw [nearPointC3_of_lapse_neg hA3, Complex.ofReal_re]
    norm_num [blackStringLapse_def]; linarith [hq3.1, hq3.2]
  let U (a : ℝ) : ℝ := (nearPointQuadPotential 0.5 1 1 2 10 a 200).re
  have hu1 : U 0.1 < -100000000 := by
    dsimp only [U]; rw [nearPointQuadPotential_def, nearPointC1_of_lapse_neg hA1,
      nearPointC2_of_lapse_neg hA1, nearPointC3_of_lapse_neg hA1, quad_ofReal_re]
    norm_num [blackStringLapse_def]; linarith [hq1.1, hq1.2]
  have hu2 : -100000000 < U 0.2 ∧ U 0.2 < -30000000 := by
    dsimp only [U]; rw [nearPointQuadPotential_def, nearPointC1_of_lapse_neg hA2,
      nearPointC2_of_lapse_neg hA2, nearPointC3_of_lapse_neg hA2, quad_ofReal_re]
    norm_num [blackStringLapse_def]
    exact ⟨by linarith [hq2.1, hq2.2], by linarith [hq2.1, hq2.2]⟩
  have hu3 : -30000000 < U 0.3 ∧ U 0.3 < 0 := by
    dsimp only [U]; rw [nearPointQuadPotential_def, nearPointC1_of_lapse_neg hA3,
      nearPointC2_of_lapse_neg hA3, nearPointC3_of_lapse_neg hA3, quad_ofReal_re]
    norm_num [blackStringLapse_def]
    exact ⟨by linarith [hq3.1, hq3.2], by linarith [hq3.1, hq3.2]⟩
  exact ⟨hc3_1, hc3_2, hc3_3, hu1.trans hu2.1, hu2.2.trans hu3.1, hu3.2⟩

/-! ### Section 3: `BPoly` Soundness and Exterior QNM Non-Real Eigenvalue Theorem -/

private def tEval (t : ℝ) : TPoly → ℝ | [] => 0 | c :: cs => (c : ℝ) + t * tEval t cs

private lemma tEval_tAdd (t : ℝ) (p q : TPoly) : tEval t (tAdd p q) = tEval t p + tEval t q := by
  induction p generalizing q with
  | nil => simp [tAdd, tEval]
  | cons a p ih =>
    cases q with | nil => simp [tAdd, tEval] | cons b q => simp [tAdd, tEval, ih]; ring

private lemma tEval_tNeg (t : ℝ) (p : TPoly) : tEval t (tNeg p) = -tEval t p := by
  induction p <;> simp [tNeg, tEval, *]; ring

private lemma tEval_tScale (t : ℝ) (c : Int) (p : TPoly) :
    tEval t (tScale c p) = (c : ℝ) * tEval t p := by
  induction p <;> simp [tScale, tEval, *]; ring

private lemma tEval_tMul (t : ℝ) (p q : TPoly) : tEval t (tMul p q) = tEval t p * tEval t q := by
  induction p <;> simp [tMul, tEval_tAdd, tEval_tScale, tEval, *]; ring

private lemma tEval_tTrim (t : ℝ) (p : TPoly) : tEval t (tTrim p) = tEval t p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [tTrim]; cases h : tTrim cs <;> rw [h] at ih
    · by_cases hc : c = 0 <;> simp [hc, tEval, ← ih]
    · simp [tEval, ← ih]

private lemma tEval_tPad (t : ℝ) (n : Nat) (p : TPoly) : tEval t (tPad n p) = tEval t p := by
  induction n generalizing p with | zero => rfl | succ n ih => cases p <;> simp [tPad, tEval, ih]

private lemma tEval_toBernsteinStep (t : ℝ) (ht : t ≠ 0) (acc : TPoly) (c : Int) :
    t * tEval ((1 - t) / t) (toBernsteinStep acc c) = tEval ((1 - t) / t) acc + t * (c : ℝ) := by
  cases acc with
  | nil => simp [toBernsteinStep, tEval]
  | cons a as => simp [toBernsteinStep, tEval, tEval_tAdd]; field_simp [ht]; ring

private lemma tEval_toBernsteinAux (t : ℝ) (ht : t ≠ 0) (acc p : TPoly) :
    t ^ p.length * tEval ((1 - t) / t) (toBernsteinAux acc p) =
      tEval ((1 - t) / t) acc + t * tEval t p := by
  induction p generalizing acc with
  | nil => simp [toBernsteinAux, tEval]
  | cons c cs ih =>
    simp only [toBernsteinAux, List.length_cons, pow_succ', mul_assoc]
    rw [ih (toBernsteinStep acc c), mul_add, tEval_toBernsteinStep t ht acc c]
    simp only [tEval]; ring

private lemma int_nonneg_of_intNonneg {c : Int} (h : intNonneg c = true) : (0 : ℝ) ≤ (c : ℝ) := by
  cases c with | ofNat n => simp | negSucc n => simp [intNonneg] at h

private lemma tEval_nonneg_of_all_intNonneg {v : ℝ} (hv : 0 ≤ v) {p : TPoly}
    (h : p.all intNonneg = true) : 0 ≤ tEval v p := by
  induction p with
  | nil => simp [tEval]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hc := int_nonneg_of_intNonneg h.1; have hcs := ih h.2; simp only [tEval]; positivity

private lemma tEval_pos_of_all_any {v : ℝ} (hv : 0 < v) {p : TPoly}
    (h1 : p.all intNonneg = true) (h2 : p.any intPos = true) : 0 < tEval v p := by
  induction p with
  | nil => simp at h2
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h1
    simp only [List.any_cons, Bool.or_eq_true] at h2
    have hcs0 := tEval_nonneg_of_all_intNonneg hv.le h1.2
    simp only [tEval]
    rcases h2 with hpos | htail
    · have hcpos : (0 : ℝ) < (c : ℝ) := by
        cases c with
        | ofNat n =>
          cases n with
          | zero => simp [intPos] at hpos
          | succ m =>
            rw [Int.ofNat_eq_natCast, Int.cast_natCast]; positivity
        | negSucc _ => simp [intPos] at hpos
      linarith [mul_nonneg hv.le hcs0]
    · have := int_nonneg_of_intNonneg h1.1; linarith [mul_pos hv (ih h1.2 htail)]

private lemma tEval_nonneg_of_bernstein {D : Nat} {p : TPoly} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h : (toBernsteinV (tPad (D + 1) p)).all intNonneg = true) : 0 ≤ tEval t p := by
  have h1 := tEval_nonneg_of_all_intNonneg (div_nonneg (sub_nonneg.mpr ht1.le) ht0.le) h
  have h2 := tEval_toBernsteinAux t ht0.ne' [] (tPad (D + 1) p)
  simp only [tEval, zero_add, tEval_tPad] at h2
  exact nonneg_of_mul_nonneg_right (h2 ▸ mul_nonneg (pow_nonneg ht0.le _) h1) ht0

private lemma tEval_pos_of_bernstein {D : Nat} {p : TPoly} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h1 : (toBernsteinV (tPad (D + 1) p)).all intNonneg = true)
    (h2 : (toBernsteinV (tPad (D + 1) p)).any intPos = true) : 0 < tEval t p := by
  have hp := tEval_pos_of_all_any (div_pos (sub_pos.mpr ht1) ht0) h1 h2
  have heq := tEval_toBernsteinAux t ht0.ne' [] (tPad (D + 1) p)
  simp only [tEval, zero_add, tEval_tPad] at heq
  exact pos_of_mul_pos_right (heq ▸ mul_pos (pow_pos ht0 _) hp) ht0.le

private def bEval (E2 P2 t : ℝ) : BPoly → ℝ
  | [] => 0 | (ie, ip, p) :: xs => E2 ^ ie * P2 ^ ip * tEval t p + bEval E2 P2 t xs

private lemma bEval_bInsert (E2 P2 t : ℝ) (ie ip : Nat) (p : TPoly) (xs : BPoly) :
    bEval E2 P2 t (bInsert ie ip p xs) = E2 ^ ie * P2 ^ ip * tEval t p + bEval E2 P2 t xs := by
  induction xs with
  | nil => simp [bInsert, bEval]
  | cons x xs ih =>
    rcases x with ⟨je, jp, q⟩; simp only [bInsert]; split_ifs with h1 h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩; simp only [bEval, tEval_tTrim, tEval_tAdd]; ring
    · simp only [bEval]
    · simp only [bEval, ih]; ring

private lemma bEval_bAdd (E2 P2 t : ℝ) (xs ys : BPoly) :
    bEval E2 P2 t (bAdd xs ys) = bEval E2 P2 t xs + bEval E2 P2 t ys := by
  induction xs with
  | nil => simp [bAdd, bEval]
  | cons x xs ih => rcases x with ⟨ie, ip, p⟩; simp [bAdd, bEval_bInsert, bEval, ih]; ring

private lemma bEval_bNeg (E2 P2 t : ℝ) (xs : BPoly) :
    bEval E2 P2 t (bNeg xs) = -bEval E2 P2 t xs := by
  induction xs with
  | nil => simp [bNeg, bEval]
  | cons x xs ih => rcases x with ⟨ie, ip, p⟩; simp [bNeg, bEval, tEval_tNeg, ih]; ring

private lemma bEval_bMulTerm (E2 P2 t : ℝ) (ie ip : Nat) (p : TPoly) (ys : BPoly) :
    bEval E2 P2 t (bMulTerm ie ip p ys) = E2 ^ ie * P2 ^ ip * tEval t p * bEval E2 P2 t ys := by
  induction ys with
  | nil => simp [bMulTerm, bEval]
  | cons y ys ih =>
    rcases y with ⟨je, jp, q⟩
    simp only [bMulTerm, bEval, tEval_tTrim, tEval_tMul, pow_add, ih]; ring

private lemma bEval_bMul (E2 P2 t : ℝ) (xs ys : BPoly) :
    bEval E2 P2 t (bMul xs ys) = bEval E2 P2 t xs * bEval E2 P2 t ys := by
  induction xs with
  | nil => simp [bMul, bEval]
  | cons x xs ih =>
    rcases x with ⟨ie, ip, p⟩; simp [bMul, bEval_bAdd, bEval_bMulTerm, bEval, ih]; ring

private lemma bEval_nonneg_of_all {D : Nat} {xs : BPoly} {E2 P2 t : ℝ} (hE : 0 ≤ E2)
    (hP : 0 ≤ P2) (ht0 : 0 < t) (ht1 : t < 1)
    (h : xs.all (fun (_, _, p) ↦ (toBernsteinV (tPad (D + 1) p)).all intNonneg) = true) :
    0 ≤ bEval E2 P2 t xs := by
  induction xs with
  | nil => simp [bEval]
  | cons x xs ih =>
    rcases x with ⟨ie, ip, p⟩; simp only [List.all_cons, Bool.and_eq_true] at h
    have hp := tEval_nonneg_of_bernstein ht0 ht1 h.1; have hxs := ih h.2
    simp only [bEval]; positivity

private lemma bEval_pos_of_bernsteinAllPos {D : Nat} {xs : BPoly} {E2 P2 t : ℝ} (hE : 0 ≤ E2)
    (hP : 0 ≤ P2) (ht0 : 0 < t) (ht1 : t < 1) (h : bernsteinAllPos D xs = true) :
    0 < bEval E2 P2 t xs := by
  simp only [bernsteinAllPos, Bool.and_eq_true] at h; rcases h with ⟨hall, hany⟩
  induction xs with
  | nil => simp at hany
  | cons x xs ih =>
    rcases x with ⟨ie, ip, p⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.any_cons, Bool.or_eq_true] at hany; simp only [bEval]
    rcases hany with hhead | htail
    · simp only [Bool.and_eq_true, beq_iff_eq] at hhead; rcases hhead with ⟨⟨rfl, rfl⟩, hpos⟩
      have hp := tEval_pos_of_bernstein ht0 ht1 hall.1 hpos
      have hxs := bEval_nonneg_of_all hE hP ht0 ht1 hall.2; simp only [pow_zero, one_mul]; linarith
    · have hp := tEval_nonneg_of_bernstein ht0 ht1 hall.1
      have hxs := ih hall.2 htail; have : 0 ≤ E2 ^ ie * P2 ^ ip * tEval t p := by positivity
      linarith

private def pairEval (p s E2 P2 t : ℝ) (x : BPoly × BPoly) : ℂ :=
  (bEval E2 P2 t x.1 : ℂ) + I * (p : ℂ) * (s : ℂ) * (bEval E2 P2 t x.2 : ℂ)

private lemma pairEval_re (p s E2 P2 t : ℝ) (x : BPoly × BPoly) :
    (pairEval p s E2 P2 t x).re = bEval E2 P2 t x.1 := by simp [pairEval]

private lemma pairEval_pairMul {p s E2 P2 t : ℝ} (hp2 : P2 = p ^ 2) (hs2 : t = s ^ 2)
    (x y : BPoly × BPoly) :
    pairEval p s E2 P2 t (pairMul x y) = pairEval p s E2 P2 t x * pairEval p s E2 P2 t y := by
  have hP2t : bEval E2 P2 t [(0, 1, [0, 1])] = p ^ 2 * s ^ 2 := by simp [bEval, tEval, hp2, hs2]
  simp only [pairEval, pairMul, bEval_bAdd, bEval_bNeg, bEval_bMul, hP2t]; push_cast
  ring_nf; rw [I_sq]; ring

private lemma pairEval_bpC1 (E2 P2 t p s : ℝ) :
    pairEval p s E2 P2 t (bpC1r, bpC1i) =
      ((4 * E2 + 4 * P2 * t - 3 * t ^ 2 - 6 * t + 9 : ℝ) : ℂ) +
        I * (p : ℂ) * (s : ℂ) * ((6 - 6 * t : ℝ) : ℂ) := by
  simp only [pairEval, bpC1r, bpC1i, bEval, tEval]; push_cast; ring

private lemma pairEval_bpC2 (E2 P2 t p s : ℝ) :
    pairEval p s E2 P2 t (bpC2r, bpC2i) =
      ((8 * E2 * (t - 3) + 4 * P2 * (-t ^ 2 - 3 * t) + 6 * t ^ 3 - 6 * t ^ 2 +
          54 * t - 54 : ℝ) : ℂ) +
        I * (p : ℂ) * (s : ℂ) * ((9 * t ^ 2 + 18 * t - 27 : ℝ) : ℂ) := by
  simp only [pairEval, bpC2r, bpC2i, bEval, tEval]; push_cast; ring

private lemma pairEval_bpC3 (E2 P2 t p s : ℝ) :
    pairEval p s E2 P2 t (bpC3r, bpC3i) =
      ((16 * E2 * (t ^ 2 - 18 * t + 27) + 16 * P2 * (t ^ 3 + 9 * t) - 36 * t ^ 4 +
          360 * t ^ 2 - 1296 * t + 972 : ℝ) : ℂ) +
        I * (p : ℂ) * (s : ℂ) * ((-45 * t ^ 3 - 9 * t ^ 2 - 351 * t + 405 : ℝ) : ℂ) := by
  simp only [pairEval, bpC3r, bpC3i, bEval, tEval]; push_cast; ring

private lemma exterior_rescaling {α μ m k E a : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (ha : horizonRadius α μ < a) :
    let t := 1 - 4 * μ / (α ^ 3 * a ^ 3); let s := Real.sqrt t
    let p := (k - m * α) / (α ^ 2 * a); let eps := E / (α ^ 2 * a)
    0 < a ∧ 0 < t ∧ t < 1 ∧ 0 < s ∧ s ^ 2 = t ∧
      4 * (t : ℂ) ^ 2 * (a : ℂ) ^ 2 * nearPointC1 α μ m k E a =
        pairEval p s (eps ^ 2) (p ^ 2) t (bpC1r, bpC1i) ∧
      4 * (t : ℂ) ^ 3 * (a : ℂ) ^ 3 * nearPointC2 α μ m k E a =
        pairEval p s (eps ^ 2) (p ^ 2) t (bpC2r, bpC2i) ∧
      16 * (t : ℂ) ^ 4 * (a : ℂ) ^ 4 * nearPointC3 α μ m k E a =
        pairEval p s (eps ^ 2) (p ^ 2) t (bpC3r, bpC3i) := by
  intro t s p eps
  have ha0 : 0 < a := (horizonRadius_pos hα hμ).trans ha
  have hlt_mu : 4 * μ < α ^ 3 * a ^ 3 := by
    have hlt3 : 4 * μ / α ^ 3 < a ^ 3 := by
      rw [← horizonRadius_pow_three hα hμ.le]
      exact pow_lt_pow_left₀ ha (horizonRadius_pos hα hμ).le (by norm_num)
    have := mul_lt_mul_of_pos_right hlt3 (pow_pos hα 3)
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hα.ne')] at this; linarith
  have ht0 : 0 < t := by
    rw [show t = 1 - 4 * μ / (α ^ 3 * a ^ 3) from rfl, sub_pos, div_lt_one (by positivity)]
    exact hlt_mu
  have ht1 : t < 1 := by
    dsimp only [t]; linarith [show (0 : ℝ) < 4 * μ / (α ^ 3 * a ^ 3) by positivity]
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht0
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht0.le
  have hApos := (blackStringLapse_pos_iff hα hμ ha0).2 ha
  have hAeq : blackStringLapse α μ a = (α * a * s) ^ 2 := by
    rw [blackStringLapse_def, mul_pow, mul_pow, hs2]; dsimp only [t]; field_simp [hα.ne', ha0.ne']
  have hsqA : (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ) = ((α * a * s : ℝ) : ℂ) := by
    rw [ofReal_cpow_half_of_nonneg hApos.le, hAeq, Real.sqrt_sq (by positivity)]
  have h4mu : (μ : ℂ) = (1 - (t : ℂ)) * (α : ℂ) ^ 3 * (a : ℂ) ^ 3 / 4 := by
    exact_mod_cast (by dsimp only [t]; field_simp [hα.ne', ha0.ne']; ring :
      μ = (1 - t) * α ^ 3 * a ^ 3 / 4)
  have hk : (k : ℂ) = (α : ℂ) * (m : ℂ) + (α : ℂ) ^ 2 * (a : ℂ) * (p : ℂ) := by
    exact_mod_cast (by dsimp only [p]; field_simp [hα.ne', ha0.ne']; ring :
      k = α * m + α ^ 2 * a * p)
  have hE : (E : ℂ) = (α : ℂ) ^ 2 * (a : ℂ) * (eps : ℂ) := by
    exact_mod_cast (by dsimp only [eps]; field_simp [hα.ne', ha0.ne'] : E = α ^ 2 * a * eps)
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hs2C : (s : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast hs2
  refine ⟨ha0, ht0, ht1, hs0, hs2, ?_, ?_, ?_⟩
  · rw [nearPointC1_def, pairEval_bpC1, hsqA, h4mu, hk, hE]; push_cast
    field_simp [hαC, haC, htC]; ring
  · rw [nearPointC2_def, pairEval_bpC2, hsqA, h4mu, hk, hE]; push_cast
    field_simp [hαC, haC, htC, hsC]; rw [← hs2C]; ring
  · rw [nearPointC3_def, pairEval_bpC3, hsqA, h4mu, hk, hE]; push_cast
    field_simp [hαC, haC, htC, hsC]; rw [← hs2C]; ring

/-- Exterior strict positive real part `(nearPointC3 α μ m k E a).re > 0` and nonvanishing for
`α > 0`, `μ > 0`, `a > horizonRadius α μ`, and all real `m, k, E`. -/
theorem nearPointC3_re_pos_of_gt_horizonRadius {α μ m k E a : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (ha : horizonRadius α μ < a) :
    0 < (nearPointC3 α μ m k E a).re ∧ nearPointC3 α μ m k E a ≠ 0 := by
  obtain ⟨ha0, ht0, ht1, _, _, _, _, hC3⟩ :=
    exterior_rescaling (m := m) (k := k) (E := E) hα hμ ha
  set t := 1 - 4 * μ / (α ^ 3 * a ^ 3); set p := (k - m * α) / (α ^ 2 * a)
  set eps := E / (α ^ 2 * a)
  have h1 := congrArg Complex.re hC3
  have hL : (16 * (t : ℂ) ^ 4 * (a : ℂ) ^ 4 * nearPointC3 α μ m k E a).re =
      16 * t ^ 4 * a ^ 4 * (nearPointC3 α μ m k E a).re := by
    rw [show 16 * (t : ℂ) ^ 4 * (a : ℂ) ^ 4 = ((16 * t ^ 4 * a ^ 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [hL, pairEval_bpC3] at h1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, Complex.ofReal_im, sub_zero, mul_zero, add_zero] at h1
  have hpos_rhs : 0 < 16 * eps ^ 2 * ((1 - t) * (17 - t) + 10) +
      16 * p ^ 2 * (t ^ 3 + 9 * t) + 36 * (1 - t) * (t ^ 3 + t ^ 2 + 9 * (1 - t) + 18) := by
    have hE2 : 0 ≤ eps ^ 2 := sq_nonneg _; have hP2 : 0 ≤ p ^ 2 := sq_nonneg _
    have hc1 : 0 < (1 - t) * (17 - t) + 10 := by nlinarith
    have hc2 : 0 < t ^ 3 + 9 * t := by positivity
    have hc3 : 0 < t ^ 3 + t ^ 2 + 9 * (1 - t) + 18 := by positivity
    nlinarith
  have hre : 0 < (nearPointC3 α μ m k E a).re :=
    pos_of_mul_pos_right (by linarith : 0 < 16 * t ^ 4 * a ^ 4 * (nearPointC3 α μ m k E a).re)
      (by positivity)
  refine ⟨hre, fun h0 ↦ ?_⟩
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Nonvanishing of `nearPointC3` outside the horizon for all real `m, k, E`. -/
theorem nearPointC3_ne_zero_of_gt_horizonRadius {α μ m k E a : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (ha : horizonRadius α μ < a) : nearPointC3 α μ m k E a ≠ 0 :=
  (nearPointC3_re_pos_of_gt_horizonRadius (m := m) (k := k) (E := E) hα hμ ha).2

/-- Nonvanishing imaginary part of `nearPointC3` outside the horizon whenever `k ≠ m * α`. -/
theorem nearPointC3_im_ne_zero_of_gt_horizonRadius {α μ m k E a : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (ha : horizonRadius α μ < a) (hkm : k ≠ m * α) : (nearPointC3 α μ m k E a).im ≠ 0 := by
  obtain ⟨ha0, ht0, ht1, hs0, _, _, _, hC3⟩ :=
    exterior_rescaling (m := m) (k := k) (E := E) hα hμ ha
  set t := 1 - 4 * μ / (α ^ 3 * a ^ 3); set p := (k - m * α) / (α ^ 2 * a)
  have h1 := congrArg Complex.im hC3
  have hL : (16 * (t : ℂ) ^ 4 * (a : ℂ) ^ 4 * nearPointC3 α μ m k E a).im =
      16 * t ^ 4 * a ^ 4 * (nearPointC3 α μ m k E a).im := by
    rw [show 16 * (t : ℂ) ^ 4 * (a : ℂ) ^ 4 = ((16 * t ^ 4 * a ^ 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.im_ofReal_mul]
  rw [hL, pairEval_bpC3] at h1
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, mul_zero, one_mul] at h1
  have hfac : -45 * t ^ 3 - 9 * t ^ 2 - 351 * t + 405 =
      9 * (1 - t) * (5 * t ^ 2 + 6 * t + 45) := by ring
  have hp0 : p ≠ 0 := div_ne_zero (sub_ne_zero.mpr hkm) (by positivity)
  have hpoly : 9 * (1 - t) * (5 * t ^ 2 + 6 * t + 45) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ht1.ne'))
      (show 0 < 5 * t ^ 2 + 6 * t + 45 by positivity).ne'
  exact right_ne_zero_of_mul (by rw [h1, hfac]; exact mul_ne_zero (mul_ne_zero hp0 hs0.ne') hpoly)

/-- Strict positivity of `((C₂² - 4 C₁ C₃)² * (star C₃)³).re` and
`16 * (‖C₃‖²)³ + ((C₂² - 4 C₁ C₃)² * (star C₃)³).re` outside the horizon (`α > 0`, `μ > 0`,
`a > horizonRadius α μ`) for all real `m, k, E`, via `bpQnmNum_bernstein_pos`. -/
theorem exterior_discriminant_pos {α μ m k E a : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (ha : horizonRadius α μ < a) :
    let C₁ := nearPointC1 α μ m k E a; let C₂ := nearPointC2 α μ m k E a
    let C₃ := nearPointC3 α μ m k E a; let W := C₂ ^ 2 - 4 * C₁ * C₃
    0 < (W ^ 2 * star C₃ ^ 3).re ∧ 0 < 16 * (‖C₃‖ ^ 2) ^ 3 + (W ^ 2 * star C₃ ^ 3).re := by
  intro C₁ C₂ C₃ W
  obtain ⟨ha0, ht0, ht1, hs0, hs2, hC1, hC2, hC3⟩ :=
    exterior_rescaling (m := m) (k := k) (E := E) hα hμ ha
  set t := 1 - 4 * μ / (α ^ 3 * a ^ 3); set s := Real.sqrt t
  set p := (k - m * α) / (α ^ 2 * a); set eps := E / (α ^ 2 * a)
  have hW : 16 * (t : ℂ) ^ 6 * (a : ℂ) ^ 6 * W = pairEval p s (eps ^ 2) (p ^ 2) t bpW := by
    have hm0 := pairEval_pairMul (p := p) (s := s) (E2 := eps ^ 2) rfl hs2.symm
      (bpC2r, bpC2i) (bpC2r, bpC2i)
    have hm2 := pairEval_pairMul (p := p) (s := s) (E2 := eps ^ 2) rfl hs2.symm
      (bpC1r, bpC1i) (bpC3r, bpC3i)
    have hW1 : pairEval p s (eps ^ 2) (p ^ 2) t bpW =
        pairEval p s (eps ^ 2) (p ^ 2) t (bpC2r, bpC2i) ^ 2 -
          pairEval p s (eps ^ 2) (p ^ 2) t (bpC1r, bpC1i) *
            pairEval p s (eps ^ 2) (p ^ 2) t (bpC3r, bpC3i) := by
      simp only [bpW, pairEval, bEval_bAdd, bEval_bNeg]
      simp only [pairEval] at hm0 hm2
      push_cast; linear_combination hm0 - hm2
    rw [hW1, ← hC1, ← hC2, ← hC3]; dsimp only [W]; ring
  have hC3bar : 16 * (t : ℂ) ^ 4 * (a : ℂ) ^ 4 * star C₃ =
      pairEval p s (eps ^ 2) (p ^ 2) t bpC3bar := by
    have hconj := congrArg star hC3
    have hL : star (16 * (t : ℂ) ^ 4 * (a : ℂ) ^ 4 * C₃) =
        16 * (t : ℂ) ^ 4 * (a : ℂ) ^ 4 * star C₃ := by
      rw [star_mul, star_mul, star_mul, Complex.star_def]
      simp only [map_ofNat, map_pow, Complex.conj_ofReal]; ring
    have hR : star (pairEval p s (eps ^ 2) (p ^ 2) t (bpC3r, bpC3i)) =
        pairEval p s (eps ^ 2) (p ^ 2) t bpC3bar := by
      simp only [pairEval, bpC3bar, bEval_bNeg, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rwa [hL, hR] at hconj
  have hprod : ((16 * t ^ 6 * a ^ 6) ^ 2 * (16 * t ^ 4 * a ^ 4) ^ 3 : ℝ) *
      (W ^ 2 * star C₃ ^ 3).re = bEval (eps ^ 2) (p ^ 2) t bpQnmNum := by
    have hpe : pairEval p s (eps ^ 2) (p ^ 2) t
        (pairMul (pairMul bpW bpW) (pairMul bpC3bar (pairMul bpC3bar bpC3bar))) =
        pairEval p s (eps ^ 2) (p ^ 2) t bpW ^ 2 *
          pairEval p s (eps ^ 2) (p ^ 2) t bpC3bar ^ 3 := by
      rw [pairEval_pairMul rfl hs2.symm, pairEval_pairMul rfl hs2.symm,
        pairEval_pairMul rfl hs2.symm, pairEval_pairMul rfl hs2.symm]; ring
    have hre := congrArg Complex.re hpe; rw [pairEval_re] at hre
    change bEval (eps ^ 2) (p ^ 2) t bpQnmNum = _ at hre; rw [hre, ← hW, ← hC3bar]
    have halg : (16 * (t : ℂ) ^ 6 * (a : ℂ) ^ 6 * W) ^ 2 *
          (16 * (t : ℂ) ^ 4 * (a : ℂ) ^ 4 * star C₃) ^ 3 =
        (((16 * t ^ 6 * a ^ 6) ^ 2 * (16 * t ^ 4 * a ^ 4) ^ 3 : ℝ) : ℂ) *
          (W ^ 2 * star C₃ ^ 3) := by push_cast; ring
    rw [halg, Complex.re_ofReal_mul]
  have hpos := bEval_pos_of_bernsteinAllPos (sq_nonneg eps) (sq_nonneg p) ht0 ht1
    bpQnmNum_bernstein_pos
  have hre : 0 < (W ^ 2 * star C₃ ^ 3).re :=
    pos_of_mul_pos_right (hprod.symm ▸ hpos) (by positivity)
  have hnorm : 0 ≤ 16 * (‖C₃‖ ^ 2) ^ 3 := by positivity
  exact ⟨hre, by linarith⟩

/-- **Exterior QNM non-real eigenvalue theorem (`main.tex:264–266`)**: outside the horizon (`α > 0`,
`μ > 0`, `a > horizonRadius α μ`), for every real `(m, k, E)`, BOTH `nearPointNu` and
`nearPointUpsilon` have nonzero imaginary parts. -/
theorem exterior_nearPointNu_upsilon_im_ne_zero {α μ m k E a : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (ha : horizonRadius α μ < a) :
    (nearPointNu α μ m k E a).im ≠ 0 ∧ (nearPointUpsilon α μ m k E a).im ≠ 0 := by
  set C₁ := nearPointC1 α μ m k E a; set C₂ := nearPointC2 α μ m k E a
  set C₃ := nearPointC3 α μ m k E a; set W := C₂ ^ 2 - 4 * C₁ * C₃
  have hC3 : C₃ ≠ 0 := nearPointC3_ne_zero_of_gt_horizonRadius hα hμ ha
  have hC3_32 : C₃ ^ (3 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hC3)
  have hre := (exterior_discriminant_pos (m := m) (k := k) (E := E) hα hμ ha).1
  have hnu_sq : (nearPointNu α μ m k E a + 1 / 2) ^ 2 =
      -(W ^ 2 * star C₃ ^ 3) / ((64 * (‖C₃‖ ^ 2) ^ 3 : ℝ) : ℂ) := by
    have hpow : (C₃ ^ (3 / 2 : ℂ)) ^ 2 = C₃ ^ 3 := by
      rw [sq, ← Complex.cpow_add _ _ hC3, show (3 / 2 : ℂ) + 3 / 2 = ((3 : ℕ) : ℂ) by norm_num,
        Complex.cpow_natCast]
    have hconj : C₃ * star C₃ = ((‖C₃‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hhalf : nearPointNu α μ m k E a + 1 / 2 = I * W / (8 * C₃ ^ (3 / 2 : ℂ)) := by
      change (I * C₂ ^ 2 - 4 * I * C₁ * C₃ - 4 * C₃ ^ (3 / 2 : ℂ)) / (8 * C₃ ^ (3 / 2 : ℂ)) +
        1 / 2 = I * W / (8 * C₃ ^ (3 / 2 : ℂ))
      field_simp [hC3_32]; dsimp only [W]; ring
    have hstar0 : star C₃ ≠ 0 := star_ne_zero.mpr hC3
    rw [hhalf, div_pow, mul_pow, I_sq, mul_pow, hpow]
    calc -1 * W ^ 2 / (8 ^ 2 * C₃ ^ 3)
        = (-1 * W ^ 2 * star C₃ ^ 3) / (8 ^ 2 * (C₃ * star C₃) ^ 3) := by field_simp [hC3, hstar0]
      _ = _ := by rw [hconj]; push_cast; ring
  have hsq_re_neg : ((nearPointNu α μ m k E a + 1 / 2) ^ 2).re < 0 := by
    have hden : 0 < 64 * (‖C₃‖ ^ 2) ^ 3 := by
      have : 0 < ‖C₃‖ := norm_pos_iff.mpr hC3; positivity
    rw [hnu_sq, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul,
      Complex.neg_re]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hden) (neg_lt_zero.mpr hre)
  have hnu_im : (nearPointNu α μ m k E a).im ≠ 0 := by
    intro him; set z := nearPointNu α μ m k E a + 1 / 2
    have hzim : z.im = 0 := by simp [z, him]
    have hre0 : 0 ≤ (z ^ 2).re := by rw [sq, Complex.mul_re, hzim]; nlinarith
    linarith
  have hup_im : (nearPointUpsilon α μ m k E a).im ≠ 0 := by
    rw [nearPointUpsilon_eq_neg_sub_one hC3]; simpa using hnu_im
  exact ⟨hnu_im, hup_im⟩

/-- Outside the horizon, no real energy `E` makes `nearPointNu` or `nearPointUpsilon` equal any
real number `ν : ℝ` (in particular any integer `n : ℕ`). -/
theorem exterior_no_real_eigenvalue {α μ m k E a ν : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (ha : horizonRadius α μ < a) :
    nearPointNu α μ m k E a ≠ (ν : ℂ) ∧ nearPointUpsilon α μ m k E a ≠ (ν : ℂ) := by
  obtain ⟨hnu, hup⟩ := exterior_nearPointNu_upsilon_im_ne_zero (m := m) (k := k) (E := E) hα hμ ha
  refine ⟨fun h ↦ hnu ?_, fun h ↦ hup ?_⟩ <;>
    [have := congrArg Complex.im h; have := congrArg Complex.im h] <;>
    · rw [Complex.ofReal_im] at this; exact this

/-! ### Section 4: Interior-Horizon Real-Energy Counterexample (IVT Witness) -/

/-- Inside the horizon (`0 < a < horizonRadius α μ`, so `A(a) < 0`), real energies CAN produce
real Weber indices `ν(E) = 0`: at `α = 1, μ = 5/4, a = 1, m = 0, k = 3`, we have `1 < r_h`,
`A(1) = -4 < 0`, and there exists `E ∈ [3, 4]` with `nearPointNu 1 (5/4) 0 3 E 1 = 0`. -/
theorem interior_horizon_real_energy_witness :
    (1 : ℝ) < horizonRadius 1 (5 / 4) ∧ blackStringLapse 1 (5 / 4) 1 = -4 ∧
      ∃ E ∈ Set.Icc (3 : ℝ) 4, nearPointNu 1 (5 / 4) 0 3 E 1 = 0 := by
  have h1lt : (1 : ℝ) < horizonRadius 1 (5 / 4) := by
    have h3 : (1 : ℝ) ^ 3 < horizonRadius 1 (5 / 4) ^ 3 := by
      rw [horizonRadius_pow_three one_pos (by norm_num)]; norm_num
    exact lt_of_not_ge fun hle ↦
      absurd (pow_le_pow_left₀ (horizonRadius_pos one_pos (by norm_num)).le hle 3) (not_le.mpr h3)
  have hA : blackStringLapse 1 (5 / 4) 1 = -4 := by rw [blackStringLapse_def]; norm_num
  have hAneg : blackStringLapse 1 (5 / 4) 1 < 0 := by linarith
  have hq : Real.sqrt (-blackStringLapse 1 (5 / 4) 1) = 2 := by
    rw [hA, show (-(-4 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let c1 : ℝ → ℝ := fun E ↦ E ^ 2 / 16 - 339 / 64
  let c2 : ℝ → ℝ := fun E ↦ 7 * E ^ 2 / 32 + 291 / 64
  let c3 : ℝ → ℝ := fun E ↦ 115 * E ^ 2 / 256 - 19485 / 2048
  let f : ℝ → ℝ := fun E ↦
    -1 / 2 - (c2 E ^ 2 - 4 * c1 E * c3 E) / (8 * ((-c3 E) * Real.sqrt (-c3 E)))
  have hc3_neg : ∀ E ∈ Set.Icc (3 : ℝ) 4, c3 E < 0 := fun E hE ↦ by
    have hE2 : E ^ 2 ≤ 16 := by nlinarith [hE.1, hE.2]
    dsimp only [c3]; linarith
  have hnu_eq : ∀ E ∈ Set.Icc (3 : ℝ) 4, nearPointNu 1 (5 / 4) 0 3 E 1 = ((f E : ℝ) : ℂ) := by
    intro E hE
    have hC1 : nearPointC1 1 (5 / 4) 0 3 E 1 = ((c1 E : ℝ) : ℂ) := by
      rw [nearPointC1_of_lapse_neg hAneg, hq]; dsimp only [c1]; norm_num; ring
    have hC2 : nearPointC2 1 (5 / 4) 0 3 E 1 = ((c2 E : ℝ) : ℂ) := by
      rw [nearPointC2_of_lapse_neg hAneg, hq, hA]; dsimp only [c2]; norm_num; ring
    have hC3 : nearPointC3 1 (5 / 4) 0 3 E 1 = ((c3 E : ℝ) : ℂ) := by
      rw [nearPointC3_of_lapse_neg hAneg, hq, hA]; dsimp only [c3]; norm_num; ring
    have hc3_lt := hc3_neg E hE; have hneg_pos : 0 < -c3 E := neg_pos.mpr hc3_lt
    have hc3_ne : (c3 E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc3_lt.ne
    have hsq_ne : (Real.sqrt (-c3 E) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hneg_pos).ne'
    rw [nearPointNu_def, hC1, hC2, hC3, ofReal_cpow_three_halves_of_neg hc3_lt]
    dsimp only [f]; push_cast; field_simp [hc3_ne, hsq_ne, Complex.I_ne_zero]; ring
  have hf_cont : ContinuousOn f (Set.Icc (3 : ℝ) 4) := by
    have hnum : Continuous (fun E ↦ c2 E ^ 2 - 4 * c1 E * c3 E) := by
      dsimp only [c1, c2, c3]; fun_prop
    have hden : Continuous (fun E ↦ 8 * ((-c3 E) * Real.sqrt (-c3 E))) := by
      dsimp only [c3]; fun_prop
    refine continuousOn_const.sub (hnum.continuousOn.div hden.continuousOn fun E hE ↦ ?_)
    have := neg_pos.mpr (hc3_neg E hE); positivity
  have hf3 : 0 < f 3 := by
    have hsq : 4 * (11205 / 2048 : ℝ) * Real.sqrt (11205 / 2048) < 2004003 / 32768 := by
      have h2 : (4 * (11205 / 2048 : ℝ) * Real.sqrt (11205 / 2048)) ^ 2 <
          (2004003 / 32768 : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (11205 / 2048 : ℝ)]
    have hden : 0 < 8 * ((11205 / 2048 : ℝ) * Real.sqrt (11205 / 2048)) := by positivity
    have hnum : c2 3 ^ 2 - 4 * c1 3 * c3 3 = -2004003 / 32768 := by
      dsimp only [c1, c2, c3]; norm_num
    have hc3v : -c3 3 = 11205 / 2048 := by dsimp only [c3]; norm_num
    dsimp only [f]; rw [hnum, hc3v, sub_pos, neg_div, div_lt_iff₀ hden]; linarith
  have hf4 : f 4 < 0 := by
    dsimp only [f]; norm_num [c1, c2, c3]
    have : 0 < (811425 / 32768 : ℝ) /
        (8 * (4765 / 2048 * (Real.sqrt 4765 / Real.sqrt 2048))) := by positivity
    linarith
  obtain ⟨E, hE, hroot⟩ :=
    intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 4) hf_cont ⟨hf4.le, hf3.le⟩
  exact ⟨h1lt, hA, E, hE, by rw [hnu_eq E hE, hroot, Complex.ofReal_zero]⟩

end

end Papers.arxiv_2403_17604
