module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Discrete constant mean curvature cylinders and isothermic tori", arXiv:2401.06570 (v1),
   https://arxiv.org/abs/2401.06570v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06570.Basic
import Mathlib.Analysis.Real.Cardinality

/-!
# Discrete Isothermic Surfaces, Associated Flat Connections, and Darboux Transformations

Formalization of the integrable structure of discrete isothermic surfaces in `ℍ` and their
Darboux transformations from Joseph Cho, Katrin Leschke, and Yuta Ogata, *Discrete constant mean
curvature cylinders and isothermic tori* (`arXiv:2401.06570v1`,
`CLO_discTori.tex`, Section 2.2.1–2.2.2).

## Main declarations

- `IsDiscreteIsothermic`, `isDiscreteIsothermic_scale`: discrete isothermic surfaces
  `f : ℤ × ℤ → ℍ` with cross-ratio factorising functions `(μh, μv)` and invariance under global
  nonzero scaling.
- `dualFormH`, `dualFormV`, `IsClosedDualForm`, `IsChristoffelDual`,
  `isDiscreteIsothermic_closedDualForm`, `exists_christoffelDual_of_isClosedDualForm`,
  `exists_christoffelDual_of_isDiscreteIsothermic`, `isChristoffelDual_unique_up_to_const`,
  `isChristoffelDual_isDiscreteIsothermic`: the closed dual `1`-form `ω`, existence and uniqueness
  up to translation of the Christoffel dual `f*`, and isothermicity of `f*`.
- `edgeMatD`, `retractionMat`, `edgeMatR`, `edgeMatR_eq_one_add_smul_retractionMat`,
  `edgeMatR_eq_pairProj_combo`, `edgeMatD_inv`, `edgeMatR_inv`, `surfConnD`, `surfConnR`,
  `surfConnRP`, `isDiscreteIsothermic_iff_flatMatrixQuad`,
  `isDiscreteIsothermic_iff_forall_flatHP1Quad`, `isDiscreteIsothermic_iff_flatHP1Quad`: the
  associated `1`-parameter family of flat connections `D(λ)`, `r(λ) = G • D(λ) = 1 + λ η`, its
  splitting-projection representation, and the equivalence between isothermicity and flatness in
  both `M₂(ℍ)` and `HP¹`.
- `IsDarbouxTransform`, `isDarbouxTransform_symm`, `isDarbouxTransform_isDiscreteIsothermic`,
  `edgeMatR_actHP1_eq_iff_crossRatio`, `isDarbouxTransform_iff_isParallelSurfaceSection`,
  `mem_sphere_of_quatCrossRatio_real`, `isDarbouxTransform_sphere_iff`: Darboux transformations via
  cross-ratios, symmetry and isothermicity of Darboux pairs in `ℍ`, equivalence with
  `r(ν)^P`-parallel sections of `HP¹`, and `S³`-preservation.

## Source correspondence

- `CLO_discTori.tex` (`arXiv:2401.06570v1`):
  - Section 2.2.1 (lines 430–516): , ,
    , , , ,
    , .
  - Section 2.2.2 (lines 555–581): , , .

## Formalization Notes

None.
-/

public section

open Metric
open scoped Quaternion

namespace Papers.arxiv_2401_06570

/-! ### 1. Discrete isothermic surfaces -/

section DiscreteIsothermic

/-- A discrete surface `f : ℤ × ℤ → ℍ` is discrete isothermic with edge-labelled cross-ratio
factorising functions `μh, μv : ℤ → ℝ` if all edge labels are nonzero, adjacent vertices are
distinct, and every elementary quadrilateral has cross-ratio `μv n / μh m`. -/
def IsDiscreteIsothermic (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) : Prop :=
  (∀ m, μh m ≠ 0) ∧ (∀ n, μv n ≠ 0) ∧
  (∀ m n, f (m, n) ≠ f (m + 1, n)) ∧ (∀ m n, f (m, n) ≠ f (m, n + 1)) ∧
  ∀ m n,
    quatCrossRatio (f (m, n)) (f (m + 1, n)) (f (m + 1, n + 1)) (f (m, n + 1)) =
      ((μv n / μh m : ℝ) : ℍ)

/-- Unfolding characterization of `IsDiscreteIsothermic`. -/
theorem isDiscreteIsothermic_iff (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) :
    IsDiscreteIsothermic f μh μv ↔
      (∀ m, μh m ≠ 0) ∧ (∀ n, μv n ≠ 0) ∧
      (∀ m n, f (m, n) ≠ f (m + 1, n)) ∧ (∀ m n, f (m, n) ≠ f (m, n + 1)) ∧
      ∀ m n,
        quatCrossRatio (f (m, n)) (f (m + 1, n)) (f (m + 1, n + 1)) (f (m, n + 1)) =
          ((μv n / μh m : ℝ) : ℍ) :=
  Iff.rfl

/-- Horizontal edge labels of a discrete isothermic surface are nonzero. -/
theorem IsDiscreteIsothermic.muH_ne_zero {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (m : ℤ) : μh m ≠ 0 := hf.1 m

/-- Vertical edge labels of a discrete isothermic surface are nonzero. -/
theorem IsDiscreteIsothermic.muV_ne_zero {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (n : ℤ) : μv n ≠ 0 := hf.2.1 n

/-- Horizontally adjacent vertices of a discrete isothermic surface are distinct. -/
theorem IsDiscreteIsothermic.horiz_ne {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (m n : ℤ) : f (m, n) ≠ f (m + 1, n) := hf.2.2.1 m n

/-- Vertically adjacent vertices of a discrete isothermic surface are distinct. -/
theorem IsDiscreteIsothermic.vert_ne {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (m n : ℤ) : f (m, n) ≠ f (m, n + 1) := hf.2.2.2.1 m n

/-- Elementary quadrilateral cross-ratio of a discrete isothermic surface. -/
theorem IsDiscreteIsothermic.crossRatio_eq {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (m n : ℤ) :
    quatCrossRatio (f (m, n)) (f (m + 1, n)) (f (m + 1, n + 1)) (f (m, n + 1)) =
      ((μv n / μh m : ℝ) : ℍ) :=
  hf.2.2.2.2 m n

/-- Globally scaling the factorising functions `(μh, μv)` by a nonzero real constant preserves
discrete isothermicity. -/
theorem isDiscreteIsothermic_scale {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) {c : ℝ} (hc : c ≠ 0) :
    IsDiscreteIsothermic f (fun m ↦ c * μh m) (fun n ↦ c * μv n) := by
  refine ⟨fun m ↦ mul_ne_zero hc (hf.muH_ne_zero m), fun n ↦ mul_ne_zero hc (hf.muV_ne_zero n),
    hf.horiz_ne, hf.vert_ne, fun m n ↦ ?_⟩
  rw [hf.crossRatio_eq m n, mul_div_mul_left _ _ hc]

end DiscreteIsothermic

/-! ### 2. Dual 1-form and Christoffel dual -/

section ChristoffelDual

/-- Horizontal component `ω_{ij} = μh(m)⁻¹ (f(m, n) - f(m + 1, n))⁻¹` of the dual `1`-form. -/
noncomputable def dualFormH (f : ℤ × ℤ → ℍ) (μh : ℤ → ℝ) (m n : ℤ) : ℍ :=
  ((μh m)⁻¹ : ℝ) • (f (m, n) - f (m + 1, n))⁻¹

/-- Vertical component `ω_{il} = μv(n)⁻¹ (f(m, n) - f(m, n + 1))⁻¹` of the dual `1`-form. -/
noncomputable def dualFormV (f : ℤ × ℤ → ℍ) (μv : ℤ → ℝ) (m n : ℤ) : ℍ :=
  ((μv n)⁻¹ : ℝ) • (f (m, n) - f (m, n + 1))⁻¹

/-- Unfolding identity for `dualFormH`. -/
theorem dualFormH_def (f : ℤ × ℤ → ℍ) (μh : ℤ → ℝ) (m n : ℤ) :
    dualFormH f μh m n = ((μh m)⁻¹ : ℝ) • (f (m, n) - f (m + 1, n))⁻¹ := by
  rfl

/-- Unfolding identity for `dualFormV`. -/
theorem dualFormV_def (f : ℤ × ℤ → ℍ) (μv : ℤ → ℝ) (m n : ℤ) :
    dualFormV f μv m n = ((μv n)⁻¹ : ℝ) • (f (m, n) - f (m, n + 1))⁻¹ := by
  rfl

/-- Multiplicative form of `dualFormH` with a real quaternion scalar. -/
theorem dualFormH_eq_mul (f : ℤ × ℤ → ℍ) (μh : ℤ → ℝ) (m n : ℤ) :
    dualFormH f μh m n = ((μh m : ℍ))⁻¹ * (f (m, n) - f (m + 1, n))⁻¹ := by
  rw [dualFormH_def, ← Quaternion.coe_mul_eq_smul, Quaternion.coe_inv]

/-- Multiplicative form of `dualFormV` with a real quaternion scalar. -/
theorem dualFormV_eq_mul (f : ℤ × ℤ → ℍ) (μv : ℤ → ℝ) (m n : ℤ) :
    dualFormV f μv m n = ((μv n : ℍ))⁻¹ * (f (m, n) - f (m, n + 1))⁻¹ := by
  rw [dualFormV_def, ← Quaternion.coe_mul_eq_smul, Quaternion.coe_inv]

/-- Closedness of the dual `1`-form `ω` around every elementary quadrilateral `(i, j, k, l)`:
`ω_{ij} + ω_{jk} + ω_{kl} + ω_{li} = 0`. -/
def IsClosedDualForm (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) : Prop :=
  ∀ m n,
    dualFormH f μh m n + dualFormV f μv (m + 1) n -
      dualFormH f μh m (n + 1) - dualFormV f μv m n = 0

/-- Unfolding characterization of `IsClosedDualForm`. -/
theorem isClosedDualForm_iff (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) :
    IsClosedDualForm f μh μv ↔
      ∀ m n,
        dualFormH f μh m n + dualFormV f μv (m + 1) n -
          dualFormH f μh m (n + 1) - dualFormV f μv m n = 0 := Iff.rfl

private theorem quat_isothermic_quad_identities {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (m n : ℤ) :
    (dualFormH f μh m n + dualFormV f μv (m + 1) n -
      dualFormH f μh m (n + 1) - dualFormV f μv m n = 0) ∧
    ((f (m + 1, n) - f (m + 1, n + 1)) * dualFormH f μh m n =
      (f (m, n + 1) - f (m + 1, n + 1)) * dualFormV f μv m n) ∧
    (dualFormV f μv (m + 1) n * (f (m, n) - f (m + 1, n)) =
      dualFormH f μh m (n + 1) * (f (m, n) - f (m, n + 1))) ∧
    (dualFormH f μh m n * (dualFormV f μv (m + 1) n)⁻¹ *
      (-dualFormH f μh m (n + 1)) * (-dualFormV f μv m n)⁻¹ =
      ((μv n / μh m : ℝ) : ℍ)) := by
  have hsum : (f (m, n) - f (m + 1, n)) + (f (m + 1, n) - f (m + 1, n + 1)) +
      (f (m + 1, n + 1) - f (m, n + 1)) + (f (m, n + 1) - f (m, n)) = 0 := by abel
  have hrat : ((μh m : ℍ))⁻¹ * (μv n : ℍ) = ((μv n / μh m : ℝ) : ℍ) := by
    rw [← Quaternion.coe_inv, ← Quaternion.coe_mul, inv_mul_eq_div]
  have hcr : (f (m, n) - f (m + 1, n)) * (f (m + 1, n) - f (m + 1, n + 1))⁻¹ *
      (f (m + 1, n + 1) - f (m, n + 1)) * (f (m, n + 1) - f (m, n))⁻¹ =
      ((μh m : ℍ))⁻¹ * (μv n : ℍ) := by
    rw [hrat, ← quatCrossRatio_def]; exact hf.crossRatio_eq m n
  obtain ⟨h1, h2, h3, h4⟩ := divisionRing_isothermic_identities
    (fun u ↦ Quaternion.coe_commutes (μh m) u) (fun u ↦ Quaternion.coe_commutes (μv n) u)
    (mt Quaternion.coe_inj.mp (hf.muH_ne_zero m)) (mt Quaternion.coe_inj.mp (hf.muV_ne_zero n))
    (sub_ne_zero.mpr (hf.horiz_ne m n)) (sub_ne_zero.mpr (hf.vert_ne (m + 1) n))
    (sub_ne_zero.mpr (hf.horiz_ne m (n + 1)).symm) (sub_ne_zero.mpr (hf.vert_ne m n).symm)
    hsum hcr
  have hij : ((μh m : ℍ))⁻¹ * (f (m, n) - f (m + 1, n))⁻¹ = dualFormH f μh m n :=
    (dualFormH_eq_mul f μh m n).symm
  have hjk : ((μv n : ℍ))⁻¹ * (f (m + 1, n) - f (m + 1, n + 1))⁻¹ =
      dualFormV f μv (m + 1) n := (dualFormV_eq_mul f μv (m + 1) n).symm
  have hkl : ((μh m : ℍ))⁻¹ * (f (m + 1, n + 1) - f (m, n + 1))⁻¹ =
      -dualFormH f μh m (n + 1) := by
    rw [dualFormH_eq_mul, ← neg_sub (f (m, n + 1)) (f (m + 1, n + 1)), inv_neg, mul_neg]
  have hli : ((μv n : ℍ))⁻¹ * (f (m, n + 1) - f (m, n))⁻¹ = -dualFormV f μv m n := by
    rw [dualFormV_eq_mul, ← neg_sub (f (m, n)) (f (m, n + 1)), inv_neg, mul_neg]
  rw [hij, hjk, hkl, hli] at h1
  rw [hij, hli] at h2
  rw [hjk, hkl] at h3
  rw [hij, hjk, hkl, hli, hrat] at h4
  refine ⟨by simpa [sub_eq_add_neg, add_assoc] using h1, ?_, ?_, h4⟩
  · rw [h2, mul_neg, ← neg_mul, neg_sub]
  · rw [h3, neg_mul, ← mul_neg, neg_sub]

/-- The dual `1`-form of any discrete isothermic surface is closed. -/
theorem isDiscreteIsothermic_closedDualForm {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) : IsClosedDualForm f μh μv :=
  fun m n ↦ (quat_isothermic_quad_identities hf m n).1

/-- A discrete surface `fstar : ℤ × ℤ → ℍ` is a Christoffel dual of `f` with factorising
functions `(μh, μv)` if its horizontal and vertical differences equal the dual `1`-form `ω`. -/
def IsChristoffelDual (f fstar : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) : Prop :=
  ∀ m n,
    fstar (m, n) - fstar (m + 1, n) = dualFormH f μh m n ∧
    fstar (m, n) - fstar (m, n + 1) = dualFormV f μv m n

/-- Unfolding characterization of `IsChristoffelDual`. -/
theorem isChristoffelDual_iff (f fstar : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) :
    IsChristoffelDual f fstar μh μv ↔
      ∀ m n,
        fstar (m, n) - fstar (m + 1, n) = dualFormH f μh m n ∧
        fstar (m, n) - fstar (m, n + 1) = dualFormV f μv m n := Iff.rfl

/-- Horizontal difference of a Christoffel dual. -/
theorem IsChristoffelDual.horiz_sub {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hd : IsChristoffelDual f fstar μh μv) (m n : ℤ) :
    fstar (m, n) - fstar (m + 1, n) = dualFormH f μh m n := (hd m n).1

/-- Vertical difference of a Christoffel dual. -/
theorem IsChristoffelDual.vert_sub {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hd : IsChristoffelDual f fstar μh μv) (m n : ℤ) :
    fstar (m, n) - fstar (m, n + 1) = dualFormV f μv m n := (hd m n).2

private def natSum (g : ℕ → ℍ) : ℕ → ℍ
  | 0 => 0
  | k + 1 => natSum g k + g k

private def intSum (g : ℤ → ℍ) : ℤ → ℍ
  | Int.ofNat n => natSum (fun k ↦ g (Int.ofNat k)) n
  | Int.negSucc n => -natSum (fun k ↦ g (Int.negSucc k)) (n + 1)

private theorem intSum_zero (g : ℤ → ℍ) : intSum g 0 = 0 := rfl

private theorem intSum_succ (g : ℤ → ℍ) (k : ℤ) : intSum g (k + 1) = intSum g k + g k := by
  cases k with
  | ofNat n =>
    change natSum (fun j ↦ g (Int.ofNat j)) (n + 1) =
      natSum (fun j ↦ g (Int.ofNat j)) n + g (Int.ofNat n)
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change (0 : ℍ) = -(0 + g (-1)) + g (-1)
      abel
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsucc]
      change -natSum (fun j ↦ g (Int.negSucc j)) (m + 1) =
        -(natSum (fun j ↦ g (Int.negSucc j)) (m + 1) + g (Int.negSucc (m + 1))) +
          g (Int.negSucc (m + 1))
      abel

private theorem int_eq_of_zero_and_succ {a b : ℤ → ℍ} (h0 : a 0 = b 0)
    (hstep : ∀ k, a (k + 1) - a k = b (k + 1) - b k) (k : ℤ) : a k = b k := by
  induction k using Int.induction_on with
  | zero => exact h0
  | succ i ih =>
    have hs := hstep i
    calc
      a (↑i + 1) = a ↑i + (a (↑i + 1) - a ↑i) := by abel
      _ = b ↑i + (b (↑i + 1) - b ↑i) := by rw [hs, ih]
      _ = b (↑i + 1) := by abel
  | pred i ih =>
    have hs := hstep (-↑i - 1)
    have hsub : (-↑i - 1 : ℤ) + 1 = -↑i := by omega
    rw [hsub, ih] at hs
    calc
      a (-↑i - 1) = b (-↑i) - (b (-↑i) - a (-↑i - 1)) := by abel
      _ = b (-↑i) - (b (-↑i) - b (-↑i - 1)) := by rw [hs]
      _ = b (-↑i - 1) := by abel

/-- Existence of a Christoffel dual with prescribed initial value `c` at `(0, 0)` whenever the
dual `1`-form is closed. -/
theorem exists_christoffelDual_of_isClosedDualForm {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hcl : IsClosedDualForm f μh μv) (c : ℍ) :
    ∃ fstar : ℤ × ℤ → ℍ, fstar (0, 0) = c ∧ IsChristoffelDual f fstar μh μv := by
  let fstar : ℤ × ℤ → ℍ := fun p ↦
    c - intSum (fun i ↦ dualFormH f μh i 0) p.1 - intSum (fun j ↦ dualFormV f μv p.1 j) p.2
  refine ⟨fstar, by simp [fstar, intSum_zero], fun m n ↦ ⟨?_, ?_⟩⟩
  · have htele : intSum (fun j ↦ dualFormV f μv (m + 1) j) n -
        intSum (fun j ↦ dualFormV f μv m j) n =
        dualFormH f μh m n - dualFormH f μh m 0 := by
      refine int_eq_of_zero_and_succ (a := fun k ↦ intSum (fun j ↦ dualFormV f μv (m + 1) j) k -
          intSum (fun j ↦ dualFormV f μv m j) k)
        (b := fun k ↦ dualFormH f μh m k - dualFormH f μh m 0)
        (by simp [intSum_zero]) (fun j ↦ ?_) n
      simp only [intSum_succ]
      have h0 := hcl m j
      calc
        intSum (fun j ↦ dualFormV f μv (m + 1) j) j + dualFormV f μv (m + 1) j -
            (intSum (fun j ↦ dualFormV f μv m j) j + dualFormV f μv m j) -
            (intSum (fun j ↦ dualFormV f μv (m + 1) j) j -
              intSum (fun j ↦ dualFormV f μv m j) j)
          = (dualFormH f μh m j + dualFormV f μv (m + 1) j -
              dualFormH f μh m (j + 1) - dualFormV f μv m j) +
              (dualFormH f μh m (j + 1) - dualFormH f μh m 0 -
                (dualFormH f μh m j - dualFormH f μh m 0)) := by abel
        _ = dualFormH f μh m (j + 1) - dualFormH f μh m 0 -
              (dualFormH f μh m j - dualFormH f μh m 0) := by rw [h0, zero_add]
    change (c - intSum (fun i ↦ dualFormH f μh i 0) m -
        intSum (fun j ↦ dualFormV f μv m j) n) -
      (c - intSum (fun i ↦ dualFormH f μh i 0) (m + 1) -
        intSum (fun j ↦ dualFormV f μv (m + 1) j) n) = dualFormH f μh m n
    rw [intSum_succ]
    have hrew : c - intSum (fun i ↦ dualFormH f μh i 0) m -
        intSum (fun j ↦ dualFormV f μv m j) n -
        (c - (intSum (fun i ↦ dualFormH f μh i 0) m + dualFormH f μh m 0) -
          intSum (fun j ↦ dualFormV f μv (m + 1) j) n) =
        dualFormH f μh m 0 + (intSum (fun j ↦ dualFormV f μv (m + 1) j) n -
          intSum (fun j ↦ dualFormV f μv m j) n) := by abel
    rw [hrew, htele]; abel
  · change (c - intSum (fun i ↦ dualFormH f μh i 0) m -
        intSum (fun j ↦ dualFormV f μv m j) n) -
      (c - intSum (fun i ↦ dualFormH f μh i 0) m -
        intSum (fun j ↦ dualFormV f μv m j) (n + 1)) = dualFormV f μv m n
    rw [intSum_succ]; abel

/-- Every discrete isothermic surface admits a Christoffel dual with any prescribed value at
`(0, 0)`. -/
theorem exists_christoffelDual_of_isDiscreteIsothermic {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (c : ℍ) :
    ∃ fstar : ℤ × ℤ → ℍ, fstar (0, 0) = c ∧ IsChristoffelDual f fstar μh μv :=
  exists_christoffelDual_of_isClosedDualForm (isDiscreteIsothermic_closedDualForm hf) c

/-- Any two Christoffel duals of the same surface with the same factorising functions differ by a
constant translation in `ℍ`. -/
theorem isChristoffelDual_unique_up_to_const {f fstar₁ fstar₂ : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (h1 : IsChristoffelDual f fstar₁ μh μv) (h2 : IsChristoffelDual f fstar₂ μh μv) :
    ∃ c : ℍ, ∀ v : ℤ × ℤ, fstar₁ v = fstar₂ v + c := by
  let d : ℤ × ℤ → ℍ := fun v ↦ fstar₁ v - fstar₂ v
  have hd_h : ∀ m n, d (m + 1, n) - d (m, n) = 0 := fun m n ↦ by
    have hsub : fstar₁ (m, n) - fstar₁ (m + 1, n) = fstar₂ (m, n) - fstar₂ (m + 1, n) :=
      (h1.horiz_sub m n).trans (h2.horiz_sub m n).symm
    change fstar₁ (m + 1, n) - fstar₂ (m + 1, n) - (fstar₁ (m, n) - fstar₂ (m, n)) = 0
    have : fstar₁ (m + 1, n) - fstar₂ (m + 1, n) - (fstar₁ (m, n) - fstar₂ (m, n)) =
        (fstar₂ (m, n) - fstar₂ (m + 1, n)) - (fstar₁ (m, n) - fstar₁ (m + 1, n)) := by abel
    rw [this, hsub, sub_self]
  have hd_v : ∀ m n, d (m, n + 1) - d (m, n) = 0 := fun m n ↦ by
    have hsub : fstar₁ (m, n) - fstar₁ (m, n + 1) = fstar₂ (m, n) - fstar₂ (m, n + 1) :=
      (h1.vert_sub m n).trans (h2.vert_sub m n).symm
    change fstar₁ (m, n + 1) - fstar₂ (m, n + 1) - (fstar₁ (m, n) - fstar₂ (m, n)) = 0
    have : fstar₁ (m, n + 1) - fstar₂ (m, n + 1) - (fstar₁ (m, n) - fstar₂ (m, n)) =
        (fstar₂ (m, n) - fstar₂ (m, n + 1)) - (fstar₁ (m, n) - fstar₁ (m, n + 1)) := by abel
    rw [this, hsub, sub_self]
  refine ⟨d (0, 0), fun ⟨m, n⟩ ↦ ?_⟩
  have h1' : d (m, n) = d (m, 0) :=
    int_eq_of_zero_and_succ (a := fun j ↦ d (m, j)) (b := fun _ ↦ d (m, 0)) rfl
      (fun j ↦ by rw [hd_v m j, sub_self]) n
  have h2' : d (m, 0) = d (0, 0) :=
    int_eq_of_zero_and_succ (a := fun i ↦ d (i, 0)) (b := fun _ ↦ d (0, 0)) rfl
      (fun i ↦ by rw [hd_h i 0, sub_self]) m
  have : fstar₁ (m, n) = fstar₂ (m, n) + d (m, n) := by dsimp [d]; abel
  rw [this, h1', h2']

/-- The Christoffel dual of a discrete isothermic surface is again discrete isothermic with the
identical cross-ratio factorising functions `(μh, μv)`. -/
theorem isChristoffelDual_isDiscreteIsothermic {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (hd : IsChristoffelDual f fstar μh μv) :
    IsDiscreteIsothermic fstar μh μv := by
  refine ⟨hf.muH_ne_zero, hf.muV_ne_zero, fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · intro heq
    have h0 : dualFormH f μh m n = 0 := by rw [← hd.horiz_sub m n, heq, sub_self]
    rw [dualFormH_def, smul_eq_zero] at h0
    rcases h0 with hμ | hinv
    · exact hf.muH_ne_zero m (inv_eq_zero.mp hμ)
    · exact sub_ne_zero.mpr (hf.horiz_ne m n) (inv_eq_zero.mp hinv)
  · intro heq
    have h0 : dualFormV f μv m n = 0 := by rw [← hd.vert_sub m n, heq, sub_self]
    rw [dualFormV_def, smul_eq_zero] at h0
    rcases h0 with hμ | hinv
    · exact hf.muV_ne_zero n (inv_eq_zero.mp hμ)
    · exact sub_ne_zero.mpr (hf.vert_ne m n) (inv_eq_zero.mp hinv)
  · rw [quatCrossRatio_def, hd.horiz_sub m n, hd.vert_sub (m + 1) n]
    have hkl : fstar (m + 1, n + 1) - fstar (m, n + 1) = -dualFormH f μh m (n + 1) := by
      rw [← hd.horiz_sub m (n + 1), neg_sub]
    have hli : fstar (m, n + 1) - fstar (m, n) = -dualFormV f μv m n := by
      rw [← hd.vert_sub m n, neg_sub]
    rw [hkl, hli]
    exact (quat_isothermic_quad_identities hf m n).2.2.2

end ChristoffelDual

/-! ### 3. Associated 1-parameter family of flat connections -/

section FlatConnections

/-- Edge matrix `D(λ)_{ji} = I + [[0, fi - fj], [(λ / μij) (fi - fj)⁻¹, 0]]`. -/
noncomputable def edgeMatD (fi fj : ℍ) (μij lam : ℝ) : Matrix (Fin 2) (Fin 2) ℍ :=
  1 + Matrix.of ![![0, fi - fj], ![(lam / μij : ℝ) • (fi - fj)⁻¹, 0]]

/-- Unfolding identity for `edgeMatD`. -/
theorem edgeMatD_def (fi fj : ℍ) (μij lam : ℝ) :
    edgeMatD fi fj μij lam =
      1 + Matrix.of ![![0, fi - fj], ![(lam / μij : ℝ) • (fi - fj)⁻¹, 0]] := by rfl

@[simp] theorem edgeMatD_00 (fi fj : ℍ) (μij lam : ℝ) : edgeMatD fi fj μij lam 0 0 = 1 := by
  simp [edgeMatD]

@[simp] theorem edgeMatD_01 (fi fj : ℍ) (μij lam : ℝ) : edgeMatD fi fj μij lam 0 1 = fi - fj := by
  simp [edgeMatD]

@[simp] theorem edgeMatD_10 (fi fj : ℍ) (μij lam : ℝ) :
    edgeMatD fi fj μij lam 1 0 = (lam / μij : ℝ) • (fi - fj)⁻¹ := by
  simp [edgeMatD]

@[simp] theorem edgeMatD_11 (fi fj : ℍ) (μij lam : ℝ) : edgeMatD fi fj μij lam 1 1 = 1 := by
  simp [edgeMatD]

/-- Retraction form matrix `η_{ji}` with entries `[[fj ω, -fj ω fi], [ω, -ω fi]]`, where
`ω = μij⁻¹ (fi - fj)⁻¹`. -/
noncomputable def retractionMat (fi fj : ℍ) (μij : ℝ) : Matrix (Fin 2) (Fin 2) ℍ :=
  let ω := (μij⁻¹ : ℝ) • (fi - fj)⁻¹
  Matrix.of ![![fj * ω, -(fj * ω * fi)], ![ω, -(ω * fi)]]

/-- Unfolding identity for `retractionMat`. -/
theorem retractionMat_def (fi fj : ℍ) (μij : ℝ) :
    retractionMat fi fj μij =
      let ω := (μij⁻¹ : ℝ) • (fi - fj)⁻¹
      Matrix.of ![![fj * ω, -(fj * ω * fi)], ![ω, -(ω * fi)]] := by rfl

@[simp] theorem retractionMat_00 (fi fj : ℍ) (μij : ℝ) :
    retractionMat fi fj μij 0 0 = fj * ((μij⁻¹ : ℝ) • (fi - fj)⁻¹) := by rfl

@[simp] theorem retractionMat_01 (fi fj : ℍ) (μij : ℝ) :
    retractionMat fi fj μij 0 1 = -(fj * ((μij⁻¹ : ℝ) • (fi - fj)⁻¹) * fi) := by rfl

@[simp] theorem retractionMat_10 (fi fj : ℍ) (μij : ℝ) :
    retractionMat fi fj μij 1 0 = (μij⁻¹ : ℝ) • (fi - fj)⁻¹ := by rfl

@[simp] theorem retractionMat_11 (fi fj : ℍ) (μij : ℝ) :
    retractionMat fi fj μij 1 1 = -(((μij⁻¹ : ℝ) • (fi - fj)⁻¹) * fi) := by rfl

/-- Gauged edge matrix `r(λ)_{ji} = G_j D(λ)_{ji} G_i⁻¹`. -/
noncomputable def edgeMatR (fi fj : ℍ) (μij lam : ℝ) : Matrix (Fin 2) (Fin 2) ℍ :=
  frameMat fj * edgeMatD fi fj μij lam * frameMatInv fi

/-- Unfolding identity for `edgeMatR`. -/
theorem edgeMatR_def (fi fj : ℍ) (μij lam : ℝ) :
    edgeMatR fi fj μij lam = frameMat fj * edgeMatD fi fj μij lam * frameMatInv fi := by rfl

private theorem matrix2_ext {A B : Matrix (Fin 2) (Fin 2) ℍ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> assumption

/-- Representation `r(λ)_{ji} = 1 + λ η_{ji}` of the gauged edge matrix via the retraction form. -/
theorem edgeMatR_eq_one_add_smul_retractionMat (fi fj : ℍ) (μij lam : ℝ) :
    edgeMatR fi fj μij lam = 1 + lam • retractionMat fi fj μij := by
  refine matrix2_ext ?_ ?_ ?_ ?_ <;>
    simp only [edgeMatR_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, frameMat_00, frameMat_01, frameMat_10, frameMat_11,
      frameMatInv_00, frameMatInv_01, frameMatInv_10, frameMatInv_11,
      edgeMatD_00, edgeMatD_01, edgeMatD_10, edgeMatD_11,
      retractionMat_00, retractionMat_01, retractionMat_10, retractionMat_11,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, div_eq_mul_inv]
  · simp only [mul_smul_comm, smul_smul]
  · simp only [add_mul, mul_neg, mul_smul_comm, smul_mul_assoc, smul_neg, smul_smul, one_mul]
    abel
  · rw [smul_smul]
  · simp only [mul_neg, smul_mul_assoc, smul_neg, smul_smul]
    abel

/-- Splitting-projection formula `r(λ)_{ji} = π_{fi, fj} + ((μij - λ) / μij) π_{fj, fi}` for
distinct endpoints and nonzero edge label `μij`. -/
theorem edgeMatR_eq_pairProj_combo {fi fj : ℍ} {μij : ℝ} (hne : fi ≠ fj) (hμ : μij ≠ 0)
    (lam : ℝ) :
    edgeMatR fi fj μij lam =
      pairProj fi fj + ((μij - lam) / μij : ℝ) • pairProj fj fi := by
  have h1 : pairProj fi fj + pairProj fj fi = 1 := pairProj_add_symm hne
  have hcoef : (μij - lam) / μij = 1 - lam * μij⁻¹ := by field_simp [hμ]
  have hneg : fj - fi = -(fi - fj) := (neg_sub fi fj).symm
  rw [edgeMatR_eq_one_add_smul_retractionMat, ← h1, hcoef, sub_smul, one_smul]
  have hret : lam • retractionMat fi fj μij = -((lam * μij⁻¹) • pairProj fj fi) := by
    refine matrix2_ext ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.smul_apply, Matrix.neg_apply, retractionMat_00, retractionMat_01,
        retractionMat_10, retractionMat_11, pairProj_00, pairProj_01, pairProj_10, pairProj_11,
        hneg, inv_neg, mul_neg, neg_mul, neg_neg, smul_neg, mul_smul_comm, smul_mul_assoc,
        smul_smul]
  rw [hret, add_assoc, sub_eq_add_neg]

/-- Opposite-orientation product `D(λ)_{ij} D(λ)_{ji} = ((μij - λ) / μij) • 1`. -/
theorem edgeMatD_mul_swap {fi fj : ℍ} {μij : ℝ} (hne : fi ≠ fj) (hμ : μij ≠ 0) (lam : ℝ) :
    edgeMatD fj fi μij lam * edgeMatD fi fj μij lam = ((μij - lam) / μij : ℝ) • 1 := by
  have hx : fi - fj ≠ 0 := sub_ne_zero.mpr hne
  have hneg : fj - fi = -(fi - fj) := (neg_sub fi fj).symm
  have hcoef : (1 : ℍ) - ((lam / μij : ℝ) : ℍ) = (((μij - lam) / μij : ℝ) : ℍ) := by
    rw [← Quaternion.coe_one, ← Quaternion.coe_sub]; congr 1; field_simp [hμ]
  refine matrix2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      edgeMatD_00, edgeMatD_01, edgeMatD_10, edgeMatD_11, hneg, inv_neg, smul_neg,
      one_mul, mul_one, smul_zero]
  · rw [neg_mul, mul_smul_comm, mul_inv_cancel₀ hx, ← sub_eq_add_neg,
      ← Quaternion.coe_mul_eq_smul, mul_one, hcoef, ← Quaternion.coe_mul_eq_smul, mul_one]
  · abel
  · abel
  · rw [neg_mul, smul_mul_assoc, inv_mul_cancel₀ hx, add_comm, ← sub_eq_add_neg,
      ← Quaternion.coe_mul_eq_smul, mul_one, hcoef, ← Quaternion.coe_mul_eq_smul, mul_one]

/-- Explicit left inverse of `edgeMatD fi fj μij lam` when `fi ≠ fj`, `μij ≠ 0`, `lam ≠ μij`. -/
theorem edgeMatD_inv {fi fj : ℍ} {μij lam : ℝ} (hne : fi ≠ fj) (hμ : μij ≠ 0)
    (hlam : lam ≠ μij) :
    ((μij / (μij - lam) : ℝ) • edgeMatD fj fi μij lam) * edgeMatD fi fj μij lam = 1 := by
  have hsub : μij - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rw [Matrix.smul_mul, edgeMatD_mul_swap hne hμ lam, smul_smul]
  have h1 : μij / (μij - lam) * ((μij - lam) / μij) = 1 := by field_simp [hμ, hsub]
  rw [h1, one_smul]

/-- Opposite-orientation product `r(λ)_{ij} r(λ)_{ji} = ((μij - λ) / μij) • 1`. -/
theorem edgeMatR_mul_swap {fi fj : ℍ} {μij : ℝ} (hne : fi ≠ fj) (hμ : μij ≠ 0) (lam : ℝ) :
    edgeMatR fj fi μij lam * edgeMatR fi fj μij lam = ((μij - lam) / μij : ℝ) • 1 := by
  calc
    edgeMatR fj fi μij lam * edgeMatR fi fj μij lam
      = frameMat fi * (edgeMatD fj fi μij lam * (frameMatInv fj * frameMat fj) *
          edgeMatD fi fj μij lam) * frameMatInv fi := by simp only [edgeMatR_def, Matrix.mul_assoc]
    _ = frameMat fi * (((μij - lam) / μij : ℝ) • 1) * frameMatInv fi := by
          rw [frameMatInv_mul_frameMat, Matrix.mul_one, edgeMatD_mul_swap hne hμ lam]
    _ = ((μij - lam) / μij : ℝ) • 1 := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, frameMat_mul_frameMatInv]

/-- Explicit left inverse of `edgeMatR fi fj μij lam` when `fi ≠ fj`, `μij ≠ 0`, `lam ≠ μij`. -/
theorem edgeMatR_inv {fi fj : ℍ} {μij lam : ℝ} (hne : fi ≠ fj) (hμ : μij ≠ 0)
    (hlam : lam ≠ μij) :
    ((μij / (μij - lam) : ℝ) • edgeMatR fj fi μij lam) * edgeMatR fi fj μij lam = 1 := by
  have hsub : μij - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rw [Matrix.smul_mul, edgeMatR_mul_swap hne hμ lam, smul_smul]
  have h1 : μij / (μij - lam) * ((μij - lam) / μij) = 1 := by field_simp [hμ, hsub]
  rw [h1, one_smul]

/-- `edgeMatD fi fj μij lam` maps nonzero vectors to nonzero vectors for `fi ≠ fj`, `μij ≠ 0`,
and `lam ≠ μij`. -/
theorem edgeMatD_mulVec_ne_zero {fi fj : ℍ} {μij lam : ℝ} (hne : fi ≠ fj) (hμ : μij ≠ 0)
    (hlam : lam ≠ μij) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (edgeMatD fi fj μij lam) v ≠ 0 :=
  mulVec_ne_zero_of_mul_eq_one (edgeMatD_inv hne hμ hlam)

/-- `edgeMatR fi fj μij lam` maps nonzero vectors to nonzero vectors for `fi ≠ fj`, `μij ≠ 0`,
and `lam ≠ μij`. -/
theorem edgeMatR_mulVec_ne_zero {fi fj : ℍ} {μij lam : ℝ} (hne : fi ≠ fj) (hμ : μij ≠ 0)
    (hlam : lam ≠ μij) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (edgeMatR fi fj μij lam) v ≠ 0 :=
  mulVec_ne_zero_of_mul_eq_one (edgeMatR_inv hne hμ hlam)

/-- Edge-label function on oriented pairs `(j, i)` of vertices in `ℤ × ℤ`, returning `μh` on
horizontal edges, `μv` on vertical edges, and `1` on non-adjacent pairs. -/
def surfEdgeMu (μh μv : ℤ → ℝ) (j i : ℤ × ℤ) : ℝ :=
  if j.1 = i.1 + 1 ∧ j.2 = i.2 then μh i.1
  else if i.1 = j.1 + 1 ∧ j.2 = i.2 then μh j.1
  else if j.1 = i.1 ∧ j.2 = i.2 + 1 then μv i.2
  else if j.1 = i.1 ∧ i.2 = j.2 + 1 then μv j.2
  else 1

/-- Unfolding identity for `surfEdgeMu`. -/
theorem surfEdgeMu_def (μh μv : ℤ → ℝ) (j i : ℤ × ℤ) :
    surfEdgeMu μh μv j i =
      if j.1 = i.1 + 1 ∧ j.2 = i.2 then μh i.1
      else if i.1 = j.1 + 1 ∧ j.2 = i.2 then μh j.1
      else if j.1 = i.1 ∧ j.2 = i.2 + 1 then μv i.2
      else if j.1 = i.1 ∧ i.2 = j.2 + 1 then μv j.2
      else 1 := by rfl

@[simp] theorem surfEdgeMu_horiz (μh μv : ℤ → ℝ) (m n : ℤ) :
    surfEdgeMu μh μv (m + 1, n) (m, n) = μh m := by simp [surfEdgeMu]

@[simp] theorem surfEdgeMu_horiz_symm (μh μv : ℤ → ℝ) (m n : ℤ) :
    surfEdgeMu μh μv (m, n) (m + 1, n) = μh m := by
  have h : m ≠ m + 1 + 1 := by omega
  simp [surfEdgeMu, h]

@[simp] theorem surfEdgeMu_vert (μh μv : ℤ → ℝ) (m n : ℤ) :
    surfEdgeMu μh μv (m, n + 1) (m, n) = μv n := by
  have h : m ≠ m + 1 := by omega
  simp [surfEdgeMu, h]

@[simp] theorem surfEdgeMu_vert_symm (μh μv : ℤ → ℝ) (m n : ℤ) :
    surfEdgeMu μh μv (m, n) (m, n + 1) = μv n := by
  have h1 : m ≠ m + 1 := by omega
  have h2 : n ≠ n + 1 + 1 := by omega
  simp [surfEdgeMu, h1, h2]

/-- Discrete connection `D(λ)` on `ℤ × ℤ` associated to a discrete surface `f` and edge labels
`(μh, μv)`. -/
noncomputable def surfConnD (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) :
    DiscreteConnection (ℤ × ℤ) :=
  fun j i ↦
    if (j.1 = i.1 + 1 ∧ j.2 = i.2) ∨ (i.1 = j.1 + 1 ∧ j.2 = i.2) ∨
       (j.1 = i.1 ∧ j.2 = i.2 + 1) ∨ (j.1 = i.1 ∧ i.2 = j.2 + 1) then
      edgeMatD (f i) (f j) (surfEdgeMu μh μv j i) lam
    else
      1

/-- Unfolding identity for `surfConnD`. -/
theorem surfConnD_def (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (j i : ℤ × ℤ) :
    surfConnD f μh μv lam j i =
      if (j.1 = i.1 + 1 ∧ j.2 = i.2) ∨ (i.1 = j.1 + 1 ∧ j.2 = i.2) ∨
         (j.1 = i.1 ∧ j.2 = i.2 + 1) ∨ (j.1 = i.1 ∧ i.2 = j.2 + 1) then
        edgeMatD (f i) (f j) (surfEdgeMu μh μv j i) lam
      else
        1 := by rfl

@[simp] theorem surfConnD_horiz (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (m n : ℤ) :
    surfConnD f μh μv lam (m + 1, n) (m, n) =
      edgeMatD (f (m, n)) (f (m + 1, n)) (μh m) lam := by simp [surfConnD]

@[simp] theorem surfConnD_horiz_symm (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (m n : ℤ) :
    surfConnD f μh μv lam (m, n) (m + 1, n) =
      edgeMatD (f (m + 1, n)) (f (m, n)) (μh m) lam := by simp [surfConnD]

@[simp] theorem surfConnD_vert (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (m n : ℤ) :
    surfConnD f μh μv lam (m, n + 1) (m, n) =
      edgeMatD (f (m, n)) (f (m, n + 1)) (μv n) lam := by simp [surfConnD]

@[simp] theorem surfConnD_vert_symm (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (m n : ℤ) :
    surfConnD f μh μv lam (m, n) (m, n + 1) =
      edgeMatD (f (m, n + 1)) (f (m, n)) (μv n) lam := by simp [surfConnD]

/-- Gauged discrete connection `r(λ) = G • D(λ)` on `ℤ × ℤ`. -/
noncomputable def surfConnR (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) :
    DiscreteConnection (ℤ × ℤ) :=
  gaugeAction (fun v ↦ frameMat (f v)) (fun v ↦ frameMatInv (f v)) (surfConnD f μh μv lam)

/-- Unfolding identity for `surfConnR`. -/
theorem surfConnR_def (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) :
    surfConnR f μh μv lam =
      gaugeAction (fun v ↦ frameMat (f v)) (fun v ↦ frameMatInv (f v))
        (surfConnD f μh μv lam) := by rfl

@[simp] theorem surfConnR_horiz (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (m n : ℤ) :
    surfConnR f μh μv lam (m + 1, n) (m, n) =
      edgeMatR (f (m, n)) (f (m + 1, n)) (μh m) lam := by
  rw [surfConnR_def, gaugeAction_apply, surfConnD_horiz, edgeMatR_def]

@[simp] theorem surfConnR_horiz_symm (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (m n : ℤ) :
    surfConnR f μh μv lam (m, n) (m + 1, n) =
      edgeMatR (f (m + 1, n)) (f (m, n)) (μh m) lam := by
  rw [surfConnR_def, gaugeAction_apply, surfConnD_horiz_symm, edgeMatR_def]

@[simp] theorem surfConnR_vert (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (m n : ℤ) :
    surfConnR f μh μv lam (m, n + 1) (m, n) =
      edgeMatR (f (m, n)) (f (m, n + 1)) (μv n) lam := by
  rw [surfConnR_def, gaugeAction_apply, surfConnD_vert, edgeMatR_def]

@[simp] theorem surfConnR_vert_symm (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (m n : ℤ) :
    surfConnR f μh μv lam (m, n) (m, n + 1) =
      edgeMatR (f (m, n + 1)) (f (m, n)) (μv n) lam := by
  rw [surfConnR_def, gaugeAction_apply, surfConnD_vert_symm, edgeMatR_def]

/-- Every edge matrix of `surfConnD` maps nonzero vectors to nonzero vectors when the edge labels
are nonzero, adjacent vertices are distinct, and `lam` avoids all edge labels. -/
theorem surfConnD_mulVec_ne_zero (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ)
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (j i : ℤ × ℤ) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (surfConnD f μh μv lam j i) v ≠ 0 := by
  rcases j with ⟨m₂, n₂⟩; rcases i with ⟨m₁, n₁⟩
  by_cases h1 : m₂ = m₁ + 1 ∧ n₂ = n₁
  · rcases h1 with ⟨rfl, rfl⟩; rw [surfConnD_horiz]
    exact edgeMatD_mulVec_ne_zero (hfh m₁ n₂) (hμh m₁) (hlam_h m₁)
  · by_cases h2 : m₁ = m₂ + 1 ∧ n₂ = n₁
    · rcases h2 with ⟨rfl, rfl⟩; rw [surfConnD_horiz_symm]
      exact edgeMatD_mulVec_ne_zero (hfh m₂ n₂).symm (hμh m₂) (hlam_h m₂)
    · by_cases h3 : m₂ = m₁ ∧ n₂ = n₁ + 1
      · rcases h3 with ⟨rfl, rfl⟩; rw [surfConnD_vert]
        exact edgeMatD_mulVec_ne_zero (hfv m₂ n₁) (hμv n₁) (hlam_v n₁)
      · by_cases h4 : m₂ = m₁ ∧ n₁ = n₂ + 1
        · rcases h4 with ⟨rfl, rfl⟩; rw [surfConnD_vert_symm]
          exact edgeMatD_mulVec_ne_zero (hfv m₂ n₂).symm (hμv n₂) (hlam_v n₂)
        · have hnone : ¬((m₂ = m₁ + 1 ∧ n₂ = n₁) ∨ (m₁ = m₂ + 1 ∧ n₂ = n₁) ∨
              (m₂ = m₁ ∧ n₂ = n₁ + 1) ∨ (m₂ = m₁ ∧ n₁ = n₂ + 1)) := by tauto
          rw [surfConnD_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnone h))]
          exact mulVec_ne_zero_of_mul_eq_one (Matrix.one_mul 1)

private theorem mulVec_ne_zero_mul {A B : Matrix (Fin 2) (Fin 2) ℍ}
    (hA : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec A v ≠ 0)
    (hB : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec B v ≠ 0) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (A * B) v ≠ 0 := fun v hv ↦ by
  rw [← Matrix.mulVec_mulVec]; exact hA _ (hB v hv)

/-- Every edge matrix of `surfConnR` maps nonzero vectors to nonzero vectors when the edge labels
are nonzero, adjacent vertices are distinct, and `lam` avoids all edge labels. -/
theorem surfConnR_mulVec_ne_zero (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ)
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (j i : ℤ × ℤ) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (surfConnR f μh μv lam j i) v ≠ 0 := by
  rw [surfConnR_def, gaugeAction_apply]
  exact mulVec_ne_zero_mul
    (mulVec_ne_zero_mul (frameMat_mulVec_ne_zero (f j))
      (surfConnD_mulVec_ne_zero f μh μv lam hμh hμv hlam_h hlam_v hfh hfv j i))
    (frameMatInv_mulVec_ne_zero (f i))

/-- Congruence lemma for `actHP1` along matrix equality. -/
theorem actHP1_congr {A B : Matrix (Fin 2) (Fin 2) ℍ} (h : A = B)
    (hA : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec A v ≠ 0)
    (hB : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec B v ≠ 0) (p : HP1) :
    actHP1 A hA p = actHP1 B hB p := by subst h; rfl

/-- Projective `HP¹`-connection `r(λ)^P` induced by `surfConnR`. -/
noncomputable def surfConnRP (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ)
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1)) :
    (ℤ × ℤ) → (ℤ × ℤ) → HP1 → HP1 :=
  fun j i ↦ actHP1 (surfConnR f μh μv lam j i)
    (surfConnR_mulVec_ne_zero f μh μv lam hμh hμv hlam_h hlam_v hfh hfv j i)

/-- Unfolding identity for `surfConnRP`. -/
theorem surfConnRP_def (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ)
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (j i : ℤ × ℤ) (p : HP1) :
    surfConnRP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv j i p =
      actHP1 (surfConnR f μh μv lam j i)
        (surfConnR_mulVec_ne_zero f μh μv lam hμh hμv hlam_h hlam_v hfh hfv j i) p := by rfl

/-- Evaluation of `surfConnRP` on a forward horizontal edge. -/
theorem surfConnRP_horiz (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ)
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (m n : ℤ) (p : HP1) :
    surfConnRP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv (m + 1, n) (m, n) p =
      actHP1 (edgeMatR (f (m, n)) (f (m + 1, n)) (μh m) lam)
        (edgeMatR_mulVec_ne_zero (hfh m n) (hμh m) (hlam_h m)) p :=
  actHP1_congr (surfConnR_horiz f μh μv lam m n) _ _ p

/-- Evaluation of `surfConnRP` on a forward vertical edge. -/
theorem surfConnRP_vert (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ)
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (m n : ℤ) (p : HP1) :
    surfConnRP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv (m, n + 1) (m, n) p =
      actHP1 (edgeMatR (f (m, n)) (f (m, n + 1)) (μv n) lam)
        (edgeMatR_mulVec_ne_zero (hfv m n) (hμv n) (hlam_v n)) p :=
  actHP1_congr (surfConnR_vert f μh μv lam m n) _ _ p

/-- Projective `HP¹`-connection `D(λ)^P` induced by `surfConnD`. -/
private noncomputable def surfConnDP (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ)
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1)) :
    (ℤ × ℤ) → (ℤ × ℤ) → HP1 → HP1 :=
  fun j i ↦ actHP1 (surfConnD f μh μv lam j i)
    (surfConnD_mulVec_ne_zero f μh μv lam hμh hμv hlam_h hlam_v hfh hfv j i)

private theorem un_gauge_surfConnR (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (j i : ℤ × ℤ) :
    frameMatInv (f j) * surfConnR f μh μv lam j i * frameMat (f i) =
      surfConnD f μh μv lam j i := by
  rw [surfConnR_def, gaugeAction_apply]
  calc
    frameMatInv (f j) * (frameMat (f j) * surfConnD f μh μv lam j i * frameMatInv (f i)) *
        frameMat (f i)
      = (frameMatInv (f j) * frameMat (f j)) * surfConnD f μh μv lam j i *
          (frameMatInv (f i) * frameMat (f i)) := by simp only [Matrix.mul_assoc]
    _ = surfConnD f μh μv lam j i := by
          rw [frameMatInv_mul_frameMat, frameMatInv_mul_frameMat, Matrix.one_mul, Matrix.mul_one]

/-- Matrix flatness of `surfConnR` on a quadrilateral is equivalent to matrix flatness of
`surfConnD` on the same quadrilateral. -/
theorem isFlatMatrixQuad_surfConnR_iff_surfConnD (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ)
    (m n : ℤ) :
    IsFlatMatrixQuad (surfConnR f μh μv lam) m n ↔
      IsFlatMatrixQuad (surfConnD f μh μv lam) m n := by
  refine ⟨fun hflat ↦ ?_,
    fun hflat ↦ gaugeAction_isFlatMatrixQuad (fun v ↦ frameMatInv_mul_frameMat (f v)) hflat⟩
  have hback := gaugeAction_isFlatMatrixQuad (G := fun v ↦ frameMatInv (f v))
    (Ginv := fun v ↦ frameMat (f v)) (fun v ↦ frameMat_mul_frameMatInv (f v)) hflat
  have hEq : gaugeAction (fun v ↦ frameMatInv (f v)) (fun v ↦ frameMat (f v))
      (surfConnR f μh μv lam) = surfConnD f μh μv lam :=
    funext fun j ↦ funext fun i ↦ un_gauge_surfConnR f μh μv lam j i
  rwa [hEq] at hback

private theorem surfConnD_quad_entries (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (lam : ℝ) (m n : ℤ) :
    let A := surfConnD f μh μv lam (m + 1, n + 1) (m + 1, n) *
      surfConnD f μh μv lam (m + 1, n) (m, n)
    let B := surfConnD f μh μv lam (m + 1, n + 1) (m, n + 1) *
      surfConnD f μh μv lam (m, n + 1) (m, n)
    A 0 0 = 1 + lam • ((f (m + 1, n) - f (m + 1, n + 1)) * dualFormH f μh m n) ∧
    A 0 1 = f (m, n) - f (m + 1, n + 1) ∧
    A 1 0 = lam • (dualFormV f μv (m + 1) n + dualFormH f μh m n) ∧
    A 1 1 = 1 + lam • (dualFormV f μv (m + 1) n * (f (m, n) - f (m + 1, n))) ∧
    B 0 0 = 1 + lam • ((f (m, n + 1) - f (m + 1, n + 1)) * dualFormV f μv m n) ∧
    B 0 1 = f (m, n) - f (m + 1, n + 1) ∧
    B 1 0 = lam • (dualFormH f μh m (n + 1) + dualFormV f μv m n) ∧
    B 1 1 = 1 + lam • (dualFormH f μh m (n + 1) * (f (m, n) - f (m, n + 1))) := by
  dsimp only
  simp only [surfConnD_horiz, surfConnD_vert, Matrix.mul_apply, Fin.sum_univ_two,
    edgeMatD_00, edgeMatD_01, edgeMatD_10, edgeMatD_11, one_mul, mul_one,
    dualFormH_def, dualFormV_def, div_eq_mul_inv, mul_smul_comm, smul_mul_assoc, smul_add,
    smul_smul]
  refine ⟨trivial, ?_, trivial, ?_, trivial, ?_, trivial, ?_⟩ <;> abel

/-- Forward direction of the flat-connection theorem: if `f` is discrete isothermic, then
`surfConnR f μh μv lam` is flat on every elementary quadrilateral for every `lam : ℝ`. -/
theorem isDiscreteIsothermic_flatMatrixQuad {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (lam : ℝ) (m n : ℤ) :
    IsFlatMatrixQuad (surfConnR f μh μv lam) m n := by
  rw [isFlatMatrixQuad_surfConnR_iff_surfConnD, isFlatMatrixQuad_iff]
  obtain ⟨h1, h2, h3, _⟩ := quat_isothermic_quad_identities hf m n
  obtain ⟨hA00, hA01, hA10, hA11, hB00, hB01, hB10, hB11⟩ :=
    surfConnD_quad_entries f μh μv lam m n
  refine matrix2_ext ?_ ?_ ?_ ?_
  · rw [hA00, hB00, h2]
  · rw [hA01, hB01]
  · rw [hA10, hB10]; congr 1
    calc
      dualFormV f μv (m + 1) n + dualFormH f μh m n
        = (dualFormH f μh m n + dualFormV f μv (m + 1) n -
            dualFormH f μh m (n + 1) - dualFormV f μv m n) +
            (dualFormH f μh m (n + 1) + dualFormV f μv m n) := by abel
      _ = dualFormH f μh m (n + 1) + dualFormV f μv m n := by rw [h1, zero_add]
  · rw [hA11, hB11, h3]

/-- Projective `HP¹` flatness of `surfConnRP` for a discrete isothermic surface whenever `lam`
avoids all edge labels. -/
theorem isDiscreteIsothermic_flatHP1Quad {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (lam : ℝ)
    (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n) (m n : ℤ) :
    IsFlatHP1Quad (surfConnRP f μh μv lam hf.muH_ne_zero hf.muV_ne_zero
      hlam_h hlam_v hf.horiz_ne hf.vert_ne) m n := by
  intro p
  have hflat : surfConnR f μh μv lam (m + 1, n + 1) (m + 1, n) *
      surfConnR f μh μv lam (m + 1, n) (m, n) =
      surfConnR f μh μv lam (m + 1, n + 1) (m, n + 1) *
      surfConnR f μh μv lam (m, n + 1) (m, n) :=
    isDiscreteIsothermic_flatMatrixQuad hf lam m n
  have hR := surfConnR_mulVec_ne_zero f μh μv lam hf.muH_ne_zero hf.muV_ne_zero
    hlam_h hlam_v hf.horiz_ne hf.vert_ne
  have h12 := mulVec_ne_zero_mul (hR (m + 1, n + 1) (m + 1, n)) (hR (m + 1, n) (m, n))
  have h34 := mulVec_ne_zero_mul (hR (m + 1, n + 1) (m, n + 1)) (hR (m, n + 1) (m, n))
  simp only [surfConnRP_def]
  rw [← actHP1_mul _ _ _ _ h12, ← actHP1_mul _ _ _ _ h34]
  exact actHP1_congr hflat h12 h34 p

private theorem crossRatio_of_quad_00 {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hμv : ∀ n, μv n ≠ 0)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    {m n : ℤ}
    (h00 : (f (m + 1, n) - f (m + 1, n + 1)) * dualFormH f μh m n =
      (f (m, n + 1) - f (m + 1, n + 1)) * dualFormV f μv m n) :
    quatCrossRatio (f (m, n)) (f (m + 1, n)) (f (m + 1, n + 1)) (f (m, n + 1)) =
      ((μv n / μh m : ℝ) : ℍ) := by
  have hx : f (m, n) - f (m + 1, n) ≠ 0 := sub_ne_zero.mpr (hfh m n)
  have hy : f (m + 1, n) - f (m + 1, n + 1) ≠ 0 := sub_ne_zero.mpr (hfv (m + 1) n)
  have hb : ((μv n : ℝ) : ℍ) ≠ 0 := mt Quaternion.coe_inj.mp (hμv n)
  rw [dualFormH_eq_mul, dualFormV_eq_mul] at h00
  have hcomm : ∀ (r : ℝ) (q : ℍ), q * ((r : ℍ))⁻¹ = ((r : ℍ))⁻¹ * q := fun r q ↦ by
    rw [← Quaternion.coe_inv, Quaternion.coe_commutes]
  have hrhs : (f (m, n + 1) - f (m + 1, n + 1)) * (f (m, n) - f (m, n + 1))⁻¹ =
      (f (m + 1, n + 1) - f (m, n + 1)) * (f (m, n + 1) - f (m, n))⁻¹ := by
    rw [← neg_sub (f (m + 1, n + 1)) (f (m, n + 1)), ← neg_sub (f (m, n + 1)) (f (m, n)),
      inv_neg, neg_mul, mul_neg, neg_neg]
  have h00' : ((μh m : ℍ))⁻¹ * ((f (m + 1, n) - f (m + 1, n + 1)) *
      (f (m, n) - f (m + 1, n))⁻¹) =
      ((μv n : ℍ))⁻¹ * ((f (m + 1, n + 1) - f (m, n + 1)) * (f (m, n + 1) - f (m, n))⁻¹) := by
    rw [← mul_assoc, ← hcomm, mul_assoc, h00, ← mul_assoc, hcomm, mul_assoc, hrhs]
  set p := (f (m, n) - f (m + 1, n)) * (f (m + 1, n) - f (m + 1, n + 1))⁻¹
  have hmul := congrArg (fun u ↦ (μv n : ℍ) * p * u) h00'
  have hl : (μv n : ℍ) * p *
      (((μh m : ℍ))⁻¹ * ((f (m + 1, n) - f (m + 1, n + 1)) * (f (m, n) - f (m + 1, n))⁻¹)) =
      ((μv n / μh m : ℝ) : ℍ) := by
    rw [← mul_assoc, mul_assoc (μv n : ℍ) p, hcomm, ← mul_assoc (μv n : ℍ),
      mul_assoc ((μv n : ℍ) * ((μh m : ℍ))⁻¹) p]
    simp only [p, mul_assoc, inv_mul_cancel_left₀ hy, mul_inv_cancel₀ hx, mul_one,
      ← Quaternion.coe_inv, ← Quaternion.coe_mul, div_eq_mul_inv]
  have hr : (μv n : ℍ) * p *
      (((μv n : ℍ))⁻¹ * ((f (m + 1, n + 1) - f (m, n + 1)) * (f (m, n + 1) - f (m, n))⁻¹)) =
      quatCrossRatio (f (m, n)) (f (m + 1, n)) (f (m + 1, n + 1)) (f (m, n + 1)) := by
    rw [← mul_assoc, mul_assoc (μv n : ℍ) p, hcomm, ← mul_assoc (μv n : ℍ),
      mul_inv_cancel₀ hb, one_mul, mul_assoc, quatCrossRatio_def]; simp only [mul_assoc]
  exact hr.symm.trans (hmul.symm.trans hl)

/-- Converse of the flat-connection theorem in `M₂(ℍ)`: matrix flatness of `surfConnR` at any
single nonzero parameter `lam` implies discrete isothermicity. -/
theorem isDiscreteIsothermic_of_flatMatrixQuad {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (hflat : ∃ lam : ℝ, lam ≠ 0 ∧ ∀ m n, IsFlatMatrixQuad (surfConnR f μh μv lam) m n) :
    IsDiscreteIsothermic f μh μv := by
  obtain ⟨lam, hlam, hfl⟩ := hflat
  refine ⟨hμh, hμv, hfh, hfv, fun m n ↦ ?_⟩
  have hD : IsFlatMatrixQuad (surfConnD f μh μv lam) m n :=
    (isFlatMatrixQuad_surfConnR_iff_surfConnD f μh μv lam m n).mp (hfl m n)
  have h00_eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ ↦ M 0 0) hD
  obtain ⟨hA00, _, _, _, hB00, _, _, _⟩ := surfConnD_quad_entries f μh μv lam m n
  rw [hA00, hB00, add_right_inj] at h00_eq
  exact crossRatio_of_quad_00 hμv hfh hfv (smul_right_injective ℍ hlam h00_eq)

/-- Equivalence between discrete isothermicity and matrix flatness of the associated `1`-parameter
family of connections `r(λ)`. -/
theorem isDiscreteIsothermic_iff_flatMatrixQuad {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1)) :
    IsDiscreteIsothermic f μh μv ↔
      ∀ lam m n, IsFlatMatrixQuad (surfConnR f μh μv lam) m n :=
  ⟨fun hf lam m n ↦ isDiscreteIsothermic_flatMatrixQuad hf lam m n,
   fun hflat ↦ isDiscreteIsothermic_of_flatMatrixQuad hμh hμv hfh hfv ⟨1, one_ne_zero, hflat 1⟩⟩

private theorem matrix_eq_right_mul_of_actHP1_eq {A B : Matrix (Fin 2) (Fin 2) ℍ}
    (hA : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec A v ≠ 0)
    (hB : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec B v ≠ 0)
    (heq : ∀ p : HP1, actHP1 A hA p = actHP1 B hB p) :
    ∃ c : ℍ, c ≠ 0 ∧ ∀ i j, B i j * c = A i j := by
  have hB_inj : Function.Injective (Matrix.mulVec B) := fun u v huv ↦ by
    by_contra hne
    exact hB (u - v) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, huv, sub_self])
  have h1 := heq (hp1FromVec ![1, 0] (fun h ↦ one_ne_zero (congrFun h 0)))
  rw [actHP1_hp1FromVec, actHP1_hp1FromVec, hp1FromVec_eq_iff] at h1
  obtain ⟨c₁, _, hcol0⟩ := h1
  have h2 := heq (hp1FromVec ![0, 1] (fun h ↦ one_ne_zero (congrFun h 1)))
  rw [actHP1_hp1FromVec, actHP1_hp1FromVec, hp1FromVec_eq_iff] at h2
  obtain ⟨c₂, _, hcol1⟩ := h2
  have h3 := heq (hp1FromVec ![1, 1] (fun h ↦ one_ne_zero (congrFun h 0)))
  rw [actHP1_hp1FromVec, actHP1_hp1FromVec, hp1FromVec_eq_iff] at h3
  obtain ⟨c₃, hc₃, hcol12⟩ := h3
  have hc0 : ∀ i, B i 0 * c₁ = A i 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcol0 i
  have hc1' : ∀ i, B i 1 * c₂ = A i 1 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcol1 i
  have hc12 : ∀ i, (B i 0 + B i 1) * c₃ = A i 0 + A i 1 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcol12 i
  have hvec : Matrix.mulVec B ![c₁, c₂] = Matrix.mulVec B ![c₃, c₃] := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hc0 i, hc1' i, ← hc12 i, add_mul]
  have hceq := hB_inj hvec
  have hc13 : c₁ = c₃ := congrFun hceq 0
  have hc23 : c₂ = c₃ := congrFun hceq 1
  refine ⟨c₃, hc₃, fun i j ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · rw [← hc13]; exact hc0 i
  · rw [Fin.eq_zero j', ← hc23]; exact hc1' i

private theorem surfConnD_quad_right_mul_of_flatHP1Quad {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    {lam : ℝ} (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n) {m n : ℤ}
    (hflat : IsFlatHP1Quad (surfConnRP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv) m n) :
    ∃ c : ℍ, c ≠ 0 ∧ ∀ i j,
      (surfConnD f μh μv lam (m + 1, n + 1) (m, n + 1) *
        surfConnD f μh μv lam (m, n + 1) (m, n)) i j * c =
      (surfConnD f μh μv lam (m + 1, n + 1) (m + 1, n) *
        surfConnD f μh μv lam (m + 1, n) (m, n)) i j := by
  have hD := surfConnD_mulVec_ne_zero f μh μv lam hμh hμv hlam_h hlam_v hfh hfv
  have hG_inv : ∀ (v : ℤ × ℤ) (p : HP1), actHP1 (frameMat (f v)) (frameMat_mulVec_ne_zero _)
      (actHP1 (frameMatInv (f v)) (frameMatInv_mulVec_ne_zero _) p) = p := fun v p ↦ by
    rw [← actHP1_mul _ _ _ _ (mulVec_ne_zero_mul (frameMat_mulVec_ne_zero _)
      (frameMatInv_mulVec_ne_zero _)), actHP1_congr (frameMat_mul_frameMatInv (f v)) _
      (mulVec_ne_zero_of_mul_eq_one (Matrix.one_mul 1)) p, actHP1_one]
  have hDflat : IsFlatHP1Quad
      (surfConnDP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv) m n := fun p ↦ by
    have hstep : ∀ j i q,
        gaugeActionHP1 (fun v ↦ actHP1 (frameMatInv (f v)) (frameMatInv_mulVec_ne_zero _))
          (fun v ↦ actHP1 (frameMat (f v)) (frameMat_mulVec_ne_zero _))
          (surfConnRP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv) j i q =
          surfConnDP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv j i q := fun j i q ↦ by
      simp only [gaugeActionHP1_apply, surfConnRP_def, surfConnDP]
      have h1 := mulVec_ne_zero_mul (frameMatInv_mulVec_ne_zero (f j))
        (surfConnR_mulVec_ne_zero f μh μv lam hμh hμv hlam_h hlam_v hfh hfv j i)
      have h2 := mulVec_ne_zero_mul h1 (frameMat_mulVec_ne_zero (f i))
      rw [← actHP1_mul _ _ _ _ h1, ← actHP1_mul _ _ _ _ h2]
      exact actHP1_congr (un_gauge_surfConnR f μh μv lam j i) h2 _ q
    have hp := gaugeActionHP1_isFlatHP1Quad hG_inv hflat p
    rwa [hstep, hstep, hstep, hstep] at hp
  have hA := mulVec_ne_zero_mul (hD (m + 1, n + 1) (m + 1, n)) (hD (m + 1, n) (m, n))
  have hB := mulVec_ne_zero_mul (hD (m + 1, n + 1) (m, n + 1)) (hD (m, n + 1) (m, n))
  exact matrix_eq_right_mul_of_actHP1_eq hA hB fun p ↦ by
    rw [actHP1_mul _ _ _ _ hA, actHP1_mul _ _ _ _ hB]; exact hDflat p

/-- Projective `HP¹` converse of the flat-connection theorem: if every elementary quadrilateral
has nondegenerate diagonal `f (m, n) ≠ f (m + 1, n + 1)` and `surfConnRP` is flat at a single
nonzero `lam` avoiding all edge labels, then `f` is discrete isothermic. -/
theorem isDiscreteIsothermic_of_flatHP1Quad {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {lam : ℝ}
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (hdiag : ∀ m n, f (m, n) ≠ f (m + 1, n + 1))
    (hlam0 : lam ≠ 0) (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n)
    (hflat : ∀ m n, IsFlatHP1Quad
      (surfConnRP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv) m n) :
    IsDiscreteIsothermic f μh μv := by
  refine ⟨hμh, hμv, hfh, hfv, fun m n ↦ ?_⟩
  obtain ⟨c, _, hc⟩ := surfConnD_quad_right_mul_of_flatHP1Quad hμh hμv hfh hfv hlam_h hlam_v
    (hflat m n)
  obtain ⟨hA00, hA01, _, _, hB00, hB01, _, _⟩ := surfConnD_quad_entries f μh μv lam m n
  have h01 := hc 0 1; rw [hB01, hA01] at h01
  have hc1 : c = 1 := mul_left_cancel₀ (sub_ne_zero.mpr (hdiag m n)) (by rwa [mul_one])
  have h00 := hc 0 0; rw [hc1, mul_one, hB00, hA00, add_right_inj] at h00
  exact crossRatio_of_quad_00 hμv hfh hfv (smul_right_injective ℍ hlam0 h00.symm)

/-- Equivalence between discrete isothermicity and projective `HP¹` flatness of `surfConnRP` at
any nonzero parameter `lam` avoiding all edge labels, for surfaces with nondegenerate
quadrilateral diagonals. -/
theorem isDiscreteIsothermic_iff_flatHP1Quad {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {lam : ℝ}
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (hdiag : ∀ m n, f (m, n) ≠ f (m + 1, n + 1))
    (hlam0 : lam ≠ 0) (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n) :
    IsDiscreteIsothermic f μh μv ↔
      ∀ m n, IsFlatHP1Quad
        (surfConnRP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv) m n :=
  ⟨fun hf m n ↦ isDiscreteIsothermic_flatHP1Quad hf lam hlam_h hlam_v m n,
   isDiscreteIsothermic_of_flatHP1Quad hμh hμv hfh hfv hdiag hlam0 hlam_h hlam_v⟩

/-- Full `1`-parameter projective `HP¹` converse of the flat-connection theorem: if `surfConnRP`
is flat on every elementary quadrilateral for every
parameter `lam : ℝ` avoiding all edge labels, then `f` is discrete isothermic (no diagonal
nondegeneracy assumption is needed). -/
theorem isDiscreteIsothermic_of_forall_flatHP1Quad {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (hflat : ∀ (lam : ℝ) (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n) (m n : ℤ),
      IsFlatHP1Quad (surfConnRP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv) m n) :
    IsDiscreteIsothermic f μh μv := by
  refine ⟨hμh, hμv, hfh, hfv, fun m n ↦ ?_⟩
  have hS : (Set.range μh ∪ Set.range μv ∪ {0, 2 / ((μh m)⁻¹ + (μv n)⁻¹)}).Countable :=
    ((Set.countable_range μh).union (Set.countable_range μv)).union (Set.to_countable _)
  have ⟨lam, hlam⟩ : ∃ lam : ℝ,
      lam ∉ Set.range μh ∪ Set.range μv ∪ {0, 2 / ((μh m)⁻¹ + (μv n)⁻¹)} := by
    by_contra h; push Not at h
    exact Cardinal.not_countable_real ((Set.eq_univ_of_forall h) ▸ hS)
  have hlam_h : ∀ m', lam ≠ μh m' := fun m' h ↦ hlam (Or.inl (Or.inl ⟨m', h.symm⟩))
  have hlam_v : ∀ n', lam ≠ μv n' := fun n' h ↦ hlam (Or.inl (Or.inr ⟨n', h.symm⟩))
  have hlam0 : lam ≠ 0 := fun h ↦ hlam (Or.inr (Or.inl h))
  have hlam2 : lam ≠ 2 / ((μh m)⁻¹ + (μv n)⁻¹) := fun h ↦ hlam (Or.inr (Or.inr h))
  obtain ⟨c, _, hc⟩ := surfConnD_quad_right_mul_of_flatHP1Quad hμh hμv hfh hfv hlam_h hlam_v
    (hflat lam hlam_h hlam_v m n)
  obtain ⟨hA00, hA01, _, hA11, hB00, hB01, _, hB11⟩ := surfConnD_quad_entries f μh μv lam m n
  by_cases hdiag : f (m, n) = f (m + 1, n + 1)
  · have hcoe : ∀ r : ℝ, (1 : ℍ) + -(r • (1 : ℍ)) = ((1 - r : ℝ) : ℍ) := fun r ↦ by
      rw [← Quaternion.coe_mul_eq_smul, mul_one, Quaternion.coe_sub, Quaternion.coe_one,
        sub_eq_add_neg]
    set a : ℝ := 1 - lam / μh m; set b : ℝ := 1 - lam / μv n
    have hc00 : (b : ℍ) * c = (a : ℍ) := by
      simpa only [hB00, hA00, dualFormH_def, dualFormV_def, ← hdiag, mul_smul_comm, smul_smul,
        ← neg_sub (f (m, n)), neg_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hfh m n)),
        mul_inv_cancel₀ (sub_ne_zero.mpr (hfv m n)), smul_neg, ← div_eq_mul_inv lam, hcoe]
        using hc 0 0
    have hc11 : (a : ℍ) * c = (b : ℍ) := by
      simpa only [hB11, hA11, dualFormH_def, dualFormV_def, ← hdiag, smul_mul_assoc, smul_smul,
        ← neg_sub (f (m, n)), inv_neg, neg_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (hfh m n)),
        inv_mul_cancel₀ (sub_ne_zero.mpr (hfv m n)), smul_neg, ← div_eq_mul_inv lam, hcoe]
        using hc 1 1
    have hab_sq : a * a = b * b := Quaternion.coe_inj.mp <| calc
      ((a * a : ℝ) : ℍ) = (a : ℍ) * ((b : ℍ) * c) := by rw [hc00, Quaternion.coe_mul]
      _ = (b : ℍ) * ((a : ℍ) * c) := by
          rw [← mul_assoc, Quaternion.coe_commutes a (b : ℍ), mul_assoc]
      _ = ((b * b : ℝ) : ℍ) := by rw [hc11, Quaternion.coe_mul]
    have hμeq : μh m = μv n := by
      rcases mul_self_eq_mul_self_iff.mp hab_sq with heq | hneg
      · exact inv_injective (mul_left_cancel₀ hlam0 (by
          simpa only [div_eq_mul_inv] using (show lam / μh m = lam / μv n by linarith)))
      · have hsum : lam * ((μh m)⁻¹ + (μv n)⁻¹) = 2 := by
          simpa only [div_eq_mul_inv, mul_add] using (show lam / μh m + lam / μv n = 2 by linarith)
        exact absurd ((eq_div_iff (fun h0 ↦ by rw [h0, mul_zero] at hsum; norm_num at hsum)).mpr
          hsum) hlam2
    rw [quatCrossRatio_def, ← hdiag, ← neg_sub (f (m, n)) (f (m + 1, n)),
      ← neg_sub (f (m, n)) (f (m, n + 1)), inv_neg, inv_neg, mul_neg, mul_neg, neg_mul, neg_mul,
      neg_neg, mul_inv_cancel₀ (sub_ne_zero.mpr (hfh m n)), one_mul,
      mul_inv_cancel₀ (sub_ne_zero.mpr (hfv m n)), hμeq, div_self (hμv n), Quaternion.coe_one]
  · have h01 := hc 0 1; rw [hB01, hA01] at h01
    have hc1 : c = 1 := mul_left_cancel₀ (sub_ne_zero.mpr hdiag) (by rwa [mul_one])
    have h00 := hc 0 0; rw [hc1, mul_one, hB00, hA00, add_right_inj] at h00
    exact crossRatio_of_quad_00 hμv hfh hfv (smul_right_injective ℍ hlam0 h00.symm)

/-- Full `1`-parameter equivalence between discrete isothermicity and projective `HP¹` flatness of
the associated family `r(λ)^P` (, lines 504–512 of `CLO_discTori.tex`). -/
theorem isDiscreteIsothermic_iff_forall_flatHP1Quad {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1)) :
    IsDiscreteIsothermic f μh μv ↔
      ∀ (lam : ℝ) (hlam_h : ∀ m, lam ≠ μh m) (hlam_v : ∀ n, lam ≠ μv n) (m n : ℤ),
        IsFlatHP1Quad (surfConnRP f μh μv lam hμh hμv hlam_h hlam_v hfh hfv) m n :=
  ⟨fun hf lam hlam_h hlam_v m n ↦ isDiscreteIsothermic_flatHP1Quad hf lam hlam_h hlam_v m n,
   isDiscreteIsothermic_of_forall_flatHP1Quad hμh hμv hfh hfv⟩

end FlatConnections

/-! ### 4. Darboux transformations -/

section DarbouxTransformations

/-- A discrete surface `fhat : ℤ × ℤ → ℍ` is a Darboux transform of `f` with factorising
functions `(μh, μv)` and spectral parameter `ν` if `fhat` is disjoint from `f` at every vertex,
has distinct adjacent vertices, and satisfies the Darboux cross-ratio condition on every
horizontal and vertical edge. -/
def IsDarbouxTransform (f fhat : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (ν : ℝ) : Prop :=
  (∀ m n, f (m, n) ≠ fhat (m, n)) ∧
  (∀ m n, fhat (m, n) ≠ fhat (m + 1, n)) ∧
  (∀ m n, fhat (m, n) ≠ fhat (m, n + 1)) ∧
  (∀ m n,
    quatCrossRatio (f (m, n)) (f (m + 1, n)) (fhat (m + 1, n)) (fhat (m, n)) =
      ((ν / μh m : ℝ) : ℍ)) ∧
  (∀ m n,
    quatCrossRatio (f (m, n)) (f (m, n + 1)) (fhat (m, n + 1)) (fhat (m, n)) =
      ((ν / μv n : ℝ) : ℍ))

/-- Unfolding characterization of `IsDarbouxTransform`. -/
theorem isDarbouxTransform_iff (f fhat : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (ν : ℝ) :
    IsDarbouxTransform f fhat μh μv ν ↔
      (∀ m n, f (m, n) ≠ fhat (m, n)) ∧
      (∀ m n, fhat (m, n) ≠ fhat (m + 1, n)) ∧
      (∀ m n, fhat (m, n) ≠ fhat (m, n + 1)) ∧
      (∀ m n,
        quatCrossRatio (f (m, n)) (f (m + 1, n)) (fhat (m + 1, n)) (fhat (m, n)) =
          ((ν / μh m : ℝ) : ℍ)) ∧
      (∀ m n,
        quatCrossRatio (f (m, n)) (f (m, n + 1)) (fhat (m, n + 1)) (fhat (m, n)) =
          ((ν / μv n : ℝ) : ℍ)) := Iff.rfl

/-- Vertices of a surface and its Darboux transform are disjoint. -/
theorem IsDarbouxTransform.ne_self {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hd : IsDarbouxTransform f fhat μh μv ν) (m n : ℤ) : f (m, n) ≠ fhat (m, n) := hd.1 m n

/-- Horizontally adjacent vertices of a Darboux transform are distinct. -/
theorem IsDarbouxTransform.hat_horiz_ne {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hd : IsDarbouxTransform f fhat μh μv ν) (m n : ℤ) : fhat (m, n) ≠ fhat (m + 1, n) :=
  hd.2.1 m n

/-- Vertically adjacent vertices of a Darboux transform are distinct. -/
theorem IsDarbouxTransform.hat_vert_ne {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hd : IsDarbouxTransform f fhat μh μv ν) (m n : ℤ) : fhat (m, n) ≠ fhat (m, n + 1) :=
  hd.2.2.1 m n

/-- Horizontal Darboux cross-ratio identity. -/
theorem IsDarbouxTransform.horiz_crossRatio {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hd : IsDarbouxTransform f fhat μh μv ν) (m n : ℤ) :
    quatCrossRatio (f (m, n)) (f (m + 1, n)) (fhat (m + 1, n)) (fhat (m, n)) =
      ((ν / μh m : ℝ) : ℍ) := hd.2.2.2.1 m n

/-- Vertical Darboux cross-ratio identity. -/
theorem IsDarbouxTransform.vert_crossRatio {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hd : IsDarbouxTransform f fhat μh μv ν) (m n : ℤ) :
    quatCrossRatio (f (m, n)) (f (m, n + 1)) (fhat (m, n + 1)) (fhat (m, n)) =
      ((ν / μv n : ℝ) : ℍ) := hd.2.2.2.2 m n

/-- Darboux pairs are symmetric when `ν ≠ 0`, edge labels are nonzero, and `f` has distinct
adjacent vertices. -/
theorem isDarbouxTransform_symm {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hν : ν ≠ 0) (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (hd : IsDarbouxTransform f fhat μh μv ν) :
    IsDarbouxTransform fhat f μh μv ν := by
  refine ⟨fun m n ↦ (hd.ne_self m n).symm, hfh, hfv, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · have hr0 : ((ν / μh m : ℝ) : ℍ) ≠ 0 := mt Quaternion.coe_inj.mp (div_ne_zero hν (hμh m))
    have hsw := quatCrossRatio_swap_pairs_of_central (fun z ↦ Quaternion.coe_commutes _ z) hr0
      (hfh m n) (hd.ne_self (m + 1) n) (hd.hat_horiz_ne m n).symm (hd.ne_self m n).symm
      (hd.horiz_crossRatio m n)
    exact quatCrossRatio_reverse_of_central (fun z ↦ Quaternion.coe_commutes _ z) hr0
      (hd.hat_horiz_ne m n).symm (hd.ne_self m n).symm (hfh m n) (hd.ne_self (m + 1) n) hsw
  · have hr0 : ((ν / μv n : ℝ) : ℍ) ≠ 0 := mt Quaternion.coe_inj.mp (div_ne_zero hν (hμv n))
    have hsw := quatCrossRatio_swap_pairs_of_central (fun z ↦ Quaternion.coe_commutes _ z) hr0
      (hfv m n) (hd.ne_self m (n + 1)) (hd.hat_vert_ne m n).symm (hd.ne_self m n).symm
      (hd.vert_crossRatio m n)
    exact quatCrossRatio_reverse_of_central (fun z ↦ Quaternion.coe_commutes _ z) hr0
      (hd.hat_vert_ne m n).symm (hd.ne_self m n).symm (hfv m n) (hd.ne_self m (n + 1)) hsw

private theorem darboux_edge_diff_fwd {fi fj fhi fhj : ℍ} {μij ν : ℝ}
    (hne : fi ≠ fj) (hhi : fhi ≠ fi) (hhj : fhj ≠ fj)
    (hcr : quatCrossRatio fi fj fhj fhi = ((ν / μij : ℝ) : ℍ)) :
    fhi - fhj = ν • ((fhj - fj) * ((μij⁻¹ : ℝ) • (fi - fj)⁻¹) * (fhi - fi)) := by
  have h1 := congrArg (fun u ↦ (fj - fhj) * (fi - fj)⁻¹ * u * (fhi - fi)) hcr
  simp only [quatCrossRatio_def, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hhi),
    inv_mul_cancel_left₀ (sub_ne_zero.mpr hne), mul_inv_cancel_left₀ (sub_ne_zero.mpr hhj.symm),
    mul_one] at h1
  rw [← neg_sub fhi fhj, ← neg_sub fhj fj, neg_mul, neg_inj] at h1
  rw [h1, div_eq_mul_inv, Quaternion.coe_mul_eq_smul]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]

private theorem darboux_edge_diff_rev {fi fj fhi fhj : ℍ} {μij ν : ℝ}
    (hμ : μij ≠ 0) (hν : ν ≠ 0) (hne : fi ≠ fj) (hhi : fhi ≠ fi) (hhj : fhj ≠ fj)
    (hhne : fhi ≠ fhj) (hcr : quatCrossRatio fi fj fhj fhi = ((ν / μij : ℝ) : ℍ)) :
    fhi - fhj = ν • ((fhi - fi) * ((μij⁻¹ : ℝ) • (fi - fj)⁻¹) * (fhj - fj)) := by
  have hr0 : ((ν / μij : ℝ) : ℍ) ≠ 0 := mt Quaternion.coe_inj.mp (div_ne_zero hν hμ)
  have hrev := quatCrossRatio_reverse_of_central (fun z ↦ Quaternion.coe_commutes _ z) hr0
    hne hhj.symm hhne.symm hhi hcr
  have h := darboux_edge_diff_fwd hne.symm hhj hhi hrev
  rw [← neg_sub fhi fhj, ← neg_sub fi fj, inv_neg, smul_neg, mul_neg, neg_mul, smul_neg,
    neg_inj] at h
  exact h

/-- Any Darboux transform (with `ν ≠ 0`) of a discrete isothermic surface in `ℍ` is again discrete
isothermic with the identical cross-ratio factorising functions `(μh, μv)` (,
lines 556–563 of `CLO_discTori.tex`). -/
theorem isDarbouxTransform_isDiscreteIsothermic {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (hd : IsDarbouxTransform f fhat μh μv ν) (hν : ν ≠ 0) :
    IsDiscreteIsothermic fhat μh μv := by
  refine ⟨hf.muH_ne_zero, hf.muV_ne_zero, hd.hat_horiz_ne, hd.hat_vert_ne, fun m n ↦ ?_⟩
  set v1 := fhat (m, n) - f (m, n); set v2 := fhat (m + 1, n) - f (m + 1, n)
  set v3 := fhat (m + 1, n + 1) - f (m + 1, n + 1); set v4 := fhat (m, n + 1) - f (m, n + 1)
  have hv1 : v1 ≠ 0 := sub_ne_zero.mpr (hd.ne_self m n).symm
  have hv2 : v2 ≠ 0 := sub_ne_zero.mpr (hd.ne_self (m + 1) n).symm
  have hv3 : v3 ≠ 0 := sub_ne_zero.mpr (hd.ne_self (m + 1) (n + 1)).symm
  have hv4 : v4 ≠ 0 := sub_ne_zero.mpr (hd.ne_self m (n + 1)).symm
  have he12 : fhat (m, n) - fhat (m + 1, n) = ν • (v1 * dualFormH f μh m n * v2) :=
    darboux_edge_diff_rev (hf.muH_ne_zero m) hν (hf.horiz_ne m n) (hd.ne_self m n).symm
      (hd.ne_self (m + 1) n).symm (hd.hat_horiz_ne m n) (hd.horiz_crossRatio m n)
  have he23 : fhat (m + 1, n) - fhat (m + 1, n + 1) = ν • (v3 * dualFormV f μv (m + 1) n * v2) :=
    darboux_edge_diff_fwd (hf.vert_ne (m + 1) n) (hd.ne_self (m + 1) n).symm
      (hd.ne_self (m + 1) (n + 1)).symm (hd.vert_crossRatio (m + 1) n)
  have he34 : fhat (m + 1, n + 1) - fhat (m, n + 1) =
      ν • (v3 * (-dualFormH f μh m (n + 1)) * v4) := by
    have h := darboux_edge_diff_fwd (hf.horiz_ne m (n + 1)) (hd.ne_self m (n + 1)).symm
      (hd.ne_self (m + 1) (n + 1)).symm (hd.horiz_crossRatio m (n + 1))
    rw [← neg_sub (fhat (m, n + 1)), h, dualFormH_def]; simp only [mul_neg, neg_mul, smul_neg]; rfl
  have he41 : fhat (m, n + 1) - fhat (m, n) = ν • (v1 * (-dualFormV f μv m n) * v4) := by
    have h := darboux_edge_diff_rev (hf.muV_ne_zero n) hν (hf.vert_ne m n) (hd.ne_self m n).symm
      (hd.ne_self m (n + 1)).symm (hd.hat_vert_ne m n) (hd.vert_crossRatio m n)
    rw [← neg_sub (fhat (m, n)), h, dualFormV_def]; simp only [mul_neg, neg_mul, smul_neg]; rfl
  have hsi : ∀ (r : ℝ) (q : ℍ), (r • q)⁻¹ = r⁻¹ • q⁻¹ := fun r q ↦ by
    rw [← Quaternion.coe_mul_eq_smul, mul_inv_rev, ← Quaternion.coe_inv, ← Quaternion.coe_commutes,
      Quaternion.coe_mul_eq_smul]
  rw [quatCrossRatio_def, he12, he23, he34, he41]
  simp only [hsi, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_rev, mul_assoc,
    mul_inv_cancel_left₀ hv2, inv_mul_cancel_left₀ hv3, mul_inv_cancel_left₀ hv4]
  rw [show ν⁻¹ * (ν * (ν⁻¹ * ν)) = 1 by field_simp [hν], one_smul]
  have hq := (quat_isothermic_quad_identities hf m n).2.2.2
  rw [show v1 * (dualFormH f μh m n * ((dualFormV f μv (m + 1) n)⁻¹ *
      (-dualFormH f μh m (n + 1) * ((-dualFormV f μv m n)⁻¹ * v1⁻¹)))) =
      v1 * (dualFormH f μh m n * (dualFormV f μv (m + 1) n)⁻¹ *
      (-dualFormH f μh m (n + 1)) * (-dualFormV f μv m n)⁻¹) * v1⁻¹ by simp only [mul_assoc],
    hq, ← Quaternion.coe_commutes, mul_assoc, mul_inv_cancel₀ hv1, mul_one]

/-- Single-edge equivalence between `r(ν)^P`-parallel transport and the Darboux cross-ratio
condition. -/
theorem edgeMatR_actHP1_eq_iff_crossRatio {fi fj fhati fhatj : ℍ} {μij ν : ℝ}
    (hne : fi ≠ fj) (hμ : μij ≠ 0) (hν : ν ≠ 0) (hνμ : ν ≠ μij)
    (hi : fhati ≠ fi) (hj : fhatj ≠ fj) :
    actHP1 (edgeMatR fi fj μij ν) (edgeMatR_mulVec_ne_zero hne hμ hνμ) (toHP1 fhati) =
        toHP1 fhatj ↔
      fhati ≠ fhatj ∧ quatCrossRatio fi fj fhatj fhati = ((ν / μij : ℝ) : ℍ) := by
  set s : ℍ := ((ν / μij : ℝ) : ℍ) * (fi - fj)⁻¹ * (fhati - fi)
  have hs0 : s ≠ 0 := mul_ne_zero
    (mul_ne_zero (mt Quaternion.coe_inj.mp (div_ne_zero hν hμ))
      (inv_ne_zero (sub_ne_zero.mpr hne)))
    (sub_ne_zero.mpr hi)
  have hvec0 : Matrix.mulVec (edgeMatR fi fj μij ν) ![fhati, 1] 0 = fhati + fj * s := by
    rw [edgeMatR_eq_one_add_smul_retractionMat]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      retractionMat_00, retractionMat_01, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, zero_add]
    simp only [s, div_eq_mul_inv, Quaternion.coe_mul_eq_smul, smul_neg, mul_smul_comm,
      smul_mul_assoc, smul_smul, mul_sub, add_mul, one_mul, mul_assoc]
    abel
  have hvec1 : Matrix.mulVec (edgeMatR fi fj μij ν) ![fhati, 1] 1 = 1 + s := by
    rw [edgeMatR_eq_one_add_smul_retractionMat]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true,
      retractionMat_10, retractionMat_11, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, zero_add]
    simp only [s, div_eq_mul_inv, Quaternion.coe_mul_eq_smul, smul_neg, smul_mul_assoc,
      smul_smul, mul_sub]
    abel
  have hcr_form : quatCrossRatio fi fj fhatj fhati =
      (fi - fj) * (fhatj - fj)⁻¹ * (fhati - fhatj) * (fhati - fi)⁻¹ := by
    rw [quatCrossRatio_def, ← neg_sub fhatj fj, ← neg_sub fhati fhatj]
    simp only [inv_neg, mul_neg, neg_mul, neg_neg]
  have hto : toHP1 fhatj = hp1FromVec ![fhatj, 1] (fun h ↦ one_ne_zero (congrFun h 1)) := by
    simpa [inv_one, mul_one] using
      (hp1FromVec_eq_toHP1_of_ne_zero (v := ![fhatj, 1]) one_ne_zero).symm
  rw [actHP1_toHP1, hto, hp1FromVec_eq_iff]
  constructor
  · rintro ⟨c, _, hci⟩
    have hc1 : c = 1 + s := by simpa [hvec1] using hci 1
    have h0 : fhatj * (1 + s) = fhati + fj * s := by simpa [hvec0, hc1] using hci 0
    have hrel : (fhatj - fj) * s = fhati - fhatj := by
      rw [mul_add, mul_one] at h0
      have : (fhatj - fj) * s = (fhatj + fhatj * s) - (fhatj + fj * s) := by rw [sub_mul]; abel
      rw [this, h0]; abel
    have hne_hat : fhati ≠ fhatj := fun heq ↦
      mul_ne_zero (sub_ne_zero.mpr hj) hs0 (by rw [hrel, heq, sub_self])
    refine ⟨hne_hat, ?_⟩
    rw [hcr_form, ← hrel]
    calc
      (fi - fj) * (fhatj - fj)⁻¹ * ((fhatj - fj) * s) * (fhati - fi)⁻¹
        = (fi - fj) * ((fhatj - fj)⁻¹ * (fhatj - fj)) * s * (fhati - fi)⁻¹ := by
            simp only [mul_assoc]
      _ = ((ν / μij : ℝ) : ℍ) * ((fi - fj) * (fi - fj)⁻¹) *
            ((fhati - fi) * (fhati - fi)⁻¹) := by
            rw [inv_mul_cancel₀ (sub_ne_zero.mpr hj), mul_one]
            simp only [s, ← mul_assoc (fi - fj), ← Quaternion.coe_commutes]
            simp only [mul_assoc]
      _ = ((ν / μij : ℝ) : ℍ) := by
            rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), mul_inv_cancel₀ (sub_ne_zero.mpr hi),
              mul_one, mul_one]
  · rintro ⟨_, hcr⟩
    rw [hcr_form] at hcr
    have hrel : (fhatj - fj) * s = fhati - fhatj := by
      have hmul := congrArg (fun u ↦ (fhatj - fj) * (fi - fj)⁻¹ * u * (fhati - fi)) hcr
      have hl : (fhatj - fj) * (fi - fj)⁻¹ *
          ((fi - fj) * (fhatj - fj)⁻¹ * (fhati - fhatj) * (fhati - fi)⁻¹) * (fhati - fi) =
          fhati - fhatj := by
        simp only [mul_assoc, inv_mul_cancel_left₀ (sub_ne_zero.mpr hne),
          mul_inv_cancel_left₀ (sub_ne_zero.mpr hj), inv_mul_cancel₀ (sub_ne_zero.mpr hi), mul_one]
      have hr : (fhatj - fj) * (fi - fj)⁻¹ * ((ν / μij : ℝ) : ℍ) * (fhati - fi) =
          (fhatj - fj) * s := by
        simp only [s, mul_assoc]; congr 1
        rw [← mul_assoc (fi - fj)⁻¹, ← Quaternion.coe_commutes, mul_assoc]
      exact hr.symm.trans (hmul.symm.trans hl)
    have h0 : fhatj * (1 + s) = fhati + fj * s := by
      have : fhatj * (1 + s) = fhatj + (fhatj - fj) * s + fj * s := by
        rw [mul_add, mul_one, sub_mul]; abel
      rw [this, hrel]; abel
    have h1s : 1 + s ≠ 0 := by
      intro hzero
      have hs_neg : s = -1 := eq_neg_of_add_eq_zero_right hzero
      have hfj : fhati = fj := by
        rw [hzero, mul_zero, hs_neg, mul_neg, mul_one] at h0
        exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h0.symm)
      have hs_val : s = -((ν / μij : ℝ) : ℍ) := by
        simp only [s, hfj, ← neg_sub fi fj, mul_neg, mul_assoc,
          inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_one]
      have hratR : ν / μij = 1 :=
        Quaternion.coe_inj.mp (by simpa using neg_inj.mp (hs_val.symm.trans hs_neg))
      exact hνμ ((div_eq_one_iff_eq hμ).mp hratR)
    refine ⟨1 + s, h1s, fun i ↦ ?_⟩
    fin_cases i
    · simpa [hvec0] using h0
    · simp [hvec1]

/-- Characterization of Darboux transforms as `r(ν)^P`-parallel sections of `HP¹`. -/
theorem isDarbouxTransform_iff_isParallelSurfaceSection {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    {ν : ℝ} (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n)
    (hfh : ∀ m n, f (m, n) ≠ f (m + 1, n)) (hfv : ∀ m n, f (m, n) ≠ f (m, n + 1))
    (hdiff : ∀ m n, f (m, n) ≠ fhat (m, n)) :
    IsDarbouxTransform f fhat μh μv ν ↔
      IsParallelSurfaceSection
        (surfConnRP f μh μv ν hμh hμv hνh hνv hfh hfv) (fun v ↦ toHP1 (fhat v)) := by
  rw [isDarbouxTransform_iff, isParallelSurfaceSection_iff]
  constructor
  · rintro ⟨_, hhat_h, hhat_v, hcr_h, hcr_v⟩ m n
    refine ⟨?_, ?_⟩
    · rw [surfConnRP_horiz]
      exact (edgeMatR_actHP1_eq_iff_crossRatio (hfh m n) (hμh m) hν (hνh m)
        (hdiff m n).symm (hdiff (m + 1) n).symm).2 ⟨hhat_h m n, hcr_h m n⟩
    · rw [surfConnRP_vert]
      exact (edgeMatR_actHP1_eq_iff_crossRatio (hfv m n) (hμv n) hν (hνv n)
        (hdiff m n).symm (hdiff m (n + 1)).symm).2 ⟨hhat_v m n, hcr_v m n⟩
  · intro hpar
    have hh := fun m n ↦ (edgeMatR_actHP1_eq_iff_crossRatio (hfh m n) (hμh m) hν (hνh m)
      (hdiff m n).symm (hdiff (m + 1) n).symm).1 (by rw [← surfConnRP_horiz]; exact (hpar m n).1)
    have hv := fun m n ↦ (edgeMatR_actHP1_eq_iff_crossRatio (hfv m n) (hμv n) hν (hνv n)
      (hdiff m n).symm (hdiff m (n + 1)).symm).1 (by rw [← surfConnRP_vert]; exact (hpar m n).2)
    exact ⟨hdiff, fun m n ↦ (hh m n).1, fun m n ↦ (hv m n).1,
      fun m n ↦ (hh m n).2, fun m n ↦ (hv m n).2⟩

private theorem quat_normSq_add (x y : ℍ) :
    (x + y).normSq = x.normSq + y.normSq + 2 * (x * star y).re := by
  simp [Quaternion.normSq_def']
  ring

/-- Single-edge `S³`-preservation lemma: if `a, b, d ∈ S³` with `a ≠ b`, `b ≠ c`, `d ≠ a` and
real cross-ratio `quatCrossRatio a b c d = r ≠ 1`, then `c ∈ S³`. -/
theorem mem_sphere_of_quatCrossRatio_real {a b c d : ℍ} {r : ℝ}
    (ha : a ∈ sphere (0 : ℍ) 1) (hb : b ∈ sphere (0 : ℍ) 1) (hd : d ∈ sphere (0 : ℍ) 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hda : d ≠ a) (hr1 : r ≠ 1)
    (hcr : quatCrossRatio a b c d = (r : ℍ)) :
    c ∈ sphere (0 : ℍ) 1 := by
  have ha1 : a.normSq = 1 := normSq_eq_one_iff_mem_sphere.mpr ha
  have hb1 : b.normSq = 1 := normSq_eq_one_iff_mem_sphere.mpr hb
  have hd1 : d.normSq = 1 := normSq_eq_one_iff_mem_sphere.mpr hd
  set u : ℍ := (a - b)⁻¹ * (d - a)
  set w : ℍ := (r : ℍ) * u
  have hcw : c * (1 + w) = d + b * w := by
    have hstep : (b - c)⁻¹ * (c - d) = w := by
      have hmul := congrArg (fun x ↦ (a - b)⁻¹ * x * (d - a)) hcr
      simp only [quatCrossRatio_def, mul_assoc, inv_mul_cancel_left₀ (sub_ne_zero.mpr hab),
        inv_mul_cancel₀ (sub_ne_zero.mpr hda), mul_one] at hmul
      rw [hmul, ← mul_assoc, ← Quaternion.coe_commutes, mul_assoc]
    have hmul2 : c - d = (b - c) * w := by
      have h := congrArg ((b - c) * ·) hstep
      rwa [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hbc), one_mul] at h
    rw [show c * (1 + w) = d + (c - d) + c * w by rw [mul_add, mul_one]; abel, hmul2, sub_mul]
    abel
  have hdu : d + b * u = a * (1 + u) := by
    have hdiff : a * (1 + u) - (d + b * u) = 0 := by
      have h1 : a * (1 + u) - (d + b * u) = (a - d) + (a - b) * u := by
        rw [mul_add, mul_one, sub_mul]; abel
      rw [h1, show (a - b) * u = d - a from mul_inv_cancel_left₀ (sub_ne_zero.mpr hab) (d - a)]
      abel
    exact (sub_eq_zero.mp hdiff).symm
  have hre_u : (d * star (b * u)).re = (star u).re := by
    have hns := congrArg Quaternion.normSq hdu
    rw [map_mul, quat_normSq_add, quat_normSq_add, map_mul, ha1, hb1, hd1, map_one,
      one_mul, one_mul, one_mul] at hns
    linarith
  have hre_w : (d * star (b * w)).re = (star w).re := by
    have hbw : star (b * w) = r • star (b * u) := by
      have h1 : b * w = (r : ℍ) * (b * u) := by
        simp only [w, ← mul_assoc, ← Quaternion.coe_commutes r b]
      rw [h1, star_mul, Quaternion.star_coe, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
    have hw_star : star w = r • star u := by
      rw [show w = (r : ℍ) * u from rfl, star_mul, Quaternion.star_coe,
        ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
    rw [hbw, hw_star, mul_smul_comm]
    simp only [QuaternionAlgebra.re_smul, smul_eq_mul, hre_u]
  have hns_w : (d + b * w).normSq = (1 + w).normSq := by
    rw [quat_normSq_add, quat_normSq_add, map_mul, hb1, hd1, one_mul, map_one, one_mul, hre_w]
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by
    have hw_neg : w = -1 := eq_neg_of_add_eq_zero_right h0
    have hdb : d = b := by
      rw [h0, mul_zero, hw_neg, mul_neg, mul_one] at hcw
      exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hcw.symm)
    have hu_neg : u = -1 := by
      simp only [u, hdb, ← neg_sub a b, mul_neg, inv_mul_cancel₀ (sub_ne_zero.mpr hab)]
    have hr_eq : -((r : ℍ)) = -1 := by
      rw [← hw_neg, show w = (r : ℍ) * (-1) from by rw [← hu_neg], mul_neg, mul_one]
    exact hr1 (Quaternion.coe_inj.mp (by simpa using neg_inj.mp hr_eq))
  have hc_ns : c.normSq * (1 + w).normSq = 1 * (1 + w).normSq := by
    rw [← map_mul, hcw, hns_w, one_mul]
  exact normSq_eq_one_iff_mem_sphere.mp
    (mul_right_cancel₀ (mt Quaternion.normSq_eq_zero.mp h1w) hc_ns)

private theorem int_prop_iff_of_step {P : ℤ → Prop} (hstep : ∀ k, P k ↔ P (k + 1)) (k : ℤ) :
    P k ↔ P 0 := by
  induction k using Int.induction_on with
  | zero => exact Iff.rfl
  | succ i ih => exact (hstep i).symm.trans ih
  | pred i ih =>
    have h := hstep (-↑i - 1); rw [show (-↑i - 1 : ℤ) + 1 = -↑i by omega] at h; exact h.trans ih

/-- `S³`-preservation for Darboux transforms: if `f` is a discrete isothermic surface in `S³` and
`fhat` is a Darboux transform of `f` with nonzero spectral parameter `ν` avoiding all edge labels,
then `fhat` takes values in `S³` everywhere if and only if it takes a value in `S³` at some vertex
`(m₀, n₀)`. -/
theorem isDarbouxTransform_sphere_iff {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hfS : ∀ m n, f (m, n) ∈ sphere (0 : ℍ) 1)
    (hf : IsDiscreteIsothermic f μh μv) (hd : IsDarbouxTransform f fhat μh μv ν)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n) :
    (∀ m n, fhat (m, n) ∈ sphere (0 : ℍ) 1) ↔
      ∃ m₀ n₀, fhat (m₀, n₀) ∈ sphere (0 : ℍ) 1 := by
  refine ⟨fun h ↦ ⟨0, 0, h 0 0⟩, fun ⟨m₀, n₀, h0⟩ ↦ ?_⟩
  have hstep : ∀ {a b c d : ℍ} {μ : ℝ}, a ∈ sphere (0 : ℍ) 1 → b ∈ sphere (0 : ℍ) 1 →
      a ≠ b → b ≠ c → c ≠ d → d ≠ a → μ ≠ 0 → ν ≠ μ →
      quatCrossRatio a b c d = ((ν / μ : ℝ) : ℍ) →
      (d ∈ sphere (0 : ℍ) 1 ↔ c ∈ sphere (0 : ℍ) 1) := by
    intro a b c d μ ha hb hab hbc hcd hda hμ hνμ hcr
    have hr1 : ν / μ ≠ 1 := fun h ↦ hνμ ((div_eq_one_iff_eq hμ).mp h)
    have hr0 : ((ν / μ : ℝ) : ℍ) ≠ 0 := mt Quaternion.coe_inj.mp (div_ne_zero hν hμ)
    exact ⟨fun hdS ↦ mem_sphere_of_quatCrossRatio_real ha hb hdS hab hbc hda hr1 hcr,
      fun hcS ↦ mem_sphere_of_quatCrossRatio_real hb ha hcS hab.symm hda.symm hbc.symm hr1
        (quatCrossRatio_reverse_of_central (fun z ↦ Quaternion.coe_commutes _ z) hr0
          hab hbc hcd hda hcr)⟩
  have hstep_h : ∀ m n, fhat (m, n) ∈ sphere (0 : ℍ) 1 ↔ fhat (m + 1, n) ∈ sphere (0 : ℍ) 1 :=
    fun m n ↦ hstep (hfS m n) (hfS (m + 1) n) (hf.horiz_ne m n) (hd.ne_self (m + 1) n)
      (hd.hat_horiz_ne m n).symm (hd.ne_self m n).symm (hf.muH_ne_zero m) (hνh m)
      (hd.horiz_crossRatio m n)
  have hstep_v : ∀ m n, fhat (m, n) ∈ sphere (0 : ℍ) 1 ↔ fhat (m, n + 1) ∈ sphere (0 : ℍ) 1 :=
    fun m n ↦ hstep (hfS m n) (hfS m (n + 1)) (hf.vert_ne m n) (hd.ne_self m (n + 1))
      (hd.hat_vert_ne m n).symm (hd.ne_self m n).symm (hf.muV_ne_zero n) (hνv n)
      (hd.vert_crossRatio m n)
  have h00 : fhat (0, 0) ∈ sphere (0 : ℍ) 1 :=
    (int_prop_iff_of_step (fun i ↦ hstep_h i 0) m₀).mp
      ((int_prop_iff_of_step (fun j ↦ hstep_v m₀ j) n₀).mp h0)
  intro m n
  exact (int_prop_iff_of_step (fun j ↦ hstep_v m j) n).mpr
    ((int_prop_iff_of_step (fun i ↦ hstep_h i 0) m).mpr h00)

end DarbouxTransformations

end Papers.arxiv_2401_06570
