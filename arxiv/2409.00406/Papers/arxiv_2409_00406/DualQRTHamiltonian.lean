module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualQRTPlanar
public import Papers.arxiv_2409_00406.DualQRTForms
public import Papers.arxiv_2409_00406.DualQRTBrackets
public import Papers.arxiv_2409_00406.DualQRTPoisson
public import Papers.arxiv_2409_00406.ShadowsBasic
public import Papers.arxiv_2409_00406.ShadowsTableExample

import Papers.arxiv_2409_00406.ShadowsOperators
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Vector Fields, Gauge Shadows, Tangent Lines, and Orbit Plots

Formalization under standard Lean axioms of the remaining Section 6 results from Harrow and Hone,
*Casting more light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`):

* Remark 6.3 (`S5shadows.tex:1246–1279`): Hamiltonian vector fields `dualHamVec`, explicit
  component formulas at `ζ = 0` for `J^{(0)}` and `J^{(1)}`, `DualNumber ℂ` ODE packaging and
  identification with `-duzhinKontsevichFlow` at `α = β = 1`, Poisson-pencil and Fréchet
  Lie-bracket commutation, planar projection onto `planarPoissonBracket` and
  `qrtSymplecticMatrix2D`, and 4D degeneracy of `ω^{(0)}`.
* Scaling gauge vanishing (`S5shadows.tex:1284–1291`): invariance of `volterraSub` under
  `scaleParityShift` and vanishing of `dualShadowV` on arbitrary linear combinations of
  `shadowY1`, `shadowY2`, `shadowY3`.
* Tangent-line characterization (`\label{tgtv}`, `S5shadows.tex:1293–1302`): equivalence between
  `\eqref{tgtv}`, `J^{(1)} = 0`, and `fderiv ℂ (dualQRTInvariantJ0_2D α₀ β₀)`, satisfied globally
  along every unit Somos-5 orbit by `shadowY4Bar`.
* Figures 1 and 2 (`S5shadows.tex:1104–1110, 1199–1206, 1303–1310`): exact `J^{(0)} = 5` and
  `J^{(1)} ∈ {0, -1, -2}` evaluations at `(w₁, w₂) = (1, 1)` for `(v₁, v₂) ∈ {(-1, 1), (0, 1),
  (1, 1)}`, direct identification at `n = 1` along `baseSomos5Seq` with `shadowY4Bar`,
  `shadowY5Explicit`, and `2 • shadowY5Explicit - shadowY4Bar`, and conservation along iterates of
  `dualQRTMap4D`.

## Source correspondence

* `S5shadows.tex` `\label{orbit1}`, `\label{tgtv}`
  (`S5shadows.tex:1104–1110, 1199–1206, 1246–1310`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt Matrix
open scoped Matrix ContDiff Topology

/-! ### 1. Remark 6.3: Hamiltonian vector fields, dual ODE, commutation, and degeneracy -/

section HamiltonianVectorFields

private lemma hasFDerivAt_proj2 (i : Fin 2) (w : Fin 2 → ℂ) :
    HasFDerivAt (fun y : Fin 2 → ℂ ↦ y i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i) w :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).hasFDerivAt

private lemma hasFDerivAt_inv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {f' : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f f' x) (hx : f x ≠ 0) :
    HasFDerivAt (fun y ↦ (f y)⁻¹) (-(f x ^ 2)⁻¹ • f') x := by
  refine ((hasFDerivAt_inv' (𝕜 := ℂ) hx).comp x hf).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  ring

/-- Hamiltonian vector field `X_H^ζ(q) = P_ζ(q) ∇H(q)` associated with the Poisson bivector
pencil `dualPoissonMatrix ζ q` (`S5shadows.tex:1246–1268`). -/
noncomputable def dualHamVec (ζ : ℂ) (H : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) : Fin 4 → ℂ :=
  dualPoissonMatrix ζ q *ᵥ grad4D H q

theorem dualHamVec_def (ζ : ℂ) (H : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) :
    dualHamVec ζ H q = dualPoissonMatrix ζ q *ᵥ grad4D H q := by
  rfl

@[simp, grind =]
theorem dualHamVec_apply (ζ : ℂ) (H : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) (i : Fin 4) :
    dualHamVec ζ H q i = (dualPoissonMatrix ζ q *ᵥ grad4D H q) i := by
  rfl

/-- Component formula `dualHamVec ζ H q i = {q_i, H}_ζ(q)` (`S5shadows.tex:1247, 1256`). -/
theorem dualHamVec_apply_eq_dualPoissonBracket (ζ : ℂ) (H : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ)
    (i : Fin 4) :
    dualHamVec ζ H q i = dualPoissonBracket ζ (fun y ↦ y i) H q := by
  rw [dualPoissonBracket_apply, dualHamVec_apply]
  have hproj : HasFDerivAt (fun y : Fin 4 → ℂ ↦ y i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i) q :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i).hasFDerivAt
  have hp (k : Fin 4) :
      grad4D (fun y : Fin 4 → ℂ ↦ y i) q k = (Pi.single i (1 : ℂ) : Fin 4 → ℂ) k := by
    rw [grad4D_apply, TauCeti.partialDeriv_apply, hproj.fderiv, ContinuousLinearMap.proj_apply]
    simp [Pi.single_apply, eq_comm]
  simp only [dotProduct, hp, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- First commuting Hamiltonian vector field `{·, J^{(0)}}|_{ζ=0}` (`S5shadows.tex:1249–1253`). -/
theorem dualHamVec_zero_dualQRTInvariantJ0 (α₀ β₀ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    dualHamVec 0 (dualQRTInvariantJ0 α₀ β₀) q =
      ![0, 0,
        -q 0 * q 1 + (α₀ * q 0 + β₀) * (q 1)⁻¹,
        q 0 * q 1 - (α₀ * q 1 + β₀) * (q 0)⁻¹] := by
  rw [dualHamVec_def, grad4D_dualQRTInvariantJ0 α₀ β₀ hq₀ hq₁]
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dualPoissonMatrix_def]
  fin_cases i <;> simp <;> field_simp [hq₀, hq₁] <;> ring

/-- Second commuting Hamiltonian vector field `{·, J^{(1)}}|_{ζ=0}`
(`S5shadows.tex:1259–1267`). -/
theorem dualHamVec_zero_dualQRTInvariantJ1 (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    dualHamVec 0 (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q =
      ![-q 0 * q 1 + (α₀ * q 0 + β₀) * (q 1)⁻¹,
        q 0 * q 1 - (α₀ * q 1 + β₀) * (q 0)⁻¹,
        (-q 1 + α₀ * (q 1)⁻¹) * q 2 -
          (q 0 + α₀ * q 0 * (q 1)⁻¹ ^ 2 + β₀ * (q 1)⁻¹ ^ 2) * q 3 +
          (α₁ * q 0 + β₁) * (q 1)⁻¹,
        (q 1 + α₀ * q 1 * (q 0)⁻¹ ^ 2 + β₀ * (q 0)⁻¹ ^ 2) * q 2 +
          (q 0 - α₀ * (q 0)⁻¹) * q 3 -
          (α₁ * q 1 + β₁) * (q 0)⁻¹] := by
  rw [dualHamVec_def, grad4D_dualQRTInvariantJ1 α₀ β₀ α₁ β₁ hq₀ hq₁]
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dualPoissonMatrix_def]
  fin_cases i <;> simp <;> field_simp [hq₀, hq₁] <;> ring

private lemma dualNumber_ringInverse_of_fst_ne_zero {z : DualNumber ℂ} (hz : z.fst ≠ 0) :
    (Ring.inverse z).fst = (z.fst)⁻¹ ∧
      (Ring.inverse z).snd = -((z.fst)⁻¹ ^ 2 * z.snd) := by
  have hmul : z * (inl (z.fst)⁻¹ - inr ((z.fst)⁻¹ ^ 2 * z.snd)) = 1 := by
    ext
    · simp [mul_inv_cancel₀ hz]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_sub, TrivSqZeroExt.snd_one]
      field_simp [hz]
      ring
  let u : (DualNumber ℂ)ˣ :=
    ⟨z, inl (z.fst)⁻¹ - inr ((z.fst)⁻¹ ^ 2 * z.snd), hmul, by rw [mul_comm]; exact hmul⟩
  have hinv : Ring.inverse z = inl (z.fst)⁻¹ - inr ((z.fst)⁻¹ ^ 2 * z.snd) := Ring.inverse_unit u
  simp [hinv]

/-- Dual-number packaging of the second Hamiltonian vector field `dualHamVec 0 J^{(1)}`
(`S5shadows.tex:1271–1274`). -/
theorem dualHamVec_zero_dualQRTInvariantJ1_dualNumber (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    let W₁ : DualNumber ℂ := inl (q 0) + inr (q 2)
    let W₂ : DualNumber ℂ := inl (q 1) + inr (q 3)
    let α : DualNumber ℂ := inl α₀ + inr α₁
    let β : DualNumber ℂ := inl β₀ + inr β₁
    let V₁ := dualHamVec 0 (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q
    (inl (V₁ 0) + inr (V₁ 2), inl (V₁ 1) + inr (V₁ 3)) =
      (-W₁ * W₂ + (α * W₁ + β) * Ring.inverse W₂,
        W₁ * W₂ - (α * W₂ + β) * Ring.inverse W₁) := by
  intro W₁ W₂ α β V₁
  obtain ⟨hi1_fst, hi1_snd⟩ := dualNumber_ringInverse_of_fst_ne_zero (z := W₁) (by simpa [W₁])
  obtain ⟨hi2_fst, hi2_snd⟩ := dualNumber_ringInverse_of_fst_ne_zero (z := W₂) (by simpa [W₂])
  have hV := dualHamVec_zero_dualQRTInvariantJ1 α₀ β₀ α₁ β₁ hq₀ hq₁
  have h0 : V₁ 0 = -q 0 * q 1 + (α₀ * q 0 + β₀) * (q 1)⁻¹ := by simp [V₁, hV]
  have h1 : V₁ 1 = q 0 * q 1 - (α₀ * q 1 + β₀) * (q 0)⁻¹ := by simp [V₁, hV]
  have h2 : V₁ 2 = (-q 1 + α₀ * (q 1)⁻¹) * q 2 -
      (q 0 + α₀ * q 0 * (q 1)⁻¹ ^ 2 + β₀ * (q 1)⁻¹ ^ 2) * q 3 +
      (α₁ * q 0 + β₁) * (q 1)⁻¹ := by simp [V₁, hV]
  have h3 : V₁ 3 = (q 1 + α₀ * q 1 * (q 0)⁻¹ ^ 2 + β₀ * (q 0)⁻¹ ^ 2) * q 2 +
      (q 0 - α₀ * (q 0)⁻¹) * q 3 - (α₁ * q 1 + β₁) * (q 0)⁻¹ := by simp [V₁, hV]
  ext <;>
    simp only [h0, h1, h2, h3, W₁, W₂, α, β, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.snd_neg, DualNumber.snd_mul, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr] at hi1_fst hi1_snd hi2_fst hi2_snd ⊢
  · rw [hi2_fst]; ring
  · rw [hi2_fst, hi2_snd]; ring
  · rw [hi1_fst]; ring
  · rw [hi1_fst, hi1_snd]; ring

/-- At `α = β = 1` (`α₀ = β₀ = 1`, `α₁ = β₁ = 0`), the dual-number flow of `dualHamVec 0 J^{(1)}`
equals `-duzhinKontsevichFlow` (`S5shadows.tex:1275–1276`). -/
theorem dualHamVec_zero_dualQRTInvariantJ1_eq_neg_duzhinKontsevichFlow
    (W₁u W₂u : (DualNumber ℂ)ˣ) :
    let q : Fin 4 → ℂ :=
      ![(W₁u : DualNumber ℂ).fst, (W₂u : DualNumber ℂ).fst,
        (W₁u : DualNumber ℂ).snd, (W₂u : DualNumber ℂ).snd]
    let V₁ := dualHamVec 0 (dualQRTInvariantJ1 1 1 0 0) q
    (inl (V₁ 0) + inr (V₁ 2), inl (V₁ 1) + inr (V₁ 3)) =
      (-(duzhinKontsevichFlow W₁u W₂u).1, -(duzhinKontsevichFlow W₁u W₂u).2) := by
  intro q V₁
  have hq₀ : q 0 ≠ 0 :=
    isUnit_iff_ne_zero.mp (W₁u.isUnit.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
  have hq₁ : q 1 ≠ 0 :=
    isUnit_iff_ne_zero.mp (W₂u.isUnit.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
  have hd := dualHamVec_zero_dualQRTInvariantJ1_dualNumber 1 1 0 0 hq₀ hq₁
  dsimp only at hd
  have hW₁ : inl (q 0) + inr (q 2) = (W₁u : DualNumber ℂ) := by ext <;> simp [q]
  have hW₂ : inl (q 1) + inr (q 3) = (W₂u : DualNumber ℂ) := by ext <;> simp [q]
  have ha : (inl (1 : ℂ) + inr (0 : ℂ) : DualNumber ℂ) = 1 := by ext <;> simp
  rw [hW₁, hW₂, ha, Ring.inverse_unit W₁u, Ring.inverse_unit W₂u] at hd
  rw [hd, duzhinKontsevichFlow_fst, duzhinKontsevichFlow_snd]
  ext <;> ring_nf

private lemma grad4D_neg (f : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) :
    grad4D (fun y ↦ -f y) q = -grad4D f q := by
  ext j
  rw [grad4D_apply, TauCeti.partialDeriv_apply, Pi.neg_apply, grad4D_apply,
    TauCeti.partialDeriv_apply]
  exact congrArg (fun L : (Fin 4 → ℂ) →L[ℂ] ℂ ↦ L (Pi.single j 1)) (fderiv_neg)

/-- Poisson-bracket commutation `{J^{(0)}, {J^{(1)}, F}_ζ}_ζ = {J^{(1)}, {J^{(0)}, F}_ζ}_ζ` for
every `ζ : ℂ` and locally `C²` observable `F` (`S5shadows.tex:1246–1247`). -/
theorem dualPoissonBracket_comm_dualQRTInvariant (ζ α₀ β₀ α₁ β₁ : ℂ)
    {F : (Fin 4 → ℂ) → ℂ} {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hF : ContDiffAt ℂ 2 F q) :
    dualPoissonBracket ζ (dualQRTInvariantJ0 α₀ β₀)
        (dualPoissonBracket ζ (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) F) q =
      dualPoissonBracket ζ (dualQRTInvariantJ1 α₀ β₀ α₁ β₁)
        (dualPoissonBracket ζ (dualQRTInvariantJ0 α₀ β₀) F) q := by
  let J₀ := dualQRTInvariantJ0 α₀ β₀
  let J₁ := dualQRTInvariantJ1 α₀ β₀ α₁ β₁
  have hJ₀ : ContDiffAt ℂ 2 J₀ q := contDiffAt_dualQRTInvariantJ0 α₀ β₀ hq₀ hq₁
  have hJ₁ : ContDiffAt ℂ 2 J₁ q := contDiffAt_dualQRTInvariantJ1 α₀ β₀ α₁ β₁ hq₀ hq₁
  have hjac := dualPoissonBracket_jacobi ζ hJ₀ hJ₁ hF
  have hopen : IsOpen {y : Fin 4 → ℂ | y 0 ≠ 0 ∧ y 1 ≠ 0} :=
    (isOpen_ne.preimage (continuous_apply 0)).inter (isOpen_ne.preimage (continuous_apply 1))
  have hev : dualPoissonBracket ζ J₀ J₁ =ᶠ[𝓝 q] 0 := by
    filter_upwards [hopen.mem_nhds ⟨hq₀, hq₁⟩] with y ⟨hy₀, hy₁⟩
    exact dualPoissonBracket_dualQRTInvariant ζ α₀ β₀ α₁ β₁ hy₀ hy₁
  have hgrad0 : grad4D (dualPoissonBracket ζ J₀ J₁) q = 0 := by
    ext j
    rw [grad4D_apply, TauCeti.partialDeriv_apply, hev.fderiv_eq, fderiv_zero]
    simp
  have hterm3 : dualPoissonBracket ζ F (dualPoissonBracket ζ J₀ J₁) q = 0 := by
    rw [dualPoissonBracket_apply, hgrad0, Matrix.mulVec_zero, dotProduct_zero]
  have hskew : (fun y ↦ dualPoissonBracket ζ F J₀ y) =
      (fun y ↦ -dualPoissonBracket ζ J₀ F y) := by
    ext y; exact dualPoissonBracket_skew ζ F J₀ y
  have hterm2 : dualPoissonBracket ζ J₁ (dualPoissonBracket ζ F J₀) q =
      -dualPoissonBracket ζ J₁ (dualPoissonBracket ζ J₀ F) q := by
    change dualPoissonBracket ζ J₁ (fun y ↦ dualPoissonBracket ζ F J₀ y) q = _
    rw [hskew, dualPoissonBracket_apply, dualPoissonBracket_apply, grad4D_neg,
      Matrix.mulVec_neg, dotProduct_neg]
  rw [hterm3, hterm2, add_zero] at hjac
  exact sub_eq_zero.mp hjac

private lemma differentiableAt_dualPoissonMatrix_mulVec (ζ : ℂ) {g : (Fin 4 → ℂ) → (Fin 4 → ℂ)}
    {q : Fin 4 → ℂ} (hg : ∀ j : Fin 4, DifferentiableAt ℂ (fun y ↦ g y j) q) :
    DifferentiableAt ℂ (fun y ↦ dualPoissonMatrix ζ y *ᵥ g y) q := by
  have hp (k : Fin 4) : DifferentiableAt ℂ (fun y : Fin 4 → ℂ ↦ y k) q :=
    differentiableAt_apply k q
  have hP01 : DifferentiableAt ℂ (fun y : Fin 4 → ℂ ↦ y 0 * y 1) q := (hp 0).mul (hp 1)
  have hR : DifferentiableAt ℂ
      (fun y : Fin 4 → ℂ ↦ y 0 * y 1 * ζ - y 0 * y 3 - y 1 * y 2) q :=
    ((hP01.mul (differentiableAt_const ζ)).sub ((hp 0).mul (hp 3))).sub
      ((hp 1).mul (hp 2))
  rw [differentiableAt_pi]
  intro i
  match i with
  | 0 =>
    have h0 : (fun y ↦ (dualPoissonMatrix ζ y *ᵥ g y) 0) =
        fun y ↦ -(y 0 * y 1) * g y 3 := by
      ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dualPoissonMatrix_def]
    rw [h0]; exact hP01.neg.mul (hg 3)
  | 1 =>
    have h1 : (fun y ↦ (dualPoissonMatrix ζ y *ᵥ g y) 1) =
        fun y ↦ (y 0 * y 1) * g y 2 := by
      ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dualPoissonMatrix_def]
    rw [h1]; exact hP01.mul (hg 2)
  | 2 =>
    have h2 : (fun y ↦ (dualPoissonMatrix ζ y *ᵥ g y) 2) =
        fun y ↦ -(y 0 * y 1) * g y 1 + (y 0 * y 1 * ζ - y 0 * y 3 - y 1 * y 2) * g y 3 := by
      ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dualPoissonMatrix_def]
    rw [h2]; exact (hP01.neg.mul (hg 1)).add (hR.mul (hg 3))
  | 3 =>
    have h3 : (fun y ↦ (dualPoissonMatrix ζ y *ᵥ g y) 3) =
        fun y ↦ (y 0 * y 1) * g y 0 - (y 0 * y 1 * ζ - y 0 * y 3 - y 1 * y 2) * g y 2 := by
      ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dualPoissonMatrix_def]; ring
    rw [h3]; exact (hP01.mul (hg 0)).sub (hR.mul (hg 2))

private lemma differentiableAt_grad4D_of_contDiffAt2 {H : (Fin 4 → ℂ) → ℂ} {q : Fin 4 → ℂ}
    (hH : ContDiffAt ℂ 2 H q) (j : Fin 4) :
    DifferentiableAt ℂ (fun y ↦ grad4D H y j) q := by
  have hf1 : DifferentiableAt ℂ (fderiv ℂ H) q :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let L : ((Fin 4 → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))
  have heq : (fun y ↦ grad4D H y j) = L ∘ fderiv ℂ H := by
    ext y; rw [grad4D_apply, TauCeti.partialDeriv_apply]; rfl
  rw [heq]
  exact (L.differentiableAt).comp q hf1

private lemma dualPoissonBracket_nested_coord (ζ : ℂ) (H G : (Fin 4 → ℂ) → ℂ) {q : Fin 4 → ℂ}
    (hG : DifferentiableAt ℂ (dualHamVec ζ G) q) (i : Fin 4) :
    dualPoissonBracket ζ H (dualPoissonBracket ζ G (fun y ↦ y i)) q =
      fderiv ℂ (dualHamVec ζ G) q (dualHamVec ζ H q) i := by
  have hinner : dualPoissonBracket ζ G (fun y ↦ y i) = fun y ↦ -(dualHamVec ζ G y i) := by
    ext y
    rw [dualPoissonBracket_skew, dualHamVec_apply_eq_dualPoissonBracket]
  have hcomp : HasFDerivAt (fun y ↦ dualHamVec ζ G y i)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i).comp
        (fderiv ℂ (dualHamVec ζ G) q)) q :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i).hasFDerivAt.comp q
      hG.hasFDerivAt
  calc dualPoissonBracket ζ H (dualPoissonBracket ζ G (fun y ↦ y i)) q
      = dualPoissonBracket ζ H (fun y ↦ -(dualHamVec ζ G y i)) q := by rw [hinner]
    _ = dotProduct (grad4D H q)
          (dualPoissonMatrix ζ q *ᵥ (-grad4D (fun y ↦ dualHamVec ζ G y i) q)) := by
        rw [dualPoissonBracket_apply, grad4D_neg]
    _ = -dualPoissonBracket ζ H (fun y ↦ dualHamVec ζ G y i) q := by
        rw [Matrix.mulVec_neg, dotProduct_neg, ← dualPoissonBracket_apply]
    _ = dualPoissonBracket ζ (fun y ↦ dualHamVec ζ G y i) H q := by
        rw [dualPoissonBracket_skew, neg_neg]
    _ = fderiv ℂ (fun y ↦ dualHamVec ζ G y i) q (dualHamVec ζ H q) := by
        rw [dualPoissonBracket_apply, ← dualHamVec_def, fderiv_eq_dotProduct_grad4D]
    _ = fderiv ℂ (dualHamVec ζ G) q (dualHamVec ζ H q) i := by
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- General Poisson-pencil Lie-bracket commutation `[X_{J0}^ζ, X_{J1}^ζ](q) = 0` for every
`ζ : ℂ` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}` (`S5shadows.tex:1246–1247`). -/
theorem lieBracket_dualHamVec_dualQRTInvariant_pencil (ζ α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    fderiv ℂ (dualHamVec ζ (dualQRTInvariantJ1 α₀ β₀ α₁ β₁)) q
        (dualHamVec ζ (dualQRTInvariantJ0 α₀ β₀) q) -
      fderiv ℂ (dualHamVec ζ (dualQRTInvariantJ0 α₀ β₀)) q
        (dualHamVec ζ (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q) = 0 := by
  let J₀ := dualQRTInvariantJ0 α₀ β₀
  let J₁ := dualQRTInvariantJ1 α₀ β₀ α₁ β₁
  have hJ₀ := contDiffAt_dualQRTInvariantJ0 α₀ β₀ hq₀ hq₁ (r := 2)
  have hJ₁ := contDiffAt_dualQRTInvariantJ1 α₀ β₀ α₁ β₁ hq₀ hq₁ (r := 2)
  have hd0 : DifferentiableAt ℂ (dualHamVec ζ J₀) q :=
    differentiableAt_dualPoissonMatrix_mulVec ζ (differentiableAt_grad4D_of_contDiffAt2 hJ₀)
  have hd1 : DifferentiableAt ℂ (dualHamVec ζ J₁) q :=
    differentiableAt_dualPoissonMatrix_mulVec ζ (differentiableAt_grad4D_of_contDiffAt2 hJ₁)
  ext i
  rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
    ← dualPoissonBracket_nested_coord ζ J₀ J₁ hd1 i,
    ← dualPoissonBracket_nested_coord ζ J₁ J₀ hd0 i]
  have hFi : ContDiffAt ℂ 2 (fun y : Fin 4 → ℂ ↦ y i) q :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i).contDiff.contDiffAt
  exact dualPoissonBracket_comm_dualQRTInvariant ζ α₀ β₀ α₁ β₁ hq₀ hq₁ hFi

/-- Explicit Fréchet Lie bracket vanishing `[X_{J0}^0, X_{J1}^0](q) = 0` at `ζ = 0` on
`{q | q 0 ≠ 0 ∧ q 1 ≠ 0}` (`S5shadows.tex:1246–1247`). -/
theorem lieBracket_dualHamVec_dualQRTInvariant (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    fderiv ℂ (dualHamVec 0 (dualQRTInvariantJ1 α₀ β₀ α₁ β₁)) q
        (dualHamVec 0 (dualQRTInvariantJ0 α₀ β₀) q) -
      fderiv ℂ (dualHamVec 0 (dualQRTInvariantJ0 α₀ β₀)) q
        (dualHamVec 0 (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q) = 0 :=
  lieBracket_dualHamVec_dualQRTInvariant_pencil 0 α₀ β₀ α₁ β₁ hq₀ hq₁

/-- Planar biquadratic first integral `J^{(0)}` in 2D coordinates `(w₁, w₂)`. -/
noncomputable def dualQRTInvariantJ0_2D (α₀ β₀ : ℂ) (w : Fin 2 → ℂ) : ℂ :=
  w 0 + w 1 + α₀ * ((w 0)⁻¹ + (w 1)⁻¹) + β₀ * (w 0 * w 1)⁻¹

theorem dualQRTInvariantJ0_2D_def (α₀ β₀ : ℂ) (w : Fin 2 → ℂ) :
    dualQRTInvariantJ0_2D α₀ β₀ w =
      w 0 + w 1 + α₀ * ((w 0)⁻¹ + (w 1)⁻¹) + β₀ * (w 0 * w 1)⁻¹ := by
  rfl

@[simp, grind =]
theorem dualQRTInvariantJ0_2D_apply (α₀ β₀ : ℂ) (w : Fin 2 → ℂ) :
    dualQRTInvariantJ0_2D α₀ β₀ w =
      w 0 + w 1 + α₀ * ((w 0)⁻¹ + (w 1)⁻¹) + β₀ * (w 0 * w 1)⁻¹ := by
  rfl

private lemma hasFDerivAt_dualQRTInvariantJ0_2D (α₀ β₀ : ℂ) {w : Fin 2 → ℂ}
    (hw₀ : w 0 ≠ 0) (hw₁ : w 1 ≠ 0) :
    HasFDerivAt (dualQRTInvariantJ0_2D α₀ β₀)
      ((1 - α₀ / w 0 ^ 2 - β₀ / (w 0 ^ 2 * w 1)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
        (1 - α₀ / w 1 ^ 2 - β₀ / (w 0 * w 1 ^ 2)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) w := by
  have hp0 := hasFDerivAt_proj2 0 w
  have hp1 := hasFDerivAt_proj2 1 w
  have hi0 := hasFDerivAt_inv_comp hp0 hw₀
  have hi1 := hasFDerivAt_inv_comp hp1 hw₁
  have hip := hasFDerivAt_inv_comp (hp0.mul hp1) (mul_ne_zero hw₀ hw₁)
  have hd : HasFDerivAt (dualQRTInvariantJ0_2D α₀ β₀) _ w :=
    (((hp0.add hp1).add ((hi0.add hi1).const_mul α₀)).add (hip.const_mul β₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [dualQRTInvariantJ0_2D_apply])
  refine hd.congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hw₀, hw₁]
  ring

/-- Planar log-canonical Poisson bracket `{f, g} = w₁ w₂ (∂₁ f ∂₂ g - ∂₂ f ∂₁ g)` on
`Fin 2 → ℂ` (`S5shadows.tex:1277`). -/
noncomputable def planarPoissonBracket (f g : (Fin 2 → ℂ) → ℂ) (w : Fin 2 → ℂ) : ℂ :=
  (w 0 * w 1) *
    (TauCeti.partialDeriv 0 f w * TauCeti.partialDeriv 1 g w -
      TauCeti.partialDeriv 1 f w * TauCeti.partialDeriv 0 g w)

theorem planarPoissonBracket_def (f g : (Fin 2 → ℂ) → ℂ) (w : Fin 2 → ℂ) :
    planarPoissonBracket f g w =
      (w 0 * w 1) *
        (TauCeti.partialDeriv 0 f w * TauCeti.partialDeriv 1 g w -
          TauCeti.partialDeriv 1 f w * TauCeti.partialDeriv 0 g w) := by
  rfl

@[simp, grind =]
theorem planarPoissonBracket_apply (f g : (Fin 2 → ℂ) → ℂ) (w : Fin 2 → ℂ) :
    planarPoissonBracket f g w =
      (w 0 * w 1) *
        (TauCeti.partialDeriv 0 f w * TauCeti.partialDeriv 1 g w -
          TauCeti.partialDeriv 1 f w * TauCeti.partialDeriv 0 g w) := by
  rfl

theorem planarPoissonBracket_coord_zero_one (w : Fin 2 → ℂ) :
    planarPoissonBracket (· 0) (· 1) w = w 0 * w 1 := by
  have h00 : TauCeti.partialDeriv (0 : Fin 2) (fun y : Fin 2 → ℂ ↦ y 0) w = 1 := by
    rw [TauCeti.partialDeriv_apply, (hasFDerivAt_proj2 0 w).fderiv, ContinuousLinearMap.proj_apply]
    simp
  have h10 : TauCeti.partialDeriv (1 : Fin 2) (fun y : Fin 2 → ℂ ↦ y 0) w = 0 := by
    rw [TauCeti.partialDeriv_apply, (hasFDerivAt_proj2 0 w).fderiv, ContinuousLinearMap.proj_apply]
    simp
  have h01 : TauCeti.partialDeriv (0 : Fin 2) (fun y : Fin 2 → ℂ ↦ y 1) w = 0 := by
    rw [TauCeti.partialDeriv_apply, (hasFDerivAt_proj2 1 w).fderiv, ContinuousLinearMap.proj_apply]
    simp
  have h11 : TauCeti.partialDeriv (1 : Fin 2) (fun y : Fin 2 → ℂ ↦ y 1) w = 1 := by
    rw [TauCeti.partialDeriv_apply, (hasFDerivAt_proj2 1 w).fderiv, ContinuousLinearMap.proj_apply]
    simp
  rw [planarPoissonBracket_apply, h00, h10, h01, h11]
  ring

/-- Planar projection of `dualHamVec 0 J^{(1)}`: using the planar bracket `{w₁, w₂} = w₁ w₂`,
the Hamiltonian vector field `{J^{(0)}, ·}_{2D}` equals `(dualHamVec 0 J^{(1)} q 0,
dualHamVec 0 J^{(1)} q 1)` (`S5shadows.tex:1276–1278`). -/
theorem planarPoissonBracket_dualQRTInvariantJ0_2D_eq_dualHamVec (α₀ β₀ α₁ β₁ : ℂ)
    {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    (planarPoissonBracket (dualQRTInvariantJ0_2D α₀ β₀) (· 0) ![q 0, q 1],
     planarPoissonBracket (dualQRTInvariantJ0_2D α₀ β₀) (· 1) ![q 0, q 1]) =
      (dualHamVec 0 (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q 0,
       dualHamVec 0 (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q 1) := by
  have hd := (hasFDerivAt_dualQRTInvariantJ0_2D α₀ β₀ (w := ![q 0, q 1]) hq₀ hq₁).fderiv
  have hJ0 : TauCeti.partialDeriv 0 (dualQRTInvariantJ0_2D α₀ β₀) ![q 0, q 1] =
      1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1) := by
    rw [TauCeti.partialDeriv_apply, hd]
    simp
  have hJ1 : TauCeti.partialDeriv 1 (dualQRTInvariantJ0_2D α₀ β₀) ![q 0, q 1] =
      1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2) := by
    rw [TauCeti.partialDeriv_apply, hd]
    simp
  have hp00 : TauCeti.partialDeriv 0 (fun y : Fin 2 → ℂ ↦ y 0) ![q 0, q 1] = 1 := by
    rw [TauCeti.partialDeriv_apply, (hasFDerivAt_proj2 0 ![q 0, q 1]).fderiv,
      ContinuousLinearMap.proj_apply]
    simp
  have hp10 : TauCeti.partialDeriv 1 (fun y : Fin 2 → ℂ ↦ y 0) ![q 0, q 1] = 0 := by
    rw [TauCeti.partialDeriv_apply, (hasFDerivAt_proj2 0 ![q 0, q 1]).fderiv,
      ContinuousLinearMap.proj_apply]
    simp
  have hp01 : TauCeti.partialDeriv 0 (fun y : Fin 2 → ℂ ↦ y 1) ![q 0, q 1] = 0 := by
    rw [TauCeti.partialDeriv_apply, (hasFDerivAt_proj2 1 ![q 0, q 1]).fderiv,
      ContinuousLinearMap.proj_apply]
    simp
  have hp11 : TauCeti.partialDeriv 1 (fun y : Fin 2 → ℂ ↦ y 1) ![q 0, q 1] = 1 := by
    rw [TauCeti.partialDeriv_apply, (hasFDerivAt_proj2 1 ![q 0, q 1]).fderiv,
      ContinuousLinearMap.proj_apply]
    simp
  have hV := dualHamVec_zero_dualQRTInvariantJ1 α₀ β₀ α₁ β₁ hq₀ hq₁
  have hV0 := congrFun hV 0
  have hV1 := congrFun hV 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hV0 hV1
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [planarPoissonBracket_apply, hJ0, hJ1, hp00, hp10, hV0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hq₀, hq₁]
    ring
  · dsimp only
    rw [planarPoissonBracket_apply, hJ0, hJ1, hp01, hp11, hV1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hq₀, hq₁]
    ring

/-- With the opposite bracket argument order `{w_i, J^{(0)}}_{2D}` under `{w₁, w₂} = w₁ w₂`,
the planar vector field equals `-(dualHamVec 0 J^{(1)} q 0, dualHamVec 0 J^{(1)} q 1)`. -/
theorem planarPoissonBracket_coord_dualQRTInvariantJ0_2D_eq_neg_dualHamVec (α₀ β₀ α₁ β₁ : ℂ)
    {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    (planarPoissonBracket (· 0) (dualQRTInvariantJ0_2D α₀ β₀) ![q 0, q 1],
     planarPoissonBracket (· 1) (dualQRTInvariantJ0_2D α₀ β₀) ![q 0, q 1]) =
      (-dualHamVec 0 (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q 0,
       -dualHamVec 0 (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q 1) := by
  have hskew (f g : (Fin 2 → ℂ) → ℂ) (w : Fin 2 → ℂ) :
      planarPoissonBracket f g w = -planarPoissonBracket g f w := by
    rw [planarPoissonBracket_apply, planarPoissonBracket_apply]
    ring
  have hmain := planarPoissonBracket_dualQRTInvariantJ0_2D_eq_dualHamVec α₀ β₀ α₁ β₁ hq₀ hq₁
  rw [hskew (· 0) (dualQRTInvariantJ0_2D α₀ β₀) ![q 0, q 1],
    hskew (· 1) (dualQRTInvariantJ0_2D α₀ β₀) ![q 0, q 1]]
  ext
  · exact congrArg (fun p : ℂ × ℂ ↦ -p.1) hmain
  · exact congrArg (fun p : ℂ × ℂ ↦ -p.2) hmain

/-- Skew-symmetric `4 × 4` matrix representing the extended 4D 2-form `dualSymplecticForm0 q`. -/
noncomputable def dualSymplecticMatrix0 (q : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let c := (q 0 * q 1)⁻¹
  !![0, c, 0, 0;
     -c, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

theorem dualSymplecticMatrix0_def (q : Fin 4 → ℂ) :
    dualSymplecticMatrix0 q =
      let c := (q 0 * q 1)⁻¹
      !![0, c, 0, 0;
         -c, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  rfl

theorem dualSymplecticForm0_eq_dotProduct_dualSymplecticMatrix0 (q u v : Fin 4 → ℂ) :
    dualSymplecticForm0 q ![u, v] = dotProduct u (dualSymplecticMatrix0 q *ᵥ v) := by
  rw [dualSymplecticForm0_apply]
  simp [dualSymplecticMatrix0_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- The extended 4D 2-form `ω^{(0)}` is degenerate on 4D phase space:
`(dualSymplecticMatrix0 q).det = 0` (`S5shadows.tex:1278`). -/
theorem det_dualSymplecticMatrix0 (q : Fin 4 → ℂ) :
    (dualSymplecticMatrix0 q).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 3 (fun j ↦ by fin_cases j <;> rfl)

/-- Explicit 2-dimensional kernel `(v₁, v₂)` of `dualSymplecticForm0 q` (`S5shadows.tex:1278`). -/
theorem dualSymplecticForm0_degenerate (q u : Fin 4 → ℂ) :
    dualSymplecticForm0 q ![Pi.single 2 1, u] = 0 ∧
      dualSymplecticForm0 q ![Pi.single 3 1, u] = 0 := by
  refine ⟨?_, ?_⟩ <;> simp [dualSymplecticForm0_apply]

/-- Skew-symmetric `2 × 2` matrix representing `qrtSymplecticForm2D w` in the `(w₁, w₂)` plane. -/
noncomputable def qrtSymplecticMatrix2D (w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c := (w 0 * w 1)⁻¹
  !![0, c;
     -c, 0]

theorem qrtSymplecticMatrix2D_def (w : Fin 2 → ℂ) :
    qrtSymplecticMatrix2D w =
      let c := (w 0 * w 1)⁻¹
      !![0, c;
         -c, 0] := by
  rfl

theorem qrtSymplecticForm2D_eq_dotProduct_qrtSymplecticMatrix2D (w u v : Fin 2 → ℂ) :
    qrtSymplecticForm2D w ![u, v] = dotProduct u (qrtSymplecticMatrix2D w *ᵥ v) := by
  rw [qrtSymplecticForm2D_apply]
  simp [qrtSymplecticMatrix2D_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem det_qrtSymplecticMatrix2D (w : Fin 2 → ℂ) :
    (qrtSymplecticMatrix2D w).det = ((w 0 * w 1)⁻¹) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [qrtSymplecticMatrix2D_def]
  ring

/-- Nondegeneracy of the planar 2-form `ω` in 2D at `![q 0, q 1]` (`det = (q₀ q₁)⁻² ≠ 0` when
`q₀, q₁ ≠ 0`), contrasting with the 4D degeneracy of `ω^{(0)}` (`S5shadows.tex:1277–1278`). -/
theorem det_qrtSymplecticMatrix2D_ne_zero {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    (qrtSymplecticMatrix2D ![q 0, q 1]).det = ((q 0 * q 1)⁻¹) ^ 2 ∧
      (qrtSymplecticMatrix2D ![q 0, q 1]).det ≠ 0 := by
  have hdet := det_qrtSymplecticMatrix2D ![q 0, q 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  exact ⟨hdet, hdet.symm ▸ pow_ne_zero 2 (inv_ne_zero (mul_ne_zero hq₀ hq₁))⟩

end HamiltonianVectorFields

/-! ### 2. Scaling gauge invariance and trivial planar shadows -/

section ScalingGaugeVanishing

variable {R : Type*} [CommRing R]

private lemma parity_mod_two_add_two (n : ℤ) : (n + 2) % 2 = n % 2 := by omega

private lemma parity_mod_two_sub_one (n : ℤ) : (n - 1) % 2 = (n + 1) % 2 := by omega

/-- Invariance of the Volterra ratio `volterraSub x n` under the 3-parameter scaling gauge
symmetry `scaleParityShift Aminus Aplus B` over any commutative ring
(`S5shadows.tex:1288–1289`). -/
theorem volterraSub_scaleParityShift (Aminus Aplus B : Rˣ) {x : ℤ → R} {n : ℤ}
    (hu₀ : IsUnit (x n)) (hu₁ : IsUnit (x (n + 1))) :
    volterraSub (scaleParityShift Aminus Aplus B x) n = volterraSub x n := by
  let P : ℤ → R := fun m ↦ if m % 2 = 0 then (Aplus : R) else (Aminus : R)
  have hP (m : ℤ) : IsUnit (P m) := by
    dsimp [P]
    split_ifs
    · exact Aplus.isUnit
    · exact Aminus.isUnit
  have hP02 : P (n + 2) = P n := by
    dsimp [P]; simp only [parity_mod_two_add_two]
  have hPm1 : P (n - 1) = P (n + 1) := by
    dsimp [P]; simp only [parity_mod_two_sub_one]
  have hB : ((B ^ (n + 2) : Rˣ) : R) * ((B ^ (n - 1) : Rˣ) : R) =
      ((B ^ (n + 1) : Rˣ) : R) * ((B ^ n : Rˣ) : R) := by
    have hunit : B ^ (n + 2) * B ^ (n - 1) = B ^ (n + 1) * B ^ n := by
      rw [← zpow_add, ← zpow_add]; congr 1; ring
    simpa [Units.val_mul] using congrArg Units.val hunit
  let x' := scaleParityShift Aminus Aplus B x
  have hx' : IsUnit (x' (n + 1) * x' n) :=
    (((hP (n + 1)).mul (B ^ (n + 1)).isUnit).mul hu₁).mul
      (((hP n).mul (B ^ n).isUnit).mul hu₀)
  have hx : IsUnit (x (n + 1) * x n) := hu₁.mul hu₀
  apply (hx'.mul hx).mul_right_cancel
  have hl : volterraSub x' n * (x' (n + 1) * x' n) = x' (n + 2) * x' (n - 1) := by
    rw [volterraSub_apply, mul_assoc, Ring.inverse_mul_cancel _ hx', mul_one]
  have hr : volterraSub x n * (x (n + 1) * x n) = x (n + 2) * x (n - 1) := by
    rw [volterraSub_apply, mul_assoc, Ring.inverse_mul_cancel _ hx, mul_one]
  calc volterraSub x' n * (x' (n + 1) * x' n * (x (n + 1) * x n))
      = (volterraSub x' n * (x' (n + 1) * x' n)) * (x (n + 1) * x n) := by ring
    _ = (x' (n + 2) * x' (n - 1)) * (x (n + 1) * x n) := by rw [hl]
    _ = (P (n + 2) * P (n - 1)) * (((B ^ (n + 2) : Rˣ) : R) * ((B ^ (n - 1) : Rˣ) : R)) *
          (x (n + 2) * x (n - 1)) * (x (n + 1) * x n) := by
        simp only [x', scaleParityShift_def, P]; ring
    _ = (P (n + 1) * P n) * (((B ^ (n + 1) : Rˣ) : R) * ((B ^ n : Rˣ) : R)) *
          (x (n + 2) * x (n - 1)) * (x (n + 1) * x n) := by
        rw [hP02, hPm1, hB]; ring
    _ = (x (n + 2) * x (n - 1)) * (x' (n + 1) * x' n) := by
        simp only [x', scaleParityShift_def, P]; ring
    _ = (volterraSub x n * (x (n + 1) * x n)) * (x' (n + 1) * x' n) := by rw [hr]
    _ = volterraSub x n * (x' (n + 1) * x' n * (x (n + 1) * x n)) := by ring

private lemma isUnit_inl_dualNumber {z : R} (hz : IsUnit z) :
    IsUnit (inl z : DualNumber R) := by
  obtain ⟨u, hu⟩ := hz
  refine ⟨⟨inl (u : R), inl ((u⁻¹ : Rˣ) : R), ?_, ?_⟩, ?_⟩
  · ext <;> simp
  · ext <;> simp
  · rw [← hu]

/-- Any linear combination of the three scaling-symmetry shadows `shadowY1`, `shadowY2`, `shadowY3`
maps to `0` under `dualShadowV` (`S5shadows.tex:1289–1291`). -/
theorem dualShadowV_scaling_linear_comb (c₁ c₂ c₃ : R) {x : ℤ → R} {n : ℤ}
    (hu₀ : IsUnit (x n)) (hu₁ : IsUnit (x (n + 1))) :
    dualShadowV x (fun m ↦ c₁ * shadowY1 x m + c₂ * shadowY2 x m + c₃ * shadowY3 x m) n = 0 := by
  let Aminus : (DualNumber R)ˣ := expEps R (Multiplicative.ofAdd c₂)
  let Aplus : (DualNumber R)ˣ := expEps R (Multiplicative.ofAdd c₁)
  let B : (DualNumber R)ˣ := expEps R (Multiplicative.ofAdd c₃)
  let X0 : ℤ → DualNumber R := fun m ↦ inl (x m)
  let X1 : ℤ → DualNumber R := scaleParityShift Aminus Aplus B X0
  have huX0 : IsUnit (X0 n) := isUnit_inl_dualNumber hu₀
  have huX1 : IsUnit (X0 (n + 1)) := isUnit_inl_dualNumber hu₁
  have hinv := volterraSub_scaleParityShift Aminus Aplus B huX0 huX1
  have hB_pow : ∀ m : ℤ, ((B ^ m : (DualNumber R)ˣ) : DualNumber R) =
      inl 1 + inr ((m : R) * c₃) := fun m ↦ unitExpEps_zpow c₃ m
  have hX1_fst : ∀ m : ℤ, (X1 m).fst = x m := fun m ↦ by
    simp only [X1, scaleParityShift_def, X0, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      hB_pow m, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero, mul_one]
    split_ifs
    · simp [Aplus]
    · simp [Aminus]
  have hX1_snd : ∀ m : ℤ,
      (X1 m).snd = c₁ * shadowY1 x m + c₂ * shadowY2 x m + c₃ * shadowY3 x m := fun m ↦ by
    simp only [X1, scaleParityShift_def, X0, DualNumber.snd_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mul_zero, add_zero, hB_pow m,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inr, zero_add]
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte, Aplus, DualNumber.coe_expEps, toAdd_ofAdd,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr, zero_add,
        shadowY1_apply, shadowY2_apply, shadowY3_apply]
      ring
    · simp only [hm, ↓reduceIte, Aminus, DualNumber.coe_expEps, toAdd_ofAdd,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr, zero_add,
        shadowY1_apply, shadowY2_apply, shadowY3_apply]
      ring
  have hdn := volterraSub_dualNumber X1 n
    (by simpa [hX1_fst n] using hu₀) (by simpa [hX1_fst (n + 1)] using hu₁)
  have hX0_val : volterraSub X0 n = inl (volterraSub x n) := by
    have hprod : IsUnit (x (n + 1) * x n) := hu₁.mul hu₀
    have hprodX : IsUnit (X0 (n + 1) * X0 n) := huX1.mul huX0
    apply hprodX.mul_right_cancel
    have hl : volterraSub X0 n * (X0 (n + 1) * X0 n) = X0 (n + 2) * X0 (n - 1) := by
      rw [volterraSub_apply, mul_assoc, Ring.inverse_mul_cancel _ hprodX, mul_one]
    have hr : volterraSub x n * (x (n + 1) * x n) = x (n + 2) * x (n - 1) := by
      rw [volterraSub_apply, mul_assoc, Ring.inverse_mul_cancel _ hprod, mul_one]
    rw [hl]
    ext
    · simpa [X0] using hr.symm
    · simp [X0]
  have hsnd : (volterraSub X1 n).snd = 0 := by
    change (volterraSub (scaleParityShift Aminus Aplus B X0) n).snd = 0
    rw [hinv, hX0_val]
    simp
  have hV := hdn.2.symm.trans hsnd
  simpa only [hX1_fst, hX1_snd] using hV

/-- First scaling shadow `shadowY1` maps to `0` under `dualShadowV`. -/
theorem dualShadowV_shadowY1 {x : ℤ → R} {n : ℤ}
    (hu₀ : IsUnit (x n)) (hu₁ : IsUnit (x (n + 1))) :
    dualShadowV x (shadowY1 x) n = 0 := by
  simpa using dualShadowV_scaling_linear_comb (1 : R) 0 0 hu₀ hu₁

/-- Second scaling shadow `shadowY2` maps to `0` under `dualShadowV`. -/
theorem dualShadowV_shadowY2 {x : ℤ → R} {n : ℤ}
    (hu₀ : IsUnit (x n)) (hu₁ : IsUnit (x (n + 1))) :
    dualShadowV x (shadowY2 x) n = 0 := by
  simpa using dualShadowV_scaling_linear_comb (0 : R) 1 0 hu₀ hu₁

/-- Third scaling shadow `shadowY3` maps to `0` under `dualShadowV`. -/
theorem dualShadowV_shadowY3 {x : ℤ → R} {n : ℤ}
    (hu₀ : IsUnit (x n)) (hu₁ : IsUnit (x (n + 1))) :
    dualShadowV x (shadowY3 x) n = 0 := by
  simpa using dualShadowV_scaling_linear_comb (0 : R) 0 1 hu₀ hu₁

end ScalingGaugeVanishing

/-! ### 3. Tangent-line characterization `\label{tgtv}` for `y^{(iv)}` -/

section TangentLineCharacterization

/-- Equivalence between the tangent-line equation `\eqref{tgtv}` and `J^{(1)} = 0` at
`α₁ = β₁ = 0` (`S5shadows.tex:1293–1299`). -/
theorem dualQRTInvariantJ1_homogeneous_eq_zero_iff_tangent (α₀ β₀ : ℂ) (q : Fin 4 → ℂ) :
    (1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1)) * q 2 +
        (1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)) * q 3 = 0 ↔
      dualQRTInvariantJ1 α₀ β₀ 0 0 q = 0 := by
  simp [dualQRTInvariantJ1_apply]

/-- Geometric interpretation of `\eqref{tgtv}`: the LHS of `\eqref{tgtv}` equals the directional
derivative `fderiv ℂ (dualQRTInvariantJ0_2D α₀ β₀) ![q 0, q 1] ![q 2, q 3]`
(`S5shadows.tex:1299–1302`). -/
theorem fderiv_dualQRTInvariantJ0_2D_eq_tangent (α₀ β₀ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    fderiv ℂ (dualQRTInvariantJ0_2D α₀ β₀) ![q 0, q 1] ![q 2, q 3] =
      (1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1)) * q 2 +
        (1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)) * q 3 := by
  rw [(hasFDerivAt_dualQRTInvariantJ0_2D α₀ β₀ hq₀ hq₁).fderiv]
  simp

/-- Along every nonzero complex Somos-5 orbit, the fourth shadow `shadowY4Bar x` produces a
sequence of 4D phase points `q_n` with `J^{(1)} = 0` and tangent vectors `(v_n, v_{n+1})`
satisfying `\eqref{tgtv}` at every index `n : ℤ` (`S5shadows.tex:1291–1302`). -/
theorem dualShadowV_shadowY4Bar_tangent {α₀ β₀ : ℂ} {x : ℤ → ℂ}
    (hx : IsSomos5 α₀ β₀ x) (hx_ne : ∀ m : ℤ, x m ≠ 0) (n : ℤ) :
    let q_n : Fin 4 → ℂ :=
      ![volterraSub x n, volterraSub x (n + 1),
        dualShadowV x (shadowY4Bar x) n, dualShadowV x (shadowY4Bar x) (n + 1)]
    dualQRTInvariantJ1 α₀ β₀ 0 0 q_n = 0 ∧
      (1 - α₀ / q_n 0 ^ 2 - β₀ / (q_n 0 ^ 2 * q_n 1)) * q_n 2 +
        (1 - α₀ / q_n 1 ^ 2 - β₀ / (q_n 0 * q_n 1 ^ 2)) * q_n 3 = 0 ∧
      fderiv ℂ (dualQRTInvariantJ0_2D α₀ β₀) ![q_n 0, q_n 1] ![q_n 2, q_n 3] = 0 := by
  intro q_n
  let X : ℤ → DualNumber ℂ := fun m ↦ inl (x m) + inr (shadowY4Bar x m)
  have hu : ∀ m : ℤ, IsUnit (x m) := fun m ↦ isUnit_iff_ne_zero.mpr (hx_ne m)
  have hXfst : (fun m ↦ (X m).fst) = x := by ext m; simp [X]
  have hXsnd : (fun m ↦ (X m).snd) = shadowY4Bar x := by ext m; simp [X]
  have hcor := (dualQRTInvariant_volterraSub_eq_dualJ α₀ β₀ 0 0 X
    (fun m ↦ by simpa [X] using hx_ne m) (n + 1)).2
  simp only [hXfst, hXsnd] at hcor
  have hqn : q_n = ![volterraSub x (n + 1 - 1), volterraSub x (n + 1),
      dualShadowV x (shadowY4Bar x) (n + 1 - 1), dualShadowV x (shadowY4Bar x) (n + 1)] := by
    simp only [q_n, add_sub_cancel_right]
  have hJ1 : dualQRTInvariantJ1 α₀ β₀ 0 0 q_n = 0 := by
    rw [hqn, hcor]
    exact dualJ1_shadowY4Bar hx hu (n + 1 - 2)
  have htan := (dualQRTInvariantJ1_homogeneous_eq_zero_iff_tangent α₀ β₀ q_n).mpr hJ1
  have hq₀ : q_n 0 ≠ 0 := isUnit_iff_ne_zero.mp (isUnit_volterraSub hu n)
  have hq₁ : q_n 1 ≠ 0 := isUnit_iff_ne_zero.mp (isUnit_volterraSub hu (n + 1))
  have hfd := (fderiv_dualQRTInvariantJ0_2D_eq_tangent α₀ β₀ hq₀ hq₁).trans htan
  exact ⟨hJ1, htan, hfd⟩

end TangentLineCharacterization

/-! ### 4. Figures 1 & 2: initial evaluations, classical orbit matching, and iterate conservation
-/

section FiguresOneAndTwo

/-- Exact first-integral evaluations for Figures 1 and 2 (`S5shadows.tex:1104–1110, 1199–1206,
1303–1310`) at `α₀ = β₀ = 1`, `α₁ = β₁ = 0`, and `(w₁, w₂) = (1, 1)`. -/
theorem dualQRT_figures1_2_initial_evaluations (v₁ v₂ : ℂ) :
    dualQRTInvariantJ0 1 1 ![1, 1, v₁, v₂] = 5 ∧
      (dualQRTInvariantJ1 1 1 0 0 ![1, 1, -1, 1] = 0 ∧
        (1 - (1 : ℂ) / (1 : ℂ) ^ 2 - 1 / ((1 : ℂ) ^ 2 * 1)) * (-1) +
          (1 - (1 : ℂ) / (1 : ℂ) ^ 2 - 1 / ((1 : ℂ) * 1 ^ 2)) * 1 = 0) ∧
      (dualQRTInvariantJ1 1 1 0 0 ![1, 1, 0, 1] = -1 ∧ (-1 : ℂ) ≠ 0) ∧
      (dualQRTInvariantJ1 1 1 0 0 ![1, 1, 1, 1] = -2 ∧ (-2 : ℂ) ≠ 0) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩ <;>
    simp [dualQRTInvariantJ0_apply, dualQRTInvariantJ1_apply] <;> norm_num

/-- Conservation of `dualQRTInvariantJ0` and `dualQRTInvariantJ1` along `k`-fold iterates of
`dualQRTMap4D α₀ β₀ α₁ β₁` whenever the orbit avoids the coordinate polar divisors along the
prefix `0 ≤ j < k`. -/
theorem dualQRTInvariant_iterate_dualQRTMap4D (α₀ β₀ α₁ β₁ : ℂ) (q : Fin 4 → ℂ) (k : ℕ)
    (hnonz : ∀ j < k,
      let qj := (dualQRTMap4D α₀ β₀ α₁ β₁)^[j] q
      qj 0 ≠ 0 ∧ qj 1 ≠ 0 ∧ α₀ * qj 1 + β₀ ≠ 0) :
    dualQRTInvariantJ0 α₀ β₀ ((dualQRTMap4D α₀ β₀ α₁ β₁)^[k] q) =
        dualQRTInvariantJ0 α₀ β₀ q ∧
      dualQRTInvariantJ1 α₀ β₀ α₁ β₁ ((dualQRTMap4D α₀ β₀ α₁ β₁)^[k] q) =
        dualQRTInvariantJ1 α₀ β₀ α₁ β₁ q := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih (fun j hj ↦ hnonz j (Nat.lt_succ_of_lt hj))
    obtain ⟨hk0, hk1, hkden⟩ := hnonz k (Nat.lt_succ_self k)
    rw [Function.iterate_succ_apply']
    exact ⟨(dualQRTInvariantJ0_dualQRTMap4D α₀ β₀ α₁ β₁ hk0 hk1 hkden).trans ih0,
      (dualQRTInvariantJ1_dualQRTMap4D α₀ β₀ α₁ β₁ hk0 hk1 hkden).trans ih1⟩

private lemma isSomos5_baseSomos5SeqC :
    IsSomos5 (1 : ℂ) 1 (fun m : ℤ ↦ (baseSomos5Seq m : ℂ)) := fun m ↦ by
  have hm := congrArg (Int.cast (R := ℂ)) (isSomos5_iff.mp isSomos5_baseSomos5Seq m)
  simpa using hm

private lemma baseSomos5SeqC_ne_zero (m : ℤ) : (baseSomos5Seq m : ℂ) ≠ 0 :=
  Int.cast_ne_zero.mpr (ne_of_gt (baseSomos5Seq_pos m))

private lemma volterraSub_baseSomos5SeqC_pos_cast (m : ℤ) :
    volterraSub (fun n ↦ (baseSomos5Seq n : ℂ)) m =
        ((volterraSub (fun n ↦ (baseSomos5Seq n : ℚ)) m : ℚ) : ℂ) ∧
      0 < volterraSub (fun n ↦ (baseSomos5Seq n : ℚ)) m := by
  have hxQ_pos : ∀ k : ℤ, 0 < (baseSomos5Seq k : ℚ) := fun k ↦
    Int.cast_pos.mpr (baseSomos5Seq_pos k)
  refine ⟨?_, ?_⟩
  · simp only [volterraSub_apply, Ring.inverse_eq_inv]
    push_cast
    ring
  · rw [volterraSub_apply, Ring.inverse_eq_inv]
    exact mul_pos (mul_pos (hxQ_pos (m + 2)) (hxQ_pos (m - 1)))
      (inv_pos.mpr (mul_pos (hxQ_pos (m + 1)) (hxQ_pos m)))

private lemma dualQRTMap4D_iterate_classical_shadow (y : ℤ → ℂ)
    (hy : IsLinearizedShadow (1 : ℂ) 1 (fun m ↦ (baseSomos5Seq m : ℂ)) y) (k : ℕ) :
    let x : ℤ → ℂ := fun m ↦ (baseSomos5Seq m : ℂ)
    let q0 : Fin 4 → ℂ := ![volterraSub x 1, volterraSub x 2, dualShadowV x y 1, dualShadowV x y 2]
    (dualQRTMap4D 1 1 0 0)^[k] q0 =
      ![volterraSub x (k + 1), volterraSub x (k + 2),
        dualShadowV x y (k + 1), dualShadowV x y (k + 2)] := by
  intro x q0
  let X : ℤ → DualNumber ℂ := fun m ↦ inl (x m) + inr (y m)
  have hXfst : (fun m ↦ (X m).fst) = x := by ext m; simp [X]
  have hXsnd : (fun m ↦ (X m).snd) = y := by ext m; simp [X]
  have hX : IsDualSomos5 (1 : DualNumber ℂ) 1 X := by
    rw [isDualSomos5_iff, hXfst, hXsnd]
    exact ⟨isSomos5_baseSomos5SeqC, hy⟩
  have huX : ∀ m : ℤ, IsUnit (X m) := fun m ↦ by
    have hm : (X m).fst ≠ 0 := by rw [congrFun hXfst m]; exact baseSomos5SeqC_ne_zero m
    have hmul : X m * (inl ((X m).fst)⁻¹ - inr (((X m).fst)⁻¹ ^ 2 * (X m).snd)) = 1 := by
      ext
      · simp [mul_inv_cancel₀ hm]
      · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_sub, TrivSqZeroExt.snd_one]
        field_simp [hm]
        ring
    exact ⟨⟨X m, _, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  have hux : ∀ m : ℤ, IsUnit (x m) := fun m ↦ isUnit_iff_ne_zero.mpr (baseSomos5SeqC_ne_zero m)
  have huXfst : ∀ m : ℤ, IsUnit (X m).fst := fun m ↦ by rw [congrFun hXfst m]; exact hux m
  induction k with
  | zero => simp [q0]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hm_step := volterraSub_orbit_eq_somos5QRTMap hX huX ((k : ℤ) + 2)
    have h1 := volterraSub_dualNumber X ((k : ℤ) + 1) (huXfst _) (huXfst _)
    have h2 := volterraSub_dualNumber X ((k : ℤ) + 2) (huXfst _) (huXfst _)
    have h3 := volterraSub_dualNumber X ((k : ℤ) + 3) (huXfst _) (huXfst _)
    rw [hXfst, hXsnd] at h1 h2 h3
    have hmap := somos5QRTMap_dualNumber_eq_dualQRTMap4D (1 : ℂ) 1 0 0
      ![volterraSub x (k + 1), volterraSub x (k + 2),
        dualShadowV x y (k + 1), dualShadowV x y (k + 2)]
      (isUnit_volterraSub hux _) (isUnit_volterraSub hux _)
    have hpair :
        (volterraSub X ((k : ℤ) + 1), volterraSub X ((k : ℤ) + 2)) =
          (inl (volterraSub x (k + 1)) + inr (dualShadowV x y (k + 1)),
           inl (volterraSub x (k + 2)) + inr (dualShadowV x y (k + 2))) :=
      Prod.ext
        (TrivSqZeroExt.ext (by simpa using h1.1) (by simpa using h1.2))
        (TrivSqZeroExt.ext (by simpa using h2.1) (by simpa using h2.2))
    have hpair' :
        (volterraSub X ((k : ℤ) + 2), volterraSub X ((k : ℤ) + 3)) =
          (inl (volterraSub x (k + 2)) + inr (dualShadowV x y (k + 2)),
           inl (volterraSub x (k + 3)) + inr (dualShadowV x y (k + 3))) :=
      Prod.ext
        (TrivSqZeroExt.ext (by simpa using h2.1) (by simpa using h2.2))
        (TrivSqZeroExt.ext (by simpa using h3.1) (by simpa using h3.2))
    have ha : (inl (1 : ℂ) + inr (0 : ℂ) : DualNumber ℂ) = 1 := by ext <;> simp
    rw [show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 by ring,
      show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring] at hm_step
    rw [hpair, hpair'] at hm_step
    simp only [ha] at hmap
    have heq := hm_step.trans hmap
    have h00 := congrArg (fun p : DualNumber ℂ × DualNumber ℂ ↦ p.1.fst) heq.symm
    have h01 := congrArg (fun p : DualNumber ℂ × DualNumber ℂ ↦ p.2.fst) heq.symm
    have h02 := congrArg (fun p : DualNumber ℂ × DualNumber ℂ ↦ p.1.snd) heq.symm
    have h03 := congrArg (fun p : DualNumber ℂ × DualNumber ℂ ↦ p.2.snd) heq.symm
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      at h00 h01 h02 h03
    ext i
    match i with
    | 0 => exact h00.trans (congrArg (volterraSub x) (by push_cast; ring))
    | 1 => exact h01.trans (congrArg (volterraSub x) (by push_cast; ring))
    | 2 => exact h02.trans (congrArg (dualShadowV x y) (by push_cast; ring))
    | 3 => exact h03.trans (congrArg (dualShadowV x y) (by push_cast; ring))

private lemma classical_orbit_invariant_conservation (y : ℤ → ℂ)
    (hy : IsLinearizedShadow (1 : ℂ) 1 (fun m ↦ (baseSomos5Seq m : ℂ)) y) (k : ℕ) :
    let x : ℤ → ℂ := fun m ↦ (baseSomos5Seq m : ℂ)
    let q0 : Fin 4 → ℂ := ![volterraSub x 1, volterraSub x 2, dualShadowV x y 1, dualShadowV x y 2]
    dualQRTInvariantJ0 1 1 ((dualQRTMap4D 1 1 0 0)^[k] q0) = dualQRTInvariantJ0 1 1 q0 ∧
      dualQRTInvariantJ1 1 1 0 0 ((dualQRTMap4D 1 1 0 0)^[k] q0) =
        dualQRTInvariantJ1 1 1 0 0 q0 := by
  intro x q0
  refine dualQRTInvariant_iterate_dualQRTMap4D 1 1 0 0 q0 k fun j _ ↦ ?_
  rw [dualQRTMap4D_iterate_classical_shadow y hy j]
  obtain ⟨h0, hp0⟩ := volterraSub_baseSomos5SeqC_pos_cast ((j : ℤ) + 1)
  obtain ⟨h1, hp1⟩ := volterraSub_baseSomos5SeqC_pos_cast ((j : ℤ) + 2)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero]
    rw [h0]
    exact Rat.cast_ne_zero.mpr (ne_of_gt hp0)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h1]
    exact Rat.cast_ne_zero.mpr (ne_of_gt hp1)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    rw [h1]
    have hp1' : 0 < volterraSub (fun n ↦ (baseSomos5Seq n : ℚ)) ((j : ℤ) + 2) + 1 := by linarith
    exact_mod_cast (ne_of_gt hp1')

/-- Identification of the three Figure 1 & 2 initial points at `(w₁, w₂) = (1, 1)` with `n = 1` on
`x = (baseSomos5Seq : ℂ)` (`shadowY4Bar x` giving `(-1, 1)` with `J^{(1)} = 0`, `shadowY5Explicit`
giving `(0, 1)` with `J^{(1)} = -1`, and `2 • shadowY5Explicit - shadowY4Bar x` giving `(1, 1)`
with `J^{(1)} = -2`) together with invariant conservation along all iterates
`(dualQRTMap4D 1 1 0 0)^[k]` (`S5shadows.tex:1104–1110, 1199–1206, 1303–1310`). -/
theorem dualQRT_figures1_2_classical_orbit_match :
    let x : ℤ → ℂ := fun m ↦ (baseSomos5Seq m : ℂ)
    let y4 : ℤ → ℂ := shadowY4Bar x
    let y5 : ℤ → ℂ := fun m ↦ (shadowY5Explicit m : ℂ)
    let y6 : ℤ → ℂ := fun m ↦ 2 * y5 m - y4 m
    (volterraSub x 1 = 1 ∧ volterraSub x 2 = 1) ∧
      (![volterraSub x 1, volterraSub x 2, dualShadowV x y4 1, dualShadowV x y4 2] =
          ![1, 1, -1, 1] ∧
       ![volterraSub x 1, volterraSub x 2, dualShadowV x y5 1, dualShadowV x y5 2] =
          ![1, 1, 0, 1] ∧
       ![volterraSub x 1, volterraSub x 2, dualShadowV x y6 1, dualShadowV x y6 2] =
          ![1, 1, 1, 1]) ∧
      (∀ k : ℕ,
        dualQRTInvariantJ0 1 1 ((dualQRTMap4D 1 1 0 0)^[k] ![1, 1, -1, 1]) = 5 ∧
        dualQRTInvariantJ1 1 1 0 0 ((dualQRTMap4D 1 1 0 0)^[k] ![1, 1, -1, 1]) = 0 ∧
        dualQRTInvariantJ0 1 1 ((dualQRTMap4D 1 1 0 0)^[k] ![1, 1, 0, 1]) = 5 ∧
        dualQRTInvariantJ1 1 1 0 0 ((dualQRTMap4D 1 1 0 0)^[k] ![1, 1, 0, 1]) = -1 ∧
        dualQRTInvariantJ0 1 1 ((dualQRTMap4D 1 1 0 0)^[k] ![1, 1, 1, 1]) = 5 ∧
        dualQRTInvariantJ1 1 1 0 0 ((dualQRTMap4D 1 1 0 0)^[k] ![1, 1, 1, 1]) = -2) := by
  intro x y4 y5 y6
  have ht := baseSomos5Seq_table
  have hx_m1 : x (-1) = 2 := by
    have h : baseSomos5Seq (-1) = baseSomos5Nat 5 := by rw [baseSomos5Seq_def]; simp
    simp [x, h, baseSomos5Nat_five]
  have hx0 : x 0 = 1 := by simp [x, show baseSomos5Seq 0 = 1 from congrFun ht 0]
  have hx1 : x 1 = 1 := by simp [x, show baseSomos5Seq 1 = 1 from congrFun ht 1]
  have hx2 : x 2 = 1 := by simp [x, show baseSomos5Seq 2 = 1 from congrFun ht 2]
  have hx3 : x 3 = 1 := by simp [x, show baseSomos5Seq 3 = 1 from congrFun ht 3]
  have hx4 : x 4 = 1 := by simp [x, show baseSomos5Seq 4 = 1 from congrFun ht 4]
  have hx5 : x 5 = 2 := by simp [x, show baseSomos5Seq 5 = 2 from congrFun ht 5]
  have hw0 : volterraSub x 0 = 2 := by
    rw [volterraSub_apply, Ring.inverse_eq_inv]
    norm_num [hx_m1, hx0, hx1, hx2]
  have hw1 : volterraSub x 1 = 1 := by
    rw [volterraSub_apply, Ring.inverse_eq_inv]
    norm_num [hx0, hx1, hx2, hx3]
  have hw2 : volterraSub x 2 = 1 := by
    rw [volterraSub_apply, Ring.inverse_eq_inv]
    norm_num [hx1, hx2, hx3, hx4]
  have hw3 : volterraSub x 3 = 2 := by
    rw [volterraSub_apply, Ring.inverse_eq_inv]
    norm_num [hx2, hx3, hx4, hx5]
  have hux : ∀ m : ℤ, IsUnit (x m) := fun m ↦ isUnit_iff_ne_zero.mpr (baseSomos5SeqC_ne_zero m)
  have hv4_1 : dualShadowV x y4 1 = -1 := by
    rw [dualShadowV_shadowY4Bar (hux 1) (hux 2), show (1 : ℤ) + 1 = 2 by ring,
      show (1 : ℤ) - 1 = 0 by ring, hw0, hw1, hw2]
    norm_num
  have hv4_2 : dualShadowV x y4 2 = 1 := by
    rw [dualShadowV_shadowY4Bar (hux 2) (hux 3), show (2 : ℤ) + 1 = 3 by ring,
      show (2 : ℤ) - 1 = 1 by ring, hw1, hw2, hw3]
    norm_num
  have hy5_table := shadowY5Explicit_table
  have hy5_0 : y5 0 = 0 := by simp [y5, show shadowY5Explicit 0 = 0 from congrFun hy5_table 0]
  have hy5_1 : y5 1 = 0 := by simp [y5, show shadowY5Explicit 1 = 0 from congrFun hy5_table 1]
  have hy5_2 : y5 2 = 0 := by simp [y5, show shadowY5Explicit 2 = 0 from congrFun hy5_table 2]
  have hy5_3 : y5 3 = 0 := by simp [y5, show shadowY5Explicit 3 = 0 from congrFun hy5_table 3]
  have hy5_4 : y5 4 = 1 := by simp [y5, show shadowY5Explicit 4 = 1 from congrFun hy5_table 4]
  have hv5_1 : dualShadowV x y5 1 = 0 := by
    rw [dualShadowV_apply, Ring.inverse_eq_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
    norm_num [hx0, hx1, hx2, hx3, hy5_0, hy5_1, hy5_2, hy5_3]
  have hv5_2 : dualShadowV x y5 2 = 1 := by
    rw [dualShadowV_apply, Ring.inverse_eq_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
    norm_num [hx1, hx2, hx3, hx4, hy5_1, hy5_2, hy5_3, hy5_4]
  have hv6_lin : ∀ m : ℤ, dualShadowV x y6 m = 2 * dualShadowV x y5 m - dualShadowV x y4 m := by
    intro m
    simp only [y6, dualShadowV_apply]
    ring
  have hv6_1 : dualShadowV x y6 1 = 1 := by rw [hv6_lin, hv5_1, hv4_1]; norm_num
  have hv6_2 : dualShadowV x y6 2 = 1 := by rw [hv6_lin, hv5_2, hv4_2]; norm_num
  have hlin4 : IsLinearizedShadow (1 : ℂ) 1 x y4 :=
    isLinearizedShadow_shadowY4Bar isSomos5_baseSomos5SeqC hux
  have hlin5 : IsLinearizedShadow (1 : ℂ) 1 x y5 := fun m ↦ by
    have hm := congrArg (Int.cast (R := ℂ))
      (isOddDualSomos5_iff.mp isLinearizedShadow_shadowY5Explicit m)
    simpa [x, y5] using hm
  have hlin6 : IsLinearizedShadow (1 : ℂ) 1 x y6 := by
    simpa [y6, sub_eq_add_neg, neg_mul] using isLinearizedShadow_add_smul (2 : ℂ) (-1 : ℂ)
      hlin5 hlin4
  have hq4 : ![volterraSub x 1, volterraSub x 2, dualShadowV x y4 1, dualShadowV x y4 2] =
      ![1, 1, -1, 1] := by
    rw [hw1, hw2, hv4_1, hv4_2]
  have hq5 : ![volterraSub x 1, volterraSub x 2, dualShadowV x y5 1, dualShadowV x y5 2] =
      ![1, 1, 0, 1] := by
    rw [hw1, hw2, hv5_1, hv5_2]
  have hq6 : ![volterraSub x 1, volterraSub x 2, dualShadowV x y6 1, dualShadowV x y6 2] =
      ![1, 1, 1, 1] := by
    rw [hw1, hw2, hv6_1, hv6_2]
  refine ⟨⟨hw1, hw2⟩, ⟨hq4, hq5, hq6⟩, fun k ↦ ?_⟩
  have hc4 := classical_orbit_invariant_conservation y4 hlin4 k
  have hc5 := classical_orbit_invariant_conservation y5 hlin5 k
  have hc6 := classical_orbit_invariant_conservation y6 hlin6 k
  dsimp only at hc4 hc5 hc6
  rw [hq4] at hc4
  rw [hq5] at hc5
  rw [hq6] at hc6
  have hev4 := dualQRT_figures1_2_initial_evaluations (-1) 1
  have hev5 := dualQRT_figures1_2_initial_evaluations 0 1
  have hev6 := dualQRT_figures1_2_initial_evaluations 1 1
  exact ⟨hc4.1.trans hev4.1, hc4.2.trans hev4.2.1.1,
    hc5.1.trans hev5.1, hc5.2.trans hev5.2.2.1.1,
    hc6.1.trans hev6.1, hc6.2.trans hev6.2.2.2.1⟩

end FiguresOneAndTwo

end Papers.arxiv_2409_00406

end
