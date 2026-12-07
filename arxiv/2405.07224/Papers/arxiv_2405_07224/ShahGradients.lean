module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2405_07224.ShahProduct
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Individual Shahshahani Gradients and Proposition 4.1 (`prop:rep-Shah`)

This module formalizes individual payoff gradients under both the full and effective Shahshahani
metrics (`Body/Decomposition.tex`, `App-RD.tex`): gauge-fixing well-posedness
(`rem:gradient-gauge-fixing`), the full-coordinate proof of `prop:rep-Shah`, and the
effective-coordinate proof via `TauCeti.WithMetric` and Sherman–Morrison inversion.

## Main declarations

- `Papers.arxiv_2405_07224.IsIndividualShahGradient`,
  `Papers.arxiv_2405_07224.tangent_shah_inner_eq_fderiv_iff`,
  `Papers.arxiv_2405_07224.isIndividualShahGradient_iff_repField`: `def:individual-gradient`,
  `rem:gradient-gauge-fixing`, and full-coordinate proof of `prop:rep-Shah`.
- `Papers.arxiv_2405_07224.effProdShahInvMatrix_mulVec_effPayoffField`,
  `Papers.arxiv_2405_07224.coord_mgradient_effWeights_eq_inv_mulVec`,
  `Papers.arxiv_2405_07224.coord_mgradient_effPayoff_eq_effRepField`: coordinate matrix gradient
  formula and effective-coordinate proof of `prop:rep-Shah`.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open scoped Bundle ContDiff Manifold Matrix RealInnerProductSpace

section FullShahGradients

open TauCeti.Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

private theorem hasFDerivAt_multilinearPayoff_update (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) (i : ι) :
    HasFDerivAt (fun y_i : A i → ℝ ↦ GameTheory.multilinearPayoff u i (Function.update x i y_i))
      (∑ a : A i, payoffField u x i a •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a) (x i) := by
  have heq : (fun y_i : A i → ℝ ↦ GameTheory.multilinearPayoff u i (Function.update x i y_i)) =
      fun y_i : A i → ℝ ↦ ∑ a : A i, payoffField u x i a * y_i a := by
    ext y_i
    rw [multilinearPayoff_update_eq_sum_payoffField]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [heq]
  have hl :
      ⇑(∑ a : A i, payoffField u x i a •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a) =
      fun y_i ↦ ∑ a : A i, payoffField u x i a * y_i a := by
    ext y_i
    simp [smul_eq_mul]
  rw [← hl]
  exact (∑ a : A i, payoffField u x i a •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).hasFDerivAt

theorem fderiv_multilinearPayoff_update_apply (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) (i : ι) (z : A i → ℝ) :
    fderiv ℝ (fun y_i : A i → ℝ ↦ GameTheory.multilinearPayoff u i (Function.update x i y_i))
        (x i) z =
      ∑ a : A i, z a * payoffField u x i a := by
  rw [(hasFDerivAt_multilinearPayoff_update u x i).fderiv]
  simp [smul_eq_mul, mul_comm]

/-- Individual Shahshahani payoff gradient (`def:individual-gradient`, `App-RD.tex:70-93`):
`g : A i → ℝ` is tangent to the open simplex (`∑ a, g a = 0`) and satisfies
`⟪g, z⟫_{x_i} = du_i(x; z)` for all tangent vectors `z` with `∑ a, z a = 0`. -/
def IsIndividualShahGradient (u : ι → (∀ j, A j) → ℝ) (x : Weights ι A) (i : ι)
    (g : A i → ℝ) : Prop :=
  (∑ a : A i, g a = 0) ∧
    ∀ z : A i → ℝ, ∑ a : A i, z a = 0 →
      ∑ a : A i, g a * z a / x i a =
        fderiv ℝ (fun y_i : A i → ℝ ↦ GameTheory.multilinearPayoff u i (Function.update x i y_i))
          (x i) z

omit [∀ i, DecidableEq (A i)] in
theorem isIndividualShahGradient_iff (u : ι → (∀ j, A j) → ℝ) (x : Weights ι A) (i : ι)
    (g : A i → ℝ) :
    IsIndividualShahGradient u x i g ↔
      (∑ a : A i, g a = 0) ∧
        ∀ z : A i → ℝ, ∑ a : A i, z a = 0 →
          ∑ a : A i, g a * z a / x i a =
            fderiv ℝ
              (fun y_i : A i → ℝ ↦ GameTheory.multilinearPayoff u i (Function.update x i y_i))
              (x i) z :=
  Iff.rfl

omit [∀ i, DecidableEq (A i)] in
/-- Geometric manifold version of `def:individual-gradient` linking `(a)` to
`range_mvfderiv_coe_interiorSimplex` and `(b)` to `shahOrthantMetric`. -/
theorem isIndividualShahGradient_iff_shahOrthantMetric (u : ι → (∀ j, A j) → ℝ)
    {x : Weights ι A} (hx : x ∈ interiorSimplexWeights) (i : ι) (g : A i → ℝ) :
    let hx_pos : x i ∈ posOrthantFactor (A i) :=
      fun a ↦ ((mem_interiorSimplexWeights_iff.mp hx i).1 a)
    let _ : Nonempty (A i) := by
      by_contra hne
      have h0 : ∑ a : A i, x i a = 0 := Finset.sum_eq_zero fun a _ ↦ (hne ⟨a⟩).elim
      linarith [(mem_interiorSimplexWeights_iff.mp hx i).2]
    let x_i : posOrthantFactor (A i) := ⟨x i, hx_pos⟩
    let e : TangentSpace 𝓘(ℝ, A i → ℝ) x_i ≃L[ℝ] (A i → ℝ) :=
      (tangentSpaceOpenEquiv x_i).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x_i : A i → ℝ))
    let hf := contMDiff_simplexSumFun (α := A i)
    let hreg := isRegularValue_simplexSumFun_one (α := A i)
    let hc := BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ)) (x := (1 : ℝ))
    let := TauCeti.regularFiberChartedSpace (by simp : (1 : ℕ∞ω) ≤ ⊤) hf hc hreg
    let z_sim : {p : posOrthantFactor (A i) // simplexSumFun p = 1} :=
      ⟨x_i, (mem_interiorSimplexWeights_iff.mp hx i).2⟩
    IsIndividualShahGradient u x i g ↔
      g ∈ (mvfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (A i → ℝ) - Module.finrank ℝ ℝ) → ℝ)
        (fun p : {p : posOrthantFactor (A i) // simplexSumFun p = 1} ↦ (p.1 : A i → ℝ))
        z_sim).range ∧
      ∀ z : A i → ℝ,
        z ∈ (mvfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (A i → ℝ) - Module.finrank ℝ ℝ) → ℝ)
          (fun p : {p : posOrthantFactor (A i) // simplexSumFun p = 1} ↦ (p.1 : A i → ℝ))
          z_sim).range →
        (shahOrthantMetric (A i)).inner x_i (e.symm g) (e.symm z) =
          mvfderiv 𝓘(ℝ, A i → ℝ)
            (fun y_i : posOrthantFactor (A i) ↦
              GameTheory.multilinearPayoff u i (Function.update x i y_i.1))
            x_i (e.symm z) := by
  intro hx_pos _ x_i e hf hreg hc _ z_sim
  classical
  have hpart (v : A i → ℝ) :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x_i : A i → ℝ)
        (tangentSpaceOpenEquiv x_i (e.symm v))) = v :=
    e.apply_symm_apply v
  have hmvf (z : A i → ℝ) :
      mvfderiv 𝓘(ℝ, A i → ℝ)
          (fun y_i : posOrthantFactor (A i) ↦
            GameTheory.multilinearPayoff u i (Function.update x i y_i.1))
          x_i (e.symm z) =
        fderiv ℝ (fun y_i : A i → ℝ ↦ GameTheory.multilinearPayoff u i (Function.update x i y_i))
          (x i) z := by
    have hfd := hasFDerivAt_multilinearPayoff_update u x i
    have hsub : MDifferentiableAt 𝓘(ℝ, A i → ℝ) 𝓘(ℝ, A i → ℝ)
        (Subtype.val : posOrthantFactor (A i) → A i → ℝ) x_i :=
      contMDiff_subtype_val.mdifferentiable one_ne_zero x_i
    have hcomp :
        (fun y_i : posOrthantFactor (A i) ↦
          GameTheory.multilinearPayoff u i (Function.update x i y_i.1)) =
        (fun y_i : A i → ℝ ↦
          GameTheory.multilinearPayoff u i (Function.update x i y_i)) ∘ Subtype.val := rfl
    rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, mfderiv_comp_apply x_i
      hfd.differentiableAt.mdifferentiableAt hsub (e.symm z),
      mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply]
    change fderiv ℝ (fun y_i ↦ GameTheory.multilinearPayoff u i (Function.update x i y_i)) (x i)
        (e (e.symm z)) = _
    rw [e.apply_symm_apply]
  have hinner (z : A i → ℝ) :
      (shahOrthantMetric (A i)).inner x_i (e.symm g) (e.symm z) = ∑ a : A i, g a * z a / x i a := by
    rw [shahOrthantMetric_inner]
    simp only [hpart]
    rfl
  rw [isIndividualShahGradient_iff, range_mvfderiv_coe_interiorSimplex]
  refine and_congr Iff.rfl ?_
  refine forall_congr' fun z ↦ ?_
  rw [range_mvfderiv_coe_interiorSimplex, hinner z, hmvf z]

/-- **Gauge-fixing characterization** (`rem:gradient-gauge-fixing`, `App-RD.tex:94-98`):
the tangential inner-product condition `(b)` determines `g` up to a scalar multiple `c • x_i`. -/
theorem tangent_shah_inner_eq_fderiv_iff (u : ι → (∀ j, A j) → ℝ)
    {x : Weights ι A} (hx : x ∈ interiorSimplexWeights) (i : ι) (g : A i → ℝ) :
    (∀ z : A i → ℝ, ∑ a : A i, z a = 0 →
      ∑ a : A i, g a * z a / x i a =
        fderiv ℝ (fun y_i : A i → ℝ ↦ GameTheory.multilinearPayoff u i (Function.update x i y_i))
          (x i) z) ↔
      ∃ c : ℝ, ∀ a : A i, g a = x i a * (payoffField u x i a + c) := by
  have hx_pos : ∀ a : A i, 0 < x i a := (mem_interiorSimplexWeights_iff.mp hx i).1
  have hne : Nonempty (A i) := by
    by_contra hne'
    have h0 : ∑ a : A i, x i a = 0 := Finset.sum_eq_zero fun a _ ↦ (hne' ⟨a⟩).elim
    linarith [(mem_interiorSimplexWeights_iff.mp hx i).2]
  constructor
  · intro hg
    let a₀ : A i := Classical.arbitrary (A i)
    refine ⟨g a₀ / x i a₀ - payoffField u x i a₀, fun a ↦ ?_⟩
    let z : A i → ℝ := Pi.single a 1 - Pi.single a₀ 1
    have hz_sum : ∑ b : A i, z b = 0 := by
      simp [z, Finset.sum_sub_distrib]
    have hgz := hg z hz_sum
    rw [fderiv_multilinearPayoff_update_apply] at hgz
    have hsum_single (f : A i → ℝ) : ∑ b : A i, f b * z b = f a - f a₀ := by
      have hexp : (∑ b : A i, f b * z b) =
          (∑ b : A i, f b * (Pi.single a (1 : ℝ) : A i → ℝ) b) -
            ∑ b : A i, f b * (Pi.single a₀ (1 : ℝ) : A i → ℝ) b := by
        simp only [z, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have hsing (c : A i) :
          ∑ b : A i, f b * (Pi.single c (1 : ℝ) : A i → ℝ) b = f c := by
        rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hbc; simp [Pi.single_eq_of_ne hbc]
        · intro hmem; exact (hmem (Finset.mem_univ c)).elim
      rw [hexp, hsing a, hsing a₀]
    have hlhs : (∑ b : A i, g b * z b / x i b) = g a / x i a - g a₀ / x i a₀ := by
      simpa only [div_eq_mul_inv, mul_right_comm] using hsum_single (fun b ↦ g b / x i b)
    have hrhs : (∑ b : A i, z b * payoffField u x i b) =
        payoffField u x i a - payoffField u x i a₀ := by
      have := hsum_single (fun b ↦ payoffField u x i b)
      simpa only [mul_comm] using this
    rw [hlhs, hrhs] at hgz
    have hxa : x i a ≠ 0 := (hx_pos a).ne'
    have hxa₀ : x i a₀ ≠ 0 := (hx_pos a₀).ne'
    field_simp [hxa, hxa₀] at hgz ⊢
    linarith
  · rintro ⟨c, hc⟩ z hz
    rw [fderiv_multilinearPayoff_update_apply]
    have hsum : (∑ a : A i, g a * z a / x i a) =
        ∑ a : A i, (z a * payoffField u x i a + c * z a) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hxa : x i a ≠ 0 := (hx_pos a).ne'
      rw [hc a]
      field_simp [hxa]
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero]

/-- **Proposition `prop:rep-Shah` (full coordinates)** (`Body/Decomposition.tex:247-256`,
`App-RD.tex:100-159`): for every interior mixed strategy profile `x`, player `i`'s replicator vector
field `repField u x i` is the unique individual Shahshahani payoff gradient of `u_i` at `x`. -/
theorem isIndividualShahGradient_iff_repField (u : ι → (∀ j, A j) → ℝ)
    {x : Weights ι A} (hx : x ∈ interiorSimplexWeights) (i : ι) (g : A i → ℝ) :
    IsIndividualShahGradient u x i g ↔ g = repField u x i := by
  have hsum_x : ∑ a : A i, x i a = 1 := (mem_interiorSimplexWeights_iff.mp hx i).2
  constructor
  · rintro ⟨hg_sum, hg_inner⟩
    obtain ⟨c, hc⟩ := (tangent_shah_inner_eq_fderiv_iff u hx i g).mp hg_inner
    have hc_val : c = - ∑ b : A i, x i b * payoffField u x i b := by
      have h0 : ∑ a : A i, x i a * (payoffField u x i a + c) = 0 := by
        simpa only [← hc] using hg_sum
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_x, one_mul] at h0
      linarith
    ext a
    rw [hc a, hc_val, repField_apply]
    ring
  · intro h
    subst h
    refine ⟨sum_repField_eq_zero u (fun j ↦ (mem_interiorSimplexWeights_iff.mp hx j).2) i, ?_⟩
    refine (tangent_shah_inner_eq_fderiv_iff u hx i (repField u x i)).mpr ?_
    refine ⟨- ∑ b : A i, x i b * payoffField u x i b, fun a ↦ ?_⟩
    rw [repField_apply]
    ring

theorem repField_isIndividualShahGradient (u : ι → (∀ j, A j) → ℝ)
    {x : Weights ι A} (hx : x ∈ interiorSimplexWeights) (i : ι) :
    IsIndividualShahGradient u x i (repField u x i) :=
  (isIndividualShahGradient_iff_repField u hx i (repField u x i)).mpr rfl

omit [∀ i, DecidableEq (A i)] in
theorem existsUnique_isIndividualShahGradient (u : ι → (∀ j, A j) → ℝ)
    {x : Weights ι A} (hx : x ∈ interiorSimplexWeights) (i : ι) :
    ∃! g : A i → ℝ, IsIndividualShahGradient u x i g := by
  classical
  exact ⟨repField u x i, repField_isIndividualShahGradient u hx i,
    fun g hg ↦ (isIndividualShahGradient_iff_repField u hx i g).mp hg⟩

end FullShahGradients

section EffectiveRepGradient

open Bundle TauCeti.Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

theorem effProdShahInvMatrix_mulVec_effPayoffField (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) (i : ι) (μ : EffAction A a₀ i) :
    (effProdShahInvMatrix a₀ xe *ᵥ fun q : Σ j, EffAction A a₀ j ↦
        effPayoffField u a₀ xe q.1 q.2) ⟨i, μ⟩ =
      effRepField u a₀ xe i μ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp only [effProdShahInvMatrix_apply_eq, effShahInvMatrix_apply,
      sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, mul_assoc, ← Finset.mul_sum, effRepField_apply]
    ring
  · intro j hj
    exact Finset.sum_eq_zero fun ν _ ↦ by
      rw [effProdShahInvMatrix_apply_ne _ _ hj.symm, zero_mul]

/-- Coordinate matrix gradient formula on any Riemannian manifold `(openCornerWeights a₀, g)`
over `EffWeights A a₀`. -/
theorem coord_mgradient_effWeights_eq_inv_mulVec (a₀ : ∀ i, A i)
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, EffWeights A a₀) ⊤ (EffWeights A a₀)
      (fun xe : openCornerWeights a₀ ↦ TangentSpace 𝓘(ℝ, EffWeights A a₀) xe)}
    {G Ginv : EffWeights A a₀ → Matrix (Σ i, EffAction A a₀ i) (Σ i, EffAction A a₀ i) ℝ}
    (x : TauCeti.WithMetric g)
    (hg : ∀ v w : TangentSpace 𝓘(ℝ, EffWeights A a₀) x.ofWithMetric,
      g.inner x.ofWithMetric v w =
        let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : EffWeights A a₀)
          (tangentSpaceOpenEquiv x.ofWithMetric v)
        let w' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : EffWeights A a₀)
          (tangentSpaceOpenEquiv x.ofWithMetric w)
        ∑ p : Σ i, EffAction A a₀ i, ∑ q : Σ i, EffAction A a₀ i,
          G x.ofWithMetric.1 p q * v' p.1 p.2 * w' q.1 q.2)
    (hGinv : Ginv x.ofWithMetric.1 * G x.ofWithMetric.1 = 1)
    {f : EffWeights A a₀ → ℝ} {df : EffWeights A a₀}
    (hf : HasFDerivAt f
      (∑ i : ι, ∑ ν : EffAction A a₀ i, df i ν •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) ν).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ EffAction A a₀ j → ℝ) i)))
      x.ofWithMetric.1)
    (i : ι) (μ : EffAction A a₀ i) :
    let fM : TauCeti.WithMetric g → ℝ := fun z ↦ f z.ofWithMetric.1
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : EffWeights A a₀)
      (tangentSpaceOpenEquiv x.ofWithMetric
        (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀) TauCeti.WithMetric.ofWithMetric x
          (mgradient 𝓘(ℝ, EffWeights A a₀) fM x)))) i μ =
      (Ginv x.ofWithMetric.1 *ᵥ fun q : Σ j, EffAction A a₀ j ↦ df q.1 q.2) ⟨i, μ⟩ := by
  let fM : TauCeti.WithMetric g → ℝ := fun z ↦ f z.ofWithMetric.1
  let e : TangentSpace 𝓘(ℝ, EffWeights A a₀) x.ofWithMetric ≃L[ℝ] EffWeights A a₀ :=
    (tangentSpaceOpenEquiv x.ofWithMetric).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : EffWeights A a₀))
  let gr : EffWeights A a₀ :=
    e (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀) TauCeti.WithMetric.ofWithMetric x
      (mgradient 𝓘(ℝ, EffWeights A a₀) fM x))
  have hsub : MDifferentiableAt 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀)
      (Subtype.val : openCornerWeights a₀ → EffWeights A a₀) x.ofWithMetric :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero x.ofWithMetric
  have hrow : ∀ q : Σ j, EffAction A a₀ j,
      ∑ r : Σ k, EffAction A a₀ k, G x.ofWithMetric.1 r q * gr r.1 r.2 = df q.1 q.2 := by
    rintro ⟨j, ν⟩
    let w₀ : TangentSpace 𝓘(ℝ, EffWeights A a₀) x.ofWithMetric := e.symm (effBasisVec a₀ j ν)
    let w : TangentSpace 𝓘(ℝ, EffWeights A a₀) x :=
      mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀) (TauCeti.WithMetric.toWithMetric g)
        x.ofWithMetric w₀
    have hw_push :
        mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀) TauCeti.WithMetric.ofWithMetric x w =
          w₀ := by
      have hx : x = TauCeti.WithMetric.toWithMetric g x.ofWithMetric := rfl
      rw [hx]
      exact TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x.ofWithMetric w₀
    have hw₀ : e w₀ = effBasisVec a₀ j ν := e.apply_symm_apply _
    have hderiv : mvfderiv 𝓘(ℝ, EffWeights A a₀) fM x w = df j ν := by
      have hfM : fM = (f ∘ Subtype.val) ∘ TauCeti.WithMetric.ofWithMetric := rfl
      rw [hfM, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply, hw_push,
        mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply x.ofWithMetric
        hf.differentiableAt.mdifferentiableAt hsub w₀, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
        TauCeti.mvfderiv_eq_fderiv_apply, hf.fderiv]
      change (∑ k : ι, ∑ ρ : EffAction A a₀ k, df k ρ •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ k ↦ ℝ) ρ).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ EffAction A a₀ j → ℝ) k)))
          (e w₀) = df j ν
      rw [hw₀]
      simp only [sum_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, effBasisVec_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single ν]
        · simp
        · intro ρ _ hρν; simp [Pi.single_eq_of_ne hρν]
        · intro hmem; exact (hmem (Finset.mem_univ ν)).elim
      · intro k _ hkj; exact Finset.sum_eq_zero fun ρ _ ↦ by simp [Pi.single_eq_of_ne hkj]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    have hinner : g.inner x.ofWithMetric
        (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀) TauCeti.WithMetric.ofWithMetric x
          (mgradient 𝓘(ℝ, EffWeights A a₀) fM x)) w₀ = df j ν := by
      rw [← hw_push, ← TauCeti.WithMetric.inner_def x (mgradient 𝓘(ℝ, EffWeights A a₀) fM x) w,
        inner_mgradient, hderiv]
    have hlhs : g.inner x.ofWithMetric
        (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀) TauCeti.WithMetric.ofWithMetric x
          (mgradient 𝓘(ℝ, EffWeights A a₀) fM x)) w₀ =
        ∑ r : Σ k, EffAction A a₀ k, G x.ofWithMetric.1 r ⟨j, ν⟩ * gr r.1 r.2 := by
      rw [hg]
      change ∑ r : Σ k, EffAction A a₀ k, ∑ s : Σ l, EffAction A a₀ l,
          G x.ofWithMetric.1 r s * gr r.1 r.2 * (e w₀) s.1 s.2 = _
      rw [hw₀]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fintype.sum_sigma, Fintype.sum_eq_single j]
      · rw [Finset.sum_eq_single ν]
        · simp [effBasisVec_apply, mul_comm]
        · intro ρ _ hρν; simp [effBasisVec_apply, Pi.single_eq_of_ne hρν]
        · intro hmem; exact (hmem (Finset.mem_univ ν)).elim
      · intro k hkj
        exact Finset.sum_eq_zero fun ρ _ ↦ by simp [effBasisVec_apply, Pi.single_eq_of_ne hkj]
    exact hlhs.symm.trans hinner
  have hsymm : ∀ r q : Σ k, EffAction A a₀ k, G x.ofWithMetric.1 r q = G x.ofWithMetric.1 q r := by
    rintro ⟨k, ρ⟩ ⟨l, σ⟩
    have heq := g.symm x.ofWithMetric (e.symm (effBasisVec a₀ k ρ)) (e.symm (effBasisVec a₀ l σ))
    rw [hg, hg] at heq
    have hk : e (e.symm (effBasisVec a₀ k ρ)) = effBasisVec a₀ k ρ := e.apply_symm_apply _
    have hl : e (e.symm (effBasisVec a₀ l σ)) = effBasisVec a₀ l σ := e.apply_symm_apply _
    change (∑ a : Σ m, EffAction A a₀ m, ∑ b : Σ m, EffAction A a₀ m,
        G x.ofWithMetric.1 a b * e (e.symm (effBasisVec a₀ k ρ)) a.1 a.2 *
          e (e.symm (effBasisVec a₀ l σ)) b.1 b.2) =
      ∑ a : Σ m, EffAction A a₀ m, ∑ b : Σ m, EffAction A a₀ m,
        G x.ofWithMetric.1 a b * e (e.symm (effBasisVec a₀ l σ)) a.1 a.2 *
          e (e.symm (effBasisVec a₀ k ρ)) b.1 b.2 at heq
    rw [hk, hl] at heq
    have heval (m : ι) (τ : EffAction A a₀ m) (s : Σ n, EffAction A a₀ n) :
        effBasisVec a₀ m τ s.1 s.2 = if s = ⟨m, τ⟩ then (1 : ℝ) else 0 := by
      rcases s with ⟨n, υ⟩
      by_cases hnm : n = m
      · subst hnm
        by_cases hυτ : υ = τ
        · subst hυτ; simp [effBasisVec_apply]
        · simp [effBasisVec_apply, hυτ]
      · simp [effBasisVec_apply, hnm]
    simpa [heval] using heq
  have hGmul : ∀ q : Σ j, EffAction A a₀ j,
      (G x.ofWithMetric.1 *ᵥ fun r : Σ k, EffAction A a₀ k ↦ gr r.1 r.2) q = df q.1 q.2 := by
    intro q
    calc
      (G x.ofWithMetric.1 *ᵥ fun r : Σ k, EffAction A a₀ k ↦ gr r.1 r.2) q
          = ∑ r : Σ k, EffAction A a₀ k, G x.ofWithMetric.1 q r * gr r.1 r.2 := rfl
      _ = ∑ r : Σ k, EffAction A a₀ k, G x.ofWithMetric.1 r q * gr r.1 r.2 :=
            Finset.sum_congr rfl fun r _ ↦ by rw [hsymm q r]
      _ = df q.1 q.2 := hrow q
  have hinv : Ginv x.ofWithMetric.1 *ᵥ
      (G x.ofWithMetric.1 *ᵥ fun r : Σ k, EffAction A a₀ k ↦ gr r.1 r.2) =
      Ginv x.ofWithMetric.1 *ᵥ fun q : Σ j, EffAction A a₀ j ↦ df q.1 q.2 :=
    congrArg (Ginv x.ofWithMetric.1 *ᵥ ·) (funext hGmul)
  rw [Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec] at hinv
  exact congrFun hinv ⟨i, μ⟩

/-- **Alternative effective-coordinate proof of `prop:rep-Shah`** (`App-RD.tex:162-187`):
in `TauCeti.WithMetric (effShahMetric (A i) (a₀ i))`, the coordinate vector of the Riemannian
gradient of player `i`'s effective unilateral payoff `effFun a₀ (multilinearPayoff u i)` at `xe`
equals the effective replicator field `effRepField u a₀ xe i`. -/
theorem coord_mgradient_effPayoff_eq_effRepField (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {xe : EffWeights A a₀} (hxe : xe ∈ openCornerOfCube a₀) (i : ι) (μ : EffAction A a₀ i) :
    let xe_i : openCornerFactor (A i) (a₀ i) := ⟨xe i, (mem_openCornerOfCube_iff a₀).mp hxe i⟩
    let z : TauCeti.WithMetric (effShahMetric (A i) (a₀ i)) :=
      TauCeti.WithMetric.toWithMetric _ xe_i
    let u_eff : TauCeti.WithMetric (effShahMetric (A i) (a₀ i)) → ℝ :=
      fun w ↦ effFun a₀ (GameTheory.multilinearPayoff u i) (Function.update xe i w.ofWithMetric.1)
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe_i : EffFactor (A i) (a₀ i) → ℝ)
      (tangentSpaceOpenEquiv xe_i
        (mfderiv 𝓘(ℝ, EffFactor (A i) (a₀ i) → ℝ) 𝓘(ℝ, EffFactor (A i) (a₀ i) → ℝ)
          TauCeti.WithMetric.ofWithMetric z
          (mgradient 𝓘(ℝ, EffFactor (A i) (a₀ i) → ℝ) u_eff z)))) μ =
      effRepField u a₀ xe i μ := by
  intro xe_i z u_eff
  let f : (EffFactor (A i) (a₀ i) → ℝ) → ℝ :=
    fun ye ↦ effFun a₀ (GameTheory.multilinearPayoff u i) (Function.update xe i ye)
  have hf_lin : HasFDerivAt f
      (∑ ν : EffAction A a₀ i, effPayoffField u a₀ xe i ν •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffFactor (A i) (a₀ i) ↦ ℝ) ν)
      (xe i) := by
    have heq_f : f = fun ye ↦
        effFun a₀ (GameTheory.multilinearPayoff u i) (Function.update xe i 0) +
          ∑ ν : EffAction A a₀ i, ye ν * effPayoffField u a₀ xe i ν := by
      ext ye
      have hupd : iotaZero a₀ (Function.update xe i ye) =
          Function.update (iotaZero a₀ xe) i (iotaZero a₀ (Function.update xe i ye) i) := by
        ext j a
        by_cases hji : j = i
        · subst hji; simp
        · by_cases ha : a = a₀ j
          · subst ha; simp [Function.update_of_ne hji]
          · simp [Function.update_of_ne hji, ha]
      have hupd0 : iotaZero a₀ (Function.update xe i 0) =
          Function.update (iotaZero a₀ xe) i (iotaZero a₀ (Function.update xe i 0) i) := by
        ext j a
        by_cases hji : j = i
        · subst hji; simp
        · by_cases ha : a = a₀ j
          · subst ha; simp [Function.update_of_ne hji]
          · simp [Function.update_of_ne hji, ha]
      simp only [f, effFun_apply]
      rw [hupd, hupd0, multilinearPayoff_update_eq_sum_payoffField,
        multilinearPayoff_update_eq_sum_payoffField,
        sum_eq_base_add_sum_eff a₀ i, sum_eq_base_add_sum_eff a₀ i,
        iotaZero_apply_base, iotaZero_apply_base]
      have hsum_eff (w : EffAction A a₀ i → ℝ) :
          (∑ ν : EffAction A a₀ i,
            iotaZero a₀ (Function.update xe i w) i ν.1 * payoffField u (iotaZero a₀ xe) i ν.1) =
          ∑ ν : EffAction A a₀ i, w ν * payoffField u (iotaZero a₀ xe) i ν.1 :=
        Finset.sum_congr rfl fun ν _ ↦ by rw [iotaZero_apply_eff, Function.update_self]
      have hsum_upd (w : EffAction A a₀ i → ℝ) :
          (∑ ν : EffAction A a₀ i, Function.update xe i w i ν) = ∑ ν : EffAction A a₀ i, w ν :=
        Finset.sum_congr rfl fun ν _ ↦ congrFun (Function.update_self i w xe) ν
      rw [hsum_eff ye, hsum_eff 0, hsum_upd ye, hsum_upd 0]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, one_mul, add_zero,
        effPayoffField_apply]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [heq_f]
    have hsum_fd : HasFDerivAt
        (fun ye : EffFactor (A i) (a₀ i) → ℝ ↦
          ∑ ν : EffAction A a₀ i, ye ν * effPayoffField u a₀ xe i ν)
        (∑ ν : EffAction A a₀ i, effPayoffField u a₀ xe i ν •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffFactor (A i) (a₀ i) ↦ ℝ) ν)
        (xe i) := by
      refine HasFDerivAt.fun_sum fun ν _ ↦ ?_
      have hproj : HasFDerivAt (fun ye : EffFactor (A i) (a₀ i) → ℝ ↦ ye ν)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffFactor (A i) (a₀ i) ↦ ℝ) ν)
          (xe i) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffFactor (A i) (a₀ i) ↦ ℝ) ν).hasFDerivAt
      exact (hproj.mul_const (effPayoffField u a₀ xe i ν)).congr_fderiv (by
        ext v; simp [smul_eq_mul, mul_comm])
    exact ((hasFDerivAt_const _ (xe i)).add hsum_fd).congr_fderiv (by simp)
  have hx_ne : ∀ ν : EffFactor (A i) (a₀ i), xe i ν ≠ 0 :=
    fun ν ↦ ((mem_openCornerOfCube_iff a₀).mp hxe i).1 ν |>.ne'
  have hx0 : 1 - ∑ ρ : EffFactor (A i) (a₀ i), xe i ρ ≠ 0 :=
    sub_pos.mpr ((mem_openCornerOfCube_iff a₀).mp hxe i).2 |>.ne'
  have hcoord := coord_mgradient_eq_inv_mulVec (κ := EffFactor (A i) (a₀ i))
    (U := openCornerFactor (A i) (a₀ i)) (g := effShahMetric (A i) (a₀ i))
    (G := effShahMatrix (a₀ i)) (Ginv := effShahInvMatrix (a₀ i)) z
    (effShahMetric_inner_eq_matrix (a₀ i) xe_i)
    (effShahInvMatrix_mul (a₀ i) hx_ne hx0)
    hf_lin μ
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe_i : EffFactor (A i) (a₀ i) → ℝ)
      (tangentSpaceOpenEquiv xe_i
        (mfderiv 𝓘(ℝ, EffFactor (A i) (a₀ i) → ℝ) 𝓘(ℝ, EffFactor (A i) (a₀ i) → ℝ)
          TauCeti.WithMetric.ofWithMetric z
          (mgradient 𝓘(ℝ, EffFactor (A i) (a₀ i) → ℝ) (fun w ↦ f w.ofWithMetric.1) z)))) μ = _
  rw [hcoord, Matrix.mulVec, dotProduct]
  simp only [effShahInvMatrix_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum, effRepField_apply]
  dsimp only [z, xe_i]
  ring

end EffectiveRepGradient

end Papers.arxiv_2405_07224
