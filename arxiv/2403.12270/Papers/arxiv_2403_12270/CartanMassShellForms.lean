module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow
public import Papers.arxiv_2403_12270.LocalSynchronousFrame

import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Fréchet Exterior & Lie Derivatives, Cartan's Magic Formula, and Mass-Shell Form Conservation

This module develops genuine differential-form calculus for `arXiv:2403.12270v2` (Section 3.1,
Proposition 11, Corollary 12, and Section 3.2 Eq. (13)) using Mathlib's Fréchet exterior
derivative `extDeriv` (`Mathlib.Analysis.Calculus.DifferentialForm.Basic`):

1. **Genuine Fréchet interior product & Lie derivative on differential forms**:
   `interiorForm` (`(X ⌟ ω)_x = (ω x).curryLeft (X x)`) and `lieDerivForm`
   (`(𝓛_X ω)_x(v) = (Dω_x(X_x))(v) + ∑_i ω_x(v[i ↦ DX_x(v_i)])`), proved equal to the flow
   pullback derivative `(d/dt)|_{t=0} (Φ_t^* ω)(x)` (`hasDerivAt_flow_pullback_eq_lieDerivForm`)
   and satisfying **Cartan's magic formula**
   `lieDerivForm X ω x = (extDeriv ω x).curryLeft (X x) + extDeriv (interiorForm X ω) x`
   (`lieDerivForm_eq_cartan`).
2. **Chart tautological 1-form `α` & Levi-Civita symplectic 2-form `dα`**:
   `chartTautologicalOneForm` (`α_{(z, V)}(dz, dV) = G_z(V, dz)`) and `chartSymplecticTwoForm`
   (`(dα)_{(z, V)}((dz₀, dV₀), (dz₁, dV₁)) = G_z(dV₀ + Γ_z(dz₀, V), dz₁) -
   G_z(dV₁ + Γ_z(dz₁, V), dz₀)`), proving `extDeriv (chartTautologicalOneForm g x₀) =
   chartSymplecticTwoForm g x₀` from Levi-Civita metric compatibility and torsion-freeness
   (`extDeriv_chartTautologicalOneForm`).
3. **Unconditional mass-shell Cartan conservation & tube exterior identity (Eq. (13))**:
   On the smooth `(2n + 1)`-dimensional local mass-shell chart `U_z × (Fin n → ℝ)` around any
   interior point `x₀ ∈ M`, pulling back `α` and `dα` along `ι_m(z, w) = (z, V(z, w))` yields
   `α_m`, `dα_m = extDeriv α_m`, `vol_m`, and `ω_m = L_m ⌟ vol_m`, proving unconditionally (with
   zero uninterpreted operators or axiom binders):
   - `lieDerivForm L_m α_m = 0`,
   - `extDeriv vol_m = 0` and `lieDerivForm L_m vol_m = 0`,
   - `extDeriv ω_m = 0` and `lieDerivForm L_m ω_m = 0` (Corollary 12),
   - `extDeriv (F • ω_m) = lieDerivForm L_m (F • vol_m) = (L_m F) • vol_m` (Eq. (13)).

## Main declarations

* `Papers.«arxiv-2403.12270».interiorForm`,
  `Papers.«arxiv-2403.12270».lieDerivForm`,
  `Papers.«arxiv-2403.12270».hasDerivAt_flow_pullback_eq_lieDerivForm`,
  `Papers.«arxiv-2403.12270».lieDerivForm_eq_cartan`
* `Papers.«arxiv-2403.12270».chartTautologicalOneForm`,
  `Papers.«arxiv-2403.12270».chartSymplecticTwoForm`,
  `Papers.«arxiv-2403.12270».extDeriv_chartTautologicalOneForm`
* `Papers.«arxiv-2403.12270».exists_local_massShell_cartan_conservation`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v2`, Sections 3.1 & 3.2, lines
  607–718).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix

namespace Papers.arxiv_2403_12270

/-! ### 1. Fréchet Interior Product, Lie Derivative, and Cartan's Magic Formula -/

section CartanCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Top-degree vanishing: any continuous alternating `m`-form on a finite-dimensional real normed
space `W` with `Module.finrank ℝ W < m` vanishes identically. -/
theorem continuousAlternatingMap_eq_zero_of_finrank_lt
    [FiniteDimensional ℝ V] {m : ℕ} (hdim : Module.finrank ℝ V < m)
    (η : V [⋀^Fin m]→L[ℝ] ℝ) : η = 0 := by
  ext v
  have hlin : η.toAlternatingMap = 0 :=
    (Module.finBasis ℝ V).ext_alternating fun f hf ↦ by
      have hle := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin] at hle
      omega
  exact DFunLike.congr_fun hlin v

/-- Pointwise reindexing of a continuous alternating form along `σ : Fin k ≃ Fin l`. -/
@[expose] def reindexFormAux {k l : ℕ}
    (σ : Fin k ≃ Fin l) (φ : V [⋀^Fin k]→L[ℝ] ℝ) : V [⋀^Fin l]→L[ℝ] ℝ :=
  { φ.toAlternatingMap.domDomCongr σ with
    toContinuousMultilinearMap := φ.toContinuousMultilinearMap.domDomCongr σ }

@[simp]
theorem reindexFormAux_apply {k l : ℕ}
    (σ : Fin k ≃ Fin l) (φ : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin l → V) :
    reindexFormAux σ φ v = φ (v ∘ σ) :=
  rfl

private theorem reindexFormAux_norm_le {k l : ℕ}
    (σ : Fin k ≃ Fin l) (φ : V [⋀^Fin k]→L[ℝ] ℝ) :
    ‖reindexFormAux σ φ‖ ≤ ‖φ‖ := by
  refine (reindexFormAux σ φ).opNorm_le_bound (norm_nonneg φ) fun v ↦ ?_
  rw [reindexFormAux_apply]
  refine (φ.le_opNorm (v ∘ σ)).trans (le_of_eq ?_)
  congr 1
  exact Equiv.prod_comp σ fun i ↦ ‖v i‖

/-- Reindex a continuous alternating form along an equivalence `σ : Fin k ≃ Fin l`. -/
@[expose] def reindexForm {k l : ℕ}
    (σ : Fin k ≃ Fin l) : (V [⋀^Fin k]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (V [⋀^Fin l]→L[ℝ] ℝ) where
  toFun := reindexFormAux σ
  invFun := reindexFormAux σ.symm
  left_inv φ := by
    ext v
    simp only [reindexFormAux_apply]
    congr 1; ext i; simp
  right_inv ψ := by
    ext v
    simp only [reindexFormAux_apply]
    congr 1; ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' φ := by
    refine le_antisymm (reindexFormAux_norm_le σ φ) ?_
    have hback : reindexFormAux σ.symm (reindexFormAux σ φ) = φ := by
      ext v; simp only [reindexFormAux_apply]; congr 1; ext i; simp
    calc ‖φ‖ = ‖reindexFormAux σ.symm (reindexFormAux σ φ)‖ := by rw [hback]
      _ ≤ ‖reindexFormAux σ φ‖ := reindexFormAux_norm_le σ.symm (reindexFormAux σ φ)

@[simp]
theorem reindexForm_apply {k l : ℕ}
    (σ : Fin k ≃ Fin l) (φ : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin l → V) :
    reindexForm σ φ v = φ (v ∘ σ) :=
  rfl

/-- Pointwise interior product `(X ⌟ η)_x = (η x).curryLeft (X x)` of a vector field `X : V → V`
with a continuous differential `(r + 1)`-form `η : V → V [⋀^Fin (r + 1)]→L[ℝ] ℝ`. -/
@[expose] def interiorForm {r : ℕ}
    (X : V → V) (η : V → V [⋀^Fin (r + 1)]→L[ℝ] ℝ) (x : V) : V [⋀^Fin r]→L[ℝ] ℝ :=
  (η x).curryLeft (X x)

@[simp]
theorem interiorForm_apply {r : ℕ}
    (X : V → V) (η : V → V [⋀^Fin (r + 1)]→L[ℝ] ℝ) (x : V) (v : Fin r → V) :
    interiorForm X η x v = η x (Matrix.vecCons (X x) v) :=
  rfl

@[simp]
theorem interiorForm_self {r : ℕ}
    (X : V → V) (η : V → V [⋀^Fin (r + 2)]→L[ℝ] ℝ) (x : V) :
    interiorForm X (interiorForm X η) x = 0 := by
  ext v
  change (η x).toAlternatingMap.curryLeft (X x) (Matrix.vecCons (X x) v) = 0
  exact DFunLike.congr_fun ((η x).toAlternatingMap.curryLeft_same (X x)) v

theorem differentiableAt_interiorForm {r : ℕ} {X : V → V}
    {η : V → V [⋀^Fin (r + 1)]→L[ℝ] ℝ} {x : V}
    (hX : DifferentiableAt ℝ X x) (hη : DifferentiableAt ℝ η x) :
    DifferentiableAt ℝ (interiorForm X η) x := by
  let L :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℝ) (n := r)).toContinuousLinearMap
  have heq : interiorForm X η = fun y ↦ (L (η y)) (X y) := rfl
  rw [heq]
  exact (L.differentiableAt.comp x hη).clm_apply hX

theorem contDiffOn_interiorForm {r : ℕ} {k : WithTop ℕ∞} {X : V → V}
    {η : V → V [⋀^Fin (r + 1)]→L[ℝ] ℝ} {s : Set V}
    (hX : ContDiffOn ℝ k X s) (hη : ContDiffOn ℝ k η s) :
    ContDiffOn ℝ k (interiorForm X η) s := by
  let L :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℝ) (n := r)).toContinuousLinearMap
  exact (L.contDiff.comp_contDiffOn hη).clm_apply hX

/-- Genuine Fréchet Lie derivative `(𝓛_X η)_x ∈ V [⋀^Fin r]→L[ℝ] ℝ` of a differential `r`-form
`η : V → V [⋀^Fin r]→L[ℝ] ℝ` along a vector field `X : V → V`:
`(𝓛_X η)_x(v) = (fderiv ℝ η x (X x))(v) + ∑_{i : Fin r} η_x(v[i ↦ fderiv ℝ X x (v i)])`. -/
@[expose] def lieDerivForm {r : ℕ}
    (X : V → V) (η : V → V [⋀^Fin r]→L[ℝ] ℝ) (x : V) : V [⋀^Fin r]→L[ℝ] ℝ :=
  fderiv ℝ η x (X x) +
    (η x).fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ V) (fderiv ℝ X x)

theorem lieDerivForm_apply {r : ℕ}
    (X : V → V) (η : V → V [⋀^Fin r]→L[ℝ] ℝ) (x : V) (v : Fin r → V) :
    lieDerivForm X η x v =
      fderiv ℝ η x (X x) v +
        ∑ i : Fin r, η x (Function.update v i (fderiv ℝ X x (v i))) := by
  simp only [lieDerivForm, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- **Flow-pullback characterization of `lieDerivForm`**:
If `Φ : ℝ → V → V` is a smooth family with `Φ 0 x = x`, `fderiv ℝ (Φ 0) x = id`,
`HasDerivAt (fun t ↦ Φ t x) (X x) 0`, and `HasDerivAt (fun t ↦ fderiv ℝ (Φ t) x) (fderiv ℝ X x) 0`,
then the time-`0` derivative of `(Φ_t^* η)(x)` equals `lieDerivForm X η x`. -/
theorem hasDerivAt_flow_pullback_eq_lieDerivForm {r : ℕ}
    {Φ : ℝ → V → V} {X : V → V} {η : V → V [⋀^Fin r]→L[ℝ] ℝ} {x : V}
    (hΦ0 : Φ 0 x = x)
    (hdΦ0 : fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ V)
    (hX_t : HasDerivAt (fun t ↦ Φ t x) (X x) 0)
    (hdX_t : HasDerivAt (fun t ↦ fderiv ℝ (Φ t) x) (fderiv ℝ X x) 0)
    (hη : DifferentiableAt ℝ η x) :
    HasDerivAt
      (fun t ↦ (η (Φ t x)).compContinuousLinearMap (fderiv ℝ (Φ t) x))
      (lieDerivForm X η x) 0 := by
  have hη_at : DifferentiableAt ℝ η (Φ 0 x) := hΦ0.symm ▸ hη
  have hp :=
    (hη_at.hasFDerivAt.comp 0 hX_t.hasFDerivAt).continuousAlternatingMapCompContinuousLinearMap
      hdX_t.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hp.congr_fderiv ?_
  have hid : ((fderiv ℝ η x) (X x)).compContinuousLinearMap (ContinuousLinearMap.id ℝ V) =
      (fderiv ℝ η x) (X x) := by
    ext v; rfl
  ext1
  simp [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, hΦ0, hdΦ0, lieDerivForm, hid]

/-- **Cartan's magic formula (`𝓛_X η = X ⌟ dη + d(X ⌟ η)`)**:
For every differentiable vector field `X : V → V` and differentiable `(r + 1)`-form
`η : V → V [⋀^Fin (r + 1)]→L[ℝ] ℝ` at `x ∈ V`, the Fréchet Lie derivative satisfies
`lieDerivForm X η x = (extDeriv η x).curryLeft (X x) + extDeriv (interiorForm X η) x`. -/
theorem lieDerivForm_eq_cartan {r : ℕ}
    {X : V → V} {η : V → V [⋀^Fin (r + 1)]→L[ℝ] ℝ} {x : V}
    (hX : DifferentiableAt ℝ X x) (hη : DifferentiableAt ℝ η x) :
    lieDerivForm X η x =
      (extDeriv η x).curryLeft (X x) + extDeriv (interiorForm X η) x := by
  have hint_diff : DifferentiableAt ℝ (interiorForm X η) x :=
    differentiableAt_interiorForm hX hη
  ext u
  have he1 := extDeriv_apply hη (Matrix.vecCons (X x) u)
  rw [Fin.sum_univ_succ] at he1
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Matrix.cons_val_zero,
    Fin.val_succ, Matrix.cons_val_succ] at he1
  have hhead : Fin.tail (Matrix.vecCons (X x) u) = u := rfl
  rw [hhead] at he1
  rw [lieDerivForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, he1, extDeriv_apply hint_diff u]
  have h0_eval : fderiv ℝ (fun y ↦ η y u) x (X x) = fderiv ℝ η x (X x) u := by
    have happ := fderiv_continuousAlternatingMap_apply_apply hη
      (fun i ↦ differentiableAt_const (u i)) (X x)
    simpa [fderiv_const] using happ
  have hrem_cons : ∀ j : Fin (r + 1),
      Fin.removeNth j.succ (Matrix.vecCons (X x) u) =
        Matrix.vecCons (X x) (Fin.removeNth j u) := by
    intro j
    ext k
    refine Fin.cases rfl (fun m ↦ ?_) k
    simp only [Matrix.cons_val_succ, Fin.removeNth, Fin.succAbove, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ, Nat.add_lt_add_iff_right]
    split_ifs with h
    · rw [Fin.castSucc_succ]; rfl
    · rfl
  have hterm1 : ∀ j : Fin (r + 1),
      fderiv ℝ (fun y ↦ η y (Fin.removeNth j.succ (Matrix.vecCons (X x) u))) x (u j) =
        fderiv ℝ η x (u j) (Matrix.vecCons (X x) (Fin.removeNth j u)) := by
    intro j
    simp_rw [hrem_cons j]
    have happ := fderiv_continuousAlternatingMap_apply_apply hη
      (fun k ↦ differentiableAt_const (Matrix.vecCons (X x) (Fin.removeNth j u) k)) (u j)
    simpa [fderiv_const] using happ
  have hterm2 : ∀ j : Fin (r + 1),
      fderiv ℝ (fun y ↦ interiorForm X η y (Fin.removeNth j u)) x (u j) =
        fderiv ℝ η x (u j) (Matrix.vecCons (X x) (Fin.removeNth j u)) +
          η x (Matrix.vecCons (fderiv ℝ X x (u j)) (Fin.removeNth j u)) := by
    intro j
    let g_vec : Fin (r + 1) → V → V :=
      fun k y ↦ Matrix.vecCons (X y) (Fin.removeNth j u) k
    have hg_diff : ∀ k : Fin (r + 1), DifferentiableAt ℝ (g_vec k) x := by
      intro k
      refine Fin.cases ?_ (fun m ↦ ?_) k
      · exact hX
      · exact differentiableAt_const (Fin.removeNth j u m)
    have happ := fderiv_continuousAlternatingMap_apply_apply hη hg_diff (u j)
    have hgx : (fun k ↦ g_vec k x) = Matrix.vecCons (X x) (Fin.removeNth j u) := by
      ext k; rfl
    rw [hgx] at happ
    change fderiv ℝ (fun y ↦ η y (fun k ↦ g_vec k y)) x (u j) = _
    rw [happ, Fin.sum_univ_succ]
    congr 1
    have h0_upd :
        Function.update (Matrix.vecCons (X x) (Fin.removeNth j u)) 0
          (fderiv ℝ (g_vec 0) x (u j)) =
        Matrix.vecCons (fderiv ℝ X x (u j)) (Fin.removeNth j u) := by
      ext k
      refine Fin.cases ?_ (fun m ↦ rfl) k
      simp [g_vec]
    have htail0 :
        (∑ m : Fin r,
          η x (Function.update (Matrix.vecCons (X x) (Fin.removeNth j u)) m.succ
            (fderiv ℝ (g_vec m.succ) x (u j)))) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hd0 : fderiv ℝ (g_vec m.succ) x (u j) = 0 := by
        change fderiv ℝ (fun _ : V ↦ Fin.removeNth j u m) x (u j) = 0
        simp
      rw [hd0]
      exact (η x).toAlternatingMap.map_update_zero _ m.succ
    rw [h0_upd, htail0, add_zero]
  rw [h0_eval]
  simp_rw [hterm1, hterm2, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcancel :
      (-1 : ℝ) ^ (j.val + 1) * fderiv ℝ η x (u j) (Matrix.vecCons (X x) (Fin.removeNth j u)) +
        (-1 : ℝ) ^ j.val *
          (fderiv ℝ η x (u j) (Matrix.vecCons (X x) (Fin.removeNth j u)) +
            η x (Matrix.vecCons (fderiv ℝ X x (u j)) (Fin.removeNth j u))) =
      (-1 : ℝ) ^ j.val * η x (Matrix.vecCons (fderiv ℝ X x (u j)) (Fin.removeNth j u)) := by
    rw [pow_succ]; ring
  rw [hcancel]
  have hins := (η x).toAlternatingMap.neg_one_pow_smul_map_insertNth j
    (fderiv ℝ X x (u j)) (Fin.removeNth j u)
  rw [Fin.insertNth_removeNth, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hins
  have hins' : η x (Matrix.vecCons (fderiv ℝ X x (u j)) (Fin.removeNth j u)) =
      (-1 : ℝ) ^ j.val * η x (Function.update u j (fderiv ℝ X x (u j))) := hins.symm
  rw [hins', ← mul_assoc, ← mul_pow]
  norm_num

/-- Scalar Leibniz rule for `lieDerivForm`:
`𝓛_X(F • η)_x = (dF_x(X_x)) • η_x + F(x) • (𝓛_X η)_x`. -/
theorem lieDerivForm_smul {r : ℕ}
    {X : V → V} {F : V → ℝ} {η : V → V [⋀^Fin r]→L[ℝ] ℝ} {x : V}
    (hF : DifferentiableAt ℝ F x) (hη : DifferentiableAt ℝ η x) :
    lieDerivForm X (fun y ↦ F y • η y) x =
      (fderiv ℝ F x (X x)) • η x + F x • lieDerivForm X η x := by
  ext v
  rw [lieDerivForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, lieDerivForm_apply]
  have hd : HasFDerivAt (fun y ↦ F y • η y)
      (F x • fderiv ℝ η x + (fderiv ℝ F x).smulRight (η x)) x :=
    hF.hasFDerivAt.smul hη.hasFDerivAt
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  ring

end CartanCalculus

/-! ### 2. Chart Tautological 1-Form `α` & Levi-Civita Symplectic 2-Form `dα` -/

section ChartSymplecticCalculus

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Chart representation of the tautological `1`-form `α` on `E × E` around `x₀ ∈ M`:
`(chartTautologicalOneForm g x₀ (z, V)) ![ (dz, dV) ] = g.chartMetric x₀ z V dz`. -/
@[expose] def chartTautologicalOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M) (p : E × E) :
    (E × E) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (E × E) ℝ (0 : Fin 1)
    ((g.chartMetric x₀ p.1 p.2).comp (ContinuousLinearMap.fst ℝ E E))

omit [FiniteDimensional ℝ E] in
@[simp]
theorem chartTautologicalOneForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M) (p : E × E)
    (W : Fin 1 → E × E) :
    chartTautologicalOneForm g x₀ p W = g.chartMetric x₀ p.1 p.2 (W 0).1 := by
  simp [chartTautologicalOneForm]

/-- Chart representation of the Sasaki symplectic `2`-form `dα` on `E × E` around `x₀ ∈ M`:
`(chartSymplecticTwoForm g x₀ (z, V)) (W₀, W₁) =
G_z(dV₀ + Γ_z(dz₀, V), dz₁) - G_z(dV₁ + Γ_z(dz₁, V), dz₀)`. -/
@[expose] def chartSymplecticTwoForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M) (p : E × E) :
    (E × E) [⋀^Fin 2]→L[ℝ] ℝ :=
  let Gz := g.chartMetric x₀ p.1
  let K_clm : E × E →L[ℝ] E :=
    ContinuousLinearMap.snd ℝ E E +
      ((chartChristoffelMap g x₀ p.1).flip p.2).comp (ContinuousLinearMap.fst ℝ E E)
  let B : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip
      (ContinuousLinearMap.fst ℝ E E)).comp (Gz.comp K_clm)
  let L_iso : ((E × E) →L[ℝ] ℝ) →L[ℝ] ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  ContinuousAlternatingMap.alternatizeUncurryFin (L_iso ∘L B)

theorem chartSymplecticTwoForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M) (p : E × E)
    (W : Fin 2 → E × E) :
    chartSymplecticTwoForm g x₀ p W =
      g.chartMetric x₀ p.1 ((W 0).2 + chartChristoffelMap g x₀ p.1 (W 0).1 p.2) (W 1).1 -
        g.chartMetric x₀ p.1 ((W 1).2 + chartChristoffelMap g x₀ p.1 (W 1).1 p.2) (W 0).1 := by
  dsimp only [chartSymplecticTwoForm]
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hr0 : Fin.removeNth (0 : Fin 2) W 0 = W 1 := rfl
  have hr1 : Fin.removeNth (1 : Fin 2) W 0 = W 0 := rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousAlternatingMap.ofSubsingletonLIE_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.compL_apply,
    add_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', hr0, hr1]
  ring

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_chartTautologicalOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M)
    {U_z : Set E} (hUz : U_z ⊆ (extChartAt I x₀).target) :
    ContDiffOn ℝ ∞ (chartTautologicalOneForm g x₀) (U_z ×ˢ Set.univ) := by
  let L_iso : ((E × E) →L[ℝ] ℝ) →L[ℝ] ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hG : ContDiffOn ℝ ∞ (fun p : E × E ↦ g.chartMetric x₀ p.1) (U_z ×ˢ Set.univ) :=
    ((g.contDiffOn_chartMetric x₀).mono hUz).comp contDiff_fst.contDiffOn
      (fun _ hp ↦ hp.1)
  have hGv : ContDiffOn ℝ ∞ (fun p : E × E ↦ g.chartMetric x₀ p.1 p.2) (U_z ×ˢ Set.univ) :=
    hG.clm_apply contDiff_snd.contDiffOn
  have hcomp : ContDiffOn ℝ ∞
      (fun p : E × E ↦ (g.chartMetric x₀ p.1 p.2).comp (ContinuousLinearMap.fst ℝ E E))
      (U_z ×ˢ Set.univ) :=
    (((ContinuousLinearMap.compL ℝ (E × E) E ℝ).contDiff.comp_contDiffOn hGv).clm_apply
      contDiffOn_const)
  exact L_iso.contDiff.comp_contDiffOn hcomp

/-- **Fundamental exterior-derivative identity `extDeriv α = dα` on `T M`**:
From Levi-Civita metric compatibility (`DG_z(u)(a, b) = G_z(Γ_z(u, a), b) + G_z(a, Γ_z(u, b))`) and
torsion-freeness (`Γ_z(a, b) = Γ_z(b, a)`), the Fréchet exterior derivative of
`chartTautologicalOneForm g x₀` equals `chartSymplecticTwoForm g x₀` at interior chart points. -/
theorem extDeriv_chartTautologicalOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M)
    {z : E} (hz_tgt : z ∈ (extChartAt I x₀).target) (hz_int : z ∈ interior (Set.range I))
    (V : E) :
    extDeriv (chartTautologicalOneForm g x₀) (z, V) =
      chartSymplecticTwoForm g x₀ (z, V) := by
  set ψ₀ := extChartAt I x₀
  have hy_src : ψ₀.symm z ∈ ψ₀.source := ψ₀.map_target hz_tgt
  have hint_y : ψ₀ (ψ₀.symm z) ∈ interior (Set.range I) := by rwa [ψ₀.right_inv hz_tgt]
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have htarget_nhds : ψ₀.target ∈ 𝓝 z := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hz_int)]
    exact extChartAt_target_mem_nhdsWithin_of_mem hz_tgt
  let D₀ : Set E := interior (ψ₀.target ∩ interior (Set.range I))
  have hz_D₀ : z ∈ D₀ := mem_interior_iff_mem_nhds.mpr
    (Filter.inter_mem htarget_nhds (isOpen_interior.mem_nhds hz_int))
  have hα_smooth : ContDiffOn ℝ ∞ (chartTautologicalOneForm g x₀) (D₀ ×ˢ Set.univ) :=
    contDiffOn_chartTautologicalOneForm g x₀ (interior_subset.trans Set.inter_subset_left)
  have hα_diff : DifferentiableAt ℝ (chartTautologicalOneForm g x₀) (z, V) :=
    (hα_smooth.contDiffAt ((isOpen_interior.prod isOpen_univ).mem_nhds
      ⟨hz_D₀, trivial⟩)).differentiableAt (by simp)
  have hG_diff : DifferentiableAt ℝ (g.chartMetric x₀) z :=
    (((g.contDiffOn_chartMetric x₀).mono
      (interior_subset.trans Set.inter_subset_left)).contDiffAt
      (isOpen_interior.mem_nhds hz_D₀)).differentiableAt (by simp)
  have hΓ_symm : ∀ a b : E,
      chartChristoffelMap g x₀ z a b = chartChristoffelMap g x₀ z b a :=
    christoffelMap_comm ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      (Module.finBasis ℝ E) x₀ hy_src
  have hmc : ∀ u a b : E,
      fderiv ℝ (g.chartMetric x₀) z u a b =
        g.chartMetric x₀ z (chartChristoffelMap g x₀ z u a) b +
          g.chartMetric x₀ z a (chartChristoffelMap g x₀ z u b) := by
    intro u a b
    have hm :=
      (g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible).fderiv_chartMetric_apply
        (Module.finBasis ℝ E) hy_src hint_y u a b
    rw [ψ₀.right_inv hz_tgt] at hm
    change fderiv ℝ (g.chartMetric x₀) z u a b =
      g.chartMetric x₀ z (chartChristoffelMap g x₀ z a u) b +
        g.chartMetric x₀ z a (chartChristoffelMap g x₀ z b u) at hm
    rw [hΓ_symm a u, hΓ_symm b u] at hm
    exact hm
  have heval_deriv : ∀ (u_fix : E) (dW : E × E),
      fderiv ℝ (fun q : E × E ↦ g.chartMetric x₀ q.1 q.2 u_fix) (z, V) dW =
        g.chartMetric x₀ z dW.2 u_fix +
          fderiv ℝ (g.chartMetric x₀) z dW.1 V u_fix := by
    intro u_fix dW
    have h1 : HasFDerivAt (fun q : E × E ↦ g.chartMetric x₀ q.1)
        ((fderiv ℝ (g.chartMetric x₀) z).comp (ContinuousLinearMap.fst ℝ E E)) (z, V) :=
      hG_diff.hasFDerivAt.comp (z, V) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
    have h2 : HasFDerivAt (fun q : E × E ↦ g.chartMetric x₀ q.1 q.2)
        ((g.chartMetric x₀ z).comp (ContinuousLinearMap.snd ℝ E E) +
          ((fderiv ℝ (g.chartMetric x₀) z).comp (ContinuousLinearMap.fst ℝ E E)).flip V)
        (z, V) :=
      h1.clm_apply (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
    have h3 : HasFDerivAt (fun q : E × E ↦ g.chartMetric x₀ q.1 q.2 u_fix)
        ((ContinuousLinearMap.apply ℝ ℝ u_fix).comp
          ((g.chartMetric x₀ z).comp (ContinuousLinearMap.snd ℝ E E) +
            ((fderiv ℝ (g.chartMetric x₀) z).comp (ContinuousLinearMap.fst ℝ E E)).flip V))
        (z, V) :=
      (ContinuousLinearMap.apply ℝ ℝ u_fix).hasFDerivAt.comp (z, V) h2
    rw [h3.fderiv]
    rfl
  ext W
  rw [extDeriv_apply hα_diff W, chartSymplecticTwoForm_apply, Fin.sum_univ_two]
  have hr0 : Fin.removeNth (0 : Fin 2) W 0 = W 1 := rfl
  have hr1 : Fin.removeNth (1 : Fin 2) W 0 = W 0 := rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    chartTautologicalOneForm_apply, hr0, hr1]
  rw [heval_deriv (W 1).1 (W 0), heval_deriv (W 0).1 (W 1),
    hmc (W 0).1 V (W 1).1, hmc (W 1).1 V (W 0).1, hΓ_symm (W 1).1 (W 0).1]
  simp only [map_add, add_apply]
  ring

/-! ### 3. Unconditional Mass-Shell Cartan Conservation & Tube Exterior Identity -/

private theorem extDeriv_wedgePow_eq_zero_of_extDeriv_eq_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set W} (hU : IsOpen U)
    {Ω : W → W [⋀^Fin 2]→L[ℝ] ℝ}
    (hΩ_smooth : ContDiffOn ℝ ∞ Ω U)
    (hdΩ : ∀ q ∈ U, extDeriv Ω q = 0) :
    ∀ (k : ℕ), ContDiffOn ℝ ∞ (fun q ↦ (Ω q).wedgePow k) U ∧
      ∀ q ∈ U, extDeriv (fun p ↦ (Ω p).wedgePow k) q = 0 := by
  intro k
  induction k with
  | zero =>
    have hc : (fun p : W ↦ (Ω p).wedgePow 0) =
        fun _ : W ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) (1 : ℝ) := by
      ext p v
      exact ContinuousAlternatingMap.wedgePow_zero_apply (Ω p) v
    refine ⟨hc ▸ contDiffOn_const, fun q _ ↦ ?_⟩
    ext v
    rw [hc, extDeriv_constOfIsEmpty]
    simp
  | succ k ih =>
    obtain ⟨hpow_sm, hpow_d⟩ := ih
    have hsucc_sm : ContDiffOn ℝ ∞ (fun q ↦ (Ω q).wedgePow (k + 1)) U := by
      simp_rw [ContinuousAlternatingMap.wedgePow_succ]
      exact contDiffOn_const.pairedWedge hpow_sm hΩ_smooth
    refine ⟨hsucc_sm, fun q hq ↦ ?_⟩
    have hpow_diff : DifferentiableAt ℝ (fun p ↦ (Ω p).wedgePow k) q :=
      (hpow_sm.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    have hΩ_diff : DifferentiableAt ℝ Ω q :=
      (hΩ_smooth.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    simp_rw [ContinuousAlternatingMap.wedgePow_succ]
    ext v
    rw [TauCeti.extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ) hpow_diff hΩ_diff v,
      hpow_d q hq, hdΩ q hq, ContinuousAlternatingMap.pairedWedge_zero_left,
      ContinuousAlternatingMap.pairedWedge_zero_right]
    simp

private theorem contDiffAt_chartChristoffelMap_top
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) {z₀ : E} (hz₀ : z₀ ∈ (extChartAt I x₀).target)
    (hint : z₀ ∈ interior (Set.range I)) :
    ContDiffAt ℝ ∞ (chartChristoffelMap g x₀) z₀ := by
  set ψ₀ := extChartAt I x₀
  have htarget_nhds : ψ₀.target ∈ 𝓝 z₀ := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin_of_mem hz₀
  have hU_nhds : ψ₀.target ∩ interior (Set.range I) ∈ 𝓝 z₀ :=
    Filter.inter_mem htarget_nhds (isOpen_interior.mem_nhds hint)
  have hG_cd : ContDiffAt ℝ ∞ (g.chartMetric x₀) z₀ :=
    (g.contDiffOn_chartMetric x₀ z₀ hz₀).contDiffAt htarget_nhds
  have hsec_cd : ContDiffAt ℝ ∞ (christoffelSecondKind (g.chartMetric x₀)) z₀ :=
    contDiffAt_christoffelSecondKind (m := ∞) (n := ∞) hG_cd (by simp)
      (g.nondegenerate_chartMetric hz₀)
  have hflip_cd :
      ContDiffAt ℝ ∞ (fun z ↦ (christoffelSecondKind (g.chartMetric x₀) z).flip) z₀ :=
    ((ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
      (𝕜 := ℝ)).contDiffAt.comp z₀ hsec_cd
  have hev : (fun z ↦ (christoffelSecondKind (g.chartMetric x₀) z).flip) =ᶠ[𝓝 z₀]
      chartChristoffelMap g x₀ := by
    filter_upwards [hU_nhds] with z ⟨hz, _⟩
    have hy : ψ₀.symm z ∈ ψ₀.source := ψ₀.map_target hz
    have hint_y : ψ₀ (ψ₀.symm z) ∈ interior (Set.range I) := by rwa [ψ₀.right_inv hz]
    ext v u
    simp only [chartChristoffelMap_def, ContinuousLinearMap.flip_apply]
    have hEq :=
      g.isLeviCivitaConnection_leviCivitaConnection.christoffelMap_apply_eq_christoffelSecondKind
        (Module.finBasis ℝ E) hy hint_y v u
    rw [ψ₀.right_inv hz] at hEq
    exact hEq.symm
  exact hflip_cd.congr_of_eventuallyEq hev.symm

/-- Normalization constant `c_m = (-1)^{\binom{1+n}{2}} / (n! m)` in
`vol_m = c_m α_m ∧ (dα_m)^n` (Proposition 11, `main.tex:633`). -/
@[expose] def massShellVolumeConst (n : ℕ) (m : ℝ) : ℝ :=
  (-1 : ℝ) ^ (Nat.choose (1 + n) 2) / ((Nat.factorial n : ℝ) * m)

theorem massShellVolumeConst_def (n : ℕ) (m : ℝ) :
    massShellVolumeConst n m =
      (-1 : ℝ) ^ (Nat.choose (1 + n) 2) / ((Nat.factorial n : ℝ) * m) :=
  rfl

private theorem cartan_dalpha_wedgePow_ne_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {x₀ : M}
    {U_z : Set E} (hUz_open : IsOpen U_z) (hUz_tgt : U_z ⊆ (extChartAt I x₀).target)
    (E_z : Fin (1 + n) → E → E)
    {ι_m : E × (Fin n → ℝ) → E × E}
    (hι_smooth : ContDiffOn ℝ ∞ ι_m (U_z ×ˢ Set.univ))
    (hι_fst_eq : ∀ q : E × (Fin n → ℝ), (ι_m q).1 = q.1)
    (hπ_pair : ∀ z ∈ U_z, ∀ (w : Fin n → ℝ) (j : Fin n),
      g.chartMetric x₀ z (E_z (Fin.natAdd 1 j) z) (ι_m (z, w)).2 = w j)
    {z : E} (hz : z ∈ U_z) (w : Fin n → ℝ) :
    ((chartSymplecticTwoForm g x₀ (ι_m (z, w))).compContinuousLinearMap
      (fderiv ℝ ι_m (z, w))).wedgePow n ≠ 0 := by
  let ψ₀ := extChartAt I x₀
  let hUz_prod_open : IsOpen (U_z ×ˢ (Set.univ : Set (Fin n → ℝ))) := hUz_open.prod isOpen_univ
  have hq : (z, w) ∈ U_z ×ˢ (Set.univ : Set (Fin n → ℝ)) := ⟨hz, trivial⟩
  have hι_d : DifferentiableAt ℝ ι_m (z, w) :=
    (hι_smooth.contDiffAt (hUz_prod_open.mem_nhds hq)).differentiableAt (by simp)
  have hfderiv_fst : ∀ u : E × (Fin n → ℝ), (fderiv ℝ ι_m (z, w) u).1 = u.1 := by
    intro u
    have hfst := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp (z, w) hι_d.hasFDerivAt
    have heq_fst : ((ContinuousLinearMap.fst ℝ E E) ∘ ι_m) =
        ContinuousLinearMap.fst ℝ E (Fin n → ℝ) := funext hι_fst_eq
    rw [heq_fst] at hfst
    exact congrArg (fun f : (E × (Fin n → ℝ)) →L[ℝ] E ↦ f u)
      (hfst.unique (ContinuousLinearMap.fst ℝ E (Fin n → ℝ)).hasFDerivAt)
  have hsymm_G : ∀ a b : E, g.chartMetric x₀ z a b = g.chartMetric x₀ z b a := fun a b ↦ by
    have hz_tgt := hUz_tgt hz
    have hy_src := ψ₀.map_target hz_tgt
    have r1 := g.chartMetric_extChartAt_apply hy_src a b
    have r2 := g.chartMetric_extChartAt_apply hy_src b a
    rw [ψ₀.right_inv hz_tgt] at r1 r2; rw [r1, r2, g.apply_comm]
  have hpair_eq : ∀ i j : Fin n,
      g.chartMetric x₀ z (fderiv ℝ ι_m (z, w) (0, Pi.single i 1)).2
        (E_z (Fin.natAdd 1 j) z) = if i = j then 1 else 0 := by
    intro i j
    have hφ_at : HasFDerivAt (fun w' : Fin n → ℝ ↦ (z, w'))
        (ContinuousLinearMap.inr ℝ E (Fin n → ℝ)) w :=
      (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
    let L_j : (E × E) →L[ℝ] ℝ :=
      (g.chartMetric x₀ z (E_z (Fin.natAdd 1 j) z)).comp (ContinuousLinearMap.snd ℝ E E)
    have hcomp := (L_j.hasFDerivAt.comp (z, w) hι_d.hasFDerivAt).comp w hφ_at
    change HasFDerivAt (fun w' ↦ L_j (ι_m (z, w'))) _ w at hcomp
    rw [show (fun w' ↦ L_j (ι_m (z, w'))) = fun w' ↦ w' j from
      funext fun w' ↦ hπ_pair z hz w' j] at hcomp
    have heval := congrArg (fun f : (Fin n → ℝ) →L[ℝ] ℝ ↦ f (Pi.single i 1))
      (hcomp.unique (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.proj_apply, L_j, ContinuousLinearMap.coe_snd'] at heval
    rw [hsymm_G, heval, Pi.single_apply]; simp only [eq_comm]
  let b_pair : Fin n × Fin 2 → E × (Fin n → ℝ) := fun p ↦
    if p.2 = 0 then (0, Pi.single p.1 1) else (E_z (Fin.natAdd 1 p.1) z, 0)
  have hι_fst : (ι_m (z, w)).1 = z := hι_fst_eq (z, w)
  have h00 : ∀ i j : Fin n,
      ((chartSymplecticTwoForm g x₀ (ι_m (z, w))).compContinuousLinearMap
        (fderiv ℝ ι_m (z, w))) ![b_pair (i, 0), b_pair (j, 0)] = 0 := fun i j ↦ by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, chartSymplecticTwoForm_apply]
    simp [show (fderiv ℝ ι_m (z, w) (b_pair (i, 0))).1 = 0 by simp [b_pair, hfderiv_fst],
      show (fderiv ℝ ι_m (z, w) (b_pair (j, 0))).1 = 0 by simp [b_pair, hfderiv_fst]]
  have h01 : ∀ i j : Fin n,
      ((chartSymplecticTwoForm g x₀ (ι_m (z, w))).compContinuousLinearMap
        (fderiv ℝ ι_m (z, w))) ![b_pair (i, 0), b_pair (j, 1)] = if i = j then 1 else 0 :=
    fun i j ↦ by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, chartSymplecticTwoForm_apply]
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (fderiv ℝ ι_m (z, w) (b_pair (i, 0))).1 = 0 by simp [b_pair, hfderiv_fst],
        show (fderiv ℝ ι_m (z, w) (b_pair (j, 1))).1 = E_z (Fin.natAdd 1 j) z by
          simp [b_pair, hfderiv_fst],
        hι_fst, show b_pair (i, 0) = (0, Pi.single i 1) from rfl]
      simp only [map_zero, zero_apply, add_zero, sub_zero]
      exact hpair_eq i j
  have hval := ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv
    ((chartSymplecticTwoForm g x₀ (ι_m (z, w))).compContinuousLinearMap (fderiv ℝ ι_m (z, w)))
    b_pair h00 h01
  intro hzero
  rw [hzero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hval
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hval.symm

private theorem exists_local_massShell_chart_data [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    {m : ℝ} (hm : 0 < m) (x₀ : M) :
    ∃ (U_z : Set E) (E_z : Fin (1 + n) → E → E)
      (ι_m : E × (Fin n → ℝ) → E × E)
      (L_m : E × (Fin n → ℝ) → E × (Fin n → ℝ)),
      IsOpen U_z ∧ extChartAt I x₀ x₀ ∈ U_z ∧ U_z ⊆ (extChartAt I x₀).target ∧
      ContDiffOn ℝ ∞ ι_m (U_z ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ L_m (U_z ×ˢ Set.univ) ∧
      Set.InjOn ι_m (U_z ×ˢ Set.univ) ∧
      (∀ q : E × (Fin n → ℝ), (ι_m q).1 = q.1) ∧
      (∀ z ∈ U_z, ∀ (w : Fin n → ℝ) (j : Fin n),
        g.chartMetric x₀ z (E_z (Fin.natAdd 1 j) z) (ι_m (z, w)).2 = w j) ∧
      (∀ z ∈ U_z, ∀ w : Fin n → ℝ,
        g.chartMetric x₀ z (ι_m (z, w)).2 (ι_m (z, w)).2 = -(m ^ 2) ∧
        IsFutureTimelikeVector τ_or ((extChartAt I x₀).symm z)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ
            ((extChartAt I x₀).symm z) (ι_m (z, w)).2) ∧
        Function.Injective (fderiv ℝ ι_m (z, w)) ∧
        fderiv ℝ ι_m (z, w) (L_m (z, w)) =
          ((ι_m (z, w)).2,
            -chartChristoffelMap g x₀ z (ι_m (z, w)).2 (ι_m (z, w)).2)) ∧
      (∀ p ∈ U_z ×ˢ (Set.univ : Set (Fin n → ℝ)), ∀ u : E × (Fin n → ℝ),
        g.chartMetric x₀ p.1
          ((fderiv ℝ ι_m p u).2 +
            chartChristoffelMap g x₀ p.1 (fderiv ℝ ι_m p u).1 (ι_m p).2)
          (ι_m p).2 = 0) := by
  set ψ₀ := extChartAt I x₀
  set e₀ := trivializationAt E (TangentSpace I) x₀
  obtain ⟨U_M, E_vec, b_loc, hUM_open, hx₀_UM, hUM_src, hE_mdiff, hb_single, hb_orth, _⟩ :=
    exists_local_parallel_orthochronousFrame hg τ_or x₀
  let U_z : Set E := ψ₀.target ∩ ψ₀.symm ⁻¹' U_M
  have hUz_open : IsOpen U_z :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hUM_open
  have hz₀_Uz : ψ₀ x₀ ∈ U_z := by
    refine ⟨ψ₀.map_source (mem_extChartAt_source x₀), ?_⟩
    change ψ₀.symm (ψ₀ x₀) ∈ U_M
    rwa [ψ₀.left_inv (mem_extChartAt_source x₀)]
  have hUz_tgt : U_z ⊆ ψ₀.target := Set.inter_subset_left
  let E_z : Fin (1 + n) → E → E :=
    fun K z ↦ e₀.continuousLinearMapAt ℝ (ψ₀.symm z) (E_vec K (ψ₀.symm z))
  have hEz_smooth : ∀ K : Fin (1 + n), ContDiffOn ℝ ∞ (E_z K) U_z := by
    intro K z hz
    have hy_UM : ψ₀.symm z ∈ U_M := hz.2
    have hy_src : ψ₀.symm z ∈ ψ₀.source := hUM_src hy_UM
    have hy_base : ψ₀.symm z ∈ e₀.baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]
    have hsec : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y ↦ (e₀ ⟨y, E_vec K y⟩).2) (ψ₀.symm z) :=
      (e₀.contMDiffAt_section_iff hy_base).mp
        ((hE_mdiff K (ψ₀.symm z) hy_UM).contMDiffAt (hUM_open.mem_nhds hy_UM))
    have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I ∞ ψ₀.symm z :=
      (contMDiffOn_extChartAt_symm x₀ z hz.1).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz.1)
    have hcomp : ContDiffAt ℝ ∞ (fun w ↦ (e₀ ⟨ψ₀.symm w, E_vec K (ψ₀.symm w)⟩).2) z :=
      (hsec.comp z hsymm_at).contDiffAt
    have hev : E_z K =ᶠ[𝓝 z] fun w ↦ (e₀ ⟨ψ₀.symm w, E_vec K (ψ₀.symm w)⟩).2 := by
      filter_upwards [hUz_open.mem_nhds hz] with w hw
      have hwb : ψ₀.symm w ∈ e₀.baseSet := by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]
        exact hUM_src hw.2
      exact e₀.continuousLinearMapAt_apply_of_mem ℝ hwb _
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
  have hEz_orth : ∀ z ∈ U_z, ∀ I₁ J₁ : Fin (1 + n),
      g.chartMetric x₀ z (E_z I₁ z) (E_z J₁ z) = minkowskiMetricMatrix n I₁ J₁ := by
    intro z hz I₁ J₁
    have hy_UM : ψ₀.symm z ∈ U_M := hz.2
    have hy_src : ψ₀.symm z ∈ ψ₀.source := hUM_src hy_UM
    have hy_base : ψ₀.symm z ∈ e₀.baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]
    have hr := g.chartMetric_extChartAt_apply hy_src (E_z I₁ z) (E_z J₁ z)
    rw [ψ₀.right_inv hz.1] at hr
    have hs1 : e₀.symm (ψ₀.symm z) (E_z I₁ z) = E_vec I₁ (ψ₀.symm z) := by
      rw [← e₀.symmL_apply (R := ℝ) hy_base]
      exact e₀.symmL_continuousLinearMapAt hy_base _
    have hs2 : e₀.symm (ψ₀.symm z) (E_z J₁ z) = E_vec J₁ (ψ₀.symm z) := by
      rw [← e₀.symmL_apply (R := ℝ) hy_base]
      exact e₀.symmL_continuousLinearMapAt hy_base _
    rw [hr, hs1, hs2, ← hb_single (ψ₀.symm z) hy_UM I₁, ← hb_single (ψ₀.symm z) hy_UM J₁]
    exact (hb_orth (ψ₀.symm z) hy_UM).1 I₁ J₁
  let V_vel : E × (Fin n → ℝ) → E :=
    fun q ↦ ∑ K : Fin (1 + n), prependCoord (massShellTimeCoord m q.2) q.2 K • E_z K q.1
  let ι_m : E × (Fin n → ℝ) → E × E := fun q ↦ (q.1, V_vel q)
  have hV_smooth : ContDiffOn ℝ ∞ V_vel (U_z ×ˢ Set.univ) := by
    refine ContDiffOn.sum fun K _ ↦ ?_
    have hcoeff : ContDiff ℝ ∞ (fun q : E × (Fin n → ℝ) ↦
        prependCoord (massShellTimeCoord m q.2) q.2 K) := by
      rcases K with ⟨_ | i, hi⟩
      · change ContDiff ℝ ∞ (massShellTimeCoord m ∘ Prod.snd)
        exact (contDiff_massShellTimeCoord hm).comp contDiff_snd
      · change ContDiff ℝ ∞
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            (⟨i, by omega⟩ : Fin n)) ∘ Prod.snd)
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨i, by omega⟩ : Fin n)).contDiff.comp contDiff_snd
    exact hcoeff.contDiffOn.smul
      ((hEz_smooth K).comp contDiff_fst.contDiffOn fun _ hq ↦ hq.1)
  have hι_smooth : ContDiffOn ℝ ∞ ι_m (U_z ×ˢ Set.univ) :=
    contDiff_fst.contDiffOn.prodMk hV_smooth
  let π_loc : E × E → E × (Fin n → ℝ) :=
    fun p ↦ (p.1, fun i ↦ g.chartMetric x₀ p.1 (E_z (Fin.natAdd 1 i) p.1) p.2)
  have hπ_smooth : ContDiffOn ℝ ∞ π_loc (U_z ×ˢ Set.univ) := by
    refine contDiff_fst.contDiffOn.prodMk (contDiffOn_pi.mpr fun i ↦ ?_)
    have hG_sm : ContDiffOn ℝ ∞ (fun p : E × E ↦ g.chartMetric x₀ p.1) (U_z ×ˢ Set.univ) :=
      ((g.contDiffOn_chartMetric x₀).mono hUz_tgt).comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1
    have hEi_sm : ContDiffOn ℝ ∞ (fun p : E × E ↦ E_z (Fin.natAdd 1 i) p.1) (U_z ×ˢ Set.univ) :=
      (hEz_smooth (Fin.natAdd 1 i)).comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1
    exact (hG_sm.clm_apply hEi_sm).clm_apply contDiff_snd.contDiffOn
  let L_amb : E × E → E × E :=
    fun p ↦ (p.2, -chartChristoffelMap g x₀ p.1 p.2 p.2)
  have hLamb_smooth : ContDiffOn ℝ ∞ L_amb (U_z ×ˢ Set.univ) := by
    have hΓ_sm : ContDiffOn ℝ ∞ (fun z ↦ chartChristoffelMap g x₀ z) U_z := fun z hz ↦ by
      have hz_int : z ∈ interior (Set.range I) := by rw [I.range_eq_univ, interior_univ]; trivial
      exact (contDiffAt_chartChristoffelMap_top g x₀ (hUz_tgt hz) hz_int).contDiffWithinAt
    have hΓ_p : ContDiffOn ℝ ∞ (fun p : E × E ↦ chartChristoffelMap g x₀ p.1) (U_z ×ˢ Set.univ) :=
      hΓ_sm.comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1
    exact contDiff_snd.contDiffOn.prodMk
      ((hΓ_p.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn).neg
  let L_m : E × (Fin n → ℝ) → E × (Fin n → ℝ) :=
    fun q ↦ fderiv ℝ π_loc (ι_m q) (L_amb (ι_m q))
  have hι_maps : MapsTo ι_m (U_z ×ˢ Set.univ) (U_z ×ˢ Set.univ) :=
    fun _ hq ↦ ⟨hq.1, trivial⟩
  have hLm_smooth : ContDiffOn ℝ ∞ L_m (U_z ×ˢ Set.univ) := by
    have hdfπ : ContDiffOn ℝ ∞ (fderiv ℝ π_loc) (U_z ×ˢ Set.univ) := by
      have h1 := hπ_smooth.fderivWithin (hUz_open.prod isOpen_univ).uniqueDiffOn (m := ∞) le_rfl
      refine h1.congr fun p hp ↦ ?_
      exact (fderivWithin_of_isOpen (hUz_open.prod isOpen_univ) hp).symm
    exact (hdfπ.comp hι_smooth hι_maps).clm_apply (hLamb_smooth.comp hι_smooth hι_maps)
  have hV_quad : ∀ z ∈ U_z, ∀ c₁ c₂ : Fin (1 + n) → ℝ,
      g.chartMetric x₀ z (∑ K, c₁ K • E_z K z) (∑ L, c₂ L • E_z L z) =
        ∑ K : Fin (1 + n), minkowskiSign n K * c₁ K * c₂ K := by
    intro z hz c₁ c₂
    rw [map_sum (g.chartMetric x₀ z), FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [map_sum, Finset.sum_eq_single K]
    · simp only [map_smul, smul_apply, smul_eq_mul,
        hEz_orth z hz, minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_true]
      ring
    · intro L _ hLK
      simp [map_smul, smul_eq_mul, hEz_orth z hz, minkowskiMetricMatrix_def, hLK.symm]
    · intro h; exact absurd (Finset.mem_univ K) h
  have hV_norm : ∀ z ∈ U_z, ∀ w : Fin n → ℝ,
      g.chartMetric x₀ z (V_vel (z, w)) (V_vel (z, w)) = -(m ^ 2) := by
    intro z hz w
    dsimp only [V_vel]
    rw [hV_quad z hz, sum_fin_one_add]
    simp only [minkowskiSign_zero, prependCoord_zero, minkowskiSign_natAdd, prependCoord_natAdd,
      one_mul, neg_one_mul, ← sq]
    linarith [massShellTimeCoord_sq (m := m) w]
  have hπ_left : ∀ z ∈ U_z, ∀ w : Fin n → ℝ, π_loc (ι_m (z, w)) = (z, w) := by
    intro z hz w
    ext1
    · rfl
    · ext i
      dsimp only [π_loc, ι_m, V_vel]
      have hsingle : E_z (Fin.natAdd 1 i) z =
          ∑ K : Fin (1 + n),
            (Pi.single (M := fun _ : Fin (1 + n) ↦ ℝ) (Fin.natAdd 1 i) 1 K) • E_z K z := by
        rw [Finset.sum_eq_single (Fin.natAdd 1 i)]
        · simp
        · intro K _ hKi; rw [Pi.single_eq_of_ne hKi, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle, hV_quad z hz, Finset.sum_eq_single (Fin.natAdd 1 i)]
      · simp [minkowskiSign_natAdd]
      · intro K _ hKi; simp [Pi.single_eq_of_ne hKi]
      · intro h; exact absurd (Finset.mem_univ _) h
  let F_norm : E × E → ℝ := fun p ↦ g.chartMetric x₀ p.1 p.2 p.2
  have hFnorm_smooth : ContDiffOn ℝ ∞ F_norm (U_z ×ˢ Set.univ) := by
    have hG_sm : ContDiffOn ℝ ∞ (fun p : E × E ↦ g.chartMetric x₀ p.1) (U_z ×ˢ Set.univ) :=
      ((g.contDiffOn_chartMetric x₀).mono hUz_tgt).comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1
    exact (hG_sm.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn
  have hFnorm_deriv : ∀ z ∈ U_z, ∀ (V : E) (W : E × E),
      fderiv ℝ F_norm (z, V) W =
        2 * g.chartMetric x₀ z (W.2 + chartChristoffelMap g x₀ z W.1 V) V := by
    intro z hz V W
    have hz_tgt : z ∈ ψ₀.target := hUz_tgt hz
    have hy_src : ψ₀.symm z ∈ ψ₀.source := ψ₀.map_target hz_tgt
    have hz_int : z ∈ interior (Set.range I) := by
      rw [I.range_eq_univ, interior_univ]; trivial
    have hint_y : ψ₀ (ψ₀.symm z) ∈ interior (Set.range I) := by rwa [ψ₀.right_inv hz_tgt]
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hG_diff : DifferentiableAt ℝ (g.chartMetric x₀) z :=
      (((g.contDiffOn_chartMetric x₀).mono hUz_tgt).contDiffAt
        (hUz_open.mem_nhds hz)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun p : E × E ↦ g.chartMetric x₀ p.1)
        ((fderiv ℝ (g.chartMetric x₀) z).comp (ContinuousLinearMap.fst ℝ E E)) (z, V) :=
      hG_diff.hasFDerivAt.comp (z, V) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
    have h2 : HasFDerivAt (fun p : E × E ↦ g.chartMetric x₀ p.1 p.2)
        ((g.chartMetric x₀ z).comp (ContinuousLinearMap.snd ℝ E E) +
          ((fderiv ℝ (g.chartMetric x₀) z).comp (ContinuousLinearMap.fst ℝ E E)).flip V)
        (z, V) :=
      h1.clm_apply (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
    have h3 : HasFDerivAt F_norm
        ((g.chartMetric x₀ z V).comp (ContinuousLinearMap.snd ℝ E E) +
          (((g.chartMetric x₀ z).comp (ContinuousLinearMap.snd ℝ E E) +
            ((fderiv ℝ (g.chartMetric x₀) z).comp (ContinuousLinearMap.fst ℝ E E)).flip V)).flip V)
        (z, V) :=
      h2.clm_apply (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
    have hΓ_symm := christoffelMap_comm ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      (Module.finBasis ℝ E) x₀ hy_src V W.1
    have hm :=
      (g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible).fderiv_chartMetric_apply
        (Module.finBasis ℝ E) hy_src hint_y W.1 V V
    rw [ψ₀.right_inv hz_tgt] at hm
    change fderiv ℝ (g.chartMetric x₀) z W.1 V V =
      g.chartMetric x₀ z (chartChristoffelMap g x₀ z V W.1) V +
        g.chartMetric x₀ z V (chartChristoffelMap g x₀ z V W.1) at hm
    have hsymm_G : ∀ a b : E, g.chartMetric x₀ z a b = g.chartMetric x₀ z b a := by
      intro a b
      have r1 := g.chartMetric_extChartAt_apply hy_src a b
      have r2 := g.chartMetric_extChartAt_apply hy_src b a
      rw [ψ₀.right_inv hz_tgt] at r1 r2
      rw [r1, r2, g.apply_comm]
    rw [h3.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
    change chartChristoffelMap g x₀ z V W.1 = chartChristoffelMap g x₀ z W.1 V at hΓ_symm
    rw [hm, hΓ_symm, hsymm_G V W.2, hsymm_G V (chartChristoffelMap g x₀ z W.1 V), map_add,
      add_apply]
    ring
  have hLamb_tangent_F : ∀ z ∈ U_z, ∀ V : E, fderiv ℝ F_norm (z, V) (L_amb (z, V)) = 0 := by
    intro z hz V
    rw [hFnorm_deriv z hz V (L_amb (z, V))]
    dsimp only [L_amb]
    rw [neg_add_cancel, map_zero, zero_apply, mul_zero]
  have hDι_Lm : ∀ z ∈ U_z, ∀ w : Fin n → ℝ,
      fderiv ℝ ι_m (z, w) (L_m (z, w)) = L_amb (ι_m (z, w)) := by
    intro z hz w
    let p₀ : E × E := ι_m (z, w)
    have hp₀_mem : p₀ ∈ U_z ×ˢ Set.univ := ⟨hz, trivial⟩
    have hG0_at : g.chartMetric x₀ z (E_z 0 z) p₀.2 = -massShellTimeCoord m w := by
      dsimp only [p₀, ι_m, V_vel]
      have hs0 : E_z 0 z =
          ∑ K : Fin (1 + n), (Pi.single (M := fun _ : Fin (1 + n) ↦ ℝ) 0 1 K) • E_z K z := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro K _ hK0; rw [Pi.single_eq_of_ne hK0, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs0, hV_quad z hz, Finset.sum_eq_single 0]
      · simp [minkowskiSign_zero]
      · intro K _ hK0; simp [Pi.single_eq_of_ne hK0]
      · intro h; exact absurd (Finset.mem_univ _) h
    let Ψ : E × E → E × E := fun p ↦
      let c0 : ℝ := Real.sqrt (-F_norm p + ∑ i : Fin n, ((π_loc p).2 i) ^ 2)
      (p.1, c0 • E_z 0 p.1 + ∑ i : Fin n, ((π_loc p).2 i) • E_z (Fin.natAdd 1 i) p.1)
    let O_cone : Set (E × E) :=
      (U_z ×ˢ Set.univ) ∩
        {p : E × E | g.chartMetric x₀ p.1 (E_z 0 p.1) p.2 < 0 ∧ F_norm p < 0}
    have hG0_cont : ContinuousOn
        (fun p : E × E ↦ g.chartMetric x₀ p.1 (E_z 0 p.1) p.2) (U_z ×ˢ Set.univ) := by
      have hG_sm : ContDiffOn ℝ ∞ (fun p : E × E ↦ g.chartMetric x₀ p.1) (U_z ×ˢ Set.univ) :=
        ((g.contDiffOn_chartMetric x₀).mono hUz_tgt).comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1
      have hE0_sm : ContDiffOn ℝ ∞ (fun p : E × E ↦ E_z 0 p.1) (U_z ×ˢ Set.univ) :=
        (hEz_smooth 0).comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1
      exact ((hG_sm.clm_apply hE0_sm).clm_apply contDiff_snd.contDiffOn).continuousOn
    have hO_open : IsOpen O_cone := by
      have h1 := hG0_cont.isOpen_inter_preimage (hUz_open.prod isOpen_univ)
        (isOpen_Iio (a := (0 : ℝ)))
      have h2 := (hFnorm_smooth.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage h1
        (isOpen_Iio (a := (0 : ℝ)))
      rwa [Set.inter_assoc] at h2
    have hp₀_O : p₀ ∈ O_cone := by
      refine ⟨hp₀_mem, ?_, ?_⟩
      · change g.chartMetric x₀ z (E_z 0 z) p₀.2 < 0
        rw [hG0_at]; linarith [massShellTimeCoord_pos hm w]
      · dsimp only [F_norm, p₀, ι_m]
        rw [hV_norm z hz w]; exact neg_lt_zero.mpr (sq_pos_of_pos hm)
    have hΨ_id : ∀ p ∈ O_cone, Ψ p = p := by
      intro p hp
      have hpz : p.1 ∈ U_z := hp.1.1
      let b_p : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I (ψ₀.symm p.1) := b_loc (ψ₀.symm p.1)
      have hy_UM : ψ₀.symm p.1 ∈ U_M := hpz.2
      have hy_src : ψ₀.symm p.1 ∈ ψ₀.source := hUM_src hy_UM
      have hy_base : ψ₀.symm p.1 ∈ e₀.baseSet := by
        rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]
      let c_p : Fin (1 + n) → ℝ := fun K ↦
        minkowskiSign n K * g.chartMetric x₀ p.1 (E_z K p.1) p.2
      have hp2_exp : p.2 = ∑ K : Fin (1 + n), c_p K • E_z K p.1 := by
        let u_tan : TangentSpace I (ψ₀.symm p.1) := e₀.symm (ψ₀.symm p.1) p.2
        have hu_exp : u_tan = ∑ K : Fin (1 + n), (b_p.symm u_tan K) • E_vec K (ψ₀.symm p.1) := by
          have hc_eq : b_p.symm u_tan =
              ∑ K : Fin (1 + n), (b_p.symm u_tan K) • Pi.single K 1 := by
            ext K; simp [Finset.sum_apply, Pi.single_apply]
          calc u_tan = b_p (b_p.symm u_tan) := (b_p.apply_symm_apply u_tan).symm
            _ = b_p (∑ K : Fin (1 + n), (b_p.symm u_tan K) • Pi.single K 1) :=
              congrArg b_p hc_eq
            _ = ∑ K : Fin (1 + n), (b_p.symm u_tan K) • E_vec K (ψ₀.symm p.1) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun K _ ↦ ?_
              rw [map_smul, hb_single (ψ₀.symm p.1) hy_UM K]
        have hp2_back : p.2 = e₀.continuousLinearMapAt ℝ (ψ₀.symm p.1) u_tan := by
          dsimp only [u_tan]
          rw [← e₀.symmL_apply (R := ℝ) hy_base]
          exact (e₀.continuousLinearMapAt_symmL hy_base p.2).symm
        have hc_match : ∀ K : Fin (1 + n), b_p.symm u_tan K = c_p K := by
          intro K
          have hpair : g.chartMetric x₀ p.1 (E_z K p.1) p.2 =
              g (ψ₀.symm p.1) (E_vec K (ψ₀.symm p.1)) u_tan := by
            have hr := g.chartMetric_extChartAt_apply hy_src (E_z K p.1) p.2
            rw [ψ₀.right_inv hpz.1] at hr
            have hs : e₀.symm (ψ₀.symm p.1) (E_z K p.1) = E_vec K (ψ₀.symm p.1) := by
              rw [← e₀.symmL_apply (R := ℝ) hy_base]
              exact e₀.symmL_continuousLinearMapAt hy_base _
            rw [hr, hs]
          rw [hu_exp] at hpair
          simp only [map_sum, map_smul, smul_eq_mul] at hpair
          rw [Finset.sum_eq_single K] at hpair
          · have hKK : g (ψ₀.symm p.1) (E_vec K (ψ₀.symm p.1)) (E_vec K (ψ₀.symm p.1)) =
                minkowskiSign n K := by
              rw [← hb_single _ hy_UM K, (hb_orth _ hy_UM).1 K K]
              simp [minkowskiMetricMatrix_def]
            rw [hKK] at hpair
            dsimp only [c_p]
            calc b_p.symm u_tan K
                = b_p.symm u_tan K * (minkowskiSign n K * minkowskiSign n K) := by
                    rw [minkowskiSign_mul_self, mul_one]
              _ = minkowskiSign n K * g.chartMetric x₀ p.1 (E_z K p.1) p.2 := by
                    rw [hpair]; ring
          · intro L _ hLK
            rw [← hb_single _ hy_UM K, ← hb_single _ hy_UM L, (hb_orth _ hy_UM).1 K L]
            simp [minkowskiMetricMatrix_def, hLK.symm]
          · intro h; exact absurd (Finset.mem_univ K) h
        rw [hp2_back, hu_exp, map_sum]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [map_smul, hc_match K]
      have hnorm_p : F_norm p = -(c_p 0) ^ 2 + ∑ i : Fin n, (c_p (Fin.natAdd 1 i)) ^ 2 := by
        dsimp only [F_norm]
        conv_lhs => rw [hp2_exp]
        rw [hV_quad p.1 hpz, sum_fin_one_add]
        simp only [minkowskiSign_zero, minkowskiSign_natAdd, one_mul, neg_one_mul, ← sq]
        ring
      have hc0_pos : 0 < c_p 0 := by
        dsimp only [c_p]
        rw [minkowskiSign_zero]
        linarith [hp.2.1]
      have hc_i : ∀ i : Fin n, c_p (Fin.natAdd 1 i) = (π_loc p).2 i := by
        intro i; simp [c_p, π_loc, minkowskiSign_natAdd]
      have hc0_sqrt :
          Real.sqrt (-F_norm p + ∑ i : Fin n, ((π_loc p).2 i) ^ 2) = c_p 0 := by
        have harg : -F_norm p + ∑ i : Fin n, ((π_loc p).2 i) ^ 2 = (c_p 0) ^ 2 := by
          simp_rw [← hc_i]
          linarith [hnorm_p]
        rw [harg, Real.sqrt_sq hc0_pos.le]
      ext1
      · rfl
      · dsimp only [Ψ]
        rw [hc0_sqrt]
        conv_rhs => rw [hp2_exp, sum_fin_one_add]
        simp_rw [hc_i]
    let Φ_aux : ℝ × (E × (Fin n → ℝ)) → E × E := fun rq ↦
      let c0 := Real.sqrt (-rq.1 + ∑ i : Fin n, (rq.2.2 i) ^ 2)
      (rq.2.1, c0 • E_z 0 rq.2.1 + ∑ i : Fin n, (rq.2.2 i) • E_z (Fin.natAdd 1 i) rq.2.1)
    have hΨ_eq_comp : Ψ = fun p ↦ Φ_aux (F_norm p, π_loc p) := rfl
    have harg_pos : 0 < -(-(m ^ 2)) + ∑ i : Fin n, (w i) ^ 2 := by
      rw [neg_neg]; exact massShellTimeCoord_sq_arg_pos hm w
    have hΦ_diff : DifferentiableAt ℝ Φ_aux (-(m ^ 2), (z, w)) := by
      let rq₀ : ℝ × (E × (Fin n → ℝ)) := (-(m ^ 2), (z, w))
      have hpr_w : ∀ i : Fin n,
          DifferentiableAt ℝ (fun rq : ℝ × (E × (Fin n → ℝ)) ↦ rq.2.2 i) rq₀ :=
        fun i ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).differentiableAt.comp
            rq₀.2 differentiableAt_snd).comp rq₀ differentiableAt_snd
      have hrad_diff : DifferentiableAt ℝ
          (fun rq : ℝ × (E × (Fin n → ℝ)) ↦ -rq.1 + ∑ i : Fin n, (rq.2.2 i) ^ 2) rq₀ :=
        differentiableAt_fst.neg.add (DifferentiableAt.fun_sum fun i _ ↦
          ((hpr_w i).mul (hpr_w i)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ sq _))
      have hsqrt_diff : DifferentiableAt ℝ
          (fun rq : ℝ × (E × (Fin n → ℝ)) ↦ Real.sqrt (-rq.1 + ∑ i : Fin n, (rq.2.2 i) ^ 2))
          rq₀ := by
        have hcs : ContDiffAt ℝ ∞ Real.sqrt (-rq₀.1 + ∑ i : Fin n, (rq₀.2.2 i) ^ 2) :=
          Real.contDiffAt_sqrt (x := -rq₀.1 + ∑ i : Fin n, (rq₀.2.2 i) ^ 2) (n := ∞) harg_pos.ne'
        exact (hcs.differentiableAt (by simp)).comp rq₀ hrad_diff
      have hpr_z : DifferentiableAt ℝ (fun rq : ℝ × (E × (Fin n → ℝ)) ↦ rq.2.1) rq₀ :=
        differentiableAt_fst.comp rq₀ differentiableAt_snd
      have hEz_diff : ∀ K, DifferentiableAt ℝ
          (fun rq : ℝ × (E × (Fin n → ℝ)) ↦ E_z K rq.2.1) rq₀ := fun K ↦ by
        have hEz_at : DifferentiableAt ℝ (E_z K) rq₀.2.1 :=
          ((hEz_smooth K).contDiffAt (hUz_open.mem_nhds hz)).differentiableAt (by simp)
        exact hEz_at.comp rq₀ hpr_z
      refine hpr_z.prodMk ?_
      exact (hsqrt_diff.smul (hEz_diff 0)).add
        (DifferentiableAt.fun_sum fun i _ ↦ (hpr_w i).smul (hEz_diff (Fin.natAdd 1 i)))
    have hι_eq_Φ : ι_m = fun q ↦ Φ_aux (-(m ^ 2), q) := by
      ext q : 1
      ext1
      · rfl
      · dsimp only [ι_m, V_vel, Φ_aux, massShellTimeCoord_def]
        rw [neg_neg, sum_fin_one_add]
        simp [prependCoord_apply]
    have hΨ_ev : Ψ =ᶠ[𝓝 p₀] id := by
      filter_upwards [hO_open.mem_nhds hp₀_O] with p hp
      exact hΨ_id p hp
    have hdΨ_id : fderiv ℝ Ψ p₀ (L_amb p₀) = L_amb p₀ := by
      rw [hΨ_ev.fderiv_eq, (hasFDerivAt_id p₀).fderiv]; rfl
    have hF_p₀ : F_norm p₀ = -(m ^ 2) := hV_norm z hz w
    have hπ_p₀ : π_loc p₀ = (z, w) := hπ_left z hz w
    have hF_diff_p₀ : DifferentiableAt ℝ F_norm p₀ :=
      (hFnorm_smooth.contDiffAt ((hUz_open.prod isOpen_univ).mem_nhds hp₀_mem)).differentiableAt
        (by simp)
    have hπ_diff_p₀ : DifferentiableAt ℝ π_loc p₀ :=
      (hπ_smooth.contDiffAt ((hUz_open.prod isOpen_univ).mem_nhds hp₀_mem)).differentiableAt
        (by simp)
    have hΦ_at_p₀ : DifferentiableAt ℝ Φ_aux (F_norm p₀, π_loc p₀) := by
      rwa [hF_p₀, hπ_p₀]
    have hchain_Ψ : fderiv ℝ Ψ p₀ (L_amb p₀) =
        fderiv ℝ Φ_aux (-(m ^ 2), (z, w)) (0, L_m (z, w)) := by
      rw [hΨ_eq_comp]
      have hc := (hΦ_at_p₀.hasFDerivAt.comp p₀
        (hF_diff_p₀.hasFDerivAt.prodMk hπ_diff_p₀.hasFDerivAt)).fderiv
      change (fderiv ℝ (Φ_aux ∘ fun p ↦ (F_norm p, π_loc p)) p₀) (L_amb p₀) = _
      rw [hc, ContinuousLinearMap.comp_apply, hF_p₀, hπ_p₀]
      congr 1
      ext1
      · exact hLamb_tangent_F z hz p₀.2
      · rfl
    have hchain_ι : fderiv ℝ ι_m (z, w) (L_m (z, w)) =
        fderiv ℝ Φ_aux (-(m ^ 2), (z, w)) (0, L_m (z, w)) := by
      rw [hι_eq_Φ]
      have hc := (hΦ_diff.hasFDerivAt.comp (z, w)
        ((hasFDerivAt_const (-(m ^ 2)) (z, w)).prodMk (hasFDerivAt_id (z, w)))).fderiv
      change (fderiv ℝ (Φ_aux ∘ fun q ↦ (-(m ^ 2), q)) (z, w)) (L_m (z, w)) = _
      rw [hc, ContinuousLinearMap.comp_apply]
      rfl
    rw [hchain_ι, ← hchain_Ψ, hdΨ_id]
  have hUz_prod_open : IsOpen (U_z ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
    hUz_open.prod isOpen_univ
  have hι_injOn : Set.InjOn ι_m (U_z ×ˢ Set.univ) := by
    rintro ⟨z₁, w₁⟩ hq₁ ⟨z₂, w₂⟩ hq₂ hEq
    rw [← hπ_left z₁ hq₁.1 w₁, hEq, hπ_left z₂ hq₂.1 w₂]
  have hV_fut : ∀ z ∈ U_z, ∀ w : Fin n → ℝ,
      IsFutureTimelikeVector τ_or (ψ₀.symm z) (e₀.symmL ℝ (ψ₀.symm z) (ι_m (z, w)).2) := by
    intro z hz w
    have hy_UM : ψ₀.symm z ∈ U_M := hz.2
    have hy_base : ψ₀.symm z ∈ e₀.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]; exact hUM_src hy_UM
    have hsymm_Ez : ∀ K, e₀.symmL ℝ (ψ₀.symm z) (E_z K z) =
        b_loc (ψ₀.symm z) (Pi.single K 1) := fun K ↦ by
      rw [e₀.symmL_continuousLinearMapAt hy_base, hb_single (ψ₀.symm z) hy_UM K]
    have hprep : prependCoord (massShellTimeCoord m w) w =
        ∑ K, prependCoord (massShellTimeCoord m w) w K • Pi.single K 1 := by
      ext K; simp [Finset.sum_apply, Pi.single_apply]
    have h_eq : e₀.symmL ℝ (ψ₀.symm z) (ι_m (z, w)).2 =
        (massShellCoordHomeomorph hg (hb_orth (ψ₀.symm z) hy_UM) hm w).1 := by
      dsimp only [ι_m, V_vel]; rw [map_sum]; simp_rw [map_smul, hsymm_Ez]
      rw [massShellCoordHomeomorph_apply_coe]; conv_rhs => rw [hprep, map_sum]
      exact Finset.sum_congr rfl fun K _ ↦ by rw [map_smul]
    rw [h_eq]; exact (massShellCoordHomeomorph hg (hb_orth (ψ₀.symm z) hy_UM) hm w).2.2
  have hDι_inj : ∀ z ∈ U_z, ∀ w : Fin n → ℝ,
      Function.Injective (fderiv ℝ ι_m (z, w)) := by
    intro z hz w
    have hcomp_id : π_loc ∘ ι_m =ᶠ[𝓝 (z, w)] id := by
      filter_upwards [hUz_prod_open.mem_nhds ⟨hz, trivial⟩] with p hp; exact hπ_left p.1 hp.1 p.2
    have hι_d : DifferentiableAt ℝ ι_m (z, w) :=
      (hι_smooth.contDiffAt (hUz_prod_open.mem_nhds ⟨hz, trivial⟩)).differentiableAt (by simp)
    have hπ_d : DifferentiableAt ℝ π_loc (ι_m (z, w)) :=
      (hπ_smooth.contDiffAt ((hUz_open.prod isOpen_univ).mem_nhds
        (show ι_m (z, w) ∈ U_z ×ˢ (Set.univ : Set E) from ⟨hz, trivial⟩))).differentiableAt
        (by simp)
    have hcomp_deriv : (fderiv ℝ π_loc (ι_m (z, w))).comp (fderiv ℝ ι_m (z, w)) =
        ContinuousLinearMap.id ℝ (E × (Fin n → ℝ)) := by
      rw [← fderiv_comp (z, w) hπ_d hι_d, hcomp_id.fderiv_eq, (hasFDerivAt_id (z, w)).fderiv]
    intro u₁ u₂ hu
    have h := congrArg (fderiv ℝ π_loc (ι_m (z, w))) hu
    simpa [← ContinuousLinearMap.comp_apply, hcomp_deriv] using h
  have hCov_zero : ∀ p ∈ U_z ×ˢ (Set.univ : Set (Fin n → ℝ)), ∀ u : E × (Fin n → ℝ),
      g.chartMetric x₀ p.1
        ((fderiv ℝ ι_m p u).2 + chartChristoffelMap g x₀ p.1 (fderiv ℝ ι_m p u).1 (ι_m p).2)
        (ι_m p).2 = 0 := fun p hp u ↦ by
    have hF_const : F_norm ∘ ι_m =ᶠ[𝓝 p] fun _ ↦ -(m ^ 2) := by
      filter_upwards [hUz_prod_open.mem_nhds hp] with r hr; exact hV_norm r.1 hr.1 r.2
    have hdF0 : fderiv ℝ (F_norm ∘ ι_m) p u = 0 := by rw [hF_const.fderiv_eq]; simp
    have hF_d : DifferentiableAt ℝ F_norm (ι_m p) :=
      (hFnorm_smooth.contDiffAt ((hUz_open.prod isOpen_univ).mem_nhds
        (hι_maps hp))).differentiableAt (by simp)
    have hι_d : DifferentiableAt ℝ ι_m p :=
      (hι_smooth.contDiffAt (hUz_prod_open.mem_nhds hp)).differentiableAt (by simp)
    rw [fderiv_comp p hF_d hι_d, ContinuousLinearMap.comp_apply,
      hFnorm_deriv p.1 hp.1 (V_vel p) (fderiv ℝ ι_m p u)] at hdF0
    linarith
  refine ⟨U_z, E_z, ι_m, L_m, hUz_open, hz₀_Uz, hUz_tgt, hι_smooth, hLm_smooth, hι_injOn,
    fun _ ↦ rfl,
    fun z hz w j ↦ by
      simpa [π_loc, ι_m] using congrArg (fun p : E × (Fin n → ℝ) ↦ p.2 j) (hπ_left z hz w),
    fun z hz w ↦ ⟨hV_norm z hz w, hV_fut z hz w, hDι_inj z hz w, hDι_Lm z hz w⟩, hCov_zero⟩

/-- **Unconditional mass-shell Cartan conservation & tube exterior identity (`main.tex:673–718`)**:
Around every interior point `x₀ ∈ M` of a boundaryless time-oriented Lorentzian manifold
`(M, g, τ_or)` and for every mass `m > 0`, there exist an open chart neighborhood `U_z ⊆ E` of
`extChartAt I x₀ x₀`, a smooth mass-shell chart embedding `ι_m : E × (Fin n → ℝ) → E × E`
parameterizing `U^m M|_{U_z}` with future-directed timelike vectors of norm squared `-(m ^ 2)`,
injective on `U_z ×ˢ Set.univ` with injective differential `fderiv ℝ ι_m (z, w)`, and the smooth
local geodesic-spray vector field `L_m : E × (Fin n → ℝ) → E × (Fin n → ℝ)` satisfying
`fderiv ℝ ι_m (z, w) (L_m (z, w)) = (V, -Γ_z(V, V))` (`V = (ι_m (z, w)).2`), such that for the
pulled-back forms
- `α_m(q) := (chartTautologicalOneForm g x₀ (ι_m q)).compContinuousLinearMap (fderiv ℝ ι_m q)`,
- `dα_m(q) := (chartSymplecticTwoForm g x₀ (ι_m q)).compContinuousLinearMap (fderiv ℝ ι_m q)`,
- `vol_m(q) := massShellVolumeConst n m • (α_m q).wedge ((dα_m q).wedgePow n)`,
- `η_m(q) := interiorForm L_m vol_m' q`,
every identity of Corollary 12 and Section 3.2 Eq. (13) holds unconditionally for all
`q ∈ U_z ×ˢ Set.univ` with Mathlib's `extDeriv` and Fréchet `lieDerivForm`:
1. `vol_m' q ≠ 0` and `η_m q ≠ 0` (non-degenerate volume and Cartan forms),
2. `η_m q = (-(m ^ 2) * massShellVolumeConst n m) • (dα_m q).wedgePow n`,
3. `L_m ⌟ η_m = 0` (vanishing whenever any argument equals `L_m q`),
4. `extDeriv α_m q = dα_m q` and `lieDerivForm L_m α_m q = 0`,
5. `extDeriv vol_m' q = 0` and `lieDerivForm L_m vol_m' q = 0`,
6. `extDeriv η_m q = 0` and `lieDerivForm L_m η_m q = 0`,
7. for every `F : E × (Fin n → ℝ) → ℝ` differentiable at `q`,
   `extDeriv (fun p ↦ F p • η_m p) q = (fderiv ℝ F q (L_m q)) • vol_m' q`. -/
theorem exists_local_massShell_cartan_conservation [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    {m : ℝ} (hm : 0 < m) (x₀ : M) :
    ∃ (U_z : Set E) (ι_m : E × (Fin n → ℝ) → E × E)
      (L_m : E × (Fin n → ℝ) → E × (Fin n → ℝ)),
      IsOpen U_z ∧ extChartAt I x₀ x₀ ∈ U_z ∧ U_z ⊆ (extChartAt I x₀).target ∧
      ContDiffOn ℝ ∞ ι_m (U_z ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ L_m (U_z ×ˢ Set.univ) ∧
      Set.InjOn ι_m (U_z ×ˢ Set.univ) ∧
      (∀ z ∈ U_z, ∀ w : Fin n → ℝ,
        (ι_m (z, w)).1 = z ∧
        g.chartMetric x₀ z (ι_m (z, w)).2 (ι_m (z, w)).2 = -(m ^ 2) ∧
        IsFutureTimelikeVector τ_or ((extChartAt I x₀).symm z)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ
            ((extChartAt I x₀).symm z) (ι_m (z, w)).2) ∧
        Function.Injective (fderiv ℝ ι_m (z, w)) ∧
        fderiv ℝ ι_m (z, w) (L_m (z, w)) =
          ((ι_m (z, w)).2,
            -chartChristoffelMap g x₀ z (ι_m (z, w)).2 (ι_m (z, w)).2)) ∧
      (let α_m : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
          fun q ↦ (chartTautologicalOneForm g x₀ (ι_m q)).compContinuousLinearMap (fderiv ℝ ι_m q)
        let dα_m : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin 2]→L[ℝ] ℝ :=
          fun q ↦ (chartSymplecticTwoForm g x₀ (ι_m q)).compContinuousLinearMap (fderiv ℝ ι_m q)
        let vol_m : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ :=
          fun q ↦ massShellVolumeConst n m • (α_m q).wedge ((dα_m q).wedgePow n)
        let vol_m' : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ :=
          fun q ↦ reindexForm (finCongr (Nat.add_comm 1 (2 * n))) (vol_m q)
        let η_m : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
          interiorForm L_m vol_m'
        ∀ q ∈ U_z ×ˢ (Set.univ : Set (Fin n → ℝ)),
          vol_m' q ≠ 0 ∧
          η_m q ≠ 0 ∧
          η_m q = (-(m ^ 2) * massShellVolumeConst n m) • (dα_m q).wedgePow n ∧
          (∀ (i : Fin (2 * n)) (v : Fin (2 * n) → E × (Fin n → ℝ)),
            v i = L_m q → η_m q v = 0) ∧
          extDeriv α_m q = dα_m q ∧
          lieDerivForm L_m α_m q = 0 ∧
          extDeriv vol_m' q = 0 ∧
          lieDerivForm L_m vol_m' q = 0 ∧
          extDeriv η_m q = 0 ∧
          lieDerivForm L_m η_m q = 0 ∧
          ∀ (F : E × (Fin n → ℝ) → ℝ), DifferentiableAt ℝ F q →
            extDeriv (fun p ↦ F p • η_m p) q =
              (fderiv ℝ F q (L_m q)) • vol_m' q) := by
  obtain ⟨U_z, E_z, ι_m, L_m, hUz_open, hz₀_Uz, hUz_tgt, hι_smooth, hLm_smooth, hι_injOn,
    hι_fst_eq, hπ_pair, hchart_props, hCov_zero⟩ :=
    exists_local_massShell_chart_data hg τ_or hm x₀
  refine ⟨U_z, ι_m, L_m, hUz_open, hz₀_Uz, hUz_tgt, hι_smooth, hLm_smooth, hι_injOn,
    fun z hz w ↦ ⟨hι_fst_eq (z, w), (hchart_props z hz w).1, (hchart_props z hz w).2.1,
      (hchart_props z hz w).2.2.1, (hchart_props z hz w).2.2.2⟩, ?_⟩
  intro α_m dα_m vol_m vol_m' η_m q hq
  rcases q with ⟨z, w⟩
  have hz : z ∈ U_z := hq.1
  have hUz_prod_open : IsOpen (U_z ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
    hUz_open.prod isOpen_univ
  have hι_maps : MapsTo ι_m (U_z ×ˢ (Set.univ : Set (Fin n → ℝ))) (U_z ×ˢ (Set.univ : Set E)) :=
    fun p hp ↦ ⟨by rw [hι_fst_eq p]; exact hp.1, trivial⟩
  have hV_smooth : ContDiffOn ℝ ∞ (fun q ↦ (ι_m q).2) (U_z ×ˢ Set.univ) :=
    contDiff_snd.comp_contDiffOn hι_smooth
  have hα_amb_smooth : ContDiffOn ℝ ∞ (chartTautologicalOneForm g x₀) (U_z ×ˢ Set.univ) :=
    contDiffOn_chartTautologicalOneForm g x₀ hUz_tgt
  have hdfι_smooth : ContDiffOn ℝ ∞ (fderiv ℝ ι_m) (U_z ×ˢ Set.univ) := by
    have h1 := hι_smooth.fderivWithin hUz_prod_open.uniqueDiffOn (m := ∞) le_rfl
    exact h1.congr fun p hp ↦ (fderivWithin_of_isOpen hUz_prod_open hp).symm
  have hα_m_smooth : ContDiffOn ℝ ∞ α_m (U_z ×ˢ Set.univ) := by
    intro p hp
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ ι_m) p :=
      hdfι_smooth.contDiffAt (hUz_prod_open.mem_nhds hp)
    have hα_eq : α_m = fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (E × (Fin n → ℝ)) ℝ
        (0 : Fin 1) ((g.chartMetric x₀ q.1 (ι_m q).2).comp
          ((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ ι_m q))) := by
      ext q u; simp [α_m, hι_fst_eq q, chartTautologicalOneForm]
    rw [hα_eq]
    let L_iso : ((E × (Fin n → ℝ)) →L[ℝ] ℝ) →L[ℝ] ((E × (Fin n → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.ofSubsingletonLIE
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
    have hG_on : ContDiffOn ℝ ∞ (fun q : E × (Fin n → ℝ) ↦ g.chartMetric x₀ q.1)
        (U_z ×ˢ Set.univ) :=
      ((g.contDiffOn_chartMetric x₀).mono hUz_tgt).comp contDiff_fst.contDiffOn fun _ h ↦ h.1
    have hG_at : ContDiffAt ℝ ∞ (fun q : E × (Fin n → ℝ) ↦ g.chartMetric x₀ q.1 (ι_m q).2) p :=
      (hG_on.clm_apply hV_smooth).contDiffAt (hUz_prod_open.mem_nhds hp)
    have hfst_df : ContDiffAt ℝ ∞
        (fun q ↦ (ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ ι_m q)) p :=
      (((ContinuousLinearMap.compL ℝ (E × (Fin n → ℝ)) (E × E) E).contDiff.contDiffAt.comp p
        contDiffAt_const).clm_apply h2)
    have hcomp_clm : ContDiffAt ℝ ∞
        (fun q ↦ (g.chartMetric x₀ q.1 (ι_m q).2).comp
          ((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ ι_m q))) p :=
      (((ContinuousLinearMap.compL ℝ (E × (Fin n → ℝ)) E ℝ).contDiff.contDiffAt.comp p
        hG_at).clm_apply hfst_df)
    exact (L_iso.contDiff.contDiffAt.comp p hcomp_clm).contDiffWithinAt
  have hd_alpha_all : ∀ p ∈ U_z ×ˢ (Set.univ : Set (Fin n → ℝ)), extDeriv α_m p = dα_m p := by
    intro p hp
    have hp_int : p.1 ∈ interior (Set.range I) := by
      rw [I.range_eq_univ, interior_univ]; trivial
    have hη_diff : DifferentiableAt ℝ (chartTautologicalOneForm g x₀) (ι_m p) :=
      (hα_amb_smooth.contDiffAt ((hUz_open.prod isOpen_univ).mem_nhds
        (hι_maps hp))).differentiableAt (by simp)
    have hι_at : ContDiffAt ℝ ∞ ι_m p := hι_smooth.contDiffAt (hUz_prod_open.mem_nhds hp)
    have hι_eta : ι_m p = (p.1, (ι_m p).2) := Prod.ext (hι_fst_eq p) rfl
    rw [extDeriv_pullback hη_diff hι_at (by simp), hι_eta,
      extDeriv_chartTautologicalOneForm g x₀ (hUz_tgt hp.1) hp_int (ι_m p).2, ← hι_eta]
  have hdα_m_smooth : ContDiffOn ℝ ∞ dα_m (U_z ×ˢ Set.univ) := by
    have hdfα : ContDiffOn ℝ ∞ (fderiv ℝ α_m) (U_z ×ˢ Set.univ) := by
      have h1 := hα_m_smooth.fderivWithin hUz_prod_open.uniqueDiffOn (m := ∞) le_rfl
      exact h1.congr fun p hp ↦ (fderivWithin_of_isOpen hUz_prod_open hp).symm
    have h2 : ContDiffOn ℝ ∞ (extDeriv α_m) (U_z ×ˢ Set.univ) :=
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E × (Fin n → ℝ)) ℝ
        (n := 1)).contDiff.comp_contDiffOn hdfα
    exact h2.congr fun p hp ↦ (hd_alpha_all p hp).symm
  have hd_dalpha_all : ∀ p ∈ U_z ×ˢ (Set.univ : Set (Fin n → ℝ)), extDeriv dα_m p = 0 := by
    intro p hp
    have hev : dα_m =ᶠ[𝓝 p] extDeriv α_m := by
      filter_upwards [hUz_prod_open.mem_nhds hp] with r hr; exact (hd_alpha_all r hr).symm
    rw [hev.extDeriv_eq]
    exact extDeriv_extDeriv_apply (hα_m_smooth.contDiffAt (hUz_prod_open.mem_nhds hp)) (by simp)
  have hL_alpha_const : ∀ p ∈ U_z ×ˢ (Set.univ : Set (Fin n → ℝ)),
      interiorForm L_m α_m p =
        ContinuousAlternatingMap.constOfIsEmpty ℝ (E × (Fin n → ℝ)) (Fin 0) (-(m ^ 2)) := by
    intro p hp; ext u; rw [Subsingleton.elim u ![]]
    change α_m p ![L_m p] = -(m ^ 2)
    dsimp only [α_m]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, chartTautologicalOneForm_apply]
    change g.chartMetric x₀ (ι_m p).1 (ι_m p).2 (fderiv ℝ ι_m p (L_m p)).1 = -(m ^ 2)
    rw [(hchart_props p.1 hp.1 p.2).2.2.2, hι_fst_eq p]
    exact (hchart_props p.1 hp.1 p.2).1
  have hL_dalpha_zero : ∀ p ∈ U_z ×ˢ (Set.univ : Set (Fin n → ℝ)),
      (dα_m p).curryLeft (L_m p) = 0 := by
    intro p hp; ext u
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply]
    dsimp only [dα_m]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, chartSymplecticTwoForm_apply]
    change g.chartMetric x₀ (ι_m p).1
        ((fderiv ℝ ι_m p (L_m p)).2 +
          chartChristoffelMap g x₀ (ι_m p).1 (fderiv ℝ ι_m p (L_m p)).1 (ι_m p).2)
        (fderiv ℝ ι_m p (u 0)).1 -
      g.chartMetric x₀ (ι_m p).1
        ((fderiv ℝ ι_m p (u 0)).2 +
          chartChristoffelMap g x₀ (ι_m p).1 (fderiv ℝ ι_m p (u 0)).1 (ι_m p).2)
        (fderiv ℝ ι_m p (L_m p)).1 = 0
    rw [hι_fst_eq p, (hchart_props p.1 hp.1 p.2).2.2.2, neg_add_cancel, map_zero, zero_apply,
      zero_sub, neg_eq_zero]
    exact hCov_zero p hp (u 0)
  have hLm_diff : DifferentiableAt ℝ L_m (z, w) :=
    (hLm_smooth.contDiffAt (hUz_prod_open.mem_nhds hq)).differentiableAt (by simp)
  have hα_m_diff : DifferentiableAt ℝ α_m (z, w) :=
    (hα_m_smooth.contDiffAt (hUz_prod_open.mem_nhds hq)).differentiableAt (by simp)
  have hlie_alpha : lieDerivForm L_m α_m (z, w) = 0 := by
    rw [lieDerivForm_eq_cartan hLm_diff hα_m_diff, hd_alpha_all (z, w) hq,
      hL_dalpha_zero (z, w) hq, zero_add]
    have hev : interiorForm L_m α_m =ᶠ[𝓝 (z, w)]
        fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (E × (Fin n → ℝ)) (Fin 0) (-(m ^ 2)) := by
      filter_upwards [hUz_prod_open.mem_nhds hq] with p hp; exact hL_alpha_const p hp
    rw [hev.extDeriv_eq, extDeriv_constOfIsEmpty]; ext v; simp
  have hfinrank_Q : Module.finrank ℝ (E × (Fin n → ℝ)) = 2 * n + 1 := by
    rw [Module.finrank_prod]
    change Module.finrank ℝ (TangentSpace I x₀) + _ = _
    rw [finrank_tangentSpace_of_isLorentzianMetric hg x₀, Module.finrank_fin_fun]; omega
  have hd_top_zero : ∀ (θ : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ)
      (p : E × (Fin n → ℝ)), extDeriv θ p = 0 := fun θ p ↦
    continuousAlternatingMap_eq_zero_of_finrank_lt (by omega) (extDeriv θ p)
  have hpow_info := extDeriv_wedgePow_eq_zero_of_extDeriv_eq_zero hUz_prod_open hdα_m_smooth
    hd_dalpha_all n
  have hvol_smooth : ContDiffOn ℝ ∞ vol_m (U_z ×ˢ Set.univ) := by
    have hw_sm : ContDiffOn ℝ ∞ (fun p ↦ (α_m p).wedge ((dα_m p).wedgePow n))
        (U_z ×ˢ Set.univ) := by
      simpa only [ContinuousAlternatingMap.wedge_def] using
        contDiffOn_const.pairedWedge hα_m_smooth hpow_info.1
    exact hw_sm.const_smul (massShellVolumeConst n m)
  let e_cast := reindexForm (V := E × (Fin n → ℝ)) (finCongr (Nat.add_comm 1 (2 * n)))
  have hvol'_smooth : ContDiffOn ℝ ∞ vol_m' (U_z ×ˢ Set.univ) :=
    e_cast.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hvol_smooth
  have hη_eq_pow : ∀ p ∈ U_z ×ˢ (Set.univ : Set (Fin n → ℝ)),
      η_m p = (-(m ^ 2) * massShellVolumeConst n m) • (dα_m p).wedgePow n := by
    intro p hp
    ext v
    dsimp only [η_m, interiorForm, vol_m']
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, reindexForm_apply]
    dsimp only [vol_m]
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, smul_eq_mul, ContinuousAlternatingMap.wedge_def]
    cases n with
    | zero =>
      rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right]
      have hw0 : (dα_m p).wedgePow 0 v = 1 :=
        ContinuousAlternatingMap.wedgePow_zero_apply (dα_m p) v
      have hw00 : (dα_m p).wedgePow 0 0 = 1 :=
        ContinuousAlternatingMap.wedgePow_zero_apply (dα_m p) 0
      simp only [ContinuousLinearMap.mul_apply', hw0, hw00, mul_one]
      have hvec0 : (Matrix.vecCons (L_m p) v ∘ finCongr (Nat.add_comm 1 0)) = ![L_m p] := by
        funext i; fin_cases i; rfl
      have hL_val : α_m p ![L_m p] = -(m ^ 2) := by
        have h1 := DFunLike.congr_fun (hL_alpha_const p hp) ![]
        simpa [interiorForm] using h1
      rw [hvec0, hL_val]; ring
    | succ k =>
      have hdeg_k : 1 + (2 * k + 1) = 2 * (k + 1) := by omega
      have hcons_cast :
          (Matrix.vecCons (L_m p) v ∘ finCongr (Nat.add_comm 1 (2 * (k + 1)))) =
            Matrix.vecCons (L_m p) (v ∘ Fin.cast hdeg_k) := by
        funext r; rcases r with ⟨_ | j, hj⟩ <;> rfl
      rw [hcons_cast]
      have hcurry := ContinuousAlternatingMap.curryLeft_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (α_m p) ((dα_m p).wedgePow (k + 1)) (L_m p) (v ∘ Fin.cast hdeg_k)
      rw [ContinuousAlternatingMap.curryLeft_apply_apply] at hcurry
      rw [hcurry]
      have hterm2_zero :
          ((dα_m p).wedgePow (k + 1)).curryLeft (L_m p) = 0 := by
        rw [ContinuousAlternatingMap.curryLeft_eq_curryLeftTopological]
        exact ContinuousAlternatingMap.curryLeftTopological_wedgePow_succ_eq_zero (dα_m p) k
          fun w ↦ by
            have hz0 := DFunLike.congr_fun (hL_dalpha_zero p hp) ![w]
            simpa using hz0
      have hα_L : (α_m p).curryLeft (L_m p) =
          ContinuousAlternatingMap.constOfIsEmpty ℝ (E × (Fin (k + 1) → ℝ)) (Fin 0) (-(m ^ 2)) :=
        hL_alpha_const p hp
      rw [hterm2_zero, ContinuousAlternatingMap.pairedWedge_zero_right,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero, add_zero, hα_L,
        ContinuousAlternatingMap.pairedWedge_apply_zero_left]
      simp only [ContinuousLinearMap.mul_apply', Function.comp_def]
      rw [ContinuousAlternatingMap.constOfIsEmpty_apply]
      change massShellVolumeConst (k + 1) m * (-(m ^ 2) * (dα_m p).wedgePow (k + 1) v) = _
      ring
  have hd_omega_q : extDeriv η_m (z, w) = 0 := by
    have hev : η_m =ᶠ[𝓝 (z, w)]
        ((-(m ^ 2) * massShellVolumeConst n m) • fun p ↦ (dα_m p).wedgePow n) := by
      filter_upwards [hUz_prod_open.mem_nhds hq] with p hp; exact hη_eq_pow p hp
    rw [hev.extDeriv_eq, extDeriv_smul, hpow_info.2 (z, w) hq, smul_zero]
  have hd_vol_q : extDeriv vol_m' (z, w) = 0 := hd_top_zero vol_m' (z, w)
  have hvol'_diff : DifferentiableAt ℝ vol_m' (z, w) :=
    (hvol'_smooth.contDiffAt (hUz_prod_open.mem_nhds hq)).differentiableAt (by simp)
  have hlie_vol_q : lieDerivForm L_m vol_m' (z, w) = 0 := by
    rw [lieDerivForm_eq_cartan hLm_diff hvol'_diff, hd_vol_q, hd_omega_q,
      ContinuousAlternatingMap.curryLeft_zero, zero_apply, add_zero]
  have hη_smooth : ContDiffOn ℝ ∞ η_m (U_z ×ˢ Set.univ) :=
    contDiffOn_interiorForm hLm_smooth hvol'_smooth
  have hη_diff : DifferentiableAt ℝ η_m (z, w) :=
    (hη_smooth.contDiffAt (hUz_prod_open.mem_nhds hq)).differentiableAt (by simp)
  have hlie_omega_q : lieDerivForm L_m η_m (z, w) = 0 := by
    cases n with
    | zero =>
      have hη0_const : η_m =ᶠ[𝓝 (z, w)]
          fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (E × (Fin 0 → ℝ)) (Fin 0)
            (-(m ^ 2) * massShellVolumeConst 0 m) := by
        filter_upwards [hUz_prod_open.mem_nhds hq] with p hp; rw [hη_eq_pow p hp]; ext u; simp
      ext u; rw [lieDerivForm_apply, hη0_const.fderiv_eq]; simp
    | succ k =>
      rw [lieDerivForm_eq_cartan (r := 2 * k + 1) hLm_diff hη_diff, hd_omega_q,
        ContinuousAlternatingMap.curryLeft_zero, zero_apply, zero_add]
      rw [show interiorForm L_m η_m = fun _ ↦ 0 from
        funext (interiorForm_self (r := 2 * k + 1) L_m vol_m')]
      ext u; rw [extDeriv_apply (differentiableAt_const 0)]; simp
  have hdα_pow_ne_zero : (dα_m (z, w)).wedgePow n ≠ 0 :=
    cartan_dalpha_wedgePow_ne_zero hUz_open hUz_tgt E_z hι_smooth hι_fst_eq hπ_pair hz w
  have hη_ne_zero : η_m (z, w) ≠ 0 := fun hzero ↦ by
    have hcoeff : -(m ^ 2) * massShellVolumeConst n m ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hm.ne'))
        (div_ne_zero (pow_ne_zero _ (by norm_num))
          (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hm.ne'))
    have heq := hη_eq_pow (z, w) hq; rw [hzero] at heq
    exact hdα_pow_ne_zero ((smul_eq_zero.mp heq.symm).resolve_left hcoeff)
  have hvol'_ne_zero : vol_m' (z, w) ≠ 0 := fun hzero ↦ hη_ne_zero (by
    ext v; dsimp only [η_m, interiorForm]
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, hzero]; rfl)
  have hL_η_annihilate : ∀ (i : Fin (2 * n)) (v : Fin (2 * n) → E × (Fin n → ℝ)),
      v i = L_m (z, w) → η_m (z, w) v = 0 := fun i v hv ↦ by
    dsimp only [η_m, interiorForm]; rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    exact (vol_m' (z, w)).map_eq_zero_of_eq (Matrix.vecCons (L_m (z, w)) v)
      (i := 0) (j := i.succ) (by simp [hv]) (Fin.succ_ne_zero i).symm
  refine ⟨hvol'_ne_zero, hη_ne_zero, hη_eq_pow (z, w) hq, hL_η_annihilate,
    hd_alpha_all (z, w) hq, hlie_alpha, hd_vol_q, hlie_vol_q, hd_omega_q, hlie_omega_q, ?_⟩
  intro F hF
  have hFvol_diff : DifferentiableAt ℝ (fun p ↦ F p • vol_m' p) (z, w) := hF.smul hvol'_diff
  have hint_Fvol : interiorForm L_m (fun p ↦ F p • vol_m' p) = fun p ↦ F p • η_m p := by
    ext p v; rfl
  have hcartan_F := lieDerivForm_eq_cartan hLm_diff hFvol_diff
  rw [lieDerivForm_smul hF hvol'_diff, hlie_vol_q, smul_zero, add_zero,
    hd_top_zero (fun p ↦ F p • vol_m' p) (z, w), ContinuousAlternatingMap.curryLeft_zero,
    zero_apply, zero_add, hint_Fvol] at hcartan_F
  exact hcartan_F.symm

end ChartSymplecticCalculus

end Papers.arxiv_2403_12270
