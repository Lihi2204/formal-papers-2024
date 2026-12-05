module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Cian Luke
   Martin, Gabriele Tartaglino-Mazzucchelli, "Flows in the Space of Interacting Chiral Boson
   Theories", arXiv:2403.18242 (v3), https://arxiv.org/abs/2403.18242, DOI:
   https://doi.org/10.1103/PhysRevD.110.046005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18242.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Chern-Simons Boundary Duals and Twisted Self-Duality (`arXiv:2403.18242`, Sections 3.1-3.2)

Formalizes bulk $U(1)$ Chern-Simons boundary localization, boundary terms $f(S, P)$, boundary
currents $(J, \overbar{J})$, the infinitesimal self-duality rotation PDE, the complexified 2D
Hodge star, non-linear twist operators $(\mathcal{T}, \overbar{\mathcal{T}})$, four chiral
projectors, and wedge compatibility under standard Lean axioms.
-/

public section

open Matrix MeasureTheory TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2403_18242

/-! ### Upper Half-Plane Boundary and Euclidean Metric Volume Factor -/

/-- The 2D upper half-plane $\mathcal{H}_2^+ = \{(x, y) \in \mathbb{R}^2 \mid y \ge 0\}$. -/
def upperHalfPlane : Set (ℝ × ℝ) := {p | 0 ≤ p.2}
@[simp] theorem mem_upperHalfPlane_iff (p : ℝ × ℝ) : p ∈ upperHalfPlane ↔ 0 ≤ p.2 := by
  rw [upperHalfPlane, Set.mem_ofPred_eq]
/-- The 1D boundary $\partial\mathcal{H}_2^+ = \{(x, 0) \mid x \in \mathbb{R}\}$. -/
def upperHalfPlaneBoundary : Set (ℝ × ℝ) := {p | p.2 = 0}
@[simp] theorem mem_upperHalfPlaneBoundary_iff (p : ℝ × ℝ) :
    p ∈ upperHalfPlaneBoundary ↔ p.2 = 0 := by rw [upperHalfPlaneBoundary, Set.mem_ofPred_eq]
/-- The 3D bulk spacetime $\mathcal{M}_3 = \mathcal{H}_2^+ \times \mathbb{R}_t$. -/
def upperHalfPlane3D : Set ((ℝ × ℝ) × ℝ) := {p | 0 ≤ p.1.2}
@[simp] theorem mem_upperHalfPlane3D_iff (p : (ℝ × ℝ) × ℝ) :
    p ∈ upperHalfPlane3D ↔ 0 ≤ p.1.2 := by rw [upperHalfPlane3D, Set.mem_ofPred_eq]
lemma frontier_upperHalfPlane_eq : frontier upperHalfPlane = upperHalfPlaneBoundary := by
  rw [show upperHalfPlane = (Set.univ : Set ℝ) ×ˢ Set.Ici 0 by ext ⟨x, y⟩; simp,
    frontier_univ_prod_eq, frontier_Ici]; ext ⟨x, y⟩; simp
lemma wwbarMetric_det : wwbarMetric.det = -(1 / 4 : ℝ) := by
  rw [Matrix.det_fin_two, wwbarMetric_apply, wwbarMetric_apply]; norm_num
lemma wwbarInvMetric_det : wwbarInvMetric.det = -(4 : ℝ) := by
  rw [Matrix.det_fin_two, wwbarInvMetric_apply, wwbarInvMetric_apply]; norm_num

/-- Principal square root $\sqrt{g} = (\det g_{\alpha\beta})^{1/2}$ in $(w, \overbar{w})$. -/
noncomputable def sqrtDetWWbar : ℂ := (wwbarMetric.det : ℂ) ^ ((1 / 2 : ℝ) : ℂ)
theorem sqrtDetWWbar_def :
    sqrtDetWWbar = (wwbarMetric.det : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by rw [sqrtDetWWbar]
lemma sqrtDetWWbar_eq : sqrtDetWWbar = Complex.I / 2 := by
  rw [sqrtDetWWbar_def, wwbarMetric_det, Complex.cpow_def_of_ne_zero (by norm_num)]
  have hp : (0 : ℝ) < 1 / 4 := by norm_num
  rw [show ((-(1 / 4 : ℝ) : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
    Complex.log_ofReal_mul hp (by norm_num), Complex.log_neg_one, add_mul, Complex.exp_add]
  have h1 : Complex.exp ((Real.log (1 / 4 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.exp_mul, Real.exp_log hp,
      ← Real.sqrt_eq_rpow]; norm_num
  have h2 : Complex.exp ((Real.pi * Complex.I) * ((1 / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show (Real.pi * Complex.I) * ((1 / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]; simp
  rw [h1, h2]; ring
lemma sqrtDetWWbar_sq : sqrtDetWWbar ^ 2 = (wwbarMetric.det : ℂ) := by
  rw [sqrtDetWWbar_eq, wwbarMetric_det, div_pow, Complex.I_sq]; norm_num

/-! ### Bulk Chern-Simons Variation and 3-Box Boundary Localization -/

section BulkForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Leibniz identity $d(A \wedge \delta A) = dA \wedge \delta A - A \wedge d(\delta A)$. -/
lemma cs_oneForm_wedge_leibniz (A δA : SmoothForm I M ℝ 1) (x : M)
    (v : Fin 3 → TangentSpace I x) : mextDeriv (SmoothForm.wedge A δA).1 x v =
      (SmoothForm.wedge (mextDerivₗ I 1 A) δA).1 x
          (v ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by omega)) -
        (SmoothForm.wedge A (mextDerivₗ I 1 δA)).1 x
          (v ∘ Fin.cast (show 1 + (1 + 1) = 1 + 1 + 1 by omega)) := by
  rw [SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply]
  simp only [pow_one, neg_smul, one_smul, ← sub_eq_add_neg, SmoothForm.coe_wedge,
    mextDerivₗ_apply]

/-- Smooth 1-form bulk Chern-Simons variation identity. -/
lemma cs_oneForm_variation_identity (A δA : SmoothForm I M ℝ 1) (x : M)
    (v : Fin 3 → TangentSpace I x) :
    (SmoothForm.wedge δA (mextDerivₗ I 1 A)).1 x v +
        (SmoothForm.wedge A (mextDerivₗ I 1 δA)).1 x v =
      2 * (SmoothForm.wedge δA (mextDerivₗ I 1 A)).1 x v -
        mextDeriv (SmoothForm.wedge A δA).1 x v := by
  have h1 := cs_oneForm_wedge_leibniz A δA x v
  have h2 := SmoothForm.wedge_comm δA (mextDerivₗ I 1 A) x v
  simp only [Fin.cast_refl, Function.comp_id, Nat.mul_one, mul_comm 1 2, pow_two, neg_mul,
    one_mul, neg_neg, one_smul] at h1 h2; linarith

/-- Symmetric-matrix multi-component bulk Chern-Simons variation identity. -/
lemma cs_multiForm_variation_identity {N : ℕ} (k : Matrix (Fin N) (Fin N) ℝ) (hk : kᵀ = k)
    (A δA : Fin N → SmoothForm I M ℝ 1) (x : M) (v : Fin 3 → TangentSpace I x) :
    ∑ i : Fin N, ∑ j : Fin N, k i j * ((SmoothForm.wedge (δA i) (mextDerivₗ I 1 (A j))).1 x v +
        (SmoothForm.wedge (A i) (mextDerivₗ I 1 (δA j))).1 x v) =
      2 * (∑ i : Fin N, ∑ j : Fin N,
          k i j * (SmoothForm.wedge (δA i) (mextDerivₗ I 1 (A j))).1 x v) -
        mextDeriv (∑ i : Fin N, ∑ j : Fin N, k i j • SmoothForm.wedge (A i) (δA j)).1 x v := by
  have hsum1 : mextDeriv (∑ i, ∑ j, k i j • SmoothForm.wedge (A i) (δA j)).1 x v =
      ∑ i, ∑ j, k i j * mextDeriv (SmoothForm.wedge (A i) (δA j)).1 x v := by
    rw [← mextDerivₗ_apply]; simp [mextDerivₗ_apply]
  have hterm : ∀ i j, mextDeriv (SmoothForm.wedge (A i) (δA j)).1 x v = (SmoothForm.wedge (δA j)
      (mextDerivₗ I 1 (A i))).1 x v - (SmoothForm.wedge (A i) (mextDerivₗ I 1 (δA j))).1 x v :=
    fun i j ↦ by linarith [cs_oneForm_variation_identity (A i) (δA j) x v]
  have hswap : ∑ i, ∑ j, k i j * (SmoothForm.wedge (δA j) (mextDerivₗ I 1 (A i))).1 x v =
      ∑ i, ∑ j, k i j * (SmoothForm.wedge (δA i) (mextDerivₗ I 1 (A j))).1 x v := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show k j i = k i j by simpa [Matrix.transpose_apply] using congrArg (· i j) hk]
  rw [hsum1]; simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib,
    hswap]; ring

/-- Under bulk EOM $dA_j = 0$, the variation localizes to an exact form. -/
lemma cs_multiForm_variation_onShell {N : ℕ} (k : Matrix (Fin N) (Fin N) ℝ) (hk : kᵀ = k)
    (A δA : Fin N → SmoothForm I M ℝ 1) (heom : ∀ j, mextDerivₗ I 1 (A j) = 0) (x : M)
    (v : Fin 3 → TangentSpace I x) :
    ∑ i : Fin N, ∑ j : Fin N, k i j * ((SmoothForm.wedge (δA i) (mextDerivₗ I 1 (A j))).1 x v +
        (SmoothForm.wedge (A i) (mextDerivₗ I 1 (δA j))).1 x v) =
      - mextDeriv (∑ i : Fin N, ∑ j : Fin N, k i j • SmoothForm.wedge (A i) (δA j)).1 x v := by
  rw [cs_multiForm_variation_identity k hk A δA x v]
  simp [fun i j ↦ show (SmoothForm.wedge (δA i) (mextDerivₗ I 1 (A j))).1 x v = 0 by
    rw [heom j, map_zero]; rfl]

/-- Bulk gauge variation $\delta A = d\Lambda$ yields $d(dA \wedge \Lambda)$. -/
lemma cs_gauge_variation_eq (A : SmoothForm I M ℝ 1) (Λ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    (v : Fin 3 → TangentSpace I x) : let δA := mextDerivₗ I 0 (SmoothForm.ofFunction Λ);
    (SmoothForm.wedge δA (mextDerivₗ I 1 A)).1 x v +
        (SmoothForm.wedge A (mextDerivₗ I 1 δA)).1 x v =
      mextDeriv (SmoothForm.wedge (mextDerivₗ I 1 A) (SmoothForm.ofFunction Λ)).1 x
        (v ∘ Fin.cast (show (1 + 1) + 0 + 1 = 1 + (1 + 1) by omega)) := by
  have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 (SmoothForm.ofFunction Λ)) = 0 :=
    LinearMap.congr_fun (TauCeti.mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) 0) _
  have hcomm := SmoothForm.wedge_comm (mextDerivₗ I 0 (SmoothForm.ofFunction Λ))
    (mextDerivₗ I 1 A) x v
  simp only [mul_comm 1 2, Nat.mul_one, pow_two, neg_mul, one_mul, neg_neg, one_smul] at hcomm
  dsimp only; rw [show (SmoothForm.wedge A (mextDerivₗ I 1 (mextDerivₗ I 0
      (SmoothForm.ofFunction Λ)))).1 x v = 0 by rw [hd2, map_zero]; rfl, add_zero, hcomm,
    SmoothForm.coe_wedge, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply, show mextDeriv
      (mextDerivₗ I 1 A).1 = 0 by rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv],
    show (0 : RoughForm I M ℝ (1 + 1 + 1)).wedge (SmoothForm.ofFunction Λ).1 = 0 by ext y u; simp,
    ← mextDerivₗ_apply]; simp

lemma cs_gauge_variation_vanishes_onShell (A : SmoothForm I M ℝ 1)
    (Λ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (heom : mextDerivₗ I 1 A = 0) (x : M)
    (v : Fin 3 → TangentSpace I x) : let δA := mextDerivₗ I 0 (SmoothForm.ofFunction Λ);
    (SmoothForm.wedge δA (mextDerivₗ I 1 A)).1 x v +
      (SmoothForm.wedge A (mextDerivₗ I 1 δA)).1 x v = 0 := by
  have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 (SmoothForm.ofFunction Λ)) = 0 :=
    LinearMap.congr_fun (TauCeti.mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) 0) _
  dsimp only; rw [heom, hd2, map_zero, map_zero]; simp

lemma cs_gauge_variation_bdry_vanishes_of_param_zero (A : SmoothForm I M ℝ 1)
    (Λ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) {x : M} (hΛ : Λ x = 0) (v : Fin 2 → TangentSpace I x) :
    (SmoothForm.wedge (mextDerivₗ I 1 A) (SmoothForm.ofFunction Λ)).1 x v = 0 := by
  rw [SmoothForm.wedge_apply_zero_right,
    congrFun (SmoothForm.ofFunction_apply_zero (I := I) Λ) x, hΛ, mul_zero]
end BulkForms

/-! ### 3D Box Boundary Localization via the Divergence Theorem -/

/-- The totally antisymmetric 3D Levi-Civita symbol $\varepsilon^{\mu\nu\rho}$. -/
def leviCivita3 (μ ν ρ : Fin 3) : ℝ :=
  if (μ = 0 ∧ ν = 1 ∧ ρ = 2) ∨ (μ = 1 ∧ ν = 2 ∧ ρ = 0) ∨ (μ = 2 ∧ ν = 0 ∧ ρ = 1) then 1
  else if (μ = 0 ∧ ν = 2 ∧ ρ = 1) ∨ (μ = 2 ∧ ν = 1 ∧ ρ = 0) ∨ (μ = 1 ∧ ν = 0 ∧ ρ = 2) then -1
  else 0
theorem leviCivita3_def (μ ν ρ : Fin 3) : leviCivita3 μ ν ρ =
    if (μ = 0 ∧ ν = 1 ∧ ρ = 2) ∨ (μ = 1 ∧ ν = 2 ∧ ρ = 0) ∨ (μ = 2 ∧ ν = 0 ∧ ρ = 1) then 1
    else if (μ = 0 ∧ ν = 2 ∧ ρ = 1) ∨ (μ = 2 ∧ ν = 1 ∧ ρ = 0) ∨ (μ = 1 ∧ ν = 0 ∧ ρ = 2) then -1
    else 0 := by rw [leviCivita3]

/-- Cross-product vector field $F^\mu = \varepsilon^{\mu\nu\rho} A_\nu \delta A_\rho$. -/
def csCrossField (A δA : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) (μ : Fin 3) : ℝ :=
  ∑ ν : Fin 3, ∑ ρ : Fin 3, leviCivita3 μ ν ρ * A x ν * δA x ρ
theorem csCrossField_def (A δA : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) (μ : Fin 3) :
    csCrossField A δA x μ = ∑ ν : Fin 3, ∑ ρ : Fin 3, leviCivita3 μ ν ρ * A x ν * δA x ρ := by
  rw [csCrossField]

private lemma continuousOn_sum3 {X : Type*} [TopologicalSpace X] {f : Fin 3 → X → ℝ} {s : Set X}
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i : Fin 3, f i x) s := by
  simpa [Fin.sum_univ_three] using ((hf 0).fun_add (hf 1)).fun_add (hf 2)

private noncomputable def csCrossFieldDeriv (A δA : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A' δA' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun μ : Fin 3 ↦
  ∑ ν : Fin 3, ∑ ρ : Fin 3, (leviCivita3 μ ν ρ : ℝ) • (δA x ρ •
    ((ContinuousLinearMap.proj ν).comp (A' x)) + A x ν • ((ContinuousLinearMap.proj ρ).comp
      (δA' x)))

private lemma hasFDerivAt_csCrossField (A δA : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A' δA' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) {x : Fin 3 → ℝ}
    (hA : HasFDerivAt A (A' x) x) (hδA : HasFDerivAt δA (δA' x) x) :
    HasFDerivAt (csCrossField A δA) (csCrossFieldDeriv A δA A' δA' x) x := by
  refine hasFDerivAt_pi.2 fun μ ↦ ?_; simp_rw [csCrossField_def]
  refine HasFDerivAt.fun_sum fun ν _ ↦ HasFDerivAt.fun_sum fun ρ _ ↦ ?_
  have hAν := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) ν).hasFDerivAt.comp x hA
  have hδAρ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) ρ).hasFDerivAt.comp x hδA
  convert (hAν.mul hδAρ).const_mul (leviCivita3 μ ν ρ) using 1 <;>
    [ext y; ext v] <;> simp <;> ring

/-- On a 3-box $[a, b]$, the bulk integral of
$\varepsilon^{\mu\nu\rho} \partial_\mu(A_\nu \delta A_\rho)$ localizes to the 2D faces. -/
theorem cs_box_boundary_localization (a b : Fin 3 → ℝ) (hle : a ≤ b)
    (A δA : (Fin 3 → ℝ) → Fin 3 → ℝ) (A' δA' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (s : Set (Fin 3 → ℝ)) (hs : s.Countable) (HcA : ContinuousOn A (Set.Icc a b))
    (HcδA : ContinuousOn δA (Set.Icc a b))
    (HdA : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s, HasFDerivAt A (A' x) x)
    (HdδA : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s, HasFDerivAt δA (δA' x) x)
    (Hi : IntegrableOn (fun x ↦ ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ ρ : Fin 3, leviCivita3 μ ν ρ *
      (A' x (Pi.single μ 1) ν * δA x ρ + A x ν * δA' x (Pi.single μ 1) ρ)) (Set.Icc a b)) :
    (∫ x in Set.Icc a b, ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ ρ : Fin 3, leviCivita3 μ ν ρ *
      (A' x (Pi.single μ 1) ν * δA x ρ + A x ν * δA' x (Pi.single μ 1) ρ)) =
      ∑ μ : Fin 3, ((∫ y in Set.Icc (a ∘ μ.succAbove) (b ∘ μ.succAbove),
          csCrossField A δA (μ.insertNth (b μ) y) μ) - ∫ y in Set.Icc (a ∘ μ.succAbove)
            (b ∘ μ.succAbove), csCrossField A δA (μ.insertNth (a μ) y) μ) := by
  have hdiv : ∀ x, (∑ μ : Fin 3, csCrossFieldDeriv A δA A' δA' x (Pi.single μ 1) μ) =
      ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ ρ : Fin 3, leviCivita3 μ ν ρ * (A' x (Pi.single μ 1) ν *
        δA x ρ + A x ν * δA' x (Pi.single μ 1) ρ) := fun x ↦ Finset.sum_congr rfl fun μ _ ↦ by
    simp only [csCrossFieldDeriv, ContinuousLinearMap.pi_apply, FunLike.coe_sum, FunLike.coe_smul,
      add_apply, ContinuousLinearMap.coe_comp, ContinuousLinearMap.proj_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun ρ _ ↦ by ring
  simpa only [hdiv] using MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hle
    (csCrossField A δA) (csCrossFieldDeriv A δA A' δA') s hs (continuousOn_pi.2 fun μ ↦ by
      simp_rw [csCrossField_def]; exact continuousOn_sum3 fun ν ↦ continuousOn_sum3 fun ρ ↦
        (continuousOn_const.mul ((continuous_apply ν).comp_continuousOn HcA)).mul
          ((continuous_apply ρ).comp_continuousOn HcδA))
    (fun x hx ↦ hasFDerivAt_csCrossField A δA A' δA' (HdA x hx) (HdδA x hx))
    (by simpa only [hdiv] using Hi)

/-- Specialization of `cs_box_boundary_localization` to $C^1$ gauge fields on $\mathbb{R}^3$. -/
lemma cs_box_boundary_localization_of_contDiff (a b : Fin 3 → ℝ) (hle : a ≤ b)
    (A δA : (Fin 3 → ℝ) → Fin 3 → ℝ) (hA : ContDiff ℝ 1 A) (hδA : ContDiff ℝ 1 δA) :
    (∫ x in Set.Icc a b, ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ ρ : Fin 3, leviCivita3 μ ν ρ *
      (fderiv ℝ A x (Pi.single μ 1) ν * δA x ρ + A x ν * fderiv ℝ δA x (Pi.single μ 1) ρ)) =
      ∑ μ : Fin 3, ((∫ y in Set.Icc (a ∘ μ.succAbove) (b ∘ μ.succAbove),
          csCrossField A δA (μ.insertNth (b μ) y) μ) - ∫ y in Set.Icc (a ∘ μ.succAbove)
            (b ∘ μ.succAbove), csCrossField A δA (μ.insertNth (a μ) y) μ) := by
  have hc : ∀ (F : (Fin 3 → ℝ) → Fin 3 → ℝ), ContDiff ℝ 1 F → ∀ μ ν,
      ContinuousOn (fun x ↦ fderiv ℝ F x (Pi.single μ 1) ν) (Set.Icc a b) := fun F hF μ ν ↦
    ((continuous_apply ν).comp ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ)
      (Pi.single μ 1)).continuous.comp (hF.continuous_fderiv one_ne_zero))).continuousOn
  exact cs_box_boundary_localization a b hle A δA (fderiv ℝ A) (fderiv ℝ δA) ∅
    Set.countable_empty hA.continuous.continuousOn hδA.continuous.continuousOn
    (fun x _ ↦ (hA.differentiable one_ne_zero x).hasFDerivAt) (fun x _ ↦
      (hδA.differentiable one_ne_zero x).hasFDerivAt) ((continuousOn_sum3 fun μ ↦
        continuousOn_sum3 fun ν ↦ continuousOn_sum3 fun ρ ↦ continuousOn_const.mul (((hc A hA
          μ ν).mul ((continuous_apply ρ).comp hδA.continuous).continuousOn).add
            (((continuous_apply ν).comp hA.continuous).continuousOn.mul
              (hc δA hδA μ ρ)))).integrableOn_compact isCompact_Icc)

/-! ### Boundary Invariants $S, P$, Boundary Currents, and Holomorphic Limit -/

private lemma sym_sum_mulVec_dot {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) (hK : Kᵀ = K)
    (u v : Fin M → ℂ) : ∑ i, ∑ j, K i j * (u i * v j) = (K *ᵥ u) ⬝ᵥ v := by
  rw [Finset.sum_comm]; simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show K i j = K j i by simpa [Matrix.transpose_apply] using congrArg (· j i) hK]; ring

private lemma sym_dot_mulVec_comm {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) (hK : Kᵀ = K)
    (u v : Fin M → ℂ) : u ⬝ᵥ (K *ᵥ v) = v ⬝ᵥ (K *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK, dotProduct_comm]

/-- Sector quadratic $\frac{1}{2} k^{ij} g^{\alpha\beta} A_{i\alpha} A_{j\beta}$. -/
noncomputable def csSectorQuad {N : ℕ} (k : Matrix (Fin N) (Fin N) ℂ) (Aw Awb : Fin N → ℂ) : ℂ :=
  (∑ α : Fin 2, ∑ β : Fin 2, (wwbarInvMetric α β : ℂ) *
    (∑ i : Fin N, ∑ j : Fin N, k i j * (![Aw, Awb] α i) * (![Aw, Awb] β j))) / 2
theorem csSectorQuad_def {N : ℕ} (k : Matrix (Fin N) (Fin N) ℂ) (Aw Awb : Fin N → ℂ) :
    csSectorQuad k Aw Awb = (∑ α : Fin 2, ∑ β : Fin 2, (wwbarInvMetric α β : ℂ) *
      (∑ i : Fin N, ∑ j : Fin N, k i j * (![Aw, Awb] α i) * (![Aw, Awb] β j))) / 2 := by
  rw [csSectorQuad]
lemma csSectorQuad_eq {N : ℕ} (k : Matrix (Fin N) (Fin N) ℂ) (hk : kᵀ = k)
    (Aw Awb : Fin N → ℂ) : csSectorQuad k Aw Awb = 2 * (Aw ⬝ᵥ (k *ᵥ Awb)) := by
  rw [csSectorQuad_def, Fin.sum_univ_two]; simp_rw [Fin.sum_univ_two]
  simp only [wwbarInvMetric_apply, Fin.isValue, ↓reduceIte, Complex.ofReal_zero, zero_mul,
    zero_ne_one, one_ne_zero, Complex.ofReal_ofNat, zero_add, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hdot : ∀ u v : Fin N → ℂ, ∑ i, ∑ j, k i j * u i * v j = u ⬝ᵥ (k *ᵥ v) := fun u v ↦ by
    simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum] using
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot Aw Awb, hdot Awb Aw, sym_dot_mulVec_comm k hk Awb Aw]; ring

/-- Boundary $O(N) \times O(\overbar{N})$ invariant $S$. -/
noncomputable def csBoundaryS {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (Aw Awb : Fin N → ℂ) (Abarw Abarwb : Fin NBar → ℂ) :
    ℂ := csSectorQuad k Aw Awb + csSectorQuad kBar Abarw Abarwb
theorem csBoundaryS_def {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (Aw Awb : Fin N → ℂ) (Abarw Abarwb : Fin NBar → ℂ) :
    csBoundaryS k kBar Aw Awb Abarw Abarwb =
      csSectorQuad k Aw Awb + csSectorQuad kBar Abarw Abarwb := by rw [csBoundaryS]
/-- Boundary $O(N) \times O(\overbar{N})$ invariant $P$. -/
noncomputable def csBoundaryP {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (Aw Awb : Fin N → ℂ) (Abarw Abarwb : Fin NBar → ℂ) :
    ℂ := csSectorQuad k Aw Awb - csSectorQuad kBar Abarw Abarwb
theorem csBoundaryP_def {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (Aw Awb : Fin N → ℂ) (Abarw Abarwb : Fin NBar → ℂ) :
    csBoundaryP k kBar Aw Awb Abarw Abarwb =
      csSectorQuad k Aw Awb - csSectorQuad kBar Abarw Abarwb := by rw [csBoundaryP]
lemma csBoundaryS_eq {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ) (hk : kᵀ = k)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (hkBar : kBarᵀ = kBar) (Aw Awb : Fin N → ℂ)
    (Abarw Abarwb : Fin NBar → ℂ) : csBoundaryS k kBar Aw Awb Abarw Abarwb =
      2 * (Aw ⬝ᵥ (k *ᵥ Awb) + Abarw ⬝ᵥ (kBar *ᵥ Abarwb)) := by
  rw [csBoundaryS_def, csSectorQuad_eq k hk, csSectorQuad_eq kBar hkBar]; ring
lemma csBoundaryP_eq {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ) (hk : kᵀ = k)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (hkBar : kBarᵀ = kBar) (Aw Awb : Fin N → ℂ)
    (Abarw Abarwb : Fin NBar → ℂ) : csBoundaryP k kBar Aw Awb Abarw Abarwb =
      2 * (Aw ⬝ᵥ (k *ᵥ Awb) - Abarw ⬝ᵥ (kBar *ᵥ Abarwb)) := by
  rw [csBoundaryP_def, csSectorQuad_eq k hk, csSectorQuad_eq kBar hkBar]; ring

section Currents
variable {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ) (kBar : Matrix (Fin NBar) (Fin NBar) ℂ)
  (fS fP : ℂ)
/-- Contravariant boundary current $J^w_i$. -/
noncomputable def csCurrentUpW (Awb : Fin N → ℂ) : Fin N → ℂ :=
  ((Complex.I / 2) * (fS + fP - 1)) • (k *ᵥ Awb)
/-- Contravariant boundary current $J^{\overbar{w}}_i$. -/
noncomputable def csCurrentUpWb (Aw : Fin N → ℂ) : Fin N → ℂ :=
  ((Complex.I / 2) * (fS + fP + 1)) • (k *ᵥ Aw)
/-- Covariant boundary current $J_w^i$. -/
noncomputable def csCurrentDownW (Aw : Fin N → ℂ) : Fin N → ℂ :=
  ((Complex.I / 4) * (fS + fP + 1)) • (k *ᵥ Aw)
/-- Covariant boundary current $J_{\overbar{w}}^i$. -/
noncomputable def csCurrentDownWb (Awb : Fin N → ℂ) : Fin N → ℂ :=
  ((Complex.I / 4) * (fS + fP - 1)) • (k *ᵥ Awb)
/-- Barred contravariant boundary current $\overbar{J}^w_{\overline{i}}$. -/
noncomputable def csCurrentBarUpW (Abarwb : Fin NBar → ℂ) : Fin NBar → ℂ :=
  ((Complex.I / 2) * (fS - fP + 1)) • (kBar *ᵥ Abarwb)
/-- Barred contravariant current $\overbar{J}^{\overbar{w}}_{\overline{i}}$. -/
noncomputable def csCurrentBarUpWb (Abarw : Fin NBar → ℂ) : Fin NBar → ℂ :=
  ((Complex.I / 2) * (fS - fP - 1)) • (kBar *ᵥ Abarw)
/-- Barred covariant boundary current $\overbar{J}_w^{\overline{i}}$. -/
noncomputable def csCurrentBarDownW (Abarw : Fin NBar → ℂ) : Fin NBar → ℂ :=
  ((Complex.I / 4) * (fS - fP - 1)) • (kBar *ᵥ Abarw)
/-- Barred covariant boundary current $\overbar{J}_{\overbar{w}}^{\overline{i}}$. -/
noncomputable def csCurrentBarDownWb (Abarwb : Fin NBar → ℂ) : Fin NBar → ℂ :=
  ((Complex.I / 4) * (fS - fP + 1)) • (kBar *ᵥ Abarwb)
/-- Two-component covariant current $(J_w^i, J_{\overbar{w}}^i)$. -/
noncomputable def csCurrentVec (Aw Awb : Fin N → ℂ) (i : Fin N) : Fin 2 → ℂ :=
  ![csCurrentDownW k fS fP Aw i, csCurrentDownWb k fS fP Awb i]
/-- Two-component barred covariant current
$(\overbar{J}_w^{\overline{i}}, \overbar{J}_{\overbar{w}}^{\overline{i}})$. -/
noncomputable def csCurrentBarVec (Abarw Abarwb : Fin NBar → ℂ) (ibar : Fin NBar) : Fin 2 → ℂ :=
  ![csCurrentBarDownW kBar fS fP Abarw ibar, csCurrentBarDownWb kBar fS fP Abarwb ibar]
@[simp] theorem csCurrentUpW_apply (Awb : Fin N → ℂ) (i : Fin N) : csCurrentUpW k fS fP Awb i =
    (Complex.I / 2) * (fS + fP - 1) * (k *ᵥ Awb) i := by rw [csCurrentUpW]; simp [mul_assoc]
@[simp] theorem csCurrentUpWb_apply (Aw : Fin N → ℂ) (i : Fin N) : csCurrentUpWb k fS fP Aw i =
    (Complex.I / 2) * (fS + fP + 1) * (k *ᵥ Aw) i := by rw [csCurrentUpWb]; simp [mul_assoc]
@[simp] theorem csCurrentDownW_apply (Aw : Fin N → ℂ) (i : Fin N) : csCurrentDownW k fS fP Aw i =
    (Complex.I / 4) * (fS + fP + 1) * (k *ᵥ Aw) i := by rw [csCurrentDownW]; simp [mul_assoc]
@[simp] theorem csCurrentDownWb_apply (Awb : Fin N → ℂ) (i : Fin N) :
    csCurrentDownWb k fS fP Awb i =
      (Complex.I / 4) * (fS + fP - 1) * (k *ᵥ Awb) i := by rw [csCurrentDownWb]; simp [mul_assoc]
@[simp] theorem csCurrentBarUpW_apply (Abarwb : Fin NBar → ℂ) (ibar : Fin NBar) :
    csCurrentBarUpW kBar fS fP Abarwb ibar = (Complex.I / 2) * (fS - fP + 1) *
      (kBar *ᵥ Abarwb) ibar := by rw [csCurrentBarUpW]; simp [mul_assoc]
@[simp] theorem csCurrentBarUpWb_apply (Abarw : Fin NBar → ℂ) (ibar : Fin NBar) :
    csCurrentBarUpWb kBar fS fP Abarw ibar = (Complex.I / 2) * (fS - fP - 1) *
      (kBar *ᵥ Abarw) ibar := by rw [csCurrentBarUpWb]; simp [mul_assoc]
@[simp] theorem csCurrentBarDownW_apply (Abarw : Fin NBar → ℂ) (ibar : Fin NBar) :
    csCurrentBarDownW kBar fS fP Abarw ibar = (Complex.I / 4) * (fS - fP - 1) *
      (kBar *ᵥ Abarw) ibar := by rw [csCurrentBarDownW]; simp [mul_assoc]
@[simp] theorem csCurrentBarDownWb_apply (Abarwb : Fin NBar → ℂ) (ibar : Fin NBar) :
    csCurrentBarDownWb kBar fS fP Abarwb ibar = (Complex.I / 4) * (fS - fP + 1) *
      (kBar *ᵥ Abarwb) ibar := by rw [csCurrentBarDownWb]; simp [mul_assoc]
@[simp] theorem csCurrentVec_apply (Aw Awb : Fin N → ℂ) (i : Fin N) (α : Fin 2) :
    csCurrentVec k fS fP Aw Awb i α =
      ![csCurrentDownW k fS fP Aw i, csCurrentDownWb k fS fP Awb i] α := by rw [csCurrentVec]
@[simp] theorem csCurrentBarVec_apply (Abarw Abarwb : Fin NBar → ℂ) (ibar : Fin NBar)
    (α : Fin 2) : csCurrentBarVec kBar fS fP Abarw Abarwb ibar α =
      ![csCurrentBarDownW kBar fS fP Abarw ibar,
        csCurrentBarDownWb kBar fS fP Abarwb ibar] α := by rw [csCurrentBarVec]
end Currents

/-- The 2D Levi-Civita tensor $\epsilon_{\alpha\beta}$ with $\epsilon_{w\overbar{w}} = 1$. -/
def leviCivita2D (α β : Fin 2) : ℂ := if α = β then 0 else if α = 0 then 1 else -1
@[simp] theorem leviCivita2D_apply (α β : Fin 2) :
    leviCivita2D α β = if α = β then 0 else if α = 0 then 1 else -1 := by rw [leviCivita2D]

/-- Lowering contravariant currents with `wwbarMetric` gives `csCurrentDownW/Wb`. -/
lemma csCurrentDown_eq_lower {N : ℕ} (k : Matrix (Fin N) (Fin N) ℂ) (fS fP : ℂ)
    (Aw Awb : Fin N → ℂ) (i : Fin N) : (∑ β : Fin 2, (wwbarMetric 0 β : ℂ) *
      ![csCurrentUpW k fS fP Awb i, csCurrentUpWb k fS fP Aw i] β = csCurrentDownW k fS fP Aw i)
    ∧ (∑ β : Fin 2, (wwbarMetric 1 β : ℂ) * ![csCurrentUpW k fS fP Awb i,
      csCurrentUpWb k fS fP Aw i] β = csCurrentDownWb k fS fP Awb i) := by
  refine ⟨?_, ?_⟩ <;> · simp only [Fin.sum_univ_two, Fin.isValue, wwbarMetric_apply, zero_ne_one,
    one_ne_zero, ↓reduceIte, Complex.ofReal_zero, zero_mul, add_zero, zero_add,
    Complex.ofReal_inv, Complex.ofReal_ofNat, one_div, Matrix.cons_val_zero, Matrix.cons_val_one,
    csCurrentUpW_apply, csCurrentUpWb_apply, csCurrentDownW_apply, csCurrentDownWb_apply]; ring

/-- Covariant current formulas agree with `csCurrentDown` and `csCurrentBarDown`. -/
lemma csCurrent_covariant_eq {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (fS fP : ℂ) (Aw Awb : Fin N → ℂ)
    (Abarw Abarwb : Fin NBar → ℂ) (i : Fin N) (ibar : Fin NBar) :
    let Aup : Fin 2 → Fin N → ℂ :=
      fun β j ↦ ∑ γ : Fin 2, (wwbarInvMetric β γ : ℂ) * ![Aw, Awb] γ j;
    let Abarup : Fin 2 → Fin NBar → ℂ :=
      fun β jbar ↦ ∑ γ : Fin 2, (wwbarInvMetric β γ : ℂ) * ![Abarw, Abarwb] γ jbar;
    ((Complex.I / 4) * ∑ β : Fin 2, ((wwbarMetric 0 β : ℂ) * (fS + fP) +
        (1 / 2 : ℂ) * leviCivita2D 0 β) * (k *ᵥ Aup β) i = csCurrentDownW k fS fP Aw i) ∧
    ((Complex.I / 4) * ∑ β : Fin 2, ((wwbarMetric 1 β : ℂ) * (fS + fP) +
        (1 / 2 : ℂ) * leviCivita2D 1 β) * (k *ᵥ Aup β) i = csCurrentDownWb k fS fP Awb i) ∧
    ((Complex.I / 4) * ∑ β : Fin 2, ((wwbarMetric 0 β : ℂ) * (fS - fP) - (1 / 2 : ℂ) *
        leviCivita2D 0 β) * (kBar *ᵥ Abarup β) ibar = csCurrentBarDownW kBar fS fP Abarw ibar) ∧
    ((Complex.I / 4) * ∑ β : Fin 2, ((wwbarMetric 1 β : ℂ) * (fS - fP) - (1 / 2 : ℂ) *
        leviCivita2D 1 β) * (kBar *ᵥ Abarup β) ibar =
      csCurrentBarDownWb kBar fS fP Abarwb ibar) := by
  dsimp only
  have hup : ∀ {M : ℕ} (u v : Fin M → ℂ) (β : Fin 2), (fun j ↦ ∑ γ : Fin 2,
      (wwbarInvMetric β γ : ℂ) * ![u, v] γ j) = ![(2 : ℂ) • v, (2 : ℂ) • u] β := fun u v β ↦ by
    fin_cases β <;> ext j <;> simp [Fin.sum_univ_two]
  simp_rw [hup Aw Awb, hup Abarw Abarwb]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, wwbarMetric_apply, leviCivita2D_apply,
    one_div, ↓reduceIte, zero_ne_one, one_ne_zero, Complex.ofReal_zero, Complex.ofReal_inv,
    Complex.ofReal_ofNat, csCurrentDownW_apply, csCurrentDownWb_apply, csCurrentBarDownW_apply,
    csCurrentBarDownWb_apply]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- On-shell boundary variation reproduces the contravariant boundary currents. -/
lemma cs_onshell_variation_eq_currents {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ) (hk : kᵀ = k)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (hkBar : kBarᵀ = kBar) (fS fP : ℂ)
    (Aw Awb δAw δAwb : Fin N → ℂ) (Abarw Abarwb δAbarw δAbarwb : Fin NBar → ℂ) :
    let δICS := -(Complex.I / (8 * Real.pi)) *
      ((∑ i, ∑ j, k i j * (Aw i * δAwb j - Awb i * δAw j)) -
        (∑ i, ∑ j, kBar i j * (Abarw i * δAbarwb j - Abarwb i * δAbarw j)));
    let δIBdry := -(1 / (4 * Real.pi)) * sqrtDetWWbar *
      ((fS + fP) * (∑ i, ∑ j, k i j * (Awb i * δAw j + Aw i * δAwb j)) +
        (fS - fP) * (∑ i, ∑ j, kBar i j * (Abarwb i * δAbarw j + Abarw i * δAbarwb j)));
    -(2 * Real.pi * Complex.I / sqrtDetWWbar) * (δICS + δIBdry) =
      (csCurrentUpW k fS fP Awb ⬝ᵥ δAw + csCurrentUpWb k fS fP Aw ⬝ᵥ δAwb) +
        (csCurrentBarUpW kBar fS fP Abarwb ⬝ᵥ δAbarw +
          csCurrentBarUpWb kBar fS fP Abarw ⬝ᵥ δAbarwb) := by
  dsimp only; rw [sqrtDetWWbar_eq]; simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sym_sum_mulVec_dot k hk, sym_sum_mulVec_dot kBar hkBar]
  simp only [csCurrentUpW, csCurrentUpWb, csCurrentBarUpW, csCurrentBarUpWb, smul_dotProduct,
    smul_eq_mul]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]; ring

/-- Holomorphic limit at $f(S, P) = S$ ($f_S = 1, f_P = 0$). -/
lemma csCurrent_holomorphic_limit {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ)
    (Aw Awb δAw δAwb : Fin N → ℂ) (Abarw Abarwb δAbarw δAbarwb : Fin NBar → ℂ) :
    csCurrentDownWb k 1 0 Awb = 0 ∧ csCurrentDownW k 1 0 Aw = (Complex.I / 2) • (k *ᵥ Aw) ∧
    csCurrentBarDownW kBar 1 0 Abarw = 0 ∧
    csCurrentBarDownWb kBar 1 0 Abarwb = (Complex.I / 2) • (kBar *ᵥ Abarwb) ∧
    (csCurrentUpW k 1 0 Awb ⬝ᵥ δAw + csCurrentUpWb k 1 0 Aw ⬝ᵥ δAwb +
      (csCurrentBarUpW kBar 1 0 Abarwb ⬝ᵥ δAbarw +
        csCurrentBarUpWb kBar 1 0 Abarw ⬝ᵥ δAbarwb) =
      2 * (csCurrentDownW k 1 0 Aw ⬝ᵥ δAwb + csCurrentBarDownWb kBar 1 0 Abarwb ⬝ᵥ δAbarw)) := by
  refine ⟨by ext i; simp, ?_, by ext ibar; simp, ?_, ?_⟩
  · ext i; simp only [csCurrentDownW_apply, Pi.smul_apply, smul_eq_mul]; ring
  · ext ibar; simp only [csCurrentBarDownWb_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [dotProduct, csCurrentUpW_apply, csCurrentUpWb_apply, csCurrentDownW_apply,
      csCurrentBarUpW_apply, csCurrentBarUpWb_apply, csCurrentBarDownWb_apply, Finset.mul_sum,
      sub_zero, sub_self, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, mul_add]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
      (Finset.sum_congr rfl fun ibar _ ↦ by ring)

/-! ### Self-Duality Rotation PDE and Chiral-Only Collapse -/

/-- Complexified self-duality PDE $P(f_S^2 + f_P^2) + 2 S f_S f_P = P$. -/
def IsLorentzInvariantPDEComplex (fS fP s p : ℂ) : Prop :=
  p * (fS ^ 2 + fP ^ 2) + 2 * s * fS * fP = p
theorem isLorentzInvariantPDEComplex_def (fS fP s p : ℂ) :
    IsLorentzInvariantPDEComplex fS fP s p ↔ p * (fS ^ 2 + fP ^ 2) + 2 * s * fS * fP = p := by
  rw [IsLorentzInvariantPDEComplex]
lemma isLorentzInvariantPDEComplex_iff_real {f : ℝ → ℝ → ℝ} {s p : ℝ}
    (hfS : DifferentiableAt ℝ (fun x ↦ f x p) s)
    (hfP : DifferentiableAt ℝ (fun y ↦ f s y) p) :
    IsLorentzInvariantPDEComplex (partialS f s p) (partialP f s p) s p ↔
      IsLorentzInvariantPDE f s p := by
  rw [isLorentzInvariantPDEComplex_def, isLorentzInvariantPDE_def]
  exact ⟨fun h ↦ ⟨hfS, hfP, Complex.ofReal_injective (by push_cast; exact h)⟩,
    fun h ↦ by exact_mod_cast h.2.2⟩
private lemma current_inv_quad {M : ℕ} (K KInv : Matrix (Fin M) (Fin M) ℂ) (hKI : K * KInv = 1)
    (c1 c2 : ℂ) (u v : Fin M → ℂ) :
    (KInv *ᵥ (((Complex.I / 4) * c1) • (K *ᵥ u))) ⬝ᵥ (((Complex.I / 4) * c2) • (K *ᵥ v)) =
      -(1 / 16 : ℂ) * (c1 * c2) * (u ⬝ᵥ (K *ᵥ v)) := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hKI, Matrix.one_mulVec,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show ((Complex.I / 4) * c1) * (((Complex.I / 4) * c2) * (u ⬝ᵥ (K *ᵥ v))) =
      (Complex.I ^ 2 / 16) * (c1 * c2) * (u ⬝ᵥ (K *ᵥ v)) by ring, Complex.I_sq]; ring
/-- On-shell vanishing under $\delta A = \varepsilon k^{-1} J$,
$\delta \overbar{A} = -\varepsilon \overbar{k}^{-1} \overbar{J}$ equals the self-duality PDE. -/
theorem cs_selfDuality_rotation_iff {N NBar : ℕ}
    (k kInv : Matrix (Fin N) (Fin N) ℂ) (hk : kᵀ = k) (hkInv : k * kInv = 1)
    (kBar kBarInv : Matrix (Fin NBar) (Fin NBar) ℂ) (hkBar : kBarᵀ = kBar)
    (hkBarInv : kBar * kBarInv = 1) (fS fP : ℂ) (Aw Awb : Fin N → ℂ)
    (Abarw Abarwb : Fin NBar → ℂ) :
    ((kInv *ᵥ csCurrentDownW k fS fP Aw) ⬝ᵥ csCurrentDownWb k fS fP Awb +
        (kInv *ᵥ csCurrentDownWb k fS fP Awb) ⬝ᵥ csCurrentDownW k fS fP Aw) -
      ((kBarInv *ᵥ csCurrentBarDownW kBar fS fP Abarw) ⬝ᵥ csCurrentBarDownWb kBar fS fP Abarwb +
        (kBarInv *ᵥ csCurrentBarDownWb kBar fS fP Abarwb) ⬝ᵥ csCurrentBarDownW kBar fS fP Abarw)
      = 0 ↔ IsLorentzInvariantPDEComplex fS fP (csBoundaryS k kBar Aw Awb Abarw Abarwb)
        (csBoundaryP k kBar Aw Awb Abarw Abarwb) := by
  simp only [csCurrentDownW, csCurrentDownWb, csCurrentBarDownW, csCurrentBarDownWb,
    current_inv_quad k kInv hkInv, current_inv_quad kBar kBarInv hkBarInv,
    sym_dot_mulVec_comm k hk Awb Aw, sym_dot_mulVec_comm kBar hkBar Abarwb Abarw,
    isLorentzInvariantPDEComplex_def, csBoundaryS_eq k hk kBar hkBar,
    csBoundaryP_eq k hk kBar hkBar]
  set u := Aw ⬝ᵥ (k *ᵥ Awb); set v := Abarw ⬝ᵥ (kBar *ᵥ Abarwb)
  rw [show (-(1 / 16 : ℂ) * ((fS + fP + 1) * (fS + fP - 1)) * u + -(1 / 16) * ((fS + fP - 1) *
      (fS + fP + 1)) * u) - (-(1 / 16) * ((fS - fP - 1) * (fS - fP + 1)) * v + -(1 / 16) *
        ((fS - fP + 1) * (fS - fP - 1)) * v) = -(1 / 16 : ℂ) * ((2 * (u - v)) *
      (fS ^ 2 + fP ^ 2) + 2 * (2 * (u + v)) * fS * fP - 2 * (u - v)) by ring]
  exact ⟨fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num)),
    fun h ↦ by rw [sub_eq_zero.mpr h, mul_zero]⟩

/-- Specialization to unit couplings $k = I, \overbar{k} = I$ and real $f(S, P)$. -/
theorem cs_selfDuality_rotation_unit_real_iff {N NBar : ℕ} (f : ℝ → ℝ → ℝ)
    (Aw Awb : Fin N → ℂ) (Abarw Abarwb : Fin NBar → ℂ) (s p : ℝ)
    (hfS : DifferentiableAt ℝ (fun x ↦ f x p) s)
    (hfP : DifferentiableAt ℝ (fun y ↦ f s y) p)
    (hs : csBoundaryS (1 : Matrix (Fin N) (Fin N) ℂ) (1 : Matrix (Fin NBar) (Fin NBar) ℂ)
      Aw Awb Abarw Abarwb = s) (hp : csBoundaryP (1 : Matrix (Fin N) (Fin N) ℂ)
      (1 : Matrix (Fin NBar) (Fin NBar) ℂ) Aw Awb Abarw Abarwb = p) :
    (csCurrentDownW 1 (partialS f s p) (partialP f s p) Aw ⬝ᵥ
        csCurrentDownWb 1 (partialS f s p) (partialP f s p) Awb -
      csCurrentBarDownW 1 (partialS f s p) (partialP f s p) Abarw ⬝ᵥ
        csCurrentBarDownWb 1 (partialS f s p) (partialP f s p) Abarwb = 0) ↔
      IsLorentzInvariantPDE f s p := by
  have hgen := cs_selfDuality_rotation_iff (1 : Matrix (Fin N) (Fin N) ℂ) 1 Matrix.transpose_one
    (mul_one 1) (1 : Matrix (Fin NBar) (Fin NBar) ℂ) 1 Matrix.transpose_one (mul_one 1)
    (partialS f s p) (partialP f s p) Aw Awb Abarw Abarwb
  rw [hs, hp, isLorentzInvariantPDEComplex_iff_real hfS hfP] at hgen
  simp only [Matrix.one_mulVec, dotProduct_comm (csCurrentDownWb _ _ _ _),
    dotProduct_comm (csCurrentBarDownWb _ _ _ _), ← two_mul, ← mul_sub] at hgen
  exact ⟨fun h ↦ hgen.mp (by rw [h, mul_zero]),
    fun h ↦ (mul_eq_zero.mp (hgen.mpr h)).resolve_left (by norm_num)⟩

private lemma eq_id_of_deriv_eq_one_ne_zero (g : ℝ → ℝ) (hg0 : g 0 = 0)
    (hg_cont : Continuous g) (hg_diff : ∀ t ≠ 0, HasDerivAt g 1 t) : ∀ s, g s = s := by
  have hd : ∀ t ≠ 0, HasDerivAt (fun t ↦ g t - t) 0 t :=
    fun t ht ↦ by simpa using (hg_diff t ht).fun_sub (hasDerivAt_id t)
  have hseg : ∀ a b : ℝ, a < b → (∀ t ∈ Set.Ioo a b, t ≠ 0) → g b - b = g a - a :=
    fun a b hab ht ↦ by
      rcases exists_hasDerivAt_eq_slope (fun t ↦ g t - t) (fun _ ↦ 0) hab
        (hg_cont.sub continuous_id).continuousOn (fun t h ↦ hd t (ht t h)) with ⟨_, _, hsl⟩
      linarith [(div_eq_zero_iff.mp hsl.symm).resolve_right (sub_ne_zero.mpr hab.ne')]
  intro s; rcases lt_trichotomy s 0 with hs | rfl | hs
  exacts [by linarith [hseg s 0 hs fun _ h ↦ h.2.ne], hg0,
    by linarith [hseg 0 s hs fun _ h ↦ h.1.ne']]

/-- Purely unbarred ($\overbar{N} = 0$) collapse for $f(S, P) = g(S)$. -/
lemma cs_chiral_only_collapse_single (g : ℝ → ℝ) (hg0 : g 0 = 0)
    (hg_diff : Differentiable ℝ g) (hg_pos : ∀ s, 0 < deriv g s)
    (hpde : ∀ s, ∃ p ≠ 0, IsLorentzInvariantPDE (fun x _ ↦ g x) s p) : ∀ s, g s = s := by
  refine eq_id_of_deriv_eq_one_ne_zero g hg0 hg_diff.continuous fun s _ ↦ ?_
  rcases hpde s with ⟨p, hp, h⟩
  have heq := ((isLorentzInvariantPDE_def _ _ _).mp h).2.2
  rw [partialS_def, partialP_def, deriv_const p (g s)] at heq
  have hsq := mul_left_cancel₀ hp (show p * deriv g s ^ 2 = p * 1 by linear_combination heq)
  exact (hg_diff s).hasDerivAt.congr_deriv (by nlinarith [hg_pos s])

private lemma cs_diag_collapse_aux (f : ℝ → ℝ → ℝ) (σ : ℝ) (hσ : σ ^ 2 = 1)
    (hf0 : f 0 (σ * 0) = 0)
    (hf_diff : ∀ s, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (s, σ * s))
    (hf_pos : ∀ s, 0 < deriv (fun t ↦ f t (σ * t)) s)
    (hpde : ∀ s ≠ 0, IsLorentzInvariantPDE f s (σ * s)) : ∀ s, f s (σ * s) = s := by
  refine eq_id_of_deriv_eq_one_ne_zero (fun t ↦ f t (σ * t)) hf0 (continuous_iff_continuousAt.2
    fun s ↦ ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ f p.1 p.2) (f := fun t : ℝ ↦ (t, σ * t))
      (hf_diff s).continuousAt
      (continuous_id.prodMk (continuous_const.mul continuous_id)).continuousAt) fun s hs ↦ ?_
  have h := ((isLorentzInvariantPDE_def _ _ _).mp (hpde s hs)).2.2
  set L := fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (s, σ * s)
  have hfd : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2) L (s, σ * s) := (hf_diff s).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (by simpa using (hasDerivAt_id s).const_mul σ))
  have hx := hfd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (σ * s)))
  have hy := hfd.comp_hasDerivAt (σ * s) ((hasDerivAt_const (σ * s) s).prodMk (hasDerivAt_id _))
  have hc' : deriv (fun t ↦ f t (σ * t)) s = L (1, σ) := hcomp.deriv
  have hchain : deriv (fun t ↦ f t (σ * t)) s = partialS f s (σ * s) + σ * partialP f s (σ * s) :=
    by rw [hc', partialS_def, partialP_def, show deriv (fun x ↦ f x (σ * s)) s = L (1, 0) from
        hx.deriv, show deriv (fun y ↦ f s y) (σ * s) = L (0, 1) from hy.deriv, ← smul_eq_mul,
        ← map_smul, ← map_add]; congr 1; ext <;> simp
  have hsq : (partialS f s (σ * s) + σ * partialP f s (σ * s)) ^ 2 = 1 :=
    mul_left_cancel₀ hs <| by
    rw [show s * (partialS f s (σ * s) + σ * partialP f s (σ * s)) ^ 2 = σ * (σ * s *
        (partialS f s (σ * s) ^ 2 + partialP f s (σ * s) ^ 2) +
          2 * s * partialS f s (σ * s) * partialP f s (σ * s)) by
      rw [add_sq]; linear_combination -(s * partialS f s (σ * s) ^ 2) * hσ, h]
    linear_combination s * hσ
  rw [← hchain] at hsq; exact hcomp.congr_deriv (by rw [← hc']; nlinarith [hf_pos s])

/-- Purely unbarred ($\overbar{N} = 0$, $P = S$) and purely barred ($N = 0$, $P = -S$)
collapse. -/
lemma cs_chiral_only_collapse_diag (f : ℝ → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hf_diff : ∀ s, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (s, s))
    (hf_pos : ∀ s, 0 < deriv (fun t ↦ f t t) s)
    (hpde : ∀ s ≠ 0, IsLorentzInvariantPDE f s s) : ∀ s, f s s = s := by
  simpa only [one_mul] using cs_diag_collapse_aux f 1 (one_pow 2) (by simpa using hf0)
    (by simpa using hf_diff) (by simpa using hf_pos) (by simpa using hpde)
lemma cs_antichiral_only_collapse_diag (f : ℝ → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hf_diff : ∀ s, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (s, -s))
    (hf_pos : ∀ s, 0 < deriv (fun t ↦ f t (-t)) s)
    (hpde : ∀ s ≠ 0, IsLorentzInvariantPDE f s (-s)) : ∀ s, f s (-s) = s := by
  simpa only [neg_one_mul] using cs_diag_collapse_aux f (-1) (neg_one_sq) (by simpa using hf0)
    (by simpa using hf_diff) (by simpa using hf_pos) (by simpa using hpde)

/-! ### Complexified 2D Hodge Star, Non-Linear Twist Operators, and Four Projectors -/

/-- Matrix representation of the complexified 2D Hodge star. -/
def hodgeStarMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-Complex.I, 0], ![0, Complex.I]]
theorem hodgeStarMat_def :
    hodgeStarMat = Matrix.of ![![-Complex.I, 0], ![0, Complex.I]] := by rw [hodgeStarMat]
@[simp] theorem hodgeStarMat_apply (α β : Fin 2) :
    hodgeStarMat α β = if α = β then (if α = 0 then -Complex.I else Complex.I) else 0 := by
  fin_cases α <;> fin_cases β <;> simp [hodgeStarMat_def]
/-- Action of the complexified 2D Hodge star on $V = (V_w, V_{\overbar{w}})$. -/
def hodgeStar2D (V : Fin 2 → ℂ) : Fin 2 → ℂ := hodgeStarMat *ᵥ V
@[simp] theorem hodgeStar2D_zero (V : Fin 2 → ℂ) : hodgeStar2D V 0 = -Complex.I * V 0 := by
  simp [hodgeStar2D, Matrix.mulVec, dotProduct]
@[simp] theorem hodgeStar2D_one (V : Fin 2 → ℂ) : hodgeStar2D V 1 = Complex.I * V 1 := by
  simp [hodgeStar2D, Matrix.mulVec, dotProduct]
lemma hodgeStar2D_eq_covariant (V : Fin 2 → ℂ) (β : Fin 2) : hodgeStar2D V β = sqrtDetWWbar *
      ∑ α : Fin 2, (∑ γ : Fin 2, (wwbarInvMetric α γ : ℂ) * V γ) * leviCivita2D α β := by
  rw [sqrtDetWWbar_eq]
  fin_cases β <;> simp [Fin.sum_univ_two, wwbarInvMetric_apply, leviCivita2D_apply] <;> ring
lemma hodgeStarMat_sq : hodgeStarMat ^ 2 = -1 := by
  rw [sq]; ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply]
lemma hodgeStar2D_hodgeStar2D (V : Fin 2 → ℂ) : hodgeStar2D (hodgeStar2D V) = -V := by
  ext α; fin_cases α <;> simp [← mul_assoc]
lemma hodgeStar2D_holomorphic {V : Fin 2 → ℂ} (hV : V 1 = 0) :
    hodgeStar2D V = (-Complex.I) • V := by ext α; fin_cases α <;> simp [hV]
lemma hodgeStar2D_antiholomorphic {V : Fin 2 → ℂ} (hV : V 0 = 0) :
    hodgeStar2D V = Complex.I • V := by ext α; fin_cases α <;> simp [hV]

/-- Linear imaginary-self-dual projector $P_+$. -/
noncomputable def linProjPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - Complex.I • hodgeStarMat)
/-- Linear imaginary-anti-self-dual projector $P_-$. -/
noncomputable def linProjMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + Complex.I • hodgeStarMat)
lemma linProjPlus_eq : linProjPlus = Matrix.of ![![0, 0], ![0, (1 : ℂ)]] := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [linProjPlus]; ring
lemma linProjMinus_eq : linProjMinus = Matrix.of ![![(1 : ℂ), 0], ![0, 0]] := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [linProjMinus]; ring
lemma linProj_properties : linProjPlus ^ 2 = linProjPlus ∧ linProjMinus ^ 2 = linProjMinus ∧
    linProjPlus * linProjMinus = 0 ∧ linProjMinus * linProjPlus = 0 ∧
    linProjPlus + linProjMinus = 1 := by
  rw [linProjPlus_eq, linProjMinus_eq, sq, sq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    ext α β <;> fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma mulVec2_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (α : Fin 2) :
    (M *ᵥ v) α = M α 0 * v 0 + M α 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma linProj_free_currents {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (Aw Awb : Fin N → ℂ) (Abarw Abarwb : Fin NBar → ℂ)
    (i : Fin N) (ibar : Fin NBar) :
    linProjMinus *ᵥ csCurrentVec k 1 0 Aw Awb i = csCurrentVec k 1 0 Aw Awb i ∧
    linProjPlus *ᵥ csCurrentBarVec kBar 1 0 Abarw Abarwb ibar =
      csCurrentBarVec kBar 1 0 Abarw Abarwb ibar := by
  rw [linProjMinus_eq, linProjPlus_eq]; exact ⟨by ext α; rw [mulVec2_apply]; fin_cases α <;> simp,
    by ext α; rw [mulVec2_apply]; fin_cases α <;> simp⟩

section TwistProjectors
variable {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ) (kBar : Matrix (Fin NBar) (Fin NBar) ℂ)
  (fS fP : ℂ) (Aw Awb : Fin N → ℂ) (Abarw Abarwb : Fin NBar → ℂ) (i : Fin N) (ibar : Fin NBar)

/-- Off-diagonal ratio for chiral twist and projectors. -/
noncomputable def twistRatio : ℂ :=
  -((k *ᵥ Awb) i / (k *ᵥ Aw) i) * ((fS + fP - 1) / (fS + fP + 1))
theorem twistRatio_def : twistRatio k fS fP Aw Awb i =
    -((k *ᵥ Awb) i / (k *ᵥ Aw) i) * ((fS + fP - 1) / (fS + fP + 1)) := by rw [twistRatio]
/-- Off-diagonal ratio for anti-chiral twist and projectors. -/
noncomputable def twistRatioBar : ℂ :=
  ((kBar *ᵥ Abarw) ibar / (kBar *ᵥ Abarwb) ibar) * ((1 + fP - fS) / (-1 + fP - fS))
theorem twistRatioBar_def : twistRatioBar kBar fS fP Abarw Abarwb ibar =
    ((kBar *ᵥ Abarw) ibar / (kBar *ᵥ Abarwb) ibar) * ((1 + fP - fS) / (-1 + fP - fS)) := by
  rw [twistRatioBar]
/-- Non-linear chiral twist operator $\mathcal{T}^{(i)}$. -/
noncomputable def twistOp : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • Matrix.of ![![1, 0], ![2 * twistRatio k fS fP Aw Awb i, 1]]
theorem twistOp_def : twistOp k fS fP Aw Awb i =
    (-Complex.I) • Matrix.of ![![1, 0], ![2 * twistRatio k fS fP Aw Awb i, 1]] := by rw [twistOp]
/-- Non-linear anti-chiral twist operator $\overbar{\mathcal{T}}^{(\overline{i})}$. -/
noncomputable def twistOpBar : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • Matrix.of ![![1, -(2 * twistRatioBar kBar fS fP Abarw Abarwb ibar)], ![0, 1]]
theorem twistOpBar_def : twistOpBar kBar fS fP Abarw Abarwb ibar = Complex.I •
    Matrix.of ![![1, -(2 * twistRatioBar kBar fS fP Abarw Abarwb ibar)], ![0, 1]] := by
  rw [twistOpBar]
/-- Non-linear chiral projector $P_+^{(i)}$. -/
noncomputable def projPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 0], ![twistRatio k fS fP Aw Awb i, 1]]
/-- Non-linear chiral projector $P_-^{(i)}$. -/
noncomputable def projMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![-twistRatio k fS fP Aw Awb i, 0]]
/-- Non-linear anti-chiral projector $\overbar{P}_+^{(\overline{i})}$. -/
noncomputable def projBarPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, twistRatioBar kBar fS fP Abarw Abarwb ibar], ![0, 1]]
/-- Non-linear anti-chiral projector $\overbar{P}_-^{(\overline{i})}$. -/
noncomputable def projBarMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, -twistRatioBar kBar fS fP Abarw Abarwb ibar], ![0, 0]]
theorem projPlus_def : projPlus k fS fP Aw Awb i =
    Matrix.of ![![0, 0], ![twistRatio k fS fP Aw Awb i, 1]] := by rw [projPlus]
theorem projMinus_def : projMinus k fS fP Aw Awb i =
    Matrix.of ![![1, 0], ![-twistRatio k fS fP Aw Awb i, 0]] := by rw [projMinus]
theorem projBarPlus_def : projBarPlus kBar fS fP Abarw Abarwb ibar =
    Matrix.of ![![0, twistRatioBar kBar fS fP Abarw Abarwb ibar], ![0, 1]] := by rw [projBarPlus]
theorem projBarMinus_def : projBarMinus kBar fS fP Abarw Abarwb ibar = Matrix.of ![![1,
    -twistRatioBar kBar fS fP Abarw Abarwb ibar], ![0, 0]] := by rw [projBarMinus]

/-- Non-linear twisted self-duality $\ast J^i = \mathcal{T}^{(i)} J^i$. -/
theorem twistOp_mulVec_current (hA : (k *ᵥ Aw) i ≠ 0) (hf : fS + fP + 1 ≠ 0) :
    hodgeStar2D (csCurrentVec k fS fP Aw Awb i) =
      twistOp k fS fP Aw Awb i *ᵥ csCurrentVec k fS fP Aw Awb i := by
  ext α; rw [mulVec2_apply]; fin_cases α
  · simp [twistOp_def]
  · simp [twistOp_def, twistRatio_def]; field_simp [hA, hf]; ring

/-- Non-linear twisted self-duality $\ast \overbar{J}^{\overline{i}} =
\overbar{\mathcal{T}}^{(\overline{i})} \overbar{J}^{\overline{i}}$. -/
theorem twistOpBar_mulVec_current (hA : (kBar *ᵥ Abarwb) ibar ≠ 0) (hf : fS - fP + 1 ≠ 0) :
    hodgeStar2D (csCurrentBarVec kBar fS fP Abarw Abarwb ibar) =
      twistOpBar kBar fS fP Abarw Abarwb ibar *ᵥ
        csCurrentBarVec kBar fS fP Abarw Abarwb ibar := by
  have hf' : -1 + fP - fS ≠ 0 := fun h ↦ hf (by linear_combination -h)
  ext α; rw [mulVec2_apply]; fin_cases α
  · simp [twistOpBar_def, twistRatioBar_def]; field_simp [hA, hf']; ring
  · simp [twistOpBar_def]

/-- Free limit $f_S = 1, f_P = 0$: twist operators and projectors collapse on the regular locus. -/
lemma twistOp_and_projectors_free (hA : (k *ᵥ Aw) i ≠ 0) (hAbar : (kBar *ᵥ Abarwb) ibar ≠ 0) :
    twistOp k 1 0 Aw Awb i = (-Complex.I) • 1 ∧
    twistOpBar kBar 1 0 Abarw Abarwb ibar = Complex.I • 1 ∧
    projPlus k 1 0 Aw Awb i = linProjPlus ∧ projBarPlus kBar 1 0 Abarw Abarwb ibar = linProjPlus ∧
    projMinus k 1 0 Aw Awb i = linProjMinus ∧
    projBarMinus kBar 1 0 Abarw Abarwb ibar = linProjMinus := by
  have htr : twistRatio k 1 0 Aw Awb i = 0 := by
    rw [twistRatio_def]
    field_simp [hA]
    ring
  have htrb : twistRatioBar kBar 1 0 Abarw Abarwb ibar = 0 := by
    rw [twistRatioBar_def]
    field_simp [hAbar]
    ring
  rw [linProjPlus_eq, linProjMinus_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext α β <;>
    fin_cases α <;> fin_cases β <;> simp [twistOp_def, twistOpBar_def, projPlus_def,
      projBarPlus_def, projMinus_def, projBarMinus_def, htr, htrb]

/-- Orthogonal projector algebra for $P_\pm^{(i)}$ and $\overbar{P}_\pm^{(\overline{i})}$ on the
regular locus. -/
lemma proj_algebra (hA : (k *ᵥ Aw) i ≠ 0) (hf : fS + fP + 1 ≠ 0)
    (hAbar : (kBar *ᵥ Abarwb) ibar ≠ 0) (hfbar : fS - fP + 1 ≠ 0) :
    let Pp := projPlus k fS fP Aw Awb i; let Pm := projMinus k fS fP Aw Awb i;
    let Pbp := projBarPlus kBar fS fP Abarw Abarwb ibar;
    let Pbm := projBarMinus kBar fS fP Abarw Abarwb ibar;
    Pp ^ 2 = Pp ∧ Pm ^ 2 = Pm ∧ Pp * Pm = 0 ∧ Pm * Pp = 0 ∧ Pp + Pm = 1 ∧
    Pbp ^ 2 = Pbp ∧ Pbm ^ 2 = Pbm ∧ Pbp * Pbm = 0 ∧ Pbm * Pbp = 0 ∧ Pbp + Pbm = 1 := by
  have hfbar' : -1 + fP - fS ≠ 0 := fun h ↦ hfbar (by linear_combination -h)
  have htr : twistRatio k fS fP Aw Awb i + (-twistRatio k fS fP Aw Awb i) = 0 := by
    rw [twistRatio_def]; field_simp [hA, hf]; ring
  have htrb : twistRatioBar kBar fS fP Abarw Abarwb ibar +
      (-twistRatioBar kBar fS fP Abarw Abarwb ibar) = 0 := by
    rw [twistRatioBar_def]; field_simp [hAbar, hfbar']; ring
  dsimp only; simp only [sq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext α β; fin_cases α <;> fin_cases β <;> simp [projPlus_def, Matrix.mul_apply, Fin.sum_univ_two]
  · ext α β; fin_cases α <;> fin_cases β <;>
      simp [projMinus_def, Matrix.mul_apply, Fin.sum_univ_two]
  · ext α β; fin_cases α <;> fin_cases β <;>
      simp [projPlus_def, projMinus_def, Matrix.mul_apply, Fin.sum_univ_two, htr]
  · ext α β; fin_cases α <;> fin_cases β <;>
      simp [projPlus_def, projMinus_def, Matrix.mul_apply, Fin.sum_univ_two]
  · ext α β; fin_cases α <;> fin_cases β <;>
      simp [projPlus_def, projMinus_def, htr]
  · ext α β; fin_cases α <;> fin_cases β <;>
      simp [projBarPlus_def, Matrix.mul_apply, Fin.sum_univ_two]
  · ext α β; fin_cases α <;> fin_cases β <;>
      simp [projBarMinus_def, Matrix.mul_apply, Fin.sum_univ_two]
  · ext α β; fin_cases α <;> fin_cases β <;>
      simp [projBarPlus_def, projBarMinus_def, Matrix.mul_apply, Fin.sum_univ_two]
  · ext α β; fin_cases α <;> fin_cases β <;>
      simp [projBarPlus_def, projBarMinus_def, Matrix.mul_apply, Fin.sum_univ_two, htrb]
  · ext α β; fin_cases α <;> fin_cases β <;>
      simp [projBarPlus_def, projBarMinus_def, htrb]

/-- Non-linear chirality projection identities on $J^i$ and $\overbar{J}^{\overline{i}}$. -/
lemma proj_chirality_currents (hA : (k *ᵥ Aw) i ≠ 0) (hf : fS + fP + 1 ≠ 0)
    (hAbar : (kBar *ᵥ Abarwb) ibar ≠ 0) (hfbar : fS - fP + 1 ≠ 0) :
    projMinus k fS fP Aw Awb i *ᵥ csCurrentVec k fS fP Aw Awb i = csCurrentVec k fS fP Aw Awb i ∧
    projPlus k fS fP Aw Awb i *ᵥ csCurrentVec k fS fP Aw Awb i = 0 ∧
    projBarPlus kBar fS fP Abarw Abarwb ibar *ᵥ csCurrentBarVec kBar fS fP Abarw Abarwb ibar =
      csCurrentBarVec kBar fS fP Abarw Abarwb ibar ∧ projBarMinus kBar fS fP Abarw Abarwb ibar *ᵥ
        csCurrentBarVec kBar fS fP Abarw Abarwb ibar = 0 := by
  have hfbar' : -1 + fP - fS ≠ 0 := fun h ↦ hfbar (by linear_combination -h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext α <;> rw [mulVec2_apply] <;> fin_cases α <;>
    simp [projMinus_def, projPlus_def, projBarPlus_def, projBarMinus_def,
      twistRatio_def, twistRatioBar_def] <;> field_simp [hA, hf, hAbar, hfbar'] <;> ring

/-- Non-commutativity with `hodgeStarMat` and failure of $\mathcal{T}^2 = -\mathbb{I}$
on the regular locus whenever $(k A_{\overbar{w}})_i \neq 0$ and $f_S + f_P \neq 1$. -/
lemma twistOp_comm_hodgeStar_and_sq_iff (hA : (k *ᵥ Aw) i ≠ 0) (hf : fS + fP + 1 ≠ 0) :
    (twistOp k fS fP Aw Awb i * hodgeStarMat = hodgeStarMat * twistOp k fS fP Aw Awb i ↔
      (k *ᵥ Awb) i = 0 ∨ fS + fP = 1) ∧
    (twistOp k fS fP Aw Awb i ^ 2 = -1 ↔ (k *ᵥ Awb) i = 0 ∨ fS + fP = 1) := by
  set r := twistRatio k fS fP Aw Awb i
  let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![-(4 * r), 0]]
  have h1 : twistOp k fS fP Aw Awb i * hodgeStarMat - hodgeStarMat * twistOp k fS fP Aw Awb i =
      Z := by
    ext α β; fin_cases α <;> fin_cases β <;> simp [twistOp_def, hodgeStarMat_def, r, Z]; ring_nf
    simp
  have h2 : twistOp k fS fP Aw Awb i ^ 2 + 1 = Z := by
    rw [sq]; ext α β; fin_cases α <;> fin_cases β <;> simp [twistOp_def, r, Z]; ring_nf; simp
  have hr : r = 0 ↔ (k *ᵥ Awb) i = 0 ∨ fS + fP = 1 := by
    rw [show r = twistRatio k fS fP Aw Awb i from rfl, twistRatio_def, neg_mul, neg_eq_zero,
      mul_eq_zero, div_eq_zero_iff, div_eq_zero_iff]
    simp [hA, hf, sub_eq_zero]
  have hz : Z = 0 ↔ (k *ᵥ Awb) i = 0 ∨ fS + fP = 1 :=
    (⟨fun hm ↦ by simpa [Z] using congrArg (· 1 0) hm,
      fun hr0 ↦ by ext α β; fin_cases α <;> fin_cases β <;> simp [Z, hr0]⟩ : Z = 0 ↔ r = 0).trans hr
  exact ⟨⟨fun h ↦ hz.mp (h1 ▸ sub_eq_zero.mpr h), fun hr' ↦ sub_eq_zero.mp (h1 ▸ hz.mpr hr')⟩,
    ⟨fun h ↦ hz.mp (h2 ▸ by rw [h, neg_add_cancel]),
      fun hr' ↦ eq_neg_of_add_eq_zero_left (h2 ▸ hz.mpr hr')⟩⟩

/-- Transpose and barred/unbarred exchange symmetry on the regular locus.
The minus sign in `-twistOp` repairs the missing minus sign in `v3.tex:1371`. -/
lemma twistOp_transpose_bar_swap (hA : (k *ᵥ Aw) i ≠ 0) (hf : fS + fP + 1 ≠ 0) :
    (twistOpBar k fS (-fP) Awb Aw i)ᵀ = -twistOp k fS fP Aw Awb i ∧
    let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]];
    S * projBarPlus k fS (-fP) Awb Aw i * S = projMinus k fS fP Aw Awb i ∧
    S * projBarMinus k fS (-fP) Awb Aw i * S = projPlus k fS fP Aw Awb i := by
  have hf' : -1 + -fP - fS ≠ 0 := fun h ↦ hf (by linear_combination -h)
  have hratio : twistRatioBar k fS (-fP) Awb Aw i = -twistRatio k fS fP Aw Awb i := by
    simp only [twistRatioBar_def, twistRatio_def]
    field_simp [hA, hf, hf']
    ring
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    simp [twistOpBar_def, twistOp_def, projBarPlus_def, projMinus_def, projBarMinus_def,
      projPlus_def, hratio, Matrix.mul_apply, Fin.sum_univ_two]
end TwistProjectors
lemma twistOp_noncomm_and_not_antiInvolution_witness :
    let T := twistOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 2 1 ![1] ![1] 0;
    T * hodgeStarMat ≠ hodgeStarMat * T ∧ T ^ 2 ≠ -1 := by
  have hiff := twistOp_comm_hodgeStar_and_sq_iff (1 : Matrix (Fin 1) (Fin 1) ℂ) 2 1 ![1] ![1] 0
    (by simp) (by norm_num)
  exact ⟨mt hiff.1.mp (by simp), mt hiff.2.mp (by simp)⟩

/-- 2-form wedge product $u \wedge v = u_w v_{\overbar{w}} - u_{\overbar{w}} v_w$ in 2D. -/
def wedge2D (u v : Fin 2 → ℂ) : ℂ := u 0 * v 1 - u 1 * v 0
theorem wedge2D_def (u v : Fin 2 → ℂ) : wedge2D u v = u 0 * v 1 - u 1 * v 0 := by rw [wedge2D]
private lemma inv_symm_of_symm {M : ℕ} {K KInv : Matrix (Fin M) (Fin M) ℂ}
    (hK : Kᵀ = K) (hKInv : K * KInv = 1) : KInvᵀ = KInv := by
  have h := congrArg Matrix.transpose hKInv
  rw [Matrix.transpose_mul, hK, Matrix.transpose_one] at h
  rw [← mul_one KInvᵀ, ← hKInv, ← mul_assoc, h, one_mul]
/-- Compatibility of chiral and anti-chiral twist operators via the 2-form wedge identity
$J \wedge \mathcal{T} J = \overbar{J} \wedge \overbar{\mathcal{T}} \overbar{J}$. -/
theorem twistOp_wedge_compatibility_iff {N NBar : ℕ}
    (k kInv : Matrix (Fin N) (Fin N) ℂ) (hk : kᵀ = k) (hkInv : k * kInv = 1)
    (kBar kBarInv : Matrix (Fin NBar) (Fin NBar) ℂ) (hkBar : kBarᵀ = kBar)
    (hkBarInv : kBar * kBarInv = 1) (fS fP : ℂ) (Aw Awb : Fin N → ℂ)
    (Abarw Abarwb : Fin NBar → ℂ) (hA : ∀ i, (k *ᵥ Aw) i ≠ 0) (hf : fS + fP + 1 ≠ 0)
    (hAbar : ∀ ibar, (kBar *ᵥ Abarwb) ibar ≠ 0) (hfbar : fS - fP + 1 ≠ 0) :
    (∑ i : Fin N, ∑ j : Fin N, kInv i j * wedge2D (csCurrentVec k fS fP Aw Awb i)
          (twistOp k fS fP Aw Awb j *ᵥ csCurrentVec k fS fP Aw Awb j) =
      ∑ ibar : Fin NBar, ∑ jbar : Fin NBar, kBarInv ibar jbar *
        wedge2D (csCurrentBarVec kBar fS fP Abarw Abarwb ibar) (twistOpBar kBar fS fP Abarw Abarwb
          jbar *ᵥ csCurrentBarVec kBar fS fP Abarw Abarwb jbar)) ↔
      IsLorentzInvariantPDEComplex fS fP
        (csBoundaryS k kBar Aw Awb Abarw Abarwb) (csBoundaryP k kBar Aw Awb Abarw Abarwb) := by
  have hw : ∀ u v : Fin 2 → ℂ, wedge2D u (hodgeStar2D v) = Complex.I * (u 0 * v 1 + u 1 * v 0) :=
    fun u v ↦ by simp [wedge2D_def]; ring
  have ha : ∀ {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ), Kᵀ = K → ∀ (a b : Fin M → ℂ),
      ∑ i, ∑ j, K i j * (Complex.I * (a i * b j)) = Complex.I * ((K *ᵥ a) ⬝ᵥ b) := fun K hK a b ↦
    by simp_rw [← mul_left_comm Complex.I, ← Finset.mul_sum, sym_sum_mulVec_dot K hK a b]
  simp_rw [fun j ↦ (twistOp_mulVec_current k fS fP Aw Awb j (hA j) hf).symm, fun jbar ↦
    (twistOpBar_mulVec_current kBar fS fP Abarw Abarwb jbar (hAbar jbar) hfbar).symm, hw, mul_add,
    Finset.sum_add_distrib]
  simp only [csCurrentVec_apply, csCurrentBarVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ha kInv (inv_symm_of_symm hk hkInv), ha kBarInv (inv_symm_of_symm hkBar hkBarInv), ← mul_add]
  rw [← cs_selfDuality_rotation_iff k kInv hk hkInv kBar kBarInv hkBar hkBarInv]
  exact ⟨fun h ↦ sub_eq_zero.mpr (mul_left_cancel₀ Complex.I_ne_zero h),
    fun h ↦ by rw [sub_eq_zero.mp h]⟩
end Papers.arxiv_2403_18242
