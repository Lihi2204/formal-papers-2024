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

import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Tensor Covariant Derivatives and the Bach Tensor

Formalization of tensor covariant derivatives and Equation (11)
of Alfonso García-Parrado,
*The $\mathcal{C}$-connection and the 4-dimensional Einstein spaces* (`arXiv:2409.17949v1`):

1. **Covariant derivative of `(0, p)` and `(p, q)` tensor fields**:
   `covDerivCovTensor` and `covDerivTensor`, defined pointwise via smooth vector and covector
   extensions (`extendVec`, `extendCovec`) and the induced dual connection
   `cov.hom (CovariantDerivative.trivial ℝ)`.
2. **The Bach tensor**:
   `bachTensor g x b c = ∇^a (∇^d C_{abdc}) - (1/2) R^{ad} C_{abcd}`, together with its vanishing
   on Weyl-flat manifolds (`bachTensor_eq_zero_of_weylTensor_eq_zero`), on Einstein manifolds of
   dimension `≠ 2` via the contracted second Bianchi identity (`bachTensor_eq_zero_of_isEinstein`),
   and on the curved 4-dimensional Lorentzian Einstein spacetime `ads2H2Metric 1 1`
   (`bachTensor_ads2H2Metric_one_one_eq_zero`).

## Main declarations

- `extendVec`, `extendVec_contMDiff`, `extendVec_apply_self`,
  `extendCovec`, `extendCovec_contMDiff`, `extendCovec_apply_self`.
- `covDerivCovTensor`, `covDerivCovTensor_def`,
  `covDerivTensor`, `covDerivTensor_def`, `covDerivTensor_zero_left`.
- `bachTensor`, `bachTensor_apply`, `bachTensor_eq_zero_of_weylTensor_eq_zero`,
  `sum_ricciTensor_weylTensor_eq_zero_of_isEinstein`, `bachTensor_eq_zero_of_isEinstein`,
  `bachTensor_ads2H2Metric_one_one_eq_zero`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Lorentzian Manifold
open Set TauCeti.Manifold ContMDiffNondegenerateMetric TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2409_17949

noncomputable section

section TensorCovariantDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Smooth vector field extension of a tangent vector `v : TangentSpace I x`. -/
def extendVec {x : M} (v : TangentSpace I x) : Π y : M, TangentSpace I y :=
  Classical.choose (exists_contMDiff_section_eq I E ∞ v)

theorem extendVec_contMDiff {x : M} (v : TangentSpace I x) :
    CMDiff ∞ (T% (extendVec (I := I) v)) :=
  (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ v)).1

theorem extendVec_apply_self {x : M} (v : TangentSpace I x) :
    extendVec (I := I) v x = v :=
  (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ v)).2

/-- Smooth 1-form extension of a covector `η : TangentSpace I x →L[ℝ] ℝ`. -/
def extendCovec {x : M} (η : TangentSpace I x →L[ℝ] ℝ) :
    Π y : M, TangentSpace I y →L[ℝ] ℝ :=
  Classical.choose
    (exists_contMDiff_section_eq I (E →L[ℝ] ℝ) ∞ (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) η)

theorem extendCovec_contMDiff {x : M} (η : TangentSpace I x →L[ℝ] ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (extendCovec (I := I) η y)) :=
  (Classical.choose_spec
    (exists_contMDiff_section_eq I (E →L[ℝ] ℝ) ∞
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) η)).1

theorem extendCovec_apply_self {x : M} (η : TangentSpace I x →L[ℝ] ℝ) :
    extendCovec (I := I) η x = η :=
  (Classical.choose_spec
    (exists_contMDiff_section_eq I (E →L[ℝ] ℝ) ∞
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) η)).2

/-- Covariant derivative `(∇_b K)(v_0, ..., v_{p-1})` of a `(0, p)` tensor field `K` along `b`
with respect to a linear connection `cov`. -/
def covDerivCovTensor (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {p : ℕ} (K : (x : M) → (Fin p → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x) (v : Fin p → TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ K y (fun j ↦ extendVec (I := I) (v j) y)) x b -
    ∑ j : Fin p, K x (Function.update v j (cov (extendVec (I := I) (v j)) x b))

theorem covDerivCovTensor_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {p : ℕ} (K : (x : M) → (Fin p → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x) (v : Fin p → TangentSpace I x) :
    covDerivCovTensor cov K x b v =
      mvfderiv I (fun y ↦ K y (fun j ↦ extendVec (I := I) (v j) y)) x b -
        ∑ j : Fin p, K x (Function.update v j (cov (extendVec (I := I) (v j)) x b)) := by rfl

/-- Covariant derivative `(∇_b K)(α_0, ..., α_{p-1}; v_0, ..., v_{q-1})` of a `(p, q)` tensor field
`K` along `b` with respect to a linear connection `cov`. -/
def covDerivTensor (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {p q : ℕ}
    (K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x)
    (α : Fin p → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ K y (fun i ↦ extendCovec (I := I) (α i) y)
      (fun j ↦ extendVec (I := I) (v j) y)) x b -
    ∑ i : Fin p,
      K x (Function.update α i
        (cov.hom (CovariantDerivative.trivial ℝ) (extendCovec (I := I) (α i)) x b)) v -
    ∑ j : Fin q,
      K x α (Function.update v j (cov (extendVec (I := I) (v j)) x b))

theorem covDerivTensor_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {p q : ℕ}
    (K : (x : M) → (Fin p → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x)
    (α : Fin p → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x) :
    covDerivTensor cov K x b α v =
      mvfderiv I (fun y ↦ K y (fun i ↦ extendCovec (I := I) (α i) y)
          (fun j ↦ extendVec (I := I) (v j) y)) x b -
        ∑ i : Fin p,
          K x (Function.update α i
            (cov.hom (CovariantDerivative.trivial ℝ) (extendCovec (I := I) (α i)) x b)) v -
        ∑ j : Fin q,
          K x α (Function.update v j (cov (extendVec (I := I) (v j)) x b)) := by rfl

/-- When `p = 0`, `covDerivTensor` reduces to `covDerivCovTensor`. -/
theorem covDerivTensor_zero_left
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {q : ℕ} (K : (x : M) → (Fin 0 → TangentSpace I x →L[ℝ] ℝ) → (Fin q → TangentSpace I x) → ℝ)
    (x : M) (b : TangentSpace I x)
    (α : Fin 0 → TangentSpace I x →L[ℝ] ℝ) (v : Fin q → TangentSpace I x) :
    covDerivTensor cov K x b α v =
      covDerivCovTensor cov (fun y w ↦ K y (fun i ↦ Fin.elim0 i) w) x b v := by
  have hα : α = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
  subst hα
  have hfun : (fun y ↦ K y (fun i : Fin 0 ↦ extendCovec (I := I) (x := x) (Fin.elim0 i) y)
      (fun j ↦ extendVec (I := I) (v j) y)) =
      fun y ↦ K y (fun i ↦ Fin.elim0 i) (fun j ↦ extendVec (I := I) (v j) y) := by
    funext y; congr 1; funext i; exact Fin.elim0 i
  simp only [covDerivTensor_def, covDerivCovTensor_def, hfun, Finset.univ_eq_empty,
    Finset.sum_empty, sub_zero]

/-- **The Bach tensor**:
`B_{bc} = ∇^a (∇^d C_{abdc}) - (1/2) R^{ad} C_{abcd}`. -/
def bachTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b c : TangentSpace I x) : ℝ :=
  let bas := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) bas
  let C : (y : M) → (Fin 4 → TangentSpace I y) → ℝ := fun y v ↦
    g.weylTensor g.leviCivitaConnection y (v 0) (v 1) (v 2) (v 3)
  let divC : (y : M) → (Fin 3 → TangentSpace I y) → ℝ := fun y u ↦
    let basY := Module.finBasis ℝ (TangentSpace I y)
    let dY := (g y).toBilinForm.dualBasis (g.nondegenerate y) basY
    ∑ j, covDerivCovTensor g.leviCivitaConnection C y (dY j) ![u 0, u 1, basY j, u 2]
  (∑ i, covDerivCovTensor g.leviCivitaConnection divC x (d i) ![bas i, b, c]) -
    (1 / 2 : ℝ) * ∑ i, ∑ j,
      g.leviCivitaConnection.ricciTensor x (d i) (d j) *
        g.weylTensor g.leviCivitaConnection x (bas i) b c (bas j)

theorem bachTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b c : TangentSpace I x) :
    bachTensor g x b c =
      let bas := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) bas
      let C : (y : M) → (Fin 4 → TangentSpace I y) → ℝ := fun y v ↦
        g.weylTensor g.leviCivitaConnection y (v 0) (v 1) (v 2) (v 3)
      let divC : (y : M) → (Fin 3 → TangentSpace I y) → ℝ := fun y u ↦
        let basY := Module.finBasis ℝ (TangentSpace I y)
        let dY := (g y).toBilinForm.dualBasis (g.nondegenerate y) basY
        ∑ j, covDerivCovTensor g.leviCivitaConnection C y (dY j) ![u 0, u 1, basY j, u 2]
      (∑ i, covDerivCovTensor g.leviCivitaConnection divC x (d i) ![bas i, b, c]) -
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          g.leviCivitaConnection.ricciTensor x (d i) (d j) *
            g.weylTensor g.leviCivitaConnection x (bas i) b c (bas j) := by rfl

/-- On any manifold with vanishing Weyl tensor (`g.weylTensor g.leviCivitaConnection = 0`),
`bachTensor g` vanishes identically. -/
theorem bachTensor_eq_zero_of_weylTensor_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hW : ∀ y : M, g.weylTensor g.leviCivitaConnection y = 0) (x : M) (b c : TangentSpace I x) :
    bachTensor g x b c = 0 := by
  rw [bachTensor_apply]; dsimp only
  simp only [covDerivCovTensor_def, hW, LinearMap.zero_apply, mvfderiv_const, _root_.zero_apply,
    Finset.sum_const_zero, sub_self, mul_zero]

/-- On any Einstein manifold of dimension `≠ 2`, the Ricci contraction `(1/2) R^{ad} C_{abcd}` in
`bachTensor` vanishes identically. -/
theorem sum_ricciTensor_weylTensor_eq_zero_of_isEinstein
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsEinstein) (hn : Module.finrank ℝ E ≠ 2) (x : M) (b c : TangentSpace I x) :
    let bas := Module.finBasis ℝ (TangentSpace I x)
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) bas
    (∑ i, ∑ j, g.leviCivitaConnection.ricciTensor x (d i) (d j) *
      g.weylTensor g.leviCivitaConnection x (bas i) b c (bas j)) = 0 := by
  intro bas d
  rcases isEinstein_iff _ |>.mp hg with ⟨k, hk⟩
  rw [isEinsteinWith_def] at hk
  have hinner (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ∑ i, g.leviCivitaConnection.ricciTensor x (d i) (d j) *
        g.weylTensor g.leviCivitaConnection x (bas i) b c (bas j) =
      k * g.weylTensor g.leviCivitaConnection x (d j) b c (bas j) := by
    have hdj : ∑ i, g x (d i) (d j) • bas i = d j := by
      have hrepr' : ∑ i, (g x).toBilinForm (d i) (d j) • bas i = d j := by
        have hdd (i) : (g x).toBilinForm (d i) (d j) = bas.repr (d j) i := by
          change (g x).toBilinForm ((g x).toBilinForm.dualBasis (g.nondegenerate x) bas i)
            (d j) = bas.repr (d j) i
          conv_lhs => rw [← bas.sum_repr (d j)]
          simp only [map_sum, map_smul, smul_eq_mul, LinearMap.BilinForm.apply_dualBasis_left,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp_rw [hdd]; exact bas.sum_repr (d j)
      simpa only [ContinuousLinearMap.toBilinForm_apply] using hrepr'
    calc
      ∑ i, g.leviCivitaConnection.ricciTensor x (d i) (d j) *
          g.weylTensor g.leviCivitaConnection x (bas i) b c (bas j)
        = ∑ i, k * (g x (d i) (d j) *
            g.weylTensor g.leviCivitaConnection x (bas i) b c (bas j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hric : g.leviCivitaConnection.ricciTensor x (d i) (d j) = k * g x (d i) (d j) := by
            rw [hk x]; rfl
          rw [hric]; ring
      _ = k * g.weylTensor g.leviCivitaConnection x (∑ i, g x (d i) (d j) • bas i) b c (bas j) := by
          rw [← Finset.mul_sum]; congr 1
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = k * g.weylTensor g.leviCivitaConnection x (d j) b c (bas j) := by rw [hdj]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ hinner j, ← Finset.mul_sum]
  have htr : ∑ j, g.weylTensor g.leviCivitaConnection x (d j) b c (bas j) = 0 :=
    g.sum_weylTensor_dualBasis_eq_zero g.leviCivitaConnection x
      (by rw [TauCeti.finrank_tangentSpace]; exact hn) bas b c
  rw [htr, mul_zero]

private lemma covDerivCovTensor_metric_pair_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (y : M) (e u₁ u₂ u₃ u₄ : TangentSpace I y) :
    covDerivCovTensor g.leviCivitaConnection
        (fun z (w : Fin 4 → TangentSpace I z) ↦ g z (w 0) (w 1) * g z (w 2) (w 3))
        y e ![u₁, u₂, u₃, u₄] = 0 := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  let U₁ := extendVec (I := I) u₁; let U₂ := extendVec (I := I) u₂
  let U₃ := extendVec (I := I) u₃; let U₄ := extendVec (I := I) u₄
  have hU₁ : MDiffAt (T% U₁) y := (extendVec_contMDiff (I := I) u₁ y).mdifferentiableAt (by simp)
  have hU₂ : MDiffAt (T% U₂) y := (extendVec_contMDiff (I := I) u₂ y).mdifferentiableAt (by simp)
  have hU₃ : MDiffAt (T% U₃) y := (extendVec_contMDiff (I := I) u₃ y).mdifferentiableAt (by simp)
  have hU₄ : MDiffAt (T% U₄) y := (extendVec_contMDiff (I := I) u₄ y).mdifferentiableAt (by simp)
  have hd12 := hlc.mvfderiv_eq hU₁ hU₂ e
  have hd34 := hlc.mvfderiv_eq hU₃ hU₄ e
  have hmul := mvfderiv_mul (g.mdifferentiableAt_apply hU₁ hU₂) (g.mdifferentiableAt_apply hU₃ hU₄)
  have hmul_e := congr($hmul e)
  simp only [_root_.add_apply, smul_apply, smul_eq_mul, hd12, hd34] at hmul_e
  rw [covDerivCovTensor_def, Fin.sum_univ_four]
  have hfun_eq : (fun z ↦ g z (extendVec (I := I) (![u₁, u₂, u₃, u₄] 0) z)
        (extendVec (I := I) (![u₁, u₂, u₃, u₄] 1) z) *
      g z (extendVec (I := I) (![u₁, u₂, u₃, u₄] 2) z)
        (extendVec (I := I) (![u₁, u₂, u₃, u₄] 3) z)) =
      (fun z ↦ g z (U₁ z) (U₂ z)) * (fun z ↦ g z (U₃ z) (U₄ z)) := rfl
  rw [hfun_eq, hmul_e]
  simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  dsimp only [U₁, U₂, U₃, U₄]
  simp only [extendVec_apply_self]
  ring

/-- On any Einstein manifold of dimension `≥ 3`, the Kulkarni–Nomizu term
`kulkarniNomizu (g.schoutenTensor lc) g` is parallel under `covDerivCovTensor lc`. -/
private lemma covDerivCovTensor_kulkarniNomizu_isEinstein_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsEinstein) (hdim : 3 ≤ Module.finrank ℝ E)
    (y : M) (e u₀ u₁ u₂ u₃ : TangentSpace I y) :
    covDerivCovTensor g.leviCivitaConnection
        (fun z (v : Fin 4 → TangentSpace I z) ↦
          kulkarniNomizu (g.schoutenTensor g.leviCivitaConnection z) (g z).toBilinForm
            (v 0) (v 1) (v 2) (v 3))
        y e ![u₀, u₁, u₂, u₃] = 0 := by
  rcases isEinstein_iff _ |>.mp hg with ⟨k, hk⟩
  generalize hcP : k / (2 * ((Module.finrank ℝ E : ℝ) - 1)) = cP
  have hm1 := covDerivCovTensor_metric_pair_eq_zero g y e u₀ u₃ u₁ u₂
  have hm2 := covDerivCovTensor_metric_pair_eq_zero g y e u₁ u₂ u₀ u₃
  have hm3 := covDerivCovTensor_metric_pair_eq_zero g y e u₀ u₂ u₁ u₃
  have hm4 := covDerivCovTensor_metric_pair_eq_zero g y e u₁ u₃ u₀ u₂
  have hK_split :
      (fun z (v : Fin 4 → TangentSpace I z) ↦
        kulkarniNomizu (g.schoutenTensor g.leviCivitaConnection z) (g z).toBilinForm
          (v 0) (v 1) (v 2) (v 3)) =
      fun z (v : Fin 4 → TangentSpace I z) ↦
        cP * (g z (v 0) (v 3) * g z (v 1) (v 2) + g z (v 1) (v 2) * g z (v 0) (v 3) -
          g z (v 0) (v 2) * g z (v 1) (v 3) - g z (v 1) (v 3) * g z (v 0) (v 2)) := by
    funext z v
    rw [schoutenTensor_eq_of_isEinsteinWith hk hdim z, hcP]
    simp [kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply]
  have hmd_g {a₁ a₂ : TangentSpace I y} :
      MDiffAt (fun z ↦ g z (extendVec (I := I) a₁ z) (extendVec (I := I) a₂ z)) y :=
    g.mdifferentiableAt_apply
      ((extendVec_contMDiff (I := I) a₁ y).mdifferentiableAt (by simp))
      ((extendVec_contMDiff (I := I) a₂ y).mdifferentiableAt (by simp))
  let f1 : M → ℝ := (fun z ↦ g z (extendVec (I := I) u₀ z) (extendVec (I := I) u₃ z)) *
    (fun z ↦ g z (extendVec (I := I) u₁ z) (extendVec (I := I) u₂ z))
  let f2 : M → ℝ := (fun z ↦ g z (extendVec (I := I) u₁ z) (extendVec (I := I) u₂ z)) *
    (fun z ↦ g z (extendVec (I := I) u₀ z) (extendVec (I := I) u₃ z))
  let f3 : M → ℝ := (fun z ↦ g z (extendVec (I := I) u₀ z) (extendVec (I := I) u₂ z)) *
    (fun z ↦ g z (extendVec (I := I) u₁ z) (extendVec (I := I) u₃ z))
  let f4 : M → ℝ := (fun z ↦ g z (extendVec (I := I) u₁ z) (extendVec (I := I) u₃ z)) *
    (fun z ↦ g z (extendVec (I := I) u₀ z) (extendVec (I := I) u₂ z))
  have hmd_1 : MDiffAt f1 y := hmd_g (a₁ := u₀) (a₂ := u₃) |>.mul (hmd_g (a₁ := u₁) (a₂ := u₂))
  have hmd_2 : MDiffAt f2 y := hmd_g (a₁ := u₁) (a₂ := u₂) |>.mul (hmd_g (a₁ := u₀) (a₂ := u₃))
  have hmd_3 : MDiffAt f3 y := hmd_g (a₁ := u₀) (a₂ := u₂) |>.mul (hmd_g (a₁ := u₁) (a₂ := u₃))
  have hmd_4 : MDiffAt f4 y := hmd_g (a₁ := u₁) (a₂ := u₃) |>.mul (hmd_g (a₁ := u₀) (a₂ := u₂))
  have hv0 : ![u₀, u₁, u₂, u₃] 0 = u₀ := rfl
  have hv1 : ![u₀, u₁, u₂, u₃] 1 = u₁ := rfl
  have hv2 : ![u₀, u₁, u₂, u₃] 2 = u₂ := rfl
  have hv3 : ![u₀, u₁, u₂, u₃] 3 = u₃ := rfl
  rw [hK_split, covDerivCovTensor_def]
  simp only [hv0, hv1, hv2, hv3]
  have hfun_split :
      (fun z ↦ cP * (g z (extendVec (I := I) u₀ z) (extendVec (I := I) u₃ z) *
            g z (extendVec (I := I) u₁ z) (extendVec (I := I) u₂ z) +
          g z (extendVec (I := I) u₁ z) (extendVec (I := I) u₂ z) *
            g z (extendVec (I := I) u₀ z) (extendVec (I := I) u₃ z) -
          g z (extendVec (I := I) u₀ z) (extendVec (I := I) u₂ z) *
            g z (extendVec (I := I) u₁ z) (extendVec (I := I) u₃ z) -
          g z (extendVec (I := I) u₁ z) (extendVec (I := I) u₃ z) *
            g z (extendVec (I := I) u₀ z) (extendVec (I := I) u₂ z))) =
      (fun _ ↦ cP) * (((f1 + f2) - f3) - f4) := rfl
  have hmul_cP :=
    mvfderiv_mul (mdifferentiableAt_const (c := cP) (I := I) (x := y))
      (((hmd_1.add hmd_2).sub hmd_3).sub hmd_4)
  rw [hfun_split, congr($hmul_cP e),
    mvfderiv_sub ((hmd_1.add hmd_2).sub hmd_3) hmd_4, mvfderiv_sub (hmd_1.add hmd_2) hmd_3,
    mvfderiv_add hmd_1 hmd_2, mvfderiv_const]
  rw [covDerivCovTensor_def] at hm1 hm2 hm3 hm4
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hm1 hm2 hm3 hm4
  simp only [_root_.sub_apply, _root_.add_apply, smul_apply, smul_eq_mul, _root_.zero_apply]
  have hm1' : mvfderiv I f1 y e =
    ∑ k : Fin 4,
      g y (Function.update ![u₀, u₃, u₁, u₂] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₀, u₃, u₁, u₂] k)) y e) 0)
          (Function.update ![u₀, u₃, u₁, u₂] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₀, u₃, u₁, u₂] k)) y e) 1) *
        g y (Function.update ![u₀, u₃, u₁, u₂] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₀, u₃, u₁, u₂] k)) y e) 2)
          (Function.update ![u₀, u₃, u₁, u₂] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₀, u₃, u₁, u₂] k)) y e) 3) :=
    eq_of_sub_eq_zero hm1
  have hm2' : mvfderiv I f2 y e =
    ∑ k : Fin 4,
      g y (Function.update ![u₁, u₂, u₀, u₃] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₁, u₂, u₀, u₃] k)) y e) 0)
          (Function.update ![u₁, u₂, u₀, u₃] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₁, u₂, u₀, u₃] k)) y e) 1) *
        g y (Function.update ![u₁, u₂, u₀, u₃] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₁, u₂, u₀, u₃] k)) y e) 2)
          (Function.update ![u₁, u₂, u₀, u₃] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₁, u₂, u₀, u₃] k)) y e) 3) :=
    eq_of_sub_eq_zero hm2
  have hm3' : mvfderiv I f3 y e =
    ∑ k : Fin 4,
      g y (Function.update ![u₀, u₂, u₁, u₃] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₀, u₂, u₁, u₃] k)) y e) 0)
          (Function.update ![u₀, u₂, u₁, u₃] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₀, u₂, u₁, u₃] k)) y e) 1) *
        g y (Function.update ![u₀, u₂, u₁, u₃] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₀, u₂, u₁, u₃] k)) y e) 2)
          (Function.update ![u₀, u₂, u₁, u₃] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₀, u₂, u₁, u₃] k)) y e) 3) :=
    eq_of_sub_eq_zero hm3
  have hm4' : mvfderiv I f4 y e =
    ∑ k : Fin 4,
      g y (Function.update ![u₁, u₃, u₀, u₂] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₁, u₃, u₀, u₂] k)) y e) 0)
          (Function.update ![u₁, u₃, u₀, u₂] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₁, u₃, u₀, u₂] k)) y e) 1) *
        g y (Function.update ![u₁, u₃, u₀, u₂] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₁, u₃, u₀, u₂] k)) y e) 2)
          (Function.update ![u₁, u₃, u₀, u₂] k
            (g.leviCivitaConnection (extendVec (I := I) (![u₁, u₃, u₀, u₂] k)) y e) 3) :=
    eq_of_sub_eq_zero hm4
  rw [hm1', hm2', hm3', hm4']
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Function.update_self, Function.update_of_ne,
    ne_eq, Fin.reduceEq, not_false_eq_true]
  ring

/-- On any Einstein manifold of dimension `≥ 3`, the divergence `∇^d C_{u_0 u_1 d u_2}` of the
Weyl tensor vanishes identically by the contracted second Bianchi identity (`∇_a Ric = 0`). -/
private lemma sum_covDerivCovTensor_weylTensor_dualBasis_eq_zero_of_isEinstein
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsEinstein) (hdim : 3 ≤ Module.finrank ℝ E) (y : M) (u : Fin 3 → TangentSpace I y) :
    let basY := Module.finBasis ℝ (TangentSpace I y)
    let dY := (g y).toBilinForm.dualBasis (g.nondegenerate y) basY
    ∑ j, covDerivCovTensor g.leviCivitaConnection
        (fun z (v : Fin 4 → TangentSpace I z) ↦
          g.weylTensor g.leviCivitaConnection z (v 0) (v 1) (v 2) (v 3))
        y (dY j) ![u 0, u 1, basY j, u 2] = 0 := by
  intro basY dY
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  rcases isEinstein_iff _ |>.mp hg with ⟨k, hk⟩
  rw [isEinsteinWith_def] at hk
  have hterm (j : Fin (Module.finrank ℝ (TangentSpace I y))) :
      covDerivCovTensor g.leviCivitaConnection
          (fun z (v : Fin 4 → TangentSpace I z) ↦
            g.weylTensor g.leviCivitaConnection z (v 0) (v 1) (v 2) (v 3))
          y (dY j) ![u 0, u 1, basY j, u 2] =
        g y (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection
          y (dY j) (basY j) (u 2) (u 0)) (u 1) := by
    let w := dY j; let u₀ := u 0; let u₁ := u 1; let u₂ := basY j; let u₃ := u 2
    let U₀ := extendVec (I := I) u₀; let U₁ := extendVec (I := I) u₁
    let U₂ := extendVec (I := I) u₂; let U₃ := extendVec (I := I) u₃
    have h0 : CMDiff ∞ (T% U₀) := extendVec_contMDiff (I := I) u₀
    have h1 : CMDiff ∞ (T% U₁) := extendVec_contMDiff (I := I) u₁
    have h2 : CMDiff ∞ (T% U₂) := extendVec_contMDiff (I := I) u₂
    have h3 : CMDiff ∞ (T% U₃) := extendVec_contMDiff (I := I) u₃
    have hd := PseudoRiemannian.Conformal.apply_derivCurvatureTensor hlc.isMetricCompatible
      g.leviCivitaConnection y w h0 h1 h2 h3
    have hU0y : U₀ y = u₀ := extendVec_apply_self (I := I) u₀
    have hU1y : U₁ y = u₁ := extendVec_apply_self (I := I) u₁
    have hU2y : U₂ y = u₂ := extendVec_apply_self (I := I) u₂
    have hU3y : U₃ y = u₃ := extendVec_apply_self (I := I) u₃
    have hd' : g y (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection
          y w u₀ u₁ u₂) u₃ =
        mvfderiv I (fun z ↦ g z (g.leviCivitaConnection.curvatureTensor z
          (U₀ z) (U₁ z) (U₂ z)) (U₃ z)) y w -
        g y (g.leviCivitaConnection.curvatureTensor y (g.leviCivitaConnection U₀ y w)
            u₁ u₂) u₃ -
        g y (g.leviCivitaConnection.curvatureTensor y u₀
            (g.leviCivitaConnection U₁ y w) u₂) u₃ -
        g y (g.leviCivitaConnection.curvatureTensor y u₀ u₁
            (g.leviCivitaConnection U₂ y w)) u₃ -
        g y (g.leviCivitaConnection.curvatureTensor y u₀ u₁ u₂)
            (g.leviCivitaConnection U₃ y w) := by
      simpa only [hU0y, hU1y, hU2y, hU3y] using hd
    have hswap := PseudoRiemannian.Conformal.apply_derivCurvatureTensor_swap_pairs
      hlc.isMetricCompatible hlc.torsion y w u₀ u₁ u₂ u₃
    have hv0 : ![u₀, u₁, u₂, u₃] 0 = u₀ := rfl
    have hv1 : ![u₀, u₁, u₂, u₃] 1 = u₁ := rfl
    have hv2 : ![u₀, u₁, u₂, u₃] 2 = u₂ := rfl
    have hv3 : ![u₀, u₁, u₂, u₃] 3 = u₃ := rfl
    have hRm :
        covDerivCovTensor g.leviCivitaConnection
          (fun z (v : Fin 4 → TangentSpace I z) ↦
            g.riemannTensor g.leviCivitaConnection z (v 0) (v 1) (v 2) (v 3))
          y w ![u₀, u₁, u₂, u₃] =
        g y (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection
          y w u₂ u₃ u₀) u₁ := by
      rw [covDerivCovTensor_def, Fin.sum_univ_four]
      simp only [riemannTensor_apply, hv0, hv1, hv2, hv3, Function.update_self,
        Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
      have hRmU :
          mvfderiv I (fun z ↦ g z (g.leviCivitaConnection.curvatureTensor z
              (U₀ z) (U₁ z) (U₂ z)) (U₃ z)) y w -
            (g y (g.leviCivitaConnection.curvatureTensor y (g.leviCivitaConnection U₀ y w)
                u₁ u₂) u₃ +
              g y (g.leviCivitaConnection.curvatureTensor y u₀
                (g.leviCivitaConnection U₁ y w) u₂) u₃ +
              g y (g.leviCivitaConnection.curvatureTensor y u₀ u₁
                (g.leviCivitaConnection U₂ y w)) u₃ +
              g y (g.leviCivitaConnection.curvatureTensor y u₀ u₁ u₂)
                (g.leviCivitaConnection U₃ y w)) =
            g y (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection
              y w u₀ u₁ u₂) u₃ := by
        rw [hd']; ring
      change mvfderiv I (fun z ↦ g z (g.leviCivitaConnection.curvatureTensor z
          (U₀ z) (U₁ z) (U₂ z)) (U₃ z)) y w -
        (g y (g.leviCivitaConnection.curvatureTensor y (g.leviCivitaConnection U₀ y w)
            u₁ u₂) u₃ +
          g y (g.leviCivitaConnection.curvatureTensor y u₀
            (g.leviCivitaConnection U₁ y w) u₂) u₃ +
          g y (g.leviCivitaConnection.curvatureTensor y u₀ u₁
            (g.leviCivitaConnection U₂ y w)) u₃ +
          g y (g.leviCivitaConnection.curvatureTensor y u₀ u₁ u₂)
            (g.leviCivitaConnection U₃ y w)) = _
      rw [hRmU]
      exact hswap
    have hKN := covDerivCovTensor_kulkarniNomizu_isEinstein_eq_zero hg hdim y w u₀ u₁ u₂ u₃
    have hmd_R : MDiffAt (fun z ↦ g.riemannTensor g.leviCivitaConnection z
        (extendVec (I := I) u₀ z) (extendVec (I := I) u₁ z)
        (extendVec (I := I) u₂ z) (extendVec (I := I) u₃ z)) y :=
      g.mdifferentiableAt_riemannTensor_apply g.leviCivitaConnection
        ((extendVec_contMDiff (I := I) u₀ y).mdifferentiableAt (by simp))
        ((extendVec_contMDiff (I := I) u₁ y).mdifferentiableAt (by simp))
        ((extendVec_contMDiff (I := I) u₂ y).mdifferentiableAt (by simp))
        ((extendVec_contMDiff (I := I) u₃ y).mdifferentiableAt (by simp))
    have hmd_KN : MDiffAt (fun z ↦
        kulkarniNomizu (g.schoutenTensor g.leviCivitaConnection z) (g z).toBilinForm
          (extendVec (I := I) u₀ z) (extendVec (I := I) u₁ z)
          (extendVec (I := I) u₂ z) (extendVec (I := I) u₃ z)) y := by
      have hW := g.mdifferentiableAt_weylTensor_apply g.leviCivitaConnection
        ((extendVec_contMDiff (I := I) u₀ y).mdifferentiableAt (by simp))
        ((extendVec_contMDiff (I := I) u₁ y).mdifferentiableAt (by simp))
        ((extendVec_contMDiff (I := I) u₂ y).mdifferentiableAt (by simp))
        ((extendVec_contMDiff (I := I) u₃ y).mdifferentiableAt (by simp))
      have hK_eq : (fun z ↦
          kulkarniNomizu (g.schoutenTensor g.leviCivitaConnection z) (g z).toBilinForm
            (extendVec (I := I) u₀ z) (extendVec (I := I) u₁ z)
            (extendVec (I := I) u₂ z) (extendVec (I := I) u₃ z)) =
          (fun z ↦ g.riemannTensor g.leviCivitaConnection z
            (extendVec (I := I) u₀ z) (extendVec (I := I) u₁ z)
            (extendVec (I := I) u₂ z) (extendVec (I := I) u₃ z)) -
          (fun z ↦ g.weylTensor g.leviCivitaConnection z
            (extendVec (I := I) u₀ z) (extendVec (I := I) u₁ z)
            (extendVec (I := I) u₂ z) (extendVec (I := I) u₃ z)) := by
        funext z; simp only [Pi.sub_apply, weylTensor_apply]; ring
      rw [hK_eq]
      exact hmd_R.sub hW
    have hw0 : ![u 0, u 1, basY j, u 2] 0 = u₀ := rfl
    have hw1 : ![u 0, u 1, basY j, u 2] 1 = u₁ := rfl
    have hw2 : ![u 0, u 1, basY j, u 2] 2 = u₂ := rfl
    have hw3 : ![u 0, u 1, basY j, u 2] 3 = u₃ := rfl
    rw [covDerivCovTensor_def] at hRm hKN ⊢
    simp only [weylTensor_apply, hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3] at hRm hKN ⊢
    have hfun : (fun z ↦ g.riemannTensor g.leviCivitaConnection z
          (extendVec (I := I) u₀ z) (extendVec (I := I) u₁ z)
          (extendVec (I := I) u₂ z) (extendVec (I := I) u₃ z) -
        kulkarniNomizu (g.schoutenTensor g.leviCivitaConnection z) (g z).toBilinForm
          (extendVec (I := I) u₀ z) (extendVec (I := I) u₁ z)
          (extendVec (I := I) u₂ z) (extendVec (I := I) u₃ z)) =
        (fun z ↦ g.riemannTensor g.leviCivitaConnection z
          (extendVec (I := I) u₀ z) (extendVec (I := I) u₁ z)
          (extendVec (I := I) u₂ z) (extendVec (I := I) u₃ z)) -
        (fun z ↦ kulkarniNomizu (g.schoutenTensor g.leviCivitaConnection z) (g z).toBilinForm
          (extendVec (I := I) u₀ z) (extendVec (I := I) u₁ z)
          (extendVec (I := I) u₂ z) (extendVec (I := I) u₃ z)) := rfl
    rw [hfun, mvfderiv_sub hmd_R hmd_KN, _root_.sub_apply, Finset.sum_sub_distrib]
    dsimp only [w, u₀, u₁, u₂, u₃] at hRm hKN
    linarith
  simp_rw [hterm]
  let B : LinearMap.BilinForm ℝ (TangentSpace I y) :=
    LinearMap.mk₂ ℝ
      (fun a b ↦ g y (g.leviCivitaConnection.derivCurvatureTensor
        g.leviCivitaConnection y a b (u 2) (u 0)) (u 1))
      (fun _ _ _ ↦ by
        simp only [map_add, LinearMap.add_apply, _root_.add_apply])
      (fun _ _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul])
      (fun _ _ _ ↦ by
        simp only [map_add, LinearMap.add_apply, _root_.add_apply])
      (fun _ _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul])
  have htr_swap : (∑ j, B (dY j) (basY j)) = ∑ j, B (basY j) (dY j) := by
    rw [← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis
        (g y).toBilinForm (g.nondegenerate y) B basY,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm
        (g.symm y) (g.nondegenerate y) B basY]
  have hbianchi : (∑ j, B (basY j) (dY j)) =
      g.leviCivitaConnection.derivRicciTensor y (u 2) (u 0) (u 1) -
        g.leviCivitaConnection.derivRicciTensor y (u 2) (u 1) (u 0) :=
    PseudoRiemannian.Conformal.sum_apply_derivCurvatureTensor_dualBasis_eq_sub
      hlc.isMetricCompatible hlc.torsion y basY (u 2) (u 0) (u 1)
  have hderivRic : ∀ p q r : TangentSpace I y,
      g.leviCivitaConnection.derivRicciTensor y p q r = 0 := by
    intro p q r
    let P := extendVec (I := I) p; let Q := extendVec (I := I) q
    have hP : MDiffAt (T% P) y := (extendVec_contMDiff (I := I) p y).mdifferentiableAt (by simp)
    have hQ : MDiffAt (T% Q) y := (extendVec_contMDiff (I := I) q y).mdifferentiableAt (by simp)
    rw [← extendVec_apply_self (I := I) p, ← extendVec_apply_self (I := I) q]
    rw [g.leviCivitaConnection.derivRicciTensor_apply hP hQ r]
    have hric_pt (z : M) (a b : TangentSpace I z) :
        g.leviCivitaConnection.ricciTensor z a b = k * g z a b := by
      rw [hk z]; rfl
    have hric_fun : (fun z ↦ g.leviCivitaConnection.ricciTensor z (P z) (Q z)) =
        (fun _ ↦ k) * (fun z ↦ g z (P z) (Q z)) := by
      funext z; simp only [Pi.mul_apply, hric_pt z]
    rw [hric_fun, mvfderiv_mul mdifferentiableAt_const (g.mdifferentiableAt_apply hP hQ),
      mvfderiv_const]
    simp only [_root_.add_apply, _root_.zero_apply, smul_apply, smul_eq_mul]
    rw [hlc.isMetricCompatible.mvfderiv_eq hP hQ r]
    simp only [hric_pt y]
    ring
  change (∑ j, B (dY j) (basY j)) = 0
  rw [htr_swap, hbianchi, hderivRic, hderivRic, sub_self]

private lemma weylTensor_eq_zero_of_finrank_le_one
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (h1 : Module.finrank ℝ E ≤ 1) (y : M) :
    g.weylTensor g.leviCivitaConnection y = 0 := by
  have h1' : Module.finrank ℝ (TangentSpace I y) ≤ 1 := by
    rwa [TauCeti.finrank_tangentSpace]
  obtain ⟨v₀, hv₀⟩ := finrank_le_one_iff.mp h1'
  ext u v w z
  obtain ⟨cu, rfl⟩ := hv₀ u
  obtain ⟨cv, rfl⟩ := hv₀ v
  have hanti := g.weylTensor_antisymm_first g.leviCivitaConnection y v₀ v₀ w z
  have hzero : g.weylTensor g.leviCivitaConnection y v₀ v₀ w z = 0 := by linarith
  simp [hzero]

/-- **Vanishing of the Bach tensor on Einstein manifolds**: on any Einstein pseudo-Riemannian
manifold of dimension `≠ 2` (in particular, every 4-dimensional Einstein manifold),
`bachTensor g = 0` everywhere on `M`. -/
theorem bachTensor_eq_zero_of_isEinstein
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsEinstein) (hn : Module.finrank ℝ E ≠ 2) (x : M) (b c : TangentSpace I x) :
    bachTensor g x b c = 0 := by
  by_cases hdim : 3 ≤ Module.finrank ℝ E
  · rw [bachTensor_apply]; dsimp only
    let bas := Module.finBasis ℝ (TangentSpace I x)
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) bas
    let C : (y : M) → (Fin 4 → TangentSpace I y) → ℝ := fun y v ↦
      g.weylTensor g.leviCivitaConnection y (v 0) (v 1) (v 2) (v 3)
    let divC : (y : M) → (Fin 3 → TangentSpace I y) → ℝ := fun y u ↦
      let basY := Module.finBasis ℝ (TangentSpace I y)
      let dY := (g y).toBilinForm.dualBasis (g.nondegenerate y) basY
      ∑ j, covDerivCovTensor g.leviCivitaConnection C y (dY j) ![u 0, u 1, basY j, u 2]
    have hdivC : divC = 0 := by
      funext y u
      exact sum_covDerivCovTensor_weylTensor_dualBasis_eq_zero_of_isEinstein hg hdim y u
    have hfirst :
        (∑ i, covDerivCovTensor g.leviCivitaConnection divC x (d i) ![bas i, b, c]) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [covDerivCovTensor_def, hdivC, Pi.zero_apply, mvfderiv_const, _root_.zero_apply,
        Finset.sum_const_zero, sub_zero]
    rw [hfirst, sum_ricciTensor_weylTensor_eq_zero_of_isEinstein hg hn]
    norm_num
  · have h1 : Module.finrank ℝ E ≤ 1 := by omega
    exact bachTensor_eq_zero_of_weylTensor_eq_zero
      (weylTensor_eq_zero_of_finrank_le_one g h1) x b c

/-- On the curved 4D Lorentzian Einstein manifold `ads2H2Metric 1 1`, `bachTensor` vanishes
identically everywhere on `ℝ⁴`. -/
theorem bachTensor_ads2H2Metric_one_one_eq_zero
    (x : EuclideanSpace ℝ (Fin 4))
    (b c : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    bachTensor (ads2H2Metric 1 1) x b c = 0 :=
  bachTensor_eq_zero_of_isEinstein isEinstein_ads2H2Metric_one_one
    (by rw [finrank_euclideanSpace_fin]; norm_num) x b c

end TensorCovariantDeriv

end

end Papers.arxiv_2409_17949
