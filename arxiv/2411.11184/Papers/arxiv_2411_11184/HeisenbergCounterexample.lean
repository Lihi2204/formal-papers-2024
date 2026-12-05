module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "A Lie group corresponding
   to the free Lie algebra and its universality", arXiv:2411.11184,
   https://arxiv.org/abs/2411.11184. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
public import TauCeti.LinearAlgebra.Trace.Nilpotent

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# Counterexample to Discrete-Central-Quotient Linearity in §2.4

In the proof of Theorems 2.10–2.11 (`main.tex`, lines 1519–1522),
the paper states that by Ado's theorem, for every connected real Lie group $G$ some quotient of
$G$ by a discrete central subgroup $Z \le Z(G)$ is linear (admits a faithful finite-dimensional
real linear representation).

This module constructs the canonical 3-dimensional connected real Lie group
$G = H_3(\mathbb{R}) / 2\pi\mathbb{Z} \cong \mathbb{R} \times \mathbb{R} \times S^1$
(`HeisenbergCircle`) and proves that:

1. Every continuous finite-dimensional real linear representation
   $\Phi : G \to \mathrm{GL}(V)$ vanishes identically on the entire central circle
   $Z(G) = \{(0, 0, z) : z \in S^1\}$.
2. Consequently, for every discrete subgroup $D \le Z(G)$, the quotient $G / D$ admits **no**
   faithful continuous finite-dimensional real linear representation.

## Main declarations

* `HeisenbergCircle`: the connected 3-dimensional real Lie group $H_3(\mathbb{R}) / 2\pi\mathbb{Z}$.
* `heisenbergModel`: the smooth model with corners `𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))`.
* `HeisenbergCircle.instLieGroup`: smooth real Lie group structure on `HeisenbergCircle`.
* `HeisenbergCircle.heisenbergCircle_rep_trivial_on_center`: every continuous finite-dimensional
  real linear representation of `HeisenbergCircle` is trivial on its central circle.
* `HeisenbergCircle.heisenbergCircle_no_linear_discrete_central_quotient`: no quotient of
  `HeisenbergCircle` by a discrete central subgroup admits a faithful continuous
  finite-dimensional real representation.
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology
open Filter

namespace Papers.arxiv_2411_11184

/-! ### The smooth Lie group $H_3(\mathbb{R}) / 2\pi\mathbb{Z}$ -/

/-- The model with corners for `HeisenbergCircle`, matching `ℝ × ℝ × Circle`. -/
abbrev heisenbergModel :
    ModelWithCorners ℝ (ℝ × ℝ × EuclideanSpace ℝ (Fin 1))
      (ModelProd ℝ (ModelProd ℝ (EuclideanSpace ℝ (Fin 1)))) :=
  𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))

/-- The 3-dimensional connected real Lie group $H_3(\mathbb{R}) / 2\pi\mathbb{Z}$, realized on the
smooth manifold $\mathbb{R} \times \mathbb{R} \times S^1$ with twisted Heisenberg multiplication
$(x_1, y_1, z_1) \cdot (x_2, y_2, z_2) = (x_1 + x_2, y_1 + y_2, z_1 z_2 e^{i x_1 y_2})$. -/
def HeisenbergCircle : Type := ℝ × ℝ × Circle

namespace HeisenbergCircle

/-- Construct an element of `HeisenbergCircle` from coordinates `(x, y, z)`. -/
def mk (x y : ℝ) (z : Circle) : HeisenbergCircle := (x, y, z)

/-- The first real coordinate of an element of `HeisenbergCircle`. -/
def x (g : HeisenbergCircle) : ℝ := g.1

/-- The second real coordinate of an element of `HeisenbergCircle`. -/
def y (g : HeisenbergCircle) : ℝ := g.2.1

/-- The central circle coordinate of an element of `HeisenbergCircle`. -/
def z (g : HeisenbergCircle) : Circle := g.2.2

@[ext]
theorem ext {g h : HeisenbergCircle} (hx : g.x = h.x) (hy : g.y = h.y) (hz : g.z = h.z) :
    g = h :=
  Prod.ext hx (Prod.ext hy hz)

@[simp] theorem mk_x (a b : ℝ) (c : Circle) : (mk a b c).x = a := by rfl
@[simp] theorem mk_y (a b : ℝ) (c : Circle) : (mk a b c).y = b := by rfl
@[simp] theorem mk_z (a b : ℝ) (c : Circle) : (mk a b c).z = c := by rfl

instance instTopologicalSpace : TopologicalSpace HeisenbergCircle :=
  inferInstanceAs (TopologicalSpace (ℝ × ℝ × Circle))

instance instT2Space : T2Space HeisenbergCircle :=
  inferInstanceAs (T2Space (ℝ × ℝ × Circle))

private theorem contMDiff_circleExp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := by
  have h := contMDiff_oneParameterSubgroup (I := 𝓡 1) circleExpGenerator
  have hfun : (fun t : ℝ ↦ (oneParameterSubgroup circleExpGenerator) (Multiplicative.ofAdd t)) =
      Circle.exp := by
    funext t
    simp only [oneParameterSubgroup_apply, lieExp_circleExpGenerator]
  simpa only [hfun] using h

instance instConnectedSpace : ConnectedSpace HeisenbergCircle := by
  let _ : ConnectedSpace Circle :=
    Circle.exp_surjective.connectedSpace contMDiff_circleExp.continuous
  exact inferInstanceAs (ConnectedSpace (ℝ × ℝ × Circle))

instance instChartedSpace :
    ChartedSpace (ModelProd ℝ (ModelProd ℝ (EuclideanSpace ℝ (Fin 1)))) HeisenbergCircle :=
  inferInstanceAs
    (ChartedSpace (ModelProd ℝ (ModelProd ℝ (EuclideanSpace ℝ (Fin 1)))) (ℝ × ℝ × Circle))

instance instIsManifold : IsManifold heisenbergModel ∞ HeisenbergCircle :=
  inferInstanceAs (IsManifold heisenbergModel ∞ (ℝ × ℝ × Circle))

instance instGroup : Group HeisenbergCircle where
  one := mk 0 0 1
  mul g h := mk (g.x + h.x) (g.y + h.y) (g.z * h.z * Circle.exp (g.x * h.y))
  inv g := mk (-g.x) (-g.y) (g.z⁻¹ * Circle.exp (g.x * g.y))
  mul_assoc a b c := by
    apply ext
    · exact add_assoc a.x b.x c.x
    · exact add_assoc a.y b.y c.y
    · change a.z * b.z * Circle.exp (a.x * b.y) * c.z * Circle.exp ((a.x + b.x) * c.y) =
        a.z * (b.z * c.z * Circle.exp (b.x * c.y)) * Circle.exp (a.x * (b.y + c.y))
      have hexp1 :
          Circle.exp (a.x * b.y) * Circle.exp ((a.x + b.x) * c.y) =
            Circle.exp (b.x * c.y) * Circle.exp (a.x * (b.y + c.y)) := by
        rw [← Circle.exp_add, ← Circle.exp_add]
        congr 1
        ring
      calc
        a.z * b.z * Circle.exp (a.x * b.y) * c.z * Circle.exp ((a.x + b.x) * c.y)
            = a.z * b.z * c.z * (Circle.exp (a.x * b.y) * Circle.exp ((a.x + b.x) * c.y)) := by
              ac_rfl
        _ = a.z * b.z * c.z * (Circle.exp (b.x * c.y) * Circle.exp (a.x * (b.y + c.y))) := by
              rw [hexp1]
        _ = a.z * (b.z * c.z * Circle.exp (b.x * c.y)) * Circle.exp (a.x * (b.y + c.y)) := by
              ac_rfl
  one_mul a := by
    apply ext
    · exact zero_add a.x
    · exact zero_add a.y
    · change 1 * a.z * Circle.exp (0 * a.y) = a.z
      simp
  mul_one a := by
    apply ext
    · exact add_zero a.x
    · exact add_zero a.y
    · change a.z * 1 * Circle.exp (a.x * 0) = a.z
      simp
  inv_mul_cancel a := by
    apply ext
    · exact neg_add_cancel a.x
    · exact neg_add_cancel a.y
    · change a.z⁻¹ * Circle.exp (a.x * a.y) * a.z * Circle.exp (-a.x * a.y) = 1
      have hprod : Circle.exp (a.x * a.y) * Circle.exp (-a.x * a.y) = 1 := by
        rw [← Circle.exp_add]
        have : a.x * a.y + -a.x * a.y = 0 := by ring
        rw [this, Circle.exp_zero]
      calc
        a.z⁻¹ * Circle.exp (a.x * a.y) * a.z * Circle.exp (-a.x * a.y)
            = (a.z⁻¹ * a.z) * (Circle.exp (a.x * a.y) * Circle.exp (-a.x * a.y)) := by
              ac_rfl
        _ = 1 := by rw [inv_mul_cancel, hprod, mul_one]

@[simp] theorem one_x : (1 : HeisenbergCircle).x = 0 := by rfl
@[simp] theorem one_y : (1 : HeisenbergCircle).y = 0 := by rfl
@[simp] theorem one_z : (1 : HeisenbergCircle).z = 1 := by rfl

@[simp] theorem mul_x (g h : HeisenbergCircle) : (g * h).x = g.x + h.x := by rfl
@[simp] theorem mul_y (g h : HeisenbergCircle) : (g * h).y = g.y + h.y := by rfl
@[simp] theorem mul_z (g h : HeisenbergCircle) :
    (g * h).z = g.z * h.z * Circle.exp (g.x * h.y) := by rfl

@[simp] theorem inv_x (g : HeisenbergCircle) : g⁻¹.x = -g.x := by rfl
@[simp] theorem inv_y (g : HeisenbergCircle) : g⁻¹.y = -g.y := by rfl
@[simp] theorem inv_z (g : HeisenbergCircle) :
    g⁻¹.z = g.z⁻¹ * Circle.exp (g.x * g.y) := by rfl

private theorem contMDiff_x : ContMDiff heisenbergModel 𝓘(ℝ, ℝ) ∞ x :=
  contMDiff_fst

private theorem contMDiff_y : ContMDiff heisenbergModel 𝓘(ℝ, ℝ) ∞ y :=
  contMDiff_fst.comp contMDiff_snd

private theorem contMDiff_z : ContMDiff heisenbergModel (𝓡 1) ∞ z :=
  contMDiff_snd.comp contMDiff_snd

instance instLieGroup : LieGroup heisenbergModel ∞ HeisenbergCircle where
  contMDiff_mul := by
    have hx1 : ContMDiff (heisenbergModel.prod heisenbergModel) 𝓘(ℝ, ℝ) ∞
        (fun p : HeisenbergCircle × HeisenbergCircle ↦ p.1.x) :=
      contMDiff_x.comp contMDiff_fst
    have hx2 : ContMDiff (heisenbergModel.prod heisenbergModel) 𝓘(ℝ, ℝ) ∞
        (fun p : HeisenbergCircle × HeisenbergCircle ↦ p.2.x) :=
      contMDiff_x.comp contMDiff_snd
    have hy1 : ContMDiff (heisenbergModel.prod heisenbergModel) 𝓘(ℝ, ℝ) ∞
        (fun p : HeisenbergCircle × HeisenbergCircle ↦ p.1.y) :=
      contMDiff_y.comp contMDiff_fst
    have hy2 : ContMDiff (heisenbergModel.prod heisenbergModel) 𝓘(ℝ, ℝ) ∞
        (fun p : HeisenbergCircle × HeisenbergCircle ↦ p.2.y) :=
      contMDiff_y.comp contMDiff_snd
    have hz1 : ContMDiff (heisenbergModel.prod heisenbergModel) (𝓡 1) ∞
        (fun p : HeisenbergCircle × HeisenbergCircle ↦ p.1.z) :=
      contMDiff_z.comp contMDiff_fst
    have hz2 : ContMDiff (heisenbergModel.prod heisenbergModel) (𝓡 1) ∞
        (fun p : HeisenbergCircle × HeisenbergCircle ↦ p.2.z) :=
      contMDiff_z.comp contMDiff_snd
    exact (hx1.add hx2).prodMk ((hy1.add hy2).prodMk
      ((hz1.mul hz2).mul (contMDiff_circleExp.comp (hx1.mul hy2))))
  contMDiff_inv := by
    exact contMDiff_x.neg.prodMk
      (contMDiff_y.neg.prodMk
        (contMDiff_z.inv.mul (contMDiff_circleExp.comp (contMDiff_x.mul contMDiff_y))))

instance instIsTopologicalGroup : IsTopologicalGroup HeisenbergCircle :=
  topologicalGroup_of_lieGroup heisenbergModel ∞

/-! ### The three canonical one-parameter subgroups and center -/

/-- The one-parameter subgroup `s ↦ (s, 0, 1)` in `HeisenbergCircle`. -/
def gammaX : ContinuousMonoidHom (Multiplicative ℝ) HeisenbergCircle where
  toFun s := mk (Multiplicative.toAdd s) 0 1
  map_one' := rfl
  map_mul' _ _ := by
    apply ext <;> simp
  continuous_toFun :=
    continuous_toAdd.prodMk (continuous_const.prodMk continuous_const)

@[simp] theorem gammaX_x (s : Multiplicative ℝ) : (gammaX s).x = s.toAdd := by rfl
@[simp] theorem gammaX_y (s : Multiplicative ℝ) : (gammaX s).y = 0 := by rfl
@[simp] theorem gammaX_z (s : Multiplicative ℝ) : (gammaX s).z = 1 := by rfl

/-- The one-parameter subgroup `t ↦ (0, t, 1)` in `HeisenbergCircle`. -/
def gammaY : ContinuousMonoidHom (Multiplicative ℝ) HeisenbergCircle where
  toFun t := mk 0 (Multiplicative.toAdd t) 1
  map_one' := rfl
  map_mul' _ _ := by
    apply ext <;> simp
  continuous_toFun :=
    continuous_const.prodMk (continuous_toAdd.prodMk continuous_const)

@[simp] theorem gammaY_x (t : Multiplicative ℝ) : (gammaY t).x = 0 := by rfl
@[simp] theorem gammaY_y (t : Multiplicative ℝ) : (gammaY t).y = t.toAdd := by rfl
@[simp] theorem gammaY_z (t : Multiplicative ℝ) : (gammaY t).z = 1 := by rfl

/-- The central circle one-parameter subgroup `u ↦ (0, 0, Circle.exp u)` in `HeisenbergCircle`. -/
def gammaZ : ContinuousMonoidHom (Multiplicative ℝ) HeisenbergCircle where
  toFun u := mk 0 0 (Circle.exp (Multiplicative.toAdd u))
  map_one' := by
    apply ext <;> simp
  map_mul' _ _ := by
    apply ext <;> simp [Circle.exp_add]
  continuous_toFun :=
    continuous_const.prodMk
      (continuous_const.prodMk (contMDiff_circleExp.continuous.comp continuous_toAdd))

@[simp] theorem gammaZ_x (u : Multiplicative ℝ) : (gammaZ u).x = 0 := by rfl
@[simp] theorem gammaZ_y (u : Multiplicative ℝ) : (gammaZ u).y = 0 := by rfl
@[simp] theorem gammaZ_z (u : Multiplicative ℝ) :
    (gammaZ u).z = Circle.exp u.toAdd := by rfl

theorem gammaX_commutator_gammaY (s t : ℝ) :
    gammaX (Multiplicative.ofAdd s) * gammaY (Multiplicative.ofAdd t) *
      (gammaX (Multiplicative.ofAdd s))⁻¹ * (gammaY (Multiplicative.ofAdd t))⁻¹ =
      gammaZ (Multiplicative.ofAdd (s * t)) := by
  apply ext <;> simp

theorem gammaZ_commute_gammaX (u s : ℝ) :
    gammaZ (Multiplicative.ofAdd u) * gammaX (Multiplicative.ofAdd s) =
      gammaX (Multiplicative.ofAdd s) * gammaZ (Multiplicative.ofAdd u) := by
  apply ext <;> simp [mul_comm]

theorem central_mem_center (w : Circle) :
    mk 0 0 w ∈ Subgroup.center HeisenbergCircle := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply ext <;> simp [mul_comm]

theorem gammaZ_two_pi : gammaZ (Multiplicative.ofAdd (2 * Real.pi)) = 1 := by
  apply ext
  · simp
  · simp
  · exact Circle.exp_two_pi

/-! ### Linear algebra: nilpotence of a central commutator and injectivity of `exp` on nilpotents -/

private theorem isNilpotent_of_commutator_commute {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A B C : V →L[ℝ] V}
    (hC : C = A * B - B * A) (hAC : A * C = C * A) : IsNilpotent C := by
  let A' : Module.End ℝ V := A.toLinearMap
  let B' : Module.End ℝ V := B.toLinearMap
  let C' : Module.End ℝ V := C.toLinearMap
  have hC' : C' = A' * B' - B' * A' := by
    ext v
    simpa [A', B', C', ContinuousLinearMap.mul_def] using congrArg (fun f ↦ f v) hC
  have hAC' : A' * C' = C' * A' := by
    ext v
    simpa [A', C', ContinuousLinearMap.mul_def] using congrArg (fun f ↦ f v) hAC
  have hcomm : Commute A' C' := hAC'
  have hnil' : IsNilpotent C' := by
    rw [LinearMap.isNilpotent_iff_forall_trace_pow_eq_zero]
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hcomm_pow : A' * C' ^ m = C' ^ m * A' := hcomm.pow_right m
    have htr : LinearMap.trace ℝ V (C' ^ m * (B' * A')) =
        LinearMap.trace ℝ V (C' ^ m * (A' * B')) := by
      calc
        LinearMap.trace ℝ V (C' ^ m * (B' * A'))
            = LinearMap.trace ℝ V ((C' ^ m * B') * A') := by rw [mul_assoc]
        _ = LinearMap.trace ℝ V (A' * (C' ^ m * B')) :=
            LinearMap.trace_mul_comm ℝ (C' ^ m * B') A'
        _ = LinearMap.trace ℝ V ((A' * C' ^ m) * B') := by rw [mul_assoc]
        _ = LinearMap.trace ℝ V ((C' ^ m * A') * B') := by rw [hcomm_pow]
        _ = LinearMap.trace ℝ V (C' ^ m * (A' * B')) := by rw [mul_assoc]
    calc
      LinearMap.trace ℝ V (C' ^ (m + 1))
          = LinearMap.trace ℝ V (C' ^ m * C') := by rw [pow_succ]
      _ = LinearMap.trace ℝ V (C' ^ m * (A' * B' - B' * A')) := by rw [hC']
      _ = LinearMap.trace ℝ V (C' ^ m * (A' * B')) -
            LinearMap.trace ℝ V (C' ^ m * (B' * A')) := by rw [mul_sub, map_sub]
      _ = 0 := by rw [htr, sub_self]
  obtain ⟨k, hk⟩ := hnil'
  refine ⟨k, ?_⟩
  ext v
  have hpow_coe : ∀ m : ℕ, ((C ^ m : V →L[ℝ] V) : V →ₗ[ℝ] V) = C' ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      ext w
      simp [pow_succ, ih, C', ContinuousLinearMap.mul_def]
  have h1 : (C ^ k) v = (C' ^ k) v := congrArg (fun f : V →ₗ[ℝ] V ↦ f v) (hpow_coe k)
  have h2 : (C' ^ k) v = 0 := congrArg (fun f : Module.End ℝ V ↦ f v) hk
  exact h1.trans h2

private theorem eq_zero_of_pow_eq_zero_of_exp_eq_one {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] {u : R} :
    ∀ k : ℕ, u ^ k = 0 → NormedSpace.exp u = 1 → u = 0 := by
  intro k
  induction k with
  | zero =>
    intro h0 _
    have h1 : (1 : R) = 0 := by simpa using h0
    simpa [h1] using (mul_one u).symm
  | succ k ih =>
    intro hk hexp
    rcases k with _ | k
    · simpa using hk
    · let : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
      have hexp_sum : NormedSpace.exp u =
          ∑ m ∈ Finset.range (k + 2), ((m.factorial : ℝ)⁻¹) • u ^ m := by
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
        refine tsum_eq_sum fun m hm ↦ ?_
        have hle : k + 2 ≤ m := by
          simpa [Finset.mem_range, not_lt] using hm
        have hpow : u ^ m = 0 := by
          rw [← Nat.add_sub_of_le hle, pow_add, hk, zero_mul]
        simp [hpow]
      have hsub : ∑ m ∈ Finset.range (k + 1),
          (((m + 1).factorial : ℝ)⁻¹) • u ^ (m + 1) = 0 := by
        rw [Finset.sum_range_succ'] at hexp_sum
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] at hexp_sum
        have : ∑ m ∈ Finset.range (k + 1),
            (((m + 1).factorial : ℝ)⁻¹) • u ^ (m + 1) + 1 = 1 :=
          hexp_sum.symm.trans hexp
        exact add_right_cancel (this.trans (zero_add 1).symm)
      have hmul := congrArg (fun x : R ↦ u ^ k * x) hsub
      rw [mul_zero, Finset.mul_sum] at hmul
      rw [Finset.sum_range_succ'] at hmul
      have hrest : ∑ m ∈ Finset.range k,
          u ^ k * ((((m + 1 + 1).factorial : ℝ)⁻¹) • u ^ (m + 1 + 1)) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [mul_smul_comm, ← pow_add]
        have hle : k + 2 ≤ k + (m + 1 + 1) := by omega
        have hpow : u ^ (k + (m + 1 + 1)) = 0 := by
          rw [← Nat.add_sub_of_le hle, pow_add, hk, zero_mul]
        simp [hpow]
      rw [hrest, zero_add, mul_smul_comm, ← pow_add] at hmul
      simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at hmul
      exact ih hmul hexp

private theorem exists_generator_of_oneParam {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] (φ : ContinuousMonoidHom (Multiplicative ℝ) Rˣ) :
    let : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
    let : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
    ∃ A : R, ∀ t : ℝ, (φ (Multiplicative.ofAdd t) : R) = NormedSpace.exp (t • A) := by
  let : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  let : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  let X := (oneParameterSubgroupEquiv (I := 𝓘(ℝ, R)) (G := Rˣ)).symm φ
  refine ⟨unitsLieAlgebraEquiv X, fun t ↦ ?_⟩
  have h1 := (oneParameterSubgroupEquiv (I := 𝓘(ℝ, R)) (G := Rˣ)).apply_symm_apply φ
  rw [oneParameterSubgroupEquiv_apply] at h1
  have h2 := DFunLike.congr_fun h1 (Multiplicative.ofAdd t)
  rw [oneParameterSubgroup_eq_expUnitHom, TauCeti.expUnitHom_apply] at h2
  have h3 := congrArg Units.val h2
  rw [TauCeti.expUnit_coe] at h3
  exact h3.symm

private theorem hasDerivAt_exp_smul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (A : R) (t : ℝ) :
    let : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (NormedSpace.exp (t • A) * A) t := by
  let : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  exact hasDerivAt_exp_smul_const A t

private theorem commute_of_exp_commute {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {A C : R}
    (h : let : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
      ∀ u s : ℝ, NormedSpace.exp (u • C) * NormedSpace.exp (s • A) =
        NormedSpace.exp (s • A) * NormedSpace.exp (u • C)) :
    A * C = C * A := by
  let : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  have hstep1 : ∀ s : ℝ, C * NormedSpace.exp (s • A) = NormedSpace.exp (s • A) * C := by
    intro s
    have hL : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • C) * NormedSpace.exp (s • A))
        ((1 * C) * NormedSpace.exp (s • A)) 0 := by
      have hd := hasDerivAt_exp_smul C 0
      rw [zero_smul, NormedSpace.exp_zero] at hd
      exact hd.mul_const (NormedSpace.exp (s • A))
    have hR : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (s • A) * NormedSpace.exp (u • C))
        (NormedSpace.exp (s • A) * (1 * C)) 0 := by
      have hd := hasDerivAt_exp_smul C 0
      rw [zero_smul, NormedSpace.exp_zero] at hd
      exact hd.const_mul (NormedSpace.exp (s • A))
    have heq : (fun u : ℝ ↦ NormedSpace.exp (u • C) * NormedSpace.exp (s • A)) =
        (fun u : ℝ ↦ NormedSpace.exp (s • A) * NormedSpace.exp (u • C)) := by
      funext u
      exact h u s
    rw [heq] at hL
    simpa [one_mul] using hL.unique hR
  have hL : HasDerivAt (fun s : ℝ ↦ C * NormedSpace.exp (s • A)) (C * (1 * A)) 0 := by
    have hd := hasDerivAt_exp_smul A 0
    rw [zero_smul, NormedSpace.exp_zero] at hd
    exact hd.const_mul C
  have hR : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * C) ((1 * A) * C) 0 := by
    have hd := hasDerivAt_exp_smul A 0
    rw [zero_smul, NormedSpace.exp_zero] at hd
    exact hd.mul_const C
  have heq : (fun s : ℝ ↦ C * NormedSpace.exp (s • A)) =
      (fun s : ℝ ↦ NormedSpace.exp (s • A) * C) := by
    funext s
    exact hstep1 s
  rw [heq] at hL
  simpa [one_mul] using (hL.unique hR).symm

private theorem commutator_of_exp_commutator {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {A B C : R}
    (h : let : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
      ∀ s t : ℝ, NormedSpace.exp (s • A) * NormedSpace.exp (t • B) *
        NormedSpace.exp ((-s) • A) * NormedSpace.exp ((-t) • B) =
        NormedSpace.exp ((s * t) • C)) :
    C = A * B - B * A := by
  let : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  have hinvA : ∀ s : ℝ, NormedSpace.exp (s • A) * NormedSpace.exp ((-s) • A) = 1 := by
    intro s
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right (-s))]
    rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hstep1 : ∀ s : ℝ,
      NormedSpace.exp (s • A) * B * NormedSpace.exp ((-s) • A) - B = s • C := by
    intro s
    have h1 : HasDerivAt
        (fun t : ℝ ↦ NormedSpace.exp (s • A) * NormedSpace.exp (t • B) *
          NormedSpace.exp ((-s) • A))
        (NormedSpace.exp (s • A) * (1 * B) * NormedSpace.exp ((-s) • A)) 0 := by
      have hd := hasDerivAt_exp_smul B 0
      rw [zero_smul, NormedSpace.exp_zero] at hd
      exact (hd.const_mul (NormedSpace.exp (s • A))).mul_const (NormedSpace.exp ((-s) • A))
    have h2 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (-B))) (1 * (-B)) 0 := by
      have hd := hasDerivAt_exp_smul (-B) 0
      rw [zero_smul, NormedSpace.exp_zero] at hd
      exact hd
    have hL : HasDerivAt
        (fun t : ℝ ↦ NormedSpace.exp (s • A) * NormedSpace.exp (t • B) *
          NormedSpace.exp ((-s) • A) * NormedSpace.exp (t • (-B)))
        ((NormedSpace.exp (s • A) * (1 * B) * NormedSpace.exp ((-s) • A)) * 1 +
          (NormedSpace.exp (s • A) * 1 * NormedSpace.exp ((-s) • A)) * (1 * (-B))) 0 := by
      convert h1.mul h2 using 1
      simp [zero_smul, NormedSpace.exp_zero]
    have hR : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (s • C))) (1 * (s • C)) 0 := by
      have hd := hasDerivAt_exp_smul (s • C) 0
      rw [zero_smul, NormedSpace.exp_zero] at hd
      exact hd
    have heq :
        (fun t : ℝ ↦ NormedSpace.exp (s • A) * NormedSpace.exp (t • B) *
          NormedSpace.exp ((-s) • A) * NormedSpace.exp (t • (-B))) =
        (fun t : ℝ ↦ NormedSpace.exp (t • (s • C))) := by
      funext t
      have hneg : t • (-B) = (-t) • B := by rw [smul_neg, neg_smul]
      have hsmul : t • (s • C) = (s * t) • C := by rw [smul_smul, mul_comm]
      rw [hneg, hsmul]
      exact h s t
    rw [heq] at hL
    have hu := hL.unique hR
    simp only [one_mul, mul_one, hinvA s, mul_neg, ← sub_eq_add_neg] at hu
    exact hu
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * B) ((1 * A) * B) 0 := by
    have hd := hasDerivAt_exp_smul A 0
    rw [zero_smul, NormedSpace.exp_zero] at hd
    exact hd.mul_const B
  have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-A))) (1 * (-A)) 0 := by
    have hd := hasDerivAt_exp_smul (-A) 0
    rw [zero_smul, NormedSpace.exp_zero] at hd
    exact hd
  have hL : HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp (s • A) * B * NormedSpace.exp (s • (-A)) - B)
      (((1 * A) * B) * 1 + (1 * B) * (1 * (-A))) 0 := by
    simpa [zero_smul, NormedSpace.exp_zero] using (h1.mul h2).sub_const B
  have hR : HasDerivAt (fun s : ℝ ↦ s • C) C 0 := by
    simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const C
  have heq :
      (fun s : ℝ ↦ NormedSpace.exp (s • A) * B * NormedSpace.exp (s • (-A)) - B) =
      (fun s : ℝ ↦ s • C) := by
    funext s
    have hneg : s • (-A) = (-s) • A := by rw [smul_neg, neg_smul]
    rw [hneg]
    exact hstep1 s
  rw [heq] at hL
  have hu := hL.unique hR
  simp only [one_mul, mul_one, mul_neg, ← sub_eq_add_neg] at hu
  exact hu.symm

/-! ### Main counterexample theorems -/

/-- Every continuous finite-dimensional real linear representation of `HeisenbergCircle` is
trivial on the entire central circle $\{(0, 0, z) : z \in S^1\}$. -/
theorem heisenbergCircle_rep_trivial_on_center {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Φ : ContinuousMonoidHom HeisenbergCircle (V →L[ℝ] V)ˣ) (w : Circle) :
    Φ (mk 0 0 w) = 1 := by
  let : CompleteSpace (V →L[ℝ] V) := FiniteDimensional.completeSpace ℝ _
  let : NormedAlgebra ℚ (V →L[ℝ] V) := TauCeti.normedAlgebraRatOfReal
  obtain ⟨A, hA⟩ := exists_generator_of_oneParam (Φ.comp gammaX)
  obtain ⟨B, hB⟩ := exists_generator_of_oneParam (Φ.comp gammaY)
  obtain ⟨C, hC⟩ := exists_generator_of_oneParam (Φ.comp gammaZ)
  have hA' (t : ℝ) : (Φ (gammaX (Multiplicative.ofAdd t)) : V →L[ℝ] V) = NormedSpace.exp (t • A) :=
    hA t
  have hB' (t : ℝ) : (Φ (gammaY (Multiplicative.ofAdd t)) : V →L[ℝ] V) = NormedSpace.exp (t • B) :=
    hB t
  have hC' (t : ℝ) : (Φ (gammaZ (Multiplicative.ofAdd t)) : V →L[ℝ] V) = NormedSpace.exp (t • C) :=
    hC t
  have hcomm_exp : ∀ u s : ℝ,
      NormedSpace.exp (u • C) * NormedSpace.exp (s • A) =
        NormedSpace.exp (s • A) * NormedSpace.exp (u • C) := by
    intro u s
    have h1 := congrArg (fun g : HeisenbergCircle ↦ (Φ g : V →L[ℝ] V))
      (gammaZ_commute_gammaX u s)
    simp only [map_mul, Units.val_mul] at h1
    simpa only [hA', hC'] using h1
  have hAC : A * C = C * A := commute_of_exp_commute hcomm_exp
  have hbr_exp : ∀ s t : ℝ,
      NormedSpace.exp (s • A) * NormedSpace.exp (t • B) *
        NormedSpace.exp ((-s) • A) * NormedSpace.exp ((-t) • B) =
        NormedSpace.exp ((s * t) • C) := by
    intro s t
    have h1 := congrArg (fun g : HeisenbergCircle ↦ (Φ g : V →L[ℝ] V))
      (gammaX_commutator_gammaY s t)
    have hinvX : (gammaX (Multiplicative.ofAdd s))⁻¹ = gammaX (Multiplicative.ofAdd (-s)) := by
      rw [← map_inv, ← ofAdd_neg]
    have hinvY : (gammaY (Multiplicative.ofAdd t))⁻¹ = gammaY (Multiplicative.ofAdd (-t)) := by
      rw [← map_inv, ← ofAdd_neg]
    rw [hinvX, hinvY] at h1
    simp only [map_mul, Units.val_mul] at h1
    simpa only [hA', hB', hC'] using h1
  have hC_eq : C = A * B - B * A := commutator_of_exp_commutator hbr_exp
  have hnil : IsNilpotent C := isNilpotent_of_commutator_commute hC_eq hAC
  have h2pi_exp : NormedSpace.exp ((2 * Real.pi) • C) = 1 := by
    have h1 := congrArg (fun g : HeisenbergCircle ↦ (Φ g : V →L[ℝ] V)) gammaZ_two_pi
    rw [map_one, Units.val_one] at h1
    simpa only [hC'] using h1
  obtain ⟨k, hk⟩ := hnil
  have h2pi_pow : ((2 * Real.pi) • C) ^ k = 0 := by
    rw [smul_pow, hk, smul_zero]
  have h2pi_zero : (2 * Real.pi) • C = 0 :=
    eq_zero_of_pow_eq_zero_of_exp_eq_one k h2pi_pow h2pi_exp
  have hC_zero : C = 0 := by
    rcases smul_eq_zero.mp h2pi_zero with hpi | hzero
    · exact False.elim (mul_ne_zero two_ne_zero Real.pi_ne_zero hpi)
    · exact hzero
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective w
  have hmk : mk 0 0 w = gammaZ (Multiplicative.ofAdd θ) := by
    apply ext <;> simp [hθ]
  rw [hmk]
  apply Units.ext
  have hval := hC' θ
  rw [hval, hC_zero, smul_zero, NormedSpace.exp_zero, Units.val_one]

/-- Counterexample to the claim in the proof of Theorems 2.10–2.11 (`main.tex:1519-1522`):
for `HeisenbergCircle` (a connected 3-dimensional real Lie group), **no** quotient by a
discrete central subgroup admits a faithful continuous finite-dimensional real linear
representation. -/
theorem heisenbergCircle_no_linear_discrete_central_quotient
    (D : Subgroup HeisenbergCircle)
    (hD_center : D ≤ Subgroup.center HeisenbergCircle)
    (hD_discrete : DiscreteTopology D)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (R : let : D.Normal := Subgroup.normal_of_le_center hD_center
      ContinuousMonoidHom (HeisenbergCircle ⧸ D) (V →L[ℝ] V)ˣ) :
    ¬ Function.Injective R := by
  let : D.Normal := Subgroup.normal_of_le_center hD_center
  intro hR_inj
  let q : ContinuousMonoidHom HeisenbergCircle (HeisenbergCircle ⧸ D) :=
    { toMonoidHom := QuotientGroup.mk' D
      continuous_toFun := QuotientGroup.continuous_mk }
  let Φ : ContinuousMonoidHom HeisenbergCircle (V →L[ℝ] V)ˣ := R.comp q
  have hcenter_le_D : ∀ w : Circle, mk 0 0 w ∈ D := by
    intro w
    have htriv : R (q (mk 0 0 w)) = 1 := heisenbergCircle_rep_trivial_on_center Φ w
    have hq : q (mk 0 0 w) = 1 := hR_inj (htriv.trans R.map_one.symm)
    exact (QuotientGroup.eq_one_iff (mk 0 0 w)).mp hq
  -- The discrete subspace `D` cannot contain the entire central circle `{(0, 0, w) : w ∈ Circle}`.
  have hopen : IsOpen ({(1 : D)} : Set D) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU_open, hU_eq⟩ := hopen
  have h1U : (1 : HeisenbergCircle) ∈ U := by
    have : (1 : D) ∈ Subtype.val ⁻¹' U := by rw [hU_eq]; rfl
    exact this
  have hcont : Continuous (fun t : ℝ ↦ mk 0 0 (Circle.exp t)) :=
    continuous_const.prodMk (continuous_const.prodMk contMDiff_circleExp.continuous)
  have htend : Tendsto (fun k : ℕ ↦ mk 0 0 (Circle.exp (1 / ((k : ℝ) + 1)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := (hcont.tendsto 0).comp h0
    simpa [Function.comp_def, Circle.exp_zero, show mk 0 0 (1 : Circle) = 1 from rfl] using h1
  obtain ⟨k, hk⟩ := (htend.eventually (hU_open.mem_nhds h1U)).exists
  have hmemD : mk 0 0 (Circle.exp (1 / ((k : ℝ) + 1))) ∈ D :=
    hcenter_le_D (Circle.exp (1 / ((k : ℝ) + 1)))
  have heq1 : (⟨mk 0 0 (Circle.exp (1 / ((k : ℝ) + 1))), hmemD⟩ : D) = 1 := by
    have : (⟨mk 0 0 (Circle.exp (1 / ((k : ℝ) + 1))), hmemD⟩ : D) ∈ Subtype.val ⁻¹' U := hk
    rw [hU_eq, Set.mem_singleton_iff] at this
    exact this
  have hcircle : Circle.exp (1 / ((k : ℝ) + 1)) = 1 :=
    congrArg (fun g : D ↦ g.1.z) heq1
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hlt : 1 / ((k : ℝ) + 1) < 2 * Real.pi := by
    have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hne : Circle.exp (1 / ((k : ℝ) + 1)) ≠ 1 := by
    intro h
    rw [Circle.exp_eq_one] at h
    obtain ⟨m, hm⟩ := h
    have hm_pos : (0 : ℤ) < m := by
      by_contra hle
      push Not at hle
      have : (m : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) (by positivity)
      linarith
    have hm_ge : (1 : ℤ) ≤ m := hm_pos
    have : 2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      nlinarith [Real.pi_pos]
    linarith
  exact hne hcircle

end HeisenbergCircle

end Papers.arxiv_2411_11184
