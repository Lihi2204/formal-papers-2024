module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16381.CodazziDefs
public import Papers.arxiv_2402_16381.MetricLieProduct
public import Papers.arxiv_2402_16381.SmoothLieGroupBridge
public import Mathlib.Algebra.Lie.Classical
public import PaperLib.Geometry.Riemannian.HomogeneousHarmonicCurvature
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
import TauCeti.Geometry.Lie.Functor

/-!
# Lorentzian Harmonic Curvature on `sl(2, ℝ)` and Smooth Left-Invariant `SL(2, ℝ)` Metrics

Formalizes Proposition `\ref{sl2}` (`main.tex:1237-1264`) of Aberaouze–Boucetta
(`arXiv:2402.16381v1`) on `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ` and lifts it to a smooth
left-invariant Lorentzian metric on `Matrix.SpecialLinearGroup (Fin 2) ℝ` (`SL(2, ℝ)`) with
harmonic curvature and non-parallel Ricci tensor, contrasting with the Riemannian
`Manifold.HomogeneousHarmonicCurvatureConjecture` (Conjecture `\ref{conj}`).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Matrix Module VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 1. Proposition `\ref{sl2}`: Lorentzian Metric on `sl(2, ℝ)` -/

section SL2Algebra

/-- First basis element `X₁ = !![0, 1; -1, 0]` of `sl(2, ℝ)` (Proposition `\ref{sl2}`). -/
def sl2X1 : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨Matrix.of ![![0, 1], ![-1, 0]], by simp [Matrix.trace_fin_two]⟩

/-- Second basis element `X₂ = !![0, 1; 1, 0]` of `sl(2, ℝ)` (Proposition `\ref{sl2}`). -/
def sl2X2 : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], by simp [Matrix.trace_fin_two]⟩

/-- Third basis element `X₃ = !![1, 0; 0, -1]` of `sl(2, ℝ)` (Proposition `\ref{sl2}`). -/
def sl2X3 : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨Matrix.of ![![1, 0], ![0, -1]], by simp [Matrix.trace_fin_two]⟩

@[simp] theorem sl2X1_val : (sl2X1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 1], ![-1, 0]] :=
  by rfl
@[simp] theorem sl2X2_val : (sl2X2 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 1], ![1, 0]] :=
  by rfl
@[simp] theorem sl2X3_val : (sl2X3 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![0, -1]] :=
  by rfl

/-- Commutation relation `[X₁, X₂] = 2 X₃` in `sl(2, ℝ)`. -/
theorem lie_sl2X1_sl2X2 : ⁅sl2X1, sl2X2⁆ = (2 : ℝ) • sl2X3 := by
  ext i j; rw [LieAlgebra.SpecialLinear.sl_bracket]
  fin_cases i <;> fin_cases j <;> simp [sl2X1, sl2X2, sl2X3] <;> norm_num

/-- Commutation relation `[X₃, X₁] = 2 X₂` in `sl(2, ℝ)`. -/
theorem lie_sl2X3_sl2X1 : ⁅sl2X3, sl2X1⁆ = (2 : ℝ) • sl2X2 := by
  ext i j; rw [LieAlgebra.SpecialLinear.sl_bracket]
  fin_cases i <;> fin_cases j <;> simp [sl2X1, sl2X2, sl2X3] <;> norm_num

/-- Commutation relation `[X₃, X₂] = 2 X₁` in `sl(2, ℝ)`. -/
theorem lie_sl2X3_sl2X2 : ⁅sl2X3, sl2X2⁆ = (2 : ℝ) • sl2X1 := by
  ext i j; rw [LieAlgebra.SpecialLinear.sl_bracket]
  fin_cases i <;> fin_cases j <;> simp [sl2X1, sl2X2, sl2X3] <;> norm_num

private def sl2EquivFun : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(A.1 0 1 - A.1 1 0) / 2, (A.1 0 1 + A.1 1 0) / 2, A.1 0 0]
  map_add' _ _ := by ext k; fin_cases k <;> simp <;> ring
  map_smul' _ _ := by ext k; fin_cases k <;> simp <;> ring
  invFun c := c 0 • sl2X1 + c 1 • sl2X2 + c 2 • sl2X3
  left_inv A := by
    have htr : Matrix.trace A.1 = 0 := A.2; rw [Matrix.trace_fin_two] at htr
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2X1, sl2X2, sl2X3] <;> linarith
  right_inv c := by ext k; fin_cases k <;> simp [sl2X1, sl2X2, sl2X3]; ring

/-- Canonical basis `(X₁, X₂, X₃)` of `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
def sl2Basis : Module.Basis (Fin 3) ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  Module.Basis.ofEquivFun sl2EquivFun

@[simp] theorem sl2Basis_zero : sl2Basis 0 = sl2X1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Basis, sl2EquivFun, sl2X1, sl2X2, sl2X3]
@[simp] theorem sl2Basis_one : sl2Basis 1 = sl2X2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Basis, sl2EquivFun, sl2X1, sl2X2, sl2X3]
@[simp] theorem sl2Basis_two : sl2Basis 2 = sl2X3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Basis, sl2EquivFun, sl2X1, sl2X2, sl2X3]
theorem finrank_sl2 : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) = 3 := by
  rw [Module.finrank_eq_card_basis sl2Basis, Fintype.card_fin]

/-- Matrix `!![1, 0, -1; 0, 1, 0; -1, 0, 0]` defining `sl2LorentzBilin α` up to `-8 / α`. -/
def sl2MetricBaseMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, -1], ![0, 1, 0], ![-1, 0, 0]]

/-- The Lorentzian bilinear form `⟨·, ·⟩₀` on `sl(2, ℝ)` from Proposition `\ref{sl2}`, whose
matrix in `sl2Basis = (X₁, X₂, X₃)` is `(-8 / α) • !![1, 0, -1; 0, 1, 0; -1, 0, 0]`. -/
def sl2LorentzBilin (α : ℝ) : LinearMap.BilinForm ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  Matrix.toLinearMap₂ sl2Basis sl2Basis ((-8 / α) • sl2MetricBaseMatrix)

theorem toMatrix₂_sl2LorentzBilin (α : ℝ) :
    LinearMap.toMatrix₂ sl2Basis sl2Basis (sl2LorentzBilin α) =
      (-8 / α) • sl2MetricBaseMatrix :=
  LinearMap.toMatrix₂_toLinearMap₂ sl2Basis sl2Basis ((-8 / α) • sl2MetricBaseMatrix)

/-- Pairing of `sl2LorentzBilin α` on basis elements `sl2Basis i, sl2Basis j`. -/
theorem sl2LorentzBilin_basis (α : ℝ) (i j : Fin 3) :
    sl2LorentzBilin α (sl2Basis i) (sl2Basis j) = (-8 / α) * sl2MetricBaseMatrix i j := by
  simpa [LinearMap.toMatrix₂_apply] using congrFun (congrFun (toMatrix₂_sl2LorentzBilin α) i) j

/-- Pairing `⟨X₁, X₁⟩₀ = -8 / α` on `sl(2, ℝ)`. -/
theorem sl2_g11 (α : ℝ) : sl2LorentzBilin α sl2X1 sl2X1 = -8 / α := by
  simpa [sl2MetricBaseMatrix] using sl2LorentzBilin_basis α 0 0
/-- Pairing `⟨X₁, X₂⟩₀ = 0` on `sl(2, ℝ)`. -/
theorem sl2_g12 (α : ℝ) : sl2LorentzBilin α sl2X1 sl2X2 = 0 := by
  simpa [sl2MetricBaseMatrix] using sl2LorentzBilin_basis α 0 1
/-- Pairing `⟨X₁, X₃⟩₀ = 8 / α` on `sl(2, ℝ)`. -/
theorem sl2_g13 (α : ℝ) : sl2LorentzBilin α sl2X1 sl2X3 = 8 / α := by
  have h : sl2MetricBaseMatrix 0 2 = -1 := rfl
  rw [← sl2Basis_zero, ← sl2Basis_two, sl2LorentzBilin_basis, h]; ring
/-- Pairing `⟨X₂, X₁⟩₀ = 0` on `sl(2, ℝ)`. -/
theorem sl2_g21 (α : ℝ) : sl2LorentzBilin α sl2X2 sl2X1 = 0 := by
  simpa [sl2MetricBaseMatrix] using sl2LorentzBilin_basis α 1 0
/-- Pairing `⟨X₂, X₂⟩₀ = -8 / α` on `sl(2, ℝ)`. -/
theorem sl2_g22 (α : ℝ) : sl2LorentzBilin α sl2X2 sl2X2 = -8 / α := by
  simpa [sl2MetricBaseMatrix] using sl2LorentzBilin_basis α 1 1
/-- Pairing `⟨X₂, X₃⟩₀ = 0` on `sl(2, ℝ)`. -/
theorem sl2_g23 (α : ℝ) : sl2LorentzBilin α sl2X2 sl2X3 = 0 := by
  simpa [sl2MetricBaseMatrix] using sl2LorentzBilin_basis α 1 2
/-- Pairing `⟨X₃, X₁⟩₀ = 8 / α` on `sl(2, ℝ)`. -/
theorem sl2_g31 (α : ℝ) : sl2LorentzBilin α sl2X3 sl2X1 = 8 / α := by
  have h : sl2MetricBaseMatrix 2 0 = -1 := rfl
  rw [← sl2Basis_two, ← sl2Basis_zero, sl2LorentzBilin_basis, h]; ring
/-- Pairing `⟨X₃, X₂⟩₀ = 0` on `sl(2, ℝ)`. -/
theorem sl2_g32 (α : ℝ) : sl2LorentzBilin α sl2X3 sl2X2 = 0 := by
  simpa [sl2MetricBaseMatrix] using sl2LorentzBilin_basis α 2 1
/-- Pairing `⟨X₃, X₃⟩₀ = 0` on `sl(2, ℝ)`. -/
theorem sl2_g33 (α : ℝ) : sl2LorentzBilin α sl2X3 sl2X3 = 0 := by
  simpa [sl2MetricBaseMatrix] using sl2LorentzBilin_basis α 2 2

private theorem sl2LorentzBilin_isSymm (α : ℝ) : (sl2LorentzBilin α).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  rw [← sl2Basis.sum_repr u, ← sl2Basis.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    sl2LorentzBilin_basis, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsymm : sl2MetricBaseMatrix j i = sl2MetricBaseMatrix i j := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [hsymm]; ring

/-- For `α < 0`, `sl2LorentzBilin α` is a Lorentzian bilinear form on `sl(2, ℝ)`
(Proposition `\ref{sl2}`). -/
theorem isLorentzianBilin_sl2LorentzBilin {α : ℝ} (hα : α < 0) :
    IsLorentzianBilin (sl2LorentzBilin α) := by
  have hα0 : α ≠ 0 := hα.ne
  have hkpos : 0 < -8 / α := div_pos_of_neg_of_neg (by norm_num) hα
  have hkne : -8 / α ≠ 0 := hkpos.ne'
  let e : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := (-1 / 2 : ℝ) • sl2X3
  let eb : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    (2 / (-8 / α)) • sl2X1 + (1 / (-8 / α)) • sl2X3
  let H : Submodule ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := Submodule.span ℝ {sl2X2}
  refine isLorentzianBilin_of_hyperbolic_split (sl2LorentzBilin α) (sl2LorentzBilin_isSymm α)
    e eb H (by simp [e, sl2_g33]) ?_ ?_
    (fun u hu ↦ by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; simp [e, sl2_g32])
    (fun u hu ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; simp [eb, sl2_g12, sl2_g32])
    (fun u hu hne ↦ ?_) (fun v ↦ ?_)
  · simp only [eb, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      sl2_g11, sl2_g13, sl2_g31, sl2_g33]; field_simp; ring
  · simp only [e, eb, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, sl2_g31, sl2_g33]
    field_simp; ring
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hc : c ≠ 0 := fun h0 ↦ hne (by simp [h0])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, sl2_g22]
    nlinarith [sq_pos_of_ne_zero hc]
  · let c := sl2EquivFun v
    have hv : v = c 0 • sl2X1 + c 1 • sl2X2 + c 2 • sl2X3 := (sl2EquivFun.left_inv v).symm
    refine ⟨-2 * c 2 + c 0, (-8 / α) * c 0 / 2, c 1 • sl2X2,
      Submodule.smul_mem H _ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
    conv_lhs => rw [hv]
    simp only [e, eb]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2X1, sl2X2, sl2X3] <;> field_simp <;> ring

private theorem sl2_leviCivita_basis {α : ℝ} (hnd : (sl2LorentzBilin α).Nondegenerate) :
    leviCivita (sl2LorentzBilin α) hnd sl2X1 sl2X1 = (2 : ℝ) • sl2X2 ∧
    leviCivita (sl2LorentzBilin α) hnd sl2X1 sl2X2 = (-2 : ℝ) • sl2X1 ∧
    leviCivita (sl2LorentzBilin α) hnd sl2X1 sl2X3 = (-2 : ℝ) • sl2X2 ∧
    leviCivita (sl2LorentzBilin α) hnd sl2X2 sl2X1 = (-2 : ℝ) • sl2X1 - (2 : ℝ) • sl2X3 ∧
    leviCivita (sl2LorentzBilin α) hnd sl2X2 sl2X2 = 0 ∧
    leviCivita (sl2LorentzBilin α) hnd sl2X2 sl2X3 = (2 : ℝ) • sl2X3 ∧
    leviCivita (sl2LorentzBilin α) hnd sl2X3 sl2X1 = 0 ∧
    leviCivita (sl2LorentzBilin α) hnd sl2X3 sl2X2 = (2 : ℝ) • sl2X1 + (2 : ℝ) • sl2X3 ∧
    leviCivita (sl2LorentzBilin α) hnd sl2X3 sl2X3 = (2 : ℝ) • sl2X2 := by
  have l21 : ⁅sl2X2, sl2X1⁆ = (-2 : ℝ) • sl2X3 := by rw [← lie_skew, lie_sl2X1_sl2X2, neg_smul]
  have l13 : ⁅sl2X1, sl2X3⁆ = (-2 : ℝ) • sl2X2 := by rw [← lie_skew, lie_sl2X3_sl2X1, neg_smul]
  have l23 : ⁅sl2X2, sl2X3⁆ = (-2 : ℝ) • sl2X1 := by rw [← lie_skew, lie_sl2X3_sl2X2, neg_smul]
  have hcheck : ∀ (u v w : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ),
      2 * sl2LorentzBilin α w sl2X1 = sl2LorentzBilin α ⁅u, v⁆ sl2X1 -
        sl2LorentzBilin α ⁅v, sl2X1⁆ u + sl2LorentzBilin α ⁅sl2X1, u⁆ v →
      2 * sl2LorentzBilin α w sl2X2 = sl2LorentzBilin α ⁅u, v⁆ sl2X2 -
        sl2LorentzBilin α ⁅v, sl2X2⁆ u + sl2LorentzBilin α ⁅sl2X2, u⁆ v →
      2 * sl2LorentzBilin α w sl2X3 = sl2LorentzBilin α ⁅u, v⁆ sl2X3 -
        sl2LorentzBilin α ⁅v, sl2X3⁆ u + sl2LorentzBilin α ⁅sl2X3, u⁆ v →
      leviCivita (sl2LorentzBilin α) hnd u v = w := by
    intro u v w hk0 hk1 hk2; symm
    refine (eq_leviCivita_iff (sl2LorentzBilin α) hnd u v w).mpr fun z ↦ ?_
    rw [← sl2Basis.sum_repr z, Fin.sum_univ_three]
    simp only [sl2Basis_zero, sl2Basis_one, sl2Basis_two, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      lie_add, add_lie, lie_smul, smul_lie]
    linarith [congrArg ((sl2Basis.repr z 0) * ·) hk0,
      congrArg ((sl2Basis.repr z 1) * ·) hk1, congrArg ((sl2Basis.repr z 2) * ·) hk2]
  refine ⟨hcheck _ _ _ ?_ ?_ ?_, hcheck _ _ _ ?_ ?_ ?_, hcheck _ _ _ ?_ ?_ ?_,
    hcheck _ _ _ ?_ ?_ ?_, hcheck _ _ _ ?_ ?_ ?_, hcheck _ _ _ ?_ ?_ ?_,
    hcheck _ _ _ ?_ ?_ ?_, hcheck _ _ _ ?_ ?_ ?_, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
    simp only [lie_self, lie_sl2X1_sl2X2, lie_sl2X3_sl2X1, lie_sl2X3_sl2X2, l21, l13, l23,
      map_zero, map_add, map_sub, map_smul, LinearMap.zero_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      sl2_g11, sl2_g12, sl2_g13, sl2_g21, sl2_g22, sl2_g23, sl2_g31, sl2_g32, sl2_g33] <;> ring

private theorem sl2_ricciBilin_basis {α : ℝ} (hnd : (sl2LorentzBilin α).Nondegenerate) :
    ricciBilin (sl2LorentzBilin α) hnd sl2X1 sl2X1 = 8 ∧
    ricciBilin (sl2LorentzBilin α) hnd sl2X1 sl2X2 = 0 ∧
    ricciBilin (sl2LorentzBilin α) hnd sl2X1 sl2X3 = 0 ∧
    ricciBilin (sl2LorentzBilin α) hnd sl2X2 sl2X2 = -8 ∧
    ricciBilin (sl2LorentzBilin α) hnd sl2X2 sl2X3 = 0 ∧
    ricciBilin (sl2LorentzBilin α) hnd sl2X3 sl2X3 = -8 := by
  obtain ⟨L11, L12, L13, L21, L22, L23, L31, L32, L33⟩ := sl2_leviCivita_basis hnd
  have l21 : ⁅sl2X2, sl2X1⁆ = (-2 : ℝ) • sl2X3 := by rw [← lie_skew, lie_sl2X1_sl2X2, neg_smul]
  have l13 : ⁅sl2X1, sl2X3⁆ = (-2 : ℝ) • sl2X2 := by rw [← lie_skew, lie_sl2X3_sl2X1, neg_smul]
  have l23 : ⁅sl2X2, sl2X3⁆ = (-2 : ℝ) • sl2X1 := by rw [← lie_skew, lie_sl2X3_sl2X2, neg_smul]
  have htr : ∀ u v, ricciBilin (sl2LorentzBilin α) hnd u v =
      sl2EquivFun (curvOp (sl2LorentzBilin α) hnd u sl2X1 v) 0 +
      sl2EquivFun (curvOp (sl2LorentzBilin α) hnd u sl2X2 v) 1 +
      sl2EquivFun (curvOp (sl2LorentzBilin α) hnd u sl2X3 v) 2 := by
    intro u v
    rw [ricciBilin_def, LinearMap.trace_eq_matrix_trace ℝ sl2Basis, Matrix.trace,
      Fin.sum_univ_three]
    have e0 := sl2Basis_zero; have e1 := sl2Basis_one; have e2 := sl2Basis_two
    simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.flip_apply]
    rw [e0, e1, e2]; simp [sl2Basis]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [htr] <;>
    simp [curvOp_apply, lie_sl2X1_sl2X2, lie_sl2X3_sl2X1, lie_sl2X3_sl2X2, l21, l13, l23,
      L11, L12, L13, L21, L22, L23, L31, L32, L33, sl2EquivFun] <;> norm_num

/-- Action of `ricciOp (sl2LorentzBilin α)` on `(X₁, X₂, X₃)` for `α < 0`. -/
theorem ricciOp_sl2LorentzBilin_basis {α : ℝ} (hα : α < 0) :
    let hnd := (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate
    ricciOp (sl2LorentzBilin α) hnd sl2X1 = α • sl2X3 ∧
    ricciOp (sl2LorentzBilin α) hnd sl2X2 = α • sl2X2 ∧
    ricciOp (sl2LorentzBilin α) hnd sl2X3 = (-α) • sl2X1 - α • sl2X3 := by
  intro hnd; have hα0 : α ≠ 0 := hα.ne
  obtain ⟨r11, r12, r13, r22, r23, r33⟩ := sl2_ricciBilin_basis hnd
  have hsym := ricciBilin_comm (sl2LorentzBilin_isSymm α) hnd
  have r21 := (hsym sl2X2 sl2X1).trans r12; have r31 := (hsym sl2X3 sl2X1).trans r13
  have r32 := (hsym sl2X3 sl2X2).trans r23
  have heq : ∀ u w,
      sl2LorentzBilin α w sl2X1 = ricciBilin (sl2LorentzBilin α) hnd u sl2X1 →
      sl2LorentzBilin α w sl2X2 = ricciBilin (sl2LorentzBilin α) hnd u sl2X2 →
      sl2LorentzBilin α w sl2X3 = ricciBilin (sl2LorentzBilin α) hnd u sl2X3 →
      ricciOp (sl2LorentzBilin α) hnd u = w := by
    intro u w hk0 hk1 hk2; refine sub_eq_zero.mp (hnd.1 _ fun z ↦ ?_)
    rw [← sl2Basis.sum_repr z, Fin.sum_univ_three]
    simp only [sl2Basis_zero, sl2Basis_one, sl2Basis_two, map_sub, LinearMap.sub_apply,
      map_add, map_smul, smul_eq_mul, apply_ricciOp, hk0, hk1, hk2]; ring
  refine ⟨heq sl2X1 _ ?_ ?_ ?_, heq sl2X2 _ ?_ ?_ ?_, heq sl2X3 _ ?_ ?_ ?_⟩ <;>
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      sl2_g11, sl2_g12, sl2_g13, sl2_g21, sl2_g22, sl2_g23, sl2_g31, sl2_g32, sl2_g33,
      r11, r12, r13, r21, r22, r23, r31, r32, r33] <;> field_simp <;> ring

/-- Matrix of `ricciOp (sl2LorentzBilin α)` in `(X₁, X₂, X₃)` (Proposition `\ref{sl2}`). -/
theorem toMatrix_ricciOp_sl2LorentzBilin {α : ℝ} (hα : α < 0) :
    LinearMap.toMatrix sl2Basis sl2Basis
      (ricciOp (sl2LorentzBilin α) (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate) =
      Matrix.of ![![0, 0, -α], ![0, α, 0], ![α, 0, -α]] := by
  obtain ⟨hR1, hR2, hR3⟩ := ricciOp_sl2LorentzBilin_basis hα
  ext i j; rw [LinearMap.toMatrix_apply]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, sl2Basis_zero, hR1]
    fin_cases i <;> simp [sl2Basis, sl2EquivFun, sl2X3]
  · simp only [Fin.mk_one, Fin.isValue, sl2Basis_one, hR2]
    fin_cases i <;> simp [sl2Basis, sl2EquivFun, sl2X2]
  · simp only [Fin.reduceFinMk, Fin.isValue, sl2Basis_two, hR3]
    fin_cases i <;> simp [sl2Basis, sl2EquivFun, sl2X1, sl2X3]

/-- Proposition `\ref{sl2}` (harmonic curvature): for `α < 0`, `(sl(2, ℝ), sl2LorentzBilin α)`
has harmonic curvature. -/
theorem hasHarmonicCurvature_sl2LorentzBilin {α : ℝ} (hα : α < 0) :
    HasHarmonicCurvature (sl2LorentzBilin α)
      (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate := by
  have hnd := (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate
  obtain ⟨hR1, hR2, hR3⟩ := ricciOp_sl2LorentzBilin_basis hα
  rw [hasHarmonicCurvature_iff_codazziBracketEq (sl2LorentzBilin_isSymm α) hnd]
  have hsp : Submodule.span ℝ {sl2X1, sl2X2, sl2X3} = ⊤ := by
    have hset : ({sl2X1, sl2X2, sl2X3} : Set (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) =
        Set.range sl2Basis := by
      ext z; constructor
      · rintro (rfl | rfl | rfl)
        exacts [⟨0, sl2Basis_zero⟩, ⟨1, sl2Basis_one⟩, ⟨2, sl2Basis_two⟩]
      · rintro ⟨k, rfl⟩; fin_cases k <;> simp [sl2Basis_zero, sl2Basis_one, sl2Basis_two]
    rw [hset]; exact sl2Basis.span_eq
  rw [forall_codazziBracketEq_iff_mem_set hsp]
  have l21 : ⁅sl2X2, sl2X1⁆ = (-2 : ℝ) • sl2X3 := by rw [← lie_skew, lie_sl2X1_sl2X2, neg_smul]
  have l13 : ⁅sl2X1, sl2X3⁆ = (-2 : ℝ) • sl2X2 := by rw [← lie_skew, lie_sl2X3_sl2X1, neg_smul]
  have l23 : ⁅sl2X2, sl2X3⁆ = (-2 : ℝ) • sl2X1 := by rw [← lie_skew, lie_sl2X3_sl2X2, neg_smul]
  rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) w (rfl | rfl | rfl) <;>
    rw [codazziBracketEq_def] <;>
    simp only [hR1, hR2, hR3, lie_self, lie_sub, sub_lie, smul_lie, lie_smul,
      lie_sl2X1_sl2X2, lie_sl2X3_sl2X1, lie_sl2X3_sl2X2, l21, l13, l23,
      map_zero, map_sub, map_smul, LinearMap.zero_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul,
      sl2_g11, sl2_g12, sl2_g13, sl2_g21, sl2_g22, sl2_g23, sl2_g31, sl2_g32, sl2_g33] <;> ring

/-- Proposition `\ref{sl2}` (non-parallelism): for `α < 0`, `(sl(2, ℝ), sl2LorentzBilin α)` is
not Ricci-parallel. -/
theorem not_isRicciParallel_sl2LorentzBilin {α : ℝ} (hα : α < 0) :
    ¬ IsRicciParallel (sl2LorentzBilin α)
      (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate := by
  intro hp
  have hnd := (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate
  obtain ⟨L11, -, L13, -⟩ := sl2_leviCivita_basis hnd
  obtain ⟨hR1, hR2, -⟩ := ricciOp_sl2LorentzBilin_basis hα
  have heq := hp sl2X1 sl2X1
  rw [hR1, map_smul, L13, L11, map_smul, hR2] at heq
  have hval := congrArg (fun x : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ↦ x.1 0 1) heq
  simp [sl2X2] at hval; linarith

/-- Explicit `{n-2, z\bar{z}}` Witt-basis data for `ricciOp (sl2LorentzBilin α)` (`α < 0`) with
unique real eigenvalue `α`. -/
theorem exists_zzNormalForm_ricciOp_sl2LorentzBilin {α : ℝ} (hα : α < 0) :
    let hnd := (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate
    ∃ (u : Fin (Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) - 2) →
          LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
      (e eb : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) (a b : ℝ),
      b ≠ 0 ∧ LinearIndependent ℝ (Sum.elim u ![e, eb]) ∧
      Submodule.span ℝ (Set.range (Sum.elim u ![e, eb])) = ⊤ ∧
      (∀ i j, sl2LorentzBilin α (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ i, sl2LorentzBilin α (u i) e = 0 ∧ sl2LorentzBilin α (u i) eb = 0) ∧
      sl2LorentzBilin α e e = 0 ∧ sl2LorentzBilin α eb eb = 0 ∧ sl2LorentzBilin α e eb = 1 ∧
      (∀ i, ricciOp (sl2LorentzBilin α) hnd (u i) = α • u i) ∧
      ricciOp (sl2LorentzBilin α) hnd e = a • e - b • eb ∧
      ricciOp (sl2LorentzBilin α) hnd eb = b • e + a • eb := by
  intro hnd
  have hα0 : α ≠ 0 := hα.ne
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3.ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hkpos : 0 < -8 / α := div_pos_of_neg_of_neg (by norm_num) hα
  have hk_sq : Real.sqrt (-8 / α) ^ 2 = -8 / α := Real.sq_sqrt hkpos.le
  have hspos : 0 < -Real.sqrt 3 * α := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hs3) hα
  let s : ℝ := Real.sqrt (-Real.sqrt 3 * α)
  have hs_sq : s ^ 2 = -Real.sqrt 3 * α := Real.sq_sqrt hspos.le
  let u₀ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := (1 / Real.sqrt (-8 / α)) • sl2X2
  let u : Fin (Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) - 2) →
      LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := fun _ ↦ u₀
  let e : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := (s / 4) • sl2X3
  let eb : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    (-s / (2 * Real.sqrt 3)) • sl2X1 + (-s / (4 * Real.sqrt 3)) • sl2X3
  obtain ⟨hR1, hR2, hR3⟩ := ricciOp_sl2LorentzBilin_basis hα
  have huu : sl2LorentzBilin α u₀ u₀ = 1 := by
    simp only [u₀, map_smul, LinearMap.smul_apply, smul_eq_mul, sl2_g22]
    calc (1 / Real.sqrt (-8 / α)) * ((1 / Real.sqrt (-8 / α)) * (-8 / α))
        = (-8 / α) / Real.sqrt (-8 / α) ^ 2 := by ring
      _ = (-8 / α) / (-8 / α) := by rw [hk_sq]
      _ = 1 := div_self hkpos.ne'
  have hue : sl2LorentzBilin α u₀ e = 0 := by simp [u₀, e, sl2_g23]
  have hueb : sl2LorentzBilin α u₀ eb = 0 := by simp [u₀, eb, sl2_g21, sl2_g23]
  have hee : sl2LorentzBilin α e e = 0 := by simp [e, sl2_g33]
  have heb : sl2LorentzBilin α eb eb = 0 := by
    simp only [eb, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      sl2_g11, sl2_g13, sl2_g31, sl2_g33]; field_simp; ring
  have heeb : sl2LorentzBilin α e eb = 1 := by
    simp only [e, eb, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, sl2_g31, sl2_g33]
    calc -s / (2 * Real.sqrt 3) * (s / 4 * (8 / α)) + -s / (4 * Real.sqrt 3) * (s / 4 * 0)
        = -(s ^ 2) / (Real.sqrt 3 * α) := by field_simp; ring
      _ = -(-Real.sqrt 3 * α) / (Real.sqrt 3 * α) := by rw [hs_sq]
      _ = 1 := by field_simp
  have h1eq : ∀ i j : Fin (Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) - 2),
      i = j := fun i j ↦ Fin.ext (by
    have hfr := finrank_sl2
    have hi : i.val < Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) - 2 := i.isLt
    have hj : j.val < Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) - 2 := j.isLt
    omega)
  have hli : LinearIndependent ℝ (Sum.elim u ![e, eb]) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    let i₀ : Fin (Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) - 2) :=
      ⟨0, by rw [finrank_sl2]; norm_num⟩
    have huniv : (Finset.univ :
        Finset (Fin (Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) - 2))) = {i₀} := by
      ext i; simp [h1eq i i₀]
    rw [Fintype.sum_sum_type, huniv, Finset.sum_singleton, Fin.sum_univ_two] at hc
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, u] at hc
    have hebe : sl2LorentzBilin α eb e = 1 := (sl2LorentzBilin_isSymm α).eq eb e |>.trans heeb
    have heu : sl2LorentzBilin α e u₀ = 0 := (sl2LorentzBilin_isSymm α).eq e u₀ |>.trans hue
    have hebu : sl2LorentzBilin α eb u₀ = 0 := (sl2LorentzBilin_isSymm α).eq eb u₀ |>.trans hueb
    have hc0 : c (Sum.inl i₀) = 0 := by
      simpa [heu, hebu, huu] using congrArg (fun z ↦ sl2LorentzBilin α z u₀) hc
    have hc1 : c (Sum.inr 0) = 0 := by
      simpa [hueb, heb, heeb] using congrArg (fun z ↦ sl2LorentzBilin α z eb) hc
    have hc2 : c (Sum.inr 1) = 0 := by
      simpa [hue, hee, hebe] using congrArg (fun z ↦ sl2LorentzBilin α z e) hc
    rintro (i | j)
    · rw [h1eq i i₀]; exact hc0
    · fin_cases j <;> assumption
  have hsp : Submodule.span ℝ (Set.range (Sum.elim u ![e, eb])) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank hli (by simp [finrank_sl2])
  refine ⟨u, e, eb, -α / 2, -(Real.sqrt 3 / 2) * α, by nlinarith, hli, hsp,
    fun i j ↦ by rw [h1eq i j]; simp [u, huu], fun _ ↦ ⟨hue, hueb⟩, hee, heb, heeb,
    fun _ ↦ by dsimp only [u, u₀]; rw [map_smul, hR2, smul_comm], ?_, ?_⟩
  · simp only [e, eb, map_smul, hR3]
    ext p q; fin_cases p <;> fin_cases q <;> simp [sl2X1, sl2X3] <;> field_simp <;> ring
  · simp only [e, eb, map_add, map_smul, hR1, hR3]
    ext p q; fin_cases p <;> fin_cases q <;> simp [sl2X1, sl2X3]
    · field_simp; rw [hs3_sq]; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; rw [hs3_sq]; ring

/-- For `α < 0`, `ricciOp (sl2LorentzBilin α)` has `{n-2, z\bar{z}}` normal form on `sl(2, ℝ)`. -/
theorem isZZNormalForm_ricciOp_sl2LorentzBilin {α : ℝ} (hα : α < 0) :
    IsZZNormalForm (sl2LorentzBilin α)
      (ricciOp (sl2LorentzBilin α) (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate) := by
  obtain ⟨u, e, eb, a, b, hb, hli, hsp, huu, hue, hee, heb, heeb, hfu, hfe, hfeb⟩ :=
    exists_zzNormalForm_ricciOp_sl2LorentzBilin hα
  exact ⟨by rw [finrank_sl2]; norm_num, u, e, eb, fun _ ↦ α, a, b,
    hb, hli, hsp, huu, hue, hee, heb, heeb, hfu, hfe, hfeb⟩

end SL2Algebra

/-! ### 2. Smooth Left-Invariant Lorentzian Metric on `SL(2, ℝ)` vs. Conjecture `\ref{conj}` -/

section SL2LieGroup

open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private def sl2ToGLSmoothHom :
    ContMDiffMonoidMorphism
      𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞
      (Matrix.SpecialLinearGroup (Fin 2) ℝ) (GL (Fin 2) ℝ) :=
  { Matrix.SpecialLinearGroup.toGL with
    contMDiff_toFun := Matrix.SpecialLinearGroup.contMDiff_toGL }

private theorem sl2ToGL_lieMap_mem_sl
    (D : LeftInvariantDerivation 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      (Matrix.SpecialLinearGroup (Fin 2) ℝ)) :
    TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)
      (lieMap sl2ToGLSmoothHom D) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := by
  let A := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)
    (lieMap sl2ToGLSmoothHom D)
  rw [← TauCeti.Lie.forall_lieExp_mem_range_toGL_iff_mem_sl]
  intro t
  have hsymm : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)).symm
      (t • A) = lieMap sl2ToGLSmoothHom (t • D) := by
    rw [map_smul, LieEquiv.symm_apply_apply, map_smul]
  rw [hsymm, ← map_lieExp]
  exact ⟨lieExp (t • D), rfl⟩

private theorem sl2ToGL_mfderiv_injective :
    Function.Injective (mfderiv 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) sl2ToGLSmoothHom 1) := by
  have hemb := (Matrix.SpecialLinearGroup.isSmoothEmbedding_subtypeVal
    (n := Fin 2) (𝕜 := ℝ)).1.mfderiv_injective (by simp) 1
  have hcomp : (fun A : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) =
      (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) ∘
        (sl2ToGLSmoothHom : Matrix.SpecialLinearGroup (Fin 2) ℝ → GL (Fin 2) ℝ) := by
    ext A i j; rfl
  have hmf := mfderiv_comp (I := 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ))
    (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (I'' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
    (g := (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ))
    (f := (sl2ToGLSmoothHom : Matrix.SpecialLinearGroup (Fin 2) ℝ → GL (Fin 2) ℝ))
    (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Units.contMDiff_val.mdifferentiable (n := ∞) (by simp)).mdifferentiableAt
    (sl2ToGLSmoothHom.contMDiff_toFun.mdifferentiable (n := ∞) (by simp)).mdifferentiableAt
  intro u v huv
  apply hemb
  change (mfderiv 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      ((Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) ∘
        (sl2ToGLSmoothHom : Matrix.SpecialLinearGroup (Fin 2) ℝ → GL (Fin 2) ℝ)) 1) u =
    (mfderiv 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      ((Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) ∘
        (sl2ToGLSmoothHom : Matrix.SpecialLinearGroup (Fin 2) ℝ → GL (Fin 2) ℝ)) 1) v
  rw [hmf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv]

/-- Canonical Lie algebra isomorphism between the smooth tangent Lie algebra `GroupLieAlgebra` of
`Matrix.SpecialLinearGroup (Fin 2) ℝ` (`SL(2, ℝ)`) and `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
def sl2GroupLieAlgebraEquiv :
    GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      (Matrix.SpecialLinearGroup (Fin 2) ℝ) ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := by
  let I_SL := 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
  let SL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ
  let e₀ : GroupLieAlgebra I_SL SL2 ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I_SL SL2 :=
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I_SL) (G := SL2)
      (ContMDiffMul.isInteriorPoint (I := I_SL) (n := ∞) (by simp) 1)).symm
  let f : GroupLieAlgebra I_SL SL2 →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℝ :=
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)).toLieHom.comp
      ((lieMap sl2ToGLSmoothHom).comp e₀.toLieHom)
  let f_sl : GroupLieAlgebra I_SL SL2 →ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    { f.toLinearMap.codRestrict (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ).toSubmodule
        fun v ↦ sl2ToGL_lieMap_mem_sl (e₀ v) with
      map_lie' := fun {u v} ↦ Subtype.ext (f.map_lie u v) }
  have hinj : Function.Injective f_sl := fun u v huv ↦
    e₀.injective (sl2ToGLSmoothHom.lieMap_injective_of_mfderiv_injective
      sl2ToGL_mfderiv_injective
      ((TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)).injective
        (congrArg Subtype.val huv)))
  have hdim : Module.finrank ℝ (GroupLieAlgebra I_SL SL2) =
      Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := by
    rw [finrank_sl2]
    exact (groupLieAlgebraEquivModelVectorSpace (I := I_SL) (G := SL2)).finrank_eq.trans (by simp)
  exact LieEquiv.ofBijective f_sl
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Continuous bilinear form on `T₁(SL(2, ℝ))` pulling back `sl2LorentzBilin α` along
`sl2GroupLieAlgebraEquiv`. -/
def sl2GroupTangentBilinCLM (α : ℝ) :
    TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) →L[ℝ]
    TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((sl2LorentzBilin α).compl₁₂ sl2GroupLieAlgebraEquiv.toLinearMap
      sl2GroupLieAlgebraEquiv.toLinearMap)).toContinuousLinearMap

@[simp] theorem sl2GroupTangentBilinCLM_apply (α : ℝ)
    (u v : TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ)) :
    sl2GroupTangentBilinCLM α u v =
      sl2LorentzBilin α (sl2GroupLieAlgebraEquiv u) (sl2GroupLieAlgebraEquiv v) := by
  rfl

private theorem isMetricLieEquiv_sl2GroupLieAlgebraEquiv (α : ℝ) :
    IsMetricLieEquiv (sl2GroupTangentBilinCLM α).toBilinForm (sl2LorentzBilin α)
      sl2GroupLieAlgebraEquiv := by
  rw [isMetricLieEquiv_iff]; intro u v; rfl

/-- For `α < 0`, `sl2GroupTangentBilinCLM α` is Lorentzian on `T₁(SL(2, ℝ))`. -/
theorem isLorentzianBilin_sl2GroupTangentBilinCLM {α : ℝ} (hα : α < 0) :
    IsLorentzianBilin (sl2GroupTangentBilinCLM α).toBilinForm :=
  (isMetricLieEquiv_sl2GroupLieAlgebraEquiv α).isLorentzianBilin_iff.mpr
    (isLorentzianBilin_sl2LorentzBilin hα)

/-- Smooth left-invariant Lorentzian metric on `Matrix.SpecialLinearGroup (Fin 2) ℝ` (`SL(2, ℝ)`)
associated with `sl2LorentzBilin α` (`α < 0`). -/
def sl2LeftInvariantLorentzianMetric {α : ℝ} (hα : α < 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ))
      (M := Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  leftInvariantLorentzianMetric (sl2GroupTangentBilinCLM α)
    (isLorentzianBilin_sl2GroupTangentBilinCLM hα)

/-- **Smooth `SL(2, ℝ)` Lorentzian Counterexample to the Lorentzian Analogue of Conjecture
`\ref{conj}`**: whereas `Manifold.HomogeneousHarmonicCurvatureConjecture` posits that every smooth
homogeneous Riemannian manifold with harmonic curvature has parallel Ricci tensor, on the smooth
3-dimensional Lie group `Matrix.SpecialLinearGroup (Fin 2) ℝ` (`SL(2, ℝ)`), for every `α < 0`,
`sl2LeftInvariantLorentzianMetric hα` is left-translation invariant, is a smooth Lorentzian metric
of spatial dimension `2` (`TauCeti.Manifold.IsLorentzianMetric 2`), has harmonic curvature
(`IsManifoldHarmonicCurvature`), and is **not** Ricci-parallel (`¬ IsManifoldRicciParallel`). -/
theorem sl2LeftInvariantLorentzianMetric_harmonic_not_ricciParallel {α : ℝ} (hα : α < 0) :
    let g := sl2LeftInvariantLorentzianMetric hα
    have : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    (∀ (x : Matrix.SpecialLinearGroup (Fin 2) ℝ)
        (u v : TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
          (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ)),
      g x (mulInvariantVectorField u x) (mulInvariantVectorField v x) =
        sl2GroupTangentBilinCLM α u v) ∧
    TauCeti.Manifold.IsLorentzianMetric 2 g ∧
    IsManifoldHarmonicCurvature g.leviCivitaConnection ∧
    ¬ IsManifoldRicciParallel g.leviCivitaConnection := by
  intro g hcov
  have hb := isLorentzianBilin_sl2GroupTangentBilinCLM hα
  have hnd2 := (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate
  have hφ := isMetricLieEquiv_sl2GroupLieAlgebraEquiv α
  refine ⟨fun x u v ↦ leftInvariantLorentzianMetric_mulInvariantVectorField
      (sl2GroupTangentBilinCLM α) hb x u v,
    isLorentzianMetric_leftInvariantLorentzianMetric_of_finrank
      (sl2GroupTangentBilinCLM α) hb (by simp),
    (hasHarmonicCurvature_leftInvariant_iff (sl2GroupTangentBilinCLM α) hb).mpr
      ((hφ.hasHarmonicCurvature_iff hb.nondegenerate hnd2).mpr
        (hasHarmonicCurvature_sl2LorentzBilin hα)),
    fun hp ↦ not_isRicciParallel_sl2LorentzBilin hα
      ((hφ.isRicciParallel_iff hb.nondegenerate hnd2).mp
        ((isRicciParallel_leftInvariant_iff (sl2GroupTangentBilinCLM α) hb).mp hp))⟩

/-- Explicit contrast between the Riemannian `Manifold.HomogeneousHarmonicCurvatureConjecture`
(Conjecture `\ref{conj}`) and left-invariant Lorentzian metrics on `SL(2, ℝ)`. -/
theorem not_forall_lorentzianLieGroup_harmonic_imp_ricciParallel :
    (Manifold.HomogeneousHarmonicCurvatureConjecture.{0} →
      Manifold.HomogeneousHarmonicCurvatureConjectureFor (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ∧
    ¬ (∀ (g : TauCeti.Manifold.ContMDiffNondegenerateMetric
          (I := 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ))
          (M := Matrix.SpecialLinearGroup (Fin 2) ℝ)),
        have : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
          g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
        (∃ b : TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
              (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) →L[ℝ]
            TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
              (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) →L[ℝ] ℝ,
          ∀ x u v, g x (mulInvariantVectorField u x) (mulInvariantVectorField v x) = b u v) →
        TauCeti.Manifold.IsLorentzianMetric 2 g →
        IsManifoldHarmonicCurvature g.leviCivitaConnection →
        IsManifoldRicciParallel g.leviCivitaConnection) := by
  refine ⟨fun hconj ↦ hconj.conjectureFor 3 (EuclideanSpace ℝ (Fin 3)), fun hall ↦ ?_⟩
  have hneg1 : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨hL, hlor, hharm, hnpar⟩ :=
    sl2LeftInvariantLorentzianMetric_harmonic_not_ricciParallel hneg1
  exact hnpar (hall (sl2LeftInvariantLorentzianMetric hneg1)
    ⟨sl2GroupTangentBilinCLM (-1), hL⟩ hlor hharm)

end SL2LieGroup

/-! ### 3. Two-Dimensional Euclidean `(-1)`-Einstein Affine Lie Algebra `aff(2, ℝ)` -/

section Aff2Algebra

/-- Carrier of the 2-dimensional real affine Lie algebra `aff(2, ℝ)` (`[e₀, e₁] = e₁`). -/
@[ext]
structure Aff2 where
  /-- Underlying coordinate vector in `Fin 2 → ℝ`. -/
  val : Fin 2 → ℝ

instance : AddCommGroup Aff2 where
  zero := ⟨0⟩
  add u v := ⟨u.val + v.val⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul z u := ⟨z • u.val⟩
  add_assoc _ _ _ := Aff2.ext (add_assoc _ _ _)
  zero_add _ := Aff2.ext (zero_add _)
  add_zero _ := Aff2.ext (add_zero _)
  neg_add_cancel _ := Aff2.ext (neg_add_cancel _)
  add_comm _ _ := Aff2.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Aff2.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Aff2.ext (zero_smul _ _)
  nsmul_succ n u := Aff2.ext (succ_nsmul u.val n)
  zsmul_zero' _ := Aff2.ext (zero_smul _ _)
  zsmul_succ' n u := Aff2.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := Aff2.ext (SubNegMonoid.zsmul_neg' n u.val)

instance : Module ℝ Aff2 where
  smul r u := ⟨r • u.val⟩
  one_smul _ := Aff2.ext (one_smul _ _)
  mul_smul _ _ _ := Aff2.ext (mul_smul _ _ _)
  smul_zero _ := Aff2.ext (smul_zero _)
  smul_add _ _ _ := Aff2.ext (smul_add _ _ _)
  add_smul _ _ _ := Aff2.ext (add_smul _ _ _)
  zero_smul _ := Aff2.ext (zero_smul _ _)

@[simp] theorem Aff2.val_zero : (0 : Aff2).val = 0 := by rfl
@[simp] theorem Aff2.val_add (u v : Aff2) : (u + v).val = u.val + v.val := by rfl
@[simp] theorem Aff2.val_neg (u : Aff2) : (-u).val = -u.val := by rfl
@[simp] theorem Aff2.val_sub (u v : Aff2) : (u - v).val = u.val - v.val := by rfl
@[simp] theorem Aff2.val_smul (r : ℝ) (u : Aff2) : (r • u).val = r • u.val := by rfl

/-- Linear equivalence between `Aff2` and `Fin 2 → ℝ`. -/
def aff2LinearEquiv : Aff2 ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := Aff2.val
  invFun := Aff2.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ Aff2 := Module.Finite.equiv aff2LinearEquiv.symm

instance : LieRing Aff2 where
  bracket u v := ⟨![0, u.val 0 * v.val 1 - u.val 1 * v.val 0]⟩
  add_lie u v w := by ext i; fin_cases i <;> simp; ring
  lie_add u v w := by ext i; fin_cases i <;> simp; ring
  lie_self u := by ext i; fin_cases i <;> simp; ring
  leibniz_lie u v w := by ext i; fin_cases i <;> simp; ring

@[simp] theorem Aff2.val_lie_zero (u v : Aff2) : ⁅u, v⁆.val 0 = 0 := by rfl
@[simp] theorem Aff2.val_lie_one (u v : Aff2) :
    ⁅u, v⁆.val 1 = u.val 0 * v.val 1 - u.val 1 * v.val 0 := by rfl

instance : LieAlgebra ℝ Aff2 where
  lie_smul r u v := by ext i; fin_cases i <;> simp; ring

/-- First canonical generator `e₀ = (1, 0)` of `Aff2`. -/
def aff2E0 : Aff2 := ⟨![1, 0]⟩

/-- Second canonical generator `e₁ = (0, 1)` of `Aff2`, satisfying `⁅aff2E0, aff2E1⁆ = aff2E1`. -/
def aff2E1 : Aff2 := ⟨![0, 1]⟩

@[simp] theorem aff2E0_val : aff2E0.val = ![1, 0] := by rfl
@[simp] theorem aff2E1_val : aff2E1.val = ![0, 1] := by rfl

/-- Defining commutator relation `[e₀, e₁] = e₁` in `Aff2`. -/
theorem aff2_lie_e0_e1 : ⁅aff2E0, aff2E1⁆ = aff2E1 := by
  ext i; fin_cases i <;> simp

/-- Standard basis `(e₀, e₁)` of `Aff2`. -/
def aff2Basis : Module.Basis (Fin 2) ℝ Aff2 :=
  (Pi.basisFun ℝ (Fin 2)).map aff2LinearEquiv.symm

@[simp] theorem aff2Basis_zero : aff2Basis 0 = aff2E0 := by
  ext i; fin_cases i <;> simp [aff2Basis, aff2LinearEquiv, aff2E0]
@[simp] theorem aff2Basis_one : aff2Basis 1 = aff2E1 := by
  ext i; fin_cases i <;> simp [aff2Basis, aff2LinearEquiv, aff2E1]

/-- Dimension of `Aff2` over `ℝ` is `2`. -/
theorem finrank_aff2 : Module.finrank ℝ Aff2 = 2 := by
  rw [aff2LinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Standard Euclidean dot-product bilinear form on `Aff2`, for which `Ric = -id`. -/
def aff2Bilin : LinearMap.BilinForm ℝ Aff2 :=
  LinearMap.mk₂ ℝ (fun u v ↦ u.val 0 * v.val 0 + u.val 1 * v.val 1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp] theorem aff2Bilin_apply (u v : Aff2) :
    aff2Bilin u v = u.val 0 * v.val 0 + u.val 1 * v.val 1 := by rfl

/-- `aff2Bilin` is a Euclidean bilinear form on `Aff2`. -/
theorem isEuclideanBilin_aff2Bilin : IsEuclideanBilin aff2Bilin := by
  rw [isEuclideanBilin_iff]
  refine ⟨⟨fun u v ↦ by simp only [aff2Bilin_apply]; ring⟩, fun u hu ↦ ?_⟩
  rw [aff2Bilin_apply]
  by_cases h0 : u.val 0 = 0
  · have h1 : u.val 1 ≠ 0 := fun h1 ↦ hu (by ext i; fin_cases i <;> assumption)
    nlinarith [sq_pos_of_ne_zero h1]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.val 1)]

/-- `(Aff2, aff2Bilin)` is a 2-dimensional Euclidean `(-1)`-Einstein Lie algebra. -/
theorem isEinsteinLieAlgebra_aff2Bilin :
    IsEinsteinLieAlgebra aff2Bilin isEuclideanBilin_aff2Bilin.nondegenerate (-1) := by
  have hnd := isEuclideanBilin_aff2Bilin.nondegenerate
  have h10 : ⁅aff2E1, aff2E0⁆ = -aff2E1 := by rw [← lie_skew, aff2_lie_e0_e1]
  have hLC : leviCivita aff2Bilin hnd aff2E0 aff2E0 = 0 ∧
      leviCivita aff2Bilin hnd aff2E0 aff2E1 = 0 ∧
      leviCivita aff2Bilin hnd aff2E1 aff2E0 = -aff2E1 ∧
      leviCivita aff2Bilin hnd aff2E1 aff2E1 = aff2E0 := by
    have hchk : ∀ u v w : Aff2,
        2 * aff2Bilin w aff2E0 = aff2Bilin ⁅u, v⁆ aff2E0 - aff2Bilin ⁅v, aff2E0⁆ u +
          aff2Bilin ⁅aff2E0, u⁆ v →
        2 * aff2Bilin w aff2E1 = aff2Bilin ⁅u, v⁆ aff2E1 - aff2Bilin ⁅v, aff2E1⁆ u +
          aff2Bilin ⁅aff2E1, u⁆ v →
        leviCivita aff2Bilin hnd u v = w := by
      intro u v w hk0 hk1; symm
      refine (eq_leviCivita_iff aff2Bilin hnd u v w).mpr fun z ↦ ?_
      have hz : z = z.val 0 • aff2E0 + z.val 1 • aff2E1 := by ext i; fin_cases i <;> simp
      conv_lhs => rw [hz]
      conv_rhs => rw [hz]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        lie_add, add_lie, lie_smul, smul_lie]
      linarith [congrArg (z.val 0 * ·) hk0, congrArg (z.val 1 * ·) hk1]
    refine ⟨hchk _ _ _ ?_ ?_, hchk _ _ _ ?_ ?_, hchk _ _ _ ?_ ?_, hchk _ _ _ ?_ ?_⟩ <;>
      { simp only [lie_self, aff2_lie_e0_e1, h10, map_zero, map_neg, LinearMap.zero_apply,
          LinearMap.neg_apply, aff2Bilin_apply, aff2E0_val, aff2E1_val, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring }
  obtain ⟨L00, L01, L10, L11⟩ := hLC
  have htr : ∀ u v : Aff2, ricciBilin aff2Bilin hnd u v =
      (curvOp aff2Bilin hnd u aff2E0 v).val 0 + (curvOp aff2Bilin hnd u aff2E1 v).val 1 := by
    intro u v
    rw [ricciBilin_def, LinearMap.trace_eq_matrix_trace ℝ aff2Basis, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.flip_apply,
      aff2Basis_zero, aff2Basis_one]
    rfl
  rw [isEinsteinLieAlgebra_iff_ricciBilin_self isEuclideanBilin_aff2Bilin.symm hnd]
  intro u
  have hu : u = u.val 0 • aff2E0 + u.val 1 • aff2E1 := by ext i; fin_cases i <;> simp
  have r00 : ricciBilin aff2Bilin hnd aff2E0 aff2E0 = -1 := by
    rw [htr]; simp [curvOp_apply, L00, L01, L10, aff2_lie_e0_e1]
  have r01 : ricciBilin aff2Bilin hnd aff2E0 aff2E1 = 0 := by
    rw [htr]; simp [curvOp_apply, L00, L01, L11, aff2_lie_e0_e1]
  have r10 : ricciBilin aff2Bilin hnd aff2E1 aff2E0 = 0 :=
    (ricciBilin_comm isEuclideanBilin_aff2Bilin.symm hnd _ _).trans r01
  have r11 : ricciBilin aff2Bilin hnd aff2E1 aff2E1 = -1 := by
    rw [htr]; simp [curvOp_apply, L00, L01, L11, h10]
  conv_lhs => rw [hu]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    r00, r01, r10, r11, aff2Bilin_apply]
  ring

end Aff2Algebra

end Papers.arxiv_2402_16381
