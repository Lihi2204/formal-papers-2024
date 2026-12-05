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
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Example (Item 1, 5D): Harmonic Curvature of Type `{5, a3, α}`

Formalizes Example item 1 (`main.tex:1861-1886`) of Aberaouze–Boucetta (`arXiv:2402.16381v1`):
1. The 2-dimensional Euclidean Lie algebra `(h, ⟨·,·⟩)` with orthogonal basis `(H, e₁)`,
   `⟨H, H⟩ = l > 0`, `⟨e₁, e₁⟩ = 1`, `[H, e₁] = l • e₁`, verifying `⟨H, u⟩ = tr(ad_u^h)` and
   `Ric_h = -l • id` (`(-l)`-Einstein).
2. Algebraic parameters `a = (-1 ± √5) / 2` and `l = (4√5 ∓ 1) / (3√5 ∓ 1)` for both signs
   `s = ±1`, verifying `l > 0`, `a^2 l + a l - l = 0`, and the trace equation from
   Theorem `\ref{mainbisa3}`.
3. The explicit 5-dimensional Lorentzian Lie algebra `(L, g)` on `Fin 5 → ℝ` with basis
   `(H, e₁, e, f, eb)` and the sharp Theorem `\ref{mainbisa3}` coefficient
   `(2l - 3)(-1 ± √5) / (2l)` for the `e`-component of `[eb, H]`, proving `IsLorentzianBilin`,
   the exact 5×5 Ricci matrix `diag(-l, -l) ⊕ !![0, 1, 0; 0, 0, 1; 0, 0, 0]` (`IsA3NormalForm`),
   `HasHarmonicCurvature`, and `¬ IsRicciParallel`.
4. Counterexample disproving the literal `main.tex:1874` print formula `(2l - 1)(-1 ± √5) / (2l)`
   for both signs `s = ±1`: it still defines a Lorentzian Lie algebra, yet `Ric(eb) ≠ f` and
   `¬ HasHarmonicCurvature`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 1. Two-Dimensional Euclidean `(-l)`-Einstein Lie Algebra `(h, ⟨·,·⟩)` -/

section TwoDimEuclidean

/-- Carrier of the 2-dimensional real Lie algebra `h` with `[H, e₁] = l • e₁`, modeled on
`Fin 2 → ℝ` in basis `(H, e₁)`. -/
@[ext]
structure H2Ex (l : ℝ) where
  /-- Underlying coordinate vector `(u_H, u_{e₁})`. -/
  val : Fin 2 → ℝ

instance (l : ℝ) : AddCommGroup (H2Ex l) where
  zero := ⟨0⟩; add u v := ⟨u.val + v.val⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul z u := ⟨z • u.val⟩
  add_assoc _ _ _ := H2Ex.ext (add_assoc _ _ _); zero_add _ := H2Ex.ext (zero_add _)
  add_zero _ := H2Ex.ext (add_zero _); neg_add_cancel _ := H2Ex.ext (neg_add_cancel _)
  add_comm _ _ := H2Ex.ext (add_comm _ _); sub_eq_add_neg _ _ := H2Ex.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := H2Ex.ext (zero_smul _ _); nsmul_succ n u := H2Ex.ext (succ_nsmul u.val n)
  zsmul_zero' _ := H2Ex.ext (zero_smul _ _)
  zsmul_succ' n u := H2Ex.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := H2Ex.ext (SubNegMonoid.zsmul_neg' n u.val)

instance (l : ℝ) : Module ℝ (H2Ex l) where
  smul r u := ⟨r • u.val⟩; one_smul _ := H2Ex.ext (one_smul _ _)
  mul_smul _ _ _ := H2Ex.ext (mul_smul _ _ _); smul_zero _ := H2Ex.ext (smul_zero _)
  smul_add _ _ _ := H2Ex.ext (smul_add _ _ _); add_smul _ _ _ := H2Ex.ext (add_smul _ _ _)
  zero_smul _ := H2Ex.ext (zero_smul _ _)

@[simp] theorem H2Ex.val_zero (l : ℝ) : (0 : H2Ex l).val = 0 := by rfl
@[simp] theorem H2Ex.val_add {l : ℝ} (u v : H2Ex l) : (u + v).val = u.val + v.val := by rfl
@[simp] theorem H2Ex.val_neg {l : ℝ} (u : H2Ex l) : (-u).val = -u.val := by rfl
@[simp] theorem H2Ex.val_sub {l : ℝ} (u v : H2Ex l) : (u - v).val = u.val - v.val := by rfl
@[simp] theorem H2Ex.val_smul {l : ℝ} (r : ℝ) (u : H2Ex l) : (r • u).val = r • u.val := by rfl

/-- Linear equivalence `H2Ex l ≃ₗ[ℝ] (Fin 2 → ℝ)`. -/
def h2ExLinearEquiv (l : ℝ) : H2Ex l ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := H2Ex.val; invFun := H2Ex.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

instance (l : ℝ) : FiniteDimensional ℝ (H2Ex l) :=
  Module.Finite.equiv (h2ExLinearEquiv l).symm

/-- Lie bracket on `H2Ex l`: `[H, e₁] = l • e₁`. -/
def h2ExBracket (l : ℝ) (u v : H2Ex l) : H2Ex l :=
  ⟨![0, l * (u.val 0 * v.val 1 - u.val 1 * v.val 0)]⟩

instance (l : ℝ) : LieRing (H2Ex l) where
  bracket := h2ExBracket l
  add_lie u v w := by
    ext i; simp only [h2ExBracket, H2Ex.val_add, Pi.add_apply]
    fin_cases i <;> (dsimp; ring)
  lie_add u v w := by
    ext i; simp only [h2ExBracket, H2Ex.val_add, Pi.add_apply]
    fin_cases i <;> (dsimp; ring)
  lie_self u := by
    ext i; simp only [h2ExBracket, H2Ex.val_zero, Pi.zero_apply]
    fin_cases i <;> dsimp; ring
  leibniz_lie u v w := by
    ext i; simp only [h2ExBracket, H2Ex.val_add, Pi.add_apply]
    fin_cases i <;> (dsimp; ring)

@[simp] theorem H2Ex.val_lie {l : ℝ} (u v : H2Ex l) (i : Fin 2) :
    ⁅u, v⁆.val i = ![0, l * (u.val 0 * v.val 1 - u.val 1 * v.val 0)] i := by rfl

instance (l : ℝ) : LieAlgebra ℝ (H2Ex l) where
  lie_smul r u v := by
    ext i; simp only [H2Ex.val_lie, H2Ex.val_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> (dsimp; ring)

/-- Standard basis `(H, e₁)` of `H2Ex l`. -/
def h2ExBasis (l : ℝ) : Module.Basis (Fin 2) ℝ (H2Ex l) :=
  (Pi.basisFun ℝ (Fin 2)).map (h2ExLinearEquiv l).symm

/-- First basis vector `H = (1, 0)` of `H2Ex l`. -/
abbrev h2ExH (l : ℝ) : H2Ex l := h2ExBasis l 0
/-- Second basis vector `e₁ = (0, 1)` of `H2Ex l`. -/
abbrev h2ExE1 (l : ℝ) : H2Ex l := h2ExBasis l 1

@[simp] theorem h2ExBasis_val (l : ℝ) (k i : Fin 2) :
    (h2ExBasis l k).val i = if i = k then 1 else 0 := by
  simp [h2ExBasis, h2ExLinearEquiv, Pi.single_apply, eq_comm]

private theorem h2ExBasis_repr (l : ℝ) (x : H2Ex l) (i : Fin 2) :
    (h2ExBasis l).repr x i = x.val i := by
  simp [h2ExBasis, h2ExLinearEquiv]

/-- Defining bracket `[H, e₁] = l • e₁` in `H2Ex l`. -/
theorem h2Ex_lie_H_e1 (l : ℝ) : ⁅h2ExH l, h2ExE1 l⁆ = l • h2ExE1 l := by
  ext i; fin_cases i <;> simp

/-- Orthogonal Euclidean bilinear form `⟨H, H⟩ = l`, `⟨e₁, e₁⟩ = 1` on `H2Ex l`. -/
def h2ExBilin (l : ℝ) : LinearMap.BilinForm ℝ (H2Ex l) :=
  LinearMap.mk₂ ℝ (fun u v ↦ l * u.val 0 * v.val 0 + u.val 1 * v.val 1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp] theorem h2ExBilin_apply {l : ℝ} (u v : H2Ex l) :
    h2ExBilin l u v = l * u.val 0 * v.val 0 + u.val 1 * v.val 1 := by rfl

/-- For `l > 0`, `h2ExBilin l` is a Euclidean bilinear form on `H2Ex l`. -/
theorem isEuclideanBilin_h2ExBilin {l : ℝ} (hl : 0 < l) : IsEuclideanBilin (h2ExBilin l) := by
  rw [isEuclideanBilin_iff]
  refine ⟨⟨fun u v ↦ by simp; ring⟩, fun u hu ↦ ?_⟩
  rw [h2ExBilin_apply]
  by_cases h0 : u.val 0 = 0
  · have h1 : u.val 1 ≠ 0 := fun h1 ↦ hu (by ext i; fin_cases i <;> assumption)
    rw [h0]; nlinarith [sq_pos_of_ne_zero h1]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.val 1)]

/-- `tr(ad_u^h) = ⟨H, u⟩` on `H2Ex l`. -/
theorem trace_ad_h2Ex (l : ℝ) (u : H2Ex l) :
    LinearMap.trace ℝ (H2Ex l) (LieAlgebra.ad ℝ (H2Ex l) u : H2Ex l →ₗ[ℝ] H2Ex l) =
      h2ExBilin l (h2ExH l) u := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (h2ExBasis l), Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
  change (h2ExBasis l).repr ⁅u, h2ExH l⁆ 0 + (h2ExBasis l).repr ⁅u, h2ExE1 l⁆ 1 =
    h2ExBilin l (h2ExH l) u
  rw [h2ExBasis_repr, h2ExBasis_repr]; simp

/-- The mean curvature vector of `(H2Ex l, h2ExBilin l)` (`l > 0`) is `H`. -/
theorem meanCurvVec_h2Ex {l : ℝ} (hl : 0 < l) :
    meanCurvVec (h2ExBilin l) (isEuclideanBilin_h2ExBilin hl).nondegenerate = h2ExH l := by
  have hnd := (isEuclideanBilin_h2ExBilin hl).nondegenerate
  refine sub_eq_zero.mp (hnd.1 _ fun u ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, apply_meanCurvVec, trace_ad_h2Ex, sub_self]

/-- Closed-form Levi-Civita connection on `(H2Ex l, h2ExBilin l)` for `l > 0`. -/
theorem leviCivita_h2Ex {l : ℝ} (hl : 0 < l) (u v : H2Ex l) :
    leviCivita (h2ExBilin l) (isEuclideanBilin_h2ExBilin hl).nondegenerate u v =
      ⟨![u.val 1 * v.val 1, -(l * u.val 1 * v.val 0)]⟩ := by
  symm
  let U : H2Ex l → H2Ex l → H2Ex l :=
    fun x y ↦ ⟨![x.val 1 * y.val 1, -(l * x.val 1 * y.val 0)]⟩
  exact LieAlgebra.eq_pseudoLeviCivita_of_torsionFree_of_metricCompatible
    (isEuclideanBilin_h2ExBilin hl).symm (isEuclideanBilin_h2ExBilin hl).nondegenerate U
    (fun x y ↦ by
      ext i; simp only [H2Ex.val_sub, Pi.sub_apply, H2Ex.val_lie]; dsimp [U]
      fin_cases i <;> (dsimp; ring))
    (fun x y z ↦ by simp [U]; ring) u v

/-- The Ricci operator of `(H2Ex l, h2ExBilin l)` (`l > 0`) is `-l • id`. -/
theorem ricciOp_h2Ex {l : ℝ} (hl : 0 < l) :
    ricciOp (h2ExBilin l) (isEuclideanBilin_h2ExBilin hl).nondegenerate = (-l) • LinearMap.id := by
  have hnd := (isEuclideanBilin_h2ExBilin hl).nondegenerate
  have hcurv : ∀ u w v : H2Ex l, curvOp (h2ExBilin l) hnd u w v =
      ⟨![l * u.val 0 * w.val 1 * v.val 1 - l * u.val 1 * w.val 0 * v.val 1,
        l ^ 2 * u.val 1 * w.val 0 * v.val 0 - l ^ 2 * u.val 0 * w.val 1 * v.val 0]⟩ := by
    intro u w v; ext i; fin_cases i <;> (simp [curvOp_apply, leviCivita_h2Ex hl]; ring)
  have hric : ∀ u v : H2Ex l, ricciBilin (h2ExBilin l) hnd u v = (-l) * h2ExBilin l u v := by
    intro u v
    rw [ricciBilin_def, LinearMap.trace_eq_matrix_trace ℝ (h2ExBasis l), Matrix.trace,
      Fin.sum_univ_two]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.flip_apply]
    change (h2ExBasis l).repr (curvOp (h2ExBilin l) hnd u (h2ExH l) v) 0 +
      (h2ExBasis l).repr (curvOp (h2ExBilin l) hnd u (h2ExE1 l) v) 1 = (-l) * h2ExBilin l u v
    rw [h2ExBasis_repr, h2ExBasis_repr, hcurv, hcurv]; simp; ring
  refine LinearMap.ext fun u ↦ sub_eq_zero.mp (hnd.1 _ fun v ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, apply_ricciOp, hric u v]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul, sub_self]

/-- `(H2Ex l, h2ExBilin l)` (`l > 0`) is Euclidean and `(-l)`-Einstein. -/
theorem isEinsteinLieAlgebra_h2Ex {l : ℝ} (hl : 0 < l) :
    IsEinsteinLieAlgebra (h2ExBilin l) (isEuclideanBilin_h2ExBilin hl).nondegenerate (-l) := by
  rw [isEinsteinLieAlgebra_iff, ricciOp_h2Ex hl]

end TwoDimEuclidean

/-! ### 2. Algebraic Parameters for the 5D Example (`s = ±1`) -/

section Parameters5D

/-- Root parameter `a = (-1 + s √5) / 2` solving `a^2 + a - 1 = 0` for `s ∈ {1, -1}`. -/
def ex5dA (s : ℝ) : ℝ := (-1 + s * Real.sqrt 5) / 2
/-- Metric parameter `l = (4√5 - s) / (3√5 - s)` (`main.tex:1867`). -/
def ex5dL (s : ℝ) : ℝ := (4 * Real.sqrt 5 - s) / (3 * Real.sqrt 5 - s)
/-- Sharp Theorem `\ref{mainbisa3}` `[eb, H]` `e`-coefficient `(2l - 3)(-1 + s √5) / (2l)`. -/
def ex5dYSharp (s : ℝ) : ℝ := (2 * ex5dL s - 3) * (-1 + s * Real.sqrt 5) / (2 * ex5dL s)
/-- Literal `main.tex:1874` `[eb, H]` `e`-coefficient `(2l - 1)(-1 + s √5) / (2l)`. -/
def ex5dYLit (s : ℝ) : ℝ := (2 * ex5dL s - 1) * (-1 + s * Real.sqrt 5) / (2 * ex5dL s)
/-- `[eb, H]` `f`-coefficient `(2 - l)(-1 + s √5) / 2` (`main.tex:1874`). -/
def ex5dT (s : ℝ) : ℝ := (2 - ex5dL s) * (-1 + s * Real.sqrt 5) / 2

theorem ex5dA_def (s : ℝ) : ex5dA s = (-1 + s * Real.sqrt 5) / 2 := by rfl
theorem ex5dL_def (s : ℝ) : ex5dL s = (4 * Real.sqrt 5 - s) / (3 * Real.sqrt 5 - s) := by rfl
theorem ex5dYSharp_def (s : ℝ) :
    ex5dYSharp s = (2 * ex5dL s - 3) * (-1 + s * Real.sqrt 5) / (2 * ex5dL s) := by rfl
theorem ex5dYLit_def (s : ℝ) :
    ex5dYLit s = (2 * ex5dL s - 1) * (-1 + s * Real.sqrt 5) / (2 * ex5dL s) := by rfl
theorem ex5dT_def (s : ℝ) : ex5dT s = (2 - ex5dL s) * (-1 + s * Real.sqrt 5) / 2 := by rfl

private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
private lemma sqrt5_lt_three : Real.sqrt 5 < 3 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sqrt5_cube : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, sqrt5_sq]

/-- Simplified rationalized form `l = (59 + s √5) / 44` for `s ∈ {1, -1}`. -/
theorem ex5dL_eq {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ex5dL s = (59 + s * Real.sqrt 5) / 44 := by
  have h5 := sqrt5_sq; have hgt := sqrt5_gt_two
  have hden : 3 * Real.sqrt 5 - s ≠ 0 := by rcases hs with rfl | rfl <;> linarith
  rw [ex5dL_def, div_eq_div_iff hden (by norm_num)]
  rcases hs with rfl | rfl <;> nlinarith [h5]

/-- Positivity `0 < ex5dL s` for `s ∈ {1, -1}`. -/
theorem ex5dL_pos {s : ℝ} (hs : s = 1 ∨ s = -1) : 0 < ex5dL s := by
  have hgt := sqrt5_gt_two; have hlt := sqrt5_lt_three
  rw [ex5dL_eq hs]; rcases hs with rfl | rfl <;> linarith

/-- Quadratic identity `a^2 + a - 1 = 0` for `s ∈ {1, -1}`. -/
theorem ex5dA_sq {s : ℝ} (hs : s = 1 ∨ s = -1) : ex5dA s ^ 2 + ex5dA s - 1 = 0 := by
  have h5 := sqrt5_sq; rw [ex5dA_def]; rcases hs with rfl | rfl <;> nlinarith [h5]

/-- `ex5dA s ≠ 0` for `s ∈ {1, -1}`. -/
theorem ex5dA_ne_zero {s : ℝ} (hs : s = 1 ∨ s = -1) : ex5dA s ≠ 0 := fun h ↦ by
  have hsq := ex5dA_sq hs; rw [h] at hsq; norm_num at hsq

/-- `a^2 l + a l - l = 0` (`main.tex:1866`). -/
theorem ex5d_param_quad {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ex5dA s ^ 2 * ex5dL s + ex5dA s * ex5dL s - ex5dL s = 0 := by
  linear_combination ex5dL s * ex5dA_sq hs

/-- Trace equation `tr(ad_{aH}^h) = -(5 / (2(-l))) |aH|^2 - 3 ⟨aH, aH⟩ + 3/2`
(`main.tex:1866`) for `s ∈ {1, -1}`. -/
theorem ex5d_trace_eq {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let a := ex5dA s; let l := ex5dL s
    a * l = -(5 / (2 * (-l))) * (a ^ 2 * l) - 3 * (a ^ 2 * l) + 3 / 2 := by
  intro a l; dsimp only [a, l]; rw [ex5dL_eq hs, ex5dA_def]
  rcases hs with rfl | rfl
  · have hnz : 59 + Real.sqrt 5 ≠ 0 := by have := sqrt5_gt_two; linarith
    simp only [one_mul]; field_simp [hnz]; ring_nf; simp only [sqrt5_sq, sqrt5_cube]; ring
  · have hnz : 59 - Real.sqrt 5 ≠ 0 := by have := sqrt5_lt_three; linarith
    simp only [neg_one_mul, ← sub_eq_add_neg]; field_simp [hnz]
    ring_nf; simp only [sqrt5_sq, sqrt5_cube]; ring

/-- Trace identity of Theorem `\ref{mainbisa3}` evaluated on `X = U = a • H` in
`(H2Ex (ex5dL s), h2ExBilin (ex5dL s))`. -/
theorem ex5d_trace_ad_aH {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let l := ex5dL s; let X := ex5dA s • h2ExH l
    LinearMap.trace ℝ (H2Ex l) (LieAlgebra.ad ℝ (H2Ex l) X : H2Ex l →ₗ[ℝ] H2Ex l) =
      -(5 / (2 * (-l))) * h2ExBilin l X X - 3 * h2ExBilin l X X + 3 / 2 := by
  intro l X
  have htr : LinearMap.trace ℝ (H2Ex l) (LieAlgebra.ad ℝ (H2Ex l) X : H2Ex l →ₗ[ℝ] H2Ex l) =
      ex5dA s * l := by rw [trace_ad_h2Ex]; simp [X]
  have hX : h2ExBilin l X X = ex5dA s ^ 2 * l := by simp [X]; ring
  rw [htr, hX]; exact ex5d_trace_eq hs

private lemma ex5dL_linear_rel {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (6 * ex5dA s + 2) * ex5dL s = 8 * ex5dA s + 3 := by
  have h5 := sqrt5_sq; have hgt := sqrt5_gt_two
  have hden : 3 * Real.sqrt 5 - s ≠ 0 := by rcases hs with rfl | rfl <;> linarith
  rw [ex5dL_def, ex5dA_def]
  have hmul : (3 * Real.sqrt 5 - s) * ((4 * Real.sqrt 5 - s) / (3 * Real.sqrt 5 - s)) =
      4 * Real.sqrt 5 - s := mul_div_cancel₀ _ hden
  rcases hs with rfl | rfl <;> nlinarith [hmul, h5]

private lemma ex5d_sharp_alg_rels {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let a := ex5dA s; let l := ex5dL s; let yH := ex5dYSharp s; let tH := ex5dT s
    (a + 1) * (a * l + tH) = 2 ∧
    a ^ 2 * l ^ 2 + 4 * a * l * yH + 2 * l * yH - tH ^ 2 = 0 ∧
    a * l - 2 * a + tH = 0 ∧ a * l - 2 * l * yH - 3 * tH = 0 := by
  intro a l yH tH
  have hl0 : l ≠ 0 := (ex5dL_pos hs).ne'
  have ha2 : -1 + s * Real.sqrt 5 = 2 * a := by dsimp only [a]; rw [ex5dA_def]; ring
  have ht_eq : tH = (2 - l) * a := by dsimp only [tH]; rw [ex5dT_def, ha2]; ring
  have hy_eq : yH = (2 * l - 3) * a / l := by dsimp only [yH]; rw [ex5dYSharp_def, ha2]; ring
  have hrel : (6 * a + 2) * l = 8 * a + 3 := ex5dL_linear_rel hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht_eq]; linear_combination 2 * ex5dA_sq hs
  · rw [hy_eq, ht_eq]; field_simp [hl0]
    linear_combination 2 * a * hrel
  · rw [ht_eq]; ring
  · rw [hy_eq, ht_eq]; field_simp [hl0]; ring

end Parameters5D

/-! ### 3. General 5-Dimensional Lorentzian Lie Algebra Family `L5Ex l a yH tH` -/

section FiveDimFamily

/-- Carrier of the 5-dimensional Lie algebra `(L, [·,·])` in basis `(H, e₁, e, f, eb)`
(`0 = H, 1 = e₁, 2 = e, 3 = f, 4 = eb`) with parameters `(l, a, yH, tH)`. -/
@[ext]
structure L5Ex (l a yH tH : ℝ) where
  /-- Underlying coordinate vector `(u_H, u_{e₁}, u_e, u_f, u_{eb})`. -/
  val : Fin 5 → ℝ

instance (l a yH tH : ℝ) : AddCommGroup (L5Ex l a yH tH) where
  zero := ⟨0⟩; add u v := ⟨u.val + v.val⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul z u := ⟨z • u.val⟩
  add_assoc _ _ _ := L5Ex.ext (add_assoc _ _ _); zero_add _ := L5Ex.ext (zero_add _)
  add_zero _ := L5Ex.ext (add_zero _); neg_add_cancel _ := L5Ex.ext (neg_add_cancel _)
  add_comm _ _ := L5Ex.ext (add_comm _ _); sub_eq_add_neg _ _ := L5Ex.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := L5Ex.ext (zero_smul _ _); nsmul_succ n u := L5Ex.ext (succ_nsmul u.val n)
  zsmul_zero' _ := L5Ex.ext (zero_smul _ _)
  zsmul_succ' n u := L5Ex.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := L5Ex.ext (SubNegMonoid.zsmul_neg' n u.val)

instance (l a yH tH : ℝ) : Module ℝ (L5Ex l a yH tH) where
  smul r u := ⟨r • u.val⟩; one_smul _ := L5Ex.ext (one_smul _ _)
  mul_smul _ _ _ := L5Ex.ext (mul_smul _ _ _); smul_zero _ := L5Ex.ext (smul_zero _)
  smul_add _ _ _ := L5Ex.ext (smul_add _ _ _); add_smul _ _ _ := L5Ex.ext (add_smul _ _ _)
  zero_smul _ := L5Ex.ext (zero_smul _ _)

@[simp] theorem L5Ex.val_zero (l a yH tH : ℝ) : (0 : L5Ex l a yH tH).val = 0 := by rfl
@[simp] theorem L5Ex.val_add {l a yH tH : ℝ} (u v : L5Ex l a yH tH) :
    (u + v).val = u.val + v.val := by rfl
@[simp] theorem L5Ex.val_neg {l a yH tH : ℝ} (u : L5Ex l a yH tH) : (-u).val = -u.val := by rfl
@[simp] theorem L5Ex.val_sub {l a yH tH : ℝ} (u v : L5Ex l a yH tH) :
    (u - v).val = u.val - v.val := by rfl
@[simp] theorem L5Ex.val_smul {l a yH tH : ℝ} (r : ℝ) (u : L5Ex l a yH tH) :
    (r • u).val = r • u.val := by rfl

/-- Linear equivalence `L5Ex l a yH tH ≃ₗ[ℝ] (Fin 5 → ℝ)`. -/
def l5ExLinearEquiv (l a yH tH : ℝ) : L5Ex l a yH tH ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := L5Ex.val; invFun := L5Ex.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

instance (l a yH tH : ℝ) : FiniteDimensional ℝ (L5Ex l a yH tH) :=
  Module.Finite.equiv (l5ExLinearEquiv l a yH tH).symm

/-- Lie bracket on `L5Ex l a yH tH` in basis `(H, e₁, e, f, eb)`. -/
def l5ExBracket (l a yH tH : ℝ) (u v : L5Ex l a yH tH) : L5Ex l a yH tH :=
  ⟨![0, l * (u.val 0 * v.val 1 - u.val 1 * v.val 0),
    a * l * (u.val 2 * v.val 0 - u.val 0 * v.val 2 +
      u.val 3 * v.val 0 - u.val 0 * v.val 3) + yH * (u.val 4 * v.val 0 - u.val 0 * v.val 4),
    tH * (u.val 4 * v.val 0 - u.val 0 * v.val 4),
    -(a * l) * (u.val 4 * v.val 0 - u.val 0 * v.val 4)]⟩

instance (l a yH tH : ℝ) : LieRing (L5Ex l a yH tH) where
  bracket := l5ExBracket l a yH tH
  add_lie u v w := by
    ext i; simp only [l5ExBracket, L5Ex.val_add, Pi.add_apply]
    fin_cases i <;> (dsimp; ring)
  lie_add u v w := by
    ext i; simp only [l5ExBracket, L5Ex.val_add, Pi.add_apply]
    fin_cases i <;> (dsimp; ring)
  lie_self u := by
    ext i; simp only [l5ExBracket, L5Ex.val_zero, Pi.zero_apply]
    fin_cases i <;> dsimp; all_goals ring
  leibniz_lie u v w := by
    ext i; simp only [l5ExBracket, L5Ex.val_add, Pi.add_apply]
    fin_cases i <;> (dsimp; ring)

@[simp] theorem L5Ex.val_lie {l a yH tH : ℝ} (u v : L5Ex l a yH tH) (i : Fin 5) :
    ⁅u, v⁆.val i = ![0, l * (u.val 0 * v.val 1 - u.val 1 * v.val 0),
      a * l * (u.val 2 * v.val 0 - u.val 0 * v.val 2 +
        u.val 3 * v.val 0 - u.val 0 * v.val 3) + yH * (u.val 4 * v.val 0 - u.val 0 * v.val 4),
      tH * (u.val 4 * v.val 0 - u.val 0 * v.val 4),
      -(a * l) * (u.val 4 * v.val 0 - u.val 0 * v.val 4)] i := by rfl

instance (l a yH tH : ℝ) : LieAlgebra ℝ (L5Ex l a yH tH) where
  lie_smul r u v := by
    ext i; simp only [L5Ex.val_lie, L5Ex.val_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> (dsimp; ring)

/-- Standard basis `(H, e₁, e, f, eb)` of `L5Ex l a yH tH`. -/
def l5ExBasis (l a yH tH : ℝ) : Module.Basis (Fin 5) ℝ (L5Ex l a yH tH) :=
  (Pi.basisFun ℝ (Fin 5)).map (l5ExLinearEquiv l a yH tH).symm

/-- Basis element `H` (index `0`) of `L5Ex`. -/
abbrev l5ExH (l a yH tH : ℝ) : L5Ex l a yH tH := l5ExBasis l a yH tH 0
/-- Basis element `e₁` (index `1`) of `L5Ex`. -/
abbrev l5ExE1 (l a yH tH : ℝ) : L5Ex l a yH tH := l5ExBasis l a yH tH 1
/-- Basis element `e` (index `2`) of `L5Ex`. -/
abbrev l5ExE (l a yH tH : ℝ) : L5Ex l a yH tH := l5ExBasis l a yH tH 2
/-- Basis element `f` (index `3`) of `L5Ex`. -/
abbrev l5ExF (l a yH tH : ℝ) : L5Ex l a yH tH := l5ExBasis l a yH tH 3
/-- Basis element `eb` (index `4`) of `L5Ex`. -/
abbrev l5ExEb (l a yH tH : ℝ) : L5Ex l a yH tH := l5ExBasis l a yH tH 4

@[simp] theorem l5ExBasis_val (l a yH tH : ℝ) (k i : Fin 5) :
    (l5ExBasis l a yH tH k).val i = if i = k then 1 else 0 := by
  simp [l5ExBasis, l5ExLinearEquiv, Pi.single_apply, eq_comm]

private theorem l5ExBasis_repr (l a yH tH : ℝ) (x : L5Ex l a yH tH) (i : Fin 5) :
    (l5ExBasis l a yH tH).repr x i = x.val i := by
  simp [l5ExBasis, l5ExLinearEquiv]

/-- Dimension of `L5Ex l a yH tH` over `ℝ` is `5`. -/
theorem finrank_l5Ex (l a yH tH : ℝ) : Module.finrank ℝ (L5Ex l a yH tH) = 5 := by
  rw [(l5ExLinearEquiv l a yH tH).finrank_eq, Module.finrank_fin_fun]

/-- Defining bracket relations on basis vectors `(H, e₁, e, f, eb)` (`main.tex:1872-1875`). -/
theorem l5Ex_brackets (l a yH tH : ℝ) :
    ⁅l5ExH l a yH tH, l5ExE1 l a yH tH⁆ = l • l5ExE1 l a yH tH ∧
    ⁅l5ExE l a yH tH, l5ExH l a yH tH⁆ = (a * l) • l5ExE l a yH tH ∧
    ⁅l5ExF l a yH tH, l5ExH l a yH tH⁆ = (a * l) • l5ExE l a yH tH ∧
    ⁅l5ExEb l a yH tH, l5ExH l a yH tH⁆ =
      yH • l5ExE l a yH tH - (a * l) • l5ExEb l a yH tH + tH • l5ExF l a yH tH ∧
    ⁅l5ExE l a yH tH, l5ExEb l a yH tH⁆ = 0 ∧
    ⁅l5ExE l a yH tH, l5ExF l a yH tH⁆ = 0 ∧
    ⁅l5ExEb l a yH tH, l5ExF l a yH tH⁆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i
      simp only [L5Ex.val_add, L5Ex.val_sub, L5Ex.val_smul, L5Ex.val_zero,
        L5Ex.val_lie, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, l5ExBasis_val]
      fin_cases i <;> dsimp
      all_goals norm_num

/-- Lorentzian bilinear form on `L5Ex l a yH tH`: `⟨H,H⟩ = l`, `⟨e₁,e₁⟩ = ⟨f,f⟩ = ⟨e,eb⟩ = 1`. -/
def l5ExBilin (l a yH tH : ℝ) : LinearMap.BilinForm ℝ (L5Ex l a yH tH) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ l * u.val 0 * v.val 0 + u.val 1 * v.val 1 +
      u.val 2 * v.val 4 + u.val 3 * v.val 3 + u.val 4 * v.val 2)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp] theorem l5ExBilin_apply {l a yH tH : ℝ} (u v : L5Ex l a yH tH) :
    l5ExBilin l a yH tH u v = l * u.val 0 * v.val 0 + u.val 1 * v.val 1 +
      u.val 2 * v.val 4 + u.val 3 * v.val 3 + u.val 4 * v.val 2 := by rfl

/-- For `l > 0`, `l5ExBilin l a yH tH` is a Lorentzian bilinear form on `L5Ex l a yH tH`. -/
theorem isLorentzianBilin_l5ExBilin {l : ℝ} (hl : 0 < l) (a yH tH : ℝ) :
    IsLorentzianBilin (l5ExBilin l a yH tH) := by
  let S : Submodule ℝ (L5Ex l a yH tH) :=
    Submodule.span ℝ {l5ExH l a yH tH, l5ExE1 l a yH tH, l5ExF l a yH tH}
  have hS_eq : ∀ u ∈ S, u.val 2 = 0 ∧ u.val 4 = 0 := fun u hu ↦ by
    refine Submodule.span_induction ?_ ⟨rfl, rfl⟩
      (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨by simp [h1, h3], by simp [h2, h4]⟩)
      (fun r _ _ ⟨h1, h2⟩ ↦ ⟨by simp [h1], by simp [h2]⟩) hu
    rintro x (rfl | rfl | rfl) <;> simp
  refine isLorentzianBilin_of_hyperbolic_split (l5ExBilin l a yH tH)
    ⟨fun u v ↦ by simp; ring⟩ (l5ExE l a yH tH) (l5ExEb l a yH tH) S
    (by simp) (by simp) (by simp)
    (fun u hu ↦ by obtain ⟨_, h4⟩ := hS_eq u hu; simp [h4])
    (fun u hu ↦ by obtain ⟨h2, _⟩ := hS_eq u hu; simp [h2])
    (fun u hu hne ↦ by
      obtain ⟨h2, h4⟩ := hS_eq u hu
      have h013 : u.val 0 ≠ 0 ∨ u.val 1 ≠ 0 ∨ u.val 3 ≠ 0 := by
        by_contra! h
        apply hne; ext i; fin_cases i <;> simp [h.1, h.2.1, h2, h.2.2, h4]
      rw [l5ExBilin_apply, h2, h4]
      rcases h013 with h0 | h1 | h3
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.val 1), sq_nonneg (u.val 3)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.val 0), sq_nonneg (u.val 3)]
      · nlinarith [sq_pos_of_ne_zero h3, sq_nonneg (u.val 0), sq_nonneg (u.val 1)])
    (fun v ↦ ⟨v.val 2, v.val 4,
      v.val 0 • l5ExH l a yH tH + v.val 1 • l5ExE1 l a yH tH + v.val 3 • l5ExF l a yH tH,
      S.add_mem (S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp)))
        (S.smul_mem _ (Submodule.subset_span (by simp))))
        (S.smul_mem _ (Submodule.subset_span (by simp))),
      by ext i; fin_cases i <;> simp⟩)

/-- Closed-form Levi-Civita product on `(L5Ex l a yH tH, l5ExBilin l a yH tH)` for `l > 0`. -/
def l5ExLC (l a yH tH : ℝ) (u v : L5Ex l a yH tH) : L5Ex l a yH tH :=
  ⟨![(-a * l * u.val 3 * v.val 4 - a * l * u.val 4 * v.val 3 + 2 * l * u.val 1 * v.val 1 -
        tH * u.val 3 * v.val 4 - tH * u.val 4 * v.val 3 - 2 * u.val 4 * v.val 4 * yH) / (2 * l),
    -(l * u.val 1 * v.val 0),
    -(2 * a * l * u.val 0 * v.val 2 + a * l * u.val 0 * v.val 3 - a * l * u.val 3 * v.val 0 -
        tH * u.val 0 * v.val 3 - tH * u.val 3 * v.val 0 - 2 * u.val 4 * v.val 0 * yH) / 2,
    (a * l * u.val 0 * v.val 4 + a * l * u.val 4 * v.val 0 -
        tH * u.val 0 * v.val 4 + tH * u.val 4 * v.val 0) / 2,
    a * l * u.val 0 * v.val 4]⟩

@[simp] theorem L5Ex.val_l5ExLC (l a yH tH : ℝ) (u v : L5Ex l a yH tH) (i : Fin 5) :
    (l5ExLC l a yH tH u v).val i =
      ![(-a * l * u.val 3 * v.val 4 - a * l * u.val 4 * v.val 3 + 2 * l * u.val 1 * v.val 1 -
          tH * u.val 3 * v.val 4 - tH * u.val 4 * v.val 3 - 2 * u.val 4 * v.val 4 * yH) / (2 * l),
        -(l * u.val 1 * v.val 0),
        -(2 * a * l * u.val 0 * v.val 2 + a * l * u.val 0 * v.val 3 - a * l * u.val 3 * v.val 0 -
          tH * u.val 0 * v.val 3 - tH * u.val 3 * v.val 0 - 2 * u.val 4 * v.val 0 * yH) / 2,
        (a * l * u.val 0 * v.val 4 + a * l * u.val 4 * v.val 0 -
          tH * u.val 0 * v.val 4 + tH * u.val 4 * v.val 0) / 2,
        a * l * u.val 0 * v.val 4] i := by rfl

theorem leviCivita_l5Ex {l : ℝ} (hl : 0 < l) (a yH tH : ℝ) (u v : L5Ex l a yH tH) :
    leviCivita (l5ExBilin l a yH tH) (isLorentzianBilin_l5ExBilin hl a yH tH).nondegenerate
      u v = l5ExLC l a yH tH u v := by
  symm; have hl0 : l ≠ 0 := hl.ne'
  exact LieAlgebra.eq_pseudoLeviCivita_of_torsionFree_of_metricCompatible
    (isLorentzianBilin_l5ExBilin hl a yH tH).symm
    (isLorentzianBilin_l5ExBilin hl a yH tH).nondegenerate (l5ExLC l a yH tH)
    (fun x y ↦ by
      ext i; simp only [L5Ex.val_sub, Pi.sub_apply, L5Ex.val_l5ExLC, L5Ex.val_lie]
      fin_cases i <;> (dsimp; field_simp [hl0]; ring))
    (fun x y z ↦ by simp only [l5ExBilin_apply, L5Ex.val_l5ExLC]; dsimp; field_simp [hl0]; ring)
    u v

/-- Exact Ricci bilinear form on `(L5Ex l a yH tH, l5ExBilin l a yH tH)` for `l > 0`. -/
theorem ricciBilin_l5Ex {l : ℝ} (hl : 0 < l) (a yH tH : ℝ) (u v : L5Ex l a yH tH) :
    ricciBilin (l5ExBilin l a yH tH) (isLorentzianBilin_l5ExBilin hl a yH tH).nondegenerate u v =
      -(l ^ 2) * u.val 0 * v.val 0 - l * u.val 1 * v.val 1 +
      ((a + 1) * (a * l + tH) / 2) * (u.val 3 * v.val 4 + u.val 4 * v.val 3) +
      ((a ^ 2 * l ^ 2 + 4 * a * l * yH + 2 * l * yH - tH ^ 2) / (2 * l)) *
        (u.val 4 * v.val 4) := by
  have hnd := (isLorentzianBilin_l5ExBilin hl a yH tH).nondegenerate
  have hl0 : l ≠ 0 := hl.ne'
  rw [ricciBilin_def, LinearMap.trace_eq_matrix_trace ℝ (l5ExBasis l a yH tH), Matrix.trace,
    Fin.sum_univ_five]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.flip_apply]
  change (l5ExBasis l a yH tH).repr (curvOp (l5ExBilin l a yH tH) hnd u (l5ExH l a yH tH) v) 0 +
    (l5ExBasis l a yH tH).repr (curvOp (l5ExBilin l a yH tH) hnd u (l5ExE1 l a yH tH) v) 1 +
    (l5ExBasis l a yH tH).repr (curvOp (l5ExBilin l a yH tH) hnd u (l5ExE l a yH tH) v) 2 +
    (l5ExBasis l a yH tH).repr (curvOp (l5ExBilin l a yH tH) hnd u (l5ExF l a yH tH) v) 3 +
    (l5ExBasis l a yH tH).repr (curvOp (l5ExBilin l a yH tH) hnd u (l5ExEb l a yH tH) v) 4 = _
  simp only [l5ExBasis_repr, curvOp_apply, leviCivita_l5Ex hl a yH tH,
    L5Ex.val_sub, Pi.sub_apply, L5Ex.val_l5ExLC, L5Ex.val_lie]
  dsimp; simp only [l5ExBasis_val]; norm_num; field_simp [hl0]; ring

/-- Exact closed-form Ricci operator on `(L5Ex l a yH tH, l5ExBilin l a yH tH)` (`l > 0`). -/
theorem ricciOp_l5Ex_apply {l : ℝ} (hl : 0 < l) (a yH tH : ℝ) (u : L5Ex l a yH tH) :
    ricciOp (l5ExBilin l a yH tH) (isLorentzianBilin_l5ExBilin hl a yH tH).nondegenerate u =
      ⟨![-(l * u.val 0), -(l * u.val 1),
        ((a + 1) * (a * l + tH) / 2) * u.val 3 +
          ((a ^ 2 * l ^ 2 + 4 * a * l * yH + 2 * l * yH - tH ^ 2) / (2 * l)) * u.val 4,
        ((a + 1) * (a * l + tH) / 2) * u.val 4, 0]⟩ := by
  have hnd := (isLorentzianBilin_l5ExBilin hl a yH tH).nondegenerate
  refine sub_eq_zero.mp (hnd.1 _ fun v ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, apply_ricciOp, ricciBilin_l5Ex hl]
  simp only [l5ExBilin_apply]; dsimp; ring

end FiveDimFamily

/-! ### 4. Sharp Theorem `\ref{mainbisa3}` Specialization (`(2l - 3)(-1 ± √5) / (2l)`) -/

section Sharp5D

/-- Explicit 5-dimensional Lorentzian Lie algebra (`main.tex:1861-1886`) with the sharp
Theorem `\ref{mainbisa3}` coefficient `y_H = (2l - 3)(-1 + s √5) / (2l)`. -/
abbrev L5ExSharp (s : ℝ) := L5Ex (ex5dL s) (ex5dA s) (ex5dYSharp s) (ex5dT s)

/-- Exact action of `Ric` on the basis `(H, e₁, e, f, eb)` for `L5ExSharp s` (`s = ±1`). -/
theorem ricciOp_l5ExSharp_basis {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let g := l5ExBilin (ex5dL s) (ex5dA s) (ex5dYSharp s) (ex5dT s)
    let hnd := (isLorentzianBilin_l5ExBilin (ex5dL_pos hs) _ _ _).nondegenerate
    ricciOp g hnd (l5ExH _ _ _ _) = (-ex5dL s) • l5ExH _ _ _ _ ∧
    ricciOp g hnd (l5ExE1 _ _ _ _) = (-ex5dL s) • l5ExE1 _ _ _ _ ∧
    ricciOp g hnd (l5ExE _ _ _ _) = 0 ∧
    ricciOp g hnd (l5ExF _ _ _ _) = l5ExE _ _ _ _ ∧
    ricciOp g hnd (l5ExEb _ _ _ _) = l5ExF _ _ _ _ := by
  obtain ⟨h34, h44, -, -⟩ := ex5d_sharp_alg_rels hs
  have hl := ex5dL_pos hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [ricciOp_l5Ex_apply hl]; ext i
      simp only [L5Ex.val_smul, L5Ex.val_zero, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, l5ExBasis_val, h34, h44]
      fin_cases i <;> dsimp
      all_goals norm_num

private lemma finSumEquiv5_inl (i : Fin 2) :
    finSumEquiv (by omega : 3 ≤ 5) (Sum.inl i) = ![0, 1] i := by
  fin_cases i <;> decide

private lemma finSumEquiv5_inr (i : Fin 3) :
    finSumEquiv (by omega : 3 ≤ 5) (Sum.inr i) = ![2, 3, 4] i := by
  fin_cases i <;> decide

/-- The Ricci operator matrix of `L5ExSharp s` (`s = ±1`) in `(H, e₁, e, f, eb)` equals
`a3OperatorMatrix (by omega : 3 ≤ 5) (fun _ ↦ -ex5dL s) 0` (`main.tex:1879-1885`), and
normalizing `H ↦ (√l)⁻¹ • H` exhibits `IsA3NormalForm g (ricciOp g hnd)`. -/
theorem ricciOp_l5ExSharp_normalForm {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let g := l5ExBilin (ex5dL s) (ex5dA s) (ex5dYSharp s) (ex5dT s)
    let hnd := (isLorentzianBilin_l5ExBilin (ex5dL_pos hs) _ _ _).nondegenerate
    let B := l5ExBasis (ex5dL s) (ex5dA s) (ex5dYSharp s) (ex5dT s)
    LinearMap.toMatrix B B (ricciOp g hnd) =
      a3OperatorMatrix (by omega : 3 ≤ 5) (fun _ ↦ -ex5dL s) 0 ∧
    IsA3NormalForm g (ricciOp g hnd) := by
  intro g hnd B
  have hl := ex5dL_pos hs
  obtain ⟨h34, h44, -, -⟩ := ex5d_sharp_alg_rels hs
  let e := finSumEquiv (by omega : 3 ≤ 5)
  have hM : LinearMap.toMatrix B B (ricciOp g hnd) =
      a3OperatorMatrix (by omega : 3 ≤ 5) (fun _ ↦ -ex5dL s) 0 := by
    ext i0 j0; obtain ⟨i, rfl⟩ := e.surjective i0; obtain ⟨j, rfl⟩ := e.surjective j0
    rw [LinearMap.toMatrix_apply, a3OperatorMatrix_apply]
    dsimp only [B, g, hnd]; rw [l5ExBasis_repr, ricciOp_l5Ex_apply hl]
    rcases i with i | i <;> rcases j with j | j
    · rw [finSumEquiv5_inl, finSumEquiv5_inl]; fin_cases i <;> fin_cases j <;> simp
    · rw [finSumEquiv5_inl, finSumEquiv5_inr]; fin_cases i <;> fin_cases j <;> simp
    · rw [finSumEquiv5_inr, finSumEquiv5_inl]; fin_cases i <;> fin_cases j <;> simp
    · rw [finSumEquiv5_inr, finSumEquiv5_inr, h34, h44]
      fin_cases i <;> fin_cases j <;> simp
  let w : Fin 5 → ℝˣ := fun i ↦
    if i = 0 then Units.mk0 (Real.sqrt (ex5dL s))⁻¹ (by positivity) else 1
  have hw : ∀ i ≠ 0, w i = 1 := fun i hi ↦ by simp [w, hi]
  let Bn := B.unitsSMul w
  have hMn : LinearMap.toMatrix Bn Bn (ricciOp g hnd) =
      a3OperatorMatrix (by omega : 3 ≤ 5) (fun _ ↦ -ex5dL s) 0 := by
    ext i0 j0; obtain ⟨i, rfl⟩ := e.surjective i0; obtain ⟨j, rfl⟩ := e.surjective j0
    have hentry := congrFun (congrFun hM (e i)) (e j)
    simp only [Bn, LinearMap.toMatrix_apply, Module.Basis.repr_unitsSMul,
      Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, Finsupp.smul_apply,
      smul_eq_mul] at *
    rw [hentry]
    rcases eq_or_ne (e i) 0 with hi | hi <;> rcases eq_or_ne (e j) 0 with hj | hj
    · rw [hi, hj]; simp
    · rw [hw _ hj]
      obtain rfl : i = Sum.inl 0 := e.injective (hi.trans (finSumEquiv5_inl 0).symm)
      rcases j with j | j
      · have hj0 : j ≠ 0 := fun h ↦ hj (by subst h; exact finSumEquiv5_inl 0)
        dsimp only [e]; rw [a3OperatorMatrix_apply]; simp [hj0.symm]
      · dsimp only [e]; rw [a3OperatorMatrix_apply]; simp
    · rw [hw _ hi]
      obtain rfl : j = Sum.inl 0 := e.injective (hj.trans (finSumEquiv5_inl 0).symm)
      rcases i with i | i
      · have hi0 : i ≠ 0 := fun h ↦ hi (by subst h; exact finSumEquiv5_inl 0)
        dsimp only [e]; rw [a3OperatorMatrix_apply]; simp [hi0]
      · dsimp only [e]; rw [a3OperatorMatrix_apply]; simp
    · rw [hw _ hi, hw _ hj]; simp
  have hGn : LinearMap.toMatrix₂ Bn Bn g = lorentzNull3MetricMatrix (by omega : 3 ≤ 5) := by
    ext i0 j0; obtain ⟨i, rfl⟩ := e.surjective i0; obtain ⟨j, rfl⟩ := e.surjective j0
    rw [LinearMap.toMatrix₂_apply, lorentzNull3MetricMatrix_apply]
    simp only [Bn, Module.Basis.unitsSMul_apply, Units.smul_def, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    rcases i with i | i <;> rcases j with j | j
    · have h00 : (Real.sqrt (ex5dL s))⁻¹ * ((Real.sqrt (ex5dL s))⁻¹ * ex5dL s) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hl.le, inv_mul_cancel₀ hl.ne']
      rw [finSumEquiv5_inl, finSumEquiv5_inl]; fin_cases i <;> fin_cases j <;> simp [w, B, g, h00]
    · rw [finSumEquiv5_inl, finSumEquiv5_inr]; fin_cases i <;> fin_cases j <;> simp [B, g]
    · rw [finSumEquiv5_inr, finSumEquiv5_inl]; fin_cases i <;> fin_cases j <;> simp [B, g]
    · rw [finSumEquiv5_inr, finSumEquiv5_inr]; fin_cases i <;> fin_cases j <;> simp [w, B, g]
  refine ⟨hM, ?_⟩
  have hg := (isLorentzianBilin_l5ExBilin hl (ex5dA s) (ex5dYSharp s) (ex5dT s)).symm
  rw [isA3NormalForm_iff_exists_basis_toMatrix g hg]
  have hdim : Module.finrank ℝ (L5ExSharp s) = 5 := finrank_l5Ex _ _ _ _
  revert hdim; generalize Module.finrank ℝ (L5ExSharp s) = n; rintro rfl
  exact ⟨by omega, Bn, fun _ ↦ -ex5dL s, 0, hMn, hGn⟩

/-- `L5ExSharp s` (`s = ±1`) has harmonic curvature (`HasHarmonicCurvature`). -/
theorem hasHarmonicCurvature_l5ExSharp {s : ℝ} (hs : s = 1 ∨ s = -1) :
    HasHarmonicCurvature (l5ExBilin (ex5dL s) (ex5dA s) (ex5dYSharp s) (ex5dT s))
      (isLorentzianBilin_l5ExBilin (ex5dL_pos hs) _ _ _).nondegenerate := by
  have hg := isLorentzianBilin_l5ExBilin (ex5dL_pos hs) (ex5dA s) (ex5dYSharp s) (ex5dT s)
  rw [hasHarmonicCurvature_iff_codazziBracketEq hg.symm]
  obtain ⟨h34, h44, hc1, hc2⟩ := ex5d_sharp_alg_rels hs
  have hl := ex5dL_pos hs
  intro u v w
  rw [codazziBracketEq_def]
  simp only [ricciOp_l5Ex_apply hl, h34, h44, l5ExBilin_apply, L5Ex.val_lie]
  dsimp
  linear_combination
    -(ex5dL s * (u.val 0 * v.val 3 * w.val 4 - u.val 3 * v.val 0 * w.val 4 +
      u.val 0 * v.val 4 * w.val 3 - u.val 4 * v.val 0 * w.val 3)) * hc1 +
    (u.val 0 * v.val 4 * w.val 4 - u.val 4 * v.val 0 * w.val 4) * hc2

/-- `L5ExSharp s` (`s = ±1`) is not Ricci-parallel (`¬ IsRicciParallel`). -/
theorem not_isRicciParallel_l5ExSharp {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ¬ IsRicciParallel (l5ExBilin (ex5dL s) (ex5dA s) (ex5dYSharp s) (ex5dT s))
      (isLorentzianBilin_l5ExBilin (ex5dL_pos hs) _ _ _).nondegenerate := by
  intro hp; have hl := ex5dL_pos hs; have ha := ex5dA_ne_zero hs
  have heq := hp (l5ExH _ _ _ _) (l5ExF _ _ _ _)
  obtain ⟨-, -, -, hF, -⟩ := ricciOp_l5ExSharp_basis hs
  have hval := congrArg (fun x ↦ x.val 2) heq
  rw [hF, leviCivita_l5Ex hl, leviCivita_l5Ex hl, ricciOp_l5Ex_apply hl] at hval
  simp only [L5Ex.val_l5ExLC, l5ExBasis_val] at hval
  dsimp at hval
  have hzero : -(ex5dA s * ex5dL s) = 0 := by linarith
  exact (mul_ne_zero ha hl.ne') (neg_eq_zero.mp hzero)

end Sharp5D

/-! ### 5. Counterexample Disproving Literal `main.tex:1874` (`(2l - 1)(-1 ± √5) / (2l)`) -/

section LiteralCounterexample5D

/-- Carrier using the literal `main.tex:1874` coefficient `ex5dYLit s`. -/
abbrev L5ExLit (s : ℝ) := L5Ex (ex5dL s) (ex5dA s) (ex5dYLit s) (ex5dT s)

private lemma ex5d_lit_alg_rels {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let a := ex5dA s; let l := ex5dL s; let yH := ex5dYLit s; let tH := ex5dT s
    (a + 1) * (a * l + tH) = 2 ∧
    (a ^ 2 * l ^ 2 + 4 * a * l * yH + 2 * l * yH - tH ^ 2) / (2 * l) =
      (5 - s * Real.sqrt 5) / l ∧
    (5 - s * Real.sqrt 5) / l ≠ 0 ∧
    (a * l - 2 * l * yH - 3 * tH = 2 - 2 * s * Real.sqrt 5) := by
  intro a l yH tH
  have hl0 : l ≠ 0 := (ex5dL_pos hs).ne'
  obtain ⟨h34, h44, -, hc2⟩ := ex5d_sharp_alg_rels hs
  have hlt := sqrt5_lt_three; have hgt := sqrt5_gt_two
  have hy_diff : yH = ex5dYSharp s + 2 * a / l := by
    dsimp only [yH, a, l]
    rw [ex5dYLit_def, ex5dYSharp_def, ex5dA_def]; ring
  have ha_sq : a ^ 2 = 1 - a := by linear_combination ex5dA_sq hs
  have h2a : 2 * a = -1 + s * Real.sqrt 5 := by dsimp only [a]; rw [ex5dA_def]; ring
  have hne : 5 - s * Real.sqrt 5 ≠ 0 := by rcases hs with rfl | rfl <;> linarith
  refine ⟨h34, ?_, div_ne_zero hne hl0, ?_⟩
  · rw [hy_diff]; field_simp [hl0]
    linear_combination h44 + 8 * ha_sq - 2 * h2a
  · rw [hy_diff]; field_simp [hl0]
    linear_combination hc2 - 2 * h2a

/-- Counterexample disproving the literal `main.tex:1874` formula `(2l - 1)(-1 ± √5) / (2l)`
for both signs `s = ±1`: `(L5ExLit s, l5ExBilin ...)` is still a Lorentzian Lie algebra, yet
`Ric(eb) = ((5 - s √5) / l) • e + f ≠ f` and `¬ HasHarmonicCurvature`. -/
theorem counterexample_example5d_literal_2l_minus_1 {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let g := l5ExBilin (ex5dL s) (ex5dA s) (ex5dYLit s) (ex5dT s)
    let hg := isLorentzianBilin_l5ExBilin (ex5dL_pos hs) (ex5dA s) (ex5dYLit s) (ex5dT s)
    IsLorentzianBilin g ∧
    ricciOp g hg.nondegenerate (l5ExEb _ _ _ _) =
      ((5 - s * Real.sqrt 5) / ex5dL s) • l5ExE _ _ _ _ + l5ExF _ _ _ _ ∧
    ricciOp g hg.nondegenerate (l5ExEb _ _ _ _) ≠ l5ExF _ _ _ _ ∧
    ¬ HasHarmonicCurvature g hg.nondegenerate := by
  intro g hg
  obtain ⟨h34, h44, h44_ne, hc2⟩ := ex5d_lit_alg_rels hs
  have hl := ex5dL_pos hs
  have hRicEb : ricciOp g hg.nondegenerate (l5ExEb _ _ _ _) =
      ((5 - s * Real.sqrt 5) / ex5dL s) • l5ExE _ _ _ _ + l5ExF _ _ _ _ := by
    rw [ricciOp_l5Ex_apply hl, h34, h44]; ext i
    simp only [L5Ex.val_add, L5Ex.val_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, l5ExBasis_val]
    fin_cases i <;> dsimp
    all_goals norm_num
  have hne : ricciOp g hg.nondegenerate (l5ExEb _ _ _ _) ≠ l5ExF _ _ _ _ := by
    intro heq
    have hc := congrArg (fun x ↦ x.val 2) heq
    rw [hRicEb] at hc
    have hc0 : (5 - s * Real.sqrt 5) / ex5dL s = 0 := by
      simpa [L5Ex.val_add, L5Ex.val_smul, smul_eq_mul, l5ExBasis_val] using hc
    exact h44_ne hc0
  have hnotHarm : ¬ HasHarmonicCurvature g hg.nondegenerate := by
    rw [hasHarmonicCurvature_iff_codazziBracketEq hg.symm]
    intro hcod
    have hH := hcod (l5ExH _ _ _ _) (l5ExEb _ _ _ _) (l5ExEb _ _ _ _)
    rw [codazziBracketEq_def] at hH
    simp only [ricciOp_l5Ex_apply hl, h34, h44, l5ExBilin_apply, L5Ex.val_lie] at hH
    dsimp at hH; simp only [l5ExBasis_val] at hH; norm_num at hH
    have hmul : ex5dA s * ex5dL s * ((5 - s * Real.sqrt 5) / ex5dL s) =
        ex5dA s * (5 - s * Real.sqrt 5) := by field_simp [hl.ne']
    have hpoly : (2 - 2 * s * Real.sqrt 5) + 4 * ex5dA s * (5 - s * Real.sqrt 5) = 0 := by
      linarith [hc2, hmul]
    rw [ex5dA_def] at hpoly
    have h5 := sqrt5_sq; have hlt := sqrt5_lt_three; have hgt := sqrt5_gt_two
    rcases hs with rfl | rfl <;> nlinarith [h5]
  exact ⟨hg, hRicEb, hne, hnotHarm⟩

end LiteralCounterexample5D

end Papers.arxiv_2402_16381
