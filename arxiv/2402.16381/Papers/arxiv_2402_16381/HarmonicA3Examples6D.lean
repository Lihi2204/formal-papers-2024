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
# Example (Item 2, 6D): Harmonic Curvature of Type `{6, a3, α}`

Formalizes Example item 2 (`main.tex:1889-1921`) of Aberaouze–Boucetta (`arXiv:2402.16381v1`):
1. The 3-dimensional Euclidean Lie algebra family `(h, ⟨·,·⟩)` with orthogonal basis
   `(H, e₁, e₂)`, `⟨H, H⟩ = l > 0`, `⟨e₁, e₁⟩ = ⟨e₂, e₂⟩ = 1`, `[H, e₁] = (l - b) e₁`,
   `[H, e₂] = c e₁ + b e₂`, `[e₁, e₂] = d e₁ + d' e₂`: proves `tr(ad_{e₁}) = tr(ad_{e₂}) = 0`
   forces `d = d' = 0`, computes the exact 3×3 Ricci matrix (noting the `(1,2)/(2,1)` sign
   erratum `(b - l) c / l` vs printed `(l - b) c / l` at `main.tex:1894-1895`), and proves that
   being Einstein forces `c = 0 ∧ b = l / 2` with `α = -l / 2`.
2. Algebraic parameters `a = (-1 ± √3) / 2` and `l = 2 (4√3 ∓ 1) / (3√3 ∓ 1)` for both signs
   `s = ±1`, verifying `l > 0`, `a^2 l + a l - l / 2 = 0`, the trace equation of Theorem
   `\ref{mainbisa3}`, and all `main.tex:1903-1908` bracket coefficients (which are exact).
3. The explicit 6-dimensional Lorentzian Lie algebra family `L6Ex s lam hs` parameterized by
   `(λ : ℝ)` and `s = ±1` on `Fin 6 → ℝ` in basis `(H, e₁, e₂, e, f, eb)`, proving
   `IsLorentzianBilin`, the exact 6×6 Ricci matrix (`IsA3NormalForm`), `HasHarmonicCurvature`,
   and `¬ IsRicciParallel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 1. Three-Dimensional Euclidean Lie Algebra Family `(h, ⟨·,·⟩)` -/

section ThreeDimEuclidean

/-- On any 3-dimensional real Lie algebra with basis `(H, e₁, e₂)` satisfying
`[H, e₁] = (l - b) e₁`, `[H, e₂] = c e₁ + b e₂`, `[e₁, e₂] = d e₁ + d' e₂`,
`tr(ad_{e₁}) = d'` and `tr(ad_{e₂}) = -d`, so `tr(ad_{e₁}) = tr(ad_{e₂}) = 0` forces
`d = 0 ∧ d' = 0` (`main.tex:1890-1891`). -/
theorem h3_trace_forces_d_eq_zero {h : Type*} [LieRing h] [LieAlgebra ℝ h]
    (B : Module.Basis (Fin 3) ℝ h) (l b c d d' : ℝ)
    (h01 : ⁅B 0, B 1⁆ = (l - b) • B 1) (h02 : ⁅B 0, B 2⁆ = c • B 1 + b • B 2)
    (h12 : ⁅B 1, B 2⁆ = d • B 1 + d' • B 2) :
    LinearMap.trace ℝ h (LieAlgebra.ad ℝ h (B 1) : h →ₗ[ℝ] h) = d' ∧
    LinearMap.trace ℝ h (LieAlgebra.ad ℝ h (B 2) : h →ₗ[ℝ] h) = -d ∧
    (LinearMap.trace ℝ h (LieAlgebra.ad ℝ h (B 1) : h →ₗ[ℝ] h) = 0 ∧
      LinearMap.trace ℝ h (LieAlgebra.ad ℝ h (B 2) : h →ₗ[ℝ] h) = 0 → d = 0 ∧ d' = 0) := by
  have ht1 : LinearMap.trace ℝ h (LieAlgebra.ad ℝ h (B 1) : h →ₗ[ℝ] h) = d' := by
    rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
    change B.repr ⁅B 1, B 0⁆ 0 + B.repr ⁅B 1, B 1⁆ 1 + B.repr ⁅B 1, B 2⁆ 2 = d'
    rw [← lie_skew (B 1) (B 0), h01, lie_self, h12]; simp
  have ht2 : LinearMap.trace ℝ h (LieAlgebra.ad ℝ h (B 2) : h →ₗ[ℝ] h) = -d := by
    rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
    change B.repr ⁅B 2, B 0⁆ 0 + B.repr ⁅B 2, B 1⁆ 1 + B.repr ⁅B 2, B 2⁆ 2 = -d
    rw [← lie_skew (B 2) (B 0), ← lie_skew (B 2) (B 1), h02, h12, lie_self]; simp
  exact ⟨ht1, ht2, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Carrier of the 3-dimensional real Lie algebra `h` with `[H, e₁] = (l - b) e₁`,
`[H, e₂] = c e₁ + b e₂`, `[e₁, e₂] = 0`, modeled on `Fin 3 → ℝ` in basis `(H, e₁, e₂)`. -/
@[ext] structure H3Ex (l b c : ℝ) where
  /-- Underlying coordinate vector `(u_H, u_{e₁}, u_{e₂})`. -/
  val : Fin 3 → ℝ

instance (l b c : ℝ) : AddCommGroup (H3Ex l b c) where
  zero := ⟨0⟩; add u v := ⟨u.val + v.val⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul z u := ⟨z • u.val⟩
  add_assoc _ _ _ := H3Ex.ext (add_assoc _ _ _); zero_add _ := H3Ex.ext (zero_add _)
  add_zero _ := H3Ex.ext (add_zero _); neg_add_cancel _ := H3Ex.ext (neg_add_cancel _)
  add_comm _ _ := H3Ex.ext (add_comm _ _); sub_eq_add_neg _ _ := H3Ex.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := H3Ex.ext (zero_smul _ _); nsmul_succ n u := H3Ex.ext (succ_nsmul u.val n)
  zsmul_zero' _ := H3Ex.ext (zero_smul _ _)
  zsmul_succ' n u := H3Ex.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := H3Ex.ext (SubNegMonoid.zsmul_neg' n u.val)

instance (l b c : ℝ) : Module ℝ (H3Ex l b c) where
  smul r u := ⟨r • u.val⟩; one_smul _ := H3Ex.ext (one_smul _ _)
  mul_smul _ _ _ := H3Ex.ext (mul_smul _ _ _); smul_zero _ := H3Ex.ext (smul_zero _)
  smul_add _ _ _ := H3Ex.ext (smul_add _ _ _); add_smul _ _ _ := H3Ex.ext (add_smul _ _ _)
  zero_smul _ := H3Ex.ext (zero_smul _ _)

@[simp] theorem H3Ex.val_zero (l b c : ℝ) : (0 : H3Ex l b c).val = 0 := by rfl
@[simp] theorem H3Ex.val_add {l b c : ℝ} (u v : H3Ex l b c) :
    (u + v).val = u.val + v.val := by rfl
@[simp] theorem H3Ex.val_neg {l b c : ℝ} (u : H3Ex l b c) : (-u).val = -u.val := by rfl
@[simp] theorem H3Ex.val_sub {l b c : ℝ} (u v : H3Ex l b c) :
    (u - v).val = u.val - v.val := by rfl
@[simp] theorem H3Ex.val_smul {l b c : ℝ} (r : ℝ) (u : H3Ex l b c) :
    (r • u).val = r • u.val := by rfl

/-- Linear equivalence `H3Ex l b c ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
def h3ExLinearEquiv (l b c : ℝ) : H3Ex l b c ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := H3Ex.val; invFun := H3Ex.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

instance (l b c : ℝ) : FiniteDimensional ℝ (H3Ex l b c) :=
  Module.Finite.equiv (h3ExLinearEquiv l b c).symm

/-- Lie bracket on `H3Ex l b c`: `[H, e₁] = (l - b) e₁`, `[H, e₂] = c e₁ + b e₂`. -/
def h3ExBracket (l b c : ℝ) (u v : H3Ex l b c) : H3Ex l b c :=
  ⟨![0, (l - b) * (u.val 0 * v.val 1 - u.val 1 * v.val 0) +
      c * (u.val 0 * v.val 2 - u.val 2 * v.val 0), b * (u.val 0 * v.val 2 - u.val 2 * v.val 0)]⟩

instance (l b c : ℝ) : LieRing (H3Ex l b c) where
  bracket := h3ExBracket l b c
  add_lie u v w := by
    ext i; simp only [h3ExBracket, H3Ex.val_add, Pi.add_apply]; fin_cases i <;> (dsimp; ring)
  lie_add u v w := by
    ext i; simp only [h3ExBracket, H3Ex.val_add, Pi.add_apply]; fin_cases i <;> (dsimp; ring)
  lie_self u := by
    ext i; simp only [h3ExBracket, H3Ex.val_zero, Pi.zero_apply]; fin_cases i <;> dsimp
    all_goals ring
  leibniz_lie u v w := by
    ext i; simp only [h3ExBracket, H3Ex.val_add, Pi.add_apply]; fin_cases i <;> (dsimp; ring)

@[simp] theorem H3Ex.val_lie {l b c : ℝ} (u v : H3Ex l b c) (i : Fin 3) :
    ⁅u, v⁆.val i = ![0, (l - b) * (u.val 0 * v.val 1 - u.val 1 * v.val 0) +
      c * (u.val 0 * v.val 2 - u.val 2 * v.val 0),
      b * (u.val 0 * v.val 2 - u.val 2 * v.val 0)] i := by rfl

instance (l b c : ℝ) : LieAlgebra ℝ (H3Ex l b c) where
  lie_smul r u v := by
    ext i; simp only [H3Ex.val_lie, H3Ex.val_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> (dsimp; ring)

/-- Standard basis `(H, e₁, e₂)` of `H3Ex l b c`. -/
def h3ExBasis (l b c : ℝ) : Module.Basis (Fin 3) ℝ (H3Ex l b c) :=
  (Pi.basisFun ℝ (Fin 3)).map (h3ExLinearEquiv l b c).symm

/-- Basis element `H` (index `0`) of `H3Ex l b c`. -/
abbrev h3ExH (l b c : ℝ) : H3Ex l b c := h3ExBasis l b c 0
/-- Basis element `e₁` (index `1`) of `H3Ex l b c`. -/
abbrev h3ExE1 (l b c : ℝ) : H3Ex l b c := h3ExBasis l b c 1
/-- Basis element `e₂` (index `2`) of `H3Ex l b c`. -/
abbrev h3ExE2 (l b c : ℝ) : H3Ex l b c := h3ExBasis l b c 2

@[simp] theorem h3ExBasis_val (l b c : ℝ) (k i : Fin 3) :
    (h3ExBasis l b c k).val i = if i = k then 1 else 0 := by
  simp [h3ExBasis, h3ExLinearEquiv, Pi.single_apply, eq_comm]

private theorem h3ExBasis_repr (l b c : ℝ) (x : H3Ex l b c) (i : Fin 3) :
    (h3ExBasis l b c).repr x i = x.val i := by simp [h3ExBasis, h3ExLinearEquiv]

/-- Defining brackets of `H3Ex l b c` (`main.tex:1890`). -/
theorem h3Ex_brackets (l b c : ℝ) :
    ⁅h3ExH l b c, h3ExE1 l b c⁆ = (l - b) • h3ExE1 l b c ∧
    ⁅h3ExH l b c, h3ExE2 l b c⁆ = c • h3ExE1 l b c + b • h3ExE2 l b c ∧
    ⁅h3ExE1 l b c, h3ExE2 l b c⁆ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    ext i
    simp only [H3Ex.val_add, H3Ex.val_smul, H3Ex.val_zero, H3Ex.val_lie, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, h3ExBasis_val]
    fin_cases i <;> dsimp; all_goals norm_num)

/-- Orthogonal Euclidean bilinear form `⟨H,H⟩ = l`, `⟨e₁,e₁⟩ = ⟨e₂,e₂⟩ = 1` on `H3Ex l b c`. -/
def h3ExBilin (l b c : ℝ) : LinearMap.BilinForm ℝ (H3Ex l b c) :=
  LinearMap.mk₂ ℝ (fun u v ↦ l * u.val 0 * v.val 0 + u.val 1 * v.val 1 + u.val 2 * v.val 2)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp] theorem h3ExBilin_apply {l b c : ℝ} (u v : H3Ex l b c) :
    h3ExBilin l b c u v =
      l * u.val 0 * v.val 0 + u.val 1 * v.val 1 + u.val 2 * v.val 2 := by rfl

/-- For `l > 0`, `h3ExBilin l b c` is a Euclidean bilinear form on `H3Ex l b c`. -/
theorem isEuclideanBilin_h3ExBilin {l : ℝ} (hl : 0 < l) (b c : ℝ) :
    IsEuclideanBilin (h3ExBilin l b c) := by
  rw [isEuclideanBilin_iff]; refine ⟨⟨fun u v ↦ by simp; ring⟩, fun u hu ↦ ?_⟩
  rw [h3ExBilin_apply]
  have h012 : u.val 0 ≠ 0 ∨ u.val 1 ≠ 0 ∨ u.val 2 ≠ 0 := by
    by_contra! h; apply hu; ext i; fin_cases i <;> simp [h]
  rcases h012 with h0 | h1 | h2
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.val 1), sq_nonneg (u.val 2)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.val 0), sq_nonneg (u.val 2)]
  · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (u.val 0), sq_nonneg (u.val 1)]

/-- `tr(ad_u^h) = ⟨H, u⟩` on `H3Ex l b c`. -/
theorem trace_ad_h3Ex (l b c : ℝ) (u : H3Ex l b c) :
    LinearMap.trace ℝ (H3Ex l b c) (LieAlgebra.ad ℝ (H3Ex l b c) u : H3Ex l b c →ₗ[ℝ] _) =
      h3ExBilin l b c (h3ExH l b c) u := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (h3ExBasis l b c), Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
  change (h3ExBasis l b c).repr ⁅u, h3ExH l b c⁆ 0 +
    (h3ExBasis l b c).repr ⁅u, h3ExE1 l b c⁆ 1 +
    (h3ExBasis l b c).repr ⁅u, h3ExE2 l b c⁆ 2 = h3ExBilin l b c (h3ExH l b c) u
  rw [h3ExBasis_repr, h3ExBasis_repr, h3ExBasis_repr]; simp; ring

/-- Closed-form Levi-Civita product on `(H3Ex l b c, h3ExBilin l b c)` for `l > 0`. -/
def h3ExLC (l b c : ℝ) (u v : H3Ex l b c) : H3Ex l b c :=
  ⟨![(2 * (l - b) * u.val 1 * v.val 1 + 2 * b * u.val 2 * v.val 2 +
        c * u.val 1 * v.val 2 + c * u.val 2 * v.val 1) / (2 * l),
    ((2 * b - 2 * l) * u.val 1 * v.val 0 + c * u.val 0 * v.val 2 - c * u.val 2 * v.val 0) / 2,
    -(2 * b * u.val 2 * v.val 0 + c * u.val 0 * v.val 1 + c * u.val 1 * v.val 0) / 2]⟩

@[simp] theorem H3Ex.val_h3ExLC (l b c : ℝ) (u v : H3Ex l b c) (i : Fin 3) :
    (h3ExLC l b c u v).val i =
      ![(2 * (l - b) * u.val 1 * v.val 1 + 2 * b * u.val 2 * v.val 2 +
          c * u.val 1 * v.val 2 + c * u.val 2 * v.val 1) / (2 * l),
        ((2 * b - 2 * l) * u.val 1 * v.val 0 + c * u.val 0 * v.val 2 - c * u.val 2 * v.val 0) / 2,
        -(2 * b * u.val 2 * v.val 0 + c * u.val 0 * v.val 1 + c * u.val 1 * v.val 0) / 2] i := by
  rfl

theorem leviCivita_h3Ex {l : ℝ} (hl : 0 < l) (b c : ℝ) (u v : H3Ex l b c) :
    leviCivita (h3ExBilin l b c) (isEuclideanBilin_h3ExBilin hl b c).nondegenerate u v =
      h3ExLC l b c u v := by
  symm; have hl0 : l ≠ 0 := hl.ne'
  exact LieAlgebra.eq_pseudoLeviCivita_of_torsionFree_of_metricCompatible
    (isEuclideanBilin_h3ExBilin hl b c).symm (isEuclideanBilin_h3ExBilin hl b c).nondegenerate
    (h3ExLC l b c)
    (fun x y ↦ by
      ext i; simp only [H3Ex.val_sub, Pi.sub_apply, H3Ex.val_h3ExLC, H3Ex.val_lie]
      fin_cases i <;> (dsimp; field_simp [hl0]; ring))
    (fun x y z ↦ by simp only [h3ExBilin_apply, H3Ex.val_h3ExLC]; dsimp; field_simp [hl0]; ring)
    u v

/-- Exact Ricci bilinear form on `(H3Ex l b c, h3ExBilin l b c)` for `l > 0`. -/
theorem ricciBilin_h3Ex {l : ℝ} (hl : 0 < l) (b c : ℝ) (u v : H3Ex l b c) :
    ricciBilin (h3ExBilin l b c) (isEuclideanBilin_h3ExBilin hl b c).nondegenerate u v =
      ((-4 * b ^ 2 + 4 * b * l - c ^ 2 - 2 * l ^ 2) / 2) * (u.val 0 * v.val 0) +
      ((2 * b * l + c ^ 2 - 2 * l ^ 2) / (2 * l)) * (u.val 1 * v.val 1) +
      (-(2 * l * b + c ^ 2) / (2 * l)) * (u.val 2 * v.val 2) +
      ((b - l) * c / l) * (u.val 1 * v.val 2 + u.val 2 * v.val 1) := by
  have hnd := (isEuclideanBilin_h3ExBilin hl b c).nondegenerate; have hl0 : l ≠ 0 := hl.ne'
  rw [ricciBilin_def, LinearMap.trace_eq_matrix_trace ℝ (h3ExBasis l b c), Matrix.trace,
    Fin.sum_univ_three]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.flip_apply]
  change (h3ExBasis l b c).repr (curvOp (h3ExBilin l b c) hnd u (h3ExH l b c) v) 0 +
    (h3ExBasis l b c).repr (curvOp (h3ExBilin l b c) hnd u (h3ExE1 l b c) v) 1 +
    (h3ExBasis l b c).repr (curvOp (h3ExBilin l b c) hnd u (h3ExE2 l b c) v) 2 = _
  simp only [h3ExBasis_repr, curvOp_apply, leviCivita_h3Ex hl b c, H3Ex.val_sub, Pi.sub_apply,
    H3Ex.val_h3ExLC, H3Ex.val_lie]
  dsimp; simp only [h3ExBasis_val]; norm_num; field_simp [hl0]; ring

/-- Exact Ricci operator action on `(H3Ex l b c, h3ExBilin l b c)` (`l > 0`). -/
theorem ricciOp_h3Ex_apply {l : ℝ} (hl : 0 < l) (b c : ℝ) (u : H3Ex l b c) :
    ricciOp (h3ExBilin l b c) (isEuclideanBilin_h3ExBilin hl b c).nondegenerate u =
      ⟨![((-4 * b ^ 2 + 4 * b * l - c ^ 2 - 2 * l ^ 2) / (2 * l)) * u.val 0,
        ((2 * b * l + c ^ 2 - 2 * l ^ 2) / (2 * l)) * u.val 1 + ((b - l) * c / l) * u.val 2,
        ((b - l) * c / l) * u.val 1 + (-(2 * l * b + c ^ 2) / (2 * l)) * u.val 2]⟩ := by
  refine sub_eq_zero.mp ((isEuclideanBilin_h3ExBilin hl b c).nondegenerate.1 _ fun v ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, apply_ricciOp, ricciBilin_h3Ex hl]
  simp only [h3ExBilin_apply]; dsimp; field_simp [hl.ne']; ring

/-- Exact 3×3 matrix of `Ric_h` in basis `(H, e₁, e₂)` (repairing the `(1,2)/(2,1)` sign in
`main.tex:1892-1896`). -/
theorem ricciOp_h3Ex_matrix {l : ℝ} (hl : 0 < l) (b c : ℝ) :
    LinearMap.toMatrix (h3ExBasis l b c) (h3ExBasis l b c)
        (ricciOp (h3ExBilin l b c) (isEuclideanBilin_h3ExBilin hl b c).nondegenerate) =
      Matrix.of
        ![![(-4 * b ^ 2 + 4 * b * l - c ^ 2 - 2 * l ^ 2) / (2 * l), 0, 0],
          ![0, (2 * b * l + c ^ 2 - 2 * l ^ 2) / (2 * l), (b - l) * c / l],
          ![0, (b - l) * c / l, -(2 * l * b + c ^ 2) / (2 * l)]] := by
  ext i j; rw [LinearMap.toMatrix_apply, h3ExBasis_repr, ricciOp_h3Ex_apply hl]
  fin_cases i <;> fin_cases j <;> simp

/-- Erratum witness for `main.tex:1894-1895`: the `(1,2)` and `(2,1)` entries of `Ric_h` equal
`(b - l) * c / l = -((l - b) / l) * c`, differing in sign from the printed `(l - b) * c / l`
whenever `c ≠ 0` and `b ≠ l` (e.g. `l = 2, b = 1, c = 1`, where `(Ric_h)_{1,2} = -1/2 ≠ 1/2`). -/
theorem erratum_h3Ex_ricci_offdiag :
    (∀ {l b c : ℝ} (hl : 0 < l), c ≠ 0 → b ≠ l →
      let hnd := (isEuclideanBilin_h3ExBilin hl b c).nondegenerate
      LinearMap.toMatrix (h3ExBasis l b c) (h3ExBasis l b c)
        (ricciOp (h3ExBilin l b c) hnd) 1 2 = -((l - b) / l * c) ∧
      LinearMap.toMatrix (h3ExBasis l b c) (h3ExBasis l b c)
        (ricciOp (h3ExBilin l b c) hnd) 1 2 ≠ (l - b) / l * c) ∧
    (let hnd := (isEuclideanBilin_h3ExBilin (by norm_num : (0 : ℝ) < 2) 1 1).nondegenerate
     LinearMap.toMatrix (h3ExBasis 2 1 1) (h3ExBasis 2 1 1)
       (ricciOp (h3ExBilin 2 1 1) hnd) 1 2 = -1 / 2 ∧
     (-1 / 2 : ℝ) ≠ (2 - 1) / 2 * 1) := by
  refine ⟨fun {l b c} hl hc hb ↦ ?_, ?_⟩
  · dsimp only; rw [ricciOp_h3Ex_matrix hl b c]; refine ⟨by simp; ring, fun heq ↦ ?_⟩
    have h12 : (b - l) * c / l = (l - b) / l * c := by simpa using heq
    have := congrArg (l * ·) h12; field_simp [hl.ne'] at this; exact hb (by linarith)
  · dsimp only; rw [ricciOp_h3Ex_matrix (by norm_num : (0 : ℝ) < 2) 1 1]; norm_num

/-- `(H3Ex l b c, h3ExBilin l b c)` (`l > 0`) is `α`-Einstein iff `c = 0`, `b = l / 2`, and
`α = -l / 2` (`main.tex:1897`). -/
theorem isEinsteinLieAlgebra_h3Ex_iff {l : ℝ} (hl : 0 < l) (b c α : ℝ) :
    IsEinsteinLieAlgebra (h3ExBilin l b c) (isEuclideanBilin_h3ExBilin hl b c).nondegenerate α ↔
      c = 0 ∧ b = l / 2 ∧ α = -l / 2 := by
  rw [isEinsteinLieAlgebra_iff]; have hl0 : l ≠ 0 := hl.ne'; constructor
  · intro hE
    have he1 := congrArg (·.val) (LinearMap.congr_fun hE (h3ExE1 l b c))
    have he2 := congrArg (·.val) (LinearMap.congr_fun hE (h3ExE2 l b c))
    rw [ricciOp_h3Ex_apply hl] at he1 he2
    have h12 : (b - l) * c / l = 0 := by simpa using congrFun he1 2
    have h11 : (2 * b * l + c ^ 2 - 2 * l ^ 2) / (2 * l) = α := by simpa using congrFun he1 1
    have h22 : -(2 * l * b + c ^ 2) / (2 * l) = α := by simpa using congrFun he2 2
    have hbc : b = l ∨ c = 0 := (div_eq_zero_iff.mp h12).elim
      (fun h ↦ (mul_eq_zero.mp h).imp_left sub_eq_zero.mp) (fun h ↦ absurd h hl0)
    have hc0 : c = 0 := by
      rcases hbc with hbl | hc
      · rw [hbl] at h11 h22; field_simp [hl0] at h11 h22
        have : 2 * c ^ 2 + 2 * l ^ 2 = 0 := by linarith
        nlinarith [sq_nonneg c, sq_pos_of_ne_zero hl0]
      · exact hc
    subst hc0; field_simp [hl0] at h11 h22
    have hb : b = l / 2 := by
      have h0 : l * (2 * b - l) = 0 := by linarith
      linarith [sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hl0)]
    refine ⟨rfl, hb, ?_⟩; rw [hb] at h22
    have h0 : l * (2 * α + l) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left hl0]
  · rintro ⟨rfl, rfl, rfl⟩; ext u i; rw [ricciOp_h3Ex_apply hl]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, H3Ex.val_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> (dsimp; field_simp [hl0]; ring)

end ThreeDimEuclidean

/-! ### 2. Algebraic Parameters for the 6D Example (`s = ±1`) -/

section Parameters6D

/-- Root parameter `a = (-1 + s √3) / 2` solving `a^2 + a - 1/2 = 0` for `s ∈ {1, -1}`. -/
def ex6dA (s : ℝ) : ℝ := (-1 + s * Real.sqrt 3) / 2
/-- Metric parameter `l = 2 (4√3 - s) / (3√3 - s)` (`main.tex:1898`). -/
def ex6dL (s : ℝ) : ℝ := 2 * (4 * Real.sqrt 3 - s) / (3 * Real.sqrt 3 - s)
/-- `[eb, H]` `e`-coefficient `(2l - 6)(-1 + s √3) / l` (`main.tex:1907`). -/
def ex6dY (s : ℝ) : ℝ := (2 * ex6dL s - 6) * (-1 + s * Real.sqrt 3) / ex6dL s
/-- `[eb, H]` `f`-coefficient `(4 - l)(-1 + s √3) / 2` (`main.tex:1907`). -/
def ex6dT (s : ℝ) : ℝ := (4 - ex6dL s) * (-1 + s * Real.sqrt 3) / 2
/-- Ratio `(4 - l) / l` appearing in `[eb, e₁], [eb, e₂]` (`main.tex:1904-1905`). -/
def ex6dBp (s : ℝ) : ℝ := (4 - ex6dL s) / ex6dL s

theorem ex6dA_def (s : ℝ) : ex6dA s = (-1 + s * Real.sqrt 3) / 2 := by rfl
theorem ex6dL_def (s : ℝ) : ex6dL s = 2 * (4 * Real.sqrt 3 - s) / (3 * Real.sqrt 3 - s) := by rfl
theorem ex6dY_def (s : ℝ) :
    ex6dY s = (2 * ex6dL s - 6) * (-1 + s * Real.sqrt 3) / ex6dL s := by rfl
theorem ex6dT_def (s : ℝ) : ex6dT s = (4 - ex6dL s) * (-1 + s * Real.sqrt 3) / 2 := by rfl
theorem ex6dBp_def (s : ℝ) : ex6dBp s = (4 - ex6dL s) / ex6dL s := by rfl

private lemma sqrt3_gt_one : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
private lemma sqrt3_lt_two : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, sqrt3_sq]

/-- Simplified rationalized form `l = (35 + s √3) / 13` for `s ∈ {1, -1}`. -/
theorem ex6dL_eq {s : ℝ} (hs : s = 1 ∨ s = -1) : ex6dL s = (35 + s * Real.sqrt 3) / 13 := by
  have h3 := sqrt3_sq; have hgt := sqrt3_gt_one
  have hden : 3 * Real.sqrt 3 - s ≠ 0 := by rcases hs with rfl | rfl <;> linarith
  rw [ex6dL_def, div_eq_div_iff hden (by norm_num)]; rcases hs with rfl | rfl <;> nlinarith [h3]

/-- Positivity `0 < ex6dL s` for `s ∈ {1, -1}`. -/
theorem ex6dL_pos {s : ℝ} (hs : s = 1 ∨ s = -1) : 0 < ex6dL s := by
  have hgt := sqrt3_gt_one; have hlt := sqrt3_lt_two
  rw [ex6dL_eq hs]; rcases hs with rfl | rfl <;> linarith

/-- Quadratic identity `a^2 + a - 1/2 = 0` for `s ∈ {1, -1}`. -/
theorem ex6dA_sq {s : ℝ} (hs : s = 1 ∨ s = -1) : ex6dA s ^ 2 + ex6dA s - 1 / 2 = 0 := by
  have h3 := sqrt3_sq; rw [ex6dA_def]; rcases hs with rfl | rfl <;> nlinarith [h3]

/-- `ex6dA s ≠ 0` for `s ∈ {1, -1}`. -/
theorem ex6dA_ne_zero {s : ℝ} (hs : s = 1 ∨ s = -1) : ex6dA s ≠ 0 := fun h ↦ by
  have hsq := ex6dA_sq hs; rw [h] at hsq; norm_num at hsq

/-- `a^2 l + a l - l / 2 = 0` (`main.tex:1897`). -/
theorem ex6d_param_quad {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ex6dA s ^ 2 * ex6dL s + ex6dA s * ex6dL s - ex6dL s / 2 = 0 := by
  linear_combination ex6dL s * ex6dA_sq hs

/-- Trace equation `tr(ad_{aH}^h) = -(5 / (2(-l/2))) |aH|^2 - 3 ⟨aH, aH⟩ + 3/2`
(`main.tex:1897`) for `s ∈ {1, -1}`. -/
theorem ex6d_trace_eq {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let a := ex6dA s; let l := ex6dL s
    a * l = -(5 / (2 * (-l / 2))) * (a ^ 2 * l) - 3 * (a ^ 2 * l) + 3 / 2 := by
  intro a l; dsimp only [a, l]; rw [ex6dL_eq hs, ex6dA_def]
  rcases hs with rfl | rfl
  · have hnz : 35 + Real.sqrt 3 ≠ 0 := by have := sqrt3_gt_one; linarith
    simp only [one_mul]; field_simp [hnz]; ring_nf; simp only [sqrt3_sq, sqrt3_cube]; ring
  · have hnz : 35 - Real.sqrt 3 ≠ 0 := by have := sqrt3_lt_two; linarith
    simp only [neg_one_mul, ← sub_eq_add_neg]; field_simp [hnz]
    ring_nf; simp only [sqrt3_sq, sqrt3_cube]; ring

/-- Trace identity of Theorem `\ref{mainbisa3}` evaluated on `X = U = a • H` in
`(H3Ex (ex6dL s) (ex6dL s / 2) 0, h3ExBilin ...)`. -/
theorem ex6d_trace_ad_aH {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let l := ex6dL s; let X := ex6dA s • h3ExH l (l / 2) 0
    LinearMap.trace ℝ (H3Ex l (l / 2) 0)
        (LieAlgebra.ad ℝ (H3Ex l (l / 2) 0) X : H3Ex l (l / 2) 0 →ₗ[ℝ] _) =
      -(5 / (2 * (-l / 2))) * h3ExBilin l (l / 2) 0 X X -
        3 * h3ExBilin l (l / 2) 0 X X + 3 / 2 := by
  intro l X
  have htr : LinearMap.trace ℝ (H3Ex l (l / 2) 0)
      (LieAlgebra.ad ℝ (H3Ex l (l / 2) 0) X : H3Ex l (l / 2) 0 →ₗ[ℝ] _) = ex6dA s * l := by
    rw [trace_ad_h3Ex]; simp [X]
  have hX : h3ExBilin l (l / 2) 0 X X = ex6dA s ^ 2 * l := by simp [X]; ring
  rw [htr, hX]; exact ex6d_trace_eq hs

private lemma ex6dL_linear_rel {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (6 * ex6dA s + 2) * ex6dL s = 16 * ex6dA s + 6 := by
  have h3 := sqrt3_sq; have hgt := sqrt3_gt_one
  have hden : 3 * Real.sqrt 3 - s ≠ 0 := by rcases hs with rfl | rfl <;> linarith
  rw [ex6dL_def, ex6dA_def]
  have hmul : (3 * Real.sqrt 3 - s) * (2 * (4 * Real.sqrt 3 - s) / (3 * Real.sqrt 3 - s)) =
      2 * (4 * Real.sqrt 3 - s) := mul_div_cancel₀ _ hden
  rcases hs with rfl | rfl <;> nlinarith [hmul, h3]

private lemma ex6d_alg_rels {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let a := ex6dA s; let l := ex6dL s; let yH := ex6dY s; let tH := ex6dT s; let bp := ex6dBp s
    (a + 1) * (a * l + tH) = 2 ∧ a ^ 2 * l ^ 2 + 4 * a * l * yH + 2 * l * yH - tH ^ 2 = 0 ∧
    a * l * bp - tH = 0 ∧ a * l - 4 * a + tH = 0 ∧ a * l - l * yH - 3 * tH = 0 := by
  intro a l yH tH bp; have hl0 : l ≠ 0 := (ex6dL_pos hs).ne'
  have ha2 : -1 + s * Real.sqrt 3 = 2 * a := by dsimp only [a]; rw [ex6dA_def]; ring
  have ht_eq : tH = (4 - l) * a := by dsimp only [tH]; rw [ex6dT_def, ha2]; ring
  have hy_eq : yH = 2 * (2 * l - 6) * a / l := by dsimp only [yH]; rw [ex6dY_def, ha2]; ring
  have hbp_eq : bp = (4 - l) / l := by dsimp only [bp]; rw [ex6dBp_def]
  have hrel : (6 * a + 2) * l = 16 * a + 6 := ex6dL_linear_rel hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ht_eq]; linear_combination 4 * ex6dA_sq hs
  · rw [hy_eq, ht_eq]; field_simp [hl0]; linear_combination 4 * a * hrel
  · rw [hbp_eq, ht_eq]; field_simp [hl0]; ring
  · rw [ht_eq]; ring
  · rw [hy_eq, ht_eq]; field_simp [hl0]; ring

theorem ex6d_jac_eq {s : ℝ} (hs : s = 1 ∨ s = -1) (lam : ℝ) :
    lam * (ex6dA s * ex6dL s * ex6dBp s - ex6dT s) = 0 := by
  obtain ⟨-, -, hjac, -, -⟩ := ex6d_alg_rels hs; rw [hjac, mul_zero]

end Parameters6D

/-! ### 3. Explicit 6-Dimensional Lorentzian Lie Algebra Family `L6Ex s lam hs` -/

section SixDimFamily

/-- Carrier of the 6-dimensional Lorentzian Lie algebra `(L, [·,·])` (`main.tex:1889-1921`)
parameterized by `s ∈ {1, -1}` and `lam : ℝ` on `Fin 6 → ℝ` in basis `(H, e₁, e₂, e, f, eb)`. -/
@[ext] structure L6Ex (s lam : ℝ) (hs : s = 1 ∨ s = -1) where
  /-- Underlying coordinate vector `(u_H, u_{e₁}, u_{e₂}, u_e, u_f, u_{eb})`. -/
  val : Fin 6 → ℝ

instance (s lam : ℝ) (hs : s = 1 ∨ s = -1) : AddCommGroup (L6Ex s lam hs) where
  zero := ⟨0⟩; add u v := ⟨u.val + v.val⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul z u := ⟨z • u.val⟩
  add_assoc _ _ _ := L6Ex.ext (add_assoc _ _ _); zero_add _ := L6Ex.ext (zero_add _)
  add_zero _ := L6Ex.ext (add_zero _); neg_add_cancel _ := L6Ex.ext (neg_add_cancel _)
  add_comm _ _ := L6Ex.ext (add_comm _ _); sub_eq_add_neg _ _ := L6Ex.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := L6Ex.ext (zero_smul _ _); nsmul_succ n u := L6Ex.ext (succ_nsmul u.val n)
  zsmul_zero' _ := L6Ex.ext (zero_smul _ _)
  zsmul_succ' n u := L6Ex.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := L6Ex.ext (SubNegMonoid.zsmul_neg' n u.val)

instance (s lam : ℝ) (hs : s = 1 ∨ s = -1) : Module ℝ (L6Ex s lam hs) where
  smul r u := ⟨r • u.val⟩; one_smul _ := L6Ex.ext (one_smul _ _)
  mul_smul _ _ _ := L6Ex.ext (mul_smul _ _ _); smul_zero _ := L6Ex.ext (smul_zero _)
  smul_add _ _ _ := L6Ex.ext (smul_add _ _ _); add_smul _ _ _ := L6Ex.ext (add_smul _ _ _)
  zero_smul _ := L6Ex.ext (zero_smul _ _)

@[simp] theorem L6Ex.val_zero (s lam : ℝ) (hs : s = 1 ∨ s = -1) :
    (0 : L6Ex s lam hs).val = 0 := by rfl
@[simp] theorem L6Ex.val_add {s lam : ℝ} {hs : s = 1 ∨ s = -1} (u v : L6Ex s lam hs) :
    (u + v).val = u.val + v.val := by rfl
@[simp] theorem L6Ex.val_neg {s lam : ℝ} {hs : s = 1 ∨ s = -1} (u : L6Ex s lam hs) :
    (-u).val = -u.val := by rfl
@[simp] theorem L6Ex.val_sub {s lam : ℝ} {hs : s = 1 ∨ s = -1} (u v : L6Ex s lam hs) :
    (u - v).val = u.val - v.val := by rfl
@[simp] theorem L6Ex.val_smul {s lam : ℝ} {hs : s = 1 ∨ s = -1} (r : ℝ) (u : L6Ex s lam hs) :
    (r • u).val = r • u.val := by rfl

/-- Linear equivalence `L6Ex s lam hs ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
def l6ExLinearEquiv (s lam : ℝ) (hs : s = 1 ∨ s = -1) : L6Ex s lam hs ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := L6Ex.val; invFun := L6Ex.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

instance (s lam : ℝ) (hs : s = 1 ∨ s = -1) : FiniteDimensional ℝ (L6Ex s lam hs) :=
  Module.Finite.equiv (l6ExLinearEquiv s lam hs).symm

/-- Lie bracket on `L6Ex s lam hs` in basis `(H, e₁, e₂, e, f, eb)` (`main.tex:1903-1908`). -/
def l6ExBracket (s lam : ℝ) (hs : s = 1 ∨ s = -1) (u v : L6Ex s lam hs) : L6Ex s lam hs :=
  ⟨![0, (ex6dL s / 2) * (u.val 0 * v.val 1 - u.val 1 * v.val 0) -
      lam * (u.val 4 * v.val 2 - u.val 2 * v.val 4) -
      ex6dBp s * lam * (u.val 5 * v.val 2 - u.val 2 * v.val 5),
    (ex6dL s / 2) * (u.val 0 * v.val 2 - u.val 2 * v.val 0) +
      lam * (u.val 4 * v.val 1 - u.val 1 * v.val 4) +
      ex6dBp s * lam * (u.val 5 * v.val 1 - u.val 1 * v.val 5),
    ex6dA s * ex6dL s *
        (u.val 3 * v.val 0 - u.val 0 * v.val 3 + u.val 4 * v.val 0 - u.val 0 * v.val 4) +
      ex6dY s * (u.val 5 * v.val 0 - u.val 0 * v.val 5),
    ex6dT s * (u.val 5 * v.val 0 - u.val 0 * v.val 5),
    -(ex6dA s * ex6dL s) * (u.val 5 * v.val 0 - u.val 0 * v.val 5)]⟩

instance (s lam : ℝ) (hs : s = 1 ∨ s = -1) : LieRing (L6Ex s lam hs) where
  bracket := l6ExBracket s lam hs
  add_lie u v w := by
    ext i; simp only [l6ExBracket, L6Ex.val_add, Pi.add_apply]; fin_cases i <;> (dsimp; ring)
  lie_add u v w := by
    ext i; simp only [l6ExBracket, L6Ex.val_add, Pi.add_apply]; fin_cases i <;> (dsimp; ring)
  lie_self u := by
    ext i; simp only [l6ExBracket, L6Ex.val_zero, Pi.zero_apply]; fin_cases i <;> dsimp
    all_goals ring
  leibniz_lie u v w := by
    have hjac := ex6d_jac_eq hs lam
    ext i; simp only [l6ExBracket, L6Ex.val_add, Pi.add_apply]; fin_cases i
    · dsimp; ring
    · dsimp; linear_combination -(u.val 0 * v.val 2 * w.val 5 - u.val 0 * v.val 5 * w.val 2 -
        u.val 2 * v.val 0 * w.val 5 + u.val 2 * v.val 5 * w.val 0 +
        u.val 5 * v.val 0 * w.val 2 - u.val 5 * v.val 2 * w.val 0) * hjac
    · dsimp; linear_combination (u.val 0 * v.val 1 * w.val 5 - u.val 0 * v.val 5 * w.val 1 -
        u.val 1 * v.val 0 * w.val 5 + u.val 1 * v.val 5 * w.val 0 +
        u.val 5 * v.val 0 * w.val 1 - u.val 5 * v.val 1 * w.val 0) * hjac
    all_goals (dsimp; ring)

@[simp] theorem L6Ex.val_lie {s lam : ℝ} {hs : s = 1 ∨ s = -1} (u v : L6Ex s lam hs)
    (i : Fin 6) : ⁅u, v⁆.val i =
      ![0, (ex6dL s / 2) * (u.val 0 * v.val 1 - u.val 1 * v.val 0) -
          lam * (u.val 4 * v.val 2 - u.val 2 * v.val 4) -
          ex6dBp s * lam * (u.val 5 * v.val 2 - u.val 2 * v.val 5),
        (ex6dL s / 2) * (u.val 0 * v.val 2 - u.val 2 * v.val 0) +
          lam * (u.val 4 * v.val 1 - u.val 1 * v.val 4) +
          ex6dBp s * lam * (u.val 5 * v.val 1 - u.val 1 * v.val 5),
        ex6dA s * ex6dL s *
            (u.val 3 * v.val 0 - u.val 0 * v.val 3 + u.val 4 * v.val 0 - u.val 0 * v.val 4) +
          ex6dY s * (u.val 5 * v.val 0 - u.val 0 * v.val 5),
        ex6dT s * (u.val 5 * v.val 0 - u.val 0 * v.val 5),
        -(ex6dA s * ex6dL s) * (u.val 5 * v.val 0 - u.val 0 * v.val 5)] i := by rfl

instance (s lam : ℝ) (hs : s = 1 ∨ s = -1) : LieAlgebra ℝ (L6Ex s lam hs) where
  lie_smul r u v := by
    ext i; simp only [L6Ex.val_lie, L6Ex.val_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> (dsimp; ring)

/-- Standard basis `(H, e₁, e₂, e, f, eb)` of `L6Ex s lam hs`. -/
def l6ExBasis (s lam : ℝ) (hs : s = 1 ∨ s = -1) : Module.Basis (Fin 6) ℝ (L6Ex s lam hs) :=
  (Pi.basisFun ℝ (Fin 6)).map (l6ExLinearEquiv s lam hs).symm

/-- Basis element `H` (index `0`) of `L6Ex s lam hs`. -/
abbrev l6ExH (s lam : ℝ) (hs : s = 1 ∨ s = -1) : L6Ex s lam hs := l6ExBasis s lam hs 0
/-- Basis element `e₁` (index `1`) of `L6Ex s lam hs`. -/
abbrev l6ExE1 (s lam : ℝ) (hs : s = 1 ∨ s = -1) : L6Ex s lam hs := l6ExBasis s lam hs 1
/-- Basis element `e₂` (index `2`) of `L6Ex s lam hs`. -/
abbrev l6ExE2 (s lam : ℝ) (hs : s = 1 ∨ s = -1) : L6Ex s lam hs := l6ExBasis s lam hs 2
/-- Basis element `e` (index `3`) of `L6Ex s lam hs`. -/
abbrev l6ExE (s lam : ℝ) (hs : s = 1 ∨ s = -1) : L6Ex s lam hs := l6ExBasis s lam hs 3
/-- Basis element `f` (index `4`) of `L6Ex s lam hs`. -/
abbrev l6ExF (s lam : ℝ) (hs : s = 1 ∨ s = -1) : L6Ex s lam hs := l6ExBasis s lam hs 4
/-- Basis element `eb` (index `5`) of `L6Ex s lam hs`. -/
abbrev l6ExEb (s lam : ℝ) (hs : s = 1 ∨ s = -1) : L6Ex s lam hs := l6ExBasis s lam hs 5

@[simp] theorem l6ExBasis_val (s lam : ℝ) (hs : s = 1 ∨ s = -1) (k i : Fin 6) :
    (l6ExBasis s lam hs k).val i = if i = k then 1 else 0 := by
  simp [l6ExBasis, l6ExLinearEquiv, Pi.single_apply, eq_comm]

private theorem l6ExBasis_repr (s lam : ℝ) (hs : s = 1 ∨ s = -1) (x : L6Ex s lam hs)
    (i : Fin 6) : (l6ExBasis s lam hs).repr x i = x.val i := by
  simp [l6ExBasis, l6ExLinearEquiv]

/-- Dimension of `L6Ex s lam hs` over `ℝ` is `6`. -/
theorem finrank_l6Ex (s lam : ℝ) (hs : s = 1 ∨ s = -1) : Module.finrank ℝ (L6Ex s lam hs) = 6 := by
  rw [(l6ExLinearEquiv s lam hs).finrank_eq, Module.finrank_fin_fun]

/-- Defining bracket relations on `(H, e₁, e₂, e, f, eb)` (`main.tex:1903-1908`). -/
theorem l6Ex_brackets (s lam : ℝ) (hs : s = 1 ∨ s = -1) :
    ⁅l6ExH s lam hs, l6ExE1 s lam hs⁆ = (ex6dL s / 2) • l6ExE1 s lam hs ∧
    ⁅l6ExH s lam hs, l6ExE2 s lam hs⁆ = (ex6dL s / 2) • l6ExE2 s lam hs ∧
    ⁅l6ExEb s lam hs, l6ExE1 s lam hs⁆ = (ex6dBp s * lam) • l6ExE2 s lam hs ∧
    ⁅l6ExF s lam hs, l6ExE1 s lam hs⁆ = lam • l6ExE2 s lam hs ∧
    ⁅l6ExEb s lam hs, l6ExE2 s lam hs⁆ = (-(ex6dBp s * lam)) • l6ExE1 s lam hs ∧
    ⁅l6ExF s lam hs, l6ExE2 s lam hs⁆ = (-lam) • l6ExE1 s lam hs ∧
    ⁅l6ExE s lam hs, l6ExH s lam hs⁆ = (ex6dA s * ex6dL s) • l6ExE s lam hs ∧
    ⁅l6ExF s lam hs, l6ExH s lam hs⁆ = (ex6dA s * ex6dL s) • l6ExE s lam hs ∧
    ⁅l6ExEb s lam hs, l6ExH s lam hs⁆ = ex6dY s • l6ExE s lam hs -
      (ex6dA s * ex6dL s) • l6ExEb s lam hs + ex6dT s • l6ExF s lam hs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    ext i
    simp only [L6Ex.val_add, L6Ex.val_sub, L6Ex.val_smul, L6Ex.val_lie, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, l6ExBasis_val]
    fin_cases i <;> dsimp; all_goals norm_num)

/-- Lorentzian bilinear form on `L6Ex s lam hs`:
`⟨H,H⟩ = l`, `⟨e₁,e₁⟩ = ⟨e₂,e₂⟩ = ⟨f,f⟩ = ⟨e,eb⟩ = 1`. -/
def l6ExBilin (s lam : ℝ) (hs : s = 1 ∨ s = -1) : LinearMap.BilinForm ℝ (L6Ex s lam hs) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ex6dL s * u.val 0 * v.val 0 + u.val 1 * v.val 1 + u.val 2 * v.val 2 +
      u.val 3 * v.val 5 + u.val 4 * v.val 4 + u.val 5 * v.val 3)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp] theorem l6ExBilin_apply {s lam : ℝ} {hs : s = 1 ∨ s = -1} (u v : L6Ex s lam hs) :
    l6ExBilin s lam hs u v = ex6dL s * u.val 0 * v.val 0 + u.val 1 * v.val 1 +
      u.val 2 * v.val 2 + u.val 3 * v.val 5 + u.val 4 * v.val 4 + u.val 5 * v.val 3 := by rfl

/-- `l6ExBilin s lam hs` is a Lorentzian bilinear form for `s ∈ {1, -1}` and all `lam : ℝ`. -/
theorem isLorentzianBilin_l6ExBilin (s lam : ℝ) (hs : s = 1 ∨ s = -1) :
    IsLorentzianBilin (l6ExBilin s lam hs) := by
  have hl := ex6dL_pos hs
  let S : Submodule ℝ (L6Ex s lam hs) :=
    Submodule.span ℝ {l6ExH s lam hs, l6ExE1 s lam hs, l6ExE2 s lam hs, l6ExF s lam hs}
  have hS_eq : ∀ u ∈ S, u.val 3 = 0 ∧ u.val 5 = 0 := fun u hu ↦ by
    refine Submodule.span_induction ?_ ⟨rfl, rfl⟩
      (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨by simp [h1, h3], by simp [h2, h4]⟩)
      (fun r _ _ ⟨h1, h2⟩ ↦ ⟨by simp [h1], by simp [h2]⟩) hu
    rintro x (rfl | rfl | rfl | rfl) <;> simp
  refine isLorentzianBilin_of_hyperbolic_split (l6ExBilin s lam hs) ⟨fun u v ↦ by simp; ring⟩
    (l6ExE s lam hs) (l6ExEb s lam hs) S (by simp) (by simp) (by simp)
    (fun u hu ↦ by simp [(hS_eq u hu).2]) (fun u hu ↦ by simp [(hS_eq u hu).1])
    (fun u hu hne ↦ by
      obtain ⟨h3, h5⟩ := hS_eq u hu
      have hpos : u.val 0 ≠ 0 ∨ u.val 1 ≠ 0 ∨ u.val 2 ≠ 0 ∨ u.val 4 ≠ 0 := by
        by_contra! h; apply hne; ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2.1, h3, h.2.2.2, h5]
      rw [l6ExBilin_apply, h3, h5]
      have hs0 := sq_nonneg (u.val 0); have hs1 := sq_nonneg (u.val 1)
      have hs2 := sq_nonneg (u.val 2); have hs4 := sq_nonneg (u.val 4)
      rcases hpos with h0 | h1 | h2 | h4
      exacts [by nlinarith [sq_pos_of_ne_zero h0], by nlinarith [sq_pos_of_ne_zero h1],
        by nlinarith [sq_pos_of_ne_zero h2], by nlinarith [sq_pos_of_ne_zero h4]])
    (fun v ↦ ⟨v.val 3, v.val 5,
      v.val 0 • l6ExH s lam hs + v.val 1 • l6ExE1 s lam hs +
        v.val 2 • l6ExE2 s lam hs + v.val 4 • l6ExF s lam hs,
      S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp)))
        (S.smul_mem _ (Submodule.subset_span (by simp))))
        (S.smul_mem _ (Submodule.subset_span (by simp))))
        (S.smul_mem _ (Submodule.subset_span (by simp))),
      by ext i; fin_cases i <;> simp⟩)

/-- Closed-form Levi-Civita product on `(L6Ex s lam hs, l6ExBilin s lam hs)`. -/
def l6ExLC (s lam : ℝ) (hs : s = 1 ∨ s = -1) (u v : L6Ex s lam hs) : L6Ex s lam hs :=
  ⟨![(-ex6dA s * ex6dL s * u.val 4 * v.val 5 - ex6dA s * ex6dL s * u.val 5 * v.val 4 +
        ex6dL s * u.val 1 * v.val 1 + ex6dL s * u.val 2 * v.val 2 - ex6dT s * u.val 4 * v.val 5 -
        ex6dT s * u.val 5 * v.val 4 - 2 * u.val 5 * v.val 5 * ex6dY s) / (2 * ex6dL s),
    -(2 * ex6dBp s * lam * u.val 5 * v.val 2 + ex6dL s * u.val 1 * v.val 0 +
        2 * lam * u.val 4 * v.val 2) / 2,
    -(-2 * ex6dBp s * lam * u.val 5 * v.val 1 + ex6dL s * u.val 2 * v.val 0 -
        2 * lam * u.val 4 * v.val 1) / 2,
    -(2 * ex6dA s * ex6dL s * u.val 0 * v.val 3 + ex6dA s * ex6dL s * u.val 0 * v.val 4 -
        ex6dA s * ex6dL s * u.val 4 * v.val 0 - ex6dT s * u.val 0 * v.val 4 -
        ex6dT s * u.val 4 * v.val 0 - 2 * u.val 5 * v.val 0 * ex6dY s) / 2,
    (ex6dA s * ex6dL s * u.val 0 * v.val 5 + ex6dA s * ex6dL s * u.val 5 * v.val 0 -
        ex6dT s * u.val 0 * v.val 5 + ex6dT s * u.val 5 * v.val 0) / 2,
    ex6dA s * ex6dL s * u.val 0 * v.val 5]⟩

@[simp] theorem L6Ex.val_l6ExLC (s lam : ℝ) (hs : s = 1 ∨ s = -1) (u v : L6Ex s lam hs)
    (i : Fin 6) : (l6ExLC s lam hs u v).val i =
      ![(-ex6dA s * ex6dL s * u.val 4 * v.val 5 - ex6dA s * ex6dL s * u.val 5 * v.val 4 +
          ex6dL s * u.val 1 * v.val 1 + ex6dL s * u.val 2 * v.val 2 -
          ex6dT s * u.val 4 * v.val 5 - ex6dT s * u.val 5 * v.val 4 -
          2 * u.val 5 * v.val 5 * ex6dY s) / (2 * ex6dL s),
        -(2 * ex6dBp s * lam * u.val 5 * v.val 2 + ex6dL s * u.val 1 * v.val 0 +
          2 * lam * u.val 4 * v.val 2) / 2,
        -(-2 * ex6dBp s * lam * u.val 5 * v.val 1 + ex6dL s * u.val 2 * v.val 0 -
          2 * lam * u.val 4 * v.val 1) / 2,
        -(2 * ex6dA s * ex6dL s * u.val 0 * v.val 3 + ex6dA s * ex6dL s * u.val 0 * v.val 4 -
          ex6dA s * ex6dL s * u.val 4 * v.val 0 - ex6dT s * u.val 0 * v.val 4 -
          ex6dT s * u.val 4 * v.val 0 - 2 * u.val 5 * v.val 0 * ex6dY s) / 2,
        (ex6dA s * ex6dL s * u.val 0 * v.val 5 + ex6dA s * ex6dL s * u.val 5 * v.val 0 -
          ex6dT s * u.val 0 * v.val 5 + ex6dT s * u.val 5 * v.val 0) / 2,
        ex6dA s * ex6dL s * u.val 0 * v.val 5] i := by rfl

theorem leviCivita_l6Ex (s lam : ℝ) (hs : s = 1 ∨ s = -1) (u v : L6Ex s lam hs) :
    leviCivita (l6ExBilin s lam hs) (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate u v =
      l6ExLC s lam hs u v := by
  symm; have hl0 : ex6dL s ≠ 0 := (ex6dL_pos hs).ne'
  exact LieAlgebra.eq_pseudoLeviCivita_of_torsionFree_of_metricCompatible
    (isLorentzianBilin_l6ExBilin s lam hs).symm
    (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate (l6ExLC s lam hs)
    (fun x y ↦ by
      ext i; simp only [L6Ex.val_sub, Pi.sub_apply, L6Ex.val_l6ExLC, L6Ex.val_lie]
      fin_cases i <;> (dsimp; field_simp [hl0]; ring))
    (fun x y z ↦ by
      simp only [l6ExBilin_apply, L6Ex.val_l6ExLC]; dsimp; field_simp [hl0]; ring) u v

section CurvHelpers
variable (s lam : ℝ) (hs : s = 1 ∨ s = -1) (u v : L6Ex s lam hs)

private lemma curvOp_l6Ex_H : (curvOp (l6ExBilin s lam hs)
    (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate u (l6ExH s lam hs) v).val 0 =
    -(ex6dL s / 4) * (u.val 1 * v.val 1 + u.val 2 * v.val 2) +
    (ex6dA s * (ex6dA s * ex6dL s + ex6dT s) / 2) * (u.val 4 * v.val 5 + u.val 5 * v.val 4) +
    ((ex6dA s * ex6dL s + ex6dT s) * (ex6dA s * ex6dL s - 3 * ex6dT s) +
      8 * ex6dA s * ex6dL s * ex6dY s) / (4 * ex6dL s) * (u.val 5 * v.val 5) := by
  simp only [curvOp_apply, leviCivita_l6Ex s lam hs, L6Ex.val_sub, Pi.sub_apply,
    L6Ex.val_l6ExLC, L6Ex.val_lie]
  dsimp; simp only [l6ExBasis_val]; norm_num; field_simp [(ex6dL_pos hs).ne']; ring

private lemma curvOp_l6Ex_E1 : (curvOp (l6ExBilin s lam hs)
    (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate u (l6ExE1 s lam hs) v).val 1 =
    -(ex6dL s ^ 2 / 4) * u.val 0 * v.val 0 - (ex6dL s / 4) * u.val 2 * v.val 2 +
    ((ex6dA s * ex6dL s + ex6dT s) / 4) * (u.val 4 * v.val 5 + u.val 5 * v.val 4) +
    (ex6dY s / 2) * (u.val 5 * v.val 5) := by
  simp only [curvOp_apply, leviCivita_l6Ex s lam hs, L6Ex.val_sub, Pi.sub_apply,
    L6Ex.val_l6ExLC, L6Ex.val_lie]
  dsimp; simp only [l6ExBasis_val]; norm_num; field_simp [(ex6dL_pos hs).ne']; ring

private lemma curvOp_l6Ex_E2 : (curvOp (l6ExBilin s lam hs)
    (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate u (l6ExE2 s lam hs) v).val 2 =
    -(ex6dL s ^ 2 / 4) * u.val 0 * v.val 0 - (ex6dL s / 4) * u.val 1 * v.val 1 +
    ((ex6dA s * ex6dL s + ex6dT s) / 4) * (u.val 4 * v.val 5 + u.val 5 * v.val 4) +
    (ex6dY s / 2) * (u.val 5 * v.val 5) := by
  simp only [curvOp_apply, leviCivita_l6Ex s lam hs, L6Ex.val_sub, Pi.sub_apply,
    L6Ex.val_l6ExLC, L6Ex.val_lie]
  dsimp; simp only [l6ExBasis_val]; norm_num; field_simp [(ex6dL_pos hs).ne']; ring

private lemma curvOp_l6Ex_E : (curvOp (l6ExBilin s lam hs)
    (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate u (l6ExE s lam hs) v).val 3 = 0 := by
  simp only [curvOp_apply, leviCivita_l6Ex s lam hs, L6Ex.val_sub, Pi.sub_apply,
    L6Ex.val_l6ExLC, L6Ex.val_lie]
  dsimp; simp only [l6ExBasis_val]; norm_num

private lemma curvOp_l6Ex_F : (curvOp (l6ExBilin s lam hs)
    (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate u (l6ExF s lam hs) v).val 4 =
    ((ex6dA s * ex6dL s + ex6dT s) ^ 2 / (4 * ex6dL s)) * (u.val 5 * v.val 5) := by
  simp only [curvOp_apply, leviCivita_l6Ex s lam hs, L6Ex.val_sub, Pi.sub_apply,
    L6Ex.val_l6ExLC, L6Ex.val_lie]
  dsimp; simp only [l6ExBasis_val]; norm_num; field_simp [(ex6dL_pos hs).ne']; ring

private lemma curvOp_l6Ex_Eb : (curvOp (l6ExBilin s lam hs)
    (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate u (l6ExEb s lam hs) v).val 5 = 0 := by
  simp only [curvOp_apply, leviCivita_l6Ex s lam hs, L6Ex.val_sub, Pi.sub_apply,
    L6Ex.val_l6ExLC, L6Ex.val_lie]
  dsimp; simp only [l6ExBasis_val]; norm_num

end CurvHelpers

private lemma ex6d_ricci_c45 {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ex6dA s * (ex6dA s * ex6dL s + ex6dT s) / 2 +
      (ex6dA s * ex6dL s + ex6dT s) / 4 + (ex6dA s * ex6dL s + ex6dT s) / 4 = 1 := by
  obtain ⟨h45, -, -, -, -⟩ := ex6d_alg_rels hs
  linear_combination (1 / 2 : ℝ) * h45

private lemma ex6d_ricci_c55 {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ((ex6dA s * ex6dL s + ex6dT s) * (ex6dA s * ex6dL s - 3 * ex6dT s) +
        8 * ex6dA s * ex6dL s * ex6dY s) / (4 * ex6dL s) +
      ex6dY s / 2 + ex6dY s / 2 +
      (ex6dA s * ex6dL s + ex6dT s) ^ 2 / (4 * ex6dL s) = 0 := by
  obtain ⟨-, h55, -, -, -⟩ := ex6d_alg_rels hs
  have hl0 : ex6dL s ≠ 0 := (ex6dL_pos hs).ne'
  rw [← mul_left_inj' (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hl0)]
  calc
    (((ex6dA s * ex6dL s + ex6dT s) * (ex6dA s * ex6dL s - 3 * ex6dT s) +
        8 * ex6dA s * ex6dL s * ex6dY s) / (4 * ex6dL s) +
      ex6dY s / 2 + ex6dY s / 2 +
      (ex6dA s * ex6dL s + ex6dT s) ^ 2 / (4 * ex6dL s)) * (4 * ex6dL s)
        = 2 * (ex6dA s ^ 2 * ex6dL s ^ 2 + 4 * ex6dA s * ex6dL s * ex6dY s +
            2 * ex6dL s * ex6dY s - ex6dT s ^ 2) := by
          field_simp [hl0]; ring
    _ = 0 * (4 * ex6dL s) := by rw [h55]; ring

/-- Exact Ricci bilinear form on `(L6Ex s lam hs, l6ExBilin s lam hs)`. -/
theorem ricciBilin_l6Ex (s lam : ℝ) (hs : s = 1 ∨ s = -1) (u v : L6Ex s lam hs) :
    ricciBilin (l6ExBilin s lam hs) (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate u v =
      -(ex6dL s ^ 2 / 2) * u.val 0 * v.val 0 - (ex6dL s / 2) * u.val 1 * v.val 1 -
      (ex6dL s / 2) * u.val 2 * v.val 2 + (u.val 4 * v.val 5 + u.val 5 * v.val 4) := by
  rw [ricciBilin_def, LinearMap.trace_eq_matrix_trace ℝ (l6ExBasis s lam hs),
    Matrix.trace, Fin.sum_univ_six]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.flip_apply, l6ExBasis_repr]
  rw [curvOp_l6Ex_H s lam hs u v, curvOp_l6Ex_E1 s lam hs u v, curvOp_l6Ex_E2 s lam hs u v,
    curvOp_l6Ex_E s lam hs u v, curvOp_l6Ex_F s lam hs u v, curvOp_l6Ex_Eb s lam hs u v]
  linear_combination (u.val 4 * v.val 5 + u.val 5 * v.val 4) * ex6d_ricci_c45 hs +
    (u.val 5 * v.val 5) * ex6d_ricci_c55 hs

/-- Exact closed-form Ricci operator on `(L6Ex s lam hs, l6ExBilin s lam hs)`. -/
theorem ricciOp_l6Ex_apply (s lam : ℝ) (hs : s = 1 ∨ s = -1) (u : L6Ex s lam hs) :
    ricciOp (l6ExBilin s lam hs) (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate u =
      ⟨![-(ex6dL s / 2) * u.val 0, -(ex6dL s / 2) * u.val 1, -(ex6dL s / 2) * u.val 2,
        u.val 4, u.val 5, 0]⟩ := by
  refine sub_eq_zero.mp ((isLorentzianBilin_l6ExBilin s lam hs).nondegenerate.1 _ fun v ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, apply_ricciOp, ricciBilin_l6Ex]
  simp only [l6ExBilin_apply]; dsimp; ring

/-- Exact action of `Ric` on `(H, e₁, e₂, e, f, eb)` for `L6Ex s lam hs`. -/
theorem ricciOp_l6Ex_basis (s lam : ℝ) (hs : s = 1 ∨ s = -1) :
    let g := l6ExBilin s lam hs
    let hnd := (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate
    ricciOp g hnd (l6ExH s lam hs) = (-ex6dL s / 2) • l6ExH s lam hs ∧
    ricciOp g hnd (l6ExE1 s lam hs) = (-ex6dL s / 2) • l6ExE1 s lam hs ∧
    ricciOp g hnd (l6ExE2 s lam hs) = (-ex6dL s / 2) • l6ExE2 s lam hs ∧
    ricciOp g hnd (l6ExE s lam hs) = 0 ∧
    ricciOp g hnd (l6ExF s lam hs) = l6ExE s lam hs ∧
    ricciOp g hnd (l6ExEb s lam hs) = l6ExF s lam hs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    rw [ricciOp_l6Ex_apply]; ext i
    simp only [L6Ex.val_smul, L6Ex.val_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      l6ExBasis_val]
    fin_cases i <;> dsimp; all_goals first | norm_num; done | ring)

private lemma finSumEquiv6_inl (i : Fin 3) :
    finSumEquiv (by omega : 3 ≤ 6) (Sum.inl i) = ![0, 1, 2] i := by fin_cases i <;> decide
private lemma finSumEquiv6_inr (i : Fin 3) :
    finSumEquiv (by omega : 3 ≤ 6) (Sum.inr i) = ![3, 4, 5] i := by fin_cases i <;> decide

/-- The Ricci operator matrix of `L6Ex s lam hs` in `(H, e₁, e₂, e, f, eb)` equals
`a3OperatorMatrix (by omega : 3 ≤ 6) (fun _ ↦ -ex6dL s / 2) 0` (`main.tex:1912-1919`), and
normalizing `H ↦ (√l)⁻¹ • H` exhibits `IsA3NormalForm g (ricciOp g hnd)`. -/
theorem ricciOp_l6Ex_normalForm (s lam : ℝ) (hs : s = 1 ∨ s = -1) :
    let g := l6ExBilin s lam hs
    let hnd := (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate
    let B := l6ExBasis s lam hs
    LinearMap.toMatrix B B (ricciOp g hnd) =
      a3OperatorMatrix (by omega : 3 ≤ 6) (fun _ ↦ -ex6dL s / 2) 0 ∧
    IsA3NormalForm g (ricciOp g hnd) := by
  intro g hnd B; have hl := ex6dL_pos hs; let e := finSumEquiv (by omega : 3 ≤ 6)
  have hM : LinearMap.toMatrix B B (ricciOp g hnd) =
      a3OperatorMatrix (by omega : 3 ≤ 6) (fun _ ↦ -ex6dL s / 2) 0 := by
    ext i0 j0; obtain ⟨i, rfl⟩ := e.surjective i0; obtain ⟨j, rfl⟩ := e.surjective j0
    rw [LinearMap.toMatrix_apply, a3OperatorMatrix_apply]
    dsimp only [B, g, hnd]; rw [l6ExBasis_repr, ricciOp_l6Ex_apply]
    rcases i with i | i <;> rcases j with j | j
    · rw [finSumEquiv6_inl, finSumEquiv6_inl]; fin_cases i <;> fin_cases j <;> simp; all_goals ring
    · rw [finSumEquiv6_inl, finSumEquiv6_inr]; fin_cases i <;> fin_cases j <;> simp
    · rw [finSumEquiv6_inr, finSumEquiv6_inl]; fin_cases i <;> fin_cases j <;> simp
    · rw [finSumEquiv6_inr, finSumEquiv6_inr]; fin_cases i <;> fin_cases j <;> simp
  let w : Fin 6 → ℝˣ := fun i ↦
    if i = 0 then Units.mk0 (Real.sqrt (ex6dL s))⁻¹ (by positivity) else 1
  have hw : ∀ i ≠ 0, w i = 1 := fun i hi ↦ by simp [w, hi]
  let Bn := B.unitsSMul w
  have hMn : LinearMap.toMatrix Bn Bn (ricciOp g hnd) =
      a3OperatorMatrix (by omega : 3 ≤ 6) (fun _ ↦ -ex6dL s / 2) 0 := by
    rw [← hM]; ext i0 j0
    simp only [Bn, LinearMap.toMatrix_apply, Module.Basis.repr_unitsSMul,
      Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    dsimp only [B]; rw [l6ExBasis_repr]
    rcases eq_or_ne i0 0 with rfl | hi <;> rcases eq_or_ne j0 0 with rfl | hj
    · simp
    · have h0j : (ricciOp g hnd (l6ExBasis s lam hs j0)).val 0 = 0 := by
        dsimp only [g, hnd]; rw [ricciOp_l6Ex_apply]; simp [l6ExBasis_val, hj.symm]
      rw [h0j, mul_zero, mul_zero]
    · have hi0 : (ricciOp g hnd (l6ExBasis s lam hs 0)).val i0 = 0 := by
        dsimp only [g, hnd]; rw [ricciOp_l6Ex_apply]; fin_cases i0 <;> simp_all
      rw [hi0, mul_zero, mul_zero]
    · simp [hw _ hi, hw _ hj]
  have hGn : LinearMap.toMatrix₂ Bn Bn g = lorentzNull3MetricMatrix (by omega : 3 ≤ 6) := by
    ext i0 j0; obtain ⟨i, rfl⟩ := e.surjective i0; obtain ⟨j, rfl⟩ := e.surjective j0
    rw [LinearMap.toMatrix₂_apply, lorentzNull3MetricMatrix_apply]
    simp only [Bn, Module.Basis.unitsSMul_apply, Units.smul_def, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    rcases i with i | i <;> rcases j with j | j
    · have h00 : (Real.sqrt (ex6dL s))⁻¹ * ((Real.sqrt (ex6dL s))⁻¹ * ex6dL s) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hl.le, inv_mul_cancel₀ hl.ne']
      rw [finSumEquiv6_inl, finSumEquiv6_inl]; fin_cases i <;> fin_cases j <;> simp [w, B, g, h00]
    · rw [finSumEquiv6_inl, finSumEquiv6_inr]; fin_cases i <;> fin_cases j <;> simp [B, g]
    · rw [finSumEquiv6_inr, finSumEquiv6_inl]; fin_cases i <;> fin_cases j <;> simp [B, g]
    · rw [finSumEquiv6_inr, finSumEquiv6_inr]; fin_cases i <;> fin_cases j <;> simp [w, B, g]
  refine ⟨hM, ?_⟩
  rw [isA3NormalForm_iff_exists_basis_toMatrix g (isLorentzianBilin_l6ExBilin s lam hs).symm]
  have hdim : Module.finrank ℝ (L6Ex s lam hs) = 6 := finrank_l6Ex s lam hs
  revert hdim; generalize Module.finrank ℝ (L6Ex s lam hs) = n; rintro rfl
  exact ⟨by omega, Bn, fun _ ↦ -ex6dL s / 2, 0, hMn, hGn⟩

/-- `L6Ex s lam hs` has harmonic curvature (`HasHarmonicCurvature`) for all `lam : ℝ`. -/
theorem hasHarmonicCurvature_l6Ex (s lam : ℝ) (hs : s = 1 ∨ s = -1) :
    HasHarmonicCurvature (l6ExBilin s lam hs)
      (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate := by
  obtain ⟨-, -, -, hc1, hc2⟩ := ex6d_alg_rels hs
  rw [hasHarmonicCurvature_iff_codazziBracketEq (isLorentzianBilin_l6ExBilin s lam hs).symm]
  intro u v w; rw [codazziBracketEq_def]
  simp only [ricciOp_l6Ex_apply, l6ExBilin_apply, L6Ex.val_lie]; dsimp
  linear_combination
    -(ex6dL s / 2 * (u.val 0 * v.val 4 * w.val 5 - u.val 4 * v.val 0 * w.val 5 +
      u.val 0 * v.val 5 * w.val 4 - u.val 5 * v.val 0 * w.val 4)) * hc1 +
    (u.val 0 * v.val 5 * w.val 5 - u.val 5 * v.val 0 * w.val 5) * hc2

/-- `L6Ex s lam hs` is not Ricci-parallel (`¬ IsRicciParallel`) for all `lam : ℝ`. -/
theorem not_isRicciParallel_l6Ex (s lam : ℝ) (hs : s = 1 ∨ s = -1) :
    ¬ IsRicciParallel (l6ExBilin s lam hs)
      (isLorentzianBilin_l6ExBilin s lam hs).nondegenerate := by
  intro hp; have heq := hp (l6ExH s lam hs) (l6ExF s lam hs)
  obtain ⟨-, -, -, -, hF, -⟩ := ricciOp_l6Ex_basis s lam hs
  have hval := congrArg (fun x ↦ x.val 3) heq
  rw [hF, leviCivita_l6Ex, leviCivita_l6Ex, ricciOp_l6Ex_apply] at hval
  simp only [L6Ex.val_l6ExLC, l6ExBasis_val] at hval; dsimp at hval
  have hzero : -(ex6dA s * ex6dL s) = 0 := by linarith
  exact (mul_ne_zero (ex6dA_ne_zero hs) (ex6dL_pos hs).ne') (neg_eq_zero.mp hzero)

end SixDimFamily

end Papers.arxiv_2402_16381
