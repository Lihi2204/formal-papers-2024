module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Ismail Ozkaraca, "The Fibonacci
   Space-Filling Curve", arXiv:2406.05583 (v1), https://arxiv.org/abs/2406.05583v1. Original
   paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SubstitutionTiling
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Golden-Ratio Coordinates and Rectangular Euclidean Grid Patches

Formalization of the golden-integer coordinate ring `ℤ[φ]`, Euclidean 1D/2D coordinate vectors and
box lemmas, and rectangular grid patch constructors (`2×1`, `1×2`, `2×2`) for the Fibonacci tiling
substitutions in `arXiv:2406.05583v1`.

## Main declarations

* `Papers.arxiv_2406_05583.GoldenCoord`, `GoldenCoord.toReal`, `GoldenCoord.mulPhi`,
  `GoldenCoord.mulPhiPow`, `GoldenCoord.phiPow`, `GoldenCoord.toReal_injective`,
  `GoldenCoord.phiPow_succ_fib`.
* `Papers.arxiv_2406_05583.vec1`, `vec2`, `pt1`, `pt2`, `mem_boxSet_vec2_iff`,
  `mem_interior_boxSet_vec2_iff`, `box1_translate`, `box2_translate`, `smul_boxSet_zero_two`.
* `Papers.arxiv_2406_05583.patch2x1`, `patch1x2`, `patch2x2`, and their `mem_*_tiles_iff` and
  `support_*` characterizations.

## Source correspondence

* `main.tex` (`arXiv:2406.05583v1`, Section 2):
  - Grid coordinate algebra `ℤ[φ]` (`φ = (1 + √5)/2`): `GoldenCoord`.
  - Rectangular grid patch combinators used in `μ₂` and `ω`: `patch2x1`, `patch1x2`, `patch2x2`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_05583

open EuclideanGeometry Metric Set
open scoped Pointwise

/-! ### 1. Golden-integer coordinates `ℤ[φ]` -/

/-- Elements of `ℤ[φ]` represented canonically as `intPart + phiPart * φ`. -/
@[ext]
structure GoldenCoord where
  /-- Rational integer coordinate. -/
  intPart : ℤ
  /-- Golden-ratio coefficient. -/
  phiPart : ℤ
  deriving DecidableEq, Repr

namespace GoldenCoord

/-- Real value `a + b * φ` of a `GoldenCoord`. -/
noncomputable def toReal (x : GoldenCoord) : ℝ :=
  (x.intPart : ℝ) + (x.phiPart : ℝ) * Real.goldenRatio

/-- Definitional formula for `GoldenCoord.toReal`. -/
theorem toReal_def (x : GoldenCoord) :
    x.toReal = (x.intPart : ℝ) + (x.phiPart : ℝ) * Real.goldenRatio := by
  rfl

instance instZero : Zero GoldenCoord := ⟨⟨0, 0⟩⟩
instance instOne : One GoldenCoord := ⟨⟨1, 0⟩⟩
instance instAdd : Add GoldenCoord := ⟨fun x y ↦ ⟨x.intPart + y.intPart, x.phiPart + y.phiPart⟩⟩
instance instSub : Sub GoldenCoord := ⟨fun x y ↦ ⟨x.intPart - y.intPart, x.phiPart - y.phiPart⟩⟩
instance instNeg : Neg GoldenCoord := ⟨fun x ↦ ⟨-x.intPart, -x.phiPart⟩⟩

/-- The golden unit `φ = 0 + 1 * φ`. -/
def phi : GoldenCoord := ⟨0, 1⟩

/-- Multiplication by `φ`, using `φ² = 1 + φ`. -/
def mulPhi (x : GoldenCoord) : GoldenCoord :=
  ⟨x.phiPart, x.intPart + x.phiPart⟩

/-- Multiplication by `φ ^ k`. -/
def mulPhiPow : ℕ → GoldenCoord → GoldenCoord
  | 0, x => x
  | k + 1, x => (mulPhiPow k x).mulPhi

/-- Representation of `φ ^ k` in `GoldenCoord`. -/
def phiPow (k : ℕ) : GoldenCoord :=
  mulPhiPow k 1

/-- Scaling a `GoldenCoord` by a natural number `n`. -/
def mulNat (n : ℕ) (x : GoldenCoord) : GoldenCoord :=
  ⟨(n : ℤ) * x.intPart, (n : ℤ) * x.phiPart⟩

@[simp]
theorem zero_intPart : (0 : GoldenCoord).intPart = 0 := by rfl

@[simp]
theorem zero_phiPart : (0 : GoldenCoord).phiPart = 0 := by rfl

@[simp]
theorem one_intPart : (1 : GoldenCoord).intPart = 1 := by rfl

@[simp]
theorem one_phiPart : (1 : GoldenCoord).phiPart = 0 := by rfl

@[simp]
theorem phi_intPart : phi.intPart = 0 := by rfl

@[simp]
theorem phi_phiPart : phi.phiPart = 1 := by rfl

@[simp]
theorem mulPhiPow_zero (x : GoldenCoord) : x.mulPhiPow 0 = x := by rfl

@[simp]
theorem mulPhiPow_succ (k : ℕ) (x : GoldenCoord) :
    x.mulPhiPow (k + 1) = (x.mulPhiPow k).mulPhi := by rfl

@[simp]
theorem toReal_zero : (0 : GoldenCoord).toReal = 0 := by
  simp [toReal_def]

@[simp]
theorem toReal_one : (1 : GoldenCoord).toReal = 1 := by
  simp [toReal_def]

@[simp]
theorem toReal_phi : phi.toReal = Real.goldenRatio := by
  simp [toReal_def]

@[simp]
theorem toReal_add (x y : GoldenCoord) : (x + y).toReal = x.toReal + y.toReal := by
  change ((x.intPart + y.intPart : ℤ) : ℝ) + ((x.phiPart + y.phiPart : ℤ) : ℝ) *
      Real.goldenRatio =
    ((x.intPart : ℝ) + (x.phiPart : ℝ) * Real.goldenRatio) +
      ((y.intPart : ℝ) + (y.phiPart : ℝ) * Real.goldenRatio)
  push_cast
  ring

@[simp]
theorem toReal_sub (x y : GoldenCoord) : (x - y).toReal = x.toReal - y.toReal := by
  change ((x.intPart - y.intPart : ℤ) : ℝ) + ((x.phiPart - y.phiPart : ℤ) : ℝ) *
      Real.goldenRatio =
    ((x.intPart : ℝ) + (x.phiPart : ℝ) * Real.goldenRatio) -
      ((y.intPart : ℝ) + (y.phiPart : ℝ) * Real.goldenRatio)
  push_cast
  ring

@[simp]
theorem toReal_neg (x : GoldenCoord) : (-x).toReal = -x.toReal := by
  change ((-x.intPart : ℤ) : ℝ) + ((-x.phiPart : ℤ) : ℝ) * Real.goldenRatio =
    -((x.intPart : ℝ) + (x.phiPart : ℝ) * Real.goldenRatio)
  push_cast
  ring

@[simp]
theorem toReal_mulPhi (x : GoldenCoord) : x.mulPhi.toReal = x.toReal * Real.goldenRatio := by
  have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
    simpa only [sq] using Real.goldenRatio_sq
  rw [toReal_def, toReal_def, mulPhi]
  dsimp
  push_cast
  linear_combination -(x.phiPart : ℝ) * hsq

@[simp]
theorem toReal_mulPhiPow (k : ℕ) (x : GoldenCoord) :
    (x.mulPhiPow k).toReal = x.toReal * Real.goldenRatio ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [mulPhiPow_succ, toReal_mulPhi, ih, pow_succ]
    ring

@[simp]
theorem toReal_phiPow (k : ℕ) : (phiPow k).toReal = Real.goldenRatio ^ k := by
  simp [phiPow]

@[simp]
theorem toReal_mulNat (n : ℕ) (x : GoldenCoord) :
    (x.mulNat n).toReal = (n : ℝ) * x.toReal := by
  rw [toReal_def, toReal_def, mulNat]
  dsimp
  push_cast
  ring

theorem mulPhiPow_add (k₁ k₂ : ℕ) (x : GoldenCoord) :
    x.mulPhiPow (k₁ + k₂) = (x.mulPhiPow k₁).mulPhiPow k₂ := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    rw [← Nat.add_assoc, mulPhiPow_succ, mulPhiPow_succ, ih]

theorem toReal_injective : Function.Injective toReal := by
  intro x y hxy
  have hdiff : ((x.intPart - y.intPart : ℤ) : ℝ) +
      ((x.phiPart - y.phiPart : ℤ) : ℝ) * Real.goldenRatio = 0 := by
    have h0 : x.toReal - y.toReal = 0 := sub_eq_zero.mpr hxy
    rw [toReal_def, toReal_def] at h0
    push_cast
    linarith
  have hq : x.phiPart = y.phiPart := by
    by_contra hne
    have hne' : ((x.phiPart - y.phiPart : ℤ) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hrat0 : (-((x.intPart - y.intPart : ℤ) : ℝ)) / ((x.phiPart - y.phiPart : ℤ) : ℝ) =
        Real.goldenRatio := by
      rw [div_eq_iff hne']
      linarith
    have hrat : (((-((x.intPart - y.intPart : ℤ) : ℚ)) /
        ((x.phiPart - y.phiPart : ℤ) : ℚ) : ℚ) : ℝ) = Real.goldenRatio := by
      push_cast at hrat0 ⊢
      exact hrat0
    exact Real.goldenRatio_irrational ⟨_, hrat⟩
  have hp : x.intPart = y.intPart := by
    rw [hq, sub_self, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  exact GoldenCoord.ext hp hq

theorem eq_iff_toReal_eq {x y : GoldenCoord} : x = y ↔ x.toReal = y.toReal :=
  ⟨congrArg toReal, fun h ↦ toReal_injective h⟩

theorem phiPow_succ_fib (k : ℕ) :
    phiPow (k + 1) = ⟨(Nat.fib k : ℤ), (Nat.fib (k + 1) : ℤ)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : phiPow (k + 2) = (phiPow (k + 1)).mulPhi := by rfl
    rw [hstep, ih]
    ext <;> simp [mulPhi, Nat.fib_add_two]

end GoldenCoord

/-! ### 2. Coordinate vectors, points, and box/scaling lemmas -/

/-- Coordinate vector in `Fin 1 → ℝ`. -/
def vec1 (x : ℝ) : Fin 1 → ℝ := fun _ ↦ x

@[simp]
theorem vec1_apply (x : ℝ) (i : Fin 1) : vec1 x i = x := by rfl

/-- Coordinate vector in `Fin 2 → ℝ`. -/
def vec2 (x y : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then x else y

@[simp]
theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

@[simp]
theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := by rfl

/-- Point constructor in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def pt1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (vec1 x)

@[simp]
theorem pt1_apply (x : ℝ) (i : Fin 1) : pt1 x i = x :=
  congrFun ((EuclideanSpace.equiv (Fin 1) ℝ).apply_symm_apply (vec1 x)) i

@[simp]
theorem pt1_zero : pt1 0 = 0 := by
  ext i
  simp [Subsingleton.elim i 0]

@[simp]
theorem pt1_add (x y : ℝ) : pt1 x + pt1 y = pt1 (x + y) := by
  ext i; simp

@[simp]
theorem pt1_smul (c x : ℝ) : c • pt1 x = pt1 (c * x) := by
  ext i; simp [smul_eq_mul]

/-- Point constructor in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (vec2 x y)

@[simp]
theorem pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x :=
  congrFun ((EuclideanSpace.equiv (Fin 2) ℝ).apply_symm_apply (vec2 x y)) 0

@[simp]
theorem pt2_apply_one (x y : ℝ) : pt2 x y 1 = y :=
  congrFun ((EuclideanSpace.equiv (Fin 2) ℝ).apply_symm_apply (vec2 x y)) 1

@[simp]
theorem pt2_zero_zero : pt2 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem pt2_add (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ + pt2 x₂ y₂ = pt2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem pt2_sub (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ - pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem pt2_smul (c x y : ℝ) : c • pt2 x y = pt2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> simp [smul_eq_mul]

theorem pt2_injective : Function.Injective (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hx := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  have hy := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
  simp only [pt2_apply_zero, pt2_apply_one] at hx hy
  exact Prod.ext hx hy

/-- Coordinatewise characterization of `boxSet (vec2 a₀ a₁) (vec2 b₀ b₁)`. -/
theorem mem_boxSet_vec2_iff {a₀ a₁ b₀ b₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ boxSet (vec2 a₀ a₁) (vec2 b₀ b₁) ↔ a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ := by
  simp only [mem_boxSet_iff, Fin.forall_fin_two, vec2_zero, vec2_one, Set.mem_Icc]
  tauto

/-- Coordinatewise characterization of `interior (boxSet (vec2 a₀ a₁) (vec2 b₀ b₁))`. -/
theorem mem_interior_boxSet_vec2_iff {a₀ a₁ b₀ b₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior (boxSet (vec2 a₀ a₁) (vec2 b₀ b₁)) ↔
      a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁ := by
  simp only [interior_boxSet, Set.mem_ofPred_eq, Fin.forall_fin_two, vec2_zero, vec2_one,
    Set.mem_Ioo]
  tauto

theorem vec2_lt_vec2 {a₀ a₁ b₀ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    ∀ i : Fin 2, vec2 a₀ a₁ i < vec2 b₀ b₁ i :=
  Fin.forall_fin_two.mpr ⟨h₀, h₁⟩

theorem box1_translate (a w x₀ : ℝ) (hw : 0 < w) {L : Type*} (lbl : L) :
    ((boxTile (fun _ : Fin 1 ↦ show a < a + w by linarith) lbl).translate (pt1 x₀)).support =
      boxSet (vec1 (a + x₀)) (vec1 (a + w + x₀)) := by
  ext z
  simp only [EuclideanTile.support_translate, support_boxTile, Set.mem_image, mem_boxSet_iff,
    Set.mem_Icc, vec1_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hyi := hy i
    simp only [PiLp.add_apply, pt1_apply]
    exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
  · intro hz
    refine ⟨z - pt1 x₀, fun i ↦ ?_, sub_add_cancel z (pt1 x₀)⟩
    have hzi := hz i
    simp only [PiLp.sub_apply, pt1_apply]
    exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩

theorem box2_translate {x₀ y₀ w h : ℝ} (hw : 0 < w) (hh : 0 < h) (sx sy : ℝ)
    {L : Type*} (lbl : L) :
    ((boxTile (vec2_lt_vec2 (by linarith : x₀ < x₀ + w) (by linarith : y₀ < y₀ + h))
        lbl).translate (pt2 sx sy)).support =
      boxSet (vec2 (x₀ + sx) (y₀ + sy)) (vec2 (x₀ + w + sx) (y₀ + h + sy)) := by
  ext z
  simp only [EuclideanTile.support_translate, support_boxTile, Set.mem_image, mem_boxSet_vec2_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [PiLp.add_apply, pt2_apply_zero, pt2_apply_one]
    exact ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2.1],
      by linarith [hu.2.2.2]⟩
  · intro hz
    refine ⟨z - pt2 sx sy, ?_, sub_add_cancel z (pt2 sx sy)⟩
    simp only [PiLp.sub_apply, pt2_apply_zero, pt2_apply_one]
    exact ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1],
      by linarith [hz.2.2.2]⟩

theorem smul_boxSet_zero_two (w h k : ℝ) (hk : 0 < k) :
    k • boxSet (vec2 0 0) (vec2 w h) = boxSet (vec2 0 0) (vec2 (k * w) (k * h)) := by
  ext z
  simp only [Set.mem_smul_set, mem_boxSet_vec2_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hk.le hy.1, mul_le_mul_of_nonneg_left hy.2.1 hk.le,
      mul_nonneg hk.le hy.2.2.1, mul_le_mul_of_nonneg_left hy.2.2.2 hk.le⟩
  · intro hz
    refine ⟨k⁻¹ • z, ?_, smul_inv_smul₀ hk.ne' z⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (inv_nonneg.mpr hk.le) hz.1, (inv_mul_le_iff₀ hk).mpr hz.2.1,
      mul_nonneg (inv_nonneg.mpr hk.le) hz.2.2.1, (inv_mul_le_iff₀ hk).mpr hz.2.2.2⟩

/-! ### 3. Generic 2D rectangular grid patch builders (`2×1`, `1×2`, `2×2`) -/

private lemma tile2_ne_of_sep {L : Type*} {t₁ t₂ : EuclideanTile 2 L}
    {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁)
    (ht₁ : t₁.support = boxSet (vec2 a₀ b₀) (vec2 a₁ b₁))
    (ht₂ : t₂.support = boxSet (vec2 c₀ d₀) (vec2 c₁ d₁))
    (hsep : a₁ ≤ c₀ ∨ c₁ ≤ a₀ ∨ b₁ ≤ d₀ ∨ d₁ ≤ b₀) : t₁ ≠ t₂ := by
  intro heq
  have hmem : pt2 ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) ∈ t₁.support := by
    rw [ht₁, mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [heq, ht₂, mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one] at hmem
  rcases hsep with h | h | h | h <;> linarith

private lemma disjoint_interior_of_sep {L : Type*} {t₁ t₂ : EuclideanTile 2 L}
    {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ}
    (ht₁ : t₁.support = boxSet (vec2 a₀ b₀) (vec2 a₁ b₁))
    (ht₂ : t₂.support = boxSet (vec2 c₀ d₀) (vec2 c₁ d₁))
    (hsep : a₁ ≤ c₀ ∨ c₁ ≤ a₀ ∨ b₁ ≤ d₀ ∨ d₁ ≤ b₀) :
    Disjoint (interior t₁.support) (interior t₂.support) := by
  rw [ht₁, ht₂, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_interior_boxSet_vec2_iff] at hx₁ hx₂
  rcases hsep with h | h | h | h <;> linarith

private lemma union_patch2x1_support {L : Type*} {ts : Finset (EuclideanTile 2 L)}
    {t₁ t₂ : EuclideanTile 2 L} {w₁ w₂ h : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hmem : ∀ t, t ∈ ts ↔ t = t₁ ∨ t = t₂)
    (ht₁ : t₁.support = boxSet (vec2 0 0) (vec2 w₁ h))
    (ht₂ : t₂.support = boxSet (vec2 w₁ 0) (vec2 (w₁ + w₂) h)) :
    (⋃ t ∈ ts, t.support) = boxSet (vec2 0 0) (vec2 (w₁ + w₂) h) := by
  ext x
  simp only [Set.mem_iUnion, hmem, mem_boxSet_vec2_iff]
  constructor
  · rintro ⟨t, rfl | rfl, hx⟩
    · rw [ht₁, mem_boxSet_vec2_iff] at hx
      exact ⟨hx.1, by linarith, hx.2.2.1, hx.2.2.2⟩
    · rw [ht₂, mem_boxSet_vec2_iff] at hx
      exact ⟨by linarith, hx.2.1, hx.2.2.1, hx.2.2.2⟩
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    by_cases hsplit : x 0 ≤ w₁
    · refine ⟨t₁, Or.inl rfl, ?_⟩
      rw [ht₁, mem_boxSet_vec2_iff]; exact ⟨hx0, hsplit, hy0, hy1⟩
    · refine ⟨t₂, Or.inr rfl, ?_⟩
      rw [ht₂, mem_boxSet_vec2_iff]; exact ⟨(not_le.mp hsplit).le, hx1, hy0, hy1⟩

private lemma union_patch1x2_support {L : Type*} {ts : Finset (EuclideanTile 2 L)}
    {t₁ t₂ : EuclideanTile 2 L} {w h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hmem : ∀ t, t ∈ ts ↔ t = t₁ ∨ t = t₂)
    (ht₁ : t₁.support = boxSet (vec2 0 0) (vec2 w h₁))
    (ht₂ : t₂.support = boxSet (vec2 0 h₁) (vec2 w (h₁ + h₂))) :
    (⋃ t ∈ ts, t.support) = boxSet (vec2 0 0) (vec2 w (h₁ + h₂)) := by
  ext x
  simp only [Set.mem_iUnion, hmem, mem_boxSet_vec2_iff]
  constructor
  · rintro ⟨t, rfl | rfl, hx⟩
    · rw [ht₁, mem_boxSet_vec2_iff] at hx
      exact ⟨hx.1, hx.2.1, hx.2.2.1, by linarith⟩
    · rw [ht₂, mem_boxSet_vec2_iff] at hx
      exact ⟨hx.1, hx.2.1, by linarith, hx.2.2.2⟩
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    by_cases hsplit : x 1 ≤ h₁
    · refine ⟨t₁, Or.inl rfl, ?_⟩
      rw [ht₁, mem_boxSet_vec2_iff]; exact ⟨hx0, hx1, hy0, hsplit⟩
    · refine ⟨t₂, Or.inr rfl, ?_⟩
      rw [ht₂, mem_boxSet_vec2_iff]; exact ⟨hx0, hx1, (not_le.mp hsplit).le, hy1⟩

private lemma union_patch2x2_support {L : Type*} {ts : Finset (EuclideanTile 2 L)}
    {t₀₀ t₀₁ t₁₀ t₁₁ : EuclideanTile 2 L} {w₁ w₂ h₁ h₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hmem : ∀ t, t ∈ ts ↔ t = t₀₀ ∨ t = t₀₁ ∨ t = t₁₀ ∨ t = t₁₁)
    (ht₀₀ : t₀₀.support = boxSet (vec2 0 0) (vec2 w₁ h₁))
    (ht₀₁ : t₀₁.support = boxSet (vec2 0 h₁) (vec2 w₁ (h₁ + h₂)))
    (ht₁₀ : t₁₀.support = boxSet (vec2 w₁ 0) (vec2 (w₁ + w₂) h₁))
    (ht₁₁ : t₁₁.support = boxSet (vec2 w₁ h₁) (vec2 (w₁ + w₂) (h₁ + h₂))) :
    (⋃ t ∈ ts, t.support) = boxSet (vec2 0 0) (vec2 (w₁ + w₂) (h₁ + h₂)) := by
  ext x
  simp only [Set.mem_iUnion, hmem, mem_boxSet_vec2_iff]
  constructor
  · rintro ⟨t, rfl | rfl | rfl | rfl, hx⟩
    · rw [ht₀₀, mem_boxSet_vec2_iff] at hx; exact ⟨hx.1, by linarith, hx.2.2.1, by linarith⟩
    · rw [ht₀₁, mem_boxSet_vec2_iff] at hx; exact ⟨hx.1, by linarith, by linarith, hx.2.2.2⟩
    · rw [ht₁₀, mem_boxSet_vec2_iff] at hx; exact ⟨by linarith, hx.2.1, hx.2.2.1, by linarith⟩
    · rw [ht₁₁, mem_boxSet_vec2_iff] at hx; exact ⟨by linarith, hx.2.1, by linarith, hx.2.2.2⟩
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    by_cases sx : x 0 ≤ w₁ <;> by_cases sy : x 1 ≤ h₁
    · refine ⟨t₀₀, Or.inl rfl, ?_⟩
      rw [ht₀₀, mem_boxSet_vec2_iff]; exact ⟨hx0, sx, hy0, sy⟩
    · refine ⟨t₀₁, Or.inr (Or.inl rfl), ?_⟩
      rw [ht₀₁, mem_boxSet_vec2_iff]; exact ⟨hx0, sx, (not_le.mp sy).le, hy1⟩
    · refine ⟨t₁₀, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [ht₁₀, mem_boxSet_vec2_iff]; exact ⟨(not_le.mp sx).le, hx1, hy0, sy⟩
    · refine ⟨t₁₁, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [ht₁₁, mem_boxSet_vec2_iff]; exact ⟨(not_le.mp sx).le, hx1, (not_le.mp sy).le, hy1⟩

/-- Horizontal 2-tile rectangular grid patch `[0, w₁ + w₂] × [0, h]`. -/
noncomputable def patch2x1 {L : Type*} (t₁ t₂ : EuclideanTile 2 L)
    {w₁ w₂ h : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hh : 0 < h)
    (ht₁ : t₁.support = boxSet (vec2 0 0) (vec2 w₁ h))
    (ht₂ : t₂.support = boxSet (vec2 w₁ 0) (vec2 (w₁ + w₂) h)) :
    TilePatch 2 L :=
  let hne : t₁ ∉ ({t₂} : Finset (EuclideanTile 2 L)) := by
    rw [Finset.mem_singleton]
    exact tile2_ne_of_sep hw₁ hh ht₁ ht₂ (Or.inl le_rfl)
  let ts : Finset (EuclideanTile 2 L) := Finset.cons t₁ {t₂} hne
  have hmem : ∀ t, t ∈ ts ↔ t = t₁ ∨ t = t₂ := by intro t; simp [ts]
  have hunion := union_patch2x1_support hw₁ hw₂ hmem ht₁ ht₂
  ⟨ts,
   by
     rw [hunion]
     exact TauCeti.nonempty_homeomorph_closedBall_of_convex (convex_boxSet _ _)
       (isCompact_boxSet _ _) (interior_boxSet_nonempty (vec2_lt_vec2 (by linarith) hh)) rfl,
   by
     have hd := disjoint_interior_of_sep ht₁ ht₂ (Or.inl le_rfl)
     intro a ha b hb hab
     rw [Finset.mem_coe, hmem] at ha hb
     rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
     · exact absurd rfl hab
     · exact hd
     · exact hd.symm
     · exact absurd rfl hab⟩

theorem mem_patch2x1_tiles_iff {L : Type*} (t₁ t₂ : EuclideanTile 2 L)
    {w₁ w₂ h : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hh : 0 < h)
    (ht₁ : t₁.support = boxSet (vec2 0 0) (vec2 w₁ h))
    (ht₂ : t₂.support = boxSet (vec2 w₁ 0) (vec2 (w₁ + w₂) h)) (t : EuclideanTile 2 L) :
    t ∈ (patch2x1 t₁ t₂ hw₁ hw₂ hh ht₁ ht₂).tiles ↔ t = t₁ ∨ t = t₂ := by
  simp [patch2x1]

theorem support_patch2x1 {L : Type*} (t₁ t₂ : EuclideanTile 2 L)
    {w₁ w₂ h : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hh : 0 < h)
    (ht₁ : t₁.support = boxSet (vec2 0 0) (vec2 w₁ h))
    (ht₂ : t₂.support = boxSet (vec2 w₁ 0) (vec2 (w₁ + w₂) h)) :
    (patch2x1 t₁ t₂ hw₁ hw₂ hh ht₁ ht₂).support = boxSet (vec2 0 0) (vec2 (w₁ + w₂) h) := by
  rw [TilePatch.support_def]
  exact union_patch2x1_support hw₁ hw₂ (mem_patch2x1_tiles_iff t₁ t₂ hw₁ hw₂ hh ht₁ ht₂) ht₁ ht₂

/-- Vertical 2-tile rectangular grid patch `[0, w] × [0, h₁ + h₂]`. -/
noncomputable def patch1x2 {L : Type*} (t₁ t₂ : EuclideanTile 2 L)
    {w h₁ h₂ : ℝ} (hw : 0 < w) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ht₁ : t₁.support = boxSet (vec2 0 0) (vec2 w h₁))
    (ht₂ : t₂.support = boxSet (vec2 0 h₁) (vec2 w (h₁ + h₂))) :
    TilePatch 2 L :=
  let hne : t₁ ∉ ({t₂} : Finset (EuclideanTile 2 L)) := by
    rw [Finset.mem_singleton]
    exact tile2_ne_of_sep hw hh₁ ht₁ ht₂ (Or.inr (Or.inr (Or.inl le_rfl)))
  let ts : Finset (EuclideanTile 2 L) := Finset.cons t₁ {t₂} hne
  have hmem : ∀ t, t ∈ ts ↔ t = t₁ ∨ t = t₂ := by intro t; simp [ts]
  have hunion := union_patch1x2_support hh₁ hh₂ hmem ht₁ ht₂
  ⟨ts,
   by
     rw [hunion]
     exact TauCeti.nonempty_homeomorph_closedBall_of_convex (convex_boxSet _ _)
       (isCompact_boxSet _ _) (interior_boxSet_nonempty (vec2_lt_vec2 hw (by linarith))) rfl,
   by
     have hd := disjoint_interior_of_sep ht₁ ht₂ (Or.inr (Or.inr (Or.inl le_rfl)))
     intro a ha b hb hab
     rw [Finset.mem_coe, hmem] at ha hb
     rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
     · exact absurd rfl hab
     · exact hd
     · exact hd.symm
     · exact absurd rfl hab⟩

theorem mem_patch1x2_tiles_iff {L : Type*} (t₁ t₂ : EuclideanTile 2 L)
    {w h₁ h₂ : ℝ} (hw : 0 < w) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ht₁ : t₁.support = boxSet (vec2 0 0) (vec2 w h₁))
    (ht₂ : t₂.support = boxSet (vec2 0 h₁) (vec2 w (h₁ + h₂))) (t : EuclideanTile 2 L) :
    t ∈ (patch1x2 t₁ t₂ hw hh₁ hh₂ ht₁ ht₂).tiles ↔ t = t₁ ∨ t = t₂ := by
  simp [patch1x2]

theorem support_patch1x2 {L : Type*} (t₁ t₂ : EuclideanTile 2 L)
    {w h₁ h₂ : ℝ} (hw : 0 < w) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ht₁ : t₁.support = boxSet (vec2 0 0) (vec2 w h₁))
    (ht₂ : t₂.support = boxSet (vec2 0 h₁) (vec2 w (h₁ + h₂))) :
    (patch1x2 t₁ t₂ hw hh₁ hh₂ ht₁ ht₂).support = boxSet (vec2 0 0) (vec2 w (h₁ + h₂)) := by
  rw [TilePatch.support_def]
  exact union_patch1x2_support hh₁ hh₂ (mem_patch1x2_tiles_iff t₁ t₂ hw hh₁ hh₂ ht₁ ht₂) ht₁ ht₂

/-- Four-tile rectangular grid patch `[0, w₁ + w₂] × [0, h₁ + h₂]`. -/
noncomputable def patch2x2 {L : Type*} (t₀₀ t₀₁ t₁₀ t₁₁ : EuclideanTile 2 L)
    {w₁ w₂ h₁ h₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ht₀₀ : t₀₀.support = boxSet (vec2 0 0) (vec2 w₁ h₁))
    (ht₀₁ : t₀₁.support = boxSet (vec2 0 h₁) (vec2 w₁ (h₁ + h₂)))
    (ht₁₀ : t₁₀.support = boxSet (vec2 w₁ 0) (vec2 (w₁ + w₂) h₁))
    (ht₁₁ : t₁₁.support = boxSet (vec2 w₁ h₁) (vec2 (w₁ + w₂) (h₁ + h₂))) :
    TilePatch 2 L :=
  let h₁₀₁₁ : t₁₀ ∉ ({t₁₁} : Finset (EuclideanTile 2 L)) := by
    rw [Finset.mem_singleton]
    exact tile2_ne_of_sep (by linarith) hh₁ ht₁₀ ht₁₁ (Or.inr (Or.inr (Or.inl le_rfl)))
  let h₀₁_not : t₀₁ ∉ Finset.cons t₁₀ {t₁₁} h₁₀₁₁ := by
    simp only [Finset.mem_cons, Finset.mem_singleton, not_or]
    exact ⟨tile2_ne_of_sep hw₁ (by linarith) ht₀₁ ht₁₀ (Or.inl le_rfl),
      tile2_ne_of_sep hw₁ (by linarith) ht₀₁ ht₁₁ (Or.inl le_rfl)⟩
  let h₀₀_not : t₀₀ ∉ Finset.cons t₀₁ (Finset.cons t₁₀ {t₁₁} h₁₀₁₁) h₀₁_not := by
    simp only [Finset.mem_cons, Finset.mem_singleton, not_or]
    exact ⟨tile2_ne_of_sep hw₁ hh₁ ht₀₀ ht₀₁ (Or.inr (Or.inr (Or.inl le_rfl))),
      tile2_ne_of_sep hw₁ hh₁ ht₀₀ ht₁₀ (Or.inl le_rfl),
      tile2_ne_of_sep hw₁ hh₁ ht₀₀ ht₁₁ (Or.inl le_rfl)⟩
  let ts : Finset (EuclideanTile 2 L) :=
    Finset.cons t₀₀ (Finset.cons t₀₁ (Finset.cons t₁₀ {t₁₁} h₁₀₁₁) h₀₁_not) h₀₀_not
  have hmem : ∀ t, t ∈ ts ↔ t = t₀₀ ∨ t = t₀₁ ∨ t = t₁₀ ∨ t = t₁₁ := by
    intro t; simp [ts]
  have hunion := union_patch2x2_support hw₁ hw₂ hh₁ hh₂ hmem ht₀₀ ht₀₁ ht₁₀ ht₁₁
  ⟨ts,
   by
     rw [hunion]
     exact TauCeti.nonempty_homeomorph_closedBall_of_convex (convex_boxSet _ _)
       (isCompact_boxSet _ _)
       (interior_boxSet_nonempty (vec2_lt_vec2 (by linarith) (by linarith))) rfl,
   by
     have d₀₀₀₁ := disjoint_interior_of_sep ht₀₀ ht₀₁ (Or.inr (Or.inr (Or.inl le_rfl)))
     have d₀₀₁₀ := disjoint_interior_of_sep ht₀₀ ht₁₀ (Or.inl le_rfl)
     have d₀₀₁₁ := disjoint_interior_of_sep ht₀₀ ht₁₁ (Or.inl le_rfl)
     have d₀₁₁₀ := disjoint_interior_of_sep ht₀₁ ht₁₀ (Or.inl le_rfl)
     have d₀₁₁₁ := disjoint_interior_of_sep ht₀₁ ht₁₁ (Or.inl le_rfl)
     have d₁₀₁₁ := disjoint_interior_of_sep ht₁₀ ht₁₁ (Or.inr (Or.inr (Or.inl le_rfl)))
     intro a ha b hb hab
     rw [Finset.mem_coe, hmem] at ha hb
     rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
     · exact absurd rfl hab
     · exact d₀₀₀₁
     · exact d₀₀₁₀
     · exact d₀₀₁₁
     · exact d₀₀₀₁.symm
     · exact absurd rfl hab
     · exact d₀₁₁₀
     · exact d₀₁₁₁
     · exact d₀₀₁₀.symm
     · exact d₀₁₁₀.symm
     · exact absurd rfl hab
     · exact d₁₀₁₁
     · exact d₀₀₁₁.symm
     · exact d₀₁₁₁.symm
     · exact d₁₀₁₁.symm
     · exact absurd rfl hab⟩

theorem mem_patch2x2_tiles_iff {L : Type*} (t₀₀ t₀₁ t₁₀ t₁₁ : EuclideanTile 2 L)
    {w₁ w₂ h₁ h₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ht₀₀ : t₀₀.support = boxSet (vec2 0 0) (vec2 w₁ h₁))
    (ht₀₁ : t₀₁.support = boxSet (vec2 0 h₁) (vec2 w₁ (h₁ + h₂)))
    (ht₁₀ : t₁₀.support = boxSet (vec2 w₁ 0) (vec2 (w₁ + w₂) h₁))
    (ht₁₁ : t₁₁.support = boxSet (vec2 w₁ h₁) (vec2 (w₁ + w₂) (h₁ + h₂)))
    (t : EuclideanTile 2 L) :
    t ∈ (patch2x2 t₀₀ t₀₁ t₁₀ t₁₁ hw₁ hw₂ hh₁ hh₂ ht₀₀ ht₀₁ ht₁₀ ht₁₁).tiles ↔
      t = t₀₀ ∨ t = t₀₁ ∨ t = t₁₀ ∨ t = t₁₁ := by
  simp [patch2x2]

theorem support_patch2x2 {L : Type*} (t₀₀ t₀₁ t₁₀ t₁₁ : EuclideanTile 2 L)
    {w₁ w₂ h₁ h₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ht₀₀ : t₀₀.support = boxSet (vec2 0 0) (vec2 w₁ h₁))
    (ht₀₁ : t₀₁.support = boxSet (vec2 0 h₁) (vec2 w₁ (h₁ + h₂)))
    (ht₁₀ : t₁₀.support = boxSet (vec2 w₁ 0) (vec2 (w₁ + w₂) h₁))
    (ht₁₁ : t₁₁.support = boxSet (vec2 w₁ h₁) (vec2 (w₁ + w₂) (h₁ + h₂))) :
    (patch2x2 t₀₀ t₀₁ t₁₀ t₁₁ hw₁ hw₂ hh₁ hh₂ ht₀₀ ht₀₁ ht₁₀ ht₁₁).support =
      boxSet (vec2 0 0) (vec2 (w₁ + w₂) (h₁ + h₂)) := by
  rw [TilePatch.support_def]
  exact union_patch2x2_support hw₁ hw₂ hh₁ hh₂
    (mem_patch2x2_tiles_iff t₀₀ t₀₁ t₁₀ t₁₁ hw₁ hw₂ hh₁ hh₂ ht₀₀ ht₀₁ ht₁₀ ht₁₁)
    ht₀₀ ht₀₁ ht₁₀ ht₁₁

end Papers.arxiv_2406_05583
