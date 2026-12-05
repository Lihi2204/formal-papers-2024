module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Gustavo Moreira, Jinghua Xi and
   Yiwei Zhang, "Graphs of continuous but non-affine functions are never self-similar",
   arXiv:2410.12962 (v1), https://arxiv.org/abs/2410.12962v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Self-Similar Planar Sets, Similitudes, Graph Geometry, and Direction Maps

Foundational definitions and API lemmas for the formalization of C. G. Moreira, J. Xi, and Y. Zhang,
*Graphs of continuous but non-affine functions are never self-similar* (`arXiv:2410.12962`):

1. **Contracting similitudes and self-similar sets (`EuclideanSpace ℝ (Fin m)`)**:
   `Papers.arxiv_2410_12962.contractingSimilitude`,
   `Papers.arxiv_2410_12962.IsContractingSimilitude`,
   `Papers.arxiv_2410_12962.similitudeFixedPoint`,
   `Papers.arxiv_2410_12962.IsSelfSimilar`, together with Lipschitz, contraction, composition,
   and Banach fixed-point APIs.
2. **Planar clockwise rotations and rotation similitudes**:
   `Papers.arxiv_2410_12962.planarClockRot`, `Papers.arxiv_2410_12962.IsRotSimilitude`,
   `Papers.arxiv_2410_12962.IsSelfSimilarRot`, matching the clockwise rotation matrix
   $\rho_\theta = \begin{pmatrix} \cos\theta & \sin\theta \\
   -\sin\theta & \cos\theta \end{pmatrix}$.
3. **Word iteration (`List (Fin k)`)**:
   `Papers.arxiv_2410_12962.wordMap` (`S_{i_n} ∘ ... ∘ S_{i_1}`),
   `Papers.arxiv_2410_12962.wordRatio`, `Papers.arxiv_2410_12962.wordOrtho`, and
   `Papers.arxiv_2410_12962.wordClockAngle`.
4. **Function graphs, affine functions, circle arcs, oscillation, rectangles, and directions**:
   `Papers.arxiv_2410_12962.functionGraphOn`, `Papers.arxiv_2410_12962.IsAffineOn`,
   `Papers.arxiv_2410_12962.planeUnitCircle`, `Papers.arxiv_2410_12962.northPole`,
   `Papers.arxiv_2410_12962.southPole`, `Papers.arxiv_2410_12962.IsCircleArc`,
   `Papers.arxiv_2410_12962.oscillationOn`, `Papers.arxiv_2410_12962.rectBox`,
   `Papers.arxiv_2410_12962.framingRect`, and `Papers.arxiv_2410_12962.directionMap`.

## Main declarations

* `Papers.arxiv_2410_12962.contractingSimilitude`,
  `Papers.arxiv_2410_12962.IsContractingSimilitude`,
  `Papers.arxiv_2410_12962.similitudeFixedPoint`,
  `Papers.arxiv_2410_12962.IsSelfSimilar`
* `Papers.arxiv_2410_12962.planarClockRot`,
  `Papers.arxiv_2410_12962.IsRotSimilitude`,
  `Papers.arxiv_2410_12962.IsSelfSimilarRot`
* `Papers.arxiv_2410_12962.wordMap`, `Papers.arxiv_2410_12962.wordRatio`,
  `Papers.arxiv_2410_12962.wordOrtho`, `Papers.arxiv_2410_12962.wordClockAngle`
* `Papers.arxiv_2410_12962.functionGraphOn`, `Papers.arxiv_2410_12962.IsAffineOn`,
  `Papers.arxiv_2410_12962.planeUnitCircle`, `Papers.arxiv_2410_12962.northPole`,
  `Papers.arxiv_2410_12962.southPole`, `Papers.arxiv_2410_12962.IsCircleArc`,
  `Papers.arxiv_2410_12962.oscillationOn`, `Papers.arxiv_2410_12962.rectBox`,
  `Papers.arxiv_2410_12962.framingRect`, `Papers.arxiv_2410_12962.directionMap`

## Source correspondence

* `main.tex`:
  - `\label{equ:selfsimilarset}`: `Papers.arxiv_2410_12962.contractingSimilitude`,
    `Papers.arxiv_2410_12962.IsContractingSimilitude`, `Papers.arxiv_2410_12962.IsSelfSimilar`.
  - `\label{equ:planalsss}`: `Papers.arxiv_2410_12962.planarClockRot`,
    `Papers.arxiv_2410_12962.IsRotSimilitude`, `Papers.arxiv_2410_12962.IsSelfSimilarRot`.
  - `\label{equ:sralpha}`: `Papers.arxiv_2410_12962.wordMap`,
    `Papers.arxiv_2410_12962.wordRatio`, `Papers.arxiv_2410_12962.wordOrtho`,
    `Papers.arxiv_2410_12962.wordClockAngle`,
    `Papers.arxiv_2410_12962.wordMap_contractingSimilitude`,
    `Papers.arxiv_2410_12962.wordOrtho_planarClockRot`.
  - `\label{equ:defofoscillation}`: `Papers.arxiv_2410_12962.oscillationOn`,
    `Papers.arxiv_2410_12962.framingRect`.
  - `\label{def:definitionofprojection}`: `Papers.arxiv_2410_12962.rectBox`,
    `Papers.arxiv_2410_12962.image_firstCoord_rectBox`,
    `Papers.arxiv_2410_12962.directionMap`.
-/

public section

open Filter Set
open scoped NNReal Real

namespace Papers.arxiv_2410_12962

/-! ### Section 1: Contracting Similitudes and Self-Similarity in Euclidean Space -/

section Similitudes

/-- A similitude on `EuclideanSpace ℝ (Fin m)` given by scaling by `r`, applying linear isometry
equivalence `O`, and translating by `b`: `x ↦ r • O x + b`. -/
noncomputable def contractingSimilitude {m : ℕ} (r : ℝ)
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  r • O x + b

/-- Definitional unfolding of `Papers.arxiv_2410_12962.contractingSimilitude`. -/
theorem contractingSimilitude_def {m : ℕ} (r : ℝ)
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    contractingSimilitude r O b = fun x ↦ r • O x + b := by rfl

@[simp, grind =]
theorem contractingSimilitude_apply {m : ℕ} (r : ℝ)
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b x : EuclideanSpace ℝ (Fin m)) :
    contractingSimilitude r O b x = r • O x + b := by rfl

/-- A similitude scales Euclidean distances by `|r|`. -/
theorem dist_contractingSimilitude {m : ℕ} (r : ℝ)
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b x y : EuclideanSpace ℝ (Fin m)) :
    dist (contractingSimilitude r O b x) (contractingSimilitude r O b y) = |r| * dist x y := by
  rw [contractingSimilitude_apply, contractingSimilitude_apply, dist_eq_norm, dist_eq_norm]
  rw [show (r • O x + b) - (r • O y + b) = r • O (x - y) by simp [smul_sub]]
  rw [norm_smul, Real.norm_eq_abs, O.norm_map]

/-- For `0 ≤ r`, `contractingSimilitude r O b` is `r`-Lipschitz. -/
theorem lipschitzWith_contractingSimilitude {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    LipschitzWith ⟨r, hr⟩ (contractingSimilitude r O b) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_contractingSimilitude, abs_of_nonneg hr]; rfl

/-- For `0 ≤ r` and `r < 1`, `contractingSimilitude r O b` is a contraction with constant `r`. -/
theorem contractingWith_contractingSimilitude {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    ContractingWith ⟨r, hr0⟩ (contractingSimilitude r O b) :=
  ⟨Subtype.mk_lt_mk.mpr hr1, lipschitzWith_contractingSimilitude hr0 O b⟩

/-- Composition of two similitudes on `EuclideanSpace ℝ (Fin m)`. -/
theorem contractingSimilitude_comp {m : ℕ} (r₁ r₂ : ℝ)
    (O₁ O₂ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ b₂ : EuclideanSpace ℝ (Fin m)) :
    contractingSimilitude r₁ O₁ b₁ ∘ contractingSimilitude r₂ O₂ b₂ =
      contractingSimilitude (r₁ * r₂) (O₂.trans O₁) (r₁ • O₁ b₂ + b₁) := by
  ext x i
  simp only [Function.comp_apply, contractingSimilitude_apply, LinearIsometryEquiv.trans_apply,
    map_add, map_smul, smul_add, smul_smul, add_assoc]

/-- Predicate that `S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` is a contracting
similitude `x ↦ r • O x + b` with `0 < r < 1`. -/
def IsContractingSimilitude {m : ℕ}
    (S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ (r : ℝ) (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)), 0 < r ∧ r < 1 ∧ S = contractingSimilitude r O b

/-- Definitional unfolding of `Papers.arxiv_2410_12962.IsContractingSimilitude`. -/
theorem isContractingSimilitude_def {m : ℕ}
    (S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    IsContractingSimilitude S =
      (∃ (r : ℝ) (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
        (b : EuclideanSpace ℝ (Fin m)), 0 < r ∧ r < 1 ∧ S = contractingSimilitude r O b) := by
  rfl

@[simp, grind =]
theorem isContractingSimilitude_iff {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} :
    IsContractingSimilitude S ↔
      ∃ (r : ℝ) (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
        (b : EuclideanSpace ℝ (Fin m)),
        0 < r ∧ r < 1 ∧ S = contractingSimilitude r O b := by
  rfl

/-- Constructor for `IsContractingSimilitude` from `contractingSimilitude r O b` with
`0 < r < 1`. -/
theorem isContractingSimilitude_contractingSimilitude {m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    IsContractingSimilitude (contractingSimilitude r O b) :=
  ⟨r, O, b, hr0, hr1, rfl⟩

/-- Every contracting similitude is injective. -/
theorem IsContractingSimilitude.injective {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS : IsContractingSimilitude S) : Function.Injective S := by
  obtain ⟨r, O, b, hr0, _, rfl⟩ := hS
  intro x y hxy
  have hdist : |r| * dist x y = 0 := by
    rw [← dist_contractingSimilitude r O b x y, hxy, dist_self]
  exact dist_eq_zero.mp ((mul_eq_zero.mp hdist).resolve_left (abs_pos.mpr hr0.ne').ne')

/-- Every contracting similitude is continuous. -/
theorem IsContractingSimilitude.continuous {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS : IsContractingSimilitude S) : Continuous S := by
  obtain ⟨r, O, b, hr0, _, rfl⟩ := hS
  exact (lipschitzWith_contractingSimilitude hr0.le O b).continuous

/-- Composition of two contracting similitudes is a contracting similitude. -/
theorem IsContractingSimilitude.comp {m : ℕ}
    {S₁ S₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS₁ : IsContractingSimilitude S₁) (hS₂ : IsContractingSimilitude S₂) :
    IsContractingSimilitude (S₁ ∘ S₂) := by
  obtain ⟨r₁, O₁, b₁, hr₁0, hr₁1, rfl⟩ := hS₁
  obtain ⟨r₂, O₂, b₂, hr₂0, hr₂1, rfl⟩ := hS₂
  refine ⟨r₁ * r₂, O₂.trans O₁, r₁ • O₁ b₂ + b₁, mul_pos hr₁0 hr₂0, ?_,
    contractingSimilitude_comp r₁ r₂ O₁ O₂ b₁ b₂⟩
  nlinarith

/-- Every contracting similitude satisfies `ContractingWith` for some contraction factor
`r : ℝ≥0`. -/
theorem IsContractingSimilitude.exists_contractingWith {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS : IsContractingSimilitude S) : ∃ r : ℝ≥0, ContractingWith r S := by
  obtain ⟨r, O, b, hr0, hr1, rfl⟩ := hS
  exact ⟨⟨r, hr0.le⟩, contractingWith_contractingSimilitude hr0.le hr1 O b⟩

/-- Banach fixed-point theorem on `EuclideanSpace ℝ (Fin m)` for a contracting similitude. -/
theorem IsContractingSimilitude.existsUnique_fixedPoint {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS : IsContractingSimilitude S) : ∃! p : EuclideanSpace ℝ (Fin m), S p = p := by
  obtain ⟨r, hr⟩ := hS.exists_contractingWith
  exact ⟨hr.fixedPoint S, hr.fixedPoint_isFixedPt, fun y hy ↦ hr.fixedPoint_unique hy⟩

/-- Every contracting similitude preserving a nonempty closed set `K` has a unique fixed point in
`K`. -/
theorem IsContractingSimilitude.existsUnique_fixedPoint_mem_of_isClosed {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS : IsContractingSimilitude S) {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK_closed : IsClosed K) (hK_ne : K.Nonempty) (hSK : MapsTo S K K) :
    ∃! p : EuclideanSpace ℝ (Fin m), p ∈ K ∧ S p = p := by
  obtain ⟨r, hr⟩ := hS.exists_contractingWith
  obtain ⟨x₀, hx₀⟩ := hK_ne
  obtain ⟨p, hpK, hpfix, _, _⟩ :=
    (hr.restrict hSK).exists_fixedPoint' hK_closed.isComplete hSK hx₀ (edist_ne_top x₀ _)
  exact ⟨p, ⟨hpK, hpfix⟩, fun q hq ↦ hr.fixedPoint_unique' hq.2 hpfix⟩

/-- The unique fixed point of a contracting similitude on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def similitudeFixedPoint {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS : IsContractingSimilitude S) : EuclideanSpace ℝ (Fin m) :=
  Classical.choose hS.existsUnique_fixedPoint

/-- Definitional unfolding of `Papers.arxiv_2410_12962.similitudeFixedPoint`. -/
theorem similitudeFixedPoint_def {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS : IsContractingSimilitude S) :
    similitudeFixedPoint hS = Classical.choose hS.existsUnique_fixedPoint := by rfl

/-- The point `similitudeFixedPoint hS` is a fixed point of `S`. -/
theorem similitudeFixedPoint_apply {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS : IsContractingSimilitude S) :
    S (similitudeFixedPoint hS) = similitudeFixedPoint hS :=
  (Classical.choose_spec hS.existsUnique_fixedPoint).1

/-- Any fixed point of `S` equals `similitudeFixedPoint hS`. -/
theorem eq_similitudeFixedPoint {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS : IsContractingSimilitude S) {p : EuclideanSpace ℝ (Fin m)} (hp : S p = p) :
    p = similitudeFixedPoint hS :=
  (Classical.choose_spec hS.existsUnique_fixedPoint).2 p hp

/-- If a contracting similitude maps a nonempty closed set `K` into itself, then its fixed point
lies in `K`. -/
theorem similitudeFixedPoint_mem_of_mapsTo {m : ℕ}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hS : IsContractingSimilitude S) {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK_closed : IsClosed K) (hK_ne : K.Nonempty) (hSK : MapsTo S K K) :
    similitudeFixedPoint hS ∈ K := by
  obtain ⟨p, ⟨hpK, hpfix⟩, _⟩ := hS.existsUnique_fixedPoint_mem_of_isClosed hK_closed hK_ne hSK
  rwa [← eq_similitudeFixedPoint hS hpfix]

/-- A compact set `K ⊆ EuclideanSpace ℝ (Fin m)` is self-similar if there exist finitely many
(`k > 0`) contracting similitudes `S i` such that `K = ⋃ i : Fin k, S i '' K`. -/
def IsSelfSimilar {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsCompact K ∧
    ∃ (k : ℕ) (S : Fin k → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < k ∧ (∀ i, IsContractingSimilitude (S i)) ∧ K = ⋃ i : Fin k, S i '' K

/-- Definitional unfolding of `Papers.arxiv_2410_12962.IsSelfSimilar`. -/
theorem isSelfSimilar_def {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) :
    IsSelfSimilar K =
      (IsCompact K ∧
        ∃ (k : ℕ) (S : Fin k → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
          0 < k ∧ (∀ i, IsContractingSimilitude (S i)) ∧ K = ⋃ i : Fin k, S i '' K) := by
  rfl

@[simp, grind =]
theorem isSelfSimilar_iff {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} :
    IsSelfSimilar K ↔
      IsCompact K ∧
        ∃ (k : ℕ) (S : Fin k → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
          0 < k ∧ (∀ i, IsContractingSimilitude (S i)) ∧ K = ⋃ i : Fin k, S i '' K := by
  rfl

end Similitudes

/-! ### Section 2: Planar Clockwise Rotations and Rotation Similitudes -/

section PlanarClockRot

/-- Clockwise planar rotation by angle `θ` on `EuclideanSpace ℝ (Fin 2)`, corresponding to the
matrix `[[cos θ, sin θ], [-sin θ, cos θ]]` (`EuclideanGeometry.planarRot (-θ)`). -/
noncomputable def planarClockRot (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarRot (-θ)

/-- Definitional unfolding of `Papers.arxiv_2410_12962.planarClockRot`. -/
theorem planarClockRot_def (θ : ℝ) :
    planarClockRot θ = EuclideanGeometry.planarRot (-θ) := by rfl

@[simp, grind =]
theorem planarClockRot_apply_zero (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarClockRot θ v 0 = Real.cos θ * v 0 + Real.sin θ * v 1 := by
  rw [planarClockRot_def, EuclideanGeometry.planarRot_apply_zero, Real.cos_neg, Real.sin_neg]
  ring

@[simp, grind =]
theorem planarClockRot_apply_one (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarClockRot θ v 1 = -Real.sin θ * v 0 + Real.cos θ * v 1 := by
  rw [planarClockRot_def, EuclideanGeometry.planarRot_apply_one, Real.cos_neg, Real.sin_neg]

@[simp]
theorem planarClockRot_zero :
    planarClockRot 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [planarClockRot_def, neg_zero, EuclideanGeometry.planarRot_zero]

@[simp]
theorem planarClockRot_pi :
    planarClockRot π = LinearIsometryEquiv.neg ℝ := by
  ext v i; fin_cases i
  · simp
  · simp

@[simp]
theorem planarClockRot_symm (θ : ℝ) :
    (planarClockRot θ).symm = planarClockRot (-θ) := by
  rw [planarClockRot_def, EuclideanGeometry.planarRot_symm, neg_neg, planarClockRot_def, neg_neg]

/-- Successive clockwise rotations add their angles. -/
theorem planarClockRot_add (θ₁ θ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarClockRot (θ₁ + θ₂) v = planarClockRot θ₁ (planarClockRot θ₂ v) := by
  rw [planarClockRot_def, planarClockRot_def, planarClockRot_def, neg_add,
    EuclideanGeometry.planarRot_add]

@[simp]
theorem planarClockRot_trans (θ₁ θ₂ : ℝ) :
    (planarClockRot θ₁).trans (planarClockRot θ₂) = planarClockRot (θ₂ + θ₁) := by
  rw [planarClockRot_def, planarClockRot_def, planarClockRot_def, EuclideanGeometry.planarRot_trans,
    neg_add]

/-- Clockwise rotation by an integer multiple of `2 * π` is the identity. -/
theorem planarClockRot_two_pi_mul_int (n : ℤ) :
    planarClockRot (2 * π * n) = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hcos : Real.cos (2 * π * n) = 1 := by
    rw [show (2 * π * (n : ℝ)) = ((2 * n : ℤ) : ℝ) * π by push_cast; ring, Real.cos_int_mul_pi]
    rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hsin : Real.sin (2 * π * n) = 0 := by
    rw [show (2 * π * (n : ℝ)) = ((2 * n : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi]
  ext v i
  fin_cases i <;> simp [hcos, hsin]

/-- Iterating clockwise rotation by `θ` `n` times rotates by `n * θ`. -/
theorem planarClockRot_iterate (θ : ℝ) (n : ℕ) :
    (planarClockRot θ)^[n] = planarClockRot (n * θ) := by
  induction n with
  | zero =>
    ext v i
    simp
  | succ n ih =>
    ext v i
    simp only [Function.iterate_succ', Function.comp_apply, ih, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm ((n : ℝ) * θ) θ]
    rw [← planarClockRot_add]

/-- Predicate that a planar map `S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` is a
contracting rotation similitude `x ↦ r • planarClockRot θ x + b` with `0 < r < 1`. -/
def IsRotSimilitude (S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (r θ : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
    0 < r ∧ r < 1 ∧ S = contractingSimilitude r (planarClockRot θ) b

/-- Definitional unfolding of `Papers.arxiv_2410_12962.IsRotSimilitude`. -/
theorem isRotSimilitude_def (S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsRotSimilitude S =
      (∃ (r θ : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
        0 < r ∧ r < 1 ∧ S = contractingSimilitude r (planarClockRot θ) b) := by
  rfl

@[simp, grind =]
theorem isRotSimilitude_iff {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsRotSimilitude S ↔
      ∃ (r θ : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
        0 < r ∧ r < 1 ∧ S = contractingSimilitude r (planarClockRot θ) b := by
  rfl

/-- Every contracting rotation similitude is a contracting similitude. -/
theorem IsRotSimilitude.isContractingSimilitude
    {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hS : IsRotSimilitude S) : IsContractingSimilitude S := by
  obtain ⟨r, θ, b, hr0, hr1, rfl⟩ := hS
  exact ⟨r, planarClockRot θ, b, hr0, hr1, rfl⟩

/-- Composition of two contracting rotation similitudes is a contracting rotation similitude. -/
theorem IsRotSimilitude.comp
    {S₁ S₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hS₁ : IsRotSimilitude S₁) (hS₂ : IsRotSimilitude S₂) :
    IsRotSimilitude (S₁ ∘ S₂) := by
  obtain ⟨r₁, θ₁, b₁, hr₁0, hr₁1, rfl⟩ := hS₁
  obtain ⟨r₂, θ₂, b₂, hr₂0, hr₂1, rfl⟩ := hS₂
  refine ⟨r₁ * r₂, θ₁ + θ₂, r₁ • planarClockRot θ₁ b₂ + b₁, mul_pos hr₁0 hr₂0,
    by nlinarith, ?_⟩
  rw [contractingSimilitude_comp, planarClockRot_trans]

/-- A compact planar set `K ⊆ EuclideanSpace ℝ (Fin 2)` is self-similar by rotation similitudes if
there exist finitely many (`k > 0`) contracting rotation similitudes `S i` with
`K = ⋃ i : Fin k, S i '' K`. -/
def IsSelfSimilarRot (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsCompact K ∧
    ∃ (k : ℕ) (S : Fin k → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      0 < k ∧ (∀ i, IsRotSimilitude (S i)) ∧ K = ⋃ i : Fin k, S i '' K

/-- Definitional unfolding of `Papers.arxiv_2410_12962.IsSelfSimilarRot`. -/
theorem isSelfSimilarRot_def (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSelfSimilarRot K =
      (IsCompact K ∧
        ∃ (k : ℕ) (S : Fin k → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
          0 < k ∧ (∀ i, IsRotSimilitude (S i)) ∧ K = ⋃ i : Fin k, S i '' K) := by
  rfl

@[simp, grind =]
theorem isSelfSimilarRot_iff {K : Set (EuclideanSpace ℝ (Fin 2))} :
    IsSelfSimilarRot K ↔
      IsCompact K ∧
        ∃ (k : ℕ) (S : Fin k → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
          0 < k ∧ (∀ i, IsRotSimilitude (S i)) ∧ K = ⋃ i : Fin k, S i '' K := by
  rfl

/-- Every planar set self-similar by rotation similitudes is self-similar. -/
theorem IsSelfSimilarRot.isSelfSimilar {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsSelfSimilarRot K) : IsSelfSimilar K :=
  ⟨hK.1, let ⟨k, S, hk, hS, heq⟩ := hK.2
    ⟨k, S, hk, fun i ↦ (hS i).isContractingSimilitude, heq⟩⟩

end PlanarClockRot

/-! ### Section 3: Word Iteration on Finite Alphabets -/

section WordIteration

/-- Composition of maps along a word `α : List (Fin k)` in order
`[i₁, ..., iₙ] ↦ S_{iₙ} ∘ ... ∘ S_{i₁}`. -/
def wordMap {E : Type*} {k : ℕ} (S : Fin k → E → E) : List (Fin k) → E → E
  | [] => id
  | i :: α => wordMap S α ∘ S i

@[simp, grind =]
theorem wordMap_nil {E : Type*} {k : ℕ} (S : Fin k → E → E) :
    wordMap S [] = id := by rfl

@[simp, grind =]
theorem wordMap_cons {E : Type*} {k : ℕ} (S : Fin k → E → E) (i : Fin k) (α : List (Fin k)) :
    wordMap S (i :: α) = wordMap S α ∘ S i := by rfl

/-- Appending a single letter `i` at the end of `α` post-composes by `S i`. -/
theorem wordMap_append_singleton {E : Type*} {k : ℕ} (S : Fin k → E → E)
    (α : List (Fin k)) (i : Fin k) :
    wordMap S (α ++ [i]) = S i ∘ wordMap S α := by
  induction α with
  | nil => rfl
  | cons j α ih =>
    simp only [List.cons_append, wordMap_cons, ih, Function.comp_assoc]

/-- Concatenation of words reverses composition order in `wordMap`. -/
theorem wordMap_append {E : Type*} {k : ℕ} (S : Fin k → E → E)
    (α β : List (Fin k)) :
    wordMap S (α ++ β) = wordMap S β ∘ wordMap S α := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [List.cons_append, wordMap_cons, ih, Function.comp_assoc]

/-- If every generator `S i` maps `K` into itself, then so does `wordMap S α`. -/
theorem wordMap_image_subset_of_mapsTo {E : Type*} {k : ℕ} (S : Fin k → E → E) {K : Set E}
    (hS : ∀ i : Fin k, MapsTo (S i) K K) (α : List (Fin k)) :
    wordMap S α '' K ⊆ K := by
  induction α with
  | nil => simp
  | cons i α ih =>
    rw [wordMap_cons, image_comp]
    exact (image_mono (hS i).image_subset).trans ih

/-- Prepending a letter `i` shrinks the image when `S i` maps `K` into `K`. -/
theorem wordMap_cons_image_subset {E : Type*} {k : ℕ} (S : Fin k → E → E) {K : Set E}
    {i : Fin k} (hSi : MapsTo (S i) K K) (α : List (Fin k)) :
    wordMap S (i :: α) '' K ⊆ wordMap S α '' K := by
  rw [wordMap_cons, image_comp]
  exact image_mono hSi.image_subset

/-- Iterated self-similarity identity indexed by `Fin n → Fin k`. -/
theorem iUnion_wordMap_image_eq {E : Type*} {k : ℕ} (S : Fin k → E → E) {K : Set E}
    (hK : K = ⋃ i : Fin k, S i '' K) :
    ∀ n : ℕ, K = ⋃ α : Fin n → Fin k, wordMap S (List.ofFn α) '' K := by
  intro n
  induction n with
  | zero =>
    have : Nonempty (Fin 0 → Fin k) := ⟨Fin.elim0⟩
    simp [iUnion_const]
  | succ n ih =>
    calc K = ⋃ β : Fin n → Fin k, wordMap S (List.ofFn β) '' K := ih
      _ = ⋃ β : Fin n → Fin k, wordMap S (List.ofFn β) '' (⋃ i : Fin k, S i '' K) := by
          simp_rw [← hK]
      _ = ⋃ β : Fin n → Fin k, ⋃ i : Fin k, wordMap S (List.ofFn β) '' (S i '' K) := by
          simp only [image_iUnion]
      _ = ⋃ α : Fin (n + 1) → Fin k, wordMap S (List.ofFn α) '' K := by
          apply le_antisymm
          · refine iUnion₂_subset fun β i ↦ ?_
            refine subset_iUnion_of_subset (Fin.cons i β) ?_
            rw [List.ofFn_succ, Fin.cons_zero, wordMap_cons, image_comp]
            simp only [Fin.cons_succ]
            exact subset_rfl
          · refine iUnion_subset fun α ↦ ?_
            refine subset_iUnion₂_of_subset (Fin.tail α) (α 0) ?_
            rw [List.ofFn_succ, wordMap_cons, image_comp]
            rfl

/-- Iterated self-similarity identity indexed by words of length `n`. -/
theorem iUnion_wordMap_list_eq {E : Type*} {k : ℕ} (S : Fin k → E → E) {K : Set E}
    (hK : K = ⋃ i : Fin k, S i '' K) (n : ℕ) :
    K = ⋃ α ∈ {w : List (Fin k) | w.length = n}, wordMap S α '' K := by
  conv_lhs => rw [iUnion_wordMap_image_eq S hK n]
  apply le_antisymm
  · refine iUnion_subset fun α ↦ ?_
    exact subset_iUnion₂_of_subset (List.ofFn α) (List.length_ofFn ..) le_rfl
  · refine iUnion₂_subset fun α hlen ↦ ?_
    have hlen' : α.length = n := hlen
    have hα : α = List.ofFn (fun i : Fin n ↦ α[i.1]'(hlen'.symm ▸ i.2)) := by
      apply List.ext_getElem
      · simp [hlen']
      · intro i hi1 _
        simp
    rw [hα]
    exact subset_iUnion (fun β : Fin n → Fin k ↦ wordMap S (List.ofFn β) '' K) _

/-- Contraction ratio `r_{i_n} * ... * r_{i_1}` associated with a word `α : List (Fin k)`. -/
def wordRatio {k : ℕ} (r : Fin k → ℝ) : List (Fin k) → ℝ
  | [] => 1
  | i :: α => wordRatio r α * r i

@[simp, grind =]
theorem wordRatio_nil {k : ℕ} (r : Fin k → ℝ) : wordRatio r [] = 1 := by rfl

@[simp, grind =]
theorem wordRatio_cons {k : ℕ} (r : Fin k → ℝ) (i : Fin k) (α : List (Fin k)) :
    wordRatio r (i :: α) = wordRatio r α * r i := by rfl

/-- Appending a single letter `i` at the end of `α` multiplies `wordRatio` by `r i`. -/
theorem wordRatio_append_singleton {k : ℕ} (r : Fin k → ℝ) (α : List (Fin k)) (i : Fin k) :
    wordRatio r (α ++ [i]) = r i * wordRatio r α := by
  induction α with
  | nil => simp
  | cons j α ih => simp [wordRatio_cons, ih, mul_assoc]

/-- Positivity of `wordRatio r α` when all letter ratios are positive. -/
theorem wordRatio_pos {k : ℕ} {r : Fin k → ℝ} (hr : ∀ i, 0 < r i) (α : List (Fin k)) :
    0 < wordRatio r α := by
  induction α with
  | nil => simp
  | cons i α ih => simp [mul_pos ih (hr i)]

/-- Nonnegativity of `wordRatio r α` when all letter ratios are nonnegative. -/
theorem wordRatio_nonneg {k : ℕ} {r : Fin k → ℝ} (hr : ∀ i, 0 ≤ r i) (α : List (Fin k)) :
    0 ≤ wordRatio r α := by
  induction α with
  | nil => simp
  | cons i α ih => simp [mul_nonneg ih (hr i)]

/-- Strict contraction `wordRatio r α < 1` for nonempty words when `0 ≤ r i < 1`. -/
theorem wordRatio_lt_one_of_nonempty {k : ℕ} {r : Fin k → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {α : List (Fin k)} (hα : α ≠ []) :
    wordRatio r α < 1 := by
  induction α with
  | nil => exact absurd rfl hα
  | cons i β ih =>
    cases β with
    | nil => simpa using hr1 i
    | cons j γ =>
      have hβ : wordRatio r (j :: γ) < 1 := ih (List.cons_ne_nil j γ)
      have hβ0 : 0 ≤ wordRatio r (j :: γ) := wordRatio_nonneg hr0 (j :: γ)
      rw [wordRatio_cons]
      nlinarith [hr0 i, hr1 i]

/-- Exponential upper bound `wordRatio r α ≤ R ^ α.length` when `0 ≤ r i ≤ R`. -/
theorem wordRatio_le_pow {k : ℕ} {r : Fin k → ℝ} {R : ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hrR : ∀ i, r i ≤ R) (α : List (Fin k)) :
    wordRatio r α ≤ R ^ α.length := by
  induction α with
  | nil => simp
  | cons i β ih =>
    simp only [wordRatio_cons, List.length_cons, pow_succ]
    exact mul_le_mul ih (hrR i) (hr0 i) (pow_nonneg ((hr0 i).trans (hrR i)) β.length)

/-- Composed linear isometry equivalence along a word `α : List (Fin k)`. -/
def wordOrtho {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {k : ℕ}
    (O : Fin k → E ≃ₗᵢ[ℝ] E) : List (Fin k) → E ≃ₗᵢ[ℝ] E
  | [] => .refl ℝ E
  | i :: α => (O i).trans (wordOrtho O α)

@[simp, grind =]
theorem wordOrtho_nil {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {k : ℕ}
    (O : Fin k → E ≃ₗᵢ[ℝ] E) : wordOrtho O [] = .refl ℝ E := by rfl

@[simp, grind =]
theorem wordOrtho_cons {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {k : ℕ}
    (O : Fin k → E ≃ₗᵢ[ℝ] E) (i : Fin k) (α : List (Fin k)) :
    wordOrtho O (i :: α) = (O i).trans (wordOrtho O α) := by rfl

/-- Appending a single letter `i` at the end of `α` post-composes `wordOrtho` with `O i`. -/
theorem wordOrtho_append_singleton {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {k : ℕ}
    (O : Fin k → E ≃ₗᵢ[ℝ] E) (α : List (Fin k)) (i : Fin k) :
    wordOrtho O (α ++ [i]) = (wordOrtho O α).trans (O i) := by
  induction α with
  | nil => ext x; simp
  | cons j α ih =>
    rw [List.cons_append, wordOrtho_cons, ih, wordOrtho_cons, LinearIsometryEquiv.trans_assoc]

/-- Iterating contracting similitudes along a word produces a similitude with ratio `wordRatio r α`
and orthogonal part `wordOrtho O α`. -/
theorem wordMap_contractingSimilitude {m k : ℕ} (r : Fin k → ℝ)
    (O : Fin k → EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin k → EuclideanSpace ℝ (Fin m)) (α : List (Fin k)) :
    ∃ bα : EuclideanSpace ℝ (Fin m),
      wordMap (fun i ↦ contractingSimilitude (r i) (O i) (b i)) α =
        contractingSimilitude (wordRatio r α) (wordOrtho O α) bα := by
  induction α with
  | nil =>
    refine ⟨0, ?_⟩
    ext x j
    simp
  | cons i β ih =>
    obtain ⟨bβ, hβ⟩ := ih
    refine ⟨wordRatio r β • wordOrtho O β (b i) + bβ, ?_⟩
    rw [wordMap_cons, hβ, contractingSimilitude_comp, wordRatio_cons, wordOrtho_cons]

/-- Total clockwise rotation angle along a word `α : List (Fin k)`. -/
def wordClockAngle {k : ℕ} (θ : Fin k → ℝ) : List (Fin k) → ℝ
  | [] => 0
  | i :: α => wordClockAngle θ α + θ i

@[simp, grind =]
theorem wordClockAngle_nil {k : ℕ} (θ : Fin k → ℝ) : wordClockAngle θ [] = 0 := by rfl

@[simp, grind =]
theorem wordClockAngle_cons {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) (α : List (Fin k)) :
    wordClockAngle θ (i :: α) = wordClockAngle θ α + θ i := by rfl

/-- Appending a single letter `i` at the end of `α` adds `θ i` to `wordClockAngle`. -/
theorem wordClockAngle_append_singleton {k : ℕ} (θ : Fin k → ℝ) (α : List (Fin k)) (i : Fin k) :
    wordClockAngle θ (α ++ [i]) = wordClockAngle θ α + θ i := by
  induction α with
  | nil => simp
  | cons j α ih => simp [wordClockAngle_cons, ih]; ring

/-- Word composition of clockwise planar rotations equals clockwise rotation by
`wordClockAngle`. -/
theorem wordOrtho_planarClockRot {k : ℕ} (θ : Fin k → ℝ) (α : List (Fin k)) :
    wordOrtho (fun i ↦ planarClockRot (θ i)) α = planarClockRot (wordClockAngle θ α) := by
  induction α with
  | nil => simp
  | cons i β ih =>
    rw [wordOrtho_cons, ih, planarClockRot_trans, wordClockAngle_cons]

end WordIteration

/-! ### Section 4: Function Graphs, Affine Functions, Unit Circle, Oscillation, Framing Rectangles,
and Direction Maps -/

section GraphAndCircleGeometry

/-- The planar graph `{(x, f x) | x ∈ I}` of `f : ℝ → ℝ` on `I : Set ℝ` in
`EuclideanSpace ℝ (Fin 2)`. -/
def functionGraphOn (f : ℝ → ℝ) (I : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ I ∧ p 1 = f (p 0)}

/-- Definitional unfolding of `Papers.arxiv_2410_12962.functionGraphOn`. -/
theorem functionGraphOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    functionGraphOn f I = {p | p 0 ∈ I ∧ p 1 = f (p 0)} := by rfl

@[simp, grind =]
theorem mem_functionGraphOn_iff {f : ℝ → ℝ} {I : Set ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ functionGraphOn f I ↔ p 0 ∈ I ∧ p 1 = f (p 0) := by rfl

private lemma toLp_fin2_eq_smul_add (x y : ℝ) :
    !₂[x, y] = x • !₂[(1 : ℝ), 0] + y • !₂[(0 : ℝ), 1] := by
  ext i; fin_cases i <;> simp

private lemma continuousOn_graphEmbed {f : ℝ → ℝ} {I : Set ℝ} (hf : ContinuousOn f I) :
    ContinuousOn (fun x : ℝ ↦ !₂[x, f x]) I := by
  have hfun : (fun x : ℝ ↦ !₂[x, f x]) =
      fun x : ℝ ↦ x • !₂[(1 : ℝ), 0] + f x • !₂[(0 : ℝ), 1] :=
    funext fun x ↦ toLp_fin2_eq_smul_add x (f x)
  rw [hfun]
  exact (continuousOn_id.smul continuousOn_const).add (hf.smul continuousOn_const)

/-- The graph `functionGraphOn f I` is the image of `I` under `x ↦ !₂[x, f x]`. -/
theorem functionGraphOn_eq_image (f : ℝ → ℝ) (I : Set ℝ) :
    functionGraphOn f I = (fun x : ℝ ↦ !₂[x, f x]) '' I := by
  ext p
  simp only [mem_functionGraphOn_iff, mem_image]
  constructor
  · rintro ⟨hp0, hp1⟩
    refine ⟨p 0, hp0, ?_⟩
    ext i; fin_cases i <;> simp [hp1]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, by simp⟩

/-- Two points on `functionGraphOn f I` with the same first coordinate are equal. -/
theorem eq_of_mem_functionGraphOn {f : ℝ → ℝ} {I : Set ℝ}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ functionGraphOn f I)
    (hq : q ∈ functionGraphOn f I) (h0 : p 0 = q 0) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · simp [hp.2, hq.2, h0]

/-- If `I` is nonempty, then `functionGraphOn f I` is nonempty. -/
theorem nonempty_functionGraphOn {f : ℝ → ℝ} {I : Set ℝ} (hI : I.Nonempty) :
    (functionGraphOn f I).Nonempty := by
  rw [functionGraphOn_eq_image]
  exact hI.image _

/-- If `I` is compact and `f` is continuous on `I`, then `functionGraphOn f I` is compact. -/
theorem isCompact_functionGraphOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsCompact I) (hf : ContinuousOn f I) : IsCompact (functionGraphOn f I) := by
  rw [functionGraphOn_eq_image]
  exact hI.image_of_continuousOn (continuousOn_graphEmbed hf)

/-- If `I` is closed and `f` is continuous on `I`, then `functionGraphOn f I` is closed. -/
theorem isClosed_functionGraphOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsClosed I) (hf : ContinuousOn f I) : IsClosed (functionGraphOn f I) := by
  have hfst : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hsnd : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hDomClosed : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I} := hI.preimage hfst
  have hDiffCont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 - f (p 0))
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I} :=
    hsnd.continuousOn.sub (hf.comp hfst.continuousOn fun _ hp ↦ hp)
  have hZeroClosed :
      IsClosed ({p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I} ∩
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 - f (p 0)) ⁻¹' {(0 : ℝ)}) :=
    hDiffCont.preimage_isClosed_of_isClosed hDomClosed isClosed_singleton
  convert hZeroClosed using 1
  ext p
  simp [sub_eq_zero]

/-- If `I` is connected and `f` is continuous on `I`, then `functionGraphOn f I` is connected. -/
theorem isConnected_functionGraphOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsConnected I) (hf : ContinuousOn f I) : IsConnected (functionGraphOn f I) := by
  rw [functionGraphOn_eq_image]
  exact hI.image _ (continuousOn_graphEmbed hf)

/-- If `I` is compact and `f` is continuous on `I`, then `functionGraphOn f I` is bounded. -/
theorem isBounded_functionGraphOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsCompact I) (hf : ContinuousOn f I) : Bornology.IsBounded (functionGraphOn f I) :=
  (isCompact_functionGraphOn hI hf).isBounded

/-- If `I` is compact and `f` is continuous on `I`, then `functionGraphOn f I` is bounded above
in the coordinatewise order on `EuclideanSpace ℝ (Fin 2)`. -/
theorem bddAbove_functionGraphOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsCompact I) (hf : ContinuousOn f I) : BddAbove (functionGraphOn f I) := by
  by_cases hIne : I.Nonempty
  · obtain ⟨M0, hM0⟩ := hI.bddAbove
    obtain ⟨M1, hM1⟩ := hI.bddAbove_image hf
    refine ⟨!₂[M0, M1], fun p hp ↦ ?_⟩
    intro i
    fin_cases i
    · change p 0 ≤ M0; exact hM0 hp.1
    · change p 1 ≤ M1; rw [hp.2]; exact hM1 (mem_image_of_mem f hp.1)
  · rw [not_nonempty_iff_eq_empty.mp hIne, functionGraphOn_eq_image, image_empty]
    exact bddAbove_empty

/-- Predicate that `f : ℝ → ℝ` agrees with an affine function `x ↦ a * x + b` on `I`. -/
def IsAffineOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x ∈ I, f x = a * x + b

/-- Definitional unfolding of `Papers.arxiv_2410_12962.IsAffineOn`. -/
theorem isAffineOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsAffineOn f I = (∃ a b : ℝ, ∀ x ∈ I, f x = a * x + b) := by rfl

@[simp, grind =]
theorem isAffineOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsAffineOn f I ↔ ∃ a b : ℝ, ∀ x ∈ I, f x = a * x + b := by rfl

/-- Characterization of affineness on `[a₀, b₀]` (`a₀ < b₀`) via constant secant slopes. -/
theorem isAffineOn_iff_const_slope {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    IsAffineOn f (Set.Icc a₀ b₀) ↔
      ∀ x ∈ Set.Icc a₀ b₀, ∀ y ∈ Set.Icc a₀ b₀, x < y →
        (f y - f x) / (y - x) = (f b₀ - f a₀) / (b₀ - a₀) := by
  constructor
  · rintro ⟨a, b, haff⟩ x hx y hy hxy
    have hx_eq : f x = a * x + b := haff x hx
    have hy_eq : f y = a * y + b := haff y hy
    have ha_eq : f a₀ = a * a₀ + b := haff a₀ ⟨le_rfl, hab.le⟩
    have hb_eq : f b₀ = a * b₀ + b := haff b₀ ⟨hab.le, le_rfl⟩
    have hxy0 : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    have hab0 : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
    rw [hx_eq, hy_eq, ha_eq, hb_eq]
    field_simp [hxy0, hab0]
    ring
  · intro hslope
    let a : ℝ := (f b₀ - f a₀) / (b₀ - a₀)
    refine ⟨a, f a₀ - a * a₀, fun x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · ring
    · have hs := hslope a₀ ⟨le_rfl, hab.le⟩ x hx hax
      have hxa0 : x - a₀ ≠ 0 := sub_ne_zero.mpr hax.ne'
      have hmul : f x - f a₀ = a * (x - a₀) := by
        dsimp only [a]
        rw [← hs, div_mul_cancel₀ _ hxa0]
      linarith

/-- If every triple of points on `functionGraphOn f (Set.Icc a₀ b₀)` is collinear (in the sense of
vanishing planar cross product), then `f` is affine on `Set.Icc a₀ b₀`. -/
theorem isAffineOn_of_collinear {f : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hcol : ∀ p ∈ functionGraphOn f (Set.Icc a₀ b₀),
      ∀ q ∈ functionGraphOn f (Set.Icc a₀ b₀),
      ∀ r ∈ functionGraphOn f (Set.Icc a₀ b₀),
      EuclideanGeometry.planarCross (q - p) (r - p) = 0) :
    IsAffineOn f (Set.Icc a₀ b₀) := by
  rcases lt_trichotomy a₀ b₀ with hab | rfl | hba
  · let p : EuclideanSpace ℝ (Fin 2) := !₂[a₀, f a₀]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[b₀, f b₀]
    have hp : p ∈ functionGraphOn f (Set.Icc a₀ b₀) := ⟨⟨le_rfl, hab.le⟩, by simp [p]⟩
    have hq : q ∈ functionGraphOn f (Set.Icc a₀ b₀) := ⟨⟨hab.le, le_rfl⟩, by simp [q]⟩
    let a : ℝ := (f b₀ - f a₀) / (b₀ - a₀)
    refine ⟨a, f a₀ - a * a₀, fun x hx ↦ ?_⟩
    let r : EuclideanSpace ℝ (Fin 2) := !₂[x, f x]
    have hr : r ∈ functionGraphOn f (Set.Icc a₀ b₀) := ⟨hx, by simp [r]⟩
    have hc := hcol p hp q hq r hr
    rw [EuclideanGeometry.planarCross_def] at hc
    simp only [PiLp.sub_apply, p, q, r, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hba0 : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hmul : (b₀ - a₀) * (f x - f a₀) = (f b₀ - f a₀) * (x - a₀) := by linarith
    have hdiv : f x - f a₀ = a * (x - a₀) := by
      dsimp [a]
      field_simp [hba0]
      linarith
    linarith
  · refine ⟨0, f a₀, fun x hx ↦ ?_⟩
    have hx_eq : x = a₀ := le_antisymm hx.2 hx.1
    subst hx_eq
    ring
  · refine ⟨0, 0, fun x hx ↦ ?_⟩
    exact absurd (hx.1.trans hx.2) hba.not_ge

/-- The unit circle `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` centered at the origin. -/
noncomputable def planeUnitCircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 1

/-- Definitional unfolding of `Papers.arxiv_2410_12962.planeUnitCircle`. -/
theorem planeUnitCircle_def :
    planeUnitCircle = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

@[simp, grind =]
theorem mem_planeUnitCircle_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planeUnitCircle ↔ ‖p‖ = 1 := by
  rw [planeUnitCircle_def, Metric.mem_sphere, dist_zero_right]

/-- Coordinate characterization of membership in `planeUnitCircle`. -/
theorem mem_planeUnitCircle_iff_coord {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planeUnitCircle ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  rw [mem_planeUnitCircle_iff]
  have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  constructor
  · intro h
    rw [← hsq, h, one_pow]
  · intro h
    have hn : ‖p‖ ^ 2 = 1 := by rw [hsq, h]
    nlinarith [norm_nonneg p]

/-- The north pole `(0, 1)` on the planar unit circle. -/
noncomputable def northPole : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- Definitional unfolding of `Papers.arxiv_2410_12962.northPole`. -/
theorem northPole_def : northPole = !₂[(0 : ℝ), 1] := by rfl

@[simp, grind =]
theorem northPole_apply_zero : northPole 0 = 0 := by simp [northPole_def]

@[simp, grind =]
theorem northPole_apply_one : northPole 1 = 1 := by simp [northPole_def]

/-- The south pole `(0, -1)` on the planar unit circle. -/
noncomputable def southPole : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]

/-- Definitional unfolding of `Papers.arxiv_2410_12962.southPole`. -/
theorem southPole_def : southPole = !₂[(0 : ℝ), -1] := by rfl

@[simp, grind =]
theorem southPole_apply_zero : southPole 0 = 0 := by simp [southPole_def]

@[simp, grind =]
theorem southPole_apply_one : southPole 1 = -1 := by simp [southPole_def]

/-- The north pole lies on `planeUnitCircle`. -/
theorem northPole_mem_planeUnitCircle : northPole ∈ planeUnitCircle := by
  rw [mem_planeUnitCircle_iff]
  have hsq : ‖northPole‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg northPole]

/-- The south pole lies on `planeUnitCircle`. -/
theorem southPole_mem_planeUnitCircle : southPole ∈ planeUnitCircle := by
  rw [mem_planeUnitCircle_iff]
  have hsq : ‖southPole‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg southPole]

/-- The north and south poles are distinct. -/
theorem northPole_ne_southPole : northPole ≠ southPole := by
  intro h
  have h1 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  simp only [northPole_apply_one, southPole_apply_one] at h1
  norm_num at h1

/-- A subset `J ⊆ EuclideanSpace ℝ (Fin 2)` is a circle arc if `J ⊆ planeUnitCircle`, `J` is open
in the subspace topology of `planeUnitCircle`, and `J` is connected (hence nonempty). -/
def IsCircleArc (J : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  J ⊆ planeUnitCircle ∧
    IsOpen ((Subtype.val : planeUnitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' J) ∧
    IsConnected J

/-- Definitional unfolding of `Papers.arxiv_2410_12962.IsCircleArc`. -/
theorem isCircleArc_def (J : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCircleArc J =
      (J ⊆ planeUnitCircle ∧
        IsOpen ((Subtype.val : planeUnitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' J) ∧
        IsConnected J) := by
  rfl

@[simp, grind =]
theorem isCircleArc_iff {J : Set (EuclideanSpace ℝ (Fin 2))} :
    IsCircleArc J ↔
      J ⊆ planeUnitCircle ∧
        IsOpen ((Subtype.val : planeUnitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' J) ∧
        IsConnected J := by
  rfl

/-- Every circle arc is nonempty. -/
theorem IsCircleArc.nonempty {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsCircleArc J) :
    J.Nonempty := hJ.2.2.nonempty

/-- Every circle arc is open in `planeUnitCircle`. -/
theorem IsCircleArc.isOpen {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsCircleArc J) :
    IsOpen ((Subtype.val : planeUnitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' J) := hJ.2.1

/-- Linear isometry equivalences preserve circle arcs. -/
theorem IsCircleArc.image_linearIsometryEquiv {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : IsCircleArc J) (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsCircleArc (O '' J) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_planeUnitCircle_iff, O.norm_map]
    exact mem_planeUnitCircle_iff.mp (hJ.1 hp)
  · let g : planeUnitCircle → planeUnitCircle :=
      fun x ↦ ⟨O.symm x.1, by
        rw [mem_planeUnitCircle_iff, O.symm.norm_map]
        exact mem_planeUnitCircle_iff.mp x.2⟩
    have hg : Continuous g :=
      (O.symm.continuous.comp continuous_subtype_val).subtype_mk _
    have hpre : (Subtype.val : planeUnitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' (O '' J) =
        g ⁻¹' ((Subtype.val : planeUnitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' J) := by
      ext x
      simp only [mem_preimage, mem_image, g]
      constructor
      · rintro ⟨p, hp, hpq⟩
        have hsymm : O.symm x.1 = p := by rw [← hpq, O.symm_apply_apply]
        rwa [hsymm]
      · intro hx
        exact ⟨O.symm x.1, hx, O.apply_symm_apply x.1⟩
    rw [hpre]
    exact hJ.2.1.preimage hg
  · exact hJ.2.2.image O O.continuous.continuousOn

/-- Oscillation `ω_f(I) = sup_{x, y ∈ I} |f x - f y|` of `f : ℝ → ℝ` on `I : Set ℝ`. -/
noncomputable def oscillationOn (f : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) '' (I ×ˢ I))

/-- Definitional unfolding of `Papers.arxiv_2410_12962.oscillationOn`. -/
theorem oscillationOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    oscillationOn f I = sSup ((fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) '' (I ×ˢ I)) := by rfl

/-- The oscillation `oscillationOn f I` is always nonnegative. -/
theorem oscillationOn_nonneg (f : ℝ → ℝ) (I : Set ℝ) : 0 ≤ oscillationOn f I := by
  rw [oscillationOn_def]
  exact Real.sSup_nonneg fun y ⟨p, _, hp⟩ ↦ hp ▸ abs_nonneg _

private lemma bddAbove_abs_sub_image_of_isCompact {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsCompact I) (hf : ContinuousOn f I) :
    BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) '' (I ×ˢ I)) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) (I ×ˢ I) := by
    have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) (I ×ˢ I) :=
      hf.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    have hf2 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2) (I ×ˢ I) :=
      hf.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact (hf1.sub hf2).abs
  exact (hI.prod hI).bddAbove_image hcont

/-- On a compact set `I` where `f` is continuous, `|f x - f y| ≤ oscillationOn f I` for
`x, y ∈ I`. -/
theorem abs_sub_le_oscillationOn_of_isCompact {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsCompact I) (hf : ContinuousOn f I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |f x - f y| ≤ oscillationOn f I := by
  rw [oscillationOn_def]
  exact le_csSup (bddAbove_abs_sub_image_of_isCompact hI hf) ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- On `[a, b]` where `f` is continuous, `|f x - f y| ≤ oscillationOn f (Set.Icc a b)` for
`x, y ∈ Set.Icc a b`. -/
theorem abs_sub_le_oscillationOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |f x - f y| ≤ oscillationOn f (Set.Icc a b) :=
  abs_sub_le_oscillationOn_of_isCompact isCompact_Icc hf hx hy

/-- For a continuous function `f` on `[a, b]` (`a ≤ b`), `oscillationOn f (Set.Icc a b)` equals
`sSup (f '' Set.Icc a b) - sInf (f '' Set.Icc a b)`. -/
theorem oscillationOn_eq_sSup_sub_sInf {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    oscillationOn f (Set.Icc a b) = sSup (f '' Set.Icc a b) - sInf (f '' Set.Icc a b) := by
  have hIne : (Set.Icc a b).Nonempty := nonempty_Icc.mpr hab
  have hbdd_hi : BddAbove (f '' Set.Icc a b) := isCompact_Icc.bddAbove_image hf
  have hbdd_lo : BddBelow (f '' Set.Icc a b) := isCompact_Icc.bddBelow_image hf
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hIne hf
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hIne hf
  have hsup_eq : sSup (f '' Set.Icc a b) = f xmax :=
    le_antisymm (csSup_le (hIne.image f) fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hxmax hx)
      (le_csSup hbdd_hi (mem_image_of_mem f hxmax_mem))
  have hinf_eq : sInf (f '' Set.Icc a b) = f xmin :=
    le_antisymm (csInf_le hbdd_lo (mem_image_of_mem f hxmin_mem))
      (le_csInf (hIne.image f) fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hxmin hx)
  apply le_antisymm
  · rw [oscillationOn_def]
    refine csSup_le ((hIne.prod hIne).image _) ?_
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    rw [abs_sub_le_iff, hsup_eq, hinf_eq]
    exact ⟨sub_le_sub (hxmax hp1) (hxmin hp2), sub_le_sub (hxmax hp2) (hxmin hp1)⟩
  · rw [hsup_eq, hinf_eq]
    exact (le_abs_self _).trans (abs_sub_le_oscillationOn hf hxmax_mem hxmin_mem)

/-- Axis-aligned rectangle `[x₁, x₂] × [y₁, y₂]` in `EuclideanSpace ℝ (Fin 2)`. -/
def rectBox (x₁ x₂ y₁ y₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc x₁ x₂ ∧ p 1 ∈ Set.Icc y₁ y₂}

/-- Definitional unfolding of `Papers.arxiv_2410_12962.rectBox`. -/
theorem rectBox_def (x₁ x₂ y₁ y₂ : ℝ) :
    rectBox x₁ x₂ y₁ y₂ = {p | p 0 ∈ Set.Icc x₁ x₂ ∧ p 1 ∈ Set.Icc y₁ y₂} := by rfl

@[simp, grind =]
theorem mem_rectBox_iff {x₁ x₂ y₁ y₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectBox x₁ x₂ y₁ y₂ ↔ x₁ ≤ p 0 ∧ p 0 ≤ x₂ ∧ y₁ ≤ p 1 ∧ p 1 ≤ y₂ := by
  simp [rectBox_def, mem_Icc, and_assoc]

/-- Projecting `[x₁, x₂] × [y₁, y₂]` onto the first coordinate recovers `[x₁, x₂]` whenever
`y₁ ≤ y₂`. -/
theorem image_firstCoord_rectBox {x₁ x₂ y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' rectBox x₁ x₂ y₁ y₂ = Set.Icc x₁ x₂ := by
  ext x
  simp only [mem_image, mem_rectBox_iff, mem_Icc]
  constructor
  · rintro ⟨p, ⟨hx1, hx2, _, _⟩, rfl⟩
    exact ⟨hx1, hx2⟩
  · rintro ⟨hx1, hx2⟩
    exact ⟨!₂[x, y₁], ⟨by simp [hx1], by simp [hx2], by simp, by simp [hy]⟩, by simp⟩

/-- Image of `rectBox x₁ x₂ y₁ y₂` under a non-rotated similitude `x ↦ r • x + b` (`0 < r`). -/
theorem contractingSimilitude_refl_image_rectBox {r : ℝ} (hr : 0 < r)
    (b : EuclideanSpace ℝ (Fin 2)) (x₁ x₂ y₁ y₂ : ℝ) :
    contractingSimilitude r (.refl ℝ (EuclideanSpace ℝ (Fin 2))) b '' rectBox x₁ x₂ y₁ y₂ =
      rectBox (r * x₁ + b 0) (r * x₂ + b 0) (r * y₁ + b 1) (r * y₂ + b 1) := by
  ext q
  simp only [mem_image, mem_rectBox_iff, contractingSimilitude_apply]
  constructor
  · rintro ⟨p, ⟨hx1, hx2, hy1, hy2⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using add_le_add_right (mul_le_mul_of_nonneg_left hx1 hr.le) (b 0)
    · simpa using add_le_add_right (mul_le_mul_of_nonneg_left hx2 hr.le) (b 0)
    · simpa using add_le_add_right (mul_le_mul_of_nonneg_left hy1 hr.le) (b 1)
    · simpa using add_le_add_right (mul_le_mul_of_nonneg_left hy2 hr.le) (b 1)
  · rintro ⟨hqx1, hqx2, hqy1, hqy2⟩
    refine ⟨!₂[(q 0 - b 0) / r, (q 1 - b 1) / r], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero]; exact (le_div_iff₀ hr).mpr (by linarith)
    · simp only [Matrix.cons_val_zero]; exact (div_le_iff₀ hr).mpr (by linarith)
    · simp only [Matrix.cons_val_one]; exact (le_div_iff₀ hr).mpr (by linarith)
    · simp only [Matrix.cons_val_one]; exact (div_le_iff₀ hr).mpr (by linarith)
    · ext i; fin_cases i
      · simp; field_simp [hr.ne']; ring
      · simp; field_simp [hr.ne']; ring

/-- Image of `rectBox x₁ x₂ y₁ y₂` under a half-turn similitude `x ↦ r • (-x) + b` (`0 < r`). -/
theorem contractingSimilitude_neg_image_rectBox {r : ℝ} (hr : 0 < r)
    (b : EuclideanSpace ℝ (Fin 2)) (x₁ x₂ y₁ y₂ : ℝ) :
    contractingSimilitude r (.neg ℝ) b '' rectBox x₁ x₂ y₁ y₂ =
      rectBox (-r * x₂ + b 0) (-r * x₁ + b 0) (-r * y₂ + b 1) (-r * y₁ + b 1) := by
  ext q
  simp only [mem_image, mem_rectBox_iff, contractingSimilitude_apply]
  constructor
  · rintro ⟨p, ⟨hx1, hx2, hy1, hy2⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, LinearIsometryEquiv.coe_neg, PiLp.neg_apply,
        smul_eq_mul]
      nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, LinearIsometryEquiv.coe_neg, PiLp.neg_apply,
        smul_eq_mul]
      nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, LinearIsometryEquiv.coe_neg, PiLp.neg_apply,
        smul_eq_mul]
      nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, LinearIsometryEquiv.coe_neg, PiLp.neg_apply,
        smul_eq_mul]
      nlinarith
  · rintro ⟨hqx1, hqx2, hqy1, hqy2⟩
    refine ⟨!₂[(b 0 - q 0) / r, (b 1 - q 1) / r], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero]; exact (le_div_iff₀ hr).mpr (by linarith)
    · simp only [Matrix.cons_val_zero]; exact (div_le_iff₀ hr).mpr (by linarith)
    · simp only [Matrix.cons_val_one]; exact (le_div_iff₀ hr).mpr (by linarith)
    · simp only [Matrix.cons_val_one]; exact (div_le_iff₀ hr).mpr (by linarith)
    · ext i; fin_cases i
      · simp; field_simp [hr.ne']; ring
      · simp; field_simp [hr.ne']; ring

/-- Minimal axis-aligned rectangle `[a, b] × [inf f, sup f]` framing the graph of `f` on
`[a, b]`. -/
noncomputable def framingRect (f : ℝ → ℝ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  rectBox a b (sInf (f '' Set.Icc a b)) (sSup (f '' Set.Icc a b))

/-- Definitional unfolding of `Papers.arxiv_2410_12962.framingRect`. -/
theorem framingRect_def (f : ℝ → ℝ) (a b : ℝ) :
    framingRect f a b = rectBox a b (sInf (f '' Set.Icc a b)) (sSup (f '' Set.Icc a b)) := by rfl

@[simp, grind =]
theorem mem_framingRect_iff {f : ℝ → ℝ} {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ framingRect f a b ↔
      a ≤ p 0 ∧ p 0 ≤ b ∧ sInf (f '' Set.Icc a b) ≤ p 1 ∧ p 1 ≤ sSup (f '' Set.Icc a b) := by
  simp [framingRect_def]

/-- For a continuous function `f` on `[a, b]`, its graph is contained in `framingRect f a b`. -/
theorem functionGraphOn_subset_framingRect {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    functionGraphOn f (Set.Icc a b) ⊆ framingRect f a b := by
  intro p hp
  rw [mem_functionGraphOn_iff, mem_Icc] at hp
  rw [mem_framingRect_iff]
  have hmem : p 0 ∈ Set.Icc a b := hp.1
  have hbdd_lo : BddBelow (f '' Set.Icc a b) := isCompact_Icc.bddBelow_image hf
  have hbdd_hi : BddAbove (f '' Set.Icc a b) := isCompact_Icc.bddAbove_image hf
  refine ⟨hp.1.1, hp.1.2, ?_, ?_⟩
  · rw [hp.2]
    exact csInf_le hbdd_lo (mem_image_of_mem f hmem)
  · rw [hp.2]
    exact le_csSup hbdd_hi (mem_image_of_mem f hmem)

/-- For a continuous function `f` on a nonempty interval `[a, b]` (`a ≤ b`), the infimum of `f`
is at most the supremum of `f`. -/
theorem sInf_le_sSup_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    sInf (f '' Set.Icc a b) ≤ sSup (f '' Set.Icc a b) := by
  obtain ⟨y, hy⟩ := (nonempty_Icc.mpr hab).image f
  exact (csInf_le (isCompact_Icc.bddBelow_image hf) hy).trans
    (le_csSup (isCompact_Icc.bddAbove_image hf) hy)

/-- Projecting `framingRect f a b` onto the first coordinate recovers `[a, b]` whenever `a ≤ b` and
`f` is continuous on `[a, b]`. -/
theorem image_firstCoord_framingRect {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' framingRect f a b = Set.Icc a b := by
  rw [framingRect_def]
  exact image_firstCoord_rectBox (sInf_le_sSup_on_Icc hab hf)

/-- Unit direction map `p ↦ (p - p₀) / ‖p - p₀‖` from `p₀` to `p` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def directionMap (p₀ p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖p - p₀‖⁻¹ • (p - p₀)

/-- Definitional unfolding of `Papers.arxiv_2410_12962.directionMap`. -/
theorem directionMap_def (p₀ : EuclideanSpace ℝ (Fin 2)) :
    directionMap p₀ = fun p ↦ ‖p - p₀‖⁻¹ • (p - p₀) := by rfl

@[simp, grind =]
theorem directionMap_apply (p₀ p : EuclideanSpace ℝ (Fin 2)) :
    directionMap p₀ p = ‖p - p₀‖⁻¹ • (p - p₀) := by rfl

/-- Swapping arguments negates `directionMap`. -/
theorem directionMap_antisymm (p₀ p : EuclideanSpace ℝ (Fin 2)) :
    directionMap p p₀ = -directionMap p₀ p := by
  rw [directionMap_apply, directionMap_apply, ← neg_sub p p₀, norm_neg, smul_neg]

/-- For `p ≠ p₀`, `directionMap p₀ p` lies on the planar unit circle `planeUnitCircle`. -/
theorem directionMap_mem_planeUnitCircle {p₀ p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ p₀) :
    directionMap p₀ p ∈ planeUnitCircle := by
  have hne : ‖p - p₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  rw [mem_planeUnitCircle_iff, directionMap_apply, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hne]

/-- The direction map on `functionGraphOn f I` never hits `northPole`. -/
theorem directionMap_ne_northPole_of_functionGraphOn {f : ℝ → ℝ} {I : Set ℝ}
    {p₀ p : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ functionGraphOn f I)
    (hp : p ∈ functionGraphOn f I) :
    directionMap p₀ p ≠ northPole := by
  intro h
  by_cases hpeq : p = p₀
  · subst hpeq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp at h1
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [directionMap_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      northPole_apply_zero] at h0
    have hinv : ‖p - p₀‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpeq))
    have hp0 : p 0 = p₀ 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hinv)
    exact hpeq (eq_of_mem_functionGraphOn hp hp₀ hp0)

/-- The direction map on `functionGraphOn f I` never hits `southPole`. -/
theorem directionMap_ne_southPole_of_functionGraphOn {f : ℝ → ℝ} {I : Set ℝ}
    {p₀ p : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ functionGraphOn f I)
    (hp : p ∈ functionGraphOn f I) :
    directionMap p₀ p ≠ southPole := by
  intro h
  by_cases hpeq : p = p₀
  · subst hpeq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp at h1
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [directionMap_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      southPole_apply_zero] at h0
    have hinv : ‖p - p₀‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpeq))
    have hp0 : p 0 = p₀ 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hinv)
    exact hpeq (eq_of_mem_functionGraphOn hp hp₀ hp0)

/-- Equivariance of `directionMap` under a similitude `contractingSimilitude r O b` with `0 < r`. -/
theorem directionMap_contractingSimilitude {r : ℝ} (hr : 0 < r)
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (b p₀ p : EuclideanSpace ℝ (Fin 2)) :
    directionMap (contractingSimilitude r O b p₀) (contractingSimilitude r O b p) =
      O (directionMap p₀ p) := by
  rw [directionMap_apply, directionMap_apply, contractingSimilitude_apply,
    contractingSimilitude_apply]
  have hsub : (r • O p + b) - (r • O p₀ + b) = r • O (p - p₀) := by simp [smul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, O.norm_map, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul, map_smul]

/-- The direction map `p ↦ directionMap p₀ p` is continuous away from `p₀`. -/
theorem continuousOn_directionMap (p₀ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (directionMap p₀) {p | p ≠ p₀} := by
  have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p - p₀) :=
    continuous_id.sub continuous_const
  have hnorm : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p - p₀‖) := hsub.norm
  have hinv : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p - p₀‖⁻¹) {p | p ≠ p₀} :=
    hnorm.continuousOn.inv₀ fun p hp ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  rw [directionMap_def]
  exact hinv.smul hsub.continuousOn

end GraphAndCircleGeometry

end Papers.arxiv_2410_12962
