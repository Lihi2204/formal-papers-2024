module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Rudenko, "Joseph Wolstenholme and
   the Trigonometry of Tetrahedra", arXiv:2401.13188 (v1), https://arxiv.org/abs/2401.13188v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13188.OrthogonalWitnesses
public import Papers.arxiv_2401_13188.EducationalTimesProblems

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wolstenholme's Theorems and Case-1 Erratum Disproof

Formalization of Wolstenholme's tetrahedral trigonometric theorems and the Case-1 erratum
disproof in Daniil Rudenko, *Joseph Wolstenholme and the Trigonometry of Tetrahedra*,
`arXiv:2401.13188v1`, under standard Lean axioms, re-exporting `OrthogonalWitnesses` and
`EducationalTimesProblems`:

* **Case-1 erratum disproof (`Version1.tex:153`)**: explicit refutation
  `not_theoremWolstenholme_literal` of the printed misprint $(l_{13} + l_{34})^2 + \lambda$ on
  `orthogonal123Tetrahedron`.
* **Wolstenholme's theorems (`Version1.tex:149-158, 200`)**: unconditional linear relations
  `cos_edgeDihedralAngle_add_sub_eq_linear` and `theoremWolstenholme_proportional`, repaired
  fraction form `theoremWolstenholme` with $(l_{13} + l_{24})^2 + \lambda$, and balanced-face
  specializations `theoremWolstenholme_balanced_faces` and
  `theoremWolstenholme_balanced_faces_fraction`.
* **Non-vacuity witnesses**: `exists_theoremWolstenholme_non_vacuous` ($u' \ne 0$ and $u' = 0$)
  and `exists_theoremWolstenholme_balanced_faces_non_vacuous`.

## Main declarations

* `Papers.arxiv_2401_13188.cos_edgeDihedralAngle_add_sub_eq_linear`,
  `Papers.arxiv_2401_13188.theoremWolstenholme_proportional`,
  `Papers.arxiv_2401_13188.theoremWolstenholme`,
  `Papers.arxiv_2401_13188.theoremWolstenholme_balanced_faces`,
  `Papers.arxiv_2401_13188.theoremWolstenholme_balanced_faces_fraction`
* `Papers.arxiv_2401_13188.not_theoremWolstenholme_literal`,
  `Papers.arxiv_2401_13188.exists_theoremWolstenholme_non_vacuous`,
  `Papers.arxiv_2401_13188.exists_theoremWolstenholme_balanced_faces_non_vacuous`
-/

public section

namespace Papers.arxiv_2401_13188

open Affine.Simplex EuclideanGeometry

/-! ### 1. Wolstenholme's proportionality, repaired theorem, and balanced-face case -/

section GeneralTheorems

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private lemma cos_add_eq_linear_of_distinct (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Real.cos (T.edgeDihedralAngle i j + T.edgeDihedralAngle k l) =
      (-2 / T.wolstenholmeScale) *
        ((dist (T.points i) (T.points j) + dist (T.points k) (T.points l)) ^ 2 +
          (T.wolstenholmeShift - T.wolstenholmeScale / 2)) := by
  have hu : T.wolstenholmeScale ≠ 0 := T.wolstenholmeScale_pos.ne'
  have h := T.cos_edgeDihedralAngle_add_eq hij hik hil hjk hjl hkl
  field_simp; linarith

private lemma cos_sub_eq_linear_of_distinct (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Real.cos (T.edgeDihedralAngle i j - T.edgeDihedralAngle k l) =
      (-2 / T.wolstenholmeScale) *
        ((dist (T.points i) (T.points j) - dist (T.points k) (T.points l)) ^ 2 +
          (T.wolstenholmeShift - T.wolstenholmeScale / 2)) := by
  have hu : T.wolstenholmeScale ≠ 0 := T.wolstenholmeScale_pos.ne'
  have h := T.cos_edgeDihedralAngle_sub_eq hij hik hil hjk hjl hkl
  field_simp; linarith

/-- Unconditional linear relation between $\cos(\alpha_{ij} \pm \alpha_{kl})$ and
$(l_{ij} \pm l_{kl})^2 + \lambda$ with explicit $\lambda = u' - u/2$ and
$c = -2/u \ne 0$. -/
theorem cos_edgeDihedralAngle_add_sub_eq_linear (T : Affine.Simplex ℝ P 3) :
    let lam := T.wolstenholmeShift - T.wolstenholmeScale / 2
    let c := -2 / T.wolstenholmeScale
    c ≠ 0 ∧
      Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) =
        c * ((dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) =
        c * ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) =
        c * ((dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) =
        c * ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) =
        c * ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) =
        c * ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 + lam) :=
  ⟨div_ne_zero (by norm_num) T.wolstenholmeScale_pos.ne',
    cos_add_eq_linear_of_distinct T (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cos_sub_eq_linear_of_distinct T (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cos_add_eq_linear_of_distinct T (i := 0) (j := 2) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cos_sub_eq_linear_of_distinct T (i := 0) (j := 2) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cos_add_eq_linear_of_distinct T (i := 0) (j := 3) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cos_sub_eq_linear_of_distinct T (i := 0) (j := 3) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Unconditional cleared-denominator proportional form of Wolstenholme's theorem for every
nondegenerate tetrahedron `T`. -/
theorem theoremWolstenholme_proportional (T : Affine.Simplex ℝ P 3) :
    ∃ lam c : ℝ, c ≠ 0 ∧
      Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) =
        c * ((dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) =
        c * ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) =
        c * ((dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) =
        c * ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) =
        c * ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) =
        c * ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 + lam) :=
  ⟨T.wolstenholmeShift - T.wolstenholmeScale / 2, -2 / T.wolstenholmeScale,
    cos_edgeDihedralAngle_add_sub_eq_linear T⟩

private lemma div_eq_const_of_eq_mul_of_ne_zero {a c d : ℝ} (ha : a ≠ 0) (heq : a = c * d) :
    a / d = c := by
  have hd : d ≠ 0 := fun h ↦ ha (by rw [h, mul_zero] at heq; exact heq)
  rw [heq, mul_div_cancel_right₀ c hd]

/-- **Wolstenholme's theorem** (repaired fraction form with `(dist (T.points 0) (T.points 2) +
dist (T.points 1) (T.points 3)) ^ 2 + lam` in the third denominator): whenever all six
sum/difference cosines $\cos(\alpha_{ij} \pm \alpha_{kl})$ are nonzero, the six denominators
with $\lambda = u' - u/2$ are nonzero and all six ratios equal $-2/u$. When any cosine
vanishes, both numerator and denominator $(l_{ij} \pm l_{kl})^2 + (u' - u/2)$ vanish
simultaneously. -/
theorem theoremWolstenholme (T : Affine.Simplex ℝ P 3)
    (h1 : Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) ≠ 0)
    (h2 : Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) ≠ 0)
    (h3 : Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) ≠ 0)
    (h4 : Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) ≠ 0)
    (h5 : Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) ≠ 0)
    (h6 : Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) ≠ 0) :
    ∃ lam : ℝ,
      Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) /
          ((dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 + lam) =
        Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) /
          ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) /
          ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) =
        Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) /
          ((dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) /
          ((dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 + lam) =
        Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) /
          ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) /
          ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) =
        Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) /
          ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) /
          ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) =
        Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) /
          ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 + lam) := by
  obtain ⟨_, e1, e2, e3, e4, e5, e6⟩ := cos_edgeDihedralAngle_add_sub_eq_linear T
  have q1 := div_eq_const_of_eq_mul_of_ne_zero h1 e1
  have q2 := div_eq_const_of_eq_mul_of_ne_zero h2 e2
  have q3 := div_eq_const_of_eq_mul_of_ne_zero h3 e3
  have q4 := div_eq_const_of_eq_mul_of_ne_zero h4 e4
  have q5 := div_eq_const_of_eq_mul_of_ne_zero h5 e5
  have q6 := div_eq_const_of_eq_mul_of_ne_zero h6 e6
  exact ⟨_, q1.trans q2.symm, q2.trans q3.symm, q3.trans q4.symm, q4.trans q5.symm,
    q5.trans q6.symm⟩

private lemma sq_add_sub_sin_sq_of_distinct (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (dist (T.points i) (T.points j) + dist (T.points k) (T.points l)) ^ 2 +
        T.wolstenholmeShift =
      T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle i j + T.edgeDihedralAngle k l) / 2) ^ 2 ∧
    (dist (T.points i) (T.points j) - dist (T.points k) (T.points l)) ^ 2 +
        T.wolstenholmeShift =
      T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle i j - T.edgeDihedralAngle k l) / 2) ^ 2 :=
  ⟨T.sq_edge_add_wolstenholmeShift_eq hij hik hil hjk hjl hkl,
    T.sq_edge_sub_wolstenholmeShift_eq hij hik hil hjk hjl hkl⟩

/-- Balanced face-area specialization of Wolstenholme's theorem: when
$\Delta_0 + \Delta_3 = \Delta_1 + \Delta_2$ (matching faces $234, 123$ vs $134, 124$), the shift
$u' = T.\mathrm{wolstenholmeShift}$ vanishes, simplifying both the cosine linear relations with
$\lambda = -u/2$ and the half-angle sine identities. -/
theorem theoremWolstenholme_balanced_faces (T : Affine.Simplex ℝ P 3)
    (hbal : (T.faceOpposite 0).volume + (T.faceOpposite 3).volume =
      (T.faceOpposite 1).volume + (T.faceOpposite 2).volume) :
    T.wolstenholmeShift = 0 ∧
      (let lam := -T.wolstenholmeScale / 2
       let c := -2 / T.wolstenholmeScale
       Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) =
         c * ((dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
       Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) =
         c * ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
       Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) =
         c * ((dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
       Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) =
         c * ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
       Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) =
         c * ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) ∧
       Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) =
         c * ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 + lam)) ∧
      ((dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 =
        T.wolstenholmeScale *
          Real.sin ((T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) / 2) ^ 2 ∧
       (dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 =
        T.wolstenholmeScale *
          Real.sin ((T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) / 2) ^ 2 ∧
       (dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 =
        T.wolstenholmeScale *
          Real.sin ((T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) / 2) ^ 2 ∧
       (dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 =
        T.wolstenholmeScale *
          Real.sin ((T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) / 2) ^ 2 ∧
       (dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 =
        T.wolstenholmeScale *
          Real.sin ((T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) / 2) ^ 2 ∧
       (dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 =
        T.wolstenholmeScale *
          Real.sin ((T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) / 2) ^ 2) := by
  have hu0 : T.wolstenholmeShift = 0 := T.wolstenholmeShift_eq_zero_iff.mpr (Or.inr (Or.inr hbal))
  obtain ⟨_, e1, e2, e3, e4, e5, e6⟩ := cos_edgeDihedralAngle_add_sub_eq_linear T
  rw [hu0, zero_sub, ← neg_div] at e1 e2 e3 e4 e5 e6
  obtain ⟨s1p, s1m⟩ := sq_add_sub_sin_sq_of_distinct T (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s2p, s2m⟩ := sq_add_sub_sin_sq_of_distinct T (i := 0) (j := 2) (k := 1) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s3p, s3m⟩ := sq_add_sub_sin_sq_of_distinct T (i := 0) (j := 3) (k := 1) (l := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hu0, add_zero] at s1p s1m s2p s2m s3p s3m
  exact ⟨hu0, ⟨e1, e2, e3, e4, e5, e6⟩, ⟨s1p, s1m, s2p, s2m, s3p, s3m⟩⟩

/-- Balanced face-area fraction form of Wolstenholme's theorem: when
$\Delta_0 + \Delta_3 = \Delta_1 + \Delta_2$ and all six sum/difference cosines are nonzero,
the fraction chain holds explicitly with $\lambda = -u/2$. -/
theorem theoremWolstenholme_balanced_faces_fraction (T : Affine.Simplex ℝ P 3)
    (hbal : (T.faceOpposite 0).volume + (T.faceOpposite 3).volume =
      (T.faceOpposite 1).volume + (T.faceOpposite 2).volume)
    (h1 : Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) ≠ 0)
    (h2 : Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) ≠ 0)
    (h3 : Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) ≠ 0)
    (h4 : Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) ≠ 0)
    (h5 : Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) ≠ 0)
    (h6 : Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) ≠ 0) :
    let lam := -T.wolstenholmeScale / 2
    Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) /
        ((dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 + lam) =
      Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) /
        ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
    Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) /
        ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) =
      Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) /
        ((dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
    Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) /
        ((dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 + lam) =
      Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) /
        ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
    Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) /
        ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) =
      Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) /
        ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) ∧
    Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) /
        ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) =
      Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) /
        ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 + lam) := by
  obtain ⟨_, ⟨e1, e2, e3, e4, e5, e6⟩, _⟩ := theoremWolstenholme_balanced_faces T hbal
  have q1 := div_eq_const_of_eq_mul_of_ne_zero h1 e1
  have q2 := div_eq_const_of_eq_mul_of_ne_zero h2 e2
  have q3 := div_eq_const_of_eq_mul_of_ne_zero h3 e3
  have q4 := div_eq_const_of_eq_mul_of_ne_zero h4 e4
  have q5 := div_eq_const_of_eq_mul_of_ne_zero h5 e5
  have q6 := div_eq_const_of_eq_mul_of_ne_zero h6 e6
  exact ⟨q1.trans q2.symm, q2.trans q3.symm, q3.trans q4.symm, q4.trans q5.symm, q5.trans q6.symm⟩

end GeneralTheorems

/-! ### 2. Case-1 Erratum Counterexample and Non-Vacuity Witnesses -/

section RefutationAndWitnesses

private lemma cos_pi_div_two_add (x : ℝ) : Real.cos (Real.pi / 2 + x) = -Real.sin x := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma cos_pi_div_two_sub (x : ℝ) : Real.cos (Real.pi / 2 - x) = Real.sin x := by
  rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma orthogonal123_not_literal :
    ¬ ∃ lam : ℝ,
      Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 1 +
          orthogonal123Tetrahedron.edgeDihedralAngle 2 3) /
          ((dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 1) +
            dist (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 3)) ^ 2 +
            lam) =
        Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 1 -
            orthogonal123Tetrahedron.edgeDihedralAngle 2 3) /
          ((dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 1) -
            dist (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 3)) ^ 2 +
            lam) ∧
      Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 1 -
          orthogonal123Tetrahedron.edgeDihedralAngle 2 3) /
          ((dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 1) -
            dist (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 3)) ^ 2 +
            lam) =
        Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 2 +
            orthogonal123Tetrahedron.edgeDihedralAngle 1 3) /
          ((dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 2) +
            dist (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 3)) ^ 2 +
            lam) ∧
      Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 2 +
          orthogonal123Tetrahedron.edgeDihedralAngle 1 3) /
          ((dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 2) +
            dist (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 3)) ^ 2 +
            lam) =
        Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 2 -
            orthogonal123Tetrahedron.edgeDihedralAngle 1 3) /
          ((dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 2) -
            dist (orthogonal123Tetrahedron.points 1) (orthogonal123Tetrahedron.points 3)) ^ 2 +
            lam) ∧
      Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 2 -
          orthogonal123Tetrahedron.edgeDihedralAngle 1 3) /
          ((dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 2) -
            dist (orthogonal123Tetrahedron.points 1) (orthogonal123Tetrahedron.points 3)) ^ 2 +
            lam) =
        Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 3 +
            orthogonal123Tetrahedron.edgeDihedralAngle 1 2) /
          ((dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 3) +
            dist (orthogonal123Tetrahedron.points 1) (orthogonal123Tetrahedron.points 2)) ^ 2 +
            lam) ∧
      Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 3 +
          orthogonal123Tetrahedron.edgeDihedralAngle 1 2) /
          ((dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 3) +
            dist (orthogonal123Tetrahedron.points 1) (orthogonal123Tetrahedron.points 2)) ^ 2 +
            lam) =
        Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 3 -
            orthogonal123Tetrahedron.edgeDihedralAngle 1 2) /
          ((dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 3) -
            dist (orthogonal123Tetrahedron.points 1) (orthogonal123Tetrahedron.points 2)) ^ 2 +
            lam) := by
  rintro ⟨lam, h12, h23, _, _, _⟩
  let T := orthogonal123Tetrahedron
  obtain ⟨h01, _, _⟩ := orthogonal123Tetrahedron_edgeDihedralAngle_zero
  have hd01 := orthogonal123Tetrahedron_dist_zero_one
  have hd02 := orthogonal123Tetrahedron_dist_zero_two
  have hd13 := orthogonal123Tetrahedron_dist_one_three
  have hd23 := orthogonal123Tetrahedron_dist_two_three
  have hs23 : Real.sin (T.edgeDihedralAngle 2 3) ≠ 0 :=
    (T.sin_edgeDihedralAngle_pos (by decide)).ne'
  set d₁ := (dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 + lam
  set d₂ := (dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam
  have h13_eq : Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) / d₁ =
      Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) /
        ((dist (T.points 0) (T.points 2) + dist (T.points 2) (T.points 3)) ^ 2 + lam) :=
    h12.trans h23
  change Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) / d₁ =
      Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) / d₂ at h12
  rw [h01, cos_pi_div_two_add, cos_pi_div_two_sub] at h12
  have hd_diff : 0 < d₁ - d₂ := by
    dsimp [d₁, d₂]; rw [hd01, hd23]
    have : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hd1_ne : d₁ ≠ 0 := by
    intro h0; rw [h0, div_zero] at h12
    have hd2_zero : d₂ = 0 := by
      by_contra hd2; exact absurd h12.symm (div_ne_zero hs23 hd2)
    linarith
  have hd2_ne : d₂ ≠ 0 := fun h0 ↦
    absurd (by rwa [h0, div_zero] at h12) (div_ne_zero (neg_ne_zero.mpr hs23) hd1_ne)
  have hcross : (-Real.sin (T.edgeDihedralAngle 2 3)) * d₂ =
      Real.sin (T.edgeDihedralAngle 2 3) * d₁ := (div_eq_div_iff hd1_ne hd2_ne).mp h12
  have hd_sum : d₁ + d₂ = 0 :=
    (mul_eq_zero.mp (by linarith : Real.sin (T.edgeDihedralAngle 2 3) * (d₁ + d₂) = 0)).resolve_left
      hs23
  have h13sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hlam : lam = -14 := by
    dsimp [d₁, d₂] at hd_sum; rw [hd01, hd23] at hd_sum
    linear_combination (hd_sum - 2 * h13sq) / 2
  obtain ⟨_, e1, _, e3, _, _, _⟩ := cos_edgeDihedralAngle_add_sub_eq_linear T
  have hu : T.wolstenholmeShift = 0 := orthogonal123Tetrahedron_wolstenholmeShift
  have hs : T.wolstenholmeScale = 28 := orthogonal123Tetrahedron_wolstenholmeScale
  rw [hu, hs] at e1 e3
  have hratio1 : Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) / d₁ = -1 / 14 := by
    rw [show Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) = (-1 / 14) * d₁ by
      rw [e1]; dsimp [d₁]; rw [hlam]; ring, mul_div_cancel_right₀ _ hd1_ne]
  rw [hratio1, e3, hd02, hd13, hd23, hlam] at h13_eq
  have hden_lit_pos : 0 < (2 + Real.sqrt 13) ^ 2 + (-14 : ℝ) := by
    have : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hmul_eq : (-1 / 14 : ℝ) * ((2 + Real.sqrt 13) ^ 2 + -14) =
      (-2 / 28 : ℝ) * ((2 + Real.sqrt 10) ^ 2 + (0 - 28 / 2)) := by
    have h := congrArg (· * ((2 + Real.sqrt 13) ^ 2 + -14)) h13_eq
    rwa [div_mul_cancel₀ _ hden_lit_pos.ne'] at h
  have hsqrt_eq : 2 + Real.sqrt 10 = 2 + Real.sqrt 13 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linarith)
  have hlt : Real.sqrt 10 < Real.sqrt 13 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Disproof of the literal misprinted identity with `(dist (T.points 0) (T.points 2) +
dist (T.points 2) (T.points 3)) ^ 2 + lam` in the third denominator: `orthogonal123Tetrahedron`
has all six sum/difference cosines nonzero yet admits no `lam : ℝ` satisfying the literal
chain, refuting both the general statement and the six-nonzero-cosines specialization. -/
theorem not_theoremWolstenholme_literal :
    (∃ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      (Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) ≠ 0) ∧
      ¬ ∃ lam : ℝ,
        Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) /
            ((dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 + lam) =
          Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) /
            ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
        Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) /
            ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) =
          Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) /
            ((dist (T.points 0) (T.points 2) + dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
        Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) /
            ((dist (T.points 0) (T.points 2) + dist (T.points 2) (T.points 3)) ^ 2 + lam) =
          Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) /
            ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
        Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) /
            ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) =
          Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) /
            ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) ∧
        Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) /
            ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) =
          Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) /
            ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 + lam)) ∧
    ¬ ∀ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3, ∃ lam : ℝ,
      Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) /
          ((dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 + lam) =
        Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) /
          ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) /
          ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 + lam) =
        Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) /
          ((dist (T.points 0) (T.points 2) + dist (T.points 2) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) /
          ((dist (T.points 0) (T.points 2) + dist (T.points 2) (T.points 3)) ^ 2 + lam) =
        Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) /
          ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) /
          ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 + lam) =
        Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) /
          ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) ∧
      Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) /
          ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 + lam) =
        Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) /
          ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 + lam) :=
  ⟨⟨orthogonal123Tetrahedron, orthogonal123Tetrahedron_cos_ne_zero, orthogonal123_not_literal⟩,
    fun h ↦ orthogonal123_not_literal (h orthogonal123Tetrahedron)⟩

/-- Non-vacuity witnesses for `theoremWolstenholme`: both `orthogonalCornerTetrahedron` (with
$u' \ne 0$) and `orthogonal123Tetrahedron` (with $u' = 0$) jointly satisfy all six nonzero-cosine
hypotheses. -/
theorem exists_theoremWolstenholme_non_vacuous :
    (∃ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      T.wolstenholmeShift ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) ≠ 0) ∧
    (∃ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      T.wolstenholmeShift = 0 ∧
        Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) ≠ 0) :=
  ⟨⟨orthogonalCornerTetrahedron, orthogonalCornerTetrahedron_wolstenholmeShift_ne_zero,
      orthogonalCornerTetrahedron_cos_ne_zero⟩,
    ⟨orthogonal123Tetrahedron, orthogonal123Tetrahedron_wolstenholmeShift,
      orthogonal123Tetrahedron_cos_ne_zero⟩⟩

/-- Non-vacuity witness for `theoremWolstenholme_balanced_faces` and
`theoremWolstenholme_balanced_faces_fraction`: `orthogonal123Tetrahedron` jointly satisfies
$\Delta_0 + \Delta_3 = \Delta_1 + \Delta_2$ ($7/2 + 1 = 3 + 3/2$) and all six nonzero-cosine
hypotheses. -/
theorem exists_theoremWolstenholme_balanced_faces_non_vacuous :
    ∃ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      (T.faceOpposite 0).volume + (T.faceOpposite 3).volume =
          (T.faceOpposite 1).volume + (T.faceOpposite 2).volume ∧
        Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) ≠ 0 ∧
        Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) ≠ 0 := by
  refine ⟨orthogonal123Tetrahedron, ?_, orthogonal123Tetrahedron_cos_ne_zero⟩
  obtain ⟨hf0, hf1, hf2, hf3⟩ := orthogonal123Tetrahedron_faceVolumes
  linarith

end RefutationAndWitnesses

end Papers.arxiv_2401_13188

end
