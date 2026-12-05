module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Tsianna
   Dominguez, Mrinal Kanti Roychowdhury, "Conditional quantization for uniform distributions on
   line segments and regular polygons", arXiv:2402.08036, https://arxiv.org/abs/2402.08036.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2402_08036.IntervalQuant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Conditional Quantization for Uniform Distributions on Regular Polygons

Formalization of Section 5 (`\label{sec5}`, Figure 1 `\label{Fig1}`) of Biteng–Caguiat–Dominguez–
Roychowdhury (`arXiv:2402.08036`) under standard Lean axioms, establishing the geometry,
rotational symmetry, boundary-supported conditional optimal configurations, and the unconditional
$1$-dimensional conditional quantization coefficient $\frac{1}{3} m^2 \sin^2(\pi / m)$ for the
uniform probability distribution on the boundary of a regular $m$-sided polygon ($m \ge 3$)
inscribed in the unit circle in $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2402_08036.polyTheta`, `Papers.arxiv_2402_08036.polyVertex`,
  `Papers.arxiv_2402_08036.polyBeta`: polar angles $\theta_j$, vertices $A_j$, and conditional
  vertex set $\beta$ of the regular $m$-sided polygon inscribed in the unit circle.
- `Papers.arxiv_2402_08036.polySideParam`, `Papers.arxiv_2402_08036.polySide`,
  `Papers.arxiv_2402_08036.polyBoundary`, `Papers.arxiv_2402_08036.polyMeasure`: side
  parametrizations, boundary set, and uniform probability measure $P$.
- `Papers.arxiv_2402_08036.polyRot`, `Papers.arxiv_2402_08036.polyAffineT`: counterclockwise
  rotation by $2\pi / m$ and its trigonometric affine expression $T(x, y) = (ax + by, cx + dy)$.
- `Papers.arxiv_2402_08036.polySideCoord`, `Papers.arxiv_2402_08036.polySideGrid`,
  `Papers.arxiv_2402_08036.setDistortion_polySide_ge_and_eq_iff`,
  `Papers.arxiv_2402_08036.sum_card_filter_polySide_eq`: side coordinates, optimal grids, and
  double-counting identity Eq. `(6)`.

## Source correspondence

Corresponds to `main.tex` (Section 5, lines 630–785):
- Figure 1: `polyTheta`, `polyVertex`, `polyBeta`, `polySide`, `polyBoundary`.
- Affine transformation $T$: `polyRot`, `polyAffineT`, `polyAffineT_eq_polyRot`,
  `polyRot_pow_image_polySide_zero`.
- Double-counting identity Eq. `(6)` (`main.tex`, line 678): `sum_card_filter_polySide_eq`.

## Formalization Notes

In Section 5 (`arXiv:2402.08036`, Eq. `(6)`, lines 675–679), the identity
$n_1 + \cdots + n_m = n + m$ for $n_i = \mathrm{card}(\alpha_n \cap A_i A_{i+1})$ assumes
$\alpha_n \subseteq A_1 A_2 \cdots A_m$; for $m = 3, n = 4$, adding the origin $(0, 0)$ to $\beta$
yields distortion $1/6 < 1/4$ (see `Papers/arxiv_2402_08036/PolygonOptimal.lean`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_08036

section PolygonGeometry

/-- Polar angle $\theta_j = \frac{3\pi}{2} - \frac{\pi}{m} + j \frac{2\pi}{m}$ of the $j$-th
vertex of the regular $m$-sided polygon (`j : Fin m`, 0-indexed). -/
noncomputable def polyTheta (m : ℕ) (j : Fin m) : ℝ :=
  3 * Real.pi / 2 - Real.pi / m + (j : ℝ) * (2 * Real.pi / m)

/-- Definitional unfolding of `polyTheta`. -/
theorem polyTheta_def (m : ℕ) (j : Fin m) :
    polyTheta m j = 3 * Real.pi / 2 - Real.pi / m + (j : ℝ) * (2 * Real.pi / m) := rfl

/-- Vertex $A_{j+1} = (\cos \theta_j, \sin \theta_j)$ of the regular $m$-sided polygon inscribed
in the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polyVertex (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (polyTheta m j), Real.sin (polyTheta m j)]

/-- Definitional unfolding of `polyVertex`. -/
theorem polyVertex_def (m : ℕ) (j : Fin m) :
    polyVertex m j =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (polyTheta m j), Real.sin (polyTheta m j)] :=
  rfl

@[simp, grind =]
theorem polyVertex_apply_zero (m : ℕ) (j : Fin m) :
    polyVertex m j 0 = Real.cos (polyTheta m j) := rfl

@[simp, grind =]
theorem polyVertex_apply_one (m : ℕ) (j : Fin m) :
    polyVertex m j 1 = Real.sin (polyTheta m j) := rfl

/-- Every vertex of the regular $m$-sided polygon lies on the unit circle. -/
theorem norm_polyVertex (m : ℕ) (j : Fin m) : ‖polyVertex m j‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, polyVertex_apply_zero, polyVertex_apply_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Cartesian coordinates of the first vertex $A_1 = (-\sin(\pi/m), -\cos(\pi/m))$. -/
theorem polyVertex_zero_eq {m : ℕ} (hm : 3 ≤ m) :
    polyVertex m ⟨0, by omega⟩ = !₂[-Real.sin (Real.pi / m), -Real.cos (Real.pi / m)] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, polyVertex_apply_zero, polyTheta_def, Nat.cast_zero,
      zero_mul, add_zero, Matrix.cons_val_zero]
    have h1 : 3 * Real.pi / 2 - Real.pi / m = (Real.pi / 2 - Real.pi / m) + Real.pi := by ring
    rw [h1, Real.cos_add_pi, Real.cos_pi_div_two_sub]
  · simp only [Fin.mk_one, Fin.isValue, polyVertex_apply_one, polyTheta_def, Nat.cast_zero,
      zero_mul, add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : 3 * Real.pi / 2 - Real.pi / m = (Real.pi / 2 - Real.pi / m) + Real.pi := by ring
    rw [h1, Real.sin_add_pi, Real.sin_pi_div_two_sub]

/-- Cartesian coordinates of the second vertex $A_2 = (\sin(\pi/m), -\cos(\pi/m))$. -/
theorem polyVertex_one_eq {m : ℕ} (hm : 3 ≤ m) :
    polyVertex m ⟨1, by omega⟩ = !₂[Real.sin (Real.pi / m), -Real.cos (Real.pi / m)] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, polyVertex_apply_zero, polyTheta_def, Nat.cast_one,
      one_mul, Matrix.cons_val_zero]
    have h1 : 3 * Real.pi / 2 - Real.pi / m + 2 * Real.pi / m =
        (Real.pi / m + Real.pi / 2) + Real.pi := by ring
    rw [h1, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
  · simp only [Fin.mk_one, Fin.isValue, polyVertex_apply_one, polyTheta_def, Nat.cast_one,
      one_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : 3 * Real.pi / 2 - Real.pi / m + 2 * Real.pi / m =
        (Real.pi / m + Real.pi / 2) + Real.pi := by ring
    rw [h1, Real.sin_add_pi, Real.sin_add_pi_div_two]

/-- Positivity of $\sin(\pi/m)$ for $m \ge 3$. -/
theorem sin_pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < Real.sin (Real.pi / m) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity [Real.pi_pos]
  · have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_lt_self Real.pi_pos (by linarith)

/-- Positivity of $\cos(\pi/m)$ for $m \ge 3$. -/
theorem cos_pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < Real.cos (Real.pi / m) := by
  apply Real.cos_pos_of_mem_Ioo
  refine ⟨?_, ?_⟩
  · linarith [show (0 : ℝ) < Real.pi / m by positivity [Real.pi_pos], Real.pi_pos]
  · have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]

/-- Side length $\ell = \mathrm{dist}(A_1, A_2) = 2\sin(\pi/m)$ for $m \ge 3$. -/
theorem dist_polyVertex_zero_one {m : ℕ} (hm : 3 ≤ m) :
    dist (polyVertex m ⟨0, by omega⟩) (polyVertex m ⟨1, by omega⟩) =
      2 * Real.sin (Real.pi / m) := by
  rw [polyVertex_zero_eq hm, polyVertex_one_eq hm, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sub_self, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  have hs : 0 ≤ Real.sin (Real.pi / m) := (sin_pi_div_pos hm).le
  have hsq : (-Real.sin (Real.pi / m) - Real.sin (Real.pi / m)) ^ 2 =
      (2 * Real.sin (Real.pi / m)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Distinct indices in `Fin m` produce distinct vertices of the regular $m$-gon ($m \ge 3$). -/
theorem polyVertex_injective {m : ℕ} (hm : 3 ≤ m) : Function.Injective (polyVertex m) := by
  intro j₁ j₂ h
  have hcos : Real.cos (polyTheta m j₁) = Real.cos (polyTheta m j₂) := by
    simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  have hsin : Real.sin (polyTheta m j₁) = Real.sin (polyTheta m j₂) := by
    simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  have hsin_sub : Real.sin (polyTheta m j₁ - polyTheta m j₂) = 0 := by
    rw [Real.sin_sub, hsin, hcos]; ring
  have hcos_sub : Real.cos (polyTheta m j₁ - polyTheta m j₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    calc Real.cos (polyTheta m j₂) * Real.cos (polyTheta m j₂) +
          Real.sin (polyTheta m j₂) * Real.sin (polyTheta m j₂)
        = Real.cos (polyTheta m j₂) ^ 2 + Real.sin (polyTheta m j₂) ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq _
  have hdiff_eq : polyTheta m j₁ - polyTheta m j₂ =
      ((j₁ : ℝ) - (j₂ : ℝ)) * (2 * Real.pi / m) := by
    simp only [polyTheta_def]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2pi_pos : 0 < 2 * Real.pi / m := by positivity [Real.pi_pos, hm_pos]
  have hj1 : (j₁ : ℝ) < (m : ℝ) := by exact_mod_cast j₁.isLt
  have hj2 : (j₂ : ℝ) < (m : ℝ) := by exact_mod_cast j₂.isLt
  have hlt_pi : |polyTheta m j₁ - polyTheta m j₂| < 2 * Real.pi := by
    rw [hdiff_eq, abs_mul, abs_of_pos h2pi_pos]
    have habs : |(j₁ : ℝ) - (j₂ : ℝ)| < (m : ℝ) := by
      rw [abs_lt]; constructor <;> linarith [show (0 : ℝ) ≤ (j₁ : ℝ) by positivity,
        show (0 : ℝ) ≤ (j₂ : ℝ) by positivity]
    calc |(j₁ : ℝ) - (j₂ : ℝ)| * (2 * Real.pi / m)
        < (m : ℝ) * (2 * Real.pi / m) := mul_lt_mul_of_pos_right habs h2pi_pos
      _ = 2 * Real.pi := mul_div_cancel₀ _ hm_pos.ne'
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
    have hk_lt : |(k : ℝ) * Real.pi| < 2 * Real.pi := by rwa [hk]
    rw [abs_mul, abs_of_pos Real.pi_pos] at hk_lt
    have hk_abs : |(k : ℝ)| < 2 := by nlinarith [Real.pi_pos]
    rw [abs_lt] at hk_abs
    have hk1 : -2 < k := by exact_mod_cast hk_abs.1
    have hk2 : k < 2 := by exact_mod_cast hk_abs.2
    omega
  rcases hk_cases with rfl | rfl | rfl
  · have hk' : -Real.pi = polyTheta m j₁ - polyTheta m j₂ := by simpa using hk
    rw [hk'.symm, Real.cos_neg, Real.cos_pi] at hcos_sub
    norm_num at hcos_sub
  · have hk' : 0 = polyTheta m j₁ - polyTheta m j₂ := by simpa using hk
    have hzero : ((j₁ : ℝ) - (j₂ : ℝ)) * (2 * Real.pi / m) = 0 := hdiff_eq.symm.trans hk'.symm
    have hsub0 : (j₁ : ℝ) - (j₂ : ℝ) = 0 := (mul_eq_zero.mp hzero).resolve_right h2pi_pos.ne'
    ext; exact_mod_cast sub_eq_zero.mp hsub0
  · have hk' : Real.pi = polyTheta m j₁ - polyTheta m j₂ := by simpa using hk
    rw [hk'.symm, Real.cos_pi] at hcos_sub
    norm_num at hcos_sub

/-- Conditional set $\beta = \{A_1, \dots, A_m\}$ of all vertices of the regular $m$-gon. -/
noncomputable def polyBeta (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image (polyVertex m)

/-- Definitional unfolding of `polyBeta`. -/
theorem polyBeta_def (m : ℕ) :
    polyBeta m = Finset.univ.image (polyVertex m) := rfl

/-- Every vertex belongs to `polyBeta m`. -/
theorem polyVertex_mem_polyBeta (m : ℕ) (j : Fin m) : polyVertex m j ∈ polyBeta m :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- `polyBeta m` has cardinality `m` when `3 ≤ m`. -/
@[simp, grind =]
theorem card_polyBeta {m : ℕ} (hm : 3 ≤ m) : (polyBeta m).card = m := by
  rw [polyBeta_def, Finset.card_image_of_injective _ (polyVertex_injective hm),
    Finset.card_univ, Fintype.card_fin]

/-- Affine parametrization $(1 - t) A_{i+1} + t A_{i+2}$ of the $i$-th side of the regular
$m$-gon (`i : Fin m`, wrapping modulo `m`). -/
noncomputable def polySideParam (m : ℕ) (i : Fin m) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • polyVertex m i + t • polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩

/-- Definitional unfolding of `polySideParam`. -/
theorem polySideParam_def (m : ℕ) (i : Fin m) (t : ℝ) :
    polySideParam m i t =
      (1 - t) • polyVertex m i + t • polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ :=
  rfl

/-- The $i$-th closed side $A_{i+1} A_{i+2}$ of the regular $m$-gon. -/
noncomputable def polySide (m : ℕ) (i : Fin m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  polySideParam m i '' Set.Icc 0 1

/-- Definitional unfolding of `polySide`. -/
theorem polySide_def (m : ℕ) (i : Fin m) :
    polySide m i = polySideParam m i '' Set.Icc 0 1 := rfl

/-- The boundary $A_1 A_2 \cdots A_m = \bigcup_{i=0}^{m-1} A_{i+1} A_{i+2}$ of the regular
$m$-gon. -/
noncomputable def polyBoundary (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i : Fin m, polySide m i

/-- Definitional unfolding of `polyBoundary`. -/
theorem polyBoundary_def (m : ℕ) :
    polyBoundary m = ⋃ i : Fin m, polySide m i := rfl

/-- Left endpoint $A_{i+1}$ lies on `polySide m i`. -/
theorem polyVertex_mem_polySide_left (m : ℕ) (i : Fin m) :
    polyVertex m i ∈ polySide m i :=
  ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [polySideParam_def]⟩

/-- Right endpoint $A_{i+2}$ lies on `polySide m i`. -/
theorem polyVertex_mem_polySide_right (m : ℕ) (i : Fin m) :
    polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ ∈ polySide m i :=
  ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp [polySideParam_def]⟩

/-- Every vertex in `polyBeta m` belongs to `polyBoundary m`. -/
theorem polyBeta_subset_polyBoundary (m : ℕ) :
    (polyBeta m : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m := by
  intro p hp
  simp only [Finset.mem_coe, polyBeta_def, Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  exact Set.mem_iUnion.mpr ⟨i, polyVertex_mem_polySide_left m i⟩

/-- `polySideParam m i` is injective on `ℝ` for `3 ≤ m`. -/
theorem polySideParam_injective {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    Function.Injective (polySideParam m i) := by
  intro t₁ t₂ h
  let i' : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩
  have hne : polyVertex m i' ≠ polyVertex m i := by
    intro heq
    have hidx : (i.1 + 1) % m = i.1 := congr_arg Fin.val (polyVertex_injective hm heq)
    have hi := i.isLt
    by_cases hi1 : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi1] at hidx; omega
    · have hi_eq : i.1 + 1 = m := by omega
      rw [hi_eq, Nat.mod_self] at hidx; omega
  have hsub : (t₁ - t₂) • (polyVertex m i' - polyVertex m i) = 0 := by
    have h0 : polySideParam m i t₁ - polySideParam m i t₂ = 0 := sub_eq_zero.mpr h
    simp only [polySideParam_def] at h0
    calc (t₁ - t₂) • (polyVertex m i' - polyVertex m i)
        = ((1 - t₁) • polyVertex m i + t₁ • polyVertex m i') -
            ((1 - t₂) • polyVertex m i + t₂ • polyVertex m i') := by
          module
      _ = 0 := h0
  rcases smul_eq_zero.mp hsub with ht | hv
  · exact sub_eq_zero.mp ht
  · exact absurd (sub_eq_zero.mp hv) hne

end PolygonGeometry

section PolygonSymmetry

private lemma trig_rot_id (θ a b : ℝ) :
    Real.cos θ * (Real.cos θ * a - Real.sin θ * b) +
      Real.sin θ * (Real.sin θ * a + Real.cos θ * b) = a := by
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination a * hsc

/-- Counterclockwise rotation by $2\pi / m$ as an isometry equivalence of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polyRot (m : ℕ) : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun p := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![Real.cos (2 * Real.pi / m) * p 0 - Real.sin (2 * Real.pi / m) * p 1,
      Real.sin (2 * Real.pi / m) * p 0 + Real.cos (2 * Real.pi / m) * p 1]
  invFun p := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![Real.cos (2 * Real.pi / m) * p 0 + Real.sin (2 * Real.pi / m) * p 1,
      -Real.sin (2 * Real.pi / m) * p 0 + Real.cos (2 * Real.pi / m) * p 1]
  left_inv p := by
    ext i; fin_cases i
    · have h := trig_rot_id (2 * Real.pi / m) (p 0) (p 1)
      simpa using h
    · have h := trig_rot_id (2 * Real.pi / m) (p 1) (-p 0)
      dsimp only [Fin.mk_one, Fin.isValue, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  right_inv p := by
    ext i; fin_cases i
    · have h := trig_rot_id (2 * Real.pi / m) (p 0) (-p 1)
      dsimp only [Fin.zero_eta, Fin.isValue, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    · have h := trig_rot_id (2 * Real.pi / m) (p 1) (p 0)
      dsimp only [Fin.mk_one, Fin.isValue, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  isometry_toFun := by
    refine Isometry.of_dist_eq fun p q ↦ ?_
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
    congr 1
    have hsc : Real.cos (2 * Real.pi / m) ^ 2 + Real.sin (2 * Real.pi / m) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * hsc

@[simp, grind =]
theorem polyRot_apply_zero (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    polyRot m p 0 = Real.cos (2 * Real.pi / m) * p 0 - Real.sin (2 * Real.pi / m) * p 1 := rfl

@[simp, grind =]
theorem polyRot_apply_one (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    polyRot m p 1 = Real.sin (2 * Real.pi / m) * p 0 + Real.cos (2 * Real.pi / m) * p 1 := rfl

/-- Explicit trigonometric affine transformation $T(x, y) = (ax + by, cx + dy)$ from Section 5
(`main.tex`, lines 708–712). -/
noncomputable def polyAffineT (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let a := (1 / 2 : ℝ) * (Real.sin (3 * Real.pi / m) * (Real.sin (Real.pi / m))⁻¹ - 1)
  let b := (1 / 2 : ℝ) * (-Real.sin (3 * Real.pi / m) * (Real.cos (Real.pi / m))⁻¹ -
    Real.tan (Real.pi / m))
  let c := (1 / 2 : ℝ) * (Real.cos (Real.pi / m) * (Real.sin (Real.pi / m))⁻¹ -
    Real.cos (3 * Real.pi / m) * (Real.sin (Real.pi / m))⁻¹)
  let d := (1 / 2 : ℝ) * (Real.cos (3 * Real.pi / m) * (Real.cos (Real.pi / m))⁻¹ + 1)
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a * p 0 + b * p 1, c * p 0 + d * p 1]

/-- Definitional unfolding of `polyAffineT`. -/
theorem polyAffineT_def (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    polyAffineT m p =
      let a := (1 / 2 : ℝ) * (Real.sin (3 * Real.pi / m) * (Real.sin (Real.pi / m))⁻¹ - 1)
      let b := (1 / 2 : ℝ) * (-Real.sin (3 * Real.pi / m) * (Real.cos (Real.pi / m))⁻¹ -
        Real.tan (Real.pi / m))
      let c := (1 / 2 : ℝ) * (Real.cos (Real.pi / m) * (Real.sin (Real.pi / m))⁻¹ -
        Real.cos (3 * Real.pi / m) * (Real.sin (Real.pi / m))⁻¹)
      let d := (1 / 2 : ℝ) * (Real.cos (3 * Real.pi / m) * (Real.cos (Real.pi / m))⁻¹ + 1)
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a * p 0 + b * p 1, c * p 0 + d * p 1] := rfl

/-- The trigonometric affine map `polyAffineT m` coincides identically with the counterclockwise
rotation `polyRot m` by $2\pi / m$ for every $m \ge 3$. -/
theorem polyAffineT_eq_polyRot {m : ℕ} (hm : 3 ≤ m) (p : EuclideanSpace ℝ (Fin 2)) :
    polyAffineT m p = polyRot m p := by
  set α : ℝ := Real.pi / m
  have hs : Real.sin α ≠ 0 := (sin_pi_div_pos hm).ne'
  have hc : Real.cos α ≠ 0 := (cos_pi_div_pos hm).ne'
  have h3 : 3 * Real.pi / m = 2 * α + α := by dsimp [α]; ring
  have h2 : 2 * Real.pi / m = 2 * α := by dsimp [α]; ring
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hsin3 : Real.sin (3 * Real.pi / m) =
      Real.sin α * (2 * Real.cos (2 * α) + 1) := by
    rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]; ring
  have hcos3 : Real.cos (3 * Real.pi / m) =
      Real.cos α * (2 * Real.cos (2 * α) - 1) := by
    rw [h3, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination -2 * Real.cos α * hsc
  have hsin3_alt : Real.sin (3 * Real.pi / m) + Real.sin α =
      2 * Real.cos α * Real.sin (2 * α) := by
    rw [hsin3, Real.sin_two_mul, Real.cos_two_mul]; ring
  have hcos3_alt : Real.cos α - Real.cos (3 * Real.pi / m) =
      2 * Real.sin α * Real.sin (2 * α) := by
    rw [hcos3, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination -4 * Real.cos α * hsc
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, polyAffineT_def, polyRot_apply_zero,
      WithLp.equiv_symm_apply, Matrix.cons_val_zero, Real.tan_eq_sin_div_cos, h2]
    change (1 / 2 : ℝ) * (Real.sin (3 * Real.pi / m) * (Real.sin α)⁻¹ - 1) * p 0 +
      (1 / 2 : ℝ) * (-Real.sin (3 * Real.pi / m) * (Real.cos α)⁻¹ - Real.sin α / Real.cos α) * p 1 =
      Real.cos (2 * α) * p 0 - Real.sin (2 * α) * p 1
    have hb : -((Real.sin (3 * Real.pi / m)) * (Real.cos α)⁻¹ + Real.sin α / Real.cos α) =
        -2 * Real.sin (2 * α) := by
      have h1 : Real.sin (3 * Real.pi / m) * (Real.cos α)⁻¹ + Real.sin α / Real.cos α =
          (Real.sin (3 * Real.pi / m) + Real.sin α) / Real.cos α := by ring
      rw [h1, hsin3_alt]
      field_simp [hc]
    have hb2 : (1 / 2 : ℝ) *
        (-Real.sin (3 * Real.pi / m) * (Real.cos α)⁻¹ - Real.sin α / Real.cos α) =
        -Real.sin (2 * α) := by linarith
    rw [hb2, hsin3]
    field_simp [hs]
    ring
  · simp only [Fin.mk_one, Fin.isValue, polyAffineT_def, polyRot_apply_one,
      WithLp.equiv_symm_apply, h2]
    change (1 / 2 : ℝ) * (Real.cos α * (Real.sin α)⁻¹ -
        Real.cos (3 * Real.pi / m) * (Real.sin α)⁻¹) * p 0 +
      (1 / 2 : ℝ) * (Real.cos (3 * Real.pi / m) * (Real.cos α)⁻¹ + 1) * p 1 =
      Real.sin (2 * α) * p 0 + Real.cos (2 * α) * p 1
    have hc_eq : (1 / 2 : ℝ) * (Real.cos α * (Real.sin α)⁻¹ -
        Real.cos (3 * Real.pi / m) * (Real.sin α)⁻¹) = Real.sin (2 * α) := by
      have h1 : Real.cos α * (Real.sin α)⁻¹ - Real.cos (3 * Real.pi / m) * (Real.sin α)⁻¹ =
          (Real.cos α - Real.cos (3 * Real.pi / m)) / Real.sin α := by ring
      rw [h1, hcos3_alt]
      field_simp [hs]
    rw [hc_eq, hcos3]
    field_simp [hc]
    ring

/-- Rotating vertex $A_{j+1}$ counterclockwise by $2\pi / m$ yields vertex $A_{j+2}$
(modulo $m$). -/
theorem polyRot_polyVertex {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    polyRot m (polyVertex m j) = polyVertex m ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  have hadd : polyTheta m j + 2 * Real.pi / m =
      polyTheta m ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ +
        (if j.1 + 1 = m then 2 * Real.pi else 0) := by
    simp only [polyTheta_def]
    split_ifs with hwrap
    · have hmod : (j.1 + 1) % m = 0 := by rw [hwrap, Nat.mod_self]
      have hj : (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hwrap
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      simp only [hmod, Nat.cast_zero, zero_mul, add_zero]
      calc 3 * Real.pi / 2 - Real.pi / m + (j : ℝ) * (2 * Real.pi / m) + 2 * Real.pi / m
          = 3 * Real.pi / 2 - Real.pi / m + ((j : ℝ) + 1) * (2 * Real.pi / m) := by ring
        _ = 3 * Real.pi / 2 - Real.pi / m + (m : ℝ) * (2 * Real.pi / m) := by rw [hj]
        _ = 3 * Real.pi / 2 - Real.pi / m + 2 * Real.pi := by rw [mul_div_cancel₀ _ hm0]
    · have hlt : j.1 + 1 < m := by omega
      have hmod : (j.1 + 1) % m = j.1 + 1 := Nat.mod_eq_of_lt hlt
      simp only [hmod, Nat.cast_add, Nat.cast_one, add_zero]
      ring
  ext i
  fin_cases i
  · dsimp only
    simp only [Fin.zero_eta, Fin.isValue, polyRot_apply_zero, polyVertex_apply_zero,
      polyVertex_apply_one]
    have hcos : Real.cos (2 * Real.pi / m) * Real.cos (polyTheta m j) -
        Real.sin (2 * Real.pi / m) * Real.sin (polyTheta m j) =
        Real.cos (polyTheta m j + 2 * Real.pi / m) := by
      rw [Real.cos_add]; ring
    rw [hcos, hadd]
    split_ifs <;> simp [Real.cos_add_two_pi]
  · dsimp only
    simp only [Fin.mk_one, Fin.isValue, polyRot_apply_one, polyVertex_apply_zero,
      polyVertex_apply_one]
    have hsin : Real.sin (2 * Real.pi / m) * Real.cos (polyTheta m j) +
        Real.cos (2 * Real.pi / m) * Real.sin (polyTheta m j) =
        Real.sin (polyTheta m j + 2 * Real.pi / m) := by
      rw [Real.sin_add]; ring
    rw [hsin, hadd]
    split_ifs <;> simp [Real.sin_add_two_pi]

/-- Iterating `polyRot m` $k$ times maps vertex $A_{j+1}$ to $A_{(j+k) \bmod m + 1}$. -/
theorem polyRot_pow_polyVertex {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (j : Fin m) :
    (polyRot m ^ k) (polyVertex m j) =
      polyVertex m ⟨(j.1 + k) % m, Nat.mod_lt _ (by omega)⟩ := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, IsometryEquiv.coe_one, id_eq, add_zero]
    congr 1; ext; exact (Nat.mod_eq_of_lt j.isLt).symm
  | succ k ih =>
    rw [pow_succ', IsometryEquiv.coe_mul, Function.comp_apply, ih, polyRot_polyVertex hm]
    congr 1; ext; dsimp only
    rw [Nat.add_mod ((j.1 + k) % m) 1 m, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- `polyRot m ^ k` is linear on `EuclideanSpace ℝ (Fin 2)`. -/
theorem polyRot_pow_smul_add (m k : ℕ) (a b : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    (polyRot m ^ k) (a • p + b • q) = a • (polyRot m ^ k) p + b • (polyRot m ^ k) q := by
  induction k generalizing p q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', IsometryEquiv.coe_mul, Function.comp_apply, ih]
    have h1 : polyRot m (a • (polyRot m ^ k) p + b • (polyRot m ^ k) q) =
        a • polyRot m ((polyRot m ^ k) p) + b • polyRot m ((polyRot m ^ k) q) := by
      ext i; fin_cases i <;> simp <;> ring
    exact h1

/-- `(polyRot m ^ i.1)` maps the parametrization of side `0` (`A_1 A_2`) onto side `i`
(`A_{i+1} A_{i+2}`). -/
theorem polyRot_pow_polySideParam {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (t : ℝ) :
    (polyRot m ^ i.1) (polySideParam m ⟨0, by omega⟩ t) = polySideParam m i t := by
  rw [polySideParam_def, polyRot_pow_smul_add, polyRot_pow_polyVertex hm,
    polyRot_pow_polyVertex hm, polySideParam_def]
  congr 2
  · congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
  · congr 1; ext
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < m), add_comm]

/-- Image of the base side $A_1 A_2$ under $T^{i-1}$ equals side $A_i A_{i+1}$ (`main.tex`,
line 716). -/
theorem polyRot_pow_image_polySide_zero {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (polyRot m ^ i.1 : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) ''
      polySide m ⟨0, by omega⟩ = polySide m i := by
  rw [polySide_def, polySide_def, ← Set.image_comp]
  exact Set.image_congr fun t _ ↦ polyRot_pow_polySideParam hm i t

/-- Vertical offset vector `(0, -cos(π/m))` of the horizontal base side $A_1 A_2$. -/
noncomputable def polyBaseOffset (m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -Real.cos (Real.pi / m)]

/-- Definitional unfolding of `polyBaseOffset`. -/
theorem polyBaseOffset_def (m : ℕ) :
    polyBaseOffset m = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -Real.cos (Real.pi / m)] := rfl

@[simp, grind =]
theorem polyBaseOffset_apply_zero (m : ℕ) : polyBaseOffset m 0 = 0 := rfl

@[simp, grind =]
theorem polyBaseOffset_apply_one (m : ℕ) : polyBaseOffset m 1 = -Real.cos (Real.pi / m) := rfl

/-- Isometric arc-length parametrization $u \mapsto R_i(\mathrm{embedReal}(u) + (0, -\cos(\pi/m)))$
mapping $[-\sin(\pi/m), \sin(\pi/m)]$ onto side `i` of the regular $m$-gon. -/
noncomputable def polySideIsom (m : ℕ) (i : Fin m) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (polyRot m ^ i.1) (embedReal u + polyBaseOffset m)

/-- Definitional unfolding of `polySideIsom`. -/
theorem polySideIsom_def (m : ℕ) (i : Fin m) (u : ℝ) :
    polySideIsom m i u = (polyRot m ^ i.1) (embedReal u + polyBaseOffset m) := rfl

/-- Base side isometric parametrization (`i = 0`). -/
theorem polySideIsom_zero {m : ℕ} (hm : 3 ≤ m) (u : ℝ) :
    polySideIsom m ⟨0, by omega⟩ u = embedReal u + polyBaseOffset m := by
  simp [polySideIsom_def]

/-- `(polyRot m ^ i.1)` maps `polySideIsom m ⟨0, _⟩ u` to `polySideIsom m i u`. -/
theorem polyRot_pow_polySideIsom {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (u : ℝ) :
    (polyRot m ^ i.1) (polySideIsom m ⟨0, by omega⟩ u) = polySideIsom m i u := by
  simp [polySideIsom_def]

/-- `polyRot m ^ m = 1` for `3 ≤ m`. -/
theorem polyRot_pow_m {m : ℕ} (hm : 3 ≤ m) : polyRot m ^ m = 1 := by
  have hrot_r : ∀ (r : ℕ) (w : EuclideanSpace ℝ (Fin 2)),
      (polyRot m ^ r) w =
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![Real.cos ((r : ℝ) * (2 * Real.pi / m)) * w 0 -
              Real.sin ((r : ℝ) * (2 * Real.pi / m)) * w 1,
            Real.sin ((r : ℝ) * (2 * Real.pi / m)) * w 0 +
              Real.cos ((r : ℝ) * (2 * Real.pi / m)) * w 1] := by
    intro r
    induction r with
    | zero => intro w; ext a; fin_cases a <;> simp
    | succ r ih =>
      intro w
      rw [pow_succ', IsometryEquiv.coe_mul, Function.comp_apply, ih]
      ext a; fin_cases a
      · simp only [Fin.zero_eta, Fin.isValue, polyRot_apply_zero,
          WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Nat.cast_succ]
        have hang : ((r : ℝ) + 1) * (2 * Real.pi / m) =
            2 * Real.pi / m + (r : ℝ) * (2 * Real.pi / m) := by ring
        rw [hang, Real.cos_add, Real.sin_add]; ring
      · simp only [Fin.mk_one, Fin.isValue, polyRot_apply_one,
          WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Nat.cast_succ]
        have hang : ((r : ℝ) + 1) * (2 * Real.pi / m) =
            2 * Real.pi / m + (r : ℝ) * (2 * Real.pi / m) := by ring
        rw [hang, Real.cos_add, Real.sin_add]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2pi : (m : ℝ) * (2 * Real.pi / m) = 2 * Real.pi := by field_simp [hm_pos.ne']
  ext p k
  simp only [IsometryEquiv.coe_one, id_eq]
  rw [hrot_r]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, WithLp.equiv_symm_apply,
      Matrix.cons_val_zero, h2pi, Real.cos_two_pi, Real.sin_two_pi]; ring
  · simp only [Fin.mk_one, Fin.isValue, WithLp.equiv_symm_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, h2pi, Real.cos_two_pi, Real.sin_two_pi]; ring

/-- `polySideIsom m i` is an isometry from `ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_polySideIsom (m : ℕ) (i : Fin m) : Isometry (polySideIsom m i) := by
  refine (polyRot m ^ i.1).isometry.comp ?_
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_add_right, isometry_embedReal.dist_eq]

/-- Relation between `polySideParam m i t` (`t ∈ [0, 1]`) and `polySideIsom m i u`
(`u = (2t - 1) sin(π/m) ∈ [-sin(π/m), sin(π/m)]`). -/
theorem polySideParam_eq_polySideIsom {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (t : ℝ) :
    polySideParam m i t = polySideIsom m i ((2 * t - 1) * Real.sin (Real.pi / m)) := by
  rw [← polyRot_pow_polySideParam hm i t, polySideIsom]
  congr 1
  have h1 : (⟨(0 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨1, by omega⟩ := by
    ext; exact Nat.mod_eq_of_lt (by omega)
  rw [polySideParam_def, h1, polyVertex_zero_eq hm, polyVertex_one_eq hm]
  ext k
  fin_cases k <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, embedReal_apply_zero, embedReal_apply_one,
      polyBaseOffset]
    ring

/-- Side `i` is the isometric image of `[-\sin(\pi/m), \sin(\pi/m)]` under `polySideIsom m i`. -/
theorem polySide_eq_image_polySideIsom {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    polySide m i =
      polySideIsom m i '' Set.Icc (-Real.sin (Real.pi / m)) (Real.sin (Real.pi / m)) := by
  have hs : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos hm
  rw [polySide_def]
  simp_rw [polySideParam_eq_polySideIsom hm i]
  rw [← Set.image_image]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    constructor <;> nlinarith
  · rintro ⟨hu1, hu2⟩
    refine ⟨(u / Real.sin (Real.pi / m) + 1) / 2, ⟨?_, ?_⟩, ?_⟩
    · have : -1 ≤ u / Real.sin (Real.pi / m) := (le_div_iff₀ hs).mpr (by linarith)
      linarith
    · have : u / Real.sin (Real.pi / m) ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
      linarith
    · field_simp [hs.ne']; ring

private lemma mod_add_sub_mod {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + (b + m - a) % m) % m = b := by
  by_cases hab : a ≤ b
  · have h1 : b + m - a = (b - a) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : b - a < m),
      Nat.add_sub_of_le hab, Nat.mod_eq_of_lt hb]
  · have h1 : b + m - a < m := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : a + (b + m - a) = b + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma mod_sub_add_mod {m a b : ℕ} (ha : a < m) (hb : b < m) :
    ((b + m - a) % m + a) % m = b := by
  rw [add_comm]
  exact mod_add_sub_mod ha hb

private lemma mod_pred_succ {m k : ℕ} (hm : 3 ≤ m) (hk : k < m) :
    ((k + m - 1) % m + 1) % m = k := by
  simpa [Nat.add_sub_assoc (by omega : 1 ≤ m)] using mod_sub_add_mod (by omega : 1 < m) hk

/-- Vertical coordinate of vertex $A_{k+1}$: strictly greater than $-\cos(\pi/m)$ for
$2 \le k \le m - 1$. -/
private lemma polyVertex_apply_one_gt {m : ℕ} (hm : 3 ≤ m) {k : Fin m}
    (hk2 : 2 ≤ k.1) : -Real.cos (Real.pi / m) < polyVertex m k 1 := by
  simp only [polyVertex_apply_one, polyTheta_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpi_pos : 0 < Real.pi / m := div_pos Real.pi_pos hm_pos
  set ψ : ℝ := (2 * (k : ℝ) - 1) * (Real.pi / m)
  have hθ : 3 * Real.pi / 2 - Real.pi / m + (k : ℝ) * (2 * Real.pi / m) =
      (ψ + Real.pi / 2) + Real.pi := by dsimp [ψ]; ring
  rw [hθ, Real.sin_add_pi, Real.sin_add_pi_div_two, neg_lt_neg_iff]
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_le : (k : ℝ) ≤ (m : ℝ) - 1 := by
    have : k.1 ≤ m - 1 := Nat.le_pred_of_lt k.isLt
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast]; exact_mod_cast this
  have hψ_lo : Real.pi / m < ψ := by
    dsimp [ψ]; nlinarith
  have hψ_hi : ψ < 2 * Real.pi - Real.pi / m := by
    have h1 : ψ ≤ (2 * (m : ℝ) - 3) * (Real.pi / m) := by dsimp [ψ]; nlinarith
    have h2 : (2 * (m : ℝ) - 3) * (Real.pi / m) = 2 * Real.pi - 3 * (Real.pi / m) := by
      field_simp [hm_pos.ne']
    linarith
  by_cases hψ_pi : ψ ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hpi_pos.le hψ_pi hψ_lo
  · push Not at hψ_pi
    have h2pi_sub : Real.cos (2 * Real.pi - ψ) = Real.cos ψ := Real.cos_two_pi_sub ψ
    rw [← h2pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hpi_pos.le (by linarith) (by linarith)

/-- Any point in `polySide m ⟨0, _⟩ ∩ polySide m j` with `j ≠ 0` is a vertex in `polyBeta m`. -/
private lemma polySide_zero_inter_subset_polyBeta {m : ℕ} (hm : 3 ≤ m) {j : Fin m}
    (hj0 : j ≠ ⟨0, by omega⟩) :
    polySide m ⟨0, by omega⟩ ∩ polySide m j ⊆ (polyBeta m : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro p ⟨hp0, hpj⟩
  have hp0_y : p 1 = -Real.cos (Real.pi / m) := by
    rcases hp0 with ⟨t, _, rfl⟩
    rw [polySideParam_eq_polySideIsom hm ⟨0, by omega⟩ t, polySideIsom]
    simp [polyBaseOffset]
  rcases hpj with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  let j' : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ j.pos⟩
  have hy_eq : polySideParam m j t 1 =
      (1 - t) * polyVertex m j 1 + t * polyVertex m j' 1 := by
    simp [polySideParam_def, j']
  have hj_ge : -Real.cos (Real.pi / m) ≤ polyVertex m j 1 := by
    by_cases hj1 : j.1 = 1
    · have : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [this, polyVertex_one_eq hm]; simp
    · exact (polyVertex_apply_one_gt hm
        (by have : j.1 ≠ 0 := Fin.val_ne_of_ne hj0; omega)).le
  have hj'_ge : -Real.cos (Real.pi / m) ≤ polyVertex m j' 1 := by
    by_cases hj'0 : j'.1 = 0
    · have : j' = ⟨0, by omega⟩ := Fin.ext hj'0
      rw [this, polyVertex_zero_eq hm]; simp
    · by_cases hj'1 : j'.1 = 1
      · have : j' = ⟨1, by omega⟩ := Fin.ext hj'1
        rw [this, polyVertex_one_eq hm]; simp
      · exact (polyVertex_apply_one_gt hm (by omega)).le
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
  · simp [polySideParam_def, polyVertex_mem_polyBeta]
  · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
    · simp [polySideParam_def, polyVertex_mem_polyBeta]
    · exfalso
      have hor : -Real.cos (Real.pi / m) < polyVertex m j 1 ∨
          -Real.cos (Real.pi / m) < polyVertex m j' 1 := by
        by_cases hj1 : j.1 = 1
        · right
          have hj'2 : j'.1 = 2 := by dsimp [j']; rw [hj1]; exact Nat.mod_eq_of_lt (by omega)
          exact polyVertex_apply_one_gt hm (by omega)
        · left
          have : j.1 ≠ 0 := Fin.val_ne_of_ne hj0
          exact polyVertex_apply_one_gt hm (by omega)
      rcases hor with hlt | hlt
      · nlinarith [show 0 < 1 - t by linarith]
      · nlinarith [show 0 < 1 - t by linarith]

/-- Distinct sides `polySide m i` and `polySide m j` (`i ≠ j`) intersect only at vertices in
`polyBeta m`. -/
theorem polySide_inter_subset_polyBeta {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    polySide m i ∩ polySide m j ⊆ (polyBeta m : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro p ⟨hpi, hpj⟩
  let rotInv := (polyRot m ^ i.1).symm
  have hrot_param : ∀ (k : Fin m) (t : ℝ), rotInv (polySideParam m k t) =
      polySideParam m ⟨(k.1 + m - i.1) % m, Nat.mod_lt _ (by omega)⟩ t := by
    intro k t
    apply (polyRot m ^ i.1).injective
    rw [(polyRot m ^ i.1).apply_symm_apply, ← polyRot_pow_polySideParam hm k t,
      ← polyRot_pow_polySideParam hm ⟨(k.1 + m - i.1) % m, Nat.mod_lt _ (by omega)⟩ t]
    have hpow : (polyRot m ^ i.1) ((polyRot m ^ ((k.1 + m - i.1) % m))
        (polySideParam m ⟨0, by omega⟩ t)) =
        (polyRot m ^ (i.1 + (k.1 + m - i.1) % m)) (polySideParam m ⟨0, by omega⟩ t) := by
      rw [add_comm, pow_add, IsometryEquiv.coe_mul, Function.comp_apply]
    rw [hpow]
    have hk_mod1 : (i.1 + (k.1 + m - i.1) % m) % m = k.1 % m := by
      rw [mod_add_sub_mod i.isLt k.isLt, Nat.mod_eq_of_lt k.isLt]
    have hk_mod2 : ((i.1 + (k.1 + m - i.1) % m) + 1) % m = (k.1 + 1) % m := by
      rw [Nat.add_mod, hk_mod1, ← Nat.add_mod]
    simp only [polySideParam_def, polyRot_pow_smul_add, polyRot_pow_polyVertex hm, zero_add]
    congr 2
    · congr 1; ext; dsimp only; exact hk_mod1.symm
    · congr 1; ext; dsimp only
      rw [Nat.mod_add_mod, Nat.mod_add_mod, add_comm 1 k.1, add_comm 1 (i.1 + (k.1 + m - i.1) % m)]
      exact hk_mod2.symm
  have hpi' : rotInv p ∈ polySide m ⟨0, by omega⟩ := by
    rcases hpi with ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [hrot_param]
    have h0 : (i.1 + m - i.1) % m = 0 := by
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    congr 1; ext; dsimp only; exact h0.symm
  let j_rot : Fin m := ⟨(j.1 + m - i.1) % m, Nat.mod_lt _ (by omega)⟩
  have hpj' : rotInv p ∈ polySide m j_rot := by
    rcases hpj with ⟨t, ht, rfl⟩
    exact ⟨t, ht, (hrot_param j t).symm⟩
  have hj_rot_ne : j_rot ≠ ⟨0, by omega⟩ := by
    intro heq
    have hv : (j.1 + m - i.1) % m = 0 := congr_arg Fin.val heq
    have hji := mod_add_sub_mod i.isLt j.isLt
    rw [hv, add_zero, Nat.mod_eq_of_lt i.isLt] at hji
    exact hij (Fin.ext hji)
  have hbeta := polySide_zero_inter_subset_polyBeta hm hj_rot_ne ⟨hpi', hpj'⟩
  simp only [Finset.mem_coe, polyBeta_def, Finset.mem_image, Finset.mem_univ, true_and] at hbeta ⊢
  obtain ⟨k, hk⟩ := hbeta
  refine ⟨⟨(k.1 + i.1) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
  have hp_eq : p = (polyRot m ^ i.1) (polyVertex m k) := by
    rw [hk]; exact ((polyRot m ^ i.1).apply_symm_apply p).symm
  rw [hp_eq, polyRot_pow_polyVertex hm]

/-- Vertex `polyVertex m k` lies on `polySide m i` iff `k = i` or `k = (i + 1) % m`. -/
theorem polyVertex_mem_polySide_iff {m : ℕ} (hm : 3 ≤ m) (i k : Fin m) :
    polyVertex m k ∈ polySide m i ↔
      k = i ∨ k = ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ := by
  constructor
  · intro hk_mem
    by_cases hki : k = i
    · exact Or.inl hki
    · by_cases hki1 : k = ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩
      · exact Or.inr hki1
      · exfalso
        have hrot : (polyRot m ^ i.1).symm (polyVertex m k) =
            polyVertex m ⟨(k.1 + m - i.1) % m, Nat.mod_lt _ (by omega)⟩ := by
          apply (polyRot m ^ i.1).injective
          rw [(polyRot m ^ i.1).apply_symm_apply, polyRot_pow_polyVertex hm]
          congr 1; ext; dsimp only; exact (mod_sub_add_mod i.isLt k.isLt).symm
        have hmem0 : (polyRot m ^ i.1).symm (polyVertex m k) ∈ polySide m ⟨0, by omega⟩ := by
          have : polySide m i = (polyRot m ^ i.1 : _ ≃ᵢ _) '' polySide m ⟨0, by omega⟩ :=
            (polyRot_pow_image_polySide_zero hm i).symm
          rw [this] at hk_mem
          rcases hk_mem with ⟨q, hq, hq_eq⟩
          rw [← hq_eq, (polyRot m ^ i.1).symm_apply_apply]
          exact hq
        rw [hrot] at hmem0
        rcases hmem0 with ⟨t, ⟨ht0, ht1⟩, ht_eq⟩
        have hy : polySideParam m ⟨0, by omega⟩ t 1 =
            polyVertex m ⟨(k.1 + m - i.1) % m, Nat.mod_lt _ (by omega)⟩ 1 :=
          congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) ht_eq
        rw [polySideParam_eq_polySideIsom hm ⟨0, by omega⟩ t, polySideIsom] at hy
        simp only [pow_zero, IsometryEquiv.coe_one, id_eq, PiLp.add_apply, embedReal_apply_one,
          polyBaseOffset, WithLp.equiv_symm_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_add] at hy
        have hge2 : 2 ≤ (k.1 + m - i.1) % m := by
          by_contra hlt2
          push Not at hlt2
          rcases (by omega : (k.1 + m - i.1) % m = 0 ∨ (k.1 + m - i.1) % m = 1) with h0 | h1
          · have hki' := mod_add_sub_mod i.isLt k.isLt
            rw [h0, add_zero, Nat.mod_eq_of_lt i.isLt] at hki'
            exact hki (Fin.ext hki'.symm)
          · have hki' := mod_add_sub_mod i.isLt k.isLt
            rw [h1] at hki'
            exact hki1 (Fin.ext hki'.symm)
        have hgt := polyVertex_apply_one_gt hm
          (k := ⟨(k.1 + m - i.1) % m, Nat.mod_lt _ (by omega)⟩) hge2
        linarith
  · rintro (h | h) <;> rw [h]
    · exact polyVertex_mem_polySide_left m i
    · exact polyVertex_mem_polySide_right m i

end PolygonSymmetry

section PolygonMeasure

/-- Uniform probability measure $P$ on the boundary of the regular $m$-sided polygon, defined as
the normalized sum of arc-length pushforward measures along the $m$ sides. -/
noncomputable def polyMeasure (m : ℕ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((m : ℝ≥0∞)⁻¹) • ∑ i : Fin m, (volume.restrict (Set.Icc (0 : ℝ) 1)).map (polySideParam m i)

/-- Definitional unfolding of `polyMeasure`. -/
theorem polyMeasure_def (m : ℕ) :
    polyMeasure m =
      ((m : ℝ≥0∞)⁻¹) •
        ∑ i : Fin m, (volume.restrict (Set.Icc (0 : ℝ) 1)).map (polySideParam m i) := rfl

/-- `polySideParam m i` is continuous on `ℝ`. -/
theorem continuous_polySideParam (m : ℕ) (i : Fin m) : Continuous (polySideParam m i) := by
  unfold polySideParam
  fun_prop

/-- `polySide m i` is compact and hence Borel-measurable. -/
theorem isCompact_polySide (m : ℕ) (i : Fin m) : IsCompact (polySide m i) :=
  isCompact_Icc.image (continuous_polySideParam m i)

/-- `polySide m i` is measurable. -/
theorem measurableSet_polySide (m : ℕ) (i : Fin m) : MeasurableSet (polySide m i) :=
  (isCompact_polySide m i).measurableSet

/-- `polyMeasure m` is a probability measure for `3 ≤ m`. -/
theorem isProbabilityMeasure_polyMeasure {m : ℕ} (hm : 3 ≤ m) :
    IsProbabilityMeasure (polyMeasure m) where
  measure_univ := by
    rw [polyMeasure_def, smul_apply, ← Measure.sum_fintype,
      Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, smul_eq_mul]
    have hterm : ∀ i : Fin m,
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (polySideParam m i)) Set.univ = 1 := by
      intro i
      rw [Measure.map_apply (continuous_polySideParam m i).measurable MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc]
      simp
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
    exact ENNReal.inv_mul_cancel hm0 hm_top

/-- `polyMeasure m` assigns zero mass to singletons when `3 ≤ m`. -/
theorem nullSingletonClass_polyMeasure {m : ℕ} (hm : 3 ≤ m) :
    NullSingletonClass (polyMeasure m) where
  measure_singleton p := by
    rw [polyMeasure_def, smul_apply, ← Measure.sum_fintype,
      Measure.sum_apply _ (measurableSet_singleton p), tsum_fintype]
    have hzero : ∀ i : Fin m,
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (polySideParam m i)) {p} = 0 := by
      intro i
      rw [Measure.map_apply (continuous_polySideParam m i).measurable (measurableSet_singleton p)]
      by_cases hex : ∃ t, polySideParam m i t = p
      · obtain ⟨t₀, rfl⟩ := hex
        have hsub : (polySideParam m i) ⁻¹' {polySideParam m i t₀} ⊆ {t₀} :=
          fun t ht ↦ polySideParam_injective hm i ht
        exact measure_mono_null hsub (by simp)
      · have hempty : (polySideParam m i) ⁻¹' {p} = ∅ := by
          ext t
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ hex ⟨t, h⟩
        rw [hempty, measure_empty]
    simp [hzero]

/-- Restricted measure `(polyMeasure m).restrict (polySide m i)` equals the `i`-th normalized
pushforward summand (`3 ≤ m`). -/
theorem polyMeasure_restrict_polySide {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (polyMeasure m).restrict (polySide m i) =
      ((m : ℝ≥0∞)⁻¹) • (volume.restrict (Set.Icc (0 : ℝ) 1)).map (polySideParam m i) := by
  rw [polyMeasure_def, Measure.restrict_smul, ← Measure.sum_fintype,
    Measure.restrict_sum_of_countable, Measure.sum_fintype]
  congr 1
  rw [Finset.sum_eq_single i]
  · ext E hE
    rw [Measure.restrict_apply hE,
      Measure.map_apply (continuous_polySideParam m i).measurable
        (hE.inter (measurableSet_polySide m i)),
      Measure.map_apply (continuous_polySideParam m i).measurable hE,
      Measure.restrict_apply ((continuous_polySideParam m i).measurable
        (hE.inter (measurableSet_polySide m i))),
      Measure.restrict_apply ((continuous_polySideParam m i).measurable hE)]
    congr 1; ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, Set.mem_image_of_mem _ h.2⟩, h.2⟩⟩
  · intro j _ hji
    rw [Measure.restrict_eq_zero,
      Measure.map_apply (continuous_polySideParam m j).measurable (measurableSet_polySide m i),
      Measure.restrict_apply
        ((continuous_polySideParam m j).measurable (measurableSet_polySide m i))]
    have hsub : ((polySideParam m j) ⁻¹' polySide m i) ∩ Set.Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
      intro t ⟨ht_side, ht_icc⟩
      have hmem_inter : polySideParam m j t ∈ polySide m i ∩ polySide m j :=
        ⟨ht_side, Set.mem_image_of_mem _ ht_icc⟩
      have hbeta := polySide_inter_subset_polyBeta hm hji.symm hmem_inter
      simp only [Finset.mem_coe, polyBeta_def, Finset.mem_image, Finset.mem_univ,
        true_and] at hbeta
      obtain ⟨k, hk⟩ := hbeta
      have hk_j : polyVertex m k ∈ polySide m j := hk ▸ Set.mem_image_of_mem _ ht_icc
      rcases (polyVertex_mem_polySide_iff hm j k).mp hk_j with hk_eq | hk_eq
      · left
        apply polySideParam_injective hm j
        rw [← hk, hk_eq]; simp [polySideParam_def]
      · right
        apply polySideParam_injective hm j
        rw [← hk, hk_eq]; simp [polySideParam_def]
    refine measure_mono_null hsub ?_
    rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]
  · intro hi_not; exact absurd (Finset.mem_univ i) hi_not

/-- Set distortion on side `i` reduces to the 1D interval integral of
`minSqDist γ ∘ polySideIsom m i` over `[-\sin(\pi/m), \sin(\pi/m)]`. -/
theorem setDistortion_polySide_eq_integral {m : ℕ} (hm : 3 ≤ m)
    (γ : Finset (EuclideanSpace ℝ (Fin 2))) (i : Fin m) :
    setDistortion (polyMeasure m) γ (polySide m i) =
      (2 * (m : ℝ) * Real.sin (Real.pi / m))⁻¹ *
        ∫ u in (-Real.sin (Real.pi / m))..(Real.sin (Real.pi / m)),
          minSqDist γ (polySideIsom m i u) := by
  have hs : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [setDistortion_def, polyMeasure_restrict_polySide hm i, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_map (continuous_polySideParam m i).aemeasurable
      (continuous_minSqDist γ).aestronglyMeasurable]
  have h1d : ∫ t in Set.Icc (0 : ℝ) 1, minSqDist γ (polySideParam m i t) =
      (2 * Real.sin (Real.pi / m))⁻¹ *
        ∫ u in (-Real.sin (Real.pi / m))..(Real.sin (Real.pi / m)),
          minSqDist γ (polySideIsom m i u) := by
    simp_rw [polySideParam_eq_polySideIsom hm i]
    have hIoc : ∫ t in Set.Icc (0 : ℝ) 1,
        minSqDist γ (polySideIsom m i ((2 * t - 1) * Real.sin (Real.pi / m))) =
        ∫ t in (0 : ℝ)..1,
          minSqDist γ (polySideIsom m i ((2 * t - 1) * Real.sin (Real.pi / m))) := by
      rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [hIoc]
    have hcomp := intervalIntegral.integral_comp_mul_sub
      (fun x ↦ minSqDist γ (polySideIsom m i x)) (a := (0 : ℝ)) (b := 1)
      (c := 2 * Real.sin (Real.pi / m)) (d := Real.sin (Real.pi / m)) (by positivity)
    have hfun : (fun t : ℝ ↦
        minSqDist γ (polySideIsom m i
          ((2 * Real.sin (Real.pi / m)) * t - Real.sin (Real.pi / m)))) =
        (fun t : ℝ ↦
          minSqDist γ (polySideIsom m i ((2 * t - 1) * Real.sin (Real.pi / m)))) := by
      ext t; congr 2; ring
    rw [← hfun, hcomp, smul_eq_mul]
    congr 2 <;> ring
  rw [h1d]
  field_simp [hm_pos.ne', hs.ne']

/-- Global distortion under `polyMeasure m` decomposes as the sum of `setDistortion` over the `m`
sides (`3 ≤ m`). -/
theorem distortion_polyMeasure_eq_sum_sides {m : ℕ} (hm : 3 ≤ m)
    (γ : Finset (EuclideanSpace ℝ (Fin 2))) :
    distortion (polyMeasure m) γ = ∑ i : Fin m, setDistortion (polyMeasure m) γ (polySide m i) := by
  have hprob : IsProbabilityMeasure (polyMeasure m) := isProbabilityMeasure_polyMeasure hm
  have hsum_meas : polyMeasure m =
      Measure.sum (fun i : Fin m ↦ (polyMeasure m).restrict (polySide m i)) := by
    rw [Measure.sum_fintype]
    simp_rw [polyMeasure_restrict_polySide hm]
    rw [polyMeasure_def, Finset.smul_sum]
  obtain ⟨C, hC⟩ := (isCompact_iUnion (isCompact_polySide m)).bddAbove_image
    (continuous_minSqDist γ).continuousOn
  have hint_sum : Integrable (minSqDist γ)
      (Measure.sum (fun i : Fin m ↦ (polyMeasure m).restrict (polySide m i))) := by
    rw [← hsum_meas]
    refine Integrable.of_bound (continuous_minSqDist γ).aestronglyMeasurable (max C 0) ?_
    have hmeas_bad : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ¬‖minSqDist γ x‖ ≤ max C 0} :=
      (isClosed_le (continuous_norm.comp (continuous_minSqDist γ))
        continuous_const).isOpen_compl.measurableSet
    have hzero : ∀ i : Fin m,
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (polySideParam m i))
          {x | ¬‖minSqDist γ x‖ ≤ max C 0} = 0 := by
      intro i
      rw [Measure.map_apply (continuous_polySideParam m i).measurable hmeas_bad,
        Measure.restrict_apply ((continuous_polySideParam m i).measurable hmeas_bad)]
      refine measure_mono_null (fun t ht ↦ ?_) measure_empty
      exfalso
      apply ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (minSqDist_nonneg γ _)]
      exact le_trans
        (hC ⟨polySideParam m i t, Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ ht.2⟩, rfl⟩)
        (le_max_left C 0)
    rw [ae_iff]
    simp only [polyMeasure_def, smul_apply, ← Measure.sum_fintype,
      Measure.sum_apply _ hmeas_bad, tsum_fintype, hzero, Finset.sum_const_zero, smul_zero]
  rw [distortion_def]
  conv_lhs => rw [hsum_meas]
  rw [integral_sum_measure hint_sum, tsum_fintype]
  rfl

end PolygonMeasure

section PolygonBoundaryOptimality

/-- Classical decidability of membership in side `i` of the regular `m`-gon. -/
noncomputable local instance instDecidablePredMemPolySide (m : ℕ) (i : Fin m) :
    DecidablePred (· ∈ polySide m i) :=
  Classical.decPred _

/-- Signed 1D coordinate of `p` along side `i`
(`∈ [-sin(π/m), sin(π/m)]` when `p ∈ polySide m i`). -/
noncomputable def polySideCoord (m : ℕ) (i : Fin m) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((polyRot m ^ i.1).symm p - polyBaseOffset m) 0

/-- Definitional unfolding of `polySideCoord`. -/
theorem polySideCoord_def (m : ℕ) (i : Fin m) (p : EuclideanSpace ℝ (Fin 2)) :
    polySideCoord m i p = ((polyRot m ^ i.1).symm p - polyBaseOffset m) 0 := rfl

/-- `polySideCoord m i` is the left inverse of `polySideIsom m i`. -/
@[simp, grind =]
theorem polySideCoord_polySideIsom (m : ℕ) (i : Fin m) (u : ℝ) :
    polySideCoord m i (polySideIsom m i u) = u := by
  simp [polySideCoord, polySideIsom, polyBaseOffset]

/-- Squared Euclidean distance from `polySideIsom m i u` to `p` decomposes orthogonally into
`(u - polySideCoord m i p) ^ 2` plus the squared normal offset. -/
theorem sq_dist_polySideIsom_eq (m : ℕ) (i : Fin m) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    dist (polySideIsom m i u) p ^ 2 =
      (u - polySideCoord m i p) ^ 2 +
        (((polyRot m ^ i.1).symm p - polyBaseOffset m) 1) ^ 2 := by
  have hdist : dist (polySideIsom m i u) p =
      dist (embedReal u) ((polyRot m ^ i.1).symm p - polyBaseOffset m) := by
    rw [polySideIsom, ← (polyRot m ^ i.1).symm.dist_eq,
      (polyRot m ^ i.1).symm_apply_apply, dist_eq_norm, dist_eq_norm]
    congr 1; abel
  set w := (polyRot m ^ i.1).symm p - polyBaseOffset m
  have hw : w = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w 0, w 1] := by
    ext k; fin_cases k <;> rfl
  rw [hdist, hw, sq_dist_embedReal_vec]
  rfl

/-- `polySideCoord m i` is injective on `polySide m i`. -/
theorem polySideCoord_injOn_polySide {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    Set.InjOn (polySideCoord m i) (polySide m i) := by
  rw [polySide_eq_image_polySideIsom hm i]
  rintro _ ⟨u₁, _, rfl⟩ _ ⟨u₂, _, rfl⟩ h
  simp only [polySideCoord_polySideIsom] at h
  rw [h]

/-- Optimal $k$-point equally spaced codebook on side `i` including both endpoints ($k \ge 2$). -/
noncomputable def polySideGrid (m : ℕ) (i : Fin m) (k : ℕ) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  (gridBothSet (-Real.sin (Real.pi / m)) (Real.sin (Real.pi / m)) k).image (polySideIsom m i)

/-- Definitional unfolding of `polySideGrid`. -/
theorem polySideGrid_def (m : ℕ) (i : Fin m) (k : ℕ) :
    polySideGrid m i k =
      (gridBothSet (-Real.sin (Real.pi / m)) (Real.sin (Real.pi / m)) k).image (polySideIsom m i) :=
  rfl

/-- Cardinality of `polySideGrid m i k` is `k` when `3 ≤ m` and `2 ≤ k`. -/
@[simp, grind =]
theorem card_polySideGrid {m : ℕ} (hm : 3 ≤ m) (i : Fin m) {k : ℕ} (hk : 2 ≤ k) :
    (polySideGrid m i k).card = k := by
  have hs : -Real.sin (Real.pi / m) < Real.sin (Real.pi / m) := by
    linarith [sin_pi_div_pos hm]
  rw [polySideGrid_def,
    Finset.card_image_of_injective _ (isometry_polySideIsom m i).injective,
    card_gridBothSet hs hk]

/-- Every point of `polySideGrid m i k` lies on `polySide m i` (`3 ≤ m`, `2 ≤ k`). -/
theorem polySideGrid_subset_polySide {m : ℕ} (hm : 3 ≤ m) (i : Fin m) {k : ℕ} (hk : 2 ≤ k) :
    (polySideGrid m i k : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polySide m i := by
  have hs : -Real.sin (Real.pi / m) ≤ Real.sin (Real.pi / m) := by
    linarith [sin_pi_div_pos hm]
  rw [polySideGrid_def, polySide_eq_image_polySideIsom hm i, Finset.coe_image]
  exact Set.image_mono (gridBothSet_subset_Icc hs hk)

/-- Left vertex $A_{i+1}$ belongs to `polySideGrid m i k` (`3 ≤ m`, `1 ≤ k`). -/
theorem polyVertex_left_mem_polySideGrid {m : ℕ} (hm : 3 ≤ m) (i : Fin m)
    {k : ℕ} (hk : 1 ≤ k) : polyVertex m i ∈ polySideGrid m i k := by
  rw [polySideGrid_def, Finset.mem_image]
  refine ⟨-Real.sin (Real.pi / m),
    left_mem_gridBothSet (-Real.sin (Real.pi / m)) (Real.sin (Real.pi / m)) hk, ?_⟩
  have h0 : polySideParam m i 0 = polyVertex m i := by simp [polySideParam_def]
  rw [← h0, polySideParam_eq_polySideIsom hm i 0]
  congr 1; ring

/-- Right vertex $A_{i+2}$ belongs to `polySideGrid m i k` (`3 ≤ m`, `2 ≤ k`). -/
theorem polyVertex_right_mem_polySideGrid {m : ℕ} (hm : 3 ≤ m) (i : Fin m)
    {k : ℕ} (hk : 2 ≤ k) :
    polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ ∈ polySideGrid m i k := by
  rw [polySideGrid_def, Finset.mem_image]
  refine ⟨Real.sin (Real.pi / m),
    right_mem_gridBothSet (-Real.sin (Real.pi / m)) (Real.sin (Real.pi / m)) hk, ?_⟩
  have h1 : polySideParam m i 1 = polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ := by
    simp [polySideParam_def]
  rw [← h1, polySideParam_eq_polySideIsom hm i 1]
  congr 1; ring

/-- Explicit Cartesian coordinates of `polySideGrid m ⟨0, _⟩ n₁` (`\eqref{eqMe44}`, line 683). -/
theorem polySideGrid_zero_eq {m : ℕ} (hm : 3 ≤ m) (n₁ : ℕ) :
    polySideGrid m ⟨0, by omega⟩ n₁ =
      Finset.univ.image (fun j : Fin n₁ ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![-Real.sin (Real.pi / m) +
              2 * (j : ℝ) * Real.sin (Real.pi / m) / ((n₁ : ℝ) - 1),
            -Real.cos (Real.pi / m)]) := by
  rw [polySideGrid_def, gridBothSet_def, Finset.image_image]
  congr 1; ext j k
  simp only [Function.comp_apply, polySideIsom, pow_zero, IsometryEquiv.coe_one, id_eq,
    gridBoth_def, polyBaseOffset]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, embedReal_apply_zero,
      WithLp.equiv_symm_apply, Matrix.cons_val_zero, add_zero]
    ring
  · simp [Fin.mk_one, Fin.isValue]

/-- Set distortion on `polySide m i` for a codebook `γ_i ⊆ polySide m i` reduces to the 1D
interval integral of `minSqDist (γ_i.image (polySideCoord m i))`. -/
theorem setDistortion_polySide_of_subset {m : ℕ} (hm : 3 ≤ m) (i : Fin m)
    {γ_i : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (γ_i : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polySide m i) :
    setDistortion (polyMeasure m) γ_i (polySide m i) =
      (2 * (m : ℝ) * Real.sin (Real.pi / m))⁻¹ *
        ∫ u in (-Real.sin (Real.pi / m))..(Real.sin (Real.pi / m)),
          minSqDist (γ_i.image (polySideCoord m i)) u := by
  rw [setDistortion_polySide_eq_integral hm γ_i i]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have himg : γ_i = (γ_i.image (polySideCoord m i)).image (polySideIsom m i) := by
    rw [Finset.image_image]
    ext p
    simp only [Finset.mem_image, Function.comp_apply]
    constructor
    · intro hp
      refine ⟨p, hp, ?_⟩
      obtain ⟨t, _, rfl⟩ := hsub hp
      rw [polySideParam_eq_polySideIsom hm i t, polySideCoord_polySideIsom]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨t, _, rfl⟩ := hsub hq
      rw [polySideParam_eq_polySideIsom hm i t] at hq ⊢
      rwa [polySideCoord_polySideIsom]
  conv_lhs => rw [himg]
  exact minSqDist_image_isometry (isometry_polySideIsom m i) _ u

/-- Sharp lower bound and uniqueness for `setDistortion` on side `i` when both endpoints belong
to `γ_i ⊆ polySide m i` and `γ_i.card = k` (`2 ≤ k`). -/
theorem setDistortion_polySide_ge_and_eq_iff {m : ℕ} (hm : 3 ≤ m) (i : Fin m)
    {γ_i : Finset (EuclideanSpace ℝ (Fin 2))}
    (hleft : polyVertex m i ∈ γ_i)
    (hright : polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ ∈ γ_i)
    (hsub : (γ_i : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polySide m i)
    {k : ℕ} (hk : 2 ≤ k) (hcard : γ_i.card = k) :
    Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * ((k : ℝ) - 1) ^ 2) ≤
      setDistortion (polyMeasure m) γ_i (polySide m i) ∧
    (setDistortion (polyMeasure m) γ_i (polySide m i) =
      Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * ((k : ℝ) - 1) ^ 2) ↔
        γ_i = polySideGrid m i k) := by
  set s : ℝ := Real.sin (Real.pi / m)
  have hs : 0 < s := sin_pi_div_pos hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let S := γ_i.image (polySideCoord m i)
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injOn (polySideCoord_injOn_polySide hm i |>.mono hsub), hcard]
  have hS_left : -s ∈ S := by
    refine Finset.mem_image.mpr ⟨polyVertex m i, hleft, ?_⟩
    have h0 : polySideParam m i 0 = polyVertex m i := by simp [polySideParam_def]
    rw [← h0, polySideParam_eq_polySideIsom hm i 0, polySideCoord_polySideIsom]
    dsimp [s]; ring
  have hS_right : s ∈ S := by
    refine Finset.mem_image.mpr ⟨polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩, hright, ?_⟩
    have h1 : polySideParam m i 1 = polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ := by
      simp [polySideParam_def]
    rw [← h1, polySideParam_eq_polySideIsom hm i 1, polySideCoord_polySideIsom]
    dsimp [s]; ring
  have hS_sub : (S : Set ℝ) ⊆ Set.Icc (-s) s := by
    intro u hu
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    have hp_side := hsub hp
    rw [polySide_eq_image_polySideIsom hm i] at hp_side
    obtain ⟨v, hv, rfl⟩ := hp_side
    simpa [polySideCoord_polySideIsom] using hv
  have hge1d := integral_minSqDist_ge_both hS_left hS_right hS_sub hk hS_card
  have heq1d := integral_minSqDist_eq_both_iff (by linarith : -s < s)
    hS_left hS_right hS_sub hk hS_card
  have hval : (2 * (m : ℝ) * s)⁻¹ * ((s - -s) ^ 3 / (12 * ((k : ℝ) - 1) ^ 2)) =
      s ^ 2 / (3 * (m : ℝ) * ((k : ℝ) - 1) ^ 2) := by
    field_simp [hm_pos.ne', hs.ne', hk1.ne']
    ring
  rw [setDistortion_polySide_of_subset hm i hsub]
  refine ⟨?_, ?_⟩
  · rw [← hval]
    exact mul_le_mul_of_nonneg_left hge1d (by positivity)
  · rw [← hval, mul_right_inj' (inv_ne_zero (by positivity)), heq1d]
    constructor
    · intro hS_eq
      ext p
      rw [polySideGrid_def, Finset.mem_image]
      constructor
      · intro hp
        have hcoord : polySideCoord m i p ∈ S := Finset.mem_image_of_mem _ hp
        rw [hS_eq] at hcoord
        refine ⟨polySideCoord m i p, hcoord, ?_⟩
        obtain ⟨t, _, rfl⟩ := hsub hp
        rw [polySideParam_eq_polySideIsom hm i t, polySideCoord_polySideIsom]
      · rintro ⟨u, hu, rfl⟩
        have hmem : u ∈ gridBothSet (-s) s k := hu
        rw [← hS_eq] at hmem
        obtain ⟨q, hq, hcq⟩ := Finset.mem_image.mp hmem
        obtain ⟨t, _, rfl⟩ := hsub hq
        rw [polySideParam_eq_polySideIsom hm i t] at hq hcq
        rw [polySideCoord_polySideIsom] at hcq
        rw [← hcq]; exact hq
    · rintro rfl
      ext u
      simp only [S, polySideGrid_def, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        simpa [polySideCoord_polySideIsom] using hv
      · intro hu
        exact ⟨polySideIsom m i u, ⟨u, hu, rfl⟩, polySideCoord_polySideIsom m i u⟩

/-- Exact side distortion of `polySideGrid m i k` (`3 ≤ m`, `2 ≤ k`). -/
theorem setDistortion_polySideGrid {m : ℕ} (hm : 3 ≤ m) (i : Fin m) {k : ℕ} (hk : 2 ≤ k) :
    setDistortion (polyMeasure m) (polySideGrid m i k) (polySide m i) =
      Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * ((k : ℝ) - 1) ^ 2) :=
  ((setDistortion_polySide_ge_and_eq_iff hm i
    (polyVertex_left_mem_polySideGrid hm i (by omega))
    (polyVertex_right_mem_polySideGrid hm i hk)
    (polySideGrid_subset_polySide hm i hk)
    hk (card_polySideGrid hm i hk)).2).mpr rfl

/-- Double-counting identity for boundary-supported codebooks `γ ⊇ polyBeta m`:
$\sum_{i=1}^m \mathrm{card}(\gamma \cap A_i A_{i+1}) = \mathrm{card}(\gamma) + m$. -/
theorem sum_card_filter_polySide_eq {m : ℕ} (hm : 3 ≤ m)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))} (hβ : polyBeta m ⊆ γ)
    (hsub : (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m) :
    ∑ i : Fin m, (γ.filter (· ∈ polySide m i)).card = γ.card + m := by
  have hswap : ∑ i : Fin m, (γ.filter (· ∈ polySide m i)).card =
      ∑ p ∈ γ, (Finset.univ.filter (fun i : Fin m ↦ p ∈ polySide m i)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_sdiff hβ]
  have hbeta_count : ∀ p ∈ polyBeta m,
      (Finset.univ.filter (fun i : Fin m ↦ p ∈ polySide m i)).card = 2 := by
    intro p hp
    simp only [polyBeta_def, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨k, rfl⟩ := hp
    let prev : Fin m := ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hset : Finset.univ.filter (fun i : Fin m ↦ polyVertex m k ∈ polySide m i) =
        {k, prev} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, polyVertex_mem_polySide_iff hm i k]
      constructor
      · rintro (rfl | hk)
        · exact Or.inl rfl
        · right
          ext
          dsimp [prev]
          have hk_val : (i.1 + 1) % m = k.1 := congr_arg Fin.val hk.symm
          rw [← hk_val]
          by_cases hi1 : i.1 + 1 < m
          · rw [Nat.mod_eq_of_lt hi1]
            have hadd : i.1 + 1 + m - 1 = i.1 + m := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · have hi_eq : i.1 + 1 = m := by have := i.isLt; omega
            rw [hi_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right
          ext
          dsimp [prev]
          exact (mod_pred_succ hm k.isLt).symm
    rw [hset, Finset.card_pair]
    intro hne
    have hv : k.1 = (k.1 + m - 1) % m := congr_arg Fin.val hne
    have h1 : (k.1 + 1) % m = k.1 := by simpa [← hv] using mod_pred_succ hm k.isLt
    by_cases hk1 : k.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hk1] at h1; omega
    · have hk_eq : k.1 + 1 = m := by have := k.isLt; omega
      rw [hk_eq, Nat.mod_self] at h1; omega
  have hnonbeta_count : ∀ p ∈ γ \ polyBeta m,
      (Finset.univ.filter (fun i : Fin m ↦ p ∈ polySide m i)).card = 1 := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hsub hp.1)
    have hset : Finset.univ.filter (fun i : Fin m ↦ p ∈ polySide m i) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ hi₀⟩
      by_contra hne
      exact hp.2 (polySide_inter_subset_polyBeta hm hne ⟨hi, hi₀⟩)
    rw [hset, Finset.card_singleton]
  rw [Finset.sum_congr rfl hbeta_count, Finset.sum_congr rfl hnonbeta_count,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    Finset.card_sdiff_of_subset hβ, card_polyBeta hm]
  have hle : m ≤ γ.card := by simpa [card_polyBeta hm] using Finset.card_le_card hβ
  omega

end PolygonBoundaryOptimality

end Papers.arxiv_2402_08036
