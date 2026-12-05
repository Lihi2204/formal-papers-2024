module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.AlternatingPolygon

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Alternating-Vector Expansion Coefficients and Algebraic Functional

This module develops the Cramer-rule expansion coefficients and the algebraic functional $f_Z$ for
Section 3 of J. Haddad, *Planar radial mean bodies are convex* (`arXiv:2412.01475`), building on
`Papers.arxiv_2412_01475.AlternatingPolygon`:

- **Expansion coefficients (`Papers.arxiv_2412_01475.altCoeffA`,
  `Papers.arxiv_2412_01475.altCoeffATilde`, `Papers.arxiv_2412_01475.altCoeffB`,
  `Papers.arxiv_2412_01475.altCoeffC`, `Papers.arxiv_2412_01475.altCoeffAExt`,
  `Papers.arxiv_2412_01475.altAlpha`)**:
  Cramer-rule expansion of $L z_j, L z_{j+1}$ in $\{n_{j-1}, n_j\}$, satisfying
  $\tilde{a}_j = -a_j$, $b_j = -a_j$, $c_j = (-1)^j \langle L z_{j+1}, z_j \rangle + a_j$, and
  $\alpha_j = -a_{j+1} + a_j + (-1)^j \langle L z_{j+1}, z_j \rangle$.
- **Algebraic functional and integral identity (`Papers.arxiv_2412_01475.altFunF`,
  `Papers.arxiv_2412_01475.contDiffOn_altFunF`,
  `Papers.arxiv_2412_01475.altSum_eq_piecewise_integral`,
  `Papers.arxiv_2412_01475.altFunF_eq_piecewise_integral`,
  `Papers.arxiv_2412_01475.altFunF_pos_of_mem_altCone`)**: smoothness, homogeneity,
  piecewise-linear integral formula on $C_Z'$, and strict positivity on $C_Z$.

## Main declarations

- `Papers.arxiv_2412_01475.altCoeffA`, `Papers.arxiv_2412_01475.altCoeffATilde`,
  `Papers.arxiv_2412_01475.altCoeffB`, `Papers.arxiv_2412_01475.altCoeffC`,
  `Papers.arxiv_2412_01475.rotLeft_z_eq_a_mul_add_aTilde_mul`,
  `Papers.arxiv_2412_01475.rotLeft_z_succ_eq_b_mul_add_c_mul`,
  `Papers.arxiv_2412_01475.altCoeffATilde_eq_neg_altCoeffA`,
  `Papers.arxiv_2412_01475.altCoeffB_eq_neg_altCoeffA`, `Papers.arxiv_2412_01475.altCoeffC_eq`,
  `Papers.arxiv_2412_01475.altCoeffAExt`, `Papers.arxiv_2412_01475.altAlpha`,
  `Papers.arxiv_2412_01475.sum_altAlpha_eq_sum_det`.
- `Papers.arxiv_2412_01475.altFunF`, `Papers.arxiv_2412_01475.contDiffOn_altFunF`,
  `Papers.arxiv_2412_01475.altFunF_smul_pos`, `Papers.arxiv_2412_01475.altFunF_rpow_smul_pos`,
  `Papers.arxiv_2412_01475.altSum_eq_piecewise_integral`,
  `Papers.arxiv_2412_01475.altFunF_eq_piecewise_integral`,
  `Papers.arxiv_2412_01475.altFunF_pos_of_mem_altCone`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_polygons}`, equations `\label{eq_def_abc_i}`, `\label{eq_decomposition_X}`:
  `Papers.arxiv_2412_01475.altCoeffA`, `Papers.arxiv_2412_01475.altAlpha`,
  `Papers.arxiv_2412_01475.altFunF`, `Papers.arxiv_2412_01475.altSum_eq_piecewise_integral`.
- Proposition `\label{prop_coefficients}`:
  `Papers.arxiv_2412_01475.altCoeffATilde_eq_neg_altCoeffA`,
  `Papers.arxiv_2412_01475.altCoeffB_eq_neg_altCoeffA`, `Papers.arxiv_2412_01475.altCoeffC_eq`.
- Proposition `\label{prop_structure_f}` (algebraic/smoothness core):
  `Papers.arxiv_2412_01475.contDiffOn_altFunF`,
  `Papers.arxiv_2412_01475.altSum_eq_piecewise_integral`,
  `Papers.arxiv_2412_01475.altFunF_eq_piecewise_integral`.

## Formalization Notes

In `paper.tex`, equations `\label{eq_norm_psum}` and `\label{eq_def_fZ}` write the prefactor
$\frac{p+1}{p+2}|K|_2$ (inherited from the inverted factor $(p+1)|K|_n$ in equation
`\label{eq_norm_Xrays}`), and equation `\label{eq_decomposition_X}` omits the reciprocals on
$\langle x, n_i \rangle^{-1}$ and shifts the summation index range. Here
`Papers.arxiv_2412_01475.altFunF` uses the exact prefactor $((p + 1)(p + 2)|K|_2)^{-1}$ matching
`\label{eq_norm_Lp}`, and `Papers.arxiv_2412_01475.altSum_eq_piecewise_integral` /
`Papers.arxiv_2412_01475.altFunF_eq_piecewise_integral` formalize the exact piecewise-linear
integral identity with $\langle n_j, x \rangle^{-1}$.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

section PlanarHelpers

private lemma cramer_decomp_rotLeft {u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : ⟪rotLeft u, v⟫ ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    w = (⟪rotLeft w, v⟫ / ⟪rotLeft u, v⟫) • u + (⟪rotLeft u, w⟫ / ⟪rotLeft u, v⟫) • v := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hdet
    rw [show (⟪rotLeft w, v⟫ / ⟪rotLeft u, v⟫ * u 0 + ⟪rotLeft u, w⟫ / ⟪rotLeft u, v⟫ * v 0) *
        ⟪rotLeft u, v⟫ = ⟪rotLeft w, v⟫ * u 0 + ⟪rotLeft u, w⟫ * v 0 by field_simp [hdet]]
    simp only [inner_rotLeft_eq_det]; ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hdet
    rw [show (⟪rotLeft w, v⟫ / ⟪rotLeft u, v⟫ * u 1 + ⟪rotLeft u, w⟫ / ⟪rotLeft u, v⟫ * v 1) *
        ⟪rotLeft u, v⟫ = ⟪rotLeft w, v⟫ * u 1 + ⟪rotLeft u, w⟫ * v 1 by field_simp [hdet]]
    simp only [inner_rotLeft_eq_det]; ring

private lemma cramer_unique_rotLeft {u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : ⟪rotLeft u, v⟫ ≠ 0) {a b a' b' : ℝ}
    (heq : a • u + b • v = a' • u + b' • v) : a = a' ∧ b = b' := by
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun w ↦ ⟪rotLeft w, v⟫) heq
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, inner_rotLeft_self,
      mul_zero, add_zero] at h1
    exact mul_right_cancel₀ hdet h1
  · have h2 := congrArg (fun w ↦ ⟪rotLeft u, w⟫) heq
    simp only [inner_add_right, real_inner_smul_right, inner_rotLeft_self, mul_zero, zero_add] at h2
    exact mul_right_cancel₀ hdet h2


end PlanarHelpers

/-! ### Expansion coefficients and Proposition `prop_coefficients` -/

section Coefficients

/-- First coefficient $a_j$ in $L z_j = a_j n_{j-1} + \tilde{a}_j n_j$. -/
noncomputable def altCoeffA {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (hj1 : 1 ≤ j) (hj : j + 1 < m) : ℝ :=
  ⟪rotLeft (rotLeft (z ⟨j, by omega⟩)), altNormal z j hj⟫ /
    ⟪rotLeft (altNormal z (j - 1) (by omega)), altNormal z j hj⟫

/-- Second coefficient $\tilde{a}_j$ in $L z_j = a_j n_{j-1} + \tilde{a}_j n_j$. -/
noncomputable def altCoeffATilde {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (hj1 : 1 ≤ j) (hj : j + 1 < m) : ℝ :=
  ⟪rotLeft (altNormal z (j - 1) (by omega)), rotLeft (z ⟨j, by omega⟩)⟫ /
    ⟪rotLeft (altNormal z (j - 1) (by omega)), altNormal z j hj⟫

/-- First coefficient $b_j$ in $L z_{j+1} = b_j n_{j-1} + c_j n_j$. -/
noncomputable def altCoeffB {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (hj1 : 1 ≤ j) (hj : j + 1 < m) : ℝ :=
  ⟪rotLeft (rotLeft (z ⟨j + 1, hj⟩)), altNormal z j hj⟫ /
    ⟪rotLeft (altNormal z (j - 1) (by omega)), altNormal z j hj⟫

/-- Second coefficient $c_j$ in $L z_{j+1} = b_j n_{j-1} + c_j n_j$. -/
noncomputable def altCoeffC {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (hj1 : 1 ≤ j) (hj : j + 1 < m) : ℝ :=
  ⟪rotLeft (altNormal z (j - 1) (by omega)), rotLeft (z ⟨j + 1, hj⟩)⟫ /
    ⟪rotLeft (altNormal z (j - 1) (by omega)), altNormal z j hj⟫

/-- Basis expansion $L z_j = a_j n_{j-1} + \tilde{a}_j n_j$. -/
theorem rotLeft_z_eq_a_mul_add_aTilde_mul {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < m)
    (hdet : ⟪rotLeft (altNormal z (j - 1) (by omega)), altNormal z j hj⟫ ≠ 0) :
    rotLeft (z ⟨j, by omega⟩) =
      altCoeffA z j hj1 hj • altNormal z (j - 1) (by omega) +
        altCoeffATilde z j hj1 hj • altNormal z j hj :=
  cramer_decomp_rotLeft hdet (rotLeft (z ⟨j, by omega⟩))

/-- Basis expansion $L z_{j+1} = b_j n_{j-1} + c_j n_j$. -/
theorem rotLeft_z_succ_eq_b_mul_add_c_mul {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < m)
    (hdet : ⟪rotLeft (altNormal z (j - 1) (by omega)), altNormal z j hj⟫ ≠ 0) :
    rotLeft (z ⟨j + 1, hj⟩) =
      altCoeffB z j hj1 hj • altNormal z (j - 1) (by omega) +
        altCoeffC z j hj1 hj • altNormal z j hj :=
  cramer_decomp_rotLeft hdet (rotLeft (z ⟨j + 1, hj⟩))

/-- Coefficient relation (part a): $\tilde{a}_j = -a_j$. -/
theorem altCoeffATilde_eq_neg_altCoeffA {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hz : IsAlternating z) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < m) :
    altCoeffATilde z j hj1 hj = -altCoeffA z j hj1 hj := by
  unfold altCoeffATilde altCoeffA; rw [← neg_div]; congr 1
  rw [rotLeft.inner_map_map, rotLeft_rotLeft, inner_neg_left, neg_neg,
    real_inner_comm (altNormal z j hj)]
  have h1 := inner_altNormal_z_left_eq hz hj
  have h2 := inner_altNormal_z_right_eq hz (j := j - 1) (by omega)
  rw [show (⟨j - 1 + 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega),
    show (-1 : ℝ) ^ (j - 1 + 1) = (-1 : ℝ) ^ j by rw [show j - 1 + 1 = j by omega]] at h2
  rw [h1, h2]

/-- Simplified basis expansion $L z_j = a_j (n_{j-1} - n_j)$. -/
theorem rotLeft_z_eq_altCoeffA_smul_sub {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hz : IsAlternating z) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < m)
    (hdet : ⟪rotLeft (altNormal z (j - 1) (by omega)), altNormal z j hj⟫ ≠ 0) :
    rotLeft (z ⟨j, by omega⟩) =
      altCoeffA z j hj1 hj • (altNormal z (j - 1) (by omega) - altNormal z j hj) := by
  rw [rotLeft_z_eq_a_mul_add_aTilde_mul hj1 hj hdet, altCoeffATilde_eq_neg_altCoeffA hz hj1 hj,
    neg_smul, smul_sub, sub_eq_add_neg]

private lemma rotLeft_z_succ_alt_decomp {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hz : IsAlternating z) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < m)
    (hdet : ⟪rotLeft (altNormal z (j - 1) (by omega)), altNormal z j hj⟫ ≠ 0) :
    rotLeft (z ⟨j + 1, hj⟩) =
      (-altCoeffA z j hj1 hj) • altNormal z (j - 1) (by omega) +
        ((-1 : ℝ) ^ j * ⟪rotLeft (z ⟨j + 1, hj⟩), z ⟨j, by omega⟩⟫ +
          altCoeffA z j hj1 hj) • altNormal z j hj := by
  calc rotLeft (z ⟨j + 1, hj⟩)
      = rotLeft (altSide z j hj) - rotLeft (z ⟨j, by omega⟩) := by
          rw [altSide_def, map_add, add_sub_cancel_left]
    _ = ((-1 : ℝ) ^ j * ⟪rotLeft (z ⟨j + 1, hj⟩), z ⟨j, by omega⟩⟫) • altNormal z j hj -
          altCoeffA z j hj1 hj • (altNormal z (j - 1) (by omega) - altNormal z j hj) := by
        rw [rotLeft_altSide_eq_smul_altNormal hz hj,
          rotLeft_z_eq_altCoeffA_smul_sub hz hj1 hj hdet]
    _ = _ := by module

/-- Coefficient relation (part b): $b_j = -a_j$. -/
theorem altCoeffB_eq_neg_altCoeffA {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hz : IsAlternating z) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < m)
    (hdet : ⟪rotLeft (altNormal z (j - 1) (by omega)), altNormal z j hj⟫ ≠ 0) :
    altCoeffB z j hj1 hj = -altCoeffA z j hj1 hj :=
  (cramer_unique_rotLeft hdet ((rotLeft_z_succ_eq_b_mul_add_c_mul hj1 hj hdet).symm.trans
    (rotLeft_z_succ_alt_decomp hz hj1 hj hdet))).1

/-- Coefficient relation (part c): $c_j = (-1)^j \langle L z_{j+1}, z_j \rangle + a_j$. -/
theorem altCoeffC_eq {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hz : IsAlternating z) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < m)
    (hdet : ⟪rotLeft (altNormal z (j - 1) (by omega)), altNormal z j hj⟫ ≠ 0) :
    altCoeffC z j hj1 hj =
      (-1 : ℝ) ^ j * ⟪rotLeft (z ⟨j + 1, hj⟩), z ⟨j, by omega⟩⟫ + altCoeffA z j hj1 hj :=
  (cramer_unique_rotLeft hdet ((rotLeft_z_succ_eq_b_mul_add_c_mul hj1 hj hdet).symm.trans
    (rotLeft_z_succ_alt_decomp hz hj1 hj hdet))).2

/-- Zero-extended coefficient $a_j^{\mathrm{ext}}$ equal to `altCoeffA z j` for
$1 \le j \le m - 2$ and to $0$ otherwise. -/
noncomputable def altCoeffAExt {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2)) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j + 1 < m then altCoeffA z j h.1 h.2 else 0

/-- Definitional unfolding of `altCoeffAExt`. -/
theorem altCoeffAExt_def {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    altCoeffAExt z j = if h : 1 ≤ j ∧ j + 1 < m then altCoeffA z j h.1 h.2 else 0 :=
  rfl

private lemma altCoeffAExt_of_mem {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2))
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < m) : altCoeffAExt z j = altCoeffA z j hj1 hj := by
  have h : 1 ≤ j ∧ j + 1 < m := ⟨hj1, hj⟩; simp [altCoeffAExt, h]

private lemma altCoeffAExt_of_not_mem {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2))
    {j : ℕ} (h : ¬ (1 ≤ j ∧ j + 1 < m)) : altCoeffAExt z j = 0 := by
  simp [altCoeffAExt, h]

/-- Combined weight
$\alpha_j = -a_{j+1}^{\mathrm{ext}} + a_j^{\mathrm{ext}} + (-1)^j \langle L z_{j+1}, z_j \rangle$.
-/
noncomputable def altAlpha {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (hj : j + 1 < m) : ℝ :=
  -altCoeffAExt z (j + 1) + altCoeffAExt z j +
    (-1 : ℝ) ^ j * ⟪rotLeft (z ⟨j + 1, hj⟩), z ⟨j, by omega⟩⟫

/-- Definitional unfolding of `altAlpha`. -/
theorem altAlpha_def {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2)) (j : ℕ) (hj : j + 1 < m) :
    altAlpha z j hj =
      -altCoeffAExt z (j + 1) + altCoeffAExt z j +
        (-1 : ℝ) ^ j * ⟪rotLeft (z ⟨j + 1, hj⟩), z ⟨j, by omega⟩⟫ :=
  rfl

/-- Telescoping sum of weights:
$\sum_{j=0}^{m-2} \alpha_j = \sum_{j=0}^{m-2} (-1)^j \langle L z_{j+1}, z_j \rangle$. -/
theorem sum_altAlpha_eq_sum_det {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin (m - 1), altAlpha z j.1 (by omega) =
      ∑ j : Fin (m - 1),
        (-1 : ℝ) ^ j.1 * ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), z ⟨j.1, by omega⟩⟫ := by
  have hsplit : ∑ j : Fin (m - 1), altAlpha z j.1 (by omega) =
      (∑ j : Fin (m - 1), (-altCoeffAExt z (j.1 + 1) + altCoeffAExt z j.1)) +
      ∑ j : Fin (m - 1),
        (-1 : ℝ) ^ j.1 * ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), z ⟨j.1, by omega⟩⟫ := by
    rw [← Finset.sum_add_distrib]; rfl
  rw [hsplit]
  have htele : ∑ j : Fin (m - 1), (-altCoeffAExt z (j.1 + 1) + altCoeffAExt z j.1) = 0 := by
    have hsum_eq : ∑ j : Fin (m - 1), (-altCoeffAExt z (j.1 + 1) + altCoeffAExt z j.1) =
        ∑ k ∈ Finset.range (m - 1), (altCoeffAExt z k - altCoeffAExt z (k + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq, Finset.sum_range_sub' (altCoeffAExt z) (m - 1),
      altCoeffAExt_of_not_mem z (by omega), altCoeffAExt_of_not_mem z (by omega), sub_self]
  rw [htele, zero_add]

end Coefficients

/-! ### The algebraic functional `altFunF` and Proposition `prop_structure_f` -/

section AlgebraicFunctional

/-- The smooth algebraic functional
$f_Z(x) = ((p + 1)(p + 2)|K|_2)^{-1} \sum_{j=0}^{m-2} \alpha_j \langle n_j, x \rangle^{-p}$. -/
noncomputable def altFunF (K : Set (EuclideanSpace ℝ (Fin 2)))
    {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((p + 1) * (p + 2) * volume.real K)⁻¹ *
    ∑ j : Fin (m - 1), altAlpha z j.1 (by omega) * ⟪altNormal z j.1 (by omega), x⟫ ^ (-p)

/-- Definitional unfolding of `altFunF`. -/
theorem altFunF_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2)) (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    altFunF K z p x =
      ((p + 1) * (p + 2) * volume.real K)⁻¹ *
        ∑ j : Fin (m - 1), altAlpha z j.1 (by omega) *
          ⟪altNormal z j.1 (by omega), x⟫ ^ (-p) :=
  rfl

/-- `altFunF K z p` is $C^\infty$ smooth on `altOpenCone z`. -/
theorem contDiffOn_altFunF (K : Set (EuclideanSpace ℝ (Fin 2)))
    {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 2)) (p : ℝ) :
    ContDiffOn ℝ ⊤ (altFunF K z p) (altOpenCone z) := by
  unfold altFunF
  refine ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun j _ ↦ ContDiffOn.mul contDiffOn_const
    ((innerSL ℝ (altNormal z j.1 (by omega))).contDiff.contDiffOn.rpow_const_of_ne fun x hx ↦ ?_))
  change ⟪altNormal z j.1 (by omega), x⟫ ≠ 0
  rw [real_inner_comm]; exact ((mem_altOpenCone.mp hx).2 j.1 (by omega)).ne'

/-- Positive $(-p)$-homogeneity of `altFunF` on `altOpenCone z`. -/
theorem altFunF_smul_pos (K : Set (EuclideanSpace ℝ (Fin 2)))
    {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)} (p : ℝ)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ altOpenCone z) :
    altFunF K z p (t • x) = t ^ (-p) * altFunF K z p x := by
  rw [altFunF_def, altFunF_def]
  have hsum : ∑ j : Fin (m - 1), altAlpha z j.1 (by omega) *
      ⟪altNormal z j.1 (by omega), t • x⟫ ^ (-p) =
      t ^ (-p) * ∑ j : Fin (m - 1), altAlpha z j.1 (by omega) *
        ⟪altNormal z j.1 (by omega), x⟫ ^ (-p) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : 0 < ⟪altNormal z j.1 (by omega), x⟫ := by
      rw [real_inner_comm]; exact (mem_altOpenCone.mp hx).2 j.1 (by omega)
    rw [real_inner_smul_right, Real.mul_rpow ht.le hpos.le]; ring
  rw [hsum]; ring

/-- Positive $1$-homogeneity of $f_Z(x)^{-1/p}$ on `altOpenCone z` when $f_Z(x) \ge 0$
and $p \ne 0$. -/
theorem altFunF_rpow_smul_pos (K : Set (EuclideanSpace ℝ (Fin 2)))
    {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)} {p : ℝ} (hp : p ≠ 0)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ altOpenCone z)
    (hf : 0 ≤ altFunF K z p x) :
    (altFunF K z p (t • x)) ^ (-p⁻¹) = t * (altFunF K z p x) ^ (-p⁻¹) := by
  rw [altFunF_smul_pos K p ht hx, Real.mul_rpow (Real.rpow_nonneg ht.le (-p)) hf,
    ← Real.rpow_mul ht.le, neg_mul_neg, mul_inv_cancel₀ hp, Real.rpow_one]

private lemma integral_smul_rpow_eq {p a : ℝ} (hp : -1 < p) (ha : 0 < a) :
    (p + 2) * (∫ s in (0 : ℝ)..1, (s * a⁻¹) ^ (1 + p)) = a ^ (-1 - p) := by
  have hcongr : Set.EqOn (fun s : ℝ ↦ (s * a⁻¹) ^ (1 + p))
      (fun s : ℝ ↦ s ^ (1 + p) * a ^ (-1 - p)) (Set.uIcc 0 1) := by
    intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs; dsimp only
    rw [Real.mul_rpow hs.1 (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le,
      ← Real.rpow_neg ha.le, show -(1 + p) = -1 - p by ring]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 + p))]
  have hp2 : p + 2 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow (by linarith : 1 + p + 1 ≠ 0), sub_zero,
    show 1 + p + 1 = p + 2 by ring]
  field_simp [hp2]

private lemma mul_integral_linear_rpow_eq {p a b : ℝ} (hp : -1 < p) (ha : 0 < a) (hb : 0 < b) :
    (a - b) * ((p + 2) * (∫ s in (0 : ℝ)..1, (a⁻¹ + s * (b⁻¹ - a⁻¹)) ^ (1 + p))) =
      (a - b) * (a ^ (-1 - p) + b ^ (-1 - p)) + (b ^ (-p) - a ^ (-p)) := by
  by_cases hab : a = b
  · subst hab; simp
  · set A : ℝ := a⁻¹; set B : ℝ := b⁻¹
    have hA : 0 < A := inv_pos.mpr ha; have hB : 0 < B := inv_pos.mpr hb
    have hBA : B - A ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (inv_injective h).symm
    have hp2 : p + 2 ≠ 0 := by linarith
    have hlin_pos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < A + s * (B - A) := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [show A + s * (B - A) = (1 - s) * A + s * B by ring]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · linarith
      · nlinarith [hs.2]
    set F : ℝ → ℝ := fun s ↦ ((p + 2) * (B - A))⁻¹ * (A + s * (B - A)) ^ (p + 2)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((A + s * (B - A)) ^ (1 + p)) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ A + t * (B - A)) (B - A) s := by
        simpa using (hasDerivAt_id s |>.mul_const (B - A)).const_add A
      convert (h1.rpow_const (p := p + 2) (Or.inl (hlin_pos s hs).ne')).const_mul
        ((p + 2) * (B - A))⁻¹ using 1
      rw [show p + 2 - 1 = 1 + p by ring]; field_simp [hp2, hBA]
    have hcont : ContinuousOn (fun s : ℝ ↦ (A + s * (B - A)) ^ (1 + p)) (Set.uIcc 0 1) :=
      ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (hlin_pos s hs).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [F, one_mul, add_sub_cancel, zero_mul, add_zero]
    have hpowA : A ^ (p + 2) = A * A ^ (1 + p) := by
      rw [← Real.rpow_one_add' hA.le (by linarith)]; congr 1; ring
    have hpowB : B ^ (p + 2) = B * B ^ (1 + p) := by
      rw [← Real.rpow_one_add' hB.le (by linarith)]; congr 1; ring
    have hA_mul : a * A ^ (1 + p) = A ^ p := by
      rw [show a = A⁻¹ from (inv_inv a).symm, ← Real.rpow_neg_one A, ← Real.rpow_add hA]
      congr 1; ring
    have hB_mul : b * B ^ (1 + p) = B ^ p := by
      rw [show b = B⁻¹ from (inv_inv b).symm, ← Real.rpow_neg_one B, ← Real.rpow_add hB]
      congr 1; ring
    rw [show (a - b) * ((p + 2) * (((p + 2) * (B - A))⁻¹ * B ^ (p + 2) -
          ((p + 2) * (B - A))⁻¹ * A ^ (p + 2))) = (B ^ (p + 2) - A ^ (p + 2)) / (A * B) by
        rw [show a - b = (B - A) / (A * B) by simp only [A, B]; field_simp [ha.ne', hb.ne']]
        field_simp [hp2, hBA, hA.ne', hB.ne'],
      hpowA, hpowB,
      show a ^ (-p) = A ^ p by rw [Real.inv_rpow ha.le, Real.rpow_neg ha.le],
      show b ^ (-p) = B ^ p by rw [Real.inv_rpow hb.le, Real.rpow_neg hb.le],
      show a ^ (-1 - p) = A ^ (1 + p) by
        rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]; congr 1; ring,
      show b ^ (-1 - p) = B ^ (1 + p) by
        rw [Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]; congr 1; ring,
      show (B * B ^ (1 + p) - A * A ^ (1 + p)) / (A * B) = a * B ^ (1 + p) - b * A ^ (1 + p) by
        rw [show a = A⁻¹ from (inv_inv a).symm, show b = B⁻¹ from (inv_inv b).symm]
        field_simp [hA.ne', hB.ne']]
    linear_combination hB_mul - hA_mul

/-- Exact algebraic piecewise-linear integral identity on the entire open cone $C_Z'$ for
every $p > -1$. -/
theorem altSum_eq_piecewise_integral
    {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hgen : IsGeneratedBy K z) (hnop : HasNoOppositeParallelSides K)
    {p : ℝ} (hp : -1 < p) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ altOpenCone z) :
    ∑ j : Fin (m - 1), altAlpha z j.1 (by omega) * ⟪altNormal z j.1 (by omega), x⟫ ^ (-p) =
      (p + 2) * (
        ⟪rotLeft (z ⟨0, by have := hgen.two_le; omega⟩), x⟫ *
          (∫ s in (0 : ℝ)..1,
            (s * ⟪altNormal z 0 (by have := hgen.two_le; omega), x⟫⁻¹) ^ (1 + p)) +
        (∑ j : Fin (m - 2),
          ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
            (∫ s in (0 : ℝ)..1,
              (⟪altNormal z j.1 (by omega), x⟫⁻¹ +
                s * (⟪altNormal z (j.1 + 1) (by omega), x⟫⁻¹ -
                  ⟪altNormal z j.1 (by omega), x⟫⁻¹)) ^ (1 + p))) +
        ⟪rotLeft (z ⟨m - 1, by have := hgen.two_le; omega⟩), x⟫ *
          (∫ s in (0 : ℝ)..1,
            (s * ⟪altNormal z (m - 2) (by have := hgen.two_le; omega), x⟫⁻¹) ^ (1 + p))) := by
  have hm := hgen.two_le; have hz := hgen.isAlternating
  set xn : Fin (m - 1) → ℝ := fun j ↦ ⟪altNormal z j.1 (by omega), x⟫
  have hxn_pos : ∀ j : Fin (m - 1), 0 < xn j := fun j ↦ by
    change 0 < ⟪altNormal z j.1 (by omega), x⟫
    rw [real_inner_comm]; exact (mem_altOpenCone.mp hx).2 j.1 (by omega)
  have hfirst : (p + 2) * (⟪rotLeft (z ⟨0, by omega⟩), x⟫ *
      (∫ s in (0 : ℝ)..1, (s * (xn ⟨0, by omega⟩)⁻¹) ^ (1 + p))) =
      ⟪rotLeft (z ⟨0, by omega⟩), x⟫ * (xn ⟨0, by omega⟩) ^ (-1 - p) := by
    rw [mul_left_comm, integral_smul_rpow_eq hp (hxn_pos ⟨0, by omega⟩)]
  have hlast : (p + 2) * (⟪rotLeft (z ⟨m - 1, by omega⟩), x⟫ *
      (∫ s in (0 : ℝ)..1, (s * (xn ⟨m - 2, by omega⟩)⁻¹) ^ (1 + p))) =
      ⟪rotLeft (z ⟨m - 1, by omega⟩), x⟫ * (xn ⟨m - 2, by omega⟩) ^ (-1 - p) := by
    rw [mul_left_comm, integral_smul_rpow_eq hp (hxn_pos ⟨m - 2, by omega⟩)]
  have hmid : ∀ j : Fin (m - 2),
      (p + 2) * (⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
        (∫ s in (0 : ℝ)..1,
          ((xn ⟨j.1, by omega⟩)⁻¹ +
            s * ((xn ⟨j.1 + 1, by omega⟩)⁻¹ - (xn ⟨j.1, by omega⟩)⁻¹)) ^ (1 + p))) =
      ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
        ((xn ⟨j.1, by omega⟩) ^ (-1 - p) + (xn ⟨j.1 + 1, by omega⟩) ^ (-1 - p)) +
      altCoeffA z (j.1 + 1) (by omega) (by omega) *
        ((xn ⟨j.1 + 1, by omega⟩) ^ (-p) - (xn ⟨j.1, by omega⟩) ^ (-p)) := fun j ↦ by
    have hdet := inner_rotLeft_altNormal_ne_zero hgen hnop (j := j.1 + 1) (by omega) (by omega)
    have hLz : ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ =
        altCoeffA z (j.1 + 1) (by omega) (by omega) *
          (xn ⟨j.1, by omega⟩ - xn ⟨j.1 + 1, by omega⟩) := by
      rw [rotLeft_z_eq_altCoeffA_smul_sub hz (j := j.1 + 1) (by omega) (by omega) hdet,
        real_inner_smul_left, inner_sub_left]; rfl
    have hmul := mul_integral_linear_rpow_eq hp (hxn_pos ⟨j.1, by omega⟩)
      (hxn_pos ⟨j.1 + 1, by omega⟩)
    calc (p + 2) * (⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
            (∫ s in (0 : ℝ)..1, ((xn ⟨j.1, by omega⟩)⁻¹ +
              s * ((xn ⟨j.1 + 1, by omega⟩)⁻¹ - (xn ⟨j.1, by omega⟩)⁻¹)) ^ (1 + p)))
        = altCoeffA z (j.1 + 1) (by omega) (by omega) *
            ((xn ⟨j.1, by omega⟩ - xn ⟨j.1 + 1, by omega⟩) *
              ((p + 2) * (∫ s in (0 : ℝ)..1, ((xn ⟨j.1, by omega⟩)⁻¹ +
                s * ((xn ⟨j.1 + 1, by omega⟩)⁻¹ - (xn ⟨j.1, by omega⟩)⁻¹)) ^ (1 + p)))) := by
          rw [hLz]; ring
      _ = _ := by rw [hmul, hLz]; ring
  have hRHS_expand :
      (p + 2) * (
        ⟪rotLeft (z ⟨0, by omega⟩), x⟫ *
          (∫ s in (0 : ℝ)..1, (s * (xn ⟨0, by omega⟩)⁻¹) ^ (1 + p)) +
        (∑ j : Fin (m - 2), ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
          (∫ s in (0 : ℝ)..1, ((xn ⟨j.1, by omega⟩)⁻¹ +
            s * ((xn ⟨j.1 + 1, by omega⟩)⁻¹ - (xn ⟨j.1, by omega⟩)⁻¹)) ^ (1 + p))) +
        ⟪rotLeft (z ⟨m - 1, by omega⟩), x⟫ *
          (∫ s in (0 : ℝ)..1, (s * (xn ⟨m - 2, by omega⟩)⁻¹) ^ (1 + p))) =
      (⟪rotLeft (z ⟨0, by omega⟩), x⟫ * (xn ⟨0, by omega⟩) ^ (-1 - p) +
        ∑ j : Fin (m - 2), ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
          (xn ⟨j.1 + 1, by omega⟩) ^ (-1 - p)) +
      ((∑ j : Fin (m - 2), ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
          (xn ⟨j.1, by omega⟩) ^ (-1 - p)) +
        ⟪rotLeft (z ⟨m - 1, by omega⟩), x⟫ * (xn ⟨m - 2, by omega⟩) ^ (-1 - p)) +
      ((∑ j : Fin (m - 2), altCoeffA z (j.1 + 1) (by omega) (by omega) *
          (xn ⟨j.1 + 1, by omega⟩) ^ (-p)) -
        ∑ j : Fin (m - 2), altCoeffA z (j.1 + 1) (by omega) (by omega) *
          (xn ⟨j.1, by omega⟩) ^ (-p)) := by
    rw [mul_add, mul_add, hfirst, hlast, Finset.mul_sum]
    simp_rw [hmid, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, mul_sub,
      Finset.sum_sub_distrib]
    ring
  have hcast : m - 2 + 1 = m - 1 := by omega
  have hpart1 :
      ⟪rotLeft (z ⟨0, by omega⟩), x⟫ * (xn ⟨0, by omega⟩) ^ (-1 - p) +
        ∑ j : Fin (m - 2), ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
          (xn ⟨j.1 + 1, by omega⟩) ^ (-1 - p) =
      ∑ j : Fin (m - 1), ⟪rotLeft (z ⟨j.1, by omega⟩), x⟫ * (xn j) ^ (-1 - p) := by
    rw [show ∑ j : Fin (m - 1), ⟪rotLeft (z ⟨j.1, by omega⟩), x⟫ * (xn j) ^ (-1 - p) =
        ∑ j : Fin ((m - 2) + 1),
          ⟪rotLeft (z ⟨j.1, by omega⟩), x⟫ * (xn ⟨j.1, by omega⟩) ^ (-1 - p) from
      Fintype.sum_equiv (finCongr hcast.symm) _ _ fun j ↦ by simp]
    exact (Fin.sum_univ_succ (n := m - 2) fun j : Fin ((m - 2) + 1) ↦
      ⟪rotLeft (z ⟨j.1, by omega⟩), x⟫ * (xn ⟨j.1, by omega⟩) ^ (-1 - p)).symm
  have hpart2 :
      (∑ j : Fin (m - 2), ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
          (xn ⟨j.1, by omega⟩) ^ (-1 - p)) +
        ⟪rotLeft (z ⟨m - 1, by omega⟩), x⟫ * (xn ⟨m - 2, by omega⟩) ^ (-1 - p) =
      ∑ j : Fin (m - 1), ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ * (xn j) ^ (-1 - p) := by
    rw [show ∑ j : Fin (m - 1), ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ * (xn j) ^ (-1 - p) =
        ∑ j : Fin ((m - 2) + 1),
          ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ * (xn ⟨j.1, by omega⟩) ^ (-1 - p) from
      Fintype.sum_equiv (finCongr hcast.symm) _ _ fun j ↦ by simp,
      Fin.sum_univ_castSucc]
    congr 1; simp only [Fin.val_last]
    rw [show (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
  have hpart3 :
      ∑ j : Fin (m - 2), altCoeffA z (j.1 + 1) (by omega) (by omega) *
          (xn ⟨j.1 + 1, by omega⟩) ^ (-p) =
      ∑ j : Fin (m - 1), altCoeffAExt z j.1 * (xn j) ^ (-p) := by
    rw [show ∑ j : Fin (m - 1), altCoeffAExt z j.1 * (xn j) ^ (-p) =
        ∑ j : Fin ((m - 2) + 1), altCoeffAExt z j.1 * (xn ⟨j.1, by omega⟩) ^ (-p) from
      Fintype.sum_equiv (finCongr hcast.symm) _ _ fun j ↦ by simp,
      Fin.sum_univ_succ]
    have h0 : altCoeffAExt z 0 = 0 := altCoeffAExt_of_not_mem z (by omega)
    simp only [Fin.val_zero, h0, zero_mul, zero_add, Fin.val_succ]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [altCoeffAExt_of_mem z (by omega) (by omega)]
  have hpart4 :
      ∑ j : Fin (m - 2), altCoeffA z (j.1 + 1) (by omega) (by omega) *
          (xn ⟨j.1, by omega⟩) ^ (-p) =
      ∑ j : Fin (m - 1), altCoeffAExt z (j.1 + 1) * (xn j) ^ (-p) := by
    rw [show ∑ j : Fin (m - 1), altCoeffAExt z (j.1 + 1) * (xn j) ^ (-p) =
        ∑ j : Fin ((m - 2) + 1), altCoeffAExt z (j.1 + 1) * (xn ⟨j.1, by omega⟩) ^ (-p) from
      Fintype.sum_equiv (finCongr hcast.symm) _ _ fun j ↦ by simp,
      Fin.sum_univ_castSucc]
    rw [altCoeffAExt_of_not_mem z (by simp; omega), zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Fin.val_castSucc]; rw [altCoeffAExt_of_mem z (by omega) (by omega)]
  rw [show (p + 2) * _ = _ from hRHS_expand, hpart1, hpart2, hpart3, hpart4,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hside_inner : ⟪rotLeft (z ⟨j.1, by omega⟩), x⟫ + ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ =
      ((-1 : ℝ) ^ j.1 * ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), z ⟨j.1, by omega⟩⟫) * xn j := by
    rw [← inner_add_left, ← map_add, show z ⟨j.1, by omega⟩ + z ⟨j.1 + 1, by omega⟩ =
      altSide z j.1 (by omega) from rfl, rotLeft_altSide_eq_smul_altNormal hz (by omega),
      real_inner_smul_left]
  have hpow_mul : xn j * (xn j) ^ (-1 - p) = (xn j) ^ (-p) := by
    have h1 := (Real.rpow_add (hxn_pos j) 1 (-1 - p)).symm
    rw [Real.rpow_one, show (1 : ℝ) + (-1 - p) = -p by ring] at h1; exact h1
  have hcombine : ⟪rotLeft (z ⟨j.1, by omega⟩), x⟫ * (xn j) ^ (-1 - p) +
      ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ * (xn j) ^ (-1 - p) =
      ((-1 : ℝ) ^ j.1 * ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), z ⟨j.1, by omega⟩⟫) * (xn j) ^ (-p) := by
    rw [← add_mul, hside_inner, mul_assoc, hpow_mul]
  rw [altAlpha_def]
  change (-altCoeffAExt z (j.1 + 1) + altCoeffAExt z j.1 +
      (-1 : ℝ) ^ j.1 * ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), z ⟨j.1, by omega⟩⟫) * (xn j) ^ (-p) = _
  linear_combination -hcombine

/-- Exact piecewise-linear integral representation of `altFunF` on $C_Z'$ for $p > -1$. -/
theorem altFunF_eq_piecewise_integral
    {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hgen : IsGeneratedBy K z) (hnop : HasNoOppositeParallelSides K)
    {p : ℝ} (hp : -1 < p) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ altOpenCone z) :
    (p + 1) * volume.real K * altFunF K z p x =
      ⟪rotLeft (z ⟨0, by have := hgen.two_le; omega⟩), x⟫ *
        (∫ s in (0 : ℝ)..1,
          (s * ⟪altNormal z 0 (by have := hgen.two_le; omega), x⟫⁻¹) ^ (1 + p)) +
      (∑ j : Fin (m - 2),
        ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
          (∫ s in (0 : ℝ)..1,
            (⟪altNormal z j.1 (by omega), x⟫⁻¹ +
              s * (⟪altNormal z (j.1 + 1) (by omega), x⟫⁻¹ -
                ⟪altNormal z j.1 (by omega), x⟫⁻¹)) ^ (1 + p))) +
      ⟪rotLeft (z ⟨m - 1, by have := hgen.two_le; omega⟩), x⟫ *
        (∫ s in (0 : ℝ)..1,
          (s * ⟪altNormal z (m - 2) (by have := hgen.two_le; omega), x⟫⁻¹) ^ (1 + p)) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have hp2 : p + 2 ≠ 0 := by linarith
  have hvol : volume.real K ≠ 0 := hgen.isConvexBody.volumeReal_pos.ne'
  rw [altFunF_def, altSum_eq_piecewise_integral hgen hnop hp hx]
  field_simp [hp1, hp2, hvol]

private lemma integral_linear_rpow_pos {p a b : ℝ} (hp : -1 < p) (ha : 0 < a) (hb : 0 < b) :
    0 < ∫ s in (0 : ℝ)..1, (a⁻¹ + s * (b⁻¹ - a⁻¹)) ^ (1 + p) := by
  set c : ℝ := min a⁻¹ b⁻¹
  have hc_pos : 0 < c := lt_min (inv_pos.mpr ha) (inv_pos.mpr hb)
  have hlin_ge : ∀ s ∈ Set.Icc (0 : ℝ) 1, c ≤ a⁻¹ + s * (b⁻¹ - a⁻¹) := fun s hs ↦ by
    rw [show a⁻¹ + s * (b⁻¹ - a⁻¹) = (1 - s) * a⁻¹ + s * b⁻¹ by ring]
    have h1 : (1 - s) * c ≤ (1 - s) * a⁻¹ :=
      mul_le_mul_of_nonneg_left (min_le_left a⁻¹ b⁻¹) (by linarith [hs.2])
    have h2 : s * c ≤ s * b⁻¹ := mul_le_mul_of_nonneg_left (min_le_right a⁻¹ b⁻¹) hs.1
    linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ (a⁻¹ + s * (b⁻¹ - a⁻¹)) ^ (1 + p)) (Set.uIcc 0 1) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact (lt_of_lt_of_le hc_pos (hlin_ge s hs)).ne'
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ c ^ (1 + p)) volume 0 1 :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on zero_le_one hconst_int hcont.intervalIntegrable
    fun s hs ↦ Real.rpow_le_rpow hc_pos.le (hlin_ge s hs) (by linarith)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hc_pos (1 + p)) hmono

/-- Strict positivity of `altFunF K z p` on the closed cone $C_Z$ for every $p > -1$. -/
theorem altFunF_pos_of_mem_altCone
    {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hgen : IsGeneratedBy K z) (hnop : HasNoOppositeParallelSides K)
    {p : ℝ} (hp : -1 < p) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ altCone z) :
    0 < altFunF K z p x := by
  have hm := hgen.two_le; have hz := hgen.isAlternating
  have hx' : x ∈ altOpenCone z := altCone_subset_altOpenCone hz hx
  have hxn_pos : ∀ (j : ℕ) (hj : j + 1 < m), 0 < ⟪altNormal z j hj, x⟫ := fun j hj ↦ by
    rw [real_inner_comm]; exact (mem_altOpenCone.mp hx').2 j hj
  have hcoeff_nonneg : ∀ i : Fin m, 0 ≤ ⟪rotLeft (z i), x⟫ := fun i ↦ by
    rw [real_inner_comm]; exact (mem_altCone.mp hx).2 i
  have hfirst_int : 0 < ∫ s in (0 : ℝ)..1, (s * ⟪altNormal z 0 (by omega), x⟫⁻¹) ^ (1 + p) := by
    have heq := integral_smul_rpow_eq hp (hxn_pos 0 (by omega))
    have hpos := Real.rpow_pos_of_pos (hxn_pos 0 (by omega)) (-1 - p); nlinarith
  have hlast_int : 0 < ∫ s in (0 : ℝ)..1,
      (s * ⟪altNormal z (m - 2) (by omega), x⟫⁻¹) ^ (1 + p) := by
    have heq := integral_smul_rpow_eq hp (hxn_pos (m - 2) (by omega))
    have hpos := Real.rpow_pos_of_pos (hxn_pos (m - 2) (by omega)) (-1 - p); nlinarith
  have hmid_int : ∀ j : Fin (m - 2), 0 < ∫ s in (0 : ℝ)..1,
      (⟪altNormal z j.1 (by omega), x⟫⁻¹ +
        s * (⟪altNormal z (j.1 + 1) (by omega), x⟫⁻¹ -
          ⟪altNormal z j.1 (by omega), x⟫⁻¹)) ^ (1 + p) := fun j ↦
    integral_linear_rpow_pos hp (hxn_pos j.1 (by omega)) (hxn_pos (j.1 + 1) (by omega))
  have hnot_both_zero :
      0 < ⟪rotLeft (z ⟨0, by omega⟩), x⟫ ∨ 0 < ⟪rotLeft (z ⟨1, by omega⟩), x⟫ := by
    by_contra h; push Not at h
    exact hz.inner_rotLeft_ne_zero (j := 0) (by omega)
      (inner_rotLeft_eq_zero_of_ortho (mem_altCone.mp hx).1
        (by rw [real_inner_comm]; exact le_antisymm h.2 (hcoeff_nonneg ⟨1, by omega⟩))
        (by rw [real_inner_comm]; exact le_antisymm h.1 (hcoeff_nonneg ⟨0, by omega⟩)))
  have hterm0_nn : 0 ≤ ⟪rotLeft (z ⟨0, by omega⟩), x⟫ *
      (∫ s in (0 : ℝ)..1, (s * ⟪altNormal z 0 (by omega), x⟫⁻¹) ^ (1 + p)) :=
    mul_nonneg (hcoeff_nonneg ⟨0, by omega⟩) hfirst_int.le
  have htermlast_nn : 0 ≤ ⟪rotLeft (z ⟨m - 1, by omega⟩), x⟫ *
      (∫ s in (0 : ℝ)..1, (s * ⟪altNormal z (m - 2) (by omega), x⟫⁻¹) ^ (1 + p)) :=
    mul_nonneg (hcoeff_nonneg ⟨m - 1, by omega⟩) hlast_int.le
  have hmid_nn : ∀ j : Fin (m - 2), 0 ≤ ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
      (∫ s in (0 : ℝ)..1,
        (⟪altNormal z j.1 (by omega), x⟫⁻¹ +
          s * (⟪altNormal z (j.1 + 1) (by omega), x⟫⁻¹ -
            ⟪altNormal z j.1 (by omega), x⟫⁻¹)) ^ (1 + p)) := fun j ↦
    mul_nonneg (hcoeff_nonneg ⟨j.1 + 1, by omega⟩) (hmid_int j).le
  have hms_nn : (0 : ℝ) ≤ ∑ j : Fin (m - 2), ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
      (∫ s in (0 : ℝ)..1,
        (⟪altNormal z j.1 (by omega), x⟫⁻¹ +
          s * (⟪altNormal z (j.1 + 1) (by omega), x⟫⁻¹ -
            ⟪altNormal z j.1 (by omega), x⟫⁻¹)) ^ (1 + p)) :=
    Finset.sum_nonneg fun j _ ↦ hmid_nn j
  have hsum_pos : 0 < (p + 1) * volume.real K * altFunF K z p x := by
    rw [altFunF_eq_piecewise_integral hgen hnop hp hx']
    rcases hnot_both_zero with hpos0 | hpos1
    · have ht0 := mul_pos hpos0 hfirst_int; linarith
    · by_cases hm2 : m = 2
      · have hcast : (⟨m - 1, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        have htl : 0 < ⟪rotLeft (z ⟨m - 1, by omega⟩), x⟫ *
            (∫ s in (0 : ℝ)..1, (s * ⟪altNormal z (m - 2) (by omega), x⟫⁻¹) ^ (1 + p)) := by
          rw [hcast]; exact mul_pos hpos1 hlast_int
        linarith
      · have hpos_mid : 0 < ∑ j : Fin (m - 2),
            ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
              (∫ s in (0 : ℝ)..1,
                (⟪altNormal z j.1 (by omega), x⟫⁻¹ +
                  s * (⟪altNormal z (j.1 + 1) (by omega), x⟫⁻¹ -
                    ⟪altNormal z j.1 (by omega), x⟫⁻¹)) ^ (1 + p)) :=
          Finset.sum_pos' (fun j _ ↦ hmid_nn j) ⟨⟨0, by omega⟩, Finset.mem_univ _,
            mul_pos hpos1 (hmid_int ⟨0, by omega⟩)⟩
        linarith
  exact pos_of_mul_pos_right hsum_pos
    (mul_pos (by linarith : 0 < p + 1) hgen.isConvexBody.volumeReal_pos).le

end AlgebraicFunctional


end Papers.arxiv_2412_01475
