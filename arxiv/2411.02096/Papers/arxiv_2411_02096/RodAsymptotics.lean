module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tod, "Rod Structures and Patching
   Matrices: a review", arXiv:2411.02096, https://arxiv.org/abs/2411.02096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2411_02096.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rod Structures, Patching Matrices, and Asymptotics

This module formalizes Section 3 (Subsections 3.1–3.4) and Subsection 4.1 of Paul Tod,
*Rod Structures and Patching Matrices: a review* (`arXiv:2411.02096`):

- Flat Euclidean four-space `ℝ⁴` in two-plane polar coordinates: Gram matrix, Weyl–Papapetrou
  coordinates `(r, z)`, rod kernels, node at the origin, and patching matrices `P_+`, `P_-`,
  `P̃_-` related by node-passing and the swap matrix (Subsections 3.1 and 4.1);
- The Lorentzian and Riemannian Schwarzschild solutions: Gram matrix, determinant identity,
  three-rod structure with nodes at `z = ±m`, patching matrices `P_+`, `P_0`, `P_-`, and
  exact node-passing transitions (Subsection 3.2);
- AF/ALF asymptotic expansions of the Riemannian Ernst patching matrix `P_+` and limits at
  infinity (Subsection 3.3);
- AE/ALE linearised perturbations `Φ`, `S`, `Ξ`, `ψ` solving the linearised Yang, dipole, and
  twist equations, together with their axis expansion for `P_+` (Subsection 3.3).

All theorems are proved under standard Lean axioms with zero `sorry`.
-/

namespace Papers.arxiv_2411_02096

noncomputable section

public section

open Filter Matrix Topology
open scoped Asymptotics

/-! ### Flat Euclidean Space `ℝ⁴` (Subsections 3.1 and 4.1) -/

/-- Gram matrix of flat Euclidean `ℝ⁴` in two-plane polar coordinates `(R₁, φ₁, R₂, φ₂)`. -/
def e4Gram (R₁ R₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![R₁ ^ 2, 0; 0, R₂ ^ 2]

theorem e4Gram_def (R₁ R₂ : ℝ) : e4Gram R₁ R₂ = !![R₁ ^ 2, 0; 0, R₂ ^ 2] := by rfl

@[simp]
theorem e4Gram_apply_00 (R₁ R₂ : ℝ) : e4Gram R₁ R₂ 0 0 = R₁ ^ 2 := by rfl

@[simp]
theorem e4Gram_apply_01 (R₁ R₂ : ℝ) : e4Gram R₁ R₂ 0 1 = 0 := by rfl

@[simp]
theorem e4Gram_apply_10 (R₁ R₂ : ℝ) : e4Gram R₁ R₂ 1 0 = 0 := by rfl

@[simp]
theorem e4Gram_apply_11 (R₁ R₂ : ℝ) : e4Gram R₁ R₂ 1 1 = R₂ ^ 2 := by rfl

/-- Weyl–Papapetrou radial coordinate `r = R₁ R₂` for flat `ℝ⁴`. -/
def e4R (R₁ R₂ : ℝ) : ℝ := R₁ * R₂

theorem e4R_def (R₁ R₂ : ℝ) : e4R R₁ R₂ = R₁ * R₂ := by rfl

/-- Weyl–Papapetrou axial coordinate `z = (R₁² - R₂²) / 2` for flat `ℝ⁴`. -/
def e4Z (R₁ R₂ : ℝ) : ℝ := (R₁ ^ 2 - R₂ ^ 2) / 2

theorem e4Z_def (R₁ R₂ : ℝ) : e4Z R₁ R₂ = (R₁ ^ 2 - R₂ ^ 2) / 2 := by rfl

/-- Determinant identity `det J = r²` for flat `ℝ⁴`. -/
theorem det_e4Gram (R₁ R₂ : ℝ) : (e4Gram R₁ R₂).det = (e4R R₁ R₂) ^ 2 := by
  rw [e4Gram_def, e4R_def, Matrix.det_fin_two_of]
  ring

/-- Upper rod `R₂ = 0, R₁ ≠ 0` of `ℝ⁴`: `r = 0`, `z > 0`, and kernel spanned by `∂_{φ₂}`. -/
theorem e4_upperRod {R₁ : ℝ} (hR₁ : R₁ ≠ 0) :
    e4R R₁ 0 = 0 ∧ 0 < e4Z R₁ 0 ∧ e4Gram R₁ 0 *ᵥ ![0, 1] = 0 ∧
      ∀ v : Fin 2 → ℝ, e4Gram R₁ 0 *ᵥ v = 0 ↔ v 0 = 0 := by
  have hsq : 0 < R₁ ^ 2 := sq_pos_of_ne_zero hR₁
  refine ⟨by simp [e4R_def], by rw [e4Z_def]; linarith, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [e4Gram_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro v
    constructor
    · intro hv
      have h0 := congr_fun hv 0
      simp only [e4Gram_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hsq)
    · intro hv0
      ext i
      fin_cases i <;> simp [e4Gram_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0]

/-- Lower rod `R₁ = 0, R₂ ≠ 0` of `ℝ⁴`: `r = 0`, `z < 0`, and kernel spanned by `∂_{φ₁}`. -/
theorem e4_lowerRod {R₂ : ℝ} (hR₂ : R₂ ≠ 0) :
    e4R 0 R₂ = 0 ∧ e4Z 0 R₂ < 0 ∧ e4Gram 0 R₂ *ᵥ ![1, 0] = 0 ∧
      ∀ v : Fin 2 → ℝ, e4Gram 0 R₂ *ᵥ v = 0 ↔ v 1 = 0 := by
  have hsq : 0 < R₂ ^ 2 := sq_pos_of_ne_zero hR₂
  refine ⟨by simp [e4R_def], by rw [e4Z_def]; linarith, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [e4Gram_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro v
    constructor
    · intro hv
      have h1 := congr_fun hv 1
      simp only [e4Gram_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, zero_add, Pi.zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hsq)
    · intro hv1
      ext i
      fin_cases i <;> simp [e4Gram_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]

/-- Node at the origin `R₁ = R₂ = 0` of `ℝ⁴`: `J = 0`, `r = 0`, and `z = 0`. -/
theorem e4_originNode : e4Gram 0 0 = 0 ∧ e4R 0 0 = 0 ∧ e4Z 0 0 = 0 := by
  refine ⟨?_, by simp [e4R_def], by simp [e4Z_def]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Upper-rod patching matrix `P_+` for flat `ℝ⁴`. -/
def e4PPlus (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 * z)⁻¹, 0; 0, -(2 * z)]

theorem e4PPlus_def (z : ℝ) : e4PPlus z = !![(2 * z)⁻¹, 0; 0, -(2 * z)] := by rfl

@[simp]
theorem e4PPlus_apply_00 (z : ℝ) : e4PPlus z 0 0 = (2 * z)⁻¹ := by rfl

@[simp]
theorem e4PPlus_apply_01 (z : ℝ) : e4PPlus z 0 1 = 0 := by rfl

@[simp]
theorem e4PPlus_apply_10 (z : ℝ) : e4PPlus z 1 0 = 0 := by rfl

@[simp]
theorem e4PPlus_apply_11 (z : ℝ) : e4PPlus z 1 1 = -(2 * z) := by rfl

/-- Lower-rod patching matrix `P_-` for flat `ℝ⁴`. -/
def e4PMinus (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(2 * z)⁻¹, 0; 0, 2 * z]

theorem e4PMinus_def (z : ℝ) : e4PMinus z = !![-(2 * z)⁻¹, 0; 0, 2 * z] := by rfl

@[simp]
theorem e4PMinus_apply_00 (z : ℝ) : e4PMinus z 0 0 = -(2 * z)⁻¹ := by rfl

@[simp]
theorem e4PMinus_apply_01 (z : ℝ) : e4PMinus z 0 1 = 0 := by rfl

@[simp]
theorem e4PMinus_apply_10 (z : ℝ) : e4PMinus z 1 0 = 0 := by rfl

@[simp]
theorem e4PMinus_apply_11 (z : ℝ) : e4PMinus z 1 1 = 2 * z := by rfl

/-- Node-passed lower-rod patching matrix `P̃_-` obtained from `P_+` at the origin node. -/
def e4PTildeMinus (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  passNode 0 z (e4PPlus z)

theorem e4PTildeMinus_def (z : ℝ) : e4PTildeMinus z = passNode 0 z (e4PPlus z) := by rfl

/-- `P_+` equals the Riemannian Ernst potential evaluated at `f = 2z, ψ = 0`. -/
theorem e4PPlus_eq_riemannianErnst (z : ℝ) : e4PPlus z = riemannianErnst (2 * z) 0 := by
  ext i j
  by_cases hz : z = 0
  · subst hz
    fin_cases i <;> fin_cases j <;> simp
  · have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
    fin_cases i <;> fin_cases j <;> simp
    field_simp [h2z]

/-- Determinant of `P_+` for flat `ℝ⁴` away from the node `z = 0`. -/
theorem det_e4PPlus {z : ℝ} (hz : z ≠ 0) : (e4PPlus z).det = -1 := by
  rw [e4PPlus_eq_riemannianErnst]
  exact det_riemannianErnst (mul_ne_zero two_ne_zero hz) 0

/-- Determinant of `P_-` for flat `ℝ⁴` away from the node `z = 0`. -/
theorem det_e4PMinus {z : ℝ} (hz : z ≠ 0) : (e4PMinus z).det = -1 := by
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  rw [e4PMinus_def, Matrix.det_fin_two_of]
  field_simp [h2z]
  ring

/-- Explicit form of `P̃_- = passNode 0 z P_+` away from the origin node. -/
theorem e4PTildeMinus_eq {z : ℝ} (hz : z ≠ 0) :
    e4PTildeMinus z = !![2 * z, 0; 0, -(2 * z)⁻¹] := by
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e4PTildeMinus_def, passNode_def] <;> field_simp [h2z]

/-- Equivalence of `P_-` and `P̃_-` under conjugation by the swap matrix. -/
theorem e4PMinus_eq_patchConj_swapMat {z : ℝ} (hz : z ≠ 0) :
    e4PMinus z = patchConj swapMat (e4PTildeMinus z) := by
  rw [e4PTildeMinus_eq hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [patchConj_def, swapMat_def, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Schwarzschild Solution (Subsection 3.2) -/

/-- Gram matrix `J` of the Lorentzian Schwarzschild solution in coordinates `(R, θ)`. -/
def schwarzschildGram (m R θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - 2 * m / R, 0; 0, -(R ^ 2 * Real.sin θ ^ 2)]

theorem schwarzschildGram_def (m R θ : ℝ) :
    schwarzschildGram m R θ = !![1 - 2 * m / R, 0; 0, -(R ^ 2 * Real.sin θ ^ 2)] := by rfl

/-- Weyl–Papapetrou radial coordinate `r = √(R(R - 2m)) sin θ` for Schwarzschild. -/
def schwarzschildR (m R θ : ℝ) : ℝ :=
  Real.sqrt (R * (R - 2 * m)) * Real.sin θ

theorem schwarzschildR_def (m R θ : ℝ) :
    schwarzschildR m R θ = Real.sqrt (R * (R - 2 * m)) * Real.sin θ := by rfl

/-- Weyl–Papapetrou axial coordinate `z = (R - m) cos θ` for Schwarzschild. -/
def schwarzschildZ (m R θ : ℝ) : ℝ :=
  (R - m) * Real.cos θ

theorem schwarzschildZ_def (m R θ : ℝ) :
    schwarzschildZ m R θ = (R - m) * Real.cos θ := by rfl

/-- Determinant identity `det J = -r²` for Lorentzian Schwarzschild outside the horizon. -/
theorem det_schwarzschildGram {m R : ℝ} (hm : 0 < m) (hR : 2 * m < R) (θ : ℝ) :
    (schwarzschildGram m R θ).det = -(schwarzschildR m R θ ^ 2) := by
  have hRpos : 0 < R := by linarith
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hprod : 0 ≤ R * (R - 2 * m) := mul_nonneg (le_of_lt hRpos) (by linarith)
  rw [schwarzschildGram_def, schwarzschildR_def, Matrix.det_fin_two_of, mul_pow,
    Real.sq_sqrt hprod]
  field_simp [hRne]
  ring

/-- The three Schwarzschild rods (`θ = 0`, `R = 2m`, `θ = π`) lie on `r = 0` with nodes at
`z = ±m`. -/
theorem schwarzschild_rods {m : ℝ} (hm : 0 < m) (R θ : ℝ) :
    (schwarzschildR m R 0 = 0 ∧ schwarzschildZ m R 0 = R - m ∧
        schwarzschildGram m R 0 *ᵥ ![0, 1] = 0) ∧
      (schwarzschildR m (2 * m) θ = 0 ∧ schwarzschildZ m (2 * m) θ = m * Real.cos θ ∧
        schwarzschildGram m (2 * m) θ *ᵥ ![1, 0] = 0) ∧
      (schwarzschildR m R Real.pi = 0 ∧ schwarzschildZ m R Real.pi = -(R - m) ∧
        schwarzschildGram m R Real.pi *ᵥ ![0, 1] = 0) ∧
      (schwarzschildZ m (2 * m) 0 = m ∧ schwarzschildGram m (2 * m) 0 = 0) ∧
      (schwarzschildZ m (2 * m) Real.pi = -m ∧ schwarzschildGram m (2 * m) Real.pi = 0) := by
  have hmne : 2 * m ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hm)
  have h1m : 1 - 2 * m / (2 * m) = 0 := by rw [div_self hmne, sub_self]
  refine ⟨⟨by simp [schwarzschildR_def], by simp [schwarzschildZ_def], ?_⟩,
    ⟨by simp [schwarzschildR_def], by rw [schwarzschildZ_def]; ring, ?_⟩,
    ⟨by simp [schwarzschildR_def], by simp [schwarzschildZ_def], ?_⟩,
    ⟨by rw [schwarzschildZ_def, Real.cos_zero]; ring, ?_⟩,
    ⟨by rw [schwarzschildZ_def, Real.cos_pi]; ring, ?_⟩⟩
  · ext i; fin_cases i <;>
      simp [schwarzschildGram_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;>
      simp [schwarzschildGram_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1m]
  · ext i; fin_cases i <;>
      simp [schwarzschildGram_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [schwarzschildGram_def, h1m]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [schwarzschildGram_def, h1m]

/-- Top-rod patching matrix `P_+` for Lorentzian Schwarzschild. -/
def schwarzschildPPlus (m z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z + m) / (z - m), 0; 0, (z - m) / (z + m)]

theorem schwarzschildPPlus_def (m z : ℝ) :
    schwarzschildPPlus m z = !![(z + m) / (z - m), 0; 0, (z - m) / (z + m)] := by rfl

/-- Horizon-rod patching matrix `P_0` for Lorentzian Schwarzschild. -/
def schwarzschildPZero (m z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 * (z ^ 2 - m ^ 2), 0; 0, (4 * (z ^ 2 - m ^ 2))⁻¹]

theorem schwarzschildPZero_def (m z : ℝ) :
    schwarzschildPZero m z = !![4 * (z ^ 2 - m ^ 2), 0; 0, (4 * (z ^ 2 - m ^ 2))⁻¹] := by rfl

/-- Bottom-rod patching matrix `P_-` for Lorentzian Schwarzschild. -/
def schwarzschildPMinus (m z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z - m) / (z + m), 0; 0, (z + m) / (z - m)]

theorem schwarzschildPMinus_def (m z : ℝ) :
    schwarzschildPMinus m z = !![(z - m) / (z + m), 0; 0, (z + m) / (z - m)] := by rfl

/-- On the top rod `θ = 0` (`R = z + m`) with `ψ = 0`, `P_+` equals the Lorentzian Ernst
potential `lorentzianErnst (1 - 2m / (z + m)) 0`. -/
theorem schwarzschildPPlus_eq_lorentzianErnst {m z : ℝ} (h1 : z + m ≠ 0) (h2 : z - m ≠ 0) :
    schwarzschildPPlus m z = lorentzianErnst (1 - 2 * m / (z + m)) 0 := by
  have hf : 1 - 2 * m / (z + m) = (z - m) / (z + m) := by
    field_simp [h1]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [schwarzschildPPlus_def, hf]
  field_simp [h1, h2]

private lemma schwarzschild_denoms_ne_zero {m z : ℝ} (h1 : z ≠ m) (h2 : z ≠ -m) :
    z - m ≠ 0 ∧ z + m ≠ 0 ∧ z ^ 2 - m ^ 2 ≠ 0 := by
  have hsub : z - m ≠ 0 := sub_ne_zero.mpr h1
  have hadd : z + m ≠ 0 := fun h ↦ h2 (by linarith)
  refine ⟨hsub, hadd, ?_⟩
  have : z ^ 2 - m ^ 2 = (z - m) * (z + m) := by ring
  rw [this]
  exact mul_ne_zero hsub hadd

/-- Determinants of all three Lorentzian Schwarzschild patching matrices equal `1`. -/
theorem det_schwarzschildP {m z : ℝ} (h1 : z ≠ m) (h2 : z ≠ -m) :
    (schwarzschildPPlus m z).det = 1 ∧ (schwarzschildPZero m z).det = 1 ∧
      (schwarzschildPMinus m z).det = 1 := by
  obtain ⟨hsub, hadd, hsq⟩ := schwarzschild_denoms_ne_zero h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [schwarzschildPPlus_def, Matrix.det_fin_two_of]; field_simp [hsub, hadd]; ring
  · rw [schwarzschildPZero_def, Matrix.det_fin_two_of]; field_simp [hsq]; ring
  · rw [schwarzschildPMinus_def, Matrix.det_fin_two_of]; field_simp [hsub, hadd]; ring

/-- Node-passing transitions for Lorentzian Schwarzschild across `z = m` and `z = -m`. -/
theorem schwarzschild_nodePassing {m z : ℝ} (h1 : z ≠ m) (h2 : z ≠ -m) :
    passNode m z (schwarzschildPPlus m z) = schwarzschildPZero m z ∧
      passNodeInv (-m) z (schwarzschildPZero m z) = schwarzschildPMinus m z := by
  obtain ⟨hsub, hadd, hsq⟩ := schwarzschild_denoms_ne_zero h1 h2
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [passNode_def, schwarzschildPPlus_def, schwarzschildPZero_def] <;>
      field_simp [hsub, hadd, hsq] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [passNodeInv_def, schwarzschildPZero_def, schwarzschildPMinus_def] <;>
      field_simp [hsub, hadd, hsq] <;> ring

/-- Top-rod patching matrix `P_+` for Riemannian Schwarzschild. -/
def riemSchwarzschildPPlus (m z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z + m) / (z - m), 0; 0, -((z - m) / (z + m))]

theorem riemSchwarzschildPPlus_def (m z : ℝ) :
    riemSchwarzschildPPlus m z = !![(z + m) / (z - m), 0; 0, -((z - m) / (z + m))] := by rfl

/-- Bolt-rod patching matrix `P_0` for Riemannian Schwarzschild. -/
def riemSchwarzschildPZero (m z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 * (z ^ 2 - m ^ 2), 0; 0, -((4 * (z ^ 2 - m ^ 2))⁻¹)]

theorem riemSchwarzschildPZero_def (m z : ℝ) :
    riemSchwarzschildPZero m z = !![4 * (z ^ 2 - m ^ 2), 0; 0, -((4 * (z ^ 2 - m ^ 2))⁻¹)] := by
  rfl

/-- Bottom-rod patching matrix `P_-` for Riemannian Schwarzschild. -/
def riemSchwarzschildPMinus (m z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z - m) / (z + m), 0; 0, -((z + m) / (z - m))]

theorem riemSchwarzschildPMinus_def (m z : ℝ) :
    riemSchwarzschildPMinus m z = !![(z - m) / (z + m), 0; 0, -((z + m) / (z - m))] := by rfl

/-- On the top rod `θ = 0` (`R = z + m`) with `ψ = 0`, the Riemannian Schwarzschild `P_+`
equals `riemannianErnst (1 - 2m / (z + m)) 0`. -/
theorem riemSchwarzschildPPlus_eq_riemannianErnst {m z : ℝ} (h1 : z + m ≠ 0) (h2 : z - m ≠ 0) :
    riemSchwarzschildPPlus m z = riemannianErnst (1 - 2 * m / (z + m)) 0 := by
  have hf : 1 - 2 * m / (z + m) = (z - m) / (z + m) := by
    field_simp [h1]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [riemSchwarzschildPPlus_def, hf]
  field_simp [h1, h2]

/-- Determinants (`-1`) and node-passing transitions for Riemannian Schwarzschild. -/
theorem riemSchwarzschild_det_and_nodePassing {m z : ℝ} (h1 : z ≠ m) (h2 : z ≠ -m) :
    (riemSchwarzschildPPlus m z).det = -1 ∧ (riemSchwarzschildPZero m z).det = -1 ∧
      (riemSchwarzschildPMinus m z).det = -1 ∧
      passNode m z (riemSchwarzschildPPlus m z) = riemSchwarzschildPZero m z ∧
      passNodeInv (-m) z (riemSchwarzschildPZero m z) = riemSchwarzschildPMinus m z := by
  obtain ⟨hsub, hadd, hsq⟩ := schwarzschild_denoms_ne_zero h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [riemSchwarzschildPPlus_def, Matrix.det_fin_two_of]; field_simp [hsub, hadd]; ring
  · rw [riemSchwarzschildPZero_def, Matrix.det_fin_two_of]; field_simp [hsq]; ring
  · rw [riemSchwarzschildPMinus_def, Matrix.det_fin_two_of]; field_simp [hsub, hadd]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [passNode_def, riemSchwarzschildPPlus_def, riemSchwarzschildPZero_def] <;>
      field_simp [hsub, hadd, hsq] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [passNodeInv_def, riemSchwarzschildPZero_def, riemSchwarzschildPMinus_def] <;>
      field_simp [hsub, hadd, hsq] <;> ring

/-! ### AF/ALF Asymptotics (Subsection 3.3) -/

private lemma zpow_neg_tendsto_zero (n : ℕ) (hn : 0 < n) :
    Tendsto (fun z : ℝ ↦ z ^ (-(n : ℤ))) atTop (nhds 0) := by
  have hpow : Tendsto (fun z : ℝ ↦ (z ^ n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.ne_of_gt hn))
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _
  rw [_root_.zpow_neg, zpow_natCast]

private lemma isBigO_zpow_of_le {a b : ℤ} (hab : a ≤ b) :
    (fun z : ℝ ↦ z ^ a) =O[atTop] (fun z : ℝ ↦ z ^ b) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hpos a),
    abs_of_pos (zpow_pos hpos b)]
  exact zpow_le_zpow_right₀ hz hab

private lemma isBigO_inv_one_of_tendsto_one {f : ℝ → ℝ} (hf : Tendsto f atTop (nhds 1)) :
    (fun z ↦ (f z)⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  have hge : ∀ᶠ z in atTop, (1 / 2 : ℝ) < f z :=
    hf.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [hge] with z hz
  have hfpos : 0 < f z := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfpos), norm_one, mul_one]
  rw [inv_le_comm₀ hfpos (by norm_num)]
  linarith

private lemma isBigO_one_of_tendsto_one {f : ℝ → ℝ} (hf : Tendsto f atTop (nhds 1)) :
    f =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  have hmem : ∀ᶠ z in atTop, f z ∈ Set.Ioo (0 : ℝ) 2 :=
    hf.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hmem] with z ⟨h0, h2⟩
  rw [Real.norm_eq_abs, abs_of_pos h0, norm_one, mul_one]
  exact le_of_lt h2

/-- Entrywise AF/ALF asymptotic expansion of the Riemannian Ernst patching matrix `P_+`
and its limit `diag(1, -1)` as `z → ∞`. -/
theorem af_alf_riemannianErnst_asymptotics {m L : ℝ} {f ψ : ℝ → ℝ}
    (hf : (fun z ↦ f z - (1 - 2 * m / z)) =O[atTop] (fun z ↦ z ^ (-2 : ℤ)))
    (hψ : (fun z ↦ ψ z - 2 * L / z ^ 2) =O[atTop] (fun z ↦ z ^ (-3 : ℤ))) :
    ((fun z ↦ riemannianErnst (f z) (ψ z) 0 0 - (1 + 2 * m / z)) =O[atTop]
        (fun z ↦ z ^ (-2 : ℤ))) ∧
      ((fun z ↦ riemannianErnst (f z) (ψ z) 0 1 - (-(2 * L / z ^ 2))) =O[atTop]
        (fun z ↦ z ^ (-3 : ℤ))) ∧
      ((fun z ↦ riemannianErnst (f z) (ψ z) 1 1 - (-1 + 2 * m / z)) =O[atTop]
        (fun z ↦ z ^ (-2 : ℤ))) ∧
      Tendsto (fun z ↦ riemannianErnst (f z) (ψ z)) atTop (nhds !![1, 0; 0, -1]) := by
  have hf_diff0 : Tendsto (fun z ↦ f z - (1 - 2 * m / z)) atTop (nhds 0) :=
    hf.trans_tendsto (zpow_neg_tendsto_zero 2 (by norm_num))
  have h2m_zero : Tendsto (fun z : ℝ ↦ 2 * m / z) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * m)).mul tendsto_inv_atTop_zero
  have hf_lim : Tendsto f atTop (nhds 1) := by
    have h1 : Tendsto (fun z ↦ (f z - (1 - 2 * m / z)) + (1 - 2 * m / z)) atTop
        (nhds (0 + (1 - 0))) :=
      hf_diff0.add (tendsto_const_nhds.sub h2m_zero)
    simpa using h1
  have hψ_diff0 : Tendsto (fun z ↦ ψ z - 2 * L / z ^ 2) atTop (nhds 0) :=
    hψ.trans_tendsto (zpow_neg_tendsto_zero 3 (by norm_num))
  have h2L_zero : Tendsto (fun z : ℝ ↦ 2 * L / z ^ 2) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 2 * L)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num)))
  have hψ_lim : Tendsto ψ atTop (nhds 0) := by
    have h1 : Tendsto (fun z ↦ (ψ z - 2 * L / z ^ 2) + 2 * L / z ^ 2) atTop (nhds (0 + 0)) :=
      hψ_diff0.add h2L_zero
    simpa using h1
  have hfinv_O1 : (fun z ↦ (f z)⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_inv_one_of_tendsto_one hf_lim
  have hf_ne : ∀ᶠ z in atTop, f z ≠ 0 :=
    (hf_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ hz ↦ ne_of_gt hz
  have h1plus_O1 : (fun z : ℝ ↦ 1 + 2 * m / z) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_one_of_tendsto_one (by simpa using tendsto_const_nhds.add h2m_zero)
  have h4m_O : (fun z : ℝ ↦ 4 * m ^ 2 / z ^ 2) =O[atTop] (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
    have heq : (fun z : ℝ ↦ 4 * m ^ 2 / z ^ 2) = fun z ↦ (4 * m ^ 2) * z ^ (-2 : ℤ) := by
      ext z; simp [div_eq_mul_inv, _root_.zpow_neg]
    rw [heq]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  have h00 : (fun z ↦ riemannianErnst (f z) (ψ z) 0 0 - (1 + 2 * m / z)) =O[atTop]
      (fun z ↦ z ^ (-2 : ℤ)) := by
    have hnum : (fun z ↦ -(f z - (1 - 2 * m / z)) * (1 + 2 * m / z) + 4 * m ^ 2 / z ^ 2)
        =O[atTop] (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
      have h1 : (fun z ↦ -(f z - (1 - 2 * m / z)) * (1 + 2 * m / z)) =O[atTop]
          (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
        simpa using (hf.neg_left.mul h1plus_O1)
      exact h1.add h4m_O
    have hprod : (fun z ↦ (f z)⁻¹ *
        (-(f z - (1 - 2 * m / z)) * (1 + 2 * m / z) + 4 * m ^ 2 / z ^ 2))
        =O[atTop] (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
      simpa using hfinv_O1.mul hnum
    refine hprod.congr' ?_ EventuallyEq.rfl
    filter_upwards [hf_ne, eventually_gt_atTop (0 : ℝ)] with z hfz hz
    have hzne : z ≠ 0 := ne_of_gt hz
    simp only [riemannianErnst_apply_00]
    field_simp [hfz, hzne]
    ring
  have hfsub1_O : (fun z ↦ f z - 1) =O[atTop] (fun z : ℝ ↦ z ^ (-1 : ℤ)) := by
    have h2m_O : (fun z : ℝ ↦ -(2 * m / z)) =O[atTop] (fun z : ℝ ↦ z ^ (-1 : ℤ)) := by
      have heq : (fun z : ℝ ↦ -(2 * m / z)) = fun z ↦ -(2 * m) * z ^ (-1 : ℤ) := by
        ext z; simp [div_eq_mul_inv]
      rw [heq]
      exact (Asymptotics.isBigO_refl _ _).const_mul_left _
    have hsum := (hf.trans (isBigO_zpow_of_le (by norm_num : (-2 : ℤ) ≤ -1))).add h2m_O
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    ring
  have h2L_O : (fun z : ℝ ↦ 2 * L / z ^ 2) =O[atTop] (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
    have heq : (fun z : ℝ ↦ 2 * L / z ^ 2) = fun z ↦ (2 * L) * z ^ (-2 : ℤ) := by
      ext z; simp [div_eq_mul_inv, _root_.zpow_neg]
    rw [heq]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  have h01 : (fun z ↦ riemannianErnst (f z) (ψ z) 0 1 - (-(2 * L / z ^ 2))) =O[atTop]
      (fun z ↦ z ^ (-3 : ℤ)) := by
    have hcross : (fun z ↦ (2 * L / z ^ 2) * (f z - 1)) =O[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ)) := by
      have hm := h2L_O.mul hfsub1_O
      refine hm.congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [← zpow_add₀ (ne_of_gt hz)]
      norm_num
    have hnum := hψ.neg_left.add hcross
    have hprod : (fun z ↦ (f z)⁻¹ * (-(ψ z - 2 * L / z ^ 2) + (2 * L / z ^ 2) * (f z - 1)))
        =O[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ)) := by
      simpa using hfinv_O1.mul hnum
    refine hprod.congr' ?_ EventuallyEq.rfl
    filter_upwards [hf_ne] with z hfz
    simp only [riemannianErnst_apply_01]
    field_simp [hfz]
    ring
  have hψ_O2 : ψ =O[atTop] (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
    have hsum := (hψ.trans (isBigO_zpow_of_le (by norm_num : (-3 : ℤ) ≤ -2))).add h2L_O
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    ring
  have h11 : (fun z ↦ riemannianErnst (f z) (ψ z) 1 1 - (-1 + 2 * m / z)) =O[atTop]
      (fun z ↦ z ^ (-2 : ℤ)) := by
    have hψ2 : (fun z ↦ ψ z ^ 2) =O[atTop] (fun z : ℝ ↦ z ^ (-4 : ℤ)) := by
      have hm := hψ_O2.mul hψ_O2
      refine hm.congr' ?_ ?_
      · filter_upwards with z; rw [sq]
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
        rw [← zpow_add₀ (ne_of_gt hz)]; norm_num
    have hterm1 : (fun z ↦ (f z)⁻¹ * ψ z ^ 2) =O[atTop] (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
      have hm := hfinv_O1.mul (hψ2.trans (isBigO_zpow_of_le (by norm_num : (-4 : ℤ) ≤ -2)))
      simpa using hm
    have hdiff := hterm1.sub hf
    refine hdiff.congr' ?_ EventuallyEq.rfl
    filter_upwards [hf_ne] with z hfz
    simp only [riemannianErnst_apply_11]
    field_simp [hfz]
    ring
  have hlim : Tendsto (fun z ↦ riemannianErnst (f z) (ψ z)) atTop (nhds !![1, 0; 0, -1]) := by
    have h01lim : Tendsto (fun z ↦ -ψ z / f z) atTop (nhds (-0 / 1)) :=
      hψ_lim.neg.div hf_lim one_ne_zero
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [riemannianErnst_apply_00] using hf_lim.inv₀ one_ne_zero
    · simpa [riemannianErnst_apply_01] using h01lim
    · simpa [riemannianErnst_apply_10] using h01lim
    · have h11lim : Tendsto (fun z ↦ (ψ z ^ 2 - f z ^ 2) / f z) atTop
          (nhds ((0 ^ 2 - 1 ^ 2) / 1)) :=
        ((hψ_lim.pow 2).sub (hf_lim.pow 2)).div hf_lim one_ne_zero
      simpa [riemannianErnst_apply_11] using h11lim
  exact ⟨h00, h01, h11, hlim⟩

/-! ### AE/ALE Linearised Perturbations (Subsection 3.3) -/

/-- Monopole perturbation `Φ(u, v) = 2M / (u² + v²)` for AE/ALE asymptotics. -/
def aePhi (M : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * M / (p.1 ^ 2 + p.2 ^ 2)

theorem aePhi_def (M : ℝ) (p : ℝ × ℝ) : aePhi M p = 2 * M / (p.1 ^ 2 + p.2 ^ 2) := by rfl

/-- Dipole-like potential `S(u, v) = L (u² - v²) / (u² + v²)³` for AE/ALE asymptotics. -/
def aeS (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  L * (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 3

theorem aeS_def (L : ℝ) (p : ℝ × ℝ) :
    aeS L p = L * (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 3 := by rfl

/-- Off-diagonal Gram perturbation `Ξ(u, v) = 2 L u² v² / (u² + v²)³`. -/
def aeXi (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * L * p.1 ^ 2 * p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ^ 3

theorem aeXi_def (L : ℝ) (p : ℝ × ℝ) :
    aeXi L p = 2 * L * p.1 ^ 2 * p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ^ 3 := by rfl

/-- Linearised twist potential `ψ(u, v) = -2 L u⁴ / (u² + v²)³`. -/
def aePsi (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(2 * L * p.1 ^ 4 / (p.1 ^ 2 + p.2 ^ 2) ^ 3)

theorem aePsi_def (L : ℝ) (p : ℝ × ℝ) :
    aePsi L p = -(2 * L * p.1 ^ 4 / (p.1 ^ 2 + p.2 ^ 2) ^ 3) := by rfl

private lemma hasDerivAt_sq_add_const (c u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 + c) (2 * u) u := by
  simpa using HasDerivAt.add_const c (hasDerivAt_pow 2 u)

private lemma hasDerivAt_const_add_sq (c v : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c + y ^ 2) (2 * v) v := by
  simpa using HasDerivAt.const_add c (hasDerivAt_pow 2 v)

private lemma hasDerivAt_sq_add_pow (n : ℕ) (c u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x ^ 2 + c) ^ n)
      ((n : ℝ) * (u ^ 2 + c) ^ (n - 1) * (2 * u)) u :=
  (hasDerivAt_sq_add_const c u).pow n

private lemma hasDerivAt_const_add_sq_pow (n : ℕ) (c v : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (c + y ^ 2) ^ n)
      ((n : ℝ) * (c + v ^ 2) ^ (n - 1) * (2 * v)) v :=
  (hasDerivAt_const_add_sq c v).pow n

private lemma hasDerivAt_aePhi_u (M u v : ℝ) (hR : u ^ 2 + v ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ aePhi M (x, v)) (-(4 * M * u) / (u ^ 2 + v ^ 2) ^ 2) u := by
  have hq := HasDerivAt.div (hasDerivAt_const u (2 * M)) (hasDerivAt_sq_add_const (v ^ 2) u) hR
  have hfn : (fun x ↦ aePhi M (x, v)) = (fun _ ↦ 2 * M) / (fun x ↦ x ^ 2 + v ^ 2) := by
    ext x; exact aePhi_def M (x, v)
  rw [hfn]
  convert hq using 1
  field_simp [hR]
  ring

private lemma hasDerivAt_aePhi_v (M u v : ℝ) (hR : u ^ 2 + v ^ 2 ≠ 0) :
    HasDerivAt (fun y ↦ aePhi M (u, y)) (-(4 * M * v) / (u ^ 2 + v ^ 2) ^ 2) v := by
  have hq := HasDerivAt.div (hasDerivAt_const v (2 * M)) (hasDerivAt_const_add_sq (u ^ 2) v) hR
  have hfn : (fun y ↦ aePhi M (u, y)) = (fun _ ↦ 2 * M) / (fun y ↦ u ^ 2 + y ^ 2) := by
    ext y; exact aePhi_def M (u, y)
  rw [hfn]
  convert hq using 1
  field_simp [hR]
  ring

/-- `Φ` solves the linearised Yang Laplace equation `(uv Φ_u)_u + (uv Φ_v)_v = 0`. -/
theorem aePhi_laplace (M : ℝ) {p : ℝ × ℝ} (hu : 0 < p.1) (hv : 0 < p.2) :
    partialR (fun q ↦ q.1 * q.2 * partialR (aePhi M) q) p +
      partialZ (fun q ↦ q.1 * q.2 * partialZ (aePhi M) q) p = 0 := by
  have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hu_eq : (fun x ↦ (x, p.2).1 * (x, p.2).2 * partialR (aePhi M) (x, p.2)) =ᶠ[𝓝 p.1]
      (fun x ↦ -(4 * M * p.2 * x ^ 2) / (x ^ 2 + p.2 ^ 2) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    have hRx : x ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (by positivity)
    rw [partialR_def, (hasDerivAt_aePhi_u M x p.2 hRx).deriv]
    ring
  have hv_eq : (fun y ↦ (p.1, y).1 * (p.1, y).2 * partialZ (aePhi M) (p.1, y)) =ᶠ[𝓝 p.2]
      (fun y ↦ -(4 * M * p.1 * y ^ 2) / (p.1 ^ 2 + y ^ 2) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hv] with y hy
    have hRy : p.1 ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (by positivity)
    rw [partialZ_def, (hasDerivAt_aePhi_v M p.1 y hRy).deriv]
    ring
  have hdu : HasDerivAt (fun x ↦ -(4 * M * p.2 * x ^ 2) / (x ^ 2 + p.2 ^ 2) ^ 2)
      (-(8 * M * p.1 * p.2 * (p.2 ^ 2 - p.1 ^ 2)) / (p.1 ^ 2 + p.2 ^ 2) ^ 3) p.1 := by
    have hnum : HasDerivAt (fun x ↦ -(4 * M * p.2 * x ^ 2)) (-(8 * M * p.2 * p.1)) p.1 := by
      have h1 := HasDerivAt.neg (HasDerivAt.const_mul (4 * M * p.2) (hasDerivAt_pow 2 p.1))
      convert h1 using 1; ring
    have hq := HasDerivAt.div hnum (hasDerivAt_sq_add_pow 2 (p.2 ^ 2) p.1) (pow_ne_zero 2 hR)
    convert hq using 1
    field_simp [hR]
    ring
  have hdv : HasDerivAt (fun y ↦ -(4 * M * p.1 * y ^ 2) / (p.1 ^ 2 + y ^ 2) ^ 2)
      (-(8 * M * p.1 * p.2 * (p.1 ^ 2 - p.2 ^ 2)) / (p.1 ^ 2 + p.2 ^ 2) ^ 3) p.2 := by
    have hnum : HasDerivAt (fun y ↦ -(4 * M * p.1 * y ^ 2)) (-(8 * M * p.1 * p.2)) p.2 := by
      have h1 := HasDerivAt.neg (HasDerivAt.const_mul (4 * M * p.1) (hasDerivAt_pow 2 p.2))
      convert h1 using 1; ring
    have hq := HasDerivAt.div hnum (hasDerivAt_const_add_sq_pow 2 (p.1 ^ 2) p.2) (pow_ne_zero 2 hR)
    convert hq using 1
    field_simp [hR]
    ring
  rw [partialR_def, partialZ_def, hu_eq.deriv_eq, hv_eq.deriv_eq, hdu.deriv, hdv.deriv]
  ring

private lemma hasDerivAt_aeS_u (L u v : ℝ) (hR : u ^ 2 + v ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ aeS L (x, v))
      (4 * L * u * (2 * v ^ 2 - u ^ 2) / (u ^ 2 + v ^ 2) ^ 4) u := by
  have hnum : HasDerivAt (fun x ↦ L * (x ^ 2 - v ^ 2)) (2 * L * u) u := by
    have h1 := HasDerivAt.const_mul L (HasDerivAt.sub_const (v ^ 2) (hasDerivAt_pow 2 u))
    convert h1 using 1; ring
  have hq := HasDerivAt.div hnum (hasDerivAt_sq_add_pow 3 (v ^ 2) u) (pow_ne_zero 3 hR)
  have hfn : (fun x ↦ aeS L (x, v)) =
      (fun x ↦ L * (x ^ 2 - v ^ 2)) / (fun x ↦ (x ^ 2 + v ^ 2) ^ 3) := by
    ext x; exact aeS_def L (x, v)
  rw [hfn]
  convert hq using 1
  field_simp [hR]
  ring

private lemma hasDerivAt_aeS_v (L u v : ℝ) (hR : u ^ 2 + v ^ 2 ≠ 0) :
    HasDerivAt (fun y ↦ aeS L (u, y))
      (4 * L * v * (v ^ 2 - 2 * u ^ 2) / (u ^ 2 + v ^ 2) ^ 4) v := by
  have hnum : HasDerivAt (fun y ↦ L * (u ^ 2 - y ^ 2)) (-(2 * L * v)) v := by
    have h1 := HasDerivAt.const_mul L (HasDerivAt.const_sub (u ^ 2) (hasDerivAt_pow 2 v))
    convert h1 using 1; ring
  have hq := HasDerivAt.div hnum (hasDerivAt_const_add_sq_pow 3 (u ^ 2) v) (pow_ne_zero 3 hR)
  have hfn : (fun y ↦ aeS L (u, y)) =
      (fun y ↦ L * (u ^ 2 - y ^ 2)) / (fun y ↦ (u ^ 2 + y ^ 2) ^ 3) := by
    ext y; exact aeS_def L (u, y)
  rw [hfn]
  convert hq using 1
  field_simp [hR]
  ring

private lemma hasDerivAt_aeXi_u (L u v : ℝ) (hR : u ^ 2 + v ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ aeXi L (x, v))
      (4 * L * u * v ^ 2 * (v ^ 2 - 2 * u ^ 2) / (u ^ 2 + v ^ 2) ^ 4) u := by
  have hnum : HasDerivAt (fun x ↦ 2 * L * x ^ 2 * v ^ 2) (4 * L * u * v ^ 2) u := by
    have h1 := HasDerivAt.mul_const (HasDerivAt.const_mul (2 * L) (hasDerivAt_pow 2 u)) (v ^ 2)
    convert h1 using 1; ring
  have hq := HasDerivAt.div hnum (hasDerivAt_sq_add_pow 3 (v ^ 2) u) (pow_ne_zero 3 hR)
  have hfn : (fun x ↦ aeXi L (x, v)) =
      (fun x ↦ 2 * L * x ^ 2 * v ^ 2) / (fun x ↦ (x ^ 2 + v ^ 2) ^ 3) := by
    ext x; exact aeXi_def L (x, v)
  rw [hfn]
  convert hq using 1
  field_simp [hR]
  ring

private lemma hasDerivAt_aeXi_v (L u v : ℝ) (hR : u ^ 2 + v ^ 2 ≠ 0) :
    HasDerivAt (fun y ↦ aeXi L (u, y))
      (4 * L * u ^ 2 * v * (u ^ 2 - 2 * v ^ 2) / (u ^ 2 + v ^ 2) ^ 4) v := by
  have hnum : HasDerivAt (fun y ↦ 2 * L * u ^ 2 * y ^ 2) (4 * L * u ^ 2 * v) v := by
    have h1 := HasDerivAt.const_mul (2 * L * u ^ 2) (hasDerivAt_pow 2 v)
    convert h1 using 1; ring
  have hq := HasDerivAt.div hnum (hasDerivAt_const_add_sq_pow 3 (u ^ 2) v) (pow_ne_zero 3 hR)
  have hfn : (fun y ↦ aeXi L (u, y)) =
      (fun y ↦ 2 * L * u ^ 2 * y ^ 2) / (fun y ↦ (u ^ 2 + y ^ 2) ^ 3) := by
    ext y; exact aeXi_def L (u, y)
  rw [hfn]
  convert hq using 1
  field_simp [hR]
  ring

/-- Exact first-order duality `S_v = (uv)⁻¹ Ξ_u` and `S_u = -(uv)⁻¹ Ξ_v` between `S` and `Ξ`. -/
theorem aeS_aeXi_duality (L : ℝ) {p : ℝ × ℝ} (hu : 0 < p.1) (hv : 0 < p.2) :
    partialZ (aeS L) p = (p.1 * p.2)⁻¹ * partialR (aeXi L) p ∧
      partialR (aeS L) p = -((p.1 * p.2)⁻¹ * partialZ (aeXi L) p) := by
  have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hune : p.1 ≠ 0 := ne_of_gt hu
  have hvne : p.2 ≠ 0 := ne_of_gt hv
  rw [partialZ_def, partialR_def, partialR_def, partialZ_def,
    (hasDerivAt_aeS_v L p.1 p.2 hR).deriv, (hasDerivAt_aeXi_u L p.1 p.2 hR).deriv,
    (hasDerivAt_aeS_u L p.1 p.2 hR).deriv, (hasDerivAt_aeXi_v L p.1 p.2 hR).deriv]
  constructor
  · field_simp [hR, hune, hvne]
  · field_simp [hR, hune, hvne]
    ring

/-- `S` solves the Laplace equation `(uv S_u)_u + (uv S_v)_v = 0`. -/
theorem aeS_laplace (L : ℝ) {p : ℝ × ℝ} (hu : 0 < p.1) (hv : 0 < p.2) :
    partialR (fun q ↦ q.1 * q.2 * partialR (aeS L) q) p +
      partialZ (fun q ↦ q.1 * q.2 * partialZ (aeS L) q) p = 0 := by
  have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hu_eq : (fun x ↦ (x, p.2).1 * (x, p.2).2 * partialR (aeS L) (x, p.2)) =ᶠ[𝓝 p.1]
      (fun x ↦ 4 * L * x ^ 2 * p.2 * (2 * p.2 ^ 2 - x ^ 2) / (x ^ 2 + p.2 ^ 2) ^ 4) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    have hRx : x ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (by positivity)
    rw [partialR_def, (hasDerivAt_aeS_u L x p.2 hRx).deriv]
    ring
  have hv_eq : (fun y ↦ (p.1, y).1 * (p.1, y).2 * partialZ (aeS L) (p.1, y)) =ᶠ[𝓝 p.2]
      (fun y ↦ 4 * L * p.1 * y ^ 2 * (y ^ 2 - 2 * p.1 ^ 2) / (p.1 ^ 2 + y ^ 2) ^ 4) := by
    filter_upwards [Ioi_mem_nhds hv] with y hy
    have hRy : p.1 ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (by positivity)
    rw [partialZ_def, (hasDerivAt_aeS_v L p.1 y hRy).deriv]
    ring
  have hdu : HasDerivAt
      (fun x ↦ 4 * L * x ^ 2 * p.2 * (2 * p.2 ^ 2 - x ^ 2) / (x ^ 2 + p.2 ^ 2) ^ 4)
      (16 * L * p.1 * p.2 * (p.1 ^ 4 - 4 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4) /
        (p.1 ^ 2 + p.2 ^ 2) ^ 5) p.1 := by
    have hnum : HasDerivAt (fun x ↦ 4 * L * x ^ 2 * p.2 * (2 * p.2 ^ 2 - x ^ 2))
        (16 * L * p.1 * p.2 * (p.2 ^ 2 - p.1 ^ 2)) p.1 := by
      have h1 := HasDerivAt.mul
        (HasDerivAt.mul_const (HasDerivAt.const_mul (4 * L) (hasDerivAt_pow 2 p.1)) p.2)
        (HasDerivAt.const_sub (2 * p.2 ^ 2) (hasDerivAt_pow 2 p.1))
      convert h1 using 1; ring
    have hq := HasDerivAt.div hnum (hasDerivAt_sq_add_pow 4 (p.2 ^ 2) p.1) (pow_ne_zero 4 hR)
    convert hq using 1
    field_simp [hR]
    ring
  have hdv : HasDerivAt
      (fun y ↦ 4 * L * p.1 * y ^ 2 * (y ^ 2 - 2 * p.1 ^ 2) / (p.1 ^ 2 + y ^ 2) ^ 4)
      (-(16 * L * p.1 * p.2 * (p.1 ^ 4 - 4 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4)) /
        (p.1 ^ 2 + p.2 ^ 2) ^ 5) p.2 := by
    have hnum : HasDerivAt (fun y ↦ 4 * L * p.1 * y ^ 2 * (y ^ 2 - 2 * p.1 ^ 2))
        (16 * L * p.1 * p.2 * (p.2 ^ 2 - p.1 ^ 2)) p.2 := by
      have h1 := HasDerivAt.mul
        (HasDerivAt.const_mul (4 * L * p.1) (hasDerivAt_pow 2 p.2))
        (HasDerivAt.sub_const (2 * p.1 ^ 2) (hasDerivAt_pow 2 p.2))
      convert h1 using 1; ring
    have hq := HasDerivAt.div hnum (hasDerivAt_const_add_sq_pow 4 (p.1 ^ 2) p.2)
      (pow_ne_zero 4 hR)
    convert hq using 1
    field_simp [hR]
    ring
  rw [partialR_def, partialZ_def, hu_eq.deriv_eq, hv_eq.deriv_eq, hdu.deriv, hdv.deriv]
  ring

/-- `Ξ` solves the linearised off-diagonal equation `((uv)⁻¹ Ξ_u)_u + ((uv)⁻¹ Ξ_v)_v = 0`. -/
theorem aeXi_eq (L : ℝ) {p : ℝ × ℝ} (hu : 0 < p.1) (hv : 0 < p.2) :
    partialR (fun q ↦ (q.1 * q.2)⁻¹ * partialR (aeXi L) q) p +
      partialZ (fun q ↦ (q.1 * q.2)⁻¹ * partialZ (aeXi L) q) p = 0 := by
  have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hu_eq : (fun x ↦ ((x, p.2).1 * (x, p.2).2)⁻¹ * partialR (aeXi L) (x, p.2)) =ᶠ[𝓝 p.1]
      (fun x ↦ 4 * L * p.2 * (p.2 ^ 2 - 2 * x ^ 2) / (x ^ 2 + p.2 ^ 2) ^ 4) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    have hRx : x ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (by positivity)
    rw [partialR_def, (hasDerivAt_aeXi_u L x p.2 hRx).deriv]
    field_simp [ne_of_gt hx, ne_of_gt hv, hRx]
  have hv_eq : (fun y ↦ ((p.1, y).1 * (p.1, y).2)⁻¹ * partialZ (aeXi L) (p.1, y)) =ᶠ[𝓝 p.2]
      (fun y ↦ 4 * L * p.1 * (p.1 ^ 2 - 2 * y ^ 2) / (p.1 ^ 2 + y ^ 2) ^ 4) := by
    filter_upwards [Ioi_mem_nhds hv] with y hy
    have hRy : p.1 ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (by positivity)
    rw [partialZ_def, (hasDerivAt_aeXi_v L p.1 y hRy).deriv]
    field_simp [ne_of_gt hu, ne_of_gt hy, hRy]
  have hdu : HasDerivAt (fun x ↦ 4 * L * p.2 * (p.2 ^ 2 - 2 * x ^ 2) / (x ^ 2 + p.2 ^ 2) ^ 4)
      (48 * L * p.1 * p.2 * (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 5) p.1 := by
    have hnum : HasDerivAt (fun x ↦ 4 * L * p.2 * (p.2 ^ 2 - 2 * x ^ 2))
        (-(16 * L * p.1 * p.2)) p.1 := by
      have h1 := HasDerivAt.const_mul (4 * L * p.2)
        (HasDerivAt.const_sub (p.2 ^ 2) (HasDerivAt.const_mul 2 (hasDerivAt_pow 2 p.1)))
      convert h1 using 1; ring
    have hq := HasDerivAt.div hnum (hasDerivAt_sq_add_pow 4 (p.2 ^ 2) p.1) (pow_ne_zero 4 hR)
    convert hq using 1
    field_simp [hR]
    ring
  have hdv : HasDerivAt (fun y ↦ 4 * L * p.1 * (p.1 ^ 2 - 2 * y ^ 2) / (p.1 ^ 2 + y ^ 2) ^ 4)
      (-(48 * L * p.1 * p.2 * (p.1 ^ 2 - p.2 ^ 2)) / (p.1 ^ 2 + p.2 ^ 2) ^ 5) p.2 := by
    have hnum : HasDerivAt (fun y ↦ 4 * L * p.1 * (p.1 ^ 2 - 2 * y ^ 2))
        (-(16 * L * p.1 * p.2)) p.2 := by
      have h1 := HasDerivAt.const_mul (4 * L * p.1)
        (HasDerivAt.const_sub (p.1 ^ 2) (HasDerivAt.const_mul 2 (hasDerivAt_pow 2 p.2)))
      convert h1 using 1; ring
    have hq := HasDerivAt.div hnum (hasDerivAt_const_add_sq_pow 4 (p.1 ^ 2) p.2)
      (pow_ne_zero 4 hR)
    convert hq using 1
    field_simp [hR]
    ring
  rw [partialR_def, partialZ_def, hu_eq.deriv_eq, hv_eq.deriv_eq, hdu.deriv, hdv.deriv]
  ring

/-- `aePsi L` satisfies the linearised twist-potential equations for `ω = -Ξ / u²`. -/
theorem aePsi_twist (L : ℝ) {p : ℝ × ℝ} (hu : 0 < p.1) (hv : 0 < p.2) :
    partialR (aePsi L) p = -(p.1 ^ 3 / p.2) * partialZ (fun q ↦ -(aeXi L q / q.1 ^ 2)) p ∧
      partialZ (aePsi L) p = (p.1 ^ 3 / p.2) * partialR (fun q ↦ -(aeXi L q / q.1 ^ 2)) p := by
  have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hune : p.1 ≠ 0 := ne_of_gt hu
  have hvne : p.2 ≠ 0 := ne_of_gt hv
  have hψu : HasDerivAt (fun x ↦ aePsi L (x, p.2))
      (-(4 * L * p.1 ^ 3 * (2 * p.2 ^ 2 - p.1 ^ 2)) / (p.1 ^ 2 + p.2 ^ 2) ^ 4) p.1 := by
    have hnum : HasDerivAt (fun x ↦ 2 * L * x ^ 4) (8 * L * p.1 ^ 3) p.1 := by
      have h1 := HasDerivAt.const_mul (2 * L) (hasDerivAt_pow 4 p.1)
      convert h1 using 1; ring
    have hq := HasDerivAt.neg
      (HasDerivAt.div hnum (hasDerivAt_sq_add_pow 3 (p.2 ^ 2) p.1) (pow_ne_zero 3 hR))
    have hfn : (fun x ↦ aePsi L (x, p.2)) =
        -((fun x ↦ 2 * L * x ^ 4) / (fun x ↦ (x ^ 2 + p.2 ^ 2) ^ 3)) := by
      ext x; exact aePsi_def L (x, p.2)
    rw [hfn]
    convert hq using 1
    field_simp [hR]
    ring
  have hψv : HasDerivAt (fun y ↦ aePsi L (p.1, y))
      (12 * L * p.1 ^ 4 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 4) p.2 := by
    have hq := HasDerivAt.neg
      (HasDerivAt.div (hasDerivAt_const p.2 (2 * L * p.1 ^ 4))
        (hasDerivAt_const_add_sq_pow 3 (p.1 ^ 2) p.2) (pow_ne_zero 3 hR))
    have hfn : (fun y ↦ aePsi L (p.1, y)) =
        -((fun _ ↦ 2 * L * p.1 ^ 4) / (fun y ↦ (p.1 ^ 2 + y ^ 2) ^ 3)) := by
      ext y; exact aePsi_def L (p.1, y)
    rw [hfn]
    convert hq using 1
    field_simp [hR]
    ring
  have hω_eq_u : (fun x ↦ -(aeXi L (x, p.2) / (x, p.2).1 ^ 2)) =ᶠ[𝓝 p.1]
      (fun x ↦ -(2 * L * p.2 ^ 2 / (x ^ 2 + p.2 ^ 2) ^ 3)) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [aeXi_def]
    field_simp [ne_of_gt hx]
  have hω_eq_v : (fun y ↦ -(aeXi L (p.1, y) / (p.1, y).1 ^ 2)) =ᶠ[𝓝 p.2]
      (fun y ↦ -(2 * L * y ^ 2 / (p.1 ^ 2 + y ^ 2) ^ 3)) := by
    filter_upwards with y
    rw [aeXi_def]
    field_simp [hune]
  have hωu : HasDerivAt (fun x ↦ -(2 * L * p.2 ^ 2 / (x ^ 2 + p.2 ^ 2) ^ 3))
      (12 * L * p.1 * p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ^ 4) p.1 := by
    have hq := HasDerivAt.neg
      (HasDerivAt.div (hasDerivAt_const p.1 (2 * L * p.2 ^ 2))
        (hasDerivAt_sq_add_pow 3 (p.2 ^ 2) p.1) (pow_ne_zero 3 hR))
    have hfn : (fun x ↦ -(2 * L * p.2 ^ 2 / (x ^ 2 + p.2 ^ 2) ^ 3)) =
        -((fun _ ↦ 2 * L * p.2 ^ 2) / (fun x ↦ (x ^ 2 + p.2 ^ 2) ^ 3)) := rfl
    rw [hfn]
    convert hq using 1
    field_simp [hR]
    ring
  have hωv : HasDerivAt (fun y ↦ -(2 * L * y ^ 2 / (p.1 ^ 2 + y ^ 2) ^ 3))
      (4 * L * p.2 * (2 * p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 4) p.2 := by
    have hnum : HasDerivAt (fun y ↦ 2 * L * y ^ 2) (4 * L * p.2) p.2 := by
      have h1 := HasDerivAt.const_mul (2 * L) (hasDerivAt_pow 2 p.2)
      convert h1 using 1; ring
    have hq := HasDerivAt.neg
      (HasDerivAt.div hnum (hasDerivAt_const_add_sq_pow 3 (p.1 ^ 2) p.2) (pow_ne_zero 3 hR))
    have hfn : (fun y ↦ -(2 * L * y ^ 2 / (p.1 ^ 2 + y ^ 2) ^ 3)) =
        -((fun y ↦ 2 * L * y ^ 2) / (fun y ↦ (p.1 ^ 2 + y ^ 2) ^ 3)) := rfl
    rw [hfn]
    convert hq using 1
    field_simp [hR]
    ring
  constructor
  · rw [partialR_def, partialZ_def, hψu.deriv, hω_eq_v.deriv_eq, hωv.deriv]
    field_simp [hR, hvne]
  · rw [partialZ_def, partialR_def, hψv.deriv, hω_eq_u.deriv_eq, hωu.deriv]
    field_simp [hR, hvne]

/-- On the upper axis `v = 0` with `u² = 2z` (`z > 0`), the linearised metric component and
twist potential evaluate to `2z(1 + M/z)` and `-L/z`. -/
theorem ae_axis_eval (M L : ℝ) {u z : ℝ} (hz : 0 < z) (hu : u ^ 2 = 2 * z) :
    u ^ 2 * (1 + aePhi M (u, 0)) = 2 * z * (1 + M / z) ∧ aePsi L (u, 0) = -(L / z) := by
  have hzne : z ≠ 0 := ne_of_gt hz
  constructor
  · rw [aePhi_def, hu]
    field_simp [hzne]
    ring
  · rw [aePsi_def]
    have hu4 : u ^ 4 = (2 * z) ^ 2 := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (2 * z) ^ 2 := by rw [hu]
    have hu6 : (u ^ 2 + 0 ^ 2) ^ 3 = (2 * z) ^ 3 := by simp [hu]
    rw [hu4, hu6]
    field_simp [hzne]

/-- Entrywise AE/ALE asymptotic expansion of `P_+ = riemannianErnst (2z(1 + M/z)) (-L/z)`. -/
theorem ae_ale_riemannianErnst_asymptotics (M L : ℝ) :
    ((fun z : ℝ ↦ riemannianErnst (2 * z * (1 + M / z)) (-(L / z)) 0 0 -
        (2 * z)⁻¹ * (1 - M / z)) =O[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ))) ∧
      ((fun z : ℝ ↦ riemannianErnst (2 * z * (1 + M / z)) (-(L / z)) 0 1 -
        L / (2 * z ^ 2)) =O[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ))) ∧
      ((fun z : ℝ ↦ riemannianErnst (2 * z * (1 + M / z)) (-(L / z)) 1 1 -
        (-(2 * z * (1 + M / z)))) =O[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ))) := by
  have h1M_lim : Tendsto (fun z : ℝ ↦ 1 + M / z) atTop (nhds 1) := by
    have hM0 : Tendsto (fun z : ℝ ↦ M / z) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := M)).mul tendsto_inv_atTop_zero
    simpa using tendsto_const_nhds.add hM0
  have hinv_O1 : (fun z : ℝ ↦ (1 + M / z)⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_inv_one_of_tendsto_one h1M_lim
  have h1M_pos : ∀ᶠ z in atTop, 0 < 1 + M / z :=
    h1M_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hconst_inv (c : ℝ) :
      (fun z : ℝ ↦ c / (2 * z ^ 3 * (1 + M / z))) =O[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ)) := by
    have hbase : (fun z : ℝ ↦ (c / 2) * z ^ (-3 : ℤ)) =O[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ)) :=
      (Asymptotics.isBigO_refl _ _).const_mul_left _
    have hm := hinv_O1.mul hbase
    have hm' : (fun z : ℝ ↦ (1 + M / z)⁻¹ * ((c / 2) * z ^ (-3 : ℤ))) =O[atTop]
        (fun z : ℝ ↦ z ^ (-3 : ℤ)) := by
      simpa using hm
    refine hm'.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _
    simp [div_eq_mul_inv, _root_.zpow_neg]
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine (hconst_inv (M ^ 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ), h1M_pos] with z hz h1M
    have hzne : z ≠ 0 := ne_of_gt hz
    have h1Mne : 1 + M / z ≠ 0 := ne_of_gt h1M
    have hMz : z + M ≠ 0 := by
      have : z + M = z * (1 + M / z) := by field_simp [hzne]
      rw [this]
      exact mul_ne_zero hzne h1Mne
    simp only [riemannianErnst_apply_00]
    field_simp [hzne, h1Mne, hMz]
    ring
  · refine (hconst_inv (-(L * M))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ), h1M_pos] with z hz h1M
    have hzne : z ≠ 0 := ne_of_gt hz
    have h1Mne : 1 + M / z ≠ 0 := ne_of_gt h1M
    have hMz : z + M ≠ 0 := by
      have : z + M = z * (1 + M / z) := by field_simp [hzne]
      rw [this]
      exact mul_ne_zero hzne h1Mne
    simp only [riemannianErnst_apply_01]
    field_simp [hzne, h1Mne, hMz]
    ring
  · refine (hconst_inv (L ^ 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ), h1M_pos] with z hz h1M
    have hzne : z ≠ 0 := ne_of_gt hz
    have h1Mne : 1 + M / z ≠ 0 := ne_of_gt h1M
    simp only [riemannianErnst_apply_11]
    field_simp [hzne, h1Mne]
    ring

end

end

end Papers.arxiv_2411_02096
