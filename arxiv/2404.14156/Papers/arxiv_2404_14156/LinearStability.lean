module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. C. García-Naranjo, R. Ortega, A. J.
   Ureña, "Invariant measures as obstructions to attractors in dynamical systems and their role
   in nonholonomic mechanics", arXiv:2404.14156, https://arxiv.org/abs/2404.14156, DOI:
   https://doi.org/10.1134/s156035472456003x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14156.AttractorObstruction
public import Papers.arxiv_2404_14156.SuslovSystem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Constructions

/-!
# Linear Stability and Reversibility of the Generalized Suslov System

This module formalizes Section 3.3.1 (`\label{ss:stability}`, lines 630–761) of García-Naranjo,
Ortega, and Ureña (`arXiv:2404.14156`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2404_14156.linearizationOp`,
  `Papers.arxiv_2404_14156.fderiv_suslovField_eq_of_eq`: the linearized operator
  $G_{v_i}(\delta) = ((\mathbb{B}_a - \lambda_i I)\delta) \times v_i$ (`\eqref{eq:var}`) and the
  Fréchet derivative $DX(v_i) = \mathbb{K}_a^{-1} G_{v_i}$.
* `Papers.arxiv_2404_14156.tangentEllipsoidPlane`,
  `Papers.arxiv_2404_14156.tangent_plane_direct_sum`: the invariant tangent plane
  $W_i = T_{v_i}\mathcal{E}_\eta = (\mathbb{K}_a V_i)^\perp$ and splitting
  $\mathbb{R}^3 = V_i \oplus W_i$.
* `Papers.arxiv_2404_14156.suslovCharPoly`, `Papers.arxiv_2404_14156.lemma_AJ`:
  the characteristic polynomial $p(z) = \det(z\mathbb{K}_a - G_{v_i}) = \det(\mathbb{K}_a) z^3 +
  \alpha z^2 + \beta z$ and **Lemma `\ref{l:AJ}`** classifying the linear stability of $\pm v_i$.
* `Papers.arxiv_2404_14156.charPolyBeta_eqVec1_pos`,
  `Papers.arxiv_2404_14156.charPolyAlpha_eqVec1_eq_zero_iff`,
  `Papers.arxiv_2404_14156.charPolyBeta_eqVec2_neg`,
  `Papers.arxiv_2404_14156.charPolyBeta_eqVec3_pos`,
  `Papers.arxiv_2404_14156.charPolyAlpha_eqVec3_eq_zero_iff`: explicit formulas and signs of
  $\alpha$ and $\beta$ at $\pm v_1, \pm v_2, \pm v_3$.
* `Papers.arxiv_2404_14156.reversibilityInv1`,
  `Papers.arxiv_2404_14156.reversibilityInv2`,
  `Papers.arxiv_2404_14156.suslovFlow_reversibilityInv1`,
  `Papers.arxiv_2404_14156.suslovFlow_reversibilityInv2`,
  `Papers.arxiv_2404_14156.reversibility_periodic_orbit_of_inv1`,
  `Papers.arxiv_2404_14156.reversibility_periodic_orbit_of_inv2`,
  `Papers.arxiv_2404_14156.nonlinear_lyapunov_stable_v3_euler`: time-reversibility
  involutions $\Sigma^{(1)}, \Sigma^{(2)}$ ($a_1 = 0$ and $a_2 = 0$), reflection periodicity
  criteria, and nonlinear Lyapunov stability of $\pm v_3$ on energy ellipsoids in the Euler
  limit $a_1 = a_2 = 0$ from **Remark `\ref{rmk:centers}`**.
-/

public section

namespace Papers.arxiv_2404_14156

open Filter MeasureTheory Topology

private lemma crossProduct_zero (a b : Fin 3 → ℝ) :
    crossProduct a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
private lemma crossProduct_one (a b : Fin 3 → ℝ) :
    crossProduct a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
private lemma crossProduct_two (a b : Fin 3 → ℝ) :
    crossProduct a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

/-! ### Linearization at equilibria and invariant splitting $\mathbb{R}^3 = V_i \oplus W_i$ -/

/-- Linearized gyroscopic operator
$G_{v_i}(\delta) = ((\mathbb{B}_a - \lambda_i I)\delta) \times v_i$ from `\eqref{eq:var}`
(lines 633–640). -/
def linearizationOp (p : CarrierRotorBody) (lam : ℝ) (v δ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  crossProduct ((p.matrixBa - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec δ) v

theorem linearizationOp_def (p : CarrierRotorBody) (lam : ℝ) (v δ : Fin 3 → ℝ) :
    linearizationOp p lam v δ =
      crossProduct ((p.matrixBa - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec δ) v := by
  simp [linearizationOp]

/-- Matrix representation $G_{v_i} = (g_1 \mid g_2 \mid g_3)$ with columns
$g_j = (b_j - \lambda_i e_j) \times v_i$ (lines 687–693). -/
def linearizationMatrix (p : CarrierRotorBody) (lam : ℝ) (v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ linearizationOp p lam v (Pi.single j 1) i

theorem linearizationMatrix_mulVec (p : CarrierRotorBody) (lam : ℝ) (v δ : Fin 3 → ℝ) :
    (linearizationMatrix p lam v).mulVec δ = linearizationOp p lam v δ := by
  ext i
  fin_cases i
  · simp [linearizationMatrix, linearizationOp, Matrix.mulVec, dotProduct,
      CarrierRotorBody.matrixBa_def, crossProduct_zero, Fin.sum_univ_three]
    ring
  · simp [linearizationMatrix, linearizationOp, Matrix.mulVec, dotProduct,
      CarrierRotorBody.matrixBa_def, crossProduct_one, Fin.sum_univ_three]
    ring
  · simp [linearizationMatrix, linearizationOp, Matrix.mulVec, dotProduct,
      CarrierRotorBody.matrixBa_def, crossProduct_two, Fin.sum_univ_three]
    ring

private lemma quadratic_isLittleO (c : Fin 3 → Fin 3 → ℝ) :
    (fun δ : Fin 3 → ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3, c i j * δ i * δ j) =o[𝓝 0]
      (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |c i j|
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hδ_pos : 0 < ε / (C + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 3 → ℝ) hδ_pos] with δ hδ
  rw [mem_ball_zero_iff] at hδ
  have hterm : ∀ i j : Fin 3, |c i j * δ i * δ j| ≤ |c i j| * ‖δ‖ ^ 2 := fun i j ↦ by
    have hi : |δ i| ≤ ‖δ‖ := Real.norm_eq_abs (δ i) ▸ norm_le_pi_norm δ i
    have hj : |δ j| ≤ ‖δ‖ := Real.norm_eq_abs (δ j) ▸ norm_le_pi_norm δ j
    calc
      |c i j * δ i * δ j| = |c i j| * |δ i| * |δ j| := by simp [abs_mul]
      _ ≤ |c i j| * ‖δ‖ * ‖δ‖ := by gcongr
      _ = |c i j| * ‖δ‖ ^ 2 := by ring
  have hsum : ‖∑ i : Fin 3, ∑ j : Fin 3, c i j * δ i * δ j‖ ≤ C * ‖δ‖ ^ 2 := by
    rw [Real.norm_eq_abs]
    calc
      |∑ i : Fin 3, ∑ j : Fin 3, c i j * δ i * δ j|
        ≤ ∑ i : Fin 3, |∑ j : Fin 3, c i j * δ i * δ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |c i j * δ i * δ j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |c i j| * ‖δ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = C * ‖δ‖ ^ 2 := by
          simp only [C, Finset.sum_mul]
  calc
    ‖∑ i : Fin 3, ∑ j : Fin 3, c i j * δ i * δ j‖ ≤ C * ‖δ‖ ^ 2 := hsum
    _ ≤ (C + 1) * (ε / (C + 1) * ‖δ‖) := by
        have h1 : C * ‖δ‖ ≤ (C + 1) * (ε / (C + 1)) := by
          have heq : (C + 1) * (ε / (C + 1)) = ε := mul_div_cancel₀ ε (by positivity)
          rw [heq]
          nlinarith [hδ.le, norm_nonneg δ]
        nlinarith [norm_nonneg δ]
    _ = ε * ‖id δ‖ := by
        simp only [id_eq]
        field_simp [(by positivity : C + 1 ≠ 0)]

/-- At any equilibrium $v$ with $\mathbb{B}_a v = \lambda v$, the Fréchet derivative of
`suslovField p` is $DX(v)(\delta) = \mathbb{K}_a^{-1} G_v(\delta)$ (`\eqref{eq:var}`). -/
theorem fderiv_suslovField_eq_of_eq (p : CarrierRotorBody) {lam : ℝ} {v : Fin 3 → ℝ}
    (hv : p.matrixBa.mulVec v = lam • v) (δ : Fin 3 → ℝ) :
    fderiv ℝ (suslovField p) v δ = p.matrixKaInv.mulVec (linearizationOp p lam v δ) := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ((p.matrixKaInv * linearizationMatrix p lam v).mulVecLin).toContinuousLinearMap
  have hL_apply : ∀ u : Fin 3 → ℝ, L u = p.matrixKaInv.mulVec (linearizationOp p lam v u) :=
    fun u ↦ by
      simp [L, linearizationMatrix_mulVec]
  have hcross_eq : ∀ u : Fin 3 → ℝ,
      crossProduct (p.matrixBa.mulVec (v + u)) (v + u) -
        crossProduct (p.matrixBa.mulVec v) v - linearizationOp p lam v u =
        crossProduct (p.matrixBa.mulVec u) u := fun u ↦ by
    rw [Matrix.mulVec_add, hv]
    ext i
    fin_cases i <;>
      simp [linearizationOp, crossProduct_zero, crossProduct_one, crossProduct_two,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring
  have hrem : ∀ u : Fin 3 → ℝ,
      suslovField p (v + u) - suslovField p v - L u =
        p.matrixKaInv.mulVec (crossProduct (p.matrixBa.mulVec u) u) := fun u ↦ by
    rw [hL_apply]
    ext i
    simp only [suslovField_def, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h0 := congrFun (hcross_eq u) 0
    have h1 := congrFun (hcross_eq u) 1
    have h2 := congrFun (hcross_eq u) 2
    simp only [Pi.sub_apply] at h0 h1 h2
    linear_combination p.matrixKaInv i 0 * h0 + p.matrixKaInv i 1 * h1 + p.matrixKaInv i 2 * h2
  have hhf : HasFDerivAt (suslovField p) L v := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hpi : (fun u : Fin 3 → ℝ ↦ p.matrixKaInv.mulVec (crossProduct (p.matrixBa.mulVec u) u))
        =o[𝓝 0] (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) := by
      refine Asymptotics.isLittleO_pi.mpr fun i ↦ ?_
      let M := p.matrixKaInv
      let B := p.matrixBa
      let c : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun a b ↦
          M i 0 * (B 1 a * (if b = 2 then 1 else 0) - B 2 a * (if b = 1 then 1 else 0)) +
          M i 1 * (B 2 a * (if b = 0 then 1 else 0) - B 0 a * (if b = 2 then 1 else 0)) +
          M i 2 * (B 0 a * (if b = 1 then 1 else 0) - B 1 a * (if b = 0 then 1 else 0))
      have hq_quad : (fun u : Fin 3 → ℝ ↦
          p.matrixKaInv.mulVec (crossProduct (p.matrixBa.mulVec u) u) i) =
          fun u ↦ ∑ a : Fin 3, ∑ b : Fin 3, c a b * u a * u b := by
        ext u
        simp [M, B, c, Matrix.of_apply, Matrix.mulVec, dotProduct, crossProduct_zero,
          crossProduct_one, crossProduct_two, Fin.sum_univ_three]
        ring
      rw [hq_quad]
      exact quadratic_isLittleO c
    have hrem_fun : (fun u ↦ suslovField p (v + u) - suslovField p v - L u) =
        (fun u ↦ p.matrixKaInv.mulVec (crossProduct (p.matrixBa.mulVec u) u)) := funext hrem
    rw [hrem_fun]
    exact hpi
  rw [hhf.fderiv, hL_apply]

/-- Tangent plane $W_i = T_{v_i}\mathcal{E}_\eta = (\mathbb{K}_a V_i)^\perp$ to the constant-energy
ellipsoid at $v_i$ (line 646). -/
def tangentEllipsoidPlane (p : CarrierRotorBody) (v : Fin 3 → ℝ) :
    Submodule ℝ (Fin 3 → ℝ) where
  carrier := {δ | dotProduct (p.matrixKa.mulVec v) δ = 0}
  zero_mem' := by simp [dotProduct]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [dotProduct_add, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [dotProduct_smul, ha, smul_zero]

@[simp]
theorem mem_tangentEllipsoidPlane_iff (p : CarrierRotorBody) (v δ : Fin 3 → ℝ) :
    δ ∈ tangentEllipsoidPlane p v ↔ dotProduct (p.matrixKa.mulVec v) δ = 0 :=
  Iff.rfl

theorem linearizationOp_self (p : CarrierRotorBody) {lam : ℝ} {v : Fin 3 → ℝ}
    (hv : p.matrixBa.mulVec v = lam • v) :
    linearizationOp p lam v v = 0 := by
  have hsub : (p.matrixBa - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  simp [linearizationOp, hsub]

theorem matrixKaInv_linearizationOp_mem_tangent (p : CarrierRotorBody) (lam : ℝ)
    (v δ : Fin 3 → ℝ) :
    p.matrixKaInv.mulVec (linearizationOp p lam v δ) ∈ tangentEllipsoidPlane p v := by
  rw [mem_tangentEllipsoidPlane_iff]
  let w := p.matrixKaInv.mulVec (linearizationOp p lam v δ)
  have hsym : dotProduct (p.matrixKa.mulVec v) w = dotProduct v (p.matrixKa.mulVec w) := by
    simp [dotProduct, Matrix.mulVec, CarrierRotorBody.matrixKa_def, Fin.sum_univ_three]
    ring
  change dotProduct (p.matrixKa.mulVec v) w = 0
  rw [hsym]
  dsimp [w]
  rw [p.matrixKa_mulVec_matrixKaInv]
  simp [linearizationOp, dotProduct, crossProduct_zero, crossProduct_one, crossProduct_two,
    Fin.sum_univ_three]
  ring

/-- Direct sum decomposition $\mathbb{R}^3 = V_i \oplus W_i$ for any nonzero $v \in V_i$
(line 646). -/
theorem tangent_plane_direct_sum (p : CarrierRotorBody) {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    IsCompl (Submodule.span ℝ {v}) (tangentEllipsoidPlane p v) := by
  have hKv_pos : 0 < dotProduct (p.matrixKa.mulVec v) v := by
    have hge := p.dotProduct_matrixKa_ge v
    have hsum_pos : 0 < ∑ i : Fin 3, (v i) ^ 2 := by
      rw [Fin.sum_univ_three]
      have h0 : 0 ≤ (v 0) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ (v 1) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (v 2) ^ 2 := sq_nonneg _
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv
        ext i; fin_cases i <;> simp [hall.1, hall.2.1, hall.2.2]
      rcases hne with h | h | h
      · have := sq_pos_of_ne_zero h; linarith
      · have := sq_pos_of_ne_zero h; linarith
      · have := sq_pos_of_ne_zero h; linarith
    have hmul_pos : 0 < p.«λ₃» * ∑ i : Fin 3, (v i) ^ 2 := mul_pos p.«λ₃_pos» hsum_pos
    linarith
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxV, hxW⟩
    rw [Submodule.mem_span_singleton] at hxV
    rcases hxV with ⟨c, rfl⟩
    rw [mem_tangentEllipsoidPlane_iff, dotProduct_smul, smul_eq_mul] at hxW
    have hc : c = 0 := (mul_eq_zero.mp hxW).resolve_right hKv_pos.ne'
    simp [hc]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro δ
    let c : ℝ := dotProduct (p.matrixKa.mulVec v) δ / dotProduct (p.matrixKa.mulVec v) v
    have hsub : δ = c • v + (δ - c • v) := (add_sub_cancel _ _).symm
    rw [hsub]
    refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ?_
    rw [mem_tangentEllipsoidPlane_iff, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp [c, div_mul_cancel₀ _ hKv_pos.ne']

/-! ### Characteristic polynomial $p(z) = \det(z\mathbb{K}_a - G_{v_i})$ and Lemma `\ref{l:AJ}` -/

/-- Characteristic polynomial $p(z) = \det(z\mathbb{K}_a - G_{v_i})$ from **Lemma `\ref{l:AJ}`**
(line 664). -/
def suslovCharPoly (p : CarrierRotorBody) (lam : ℝ) (v : Fin 3 → ℝ) (z : ℝ) : ℝ :=
  (z • p.matrixKa - linearizationMatrix p lam v).det

/-- Coefficient $\alpha$ of $z^2$ in $p(z) = \det(\mathbb{K}_a) z^3 + \alpha z^2 + \beta z$. -/
def charPolyAlpha (p : CarrierRotorBody) (lam : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  let K := p.matrixKa;
  let G := linearizationMatrix p lam v;
  0 - ((K 0 0 * K 1 1 - K 0 1 * K 1 0) * G 2 2 +
    K 2 2 * (K 0 0 * G 1 1 + K 1 1 * G 0 0 - K 0 1 * G 1 0 - K 1 0 * G 0 1))

/-- Coefficient $\beta$ of $z$ in $p(z) = \det(\mathbb{K}_a) z^3 + \alpha z^2 + \beta z$. -/
def charPolyBeta (p : CarrierRotorBody) (lam : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  let K := p.matrixKa;
  let G := linearizationMatrix p lam v;
  K 2 2 * (G 0 0 * G 1 1 - G 0 1 * G 1 0) +
    K 0 0 * (G 1 1 * G 2 2 - G 1 2 * G 2 1) +
    K 1 1 * (G 0 0 * G 2 2 - G 0 2 * G 2 0) -
    K 0 1 * (G 1 0 * G 2 2 - G 1 2 * G 2 0) -
    K 1 0 * (G 0 1 * G 2 2 - G 0 2 * G 2 1)

theorem suslovCharPoly_eq (p : CarrierRotorBody) {lam : ℝ} {v : Fin 3 → ℝ}
    (hv : p.matrixBa.mulVec v = lam • v) (z : ℝ) :
    suslovCharPoly p lam v z =
      p.matrixKa.det * z ^ 3 + charPolyAlpha p lam v * z ^ 2 + charPolyBeta p lam v * z := by
  let G := linearizationMatrix p lam v
  have hGv : G.mulVec v = 0 := by
    rw [linearizationMatrix_mulVec, linearizationOp_self p hv]
  have hdetG : G.det = 0 := by
    by_cases hv0 : v = 0
    · have hG0 : G = 0 := by
        ext i j
        simp [G, linearizationMatrix, linearizationOp, hv0]
      simp [hG0]
    · by_contra hne
      have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hne
      have hinv : (G⁻¹ * G).mulVec v = G⁻¹.mulVec (G.mulVec v) :=
        (Matrix.mulVec_mulVec v G⁻¹ G).symm
      rw [Matrix.nonsing_inv_mul G hunit, Matrix.one_mulVec, hGv, Matrix.mulVec_zero] at hinv
      exact hv0 hinv
  have hdetK : p.matrixKa.det =
      p.matrixKa 2 2 * (p.matrixKa 0 0 * p.matrixKa 1 1 - p.matrixKa 0 1 * p.matrixKa 1 0) := by
    simp [CarrierRotorBody.matrixKa_def, Matrix.det_fin_three]; ring
  have hdetG_exp : G.det =
      G 0 0 * G 1 1 * G 2 2 + G 0 1 * G 1 2 * G 2 0 + G 0 2 * G 1 0 * G 2 1 -
        G 0 2 * G 1 1 * G 2 0 - G 0 1 * G 1 0 * G 2 2 - G 0 0 * G 1 2 * G 2 1 := by
    rw [Matrix.det_fin_three G]; ring
  have hK02 : p.matrixKa 0 2 = 0 := by simp [CarrierRotorBody.matrixKa_def]
  have hK12 : p.matrixKa 1 2 = 0 := by simp [CarrierRotorBody.matrixKa_def]
  have hK20 : p.matrixKa 2 0 = 0 := by simp [CarrierRotorBody.matrixKa_def]
  have hK21 : p.matrixKa 2 1 = 0 := by simp [CarrierRotorBody.matrixKa_def]
  have hexp : suslovCharPoly p lam v z =
      p.matrixKa.det * z ^ 3 + charPolyAlpha p lam v * z ^ 2 +
        charPolyBeta p lam v * z - G.det := by
    simp only [suslovCharPoly, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, hK02, hK12, hK20, hK21, charPolyAlpha, charPolyBeta, hdetK, hdetG_exp, G]
    ring
  rw [hexp, hdetG, sub_zero]

theorem charPolyAlpha_smul (p : CarrierRotorBody) (lam c : ℝ) (v : Fin 3 → ℝ) :
    charPolyAlpha p lam (c • v) = c * charPolyAlpha p lam v := by
  have hG : ∀ i j, linearizationMatrix p lam (c • v) i j = c * linearizationMatrix p lam v i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [linearizationMatrix, linearizationOp, CarrierRotorBody.matrixBa_def,
        crossProduct_zero, crossProduct_one, crossProduct_two]
  simp only [charPolyAlpha, hG]
  ring

theorem charPolyBeta_smul (p : CarrierRotorBody) (lam c : ℝ) (v : Fin 3 → ℝ) :
    charPolyBeta p lam (c • v) = c ^ 2 * charPolyBeta p lam v := by
  have hG : ∀ i j, linearizationMatrix p lam (c • v) i j = c * linearizationMatrix p lam v i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [linearizationMatrix, linearizationOp, CarrierRotorBody.matrixBa_def,
        crossProduct_zero, crossProduct_one, crossProduct_two]
  simp only [charPolyBeta, hG]
  ring

/-- **Lemma `\ref{l:AJ}`** (lines 661–683): on any basis $(w_1, w_2)$ of the invariant tangent plane
$W_i = T_{v_i}\mathcal{E}_\eta$, the restricted operator $(\mathbb{K}_a^{-1} G_{v_i})|_{W_i}$ has
trace $-\alpha / \det(\mathbb{K}_a)$ and determinant $\beta / \det(\mathbb{K}_a)$, yielding the
complete 2D linear stability classification of $\pm v_i$:
1. if $\beta < 0$, $\det M < 0$ and $\mathrm{tr}(M)^2 - 4\det M > 0$ (saddle at $\pm v_i$);
2. if $\beta > 0$, $\det M > 0$ and:
   (a) if $\alpha = 0$, $\mathrm{tr}(M) = 0$ and $\mathrm{tr}(M)^2 - 4\det M < 0$ (linear centers);
   (b) if $\alpha < 0$, $\mathrm{tr}(M) > 0$ at $v_i$ (source at $v_i$ and sink at $-v_i$);
   (c) if $\alpha > 0$, $\mathrm{tr}(M) < 0$ at $v_i$ (sink at $v_i$ and source at $-v_i$). -/
theorem lemma_AJ (p : CarrierRotorBody) {lam : ℝ} {v : Fin 3 → ℝ}
    (hv : p.matrixBa.mulVec v = lam • v) (hv0 : v ≠ 0)
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] tangentEllipsoidPlane p v) :
    let T_W : tangentEllipsoidPlane p v →ₗ[ℝ] tangentEllipsoidPlane p v :=
      { toFun := fun w ↦ ⟨p.matrixKaInv.mulVec (linearizationOp p lam v w.1),
          matrixKaInv_linearizationOp_mem_tangent p lam v w.1⟩
        map_add' := fun x y ↦ Subtype.ext (by
          simp [linearizationOp, Matrix.mulVec_add, map_add])
        map_smul' := fun c x ↦ Subtype.ext (by
          simp [linearizationOp, Matrix.mulVec_smul, map_smul]) }
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (e.symm.toLinearMap.comp (T_W.comp e.toLinearMap))
    Matrix.trace M = -charPolyAlpha p lam v / p.matrixKa.det ∧
    M.det = charPolyBeta p lam v / p.matrixKa.det ∧
    (charPolyBeta p lam v < 0 → M.det < 0 ∧ 0 < (Matrix.trace M) ^ 2 - 4 * M.det) ∧
    (0 < charPolyBeta p lam v →
      0 < M.det ∧
      (charPolyAlpha p lam v = 0 →
        Matrix.trace M = 0 ∧ (Matrix.trace M) ^ 2 - 4 * M.det < 0) ∧
      (charPolyAlpha p lam v < 0 →
        0 < Matrix.trace M ∧ 0 < charPolyAlpha p lam (-v)) ∧
      (0 < charPolyAlpha p lam v →
        Matrix.trace M < 0 ∧ charPolyAlpha p lam (-v) < 0)) := by
  intro T_W M
  let w₁ : Fin 3 → ℝ := (e (Pi.single 0 1)).1
  let w₂ : Fin 3 → ℝ := (e (Pi.single 1 1)).1
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ ![v, w₁, w₂] j i
  have hP_mulVec : ∀ y : Fin 3 → ℝ, P.mulVec y = y 0 • v + y 1 • w₁ + y 2 • w₂ := fun y ↦ by
    ext i
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hP_inj : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hP_mulVec] at hy
    have hcompl := tangent_plane_direct_sum p hv0
    have hw_mem : y 1 • w₁ + y 2 • w₂ ∈ tangentEllipsoidPlane p v :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (e (Pi.single 0 1)).2)
        (Submodule.smul_mem _ _ (e (Pi.single 1 1)).2)
    have hv_mem : y 0 • v ∈ Submodule.span ℝ {v} := Submodule.mem_span_singleton.mpr ⟨y 0, rfl⟩
    have hy' : y 0 • v + (y 1 • w₁ + y 2 • w₂) = 0 := by rwa [← add_assoc]
    have hv_eq : y 0 • v = -(y 1 • w₁ + y 2 • w₂) := eq_neg_of_add_eq_zero_left hy'
    have hbot : y 0 • v ∈ Submodule.span ℝ {v} ⊓ tangentEllipsoidPlane p v :=
      ⟨hv_mem, hv_eq ▸ Submodule.neg_mem _ hw_mem⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    have hy0 : y 0 = 0 := (smul_eq_zero.mp hbot).resolve_right hv0
    rw [hy0, zero_smul, zero_add] at hy
    have he_eq : e ![y 1, y 2] = 0 := by
      apply Subtype.ext
      have hvec : (![y 1, y 2] : Fin 2 → ℝ) = y 1 • Pi.single 0 1 + y 2 • Pi.single 1 1 := by
        ext j; fin_cases j <;> simp
      rw [hvec, map_add, map_smul, map_smul]
      exact hy
    have h12 : (![y 1, y 2] : Fin 2 → ℝ) = 0 := e.injective (by simpa using he_eq)
    ext j
    fin_cases j
    · exact hy0
    · exact congrFun h12 0
    · exact congrFun h12 1
  have hP_det : P.det ≠ 0 := by
    have hsurj : Function.Surjective P.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hP_inj
    choose q hq using fun j : Fin 3 ↦ hsurj (Pi.single j 1)
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ q j i
    have hPQ : P * Q = 1 := by
      ext i j
      have hj := congrFun (hq j) i
      simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Pi.single_apply] using hj
    have hdet_mul := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
    exact left_ne_zero_of_mul_eq_one hdet_mul
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
  let A : Matrix (Fin 3) (Fin 3) ℝ := p.matrixKaInv * linearizationMatrix p lam v
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, 0, 0;
       0, M 0 0, M 0 1;
       0, M 1 0, M 1 1]
  have hAB : A * P = P * B := by
    ext i j
    have hcol : (A * P).mulVec (Pi.single j 1) = (P * B).mulVec (Pi.single j 1) := by
      have hLHS : (A * P).mulVec (Pi.single j 1) = A.mulVec (P.mulVec (Pi.single j 1)) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      have hRHS : (P * B).mulVec (Pi.single j 1) = P.mulVec (B.mulVec (Pi.single j 1)) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      have hPj : P.mulVec (Pi.single j 1) = ![v, w₁, w₂] j := by
        rw [hP_mulVec]; fin_cases j <;> simp
      have hBj : B.mulVec (Pi.single j 1) =
          ![![0, 0, 0], ![0, M 0 0, M 1 0], ![0, M 0 1, M 1 1]] j := by
        ext k
        fin_cases j <;> fin_cases k <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hLHS, hRHS, hPj, hBj]
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      rcases hj_cases with rfl | rfl | rfl
      · simp only [A, Matrix.cons_val_zero, ← Matrix.mulVec_mulVec,
          linearizationMatrix_mulVec, linearizationOp_self p hv, Matrix.mulVec_zero, hP_mulVec,
          zero_smul]
        simp
      · have hTw₁ : T_W (e (Pi.single 0 1)) = e (M.mulVec (Pi.single 0 1)) := by
          apply e.symm.injective
          have hM := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
            (e.symm.toLinearMap.comp (T_W.comp e.toLinearMap)) (Pi.single 0 1)
          change M.mulVec (Pi.single 0 1) = e.symm (T_W (e (Pi.single 0 1))) at hM
          rw [← e.symm_apply_apply (M.mulVec (Pi.single 0 1))] at hM
          exact hM.symm
        have h1 : A.mulVec w₁ = M 0 0 • w₁ + M 1 0 • w₂ := by
          have hv1 := congrArg Subtype.val hTw₁
          have hvec : M.mulVec (Pi.single 0 1) = M 0 0 • Pi.single 0 1 + M 1 0 • Pi.single 1 1 := by
            ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct]
          rw [hvec, map_add, map_smul, map_smul] at hv1
          change p.matrixKaInv.mulVec (linearizationOp p lam v w₁) =
            M 0 0 • w₁ + M 1 0 • w₂ at hv1
          rw [← linearizationMatrix_mulVec, Matrix.mulVec_mulVec] at hv1
          exact hv1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [h1, hP_mulVec]; simp
      · have hTw₂ : T_W (e (Pi.single 1 1)) = e (M.mulVec (Pi.single 1 1)) := by
          apply e.symm.injective
          have hM := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
            (e.symm.toLinearMap.comp (T_W.comp e.toLinearMap)) (Pi.single 1 1)
          change M.mulVec (Pi.single 1 1) = e.symm (T_W (e (Pi.single 1 1))) at hM
          rw [← e.symm_apply_apply (M.mulVec (Pi.single 1 1))] at hM
          exact hM.symm
        have h2 : A.mulVec w₂ = M 0 1 • w₁ + M 1 1 • w₂ := by
          have hv2 := congrArg Subtype.val hTw₂
          have hvec : M.mulVec (Pi.single 1 1) = M 0 1 • Pi.single 0 1 + M 1 1 • Pi.single 1 1 := by
            ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct]
          rw [hvec, map_add, map_smul, map_smul] at hv2
          change p.matrixKaInv.mulVec (linearizationOp p lam v w₂) =
            M 0 1 • w₁ + M 1 1 • w₂ at hv2
          rw [← linearizationMatrix_mulVec, Matrix.mulVec_mulVec] at hv2
          exact hv2
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [h2, hP_mulVec]; simp
    have hcoli := congrFun hcol i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcoli
  have hinv_det : P⁻¹.det * P.det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul P hP_unit, Matrix.det_one]
  have hpoly_B : ∀ z : ℝ,
      suslovCharPoly p lam v z =
        p.matrixKa.det * (z * (z ^ 2 - Matrix.trace M * z + M.det)) := fun z ↦ by
    have hfac : z • p.matrixKa - linearizationMatrix p lam v = p.matrixKa * (z • 1 - A) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      simp [A, ← Matrix.mul_assoc, p.mul_matrixKaInv]
    have hconj : (z • 1 - A) * P = P * (z • 1 - B) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hAB]
    have hinv_conj : P⁻¹ * (z • 1 - A) * P = z • 1 - B := by
      calc
        P⁻¹ * (z • 1 - A) * P = P⁻¹ * ((z • 1 - A) * P) := Matrix.mul_assoc _ _ _
        _ = P⁻¹ * (P * (z • 1 - B)) := by rw [hconj]
        _ = (P⁻¹ * P) * (z • 1 - B) := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * (z • 1 - B) := by rw [Matrix.nonsing_inv_mul P hP_unit]
        _ = z • 1 - B := Matrix.one_mul _
    have hdet_conj : (z • 1 - A).det = (z • 1 - B).det := by
      have hd := congrArg Matrix.det hinv_conj
      rw [Matrix.det_mul, Matrix.det_mul] at hd
      linear_combination hd - (z • 1 - A).det * hinv_det
    have hdet_B : (z • 1 - B).det = z * (z ^ 2 - Matrix.trace M * z + M.det) := by
      simp [B, Matrix.det_fin_three, Matrix.det_fin_two, Matrix.trace]
      ring
    rw [suslovCharPoly, hfac, Matrix.det_mul, hdet_conj, hdet_B]
  have h1 := (suslovCharPoly_eq p hv 1).symm.trans (hpoly_B 1)
  have hm1 := (suslovCharPoly_eq p hv (-1)).symm.trans (hpoly_B (-1))
  have hK_pos := p.det_matrixKa_pos
  have htr_eq : Matrix.trace M = -charPolyAlpha p lam v / p.matrixKa.det := by
    rw [eq_div_iff hK_pos.ne']
    linarith
  have hdet_eq : M.det = charPolyBeta p lam v / p.matrixKa.det := by
    rw [eq_div_iff hK_pos.ne']
    linarith
  refine ⟨htr_eq, hdet_eq, ?_, ?_⟩
  · intro hβ
    have hdet_neg : M.det < 0 := by
      rw [hdet_eq]; exact div_neg_of_neg_of_pos hβ hK_pos
    refine ⟨hdet_neg, ?_⟩
    have hsq : 0 ≤ (Matrix.trace M) ^ 2 := sq_nonneg _
    linarith
  · intro hβ
    have hdet_pos : 0 < M.det := by
      rw [hdet_eq]; exact div_pos hβ hK_pos
    refine ⟨hdet_pos, ?_, ?_, ?_⟩
    · intro hα
      have htr0 : Matrix.trace M = 0 := by simp [htr_eq, hα]
      refine ⟨htr0, ?_⟩
      rw [htr0]; linarith
    · intro hα
      have htr_pos : 0 < Matrix.trace M := by
        rw [htr_eq]
        exact div_pos (neg_pos.mpr hα) hK_pos
      have hneg_v : -v = (-1 : ℝ) • v := by simp
      have hα_neg : 0 < charPolyAlpha p lam (-v) := by
        rw [hneg_v, charPolyAlpha_smul]; linarith
      exact ⟨htr_pos, hα_neg⟩
    · intro hα
      have htr_neg : Matrix.trace M < 0 := by
        rw [htr_eq]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hα) hK_pos
      have hneg_v : -v = (-1 : ℝ) • v := by simp
      have hα_neg : charPolyAlpha p lam (-v) < 0 := by
        rw [hneg_v, charPolyAlpha_smul]; linarith
      exact ⟨htr_neg, hα_neg⟩

/-! ### Explicit $\alpha, \beta$ formulas and stability at $\pm v_1, \pm v_2, \pm v_3$ -/

theorem charPolyBeta_eqVec1 (p : CarrierRotorBody) :
    charPolyBeta p p.«λ₁» (eqVec1 p) =
      (p.«λ₁» - p.«λ₂») * (p.«λ₁» - p.«λ₃») *
        ((p.a₁ ^ 2 * p.K₃ + p.«λ₁») * (p.«λ₁» - p.«λ₃») ^ 2 +
          p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃») := by
  simp [charPolyBeta, CarrierRotorBody.matrixKa_def, linearizationMatrix, linearizationOp,
    CarrierRotorBody.matrixBa_def, eqVec1_def, crossProduct_zero, crossProduct_one,
    crossProduct_two]
  ring

theorem charPolyAlpha_eqVec1 (p : CarrierRotorBody) :
    charPolyAlpha p p.«λ₁» (eqVec1 p) =
      -p.a₂ * p.K₃ * p.«λ₃» *
        (p.a₁ ^ 2 * p.K₃ * (p.«λ₁» - p.«λ₂») + p.«λ₁» * (p.«λ₁» - p.«λ₃»)) := by
  simp [charPolyAlpha, CarrierRotorBody.matrixKa_def, linearizationMatrix, linearizationOp,
    CarrierRotorBody.matrixBa_def, eqVec1_def, crossProduct_zero, crossProduct_one,
    crossProduct_two]
  ring

theorem charPolyBeta_eqVec1_pos (p : CarrierRotorBody) :
    0 < charPolyBeta p p.«λ₁» (eqVec1 p) := by
  rw [charPolyBeta_eqVec1]
  have h12 : 0 < p.«λ₁» - p.«λ₂» := sub_pos.mpr p.«λ₂_lt_λ₁»
  have h13 : 0 < p.«λ₁» - p.«λ₃» := sub_pos.mpr (p.«λ₃_lt_λ₂».trans p.«λ₂_lt_λ₁»)
  have h1 : 0 < p.a₁ ^ 2 * p.K₃ + p.«λ₁» := by
    have : 0 ≤ p.a₁ ^ 2 * p.K₃ := mul_nonneg (sq_nonneg _) p.hK₃.le
    linarith [p.«λ₁_pos»]
  have h2 : 0 ≤ p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃» :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) p.«λ₃_pos».le
  exact mul_pos (mul_pos h12 h13) (by nlinarith [sq_pos_of_pos h13])

theorem charPolyAlpha_eqVec1_eq_zero_iff (p : CarrierRotorBody) :
    charPolyAlpha p p.«λ₁» (eqVec1 p) = 0 ↔ p.a₂ = 0 := by
  rw [charPolyAlpha_eqVec1]
  have h12 : 0 < p.«λ₁» - p.«λ₂» := sub_pos.mpr p.«λ₂_lt_λ₁»
  have h13 : 0 < p.«λ₁» - p.«λ₃» := sub_pos.mpr (p.«λ₃_lt_λ₂».trans p.«λ₂_lt_λ₁»)
  have hpos : 0 < p.a₁ ^ 2 * p.K₃ * (p.«λ₁» - p.«λ₂») + p.«λ₁» * (p.«λ₁» - p.«λ₃») := by
    have : 0 ≤ p.a₁ ^ 2 * p.K₃ * (p.«λ₁» - p.«λ₂») :=
      mul_nonneg (mul_nonneg (sq_nonneg _) p.hK₃.le) h12.le
    have : 0 < p.«λ₁» * (p.«λ₁» - p.«λ₃») := mul_pos p.«λ₁_pos» h13
    linarith
  simp [p.hK₃.ne', p.«λ₃_pos».ne', hpos.ne']

theorem charPolyBeta_eqVec2 (p : CarrierRotorBody) :
    charPolyBeta p p.«λ₂» (eqVec2 p) =
      -(p.«λ₁» - p.«λ₂») * (p.«λ₂» - p.«λ₃») *
        (p.«λ₂» * (p.«λ₂» - p.«λ₃») ^ 2 +
          p.a₂ ^ 2 * p.K₃ * ((p.«λ₂» - p.«λ₃») ^ 2 + p.K₃ * p.«λ₃»)) := by
  simp [charPolyBeta, CarrierRotorBody.matrixKa_def, linearizationMatrix, linearizationOp,
    CarrierRotorBody.matrixBa_def, eqVec2_def, crossProduct_zero, crossProduct_one,
    crossProduct_two]
  ring

theorem charPolyBeta_eqVec2_neg (p : CarrierRotorBody) :
    charPolyBeta p p.«λ₂» (eqVec2 p) < 0 := by
  rw [charPolyBeta_eqVec2]
  have h12 : 0 < p.«λ₁» - p.«λ₂» := sub_pos.mpr p.«λ₂_lt_λ₁»
  have h23 : 0 < p.«λ₂» - p.«λ₃» := sub_pos.mpr p.«λ₃_lt_λ₂»
  have hpos : 0 < p.«λ₂» * (p.«λ₂» - p.«λ₃») ^ 2 +
      p.a₂ ^ 2 * p.K₃ * ((p.«λ₂» - p.«λ₃») ^ 2 + p.K₃ * p.«λ₃») := by
    have h1 : 0 < p.«λ₂» * (p.«λ₂» - p.«λ₃») ^ 2 := mul_pos p.«λ₂_pos» (sq_pos_of_pos h23)
    have h2 : 0 ≤ p.a₂ ^ 2 * p.K₃ * ((p.«λ₂» - p.«λ₃») ^ 2 + p.K₃ * p.«λ₃») :=
      mul_nonneg (mul_nonneg (sq_nonneg _) p.hK₃.le)
        (add_nonneg (sq_nonneg _) (mul_nonneg p.hK₃.le p.«λ₃_pos».le))
    linarith
  have hprod : 0 < (p.«λ₁» - p.«λ₂») * (p.«λ₂» - p.«λ₃») *
      (p.«λ₂» * (p.«λ₂» - p.«λ₃») ^ 2 +
        p.a₂ ^ 2 * p.K₃ * ((p.«λ₂» - p.«λ₃») ^ 2 + p.K₃ * p.«λ₃»)) :=
    mul_pos (mul_pos h12 h23) hpos
  linarith

theorem charPolyBeta_eqVec3 (p : CarrierRotorBody) :
    charPolyBeta p p.«λ₃» (eqVec3 p) =
      (p.«λ₁» - p.«λ₃») * (p.«λ₂» - p.«λ₃») * p.«λ₃» := by
  simp [charPolyBeta, CarrierRotorBody.matrixKa_def, linearizationMatrix, linearizationOp,
    CarrierRotorBody.matrixBa_def, eqVec3_def, crossProduct_zero, crossProduct_one,
    crossProduct_two]
  ring

theorem charPolyAlpha_eqVec3 (p : CarrierRotorBody) :
    charPolyAlpha p p.«λ₃» (eqVec3 p) =
      -p.a₁ * p.a₂ * p.K₃ * (p.«λ₁» - p.«λ₂») * p.«λ₃» := by
  simp [charPolyAlpha, CarrierRotorBody.matrixKa_def, linearizationMatrix, linearizationOp,
    CarrierRotorBody.matrixBa_def, eqVec3_def, crossProduct_zero, crossProduct_one,
    crossProduct_two]
  ring

theorem charPolyBeta_eqVec3_pos (p : CarrierRotorBody) :
    0 < charPolyBeta p p.«λ₃» (eqVec3 p) := by
  rw [charPolyBeta_eqVec3]
  have h13 : 0 < p.«λ₁» - p.«λ₃» := sub_pos.mpr (p.«λ₃_lt_λ₂».trans p.«λ₂_lt_λ₁»)
  have h23 : 0 < p.«λ₂» - p.«λ₃» := sub_pos.mpr p.«λ₃_lt_λ₂»
  exact mul_pos (mul_pos h13 h23) p.«λ₃_pos»

theorem charPolyAlpha_eqVec3_eq_zero_iff (p : CarrierRotorBody) :
    charPolyAlpha p p.«λ₃» (eqVec3 p) = 0 ↔ p.a₁ = 0 ∨ p.a₂ = 0 := by
  rw [charPolyAlpha_eqVec3]
  have h12 : 0 < p.«λ₁» - p.«λ₂» := sub_pos.mpr p.«λ₂_lt_λ₁»
  simp [p.hK₃.ne', h12.ne', p.«λ₃_pos».ne']

/-! ### Reversibility involutions $\Sigma^{(1)}, \Sigma^{(2)}$ (Remark `\ref{rmk:centers}`) -/

/-- Reflection involution
$\Sigma^{(1)}(\Omega_1, \Omega_2, \Omega_3) = (-\Omega_1, \Omega_2, \Omega_3)$ (line 757). -/
def reversibilityInv1 (Ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-Ω 0, Ω 1, Ω 2]

/-- Reflection involution
$\Sigma^{(2)}(\Omega_1, \Omega_2, \Omega_3) = (\Omega_1, -\Omega_2, \Omega_3)$ (line 747). -/
def reversibilityInv2 (Ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Ω 0, -Ω 1, Ω 2]

@[simp]
theorem reversibilityInv1_involutive (Ω : Fin 3 → ℝ) :
    reversibilityInv1 (reversibilityInv1 Ω) = Ω := by
  ext i; fin_cases i <;> simp [reversibilityInv1]

@[simp]
theorem reversibilityInv2_involutive (Ω : Fin 3 → ℝ) :
    reversibilityInv2 (reversibilityInv2 Ω) = Ω := by
  ext i; fin_cases i <;> simp [reversibilityInv2]

theorem suslovField_reversibilityInv1 (p : CarrierRotorBody) (ha₁ : p.a₁ = 0)
    (Ω : Fin 3 → ℝ) :
    suslovField p (reversibilityInv1 Ω) = -reversibilityInv1 (suslovField p Ω) := by
  ext i
  fin_cases i
  · simp [reversibilityInv1, suslovField_apply_zero, ha₁]
  · simp [reversibilityInv1, suslovField_apply_one, ha₁]
    ring
  · simp [reversibilityInv1, suslovField_apply_two]
    ring

theorem suslovField_reversibilityInv2 (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    (Ω : Fin 3 → ℝ) :
    suslovField p (reversibilityInv2 Ω) = -reversibilityInv2 (suslovField p Ω) := by
  ext i
  fin_cases i
  · simp [reversibilityInv2, suslovField_apply_zero, ha₂]
    ring
  · simp [reversibilityInv2, suslovField_apply_one, ha₂]
  · simp [reversibilityInv2, suslovField_apply_two]
    ring

/-- Flow reversibility $\phi_t(\Sigma^{(1)}\Omega) = \Sigma^{(1)}\phi_{-t}(\Omega)$ when $a_1 = 0$
(**Remark `\ref{rmk:centers}`**, lines 754–758). -/
theorem suslovFlow_reversibilityInv1 (p : CarrierRotorBody) (ha₁ : p.a₁ = 0)
    (t : ℝ) (Ω : Fin 3 → ℝ) :
    suslovFlow p t (reversibilityInv1 Ω) = reversibilityInv1 (suslovFlow p (-t) Ω) := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (LinearMap.pi
      ![-LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0,
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1,
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2]).toContinuousLinearMap
  have hL : ∀ u : Fin 3 → ℝ, L u = reversibilityInv1 u := fun u ↦ by
    ext i; fin_cases i <;> simp [L, reversibilityInv1]
  have hγ : ∀ s, HasDerivAt (fun r ↦ reversibilityInv1 (suslovFlow p (-r) Ω))
      (suslovField p (reversibilityInv1 (suslovFlow p (-s) Ω))) s := fun s ↦ by
    have hd := L.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_suslovFlow p Ω (-s)).scomp s (hasDerivAt_id s).neg)
    have hd' : HasDerivAt (fun r ↦ reversibilityInv1 (suslovFlow p (-r) Ω))
        (reversibilityInv1 (-suslovField p (suslovFlow p (-s) Ω))) s := by
      convert hd using 1
      · ext r; simp [hL]
      · rw [hL]; simp
    refine hd'.congr_deriv ?_
    rw [suslovField_reversibilityInv1 p ha₁]
    ext i; fin_cases i <;> simp [reversibilityInv1]
  simpa using (congrFun (eq_suslovFlow p hγ) t).symm

/-- Flow reversibility $\phi_t(\Sigma^{(2)}\Omega) = \Sigma^{(2)}\phi_{-t}(\Omega)$ when $a_2 = 0$
(**Remark `\ref{rmk:centers}`**, lines 744–750). -/
theorem suslovFlow_reversibilityInv2 (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    (t : ℝ) (Ω : Fin 3 → ℝ) :
    suslovFlow p t (reversibilityInv2 Ω) = reversibilityInv2 (suslovFlow p (-t) Ω) := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (LinearMap.pi
      ![LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0,
        -LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1,
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2]).toContinuousLinearMap
  have hL : ∀ u : Fin 3 → ℝ, L u = reversibilityInv2 u := fun u ↦ by
    ext i; fin_cases i <;> simp [L, reversibilityInv2]
  have hγ : ∀ s, HasDerivAt (fun r ↦ reversibilityInv2 (suslovFlow p (-r) Ω))
      (suslovField p (reversibilityInv2 (suslovFlow p (-s) Ω))) s := fun s ↦ by
    have hd := L.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_suslovFlow p Ω (-s)).scomp s (hasDerivAt_id s).neg)
    have hd' : HasDerivAt (fun r ↦ reversibilityInv2 (suslovFlow p (-r) Ω))
        (reversibilityInv2 (-suslovField p (suslovFlow p (-s) Ω))) s := by
      convert hd using 1
      · ext r; simp [hL]
      · rw [hL]; simp
    refine hd'.congr_deriv ?_
    rw [suslovField_reversibilityInv2 p ha₂]
    ext i; fin_cases i <;> simp [reversibilityInv2]
  simpa using (congrFun (eq_suslovFlow p hγ) t).symm

/-- Poincaré reversibility reflection and closed periodic orbit criterion for $\Sigma^{(1)}$
when $a_1 = 0$: any trajectory starting on the fixed-point plane $\{\Omega_1 = 0\}$ of
$\Sigma^{(1)}$ that returns to $\{\Omega_1 = 0\}$ at time $T$ satisfies
$\phi_{T + s}(\Omega_0) = \Sigma^{(1)}(\phi_{T - s}(\Omega_0))$ and is $2T$-periodic
(**Remark `\ref{rmk:centers}`**, lines 750–758). -/
theorem reversibility_periodic_orbit_of_inv1 (p : CarrierRotorBody) (ha₁ : p.a₁ = 0)
    {Ω₀ : Fin 3 → ℝ} (hΩ₀ : Ω₀ 0 = 0) {T : ℝ} (hT : suslovFlow p T Ω₀ 0 = 0) :
    (∀ s : ℝ, suslovFlow p (T + s) Ω₀ = reversibilityInv1 (suslovFlow p (T - s) Ω₀)) ∧
    suslovFlow p (2 * T) Ω₀ = Ω₀ := by
  have hfix0 : reversibilityInv1 Ω₀ = Ω₀ := by
    ext i; fin_cases i <;> simp [reversibilityInv1, hΩ₀]
  have hfixT : reversibilityInv1 (suslovFlow p T Ω₀) = suslovFlow p T Ω₀ := by
    ext i; fin_cases i <;> simp [reversibilityInv1, hT]
  have hrefl : ∀ s : ℝ, suslovFlow p (T + s) Ω₀ = reversibilityInv1 (suslovFlow p (T - s) Ω₀) := by
    intro s
    calc
      suslovFlow p (T + s) Ω₀ = suslovFlow p s (suslovFlow p T Ω₀) := suslovFlow_add p T s Ω₀
      _ = suslovFlow p s (reversibilityInv1 (suslovFlow p T Ω₀)) := by rw [hfixT]
      _ = reversibilityInv1 (suslovFlow p (-s) (suslovFlow p T Ω₀)) :=
        suslovFlow_reversibilityInv1 p ha₁ s (suslovFlow p T Ω₀)
      _ = reversibilityInv1 (suslovFlow p (T - s) Ω₀) := by
        rw [← suslovFlow_add, sub_eq_add_neg]
  refine ⟨hrefl, ?_⟩
  have h2T := hrefl T
  rw [show T + T = 2 * T by ring, sub_self, suslovFlow_zero, hfix0] at h2T
  exact h2T

/-- Poincaré reversibility reflection and closed periodic orbit criterion for $\Sigma^{(2)}$
when $a_2 = 0$: any trajectory starting on the fixed-point plane $\{\Omega_2 = 0\}$ of
$\Sigma^{(2)}$ that returns to $\{\Omega_2 = 0\}$ at time $T$ satisfies
$\phi_{T + s}(\Omega_0) = \Sigma^{(2)}(\phi_{T - s}(\Omega_0))$ and is $2T$-periodic
(**Remark `\ref{rmk:centers}`**, lines 744–750). -/
theorem reversibility_periodic_orbit_of_inv2 (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    {Ω₀ : Fin 3 → ℝ} (hΩ₀ : Ω₀ 1 = 0) {T : ℝ} (hT : suslovFlow p T Ω₀ 1 = 0) :
    (∀ s : ℝ, suslovFlow p (T + s) Ω₀ = reversibilityInv2 (suslovFlow p (T - s) Ω₀)) ∧
    suslovFlow p (2 * T) Ω₀ = Ω₀ := by
  have hfix0 : reversibilityInv2 Ω₀ = Ω₀ := by
    ext i; fin_cases i <;> simp [reversibilityInv2, hΩ₀]
  have hfixT : reversibilityInv2 (suslovFlow p T Ω₀) = suslovFlow p T Ω₀ := by
    ext i; fin_cases i <;> simp [reversibilityInv2, hT]
  have hrefl : ∀ s : ℝ, suslovFlow p (T + s) Ω₀ = reversibilityInv2 (suslovFlow p (T - s) Ω₀) := by
    intro s
    calc
      suslovFlow p (T + s) Ω₀ = suslovFlow p s (suslovFlow p T Ω₀) := suslovFlow_add p T s Ω₀
      _ = suslovFlow p s (reversibilityInv2 (suslovFlow p T Ω₀)) := by rw [hfixT]
      _ = reversibilityInv2 (suslovFlow p (-s) (suslovFlow p T Ω₀)) :=
        suslovFlow_reversibilityInv2 p ha₂ s (suslovFlow p T Ω₀)
      _ = reversibilityInv2 (suslovFlow p (T - s) Ω₀) := by
        rw [← suslovFlow_add, sub_eq_add_neg]
  refine ⟨hrefl, ?_⟩
  have h2T := hrefl T
  rw [show T + T = 2 * T by ring, sub_self, suslovFlow_zero, hfix0] at h2T
  exact h2T

/-- Second quadratic conserved integral $\lambda_2(\lambda_1 - \lambda_2)\Omega_2^2 +
\lambda_3(\lambda_1 - \lambda_3)\Omega_3^2$ along the Suslov flow in the Euler limit
$a_1 = a_2 = 0$ (**Remark `\ref{rmk:centers}`**). -/
noncomputable def suslovSecondIntegralEuler (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) : ℝ :=
  p.«λ₂» * (p.«λ₁» - p.«λ₂») * (Ω 1) ^ 2 + p.«λ₃» * (p.«λ₁» - p.«λ₃») * (Ω 2) ^ 2

theorem suslovSecondIntegralEuler_suslovFlow (p : CarrierRotorBody) (ha₁ : p.a₁ = 0)
    (ha₂ : p.a₂ = 0) (t : ℝ) (Ω : Fin 3 → ℝ) :
    suslovSecondIntegralEuler p (suslovFlow p t Ω) = suslovSecondIntegralEuler p Ω := by
  let γ := fun s ↦ suslovFlow p s Ω
  have hderiv : ∀ s, HasDerivAt (fun r ↦ suslovSecondIntegralEuler p (γ r)) 0 s := fun s ↦ by
    have hγi := fun i : Fin 3 ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_suslovFlow p Ω s)
    have h1 := ((hγi 1).pow 2).const_mul (p.«λ₂» * (p.«λ₁» - p.«λ₂»))
    have h2 := ((hγi 2).pow 2).const_mul (p.«λ₃» * (p.«λ₁» - p.«λ₃»))
    refine (h1.add h2).congr_deriv ?_
    have hden0 : p.«λ₁» * p.«λ₂» + p.K₃ * (0 ^ 2 * p.«λ₂» + 0 ^ 2 * p.«λ₁») =
        p.«λ₂» * p.«λ₁» := by ring
    have hden' : p.«λ₂» * p.«λ₁» ≠ 0 := mul_ne_zero p.«λ₂_pos».ne' p.«λ₁_pos».ne'
    simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, suslovField_apply_one,
      suslovField_apply_two, ha₁, ha₂, hden0, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    apply mul_right_cancel₀ hden'
    simp only [zero_mul, add_mul, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hden']
    field_simp [p.«λ₃_pos».ne']
    ring
  simpa [γ, suslovFlow_zero] using
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0

private lemma quad_ellipse_bound {A B x₀ y₀ x₁ y₁ d η₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) (hη₁ : 0 < η₁)
    (hinv : A * x₁ + B * y₁ = A * x₀ + B * y₀)
    (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (h01 : x₀ + y₀ < 2 * d ^ 2)
    (hd_le : d ≤ Real.sqrt (min A B / (2 * max A B)) * η₁) :
    x₁ + y₁ < η₁ ^ 2 := by
  let m := min A B
  let M := max A B
  have hm_pos : 0 < m := lt_min hA hB
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos min_le_max
  have hlow : m * (x₁ + y₁) ≤ A * x₁ + B * y₁ := by
    have ha : m * x₁ ≤ A * x₁ := mul_le_mul_of_nonneg_right (min_le_left A B) hx₁
    have hb : m * y₁ ≤ B * y₁ := mul_le_mul_of_nonneg_right (min_le_right A B) hy₁
    calc
      m * (x₁ + y₁) = m * x₁ + m * y₁ := mul_add m x₁ y₁
      _ ≤ A * x₁ + B * y₁ := add_le_add ha hb
  have hhigh : A * x₀ + B * y₀ ≤ M * (x₀ + y₀) := by
    have ha : A * x₀ ≤ M * x₀ := mul_le_mul_of_nonneg_right (le_max_left A B) hx₀
    have hb : B * y₀ ≤ M * y₀ := mul_le_mul_of_nonneg_right (le_max_right A B) hy₀
    calc
      A * x₀ + B * y₀ ≤ M * x₀ + M * y₀ := add_le_add ha hb
      _ = M * (x₀ + y₀) := (mul_add M x₀ y₀).symm
  have hs_le : x₁ + y₁ ≤ (M / m) * (x₀ + y₀) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    calc
      (x₁ + y₁) * m = m * (x₁ + y₁) := mul_comm _ _
      _ ≤ A * x₁ + B * y₁ := hlow
      _ = A * x₀ + B * y₀ := hinv
      _ ≤ M * (x₀ + y₀) := hhigh
  have hd_sq : d ^ 2 ≤ (m / (2 * M)) * η₁ ^ 2 := by
    have hsqrt_pos : 0 < Real.sqrt (m / (2 * M)) * η₁ :=
      mul_pos (Real.sqrt_pos.mpr (div_pos hm_pos (by positivity))) hη₁
    calc
      d ^ 2 ≤ (Real.sqrt (m / (2 * M)) * η₁) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hd, abs_of_pos hsqrt_pos]; exact hd_le)
      _ = (m / (2 * M)) * η₁ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hm_pos.le (by positivity))]
  calc
    x₁ + y₁ ≤ (M / m) * (x₀ + y₀) := hs_le
    _ < (M / m) * (2 * d ^ 2) := mul_lt_mul_of_pos_left h01 (div_pos hM_pos hm_pos)
    _ ≤ (M / m) * (2 * ((m / (2 * M)) * η₁ ^ 2)) := by gcongr
    _ = ((M / m) * (m / (2 * M)) * 2) * η₁ ^ 2 := by ring
    _ = η₁ ^ 2 := by
      rw [div_mul_div_cancel₀ hm_pos.ne']
      field_simp [hM_pos.ne']

/-- Nonlinear Lyapunov stability of the centers $\pm v_3$ on every positive-energy ellipsoid
$\mathcal{E}_\eta$ in the Euler limit $a_1 = a_2 = 0$ (**Remark `\ref{rmk:centers}`**,
lines 730–761). -/
theorem nonlinear_lyapunov_stable_v3_euler (p : CarrierRotorBody) (ha₁ : p.a₁ = 0)
    (ha₂ : p.a₂ = 0) {η : ℝ} (hη : 0 < η) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    let v₃ := (sgn * Real.sqrt (η / suslovEnergy p (eqVec3 p))) • eqVec3 p
    v₃ ∈ energyEllipsoid p η ∧
    ∀ ε > 0, ∃ δ > 0, ∀ Ω ∈ energyEllipsoid p η,
      ‖Ω - v₃‖ < δ → ∀ t : ℝ, ‖suslovFlow p t Ω - v₃‖ < ε := by
  intro v₃
  have hE3 : suslovEnergy p (eqVec3 p) = (1 / 2) * p.«λ₃» := by
    simp [suslovEnergy_def, p.dotProduct_matrixKa_eq, eqVec3_def]
  have hE3_pos : 0 < suslovEnergy p (eqVec3 p) := by rw [hE3]; linarith only [p.«λ₃_pos»]
  have hv₃_mem : v₃ ∈ energyEllipsoid p η := by
    rw [mem_energyEllipsoid_iff]
    simp only [v₃, suslovEnergy_smul, mul_pow, hsgn, one_mul,
      Real.sq_sqrt (div_nonneg hη.le hE3_pos.le), div_mul_cancel₀ _ hE3_pos.ne']
  refine ⟨hv₃_mem, fun ε hε ↦ ?_⟩
  let r : ℝ := Real.sqrt (η / suslovEnergy p (eqVec3 p))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hη hE3_pos)
  have hr_sq : p.«λ₃» * r ^ 2 = 2 * η := by
    dsimp [r]
    rw [Real.sq_sqrt (div_nonneg hη.le hE3_pos.le), hE3]
    field_simp [p.«λ₃_pos».ne']
  let A : ℝ := p.«λ₁» * (p.«λ₁» - p.«λ₃»)
  let B : ℝ := p.«λ₂» * (p.«λ₂» - p.«λ₃»)
  have h13 : 0 < p.«λ₁» - p.«λ₃» := sub_pos.mpr (p.«λ₃_lt_λ₂».trans p.«λ₂_lt_λ₁»)
  have h23 : 0 < p.«λ₂» - p.«λ₃» := sub_pos.mpr p.«λ₃_lt_λ₂»
  have hK2_pos : 0 < p.«λ₂» + p.a₂ ^ 2 * p.K₃ :=
    add_pos_of_pos_of_nonneg p.«λ₂_pos» (mul_nonneg (sq_nonneg _) p.hK₃.le)
  have hA_pos : 0 < A := mul_pos p.«λ₁_pos» h13
  have hB_pos : 0 < B := mul_pos p.«λ₂_pos» h23
  have hquad_inv : ∀ t Ω,
      A * (suslovFlow p t Ω 0) ^ 2 + B * (suslovFlow p t Ω 1) ^ 2 =
        A * (Ω 0) ^ 2 + B * (Ω 1) ^ 2 := by
    intro t Ω
    have hE_t : 2 * suslovEnergy p (suslovFlow p t Ω) = 2 * suslovEnergy p Ω := by
      rw [suslovEnergy_suslovFlow]
    have hF_t := suslovSecondIntegralEuler_suslovFlow p ha₁ ha₂ t Ω
    simp only [suslovEnergy_def, p.dotProduct_matrixKa_eq, ha₁, ha₂,
      suslovSecondIntegralEuler] at hE_t hF_t
    dsimp [A, B]
    linear_combination (p.«λ₁» - p.«λ₃») * hE_t - hF_t
  let C : ℝ := p.«λ₁» + (p.«λ₂» + p.a₂ ^ 2 * p.K₃) + 1
  have hC_pos : 0 < C := by
    dsimp [C]; linarith only [p.«λ₁_pos», hK2_pos]
  let η₁ : ℝ := min 1 (min (p.«λ₃» * r ^ 2 / C) (min (ε / 2) (p.«λ₃» * r * (ε / 2) / C)))
  have hη₁_pos : 0 < η₁ :=
    lt_min zero_lt_one (lt_min (div_pos (mul_pos p.«λ₃_pos» (sq_pos_of_pos hr_pos)) hC_pos)
      (lt_min (half_pos hε)
        (div_pos (mul_pos (mul_pos p.«λ₃_pos» hr_pos) (half_pos hε)) hC_pos)))
  let d₀ : ℝ := min (ε / 2) (min (r / 2) (Real.sqrt (min A B / (2 * max A B)) * η₁))
  have hd₀_pos : 0 < d₀ :=
    lt_min (half_pos hε) (lt_min (half_pos hr_pos)
      (mul_pos (Real.sqrt_pos.mpr (div_pos (lt_min hA_pos hB_pos) (by positivity))) hη₁_pos))
  refine ⟨d₀, hd₀_pos, fun Ω hΩ hdist t ↦ ?_⟩
  let Ωt := suslovFlow p t Ω
  have hEΩ : suslovEnergy p Ω = η := (mem_energyEllipsoid_iff p η Ω).mp hΩ
  have hΩt_E : p.«λ₁» * (Ωt 0) ^ 2 + (p.«λ₂» + p.a₂ ^ 2 * p.K₃) * (Ωt 1) ^ 2 +
      p.«λ₃» * (Ωt 2) ^ 2 = 2 * η := by
    have hE : 2 * suslovEnergy p Ωt = 2 * η := by
      dsimp [Ωt]; rw [suslovEnergy_suslovFlow]; linarith only [hEΩ]
    simp only [suslovEnergy_def, p.dotProduct_matrixKa_eq, ha₁] at hE
    linarith only [hE]
  have hv₃0 : v₃ 0 = 0 := by simp [v₃, eqVec3_def]
  have hv₃1 : v₃ 1 = 0 := by simp [v₃, eqVec3_def]
  have hv₃2 : v₃ 2 = sgn * r := by simp [v₃, eqVec3_def, r]
  have h0_lt : |Ω 0| < d₀ := by
    have := norm_le_pi_norm (Ω - v₃) 0
    simp only [Pi.sub_apply, hv₃0, sub_zero, Real.norm_eq_abs] at this
    exact this.trans_lt hdist
  have h1_lt : |Ω 1| < d₀ := by
    have := norm_le_pi_norm (Ω - v₃) 1
    simp only [Pi.sub_apply, hv₃1, sub_zero, Real.norm_eq_abs] at this
    exact this.trans_lt hdist
  have h2_lt : |Ω 2 - sgn * r| < d₀ := by
    have := norm_le_pi_norm (Ω - v₃) 2
    simp only [Pi.sub_apply, hv₃2, Real.norm_eq_abs] at this
    exact this.trans_lt hdist
  have h01_sq : (Ω 0) ^ 2 + (Ω 1) ^ 2 < 2 * d₀ ^ 2 := by
    have h0sq : (Ω 0) ^ 2 < d₀ ^ 2 := by nlinarith only [abs_lt.mp h0_lt, abs_nonneg (Ω 0)]
    have h1sq : (Ω 1) ^ 2 < d₀ ^ 2 := by nlinarith only [abs_lt.mp h1_lt, abs_nonneg (Ω 1)]
    linarith only [h0sq, h1sq]
  have hd₀_sq : d₀ ≤ Real.sqrt (min A B / (2 * max A B)) * η₁ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hxy_s_bound : ∀ s, (suslovFlow p s Ω 0) ^ 2 + (suslovFlow p s Ω 1) ^ 2 < η₁ ^ 2 := fun s ↦
    quad_ellipse_bound hA_pos hB_pos hd₀_pos hη₁_pos (hquad_inv s Ω)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) h01_sq hd₀_sq
  have hxy_bound : (Ωt 0) ^ 2 + (Ωt 1) ^ 2 < η₁ ^ 2 := hxy_s_bound t
  have hη₁_eps : η₁ ≤ ε / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h0t_lt : |Ωt 0| < ε / 2 := by
    have h1 : (Ωt 0) ^ 2 < η₁ ^ 2 := by linarith only [hxy_bound, sq_nonneg (Ωt 1)]
    have h2 : η₁ ^ 2 ≤ (ε / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hη₁_pos, abs_of_pos (half_pos hε)]; exact hη₁_eps)
    have hsq_lt : |Ωt 0| ^ 2 < (ε / 2) ^ 2 := by rw [sq_abs]; exact h1.trans_le h2
    simpa [abs_of_pos (half_pos hε)] using sq_lt_sq.mp hsq_lt
  have h1t_lt : |Ωt 1| < ε / 2 := by
    have h1 : (Ωt 1) ^ 2 < η₁ ^ 2 := by linarith only [hxy_bound, sq_nonneg (Ωt 0)]
    have h2 : η₁ ^ 2 ≤ (ε / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hη₁_pos, abs_of_pos (half_pos hε)]; exact hη₁_eps)
    have hsq_lt : |Ωt 1| ^ 2 < (ε / 2) ^ 2 := by rw [sq_abs]; exact h1.trans_le h2
    simpa [abs_of_pos (half_pos hε)] using sq_lt_sq.mp hsq_lt
  have hsgn_cases : sgn = 1 ∨ sgn = -1 := sq_eq_one_iff.mp hsgn
  have h2_sign : 0 < (sgn * r) * Ω 2 := by
    have hd_r : d₀ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hdiff := abs_lt.mp h2_lt
    rcases hsgn_cases with rfl | rfl <;> nlinarith only [hd_r, hdiff, hr_pos]
  have hη₁_le : η₁ ≤ p.«λ₃» * r * (ε / 2) / C :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have h1_lt_C : p.«λ₁» < C := by
    dsimp [C]; linarith only [hK2_pos]
  have h2_lt_C : p.«λ₂» + p.a₂ ^ 2 * p.K₃ < C := by
    dsimp [C]; linarith only [p.«λ₁_pos»]
  have h2t_sign : 0 ≤ (sgn * r) * Ωt 2 := by
    by_contra hneg
    push Not at hneg
    let f : ℝ → ℝ := fun s ↦ (sgn * r) * suslovFlow p s Ω 2
    have hf_cont : Continuous f :=
      continuous_const.mul ((continuous_apply 2).comp
        ((contDiff_suslovFlow p).continuous.comp (continuous_const.prodMk continuous_id)))
    have hf0 : 0 < f 0 := by simpa [f, suslovFlow_zero] using h2_sign
    have hft : f t < 0 := hneg
    obtain ⟨s₀, -, hs₀⟩ : ∃ s₀ ∈ Set.uIcc 0 t, f s₀ = 0 :=
      intermediate_value_uIcc hf_cont.continuousOn (by
        rw [Set.uIcc_of_ge (hft.le.trans hf0.le)]
        exact ⟨hft.le, hf0.le⟩)
    let u₀ := suslovFlow p s₀ Ω
    have hΩs_z : u₀ 2 = 0 :=
      (mul_eq_zero.mp hs₀).resolve_left
        (mul_ne_zero (by rintro rfl; norm_num at hsgn) hr_pos.ne')
    have hxy_s : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 < η₁ ^ 2 := hxy_s_bound s₀
    have hEs : p.«λ₁» * (u₀ 0) ^ 2 + (p.«λ₂» + p.a₂ ^ 2 * p.K₃) * (u₀ 1) ^ 2 +
        p.«λ₃» * (u₀ 2) ^ 2 = 2 * η := by
      have hE : 2 * suslovEnergy p u₀ = 2 * η := by
        dsimp [u₀]; rw [suslovEnergy_suslovFlow]; linarith only [hEΩ]
      simp only [suslovEnergy_def, p.dotProduct_matrixKa_eq, ha₁] at hE; linarith only [hE]
    rw [hΩs_z] at hEs
    have hη₁_sq_le0 : η₁ ^ 2 ≤ η₁ := by
      have : η₁ ≤ 1 := min_le_left _ _
      nlinarith only [this, hη₁_pos]
    have hη₁_eq_le : η₁ ≤ p.«λ₃» * r ^ 2 / C := (min_le_right _ _).trans (min_le_left _ _)
    have hC_eq : C * η₁ ≤ p.«λ₃» * r ^ 2 := by
      calc
        C * η₁ ≤ C * (p.«λ₃» * r ^ 2 / C) := mul_le_mul_of_nonneg_left hη₁_eq_le hC_pos.le
        _ = p.«λ₃» * r ^ 2 := mul_div_cancel₀ _ hC_pos.ne'
    have hcontra : 2 * η < 2 * η := by
      calc
        2 * η = p.«λ₁» * (u₀ 0) ^ 2 + (p.«λ₂» + p.a₂ ^ 2 * p.K₃) * (u₀ 1) ^ 2 +
            p.«λ₃» * (0 : ℝ) ^ 2 := hEs.symm
        _ = p.«λ₁» * (u₀ 0) ^ 2 + (p.«λ₂» + p.a₂ ^ 2 * p.K₃) * (u₀ 1) ^ 2 := by ring
        _ ≤ C * (u₀ 0) ^ 2 + C * (u₀ 1) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right h1_lt_C.le (sq_nonneg _))
            (mul_le_mul_of_nonneg_right h2_lt_C.le (sq_nonneg _))
        _ = C * ((u₀ 0) ^ 2 + (u₀ 1) ^ 2) := (mul_add _ _ _).symm
        _ < C * η₁ ^ 2 := mul_lt_mul_of_pos_left hxy_s hC_pos
        _ ≤ C * η₁ := mul_le_mul_of_nonneg_left hη₁_sq_le0 hC_pos.le
        _ ≤ p.«λ₃» * r ^ 2 := hC_eq
        _ = 2 * η := hr_sq
    exact lt_irrefl _ hcontra
  have h2t_lt : |Ωt 2 - sgn * r| < ε / 2 := by
    have hdiff_sq : p.«λ₃» * (r ^ 2 - (Ωt 2) ^ 2) =
        p.«λ₁» * (Ωt 0) ^ 2 + (p.«λ₂» + p.a₂ ^ 2 * p.K₃) * (Ωt 1) ^ 2 := by
      linarith only [hΩt_E, hr_sq]
    have hprod_eq : |Ωt 2 - sgn * r| * (|Ωt 2| + r) = |r ^ 2 - (Ωt 2) ^ 2| := by
      rcases hsgn_cases with rfl | rfl
      · have hnonneg : 0 ≤ Ωt 2 := by nlinarith only [h2t_sign, hr_pos]
        have hsum_nn : 0 ≤ Ωt 2 + r := by linarith only [hnonneg, hr_pos]
        rw [abs_of_nonneg hnonneg, one_mul, ← abs_of_nonneg hsum_nn, ← abs_mul, ← abs_neg]
        congr 1; ring
      · have hnonpos : Ωt 2 ≤ 0 := by nlinarith only [h2t_sign, hr_pos]
        have hsum_nn : 0 ≤ -Ωt 2 + r := by linarith only [hnonpos, hr_pos]
        rw [abs_of_nonpos hnonpos, ← abs_of_nonneg hsum_nn, ← abs_mul]
        congr 1; ring
    have hdiff_nonneg : 0 ≤ p.«λ₃» * (r ^ 2 - (Ωt 2) ^ 2) := by
      rw [hdiff_sq]
      nlinarith only [p.«λ₁_pos», hK2_pos, sq_nonneg (Ωt 0), sq_nonneg (Ωt 1)]
    have hr2_nonneg : 0 ≤ r ^ 2 - (Ωt 2) ^ 2 :=
      nonneg_of_mul_nonneg_right hdiff_nonneg p.«λ₃_pos»
    have hη₁_sq_le : η₁ ^ 2 ≤ η₁ := by
      have : η₁ ≤ 1 := min_le_left _ _
      nlinarith only [this, hη₁_pos]
    have hbound_prod : p.«λ₃» * (r ^ 2 - (Ωt 2) ^ 2) < C * η₁ ^ 2 := by
      have ht1 : p.«λ₁» * (Ωt 0) ^ 2 ≤ C * (Ωt 0) ^ 2 :=
        mul_le_mul_of_nonneg_right h1_lt_C.le (sq_nonneg _)
      have ht2 : (p.«λ₂» + p.a₂ ^ 2 * p.K₃) * (Ωt 1) ^ 2 ≤ C * (Ωt 1) ^ 2 :=
        mul_le_mul_of_nonneg_right h2_lt_C.le (sq_nonneg _)
      calc
        p.«λ₃» * (r ^ 2 - (Ωt 2) ^ 2) =
            p.«λ₁» * (Ωt 0) ^ 2 + (p.«λ₂» + p.a₂ ^ 2 * p.K₃) * (Ωt 1) ^ 2 := hdiff_sq
        _ ≤ C * (Ωt 0) ^ 2 + C * (Ωt 1) ^ 2 := add_le_add ht1 ht2
        _ = C * ((Ωt 0) ^ 2 + (Ωt 1) ^ 2) := (mul_add C _ _).symm
        _ < C * η₁ ^ 2 := mul_lt_mul_of_pos_left hxy_bound hC_pos
    have hCη : C * η₁ ≤ p.«λ₃» * r * (ε / 2) := by
      calc
        C * η₁ ≤ C * (p.«λ₃» * r * (ε / 2) / C) := mul_le_mul_of_nonneg_left hη₁_le hC_pos.le
        _ = p.«λ₃» * r * (ε / 2) := mul_div_cancel₀ _ hC_pos.ne'
    have hsum_pos : 0 < |Ωt 2| + r := by linarith only [abs_nonneg (Ωt 2), hr_pos]
    have hmul_lt : p.«λ₃» * (|Ωt 2 - sgn * r| * (|Ωt 2| + r)) <
        p.«λ₃» * ((ε / 2) * (|Ωt 2| + r)) := by
      rw [hprod_eq, abs_of_nonneg hr2_nonneg]
      calc
        p.«λ₃» * (r ^ 2 - (Ωt 2) ^ 2) < C * η₁ ^ 2 := hbound_prod
        _ ≤ C * η₁ := mul_le_mul_of_nonneg_left hη₁_sq_le hC_pos.le
        _ ≤ p.«λ₃» * r * (ε / 2) := hCη
        _ = p.«λ₃» * ((ε / 2) * (0 + r)) := by ring
        _ ≤ p.«λ₃» * ((ε / 2) * (|Ωt 2| + r)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg (Ωt 2)]) (half_pos hε).le)
            p.«λ₃_pos».le
    have hmul_lt' : (p.«λ₃» * (|Ωt 2| + r)) * |Ωt 2 - sgn * r| <
        (p.«λ₃» * (|Ωt 2| + r)) * (ε / 2) := by linarith only [hmul_lt]
    exact lt_of_mul_lt_mul_left hmul_lt' (mul_pos p.«λ₃_pos» hsum_pos).le
  rw [pi_norm_lt_iff hε]
  intro i
  fin_cases i
  · change |Ωt 0 - v₃ 0| < ε; rw [hv₃0, sub_zero]; linarith only [h0t_lt, hε]
  · change |Ωt 1 - v₃ 1| < ε; rw [hv₃1, sub_zero]; linarith only [h1t_lt, hε]
  · change |Ωt 2 - v₃ 2| < ε; rw [hv₃2]; linarith only [h2t_lt, hε]

end Papers.arxiv_2404_14156
