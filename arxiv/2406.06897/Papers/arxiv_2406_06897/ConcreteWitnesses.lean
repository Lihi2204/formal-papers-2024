module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrus Giraldo, Deok-Sun Lee, "Bifurcations
   and multistability in empirical mutualistic networks", arXiv:2406.06897 (v1),
   https://arxiv.org/abs/2406.06897v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06897.HopfMultistability

import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import Mathlib.Algebra.Order.Star.Real

/-!
# Concrete Bipartite Network Witnesses for Bifurcations and Multistability

Constructive, `sorry`-free bipartite competitive–mutualistic Lotka–Volterra network witnesses for
the bifurcation and multistability mechanisms of Giraldo and Lee (`arXiv:2406.06897v1`,
Sections III–V) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`2 × 2` identity mutualism (`np = 2, na = 2, A = I₂, c = 1 / 2`)**:
   - Goh global attractivity on the positive orthant `(0, ∞)^4` for `|m| < 1 / 2` with
     `(-B(m)).PosDef` and unique positive equilibrium `x*(m) = (3 / 2 - m)⁻¹ • 1`.
   - Degenerate transcritical bifurcation at `m = 1 / 2` with kernel vector
     `v = (1, -1, 1, -1)ᵀ ⊥ 1`, generating a 1-parameter line of nonhyperbolic equilibria
     feasible on `[-1, 1]` and connecting `J₁ = {p₀, a₀}` and `J₂ = {p₁, a₁}`.
   - Genuine multistability at `m = 3 / 5` with two distinct feasible, Hurwitz-stable, and
     nonlinearly Lyapunov-stable face equilibria `x*_{J₁} = (0, 5 / 2, 0, 5 / 2)` and
     `x*_{J₂} = (5 / 2, 0, 5 / 2, 0)` having disjoint positive-orthant basins of attraction.
   - Transcritical bifurcation at infinity on `J₁` as `m → 1⁻` with norm blowup
     `‖faceEquilibrium (B(m)) J₁‖ → +∞`.
2. **`3 × 2` asymmetric mutualism (`np = 3, na = 2, A = [[1, 1], [1, 1], [1, 0]], c = 3 / 5`)**:
   - Unfeasibility of the full-coexistence equilibrium `x*(m)` (`x*(m)_{a₁} < 0`) throughout
     `m ∈ [3 / 4, 4 / 5]`.
   - Routh–Hurwitz instability with no purely imaginary eigenvalues at `m = 3 / 4`.
   - Hopf stabilization to Hurwitz and nonlinear Lyapunov stability at `m = 4 / 5` despite
     negative animal abundance `x*(4 / 5)_{a₁} = -25 / 8 < 0`.
   - Existence of a Hopf bifurcation crossing `m_hopf ∈ (3 / 4, 4 / 5)` with purely imaginary
     Jacobian eigenvalue `i * ω` (`ω ≠ 0`).

## Main declarations

* `twoByTwo_identity_degenerate_transcritical_and_multistability`.
* `threeByTwo_hopf_stabilization_unfeasible_witness`.

## Source correspondence

- Source: `arXiv:2406.06897v1` (`GL_LVNetworks.tex`), Sections III–V:
  - Sec. III item 2, Sec. IV.C `\label{sec:degTrans}`, and Sec. V `\label{sec:BifurcationDiagram}`:
    `twoByTwo_identity_degenerate_transcritical_and_multistability`.
  - Sec. IV.B `\label{sec:Hopf}` (Hopf stabilization of unfeasible equilibrium):
    `threeByTwo_hopf_stabilization_unfeasible_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix PaperLib Polynomial Set
open scoped Topology

namespace Papers.arxiv_2406_06897

/-! ### 1. Concrete `2 × 2` Identity Mutualism Witness -/

section TwoByTwoWitness

private lemma four_var_sos_pos {m u₀ u₁ v₀ v₁ : ℝ} (hm : |m| < 1 / 2)
    (hle : u₀ ^ 2 + u₁ ^ 2 + u₀ * u₁ + v₀ ^ 2 + v₁ ^ 2 + v₀ * v₁ -
      2 * m * (u₀ * v₀ + u₁ * v₁) ≤ 0) :
    u₀ = 0 ∧ u₁ = 0 ∧ v₀ = 0 ∧ v₁ = 0 := by
  have hsos : 4 * (u₀ ^ 2 + u₁ ^ 2 + u₀ * u₁ + v₀ ^ 2 + v₁ ^ 2 + v₀ * v₁ -
      2 * m * (u₀ * v₀ + u₁ * v₁)) =
      3 * ((u₀ + u₁) - (2 * m / 3) * (v₀ + v₁)) ^ 2 +
        (3 - 4 * m ^ 2 / 3) * (v₀ + v₁) ^ 2 +
      ((u₀ - u₁) - 2 * m * (v₀ - v₁)) ^ 2 +
        (1 - 4 * m ^ 2) * (v₀ - v₁) ^ 2 := by ring
  have hm2 : 4 * m ^ 2 < 1 := by
    have habs : m ^ 2 < (1 / 2) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
    linarith
  have hc1 : 0 < 3 - 4 * m ^ 2 / 3 := by linarith
  have hc2 : 0 < 1 - 4 * m ^ 2 := by linarith
  have ha := sq_nonneg ((u₀ + u₁) - (2 * m / 3) * (v₀ + v₁))
  have hb := sq_nonneg (v₀ + v₁)
  have hc := sq_nonneg ((u₀ - u₁) - 2 * m * (v₀ - v₁))
  have hd := sq_nonneg (v₀ - v₁)
  have hv_sum : v₀ + v₁ = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hv_diff : v₀ - v₁ = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hu_sum : u₀ + u₁ = 0 := by
    have h0 : (u₀ + u₁) - (2 * m / 3) * (v₀ + v₁) = 0 := sq_eq_zero_iff.mp (by nlinarith)
    rw [hv_sum] at h0; linarith
  have hu_diff : u₀ - u₁ = 0 := by
    have h0 : (u₀ - u₁) - 2 * m * (v₀ - v₁) = 0 := sq_eq_zero_iff.mp (by nlinarith)
    rw [hv_diff] at h0; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma twoByTwo_id_neg_posDef_of_abs_lt {m : ℝ} (hm : |m| < 1 / 2) :
    (-bipartiteInteractionMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) m).PosDef := by
  let B := bipartiteInteractionMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) m
  have hSymm : (-B).IsSymm := (isSymm_bipartiteInteractionMatrix _ _ _).neg
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hSymm, fun u hu ↦ ?_⟩
  simp only [star_trivial]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hquad : u ⬝ᵥ (-B *ᵥ u) =
      u (Sum.inl 0) ^ 2 + u (Sum.inl 1) ^ 2 + u (Sum.inl 0) * u (Sum.inl 1) +
        u (Sum.inr 0) ^ 2 + u (Sum.inr 1) ^ 2 + u (Sum.inr 0) * u (Sum.inr 1) -
        2 * m * (u (Sum.inl 0) * u (Sum.inr 0) + u (Sum.inl 1) * u (Sum.inr 1)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, B,
      bipartiteInteractionMatrix_self,
      bipartiteInteractionMatrix_inl_inl_of_ne _ _ _ h01,
      bipartiteInteractionMatrix_inl_inl_of_ne _ _ _ h10,
      bipartiteInteractionMatrix_inr_inr_of_ne _ _ _ h01,
      bipartiteInteractionMatrix_inr_inr_of_ne _ _ _ h10,
      bipartiteInteractionMatrix_inl_inr, bipartiteInteractionMatrix_inr_inl,
      Matrix.one_apply, h01, h10, ↓reduceIte, mul_one, mul_zero]
    ring
  by_contra hle
  push Not at hle
  rw [hquad] at hle
  obtain ⟨h1, h2, h3, h4⟩ := four_var_sos_pos hm hle
  apply hu
  ext (i | i) <;> fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma twoByTwo_id_face_neg_posDef_three_fifths :
    let B := bipartiteInteractionMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) (3 / 5)
    (-survivingMatrix B ({Sum.inl 0, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 2))).PosDef ∧
    (-survivingMatrix B ({Sum.inl 1, Sum.inr 1} : Finset (Fin 2 ⊕ Fin 2))).PosDef := by
  intro B
  have hpos : ∀ {J : Finset (Fin 2 ⊕ Fin 2)} (p a : Fin 2) (hpa : p = a)
      (hp : Sum.inl p ∉ J) (ha : Sum.inr a ∉ J)
      (hcover : ∀ i : {k : Fin 2 ⊕ Fin 2 // k ∉ J}, i = ⟨Sum.inl p, hp⟩ ∨ i = ⟨Sum.inr a, ha⟩),
      (-survivingMatrix B J).PosDef := by
    intro J p a hpa hp ha hcover
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(isSymm_survivingMatrix_of_isSymm (isSymm_bipartiteInteractionMatrix _ _ _) J).neg,
      fun w hw ↦ ?_⟩
    simp only [star_trivial]
    let ip : {k // k ∉ J} := ⟨Sum.inl p, hp⟩
    let ia : {k // k ∉ J} := ⟨Sum.inr a, ha⟩
    have hip_ne : ip ≠ ia := fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
    have hsum : ∀ f : {k // k ∉ J} → ℝ, ∑ k : {k // k ∉ J}, f k = f ip + f ia := fun f ↦ by
      have huniv : (Finset.univ : Finset {k // k ∉ J}) = {ip, ia} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hcover k
      rw [huniv, Finset.sum_pair hip_ne]
    have hquad : w ⬝ᵥ (-survivingMatrix B J *ᵥ w) =
        w ip ^ 2 - (6 / 5) * (w ip * w ia) + w ia ^ 2 := by
      rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct, hsum]
      simp only [Matrix.mulVec, dotProduct, hsum, survivingMatrix_apply, ip, ia, B,
        bipartiteInteractionMatrix_self, bipartiteInteractionMatrix_inl_inr,
        bipartiteInteractionMatrix_inr_inl, Matrix.one_apply, hpa, ↓reduceIte, mul_one]
      ring
    have hnonneg : 0 ≤ w ⬝ᵥ (-survivingMatrix B J *ᵥ w) := by
      rw [hquad]
      nlinarith [sq_nonneg (w ip - (3 / 5) * w ia), sq_nonneg (w ia)]
    refine lt_of_le_of_ne hnonneg fun h0 ↦ hw ?_
    have h0' := h0.symm
    rw [hquad] at h0'
    have hwa : w ia = 0 := by
      have : w ia ^ 2 ≤ 0 := by nlinarith [sq_nonneg (w ip - (3 / 5) * w ia)]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    have hwip : w ip = 0 := by
      have : (w ip - (3 / 5) * w ia) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (w ia)]
      have hsub := sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
      linarith
    ext k
    rcases hcover k with rfl | rfl
    · exact hwip
    · exact hwa
  refine ⟨hpos 1 1 rfl (by simp) (by simp) ?_, hpos 0 0 rfl (by simp) (by simp) ?_⟩
  · rintro ⟨(i | i), hi⟩ <;> fin_cases i
    · exact absurd (by simp) hi
    · exact Or.inl rfl
    · exact absurd (by simp) hi
    · exact Or.inr rfl
  · rintro ⟨(i | i), hi⟩ <;> fin_cases i
    · exact Or.inl rfl
    · exact absurd (by simp) hi
    · exact Or.inr rfl
    · exact absurd (by simp) hi

private lemma isUnit_of_neg_posDef' {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : (-M).PosDef) : IsUnit M := by
  have hdet_pos : 0 < (-M).det := hM.det_pos
  have hdet_ne : M.det ≠ 0 := fun h0 ↦ by
    rw [Matrix.det_neg, h0, mul_zero] at hdet_pos
    exact lt_irrefl 0 hdet_pos
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet_ne)

/-- **Concrete `2 × 2` identity mutualism witness (`np = 2, na = 2, A = I₂, c = 1 / 2`)**:
demonstrates all four phase-diagram regimes on a single explicit bipartite network:
1. (**Goh global attractivity for `|m| < 1 / 2`**): `(-B(m)).PosDef` holds and
   `x*(m) = (3 / 2 - m)⁻¹ • 1` is globally attracting on the positive orthant `(0, ∞)^4`;
2. (**Degenerate transcritical bifurcation at `m = 1 / 2`**): `B(1 / 2)` is singular with kernel
   vector `v = (1, -1, 1, -1)ᵀ ⊥ 1`, generating a 1-parameter line of nonhyperbolic equilibria
   feasible on `[-1, 1]` connecting `J₁ = {p₀, a₀}` and `J₂ = {p₁, a₁}`;
3. (**Genuine multistability at `m = 3 / 5`**):
   `faceEquilibrium (B(3 / 5)) J₁ = (0, 5 / 2, 0, 5 / 2)`
   and `faceEquilibrium (B(3 / 5)) J₂ = (5 / 2, 0, 5 / 2, 0)` are distinct, feasible, Hurwitz
   stable, and Lyapunov stable with disjoint positive-orthant basins of attraction;
4. (**Transcritical bifurcation at infinity on `J₁` as `m → 1⁻`**): `survivingMatrix (B(1)) J₁`
   has kernel vector `(1, 1)ᵀ` non-orthogonal to `1`, and `‖faceEquilibrium (B(m)) J₁‖ → +∞`
   as `m → 1⁻`. -/
theorem twoByTwo_identity_degenerate_transcritical_and_multistability :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let c : ℝ := 1 / 2
    let B : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := bipartiteInteractionMatrix A c
    let J₁ : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0}
    let J₂ : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1, Sum.inr 1}
    IsMutualismAdjacency A ∧
    (∀ m ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
      (-B m).PosDef ∧
      let xStar : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ (3 / 2 - m)⁻¹
      (∀ i, 0 < xStar i) ∧
      ∀ x₀ : Fin 2 ⊕ Fin 2 → ℝ, (∀ i, 0 < x₀ i) →
        ∃ x : ℝ → Fin 2 ⊕ Fin 2 → ℝ,
          ODE.IsGlobalForwardODESol (lvNetField A c m 1) {z | ∀ i, 0 < z i} x₀ x ∧
          Tendsto x atTop (𝓝 xStar)) ∧
    (∃ x₀ v : Fin 2 ⊕ Fin 2 → ℝ, v ≠ 0 ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i, 0 ≤ (x₀ + t • v) i) ∧
      (∀ t : ℝ, lvNetField A c (1 / 2) 1 (x₀ + t • v) = 0 ∧
        aeval (0 : ℂ) (Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1)
          (B (1 / 2)) (x₀ + t • v)).charpoly = 0) ∧
      x₀ + (-1 : ℝ) • v = faceEquilibrium (B (1 / 2)) J₁ ∧
      x₀ + (1 : ℝ) • v = faceEquilibrium (B (1 / 2)) J₂) ∧
    (faceEquilibrium (B (3 / 5)) J₁ ≠ faceEquilibrium (B (3 / 5)) J₂ ∧
      (Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1) (B (3 / 5))
        (faceEquilibrium (B (3 / 5)) J₁)).IsHurwitzStable ∧
      (Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1) (B (3 / 5))
        (faceEquilibrium (B (3 / 5)) J₂)).IsHurwitzStable ∧
      ∃ y₁₀ y₂₀ : Fin 2 ⊕ Fin 2 → ℝ, (∀ i, 0 < y₁₀ i) ∧ (∀ i, 0 < y₂₀ i) ∧
        ∃ y₁ y₂ : ℝ → Fin 2 ⊕ Fin 2 → ℝ,
          ODE.IsGlobalForwardODESol (lvNetField A c (3 / 5) 1) Set.univ y₁₀ y₁ ∧
          ODE.IsGlobalForwardODESol (lvNetField A c (3 / 5) 1) Set.univ y₂₀ y₂ ∧
          Tendsto y₁ atTop (𝓝 (faceEquilibrium (B (3 / 5)) J₁)) ∧
          Tendsto y₂ atTop (𝓝 (faceEquilibrium (B (3 / 5)) J₂))) ∧
    (¬ IsUnit (survivingMatrix (B 1) J₁) ∧
      Tendsto (fun m ↦ ‖faceEquilibrium (B m) J₁‖) (𝓝[<] (1 : ℝ)) atTop) := by
  intro A c B J₁ J₂
  have hA : IsMutualismAdjacency A := fun i j ↦ by
    by_cases hij : i = j <;> simp [A, hij]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  -- Part 1: Goh global attractivity for |m| < 1/2
  have hpart1 : ∀ m ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
      (-B m).PosDef ∧
      let xStar : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ (3 / 2 - m)⁻¹
      (∀ i, 0 < xStar i) ∧
      ∀ x₀ : Fin 2 ⊕ Fin 2 → ℝ, (∀ i, 0 < x₀ i) →
        ∃ x : ℝ → Fin 2 ⊕ Fin 2 → ℝ,
          ODE.IsGlobalForwardODESol (lvNetField A c m 1) {z | ∀ i, 0 < z i} x₀ x ∧
          Tendsto x atTop (𝓝 xStar) := by
    intro m hm
    have habs : |m| < 1 / 2 := abs_lt.mpr hm
    have hneg : (-B m).PosDef := twoByTwo_id_neg_posDef_of_abs_lt habs
    let xStar : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ (3 / 2 - m)⁻¹
    have hpos : ∀ i, 0 < xStar i := fun _ ↦ inv_pos.mpr (by linarith [hm.2])
    have hne0 : 3 / 2 - m ≠ 0 := by linarith [hm.2]
    have hmul : B m *ᵥ xStar = -uniformGrowth 2 2 1 := by
      have hmul_val : (3 / 2 - m) * (3 / 2 - m)⁻¹ = 1 := mul_inv_cancel₀ hne0
      ext (i | i) <;> fin_cases i <;>
        · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, B, c, A,
            xStar, Fin.zero_eta, Fin.mk_one, uniformGrowth_apply, Pi.neg_apply,
            bipartiteInteractionMatrix_self,
            bipartiteInteractionMatrix_inl_inl_of_ne _ _ _ h01,
            bipartiteInteractionMatrix_inl_inl_of_ne _ _ _ h10,
            bipartiteInteractionMatrix_inr_inr_of_ne _ _ _ h01,
            bipartiteInteractionMatrix_inr_inr_of_ne _ _ _ h10,
            bipartiteInteractionMatrix_inl_inr, bipartiteInteractionMatrix_inr_inl,
            Matrix.one_apply, h01, h10, ↓reduceIte, mul_one, mul_zero]
          linear_combination -hmul_val
    have hQ : (-(B m * Matrix.diagonal (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 : ℝ)) +
        Matrix.diagonal (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 : ℝ)) * (B m)ᵀ)).PosDef := by
      have hd1 : Matrix.diagonal (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 : ℝ)) = 1 := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      have hsymm := isSymm_bipartiteInteractionMatrix A c m
      have h2B : -(B m * 1 + 1 * (B m)ᵀ) = (2 : ℝ) • (-B m) := by
        rw [Matrix.mul_one, Matrix.one_mul, hsymm.eq, smul_neg, two_smul, neg_add]
      rw [hd1, h2B]; exact hneg.smul zero_lt_two
    obtain ⟨_, hsol_ex, _, _, _, _, _, _, hconv⟩ :=
      Dynamics.goh_globalAttractivity (uniformGrowth 2 2 1) (B m) xStar
        (fun _ ↦ 1) hpos hmul (fun _ ↦ zero_lt_one) hQ
    refine ⟨hneg, hpos, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨x, hx_sol, _⟩ := hsol_ex x₀ hx₀
    exact ⟨x, hx_sol, hconv x (hx_sol.apply_zero ▸ hx₀) hx_sol.2.2⟩
  -- Part 2: Degenerate transcritical bifurcation at m = 1/2
  have hpart2 : ∃ x₀ v : Fin 2 ⊕ Fin 2 → ℝ, v ≠ 0 ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i, 0 ≤ (x₀ + t • v) i) ∧
      (∀ t : ℝ, lvNetField A c (1 / 2) 1 (x₀ + t • v) = 0 ∧
        aeval (0 : ℂ) (Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1)
          (B (1 / 2)) (x₀ + t • v)).charpoly = 0) ∧
      x₀ + (-1 : ℝ) • v = faceEquilibrium (B (1 / 2)) J₁ ∧
      x₀ + (1 : ℝ) • v = faceEquilibrium (B (1 / 2)) J₂ := by
    let x₀ : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 1
    let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, -1] ![1, -1]
    have hv_ne : v ≠ 0 := fun h ↦ by
      have h0 := congrFun h (Sum.inl 0); simp [v] at h0
    have hx₀S : ∀ i : Fin 2 ⊕ Fin 2, 1 + (B (1 / 2) *ᵥ x₀) i = 0 := by
      intro i
      rcases i with i | i <;> fin_cases i <;>
        · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, B, c, A,
            x₀, Fin.zero_eta, Fin.mk_one, bipartiteInteractionMatrix_self,
            bipartiteInteractionMatrix_inl_inl_of_ne _ _ _ h01,
            bipartiteInteractionMatrix_inl_inl_of_ne _ _ _ h10,
            bipartiteInteractionMatrix_inr_inr_of_ne _ _ _ h01,
            bipartiteInteractionMatrix_inr_inr_of_ne _ _ _ h10,
            bipartiteInteractionMatrix_inl_inr, bipartiteInteractionMatrix_inr_inl,
            Matrix.one_apply, h01, h10, ↓reduceIte, mul_one, mul_zero]
          norm_num
    have hvS : ∀ i : Fin 2 ⊕ Fin 2, (B (1 / 2) *ᵥ v) i = 0 := by
      intro i
      rcases i with i | i <;> fin_cases i <;>
        · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, B, c, A,
            v, Fin.zero_eta, Fin.mk_one, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
            Matrix.cons_val_one, bipartiteInteractionMatrix_self,
            bipartiteInteractionMatrix_inl_inl_of_ne _ _ _ h01,
            bipartiteInteractionMatrix_inl_inl_of_ne _ _ _ h10,
            bipartiteInteractionMatrix_inr_inr_of_ne _ _ _ h01,
            bipartiteInteractionMatrix_inr_inr_of_ne _ _ _ h10,
            bipartiteInteractionMatrix_inl_inr, bipartiteInteractionMatrix_inr_inl,
            Matrix.one_apply, h01, h10, ↓reduceIte, mul_one, mul_zero]
          norm_num
    have hline_explicit : ∀ t : ℝ, lvNetField A c (1 / 2) 1 (x₀ + t • v) = 0 ∧
        aeval (0 : ℂ) (Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1)
          (B (1 / 2)) (x₀ + t • v)).charpoly = 0 := by
      intro t
      have htS : ∀ i, 1 + (B (1 / 2) *ᵥ (x₀ + t • v)) i = 0 := fun i ↦ by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hvS i, mul_zero, add_zero]
        exact hx₀S i
      have heq : lvNetField A c (1 / 2) 1 (x₀ + t • v) = 0 := by
        ext i
        have hti := htS i
        dsimp only [B] at hti
        simp only [lvNetField_apply, Pi.zero_apply, hti, mul_zero]
      have hJmul : Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1)
          (B (1 / 2)) (x₀ + t • v) *ᵥ v = 0 := by
        ext i
        rw [Matrix.mulVec, dotProduct]
        simp only [Dynamics.lotkaVolterraJacobian_apply, uniformGrowth_apply, Pi.zero_apply]
        have hsplit : ∑ j : Fin 2 ⊕ Fin 2,
            ((x₀ + t • v) i * B (1 / 2) i j +
              if i = j then 1 + (B (1 / 2) *ᵥ (x₀ + t • v)) i else 0) * v j =
            (x₀ + t • v) i * (B (1 / 2) *ᵥ v) i +
              (1 + (B (1 / 2) *ᵥ (x₀ + t • v)) i) * v i := by
          have hterm (j : Fin 2 ⊕ Fin 2) :
              ((x₀ + t • v) i * B (1 / 2) i j +
                if i = j then 1 + (B (1 / 2) *ᵥ (x₀ + t • v)) i else 0) * v j =
              (x₀ + t • v) i * (B (1 / 2) i j * v j) +
                (if j = i then (1 + (B (1 / 2) *ᵥ (x₀ + t • v)) i) * v j else 0) := by
            by_cases hij : i = j
            · subst hij; simp; ring
            · simp [hij, Ne.symm hij]; ring
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_ite_eq']
          simp [Matrix.mulVec, dotProduct]
        rw [hsplit, hvS i, htS i]; ring
      have hdet0 : (Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1)
          (B (1 / 2)) (x₀ + t • v)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hJmul⟩
      have haev : aeval (0 : ℂ) (Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1)
          (B (1 / 2)) (x₀ + t • v)).charpoly = 0 := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
        have hsc : Matrix.scalar (Fin 2 ⊕ Fin 2) (0 : ℂ) -
            (Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1)
              (B (1 / 2)) (x₀ + t • v)).map (algebraMap ℝ ℂ) =
            -((Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1)
              (B (1 / 2)) (x₀ + t • v)).map (algebraMap ℝ ℂ)) := by
          ext a b; simp [Matrix.scalar_apply]
        rw [hsc, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
          hdet0, map_zero, mul_zero]
      exact ⟨heq, haev⟩
    have hunit_J1 : IsUnit (survivingMatrix (B (1 / 2)) J₁) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      refine Ne.isUnit fun hdet ↦ ?_
      obtain ⟨w, hw_ne, hwm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have h0 := congrFun hwm ⟨Sum.inl 1, by simp [J₁]⟩
      have h1 := congrFun hwm ⟨Sum.inr 1, by simp [J₁]⟩
      have huniv : (Finset.univ : Finset {k : Fin 2 ⊕ Fin 2 // k ∉ J₁}) =
          {⟨Sum.inl 1, by simp [J₁]⟩, ⟨Sum.inr 1, by simp [J₁]⟩} := by
        ext ⟨(k | k), hk⟩ <;> fin_cases k
        · exact absurd (by simp [J₁]) hk
        · simp
        · exact absurd (by simp [J₁]) hk
        · simp
      have hne_pair : (⟨Sum.inl 1, by simp [J₁]⟩ : {k // k ∉ J₁}) ≠
          ⟨Sum.inr 1, by simp [J₁]⟩ :=
        fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
      simp only [Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hne_pair,
        survivingMatrix_apply, B, c, A, bipartiteInteractionMatrix_self,
        bipartiteInteractionMatrix_inl_inr, bipartiteInteractionMatrix_inr_inl,
        Matrix.one_apply, ↓reduceIte, mul_one, Pi.zero_apply] at h0 h1
      apply hw_ne
      ext ⟨(k | k), hk⟩ <;> fin_cases k
      · exact absurd (by simp [J₁]) hk
      · change w ⟨Sum.inl 1, hk⟩ = 0; linarith
      · exact absurd (by simp [J₁]) hk
      · change w ⟨Sum.inr 1, hk⟩ = 0; linarith
    have hunit_J2 : IsUnit (survivingMatrix (B (1 / 2)) J₂) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      refine Ne.isUnit fun hdet ↦ ?_
      obtain ⟨w, hw_ne, hwm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have h0 := congrFun hwm ⟨Sum.inl 0, by simp [J₂]⟩
      have h1 := congrFun hwm ⟨Sum.inr 0, by simp [J₂]⟩
      have huniv : (Finset.univ : Finset {k : Fin 2 ⊕ Fin 2 // k ∉ J₂}) =
          {⟨Sum.inl 0, by simp [J₂]⟩, ⟨Sum.inr 0, by simp [J₂]⟩} := by
        ext ⟨(k | k), hk⟩ <;> fin_cases k
        · simp
        · exact absurd (by simp [J₂]) hk
        · simp
        · exact absurd (by simp [J₂]) hk
      have hne_pair : (⟨Sum.inl 0, by simp [J₂]⟩ : {k // k ∉ J₂}) ≠
          ⟨Sum.inr 0, by simp [J₂]⟩ :=
        fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
      simp only [Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hne_pair,
        survivingMatrix_apply, B, c, A, bipartiteInteractionMatrix_self,
        bipartiteInteractionMatrix_inl_inr, bipartiteInteractionMatrix_inr_inl,
        Matrix.one_apply, ↓reduceIte, mul_one, Pi.zero_apply] at h0 h1
      apply hw_ne
      ext ⟨(k | k), hk⟩ <;> fin_cases k
      · change w ⟨Sum.inl 0, hk⟩ = 0; linarith
      · exact absurd (by simp [J₂]) hk
      · change w ⟨Sum.inr 0, hk⟩ = 0; linarith
      · exact absurd (by simp [J₂]) hk
    have hval_J1 : faceEquilibrium (B (1 / 2)) J₁ = x₀ + (-1 : ℝ) • v := by
      symm
      refine eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hunit_J1 ?_ ?_
      · intro i hi
        simp only [J₁, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [x₀, v]
      · intro i hi
        rcases i with i | i <;> fin_cases i
        · exact absurd (by simp [J₁]) hi
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, B, c, A,
            x₀, v, h10]
          norm_num
        · exact absurd (by simp [J₁]) hi
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, B, c, A,
            x₀, v, h10]
          norm_num
    have hval_J2 : faceEquilibrium (B (1 / 2)) J₂ = x₀ + (1 : ℝ) • v := by
      symm
      refine eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hunit_J2 ?_ ?_
      · intro i hi
        simp only [J₂, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [x₀, v]
      · intro i hi
        rcases i with i | i <;> fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, B, c, A,
            x₀, v, h01]
          norm_num
        · exact absurd (by simp [J₂]) hi
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, B, c, A,
            x₀, v, h01]
          norm_num
        · exact absurd (by simp [J₂]) hi
    refine ⟨x₀, v, hv_ne, fun t ht i ↦ ?_, hline_explicit, hval_J1.symm, hval_J2.symm⟩
    rcases i with i | i <;> fin_cases i <;>
      · simp only [x₀, v, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [ht.1, ht.2]
  -- Part 3: Multistability at m = 3/5
  have hpart3 : faceEquilibrium (B (3 / 5)) J₁ ≠ faceEquilibrium (B (3 / 5)) J₂ ∧
      (Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1) (B (3 / 5))
        (faceEquilibrium (B (3 / 5)) J₁)).IsHurwitzStable ∧
      (Dynamics.lotkaVolterraJacobian (uniformGrowth 2 2 1) (B (3 / 5))
        (faceEquilibrium (B (3 / 5)) J₂)).IsHurwitzStable ∧
      ∃ y₁₀ y₂₀ : Fin 2 ⊕ Fin 2 → ℝ, (∀ i, 0 < y₁₀ i) ∧ (∀ i, 0 < y₂₀ i) ∧
        ∃ y₁ y₂ : ℝ → Fin 2 ⊕ Fin 2 → ℝ,
          ODE.IsGlobalForwardODESol (lvNetField A c (3 / 5) 1) Set.univ y₁₀ y₁ ∧
          ODE.IsGlobalForwardODESol (lvNetField A c (3 / 5) 1) Set.univ y₂₀ y₂ ∧
          Tendsto y₁ atTop (𝓝 (faceEquilibrium (B (3 / 5)) J₁)) ∧
          Tendsto y₂ atTop (𝓝 (faceEquilibrium (B (3 / 5)) J₂)) := by
    obtain ⟨hneg₁, hneg₂⟩ := twoByTwo_id_face_neg_posDef_three_fifths
    have hu₁ := isUnit_of_neg_posDef' hneg₁
    have hu₂ := isUnit_of_neg_posDef' hneg₂
    let x₁_cand : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, 5 / 2] ![0, 5 / 2]
    let x₂_cand : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![5 / 2, 0] ![5 / 2, 0]
    have hx₁_eq : faceEquilibrium (B (3 / 5)) J₁ = x₁_cand := by
      symm
      refine eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hu₁ ?_ ?_
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [x₁_cand]
      · intro i hi
        rcases i with i | i <;> fin_cases i
        · simp at hi
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, x₁_cand,
            Fin.mk_one, h10]
          norm_num
        · simp at hi
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, x₁_cand,
            Fin.mk_one, h10]
          norm_num
    have hx₂_eq : faceEquilibrium (B (3 / 5)) J₂ = x₂_cand := by
      symm
      refine eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hu₂ ?_ ?_
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [x₂_cand]
      · intro i hi
        rcases i with i | i <;> fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, x₂_cand,
            Fin.zero_eta, h01]
          norm_num
        · simp at hi
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, x₂_cand,
            Fin.zero_eta, h01]
          norm_num
        · simp at hi
    have hne : faceEquilibrium (B (3 / 5)) J₁ ≠ faceEquilibrium (B (3 / 5)) J₂ := by
      rw [hx₁_eq, hx₂_eq]
      intro h
      have h0 := congrFun h (Sum.inl 1)
      simp [x₁_cand, x₂_cand] at h0
    have hx₁_pos : ∀ i ∉ J₁, 0 < faceEquilibrium (B (3 / 5)) J₁ i := by
      intro i hi; rw [hx₁_eq]
      rcases i with i | i <;> fin_cases i
      · simp [J₁] at hi
      · simp [x₁_cand]
      · simp [J₁] at hi
      · simp [x₁_cand]
    have hx₂_pos : ∀ i ∉ J₂, 0 < faceEquilibrium (B (3 / 5)) J₂ i := by
      intro i hi; rw [hx₂_eq]
      rcases i with i | i <;> fin_cases i
      · simp [x₂_cand]
      · simp [J₂] at hi
      · simp [x₂_cand]
      · simp [J₂] at hi
    have hg₁ : ∀ i ∈ J₁, 1 + (B (3 / 5) *ᵥ faceEquilibrium (B (3 / 5)) J₁) i < 0 := by
      intro i hi; rw [hx₁_eq]
      simp only [J₁, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;>
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, B, c, A,
            x₁_cand, h01, h10]
          norm_num
    have hg₂ : ∀ i ∈ J₂, 1 + (B (3 / 5) *ᵥ faceEquilibrium (B (3 / 5)) J₂) i < 0 := by
      intro i hi; rw [hx₂_eq]
      simp only [J₂, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;>
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, B, c, A,
            x₂_cand, h01, h10]
          norm_num
    obtain ⟨_, _, hJ₁, hJ₂, _, _, _, _, htrajs⟩ :=
      multistability_faceEquilibria_of_neg_posDef A c (3 / 5) hne hneg₁ hneg₂
        hx₁_pos hx₂_pos hg₁ hg₂
    exact ⟨hne, hJ₁, hJ₂, htrajs⟩
  -- Part 4: Transcritical bifurcation at infinity on J₁ as m → 1⁻
  have hpart4 : ¬ IsUnit (survivingMatrix (B 1) J₁) ∧
      Tendsto (fun m ↦ ‖faceEquilibrium (B m) J₁‖) (𝓝[<] (1 : ℝ)) atTop := by
    let v₁ : {k : Fin 2 ⊕ Fin 2 // k ∉ J₁} → ℝ := fun _ ↦ 1
    have hv₁_ne : v₁ ≠ 0 := fun h ↦ by
      have h0 := congrFun h ⟨Sum.inl 1, by simp [J₁]⟩; simp [v₁] at h0
    have huniv : (Finset.univ : Finset {k : Fin 2 ⊕ Fin 2 // k ∉ J₁}) =
        {⟨Sum.inl 1, by simp [J₁]⟩, ⟨Sum.inr 1, by simp [J₁]⟩} := by
      ext ⟨(k | k), hk⟩ <;> fin_cases k
      · exact absurd (by simp [J₁]) hk
      · simp
      · exact absurd (by simp [J₁]) hk
      · simp
    have hne_pair : (⟨Sum.inl 1, by simp [J₁]⟩ : {k // k ∉ J₁}) ≠
        ⟨Sum.inr 1, by simp [J₁]⟩ :=
      fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
    have hker : survivingMatrix (B 1) J₁ *ᵥ v₁ = 0 := by
      ext ⟨(k | k), hk⟩ <;> fin_cases k
      · exact absurd (by simp [J₁]) hk
      · simp [Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hne_pair,
          bipartiteInteractionMatrix_self, bipartiteInteractionMatrix_inl_inr, B, c, A, v₁]
      · exact absurd (by simp [J₁]) hk
      · simp [Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hne_pair,
          bipartiteInteractionMatrix_self, bipartiteInteractionMatrix_inr_inl, B, c, A, v₁]
    have hnot_orth : v₁ ⬝ᵥ (fun _ ↦ 1) ≠ 0 := by
      simp only [dotProduct, huniv, Finset.sum_pair hne_pair, v₁]
      norm_num
    obtain ⟨hnsing, _, hblow⟩ := transcritical_at_infinity_blowup
      (continuous_bipartiteInteractionMatrix A c).continuousAt
      (isSymm_survivingMatrix_of_isSymm (isSymm_bipartiteInteractionMatrix A c 1) J₁)
      hker hnot_orth
    refine ⟨hnsing, ?_⟩
    have hev : ∀ᶠ m in 𝓝[<] (1 : ℝ), m ∈ {m | IsUnit (survivingMatrix (B m) J₁)} := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with m hm
      rw [Matrix.isUnit_iff_isUnit_det]
      refine Ne.isUnit fun hdet ↦ ?_
      obtain ⟨w, hw_ne, hwm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have h0 := congrFun hwm ⟨Sum.inl 1, by simp [J₁]⟩
      have h1 := congrFun hwm ⟨Sum.inr 1, by simp [J₁]⟩
      simp only [Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hne_pair,
        survivingMatrix_apply, B, c, A, bipartiteInteractionMatrix_self,
        bipartiteInteractionMatrix_inl_inr, bipartiteInteractionMatrix_inr_inl,
        Matrix.one_apply, ↓reduceIte, mul_one, Pi.zero_apply] at h0 h1
      have h1m2 : 1 - m ^ 2 ≠ 0 := by nlinarith [hm.1, hm.2]
      apply hw_ne
      ext ⟨(k | k), hk⟩ <;> fin_cases k
      · exact absurd (by simp [J₁]) hk
      · change w ⟨Sum.inl 1, hk⟩ = 0
        have hprod : (1 - m ^ 2) * w ⟨Sum.inl 1, by simp [J₁]⟩ = 0 := by
          linear_combination -h0 - m * h1
        exact (mul_eq_zero.mp hprod).resolve_left h1m2
      · exact absurd (by simp [J₁]) hk
      · change w ⟨Sum.inr 1, hk⟩ = 0
        have hprod : (1 - m ^ 2) * w ⟨Sum.inr 1, by simp [J₁]⟩ = 0 := by
          linear_combination -m * h0 - h1
        exact (mul_eq_zero.mp hprod).resolve_left h1m2
    exact hblow.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      nhdsWithin_le_nhds hev)
  exact ⟨hA, hpart1, hpart2, hpart3, hpart4⟩

end TwoByTwoWitness

/-! ### 2. Concrete `3 × 2` Witness for Hopf Stabilization of an Unfeasible Equilibrium -/

section ThreeByTwoHopfWitness

/-- Explicit `3 × 2` mutualism adjacency matrix `[[1, 1], [1, 1], [1, 0]]` witnessing Hopf
stabilization of an unfeasible equilibrium in `threeByTwo_hopf_stabilization_unfeasible_witness`. -/
def hopfWitnessAdj : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 < 2 ∨ j.1 = 0 then 1 else 0

/-- Definitional unfolding of `hopfWitnessAdj`. -/
theorem hopfWitnessAdj_def :
    hopfWitnessAdj = Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ if i.1 < 2 ∨ j.1 = 0 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `hopfWitnessAdj`. -/
@[simp, grind =]
theorem hopfWitnessAdj_apply (i : Fin 3) (j : Fin 2) :
    hopfWitnessAdj i j = if i.1 < 2 ∨ j.1 = 0 then 1 else 0 := rfl

private noncomputable def hopfWitnessDenom (m : ℝ) : ℝ :=
  625 * m ^ 4 - 700 * m ^ 2 + 176

private noncomputable def hopfWitnessVec (m : ℝ) : Fin 5 → ℝ :=
  let D := hopfWitnessDenom m
  ![(80 + 175 * m - (375 / 2) * m ^ 2 - (625 / 2) * m ^ 3) / D,
    (80 + 175 * m - (375 / 2) * m ^ 2 - (625 / 2) * m ^ 3) / D,
    (80 - 100 * m - 250 * m ^ 2) / D,
    (110 + 225 * m - 375 * m ^ 2 - 625 * m ^ 3) / D,
    (110 + 25 * m - 125 * m ^ 2) / D]

private lemma hopfWitnessVec_val (m : ℝ) :
    let D := hopfWitnessDenom m
    hopfWitnessVec m 0 = (80 + 175 * m - (375 / 2) * m ^ 2 - (625 / 2) * m ^ 3) / D ∧
    hopfWitnessVec m 1 = (80 + 175 * m - (375 / 2) * m ^ 2 - (625 / 2) * m ^ 3) / D ∧
    hopfWitnessVec m 2 = (80 - 100 * m - 250 * m ^ 2) / D ∧
    hopfWitnessVec m 3 = (110 + 225 * m - 375 * m ^ 2 - 625 * m ^ 3) / D ∧
    hopfWitnessVec m 4 = (110 + 25 * m - 125 * m ^ 2) / D :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def hopfBasisP : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => -1 | 1, 1 => 1
    | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
    | _, _ => 0

private lemma hopfBasisP_val (i j : Fin 5) :
    hopfBasisP i j =
      match i.1, j.1 with
      | 0, 0 => 1 | 0, 1 => 1
      | 1, 0 => -1 | 1, 1 => 1
      | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
      | _, _ => 0 := rfl

private noncomputable def hopfBlockQ (m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let x := hopfWitnessVec m
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => -(8 / 5) * x 0 | 0, 1 => -(3 / 5) * x 0 | 0, 2 => m * x 0 | 0, 3 => m * x 0
    | 1, 0 => -(6 / 5) * x 2 | 1, 1 => -x 2 | 1, 2 => m * x 2
    | 2, 0 => 2 * m * x 3 | 2, 1 => m * x 3 | 2, 2 => -x 3 | 2, 3 => -(3 / 5) * x 3
    | 3, 0 => 2 * m * x 4 | 3, 2 => -(3 / 5) * x 4 | 3, 3 => -x 4
    | _, _ => 0

private lemma hopfBlockQ_val (m : ℝ) (i j : Fin 4) :
    let x := hopfWitnessVec m
    hopfBlockQ m i j =
      match i.1, j.1 with
      | 0, 0 => -(8 / 5) * x 0 | 0, 1 => -(3 / 5) * x 0 | 0, 2 => m * x 0 | 0, 3 => m * x 0
      | 1, 0 => -(6 / 5) * x 2 | 1, 1 => -x 2 | 1, 2 => m * x 2
      | 2, 0 => 2 * m * x 3 | 2, 1 => m * x 3 | 2, 2 => -x 3 | 2, 3 => -(3 / 5) * x 3
      | 3, 0 => 2 * m * x 4 | 3, 2 => -(3 / 5) * x 4 | 3, 3 => -x 4
      | _, _ => 0 := rfl

private lemma reindex_fromBlocks_1_4 (a : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 5) :
    Matrix.reindex (finSumFinEquiv (m := 1) (n := 4)) (finSumFinEquiv (m := 1) (n := 4))
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) 0 0 Q) i j =
    match i.1, j.1 with
    | 0, 0 => a
    | 1, 1 => Q 0 0 | 1, 2 => Q 0 1 | 1, 3 => Q 0 2 | 1, 4 => Q 0 3
    | 2, 1 => Q 1 0 | 2, 2 => Q 1 1 | 2, 3 => Q 1 2 | 2, 4 => Q 1 3
    | 3, 1 => Q 2 0 | 3, 2 => Q 2 1 | 3, 3 => Q 2 2 | 3, 4 => Q 2 3
    | 4, 1 => Q 3 0 | 4, 2 => Q 3 1 | 4, 3 => Q 3 2 | 4, 4 => Q 3 3
    | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma finSumFinEquiv_32_symm_val (i : Fin 5) :
    (finSumFinEquiv (m := 3) (n := 2)).symm i =
      match i.1 with
      | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2
      | 3 => Sum.inr 0 | _ => Sum.inr 1 := by
  fin_cases i <;> rfl

private lemma hopfWitnessDenom_bounds {m : ℝ} (hm : m ∈ Set.Icc (3 / 4 : ℝ) (4 / 5)) :
    hopfWitnessDenom m ≤ -16 ∧
    (80 + 175 * m - (375 / 2) * m ^ 2 - (625 / 2) * m ^ 3) ≤ -(2215 / 128) ∧
    (80 - 100 * m - 250 * m ^ 2) ≤ -(1085 / 8) ∧
    (110 + 225 * m - 375 * m ^ 2 - 625 * m ^ 3) ≤ -(11815 / 64) ∧
    195 / 4 ≤ (110 + 25 * m - 125 * m ^ 2) := by
  obtain ⟨hm1, hm2⟩ := hm
  have hm_nonneg : 0 ≤ m := by linarith
  have hm2_lo : (9 / 16 : ℝ) ≤ m ^ 2 := by nlinarith
  have hm2_hi : m ^ 2 ≤ 16 / 25 := by nlinarith
  have hm3_lo : (27 / 64 : ℝ) ≤ m ^ 3 := by
    calc (27 / 64 : ℝ) = (9 / 16) * (3 / 4) := by norm_num
      _ ≤ m ^ 2 * m := mul_le_mul hm2_lo hm1 (by norm_num) (by positivity)
      _ = m ^ 3 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsq : (m ^ 2 - 14 / 25) ^ 2 ≤ (2 / 25) ^ 2 := by
      have h1 : 0 ≤ m ^ 2 - 14 / 25 := by linarith
      have h2 : m ^ 2 - 14 / 25 ≤ 2 / 25 := by linarith
      nlinarith
    have hid : hopfWitnessDenom m = 625 * (m ^ 2 - 14 / 25) ^ 2 - 20 := by
      dsimp only [hopfWitnessDenom]; ring
    linarith
  · linarith
  · linarith
  · linarith
  · linarith

private lemma hopfWitness_B_entry (m : ℝ) (x y : Fin 3 ⊕ Fin 2) :
    bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m x y =
      match x, y with
      | Sum.inl p, Sum.inl q => if p = q then -1 else -(3 / 5)
      | Sum.inr a, Sum.inr b => if a = b then -1 else -(3 / 5)
      | Sum.inl p, Sum.inr a => if p.1 < 2 ∨ a.1 = 0 then m else 0
      | Sum.inr a, Sum.inl p => if p.1 < 2 ∨ a.1 = 0 then m else 0 := by
  rcases x with p | a <;> rcases y with q | b
  · by_cases h : p = q
    · subst h; simp
    · simp [h]
  · simp [hopfWitnessAdj_apply]
  · simp [hopfWitnessAdj_apply]
  · by_cases h : a = b
    · subst h; simp
    · simp [h]

private lemma hopfWitness_B5_val (m : ℝ) (i j : Fin 5) :
    let B := bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m
    B (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
      match i.1, j.1 with
      | 0, 0 => -1 | 0, 1 => -(3 / 5) | 0, 2 => -(3 / 5) | 0, 3 => m | 0, 4 => m
      | 1, 0 => -(3 / 5) | 1, 1 => -1 | 1, 2 => -(3 / 5) | 1, 3 => m | 1, 4 => m
      | 2, 0 => -(3 / 5) | 2, 1 => -(3 / 5) | 2, 2 => -1 | 2, 3 => m | 2, 4 => 0
      | 3, 0 => m | 3, 1 => m | 3, 2 => m | 3, 3 => -1 | 3, 4 => -(3 / 5)
      | 4, 0 => m | 4, 1 => m | 4, 2 => 0 | 4, 3 => -(3 / 5) | 4, 4 => -1
      | _, _ => 0 := by
  dsimp only
  fin_cases i <;> fin_cases j <;>
    · dsimp only
      simp only [finSumFinEquiv_32_symm_val, hopfWitness_B_entry]
      norm_num

private noncomputable def hopfB5Fun (m : ℝ) (i j : Fin 5) : ℝ :=
  match i.1, j.1 with
  | 0, 0 => -1 | 0, 1 => -(3 / 5) | 0, 2 => -(3 / 5) | 0, 3 => m | 0, 4 => m
  | 1, 0 => -(3 / 5) | 1, 1 => -1 | 1, 2 => -(3 / 5) | 1, 3 => m | 1, 4 => m
  | 2, 0 => -(3 / 5) | 2, 1 => -(3 / 5) | 2, 2 => -1 | 2, 3 => m | 2, 4 => 0
  | 3, 0 => m | 3, 1 => m | 3, 2 => m | 3, 3 => -1 | 3, 4 => -(3 / 5)
  | 4, 0 => m | 4, 1 => m | 4, 2 => 0 | 4, 3 => -(3 / 5) | 4, 4 => -1
  | _, _ => 0

private noncomputable def hopfEntryB5 (m : ℝ) (a b : ℕ) : ℝ :=
  match a, b with
  | 0, 0 => -1 | 0, 1 => -(3 / 5) | 0, 2 => -(3 / 5) | 0, 3 => m | 0, 4 => m
  | 1, 0 => -(3 / 5) | 1, 1 => -1 | 1, 2 => -(3 / 5) | 1, 3 => m | 1, 4 => m
  | 2, 0 => -(3 / 5) | 2, 1 => -(3 / 5) | 2, 2 => -1 | 2, 3 => m | 2, 4 => 0
  | 3, 0 => m | 3, 1 => m | 3, 2 => m | 3, 3 => -1 | 3, 4 => -(3 / 5)
  | 4, 0 => m | 4, 1 => m | 4, 2 => 0 | 4, 3 => -(3 / 5) | 4, 4 => -1
  | _, _ => 0

private def hopfEntryP (a b : ℕ) : ℝ :=
  match a, b with
  | 0, 0 => 1 | 0, 1 => 1
  | 1, 0 => -1 | 1, 1 => 1
  | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
  | _, _ => 0

private noncomputable def hopfEntryQ (x0 x2 x3 x4 m : ℝ) (a b : ℕ) : ℝ :=
  match a, b with
  | 0, 0 => -(8 / 5) * x0 | 0, 1 => -(3 / 5) * x0 | 0, 2 => m * x0 | 0, 3 => m * x0
  | 1, 0 => -(6 / 5) * x2 | 1, 1 => -x2 | 1, 2 => m * x2
  | 2, 0 => 2 * m * x3 | 2, 1 => m * x3 | 2, 2 => -x3 | 2, 3 => -(3 / 5) * x3
  | 3, 0 => 2 * m * x4 | 3, 2 => -(3 / 5) * x4 | 3, 3 => -x4
  | _, _ => 0

private lemma hopfConjugation_nat (x0 x2 x3 x4 m : ℝ) (i j : Fin 5) :
    let vx : Fin 5 → ℝ := ![x0, x0, x2, x3, x4]
    let vL : Fin 5 → Fin 5 → ℝ := fun a b ↦
      if a.1 = 0 ∧ b.1 = 0 then -(2 / 5) * x0
      else if 1 ≤ a.1 ∧ 1 ≤ b.1 then hopfEntryQ x0 x2 x3 x4 m (a.1 - 1) (b.1 - 1)
      else 0
    ∑ k : Fin 5, (vx i * hopfEntryB5 m i.1 k.1) * hopfEntryP k.1 j.1 =
      ∑ k : Fin 5, hopfEntryP i.1 k.1 * vL k j := by
  fin_cases i <;> fin_cases j <;>
    · dsimp only
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      norm_num [hopfEntryB5, hopfEntryP, hopfEntryQ]
      first | done | ring

private lemma hopfB5Fun_det (m : ℝ) :
    (Matrix.of (hopfB5Fun m)).det = -(4 / 3125) * hopfWitnessDenom m := by
  let B := Matrix.of (hopfB5Fun m)
  let Pinv : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j : Fin 5 ↦
      match i.1, j.1 with
      | 0, 0 => 1 / 2 | 0, 1 => -(1 / 2)
      | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
      | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
      | _, _ => 0
  let L₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -(2 / 5 : ℝ)
  let L₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j : Fin 4 ↦ hopfEntryQ 1 1 1 1 m i.1 j.1
  let L : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.reindex (finSumFinEquiv (m := 1) (n := 4)) (finSumFinEquiv (m := 1) (n := 4))
      (Matrix.fromBlocks L₁ 0 0 L₄)
  have hP_inv : hopfBasisP * Pinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;>
      · dsimp only [hopfBasisP, Pinv, Matrix.of_apply]
        norm_num [Matrix.one_apply]
  have hdet_P_ne : hopfBasisP.det ≠ 0 := by
    have h := congrArg Matrix.det hP_inv
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hB_entry : ∀ a b : Fin 5, B a b = 1 * hopfEntryB5 m a.1 b.1 := fun a b ↦ by
    dsimp only [B, Matrix.of_apply, hopfB5Fun, hopfEntryB5]; ring
  have hP_entry : ∀ a b : Fin 5, hopfBasisP a b = hopfEntryP a.1 b.1 := fun _ _ ↦ rfl
  have hL_entry : ∀ a b : Fin 5, L a b =
      if a.1 = 0 ∧ b.1 = 0 then -(2 / 5 : ℝ) * 1
      else if 1 ≤ a.1 ∧ 1 ≤ b.1 then hopfEntryQ 1 1 1 1 m (a.1 - 1) (b.1 - 1)
      else 0 := fun a b ↦ by
    dsimp only [L, L₁, L₄]
    rw [reindex_fromBlocks_1_4]
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    interval_cases a <;> interval_cases b <;>
      · simp only [hopfEntryQ, Matrix.of_apply]
        norm_num
  have hconj : B * hopfBasisP = hopfBasisP * L := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have h1 : (![1, 1, 1, 1, 1] : Fin 5 → ℝ) = fun _ ↦ 1 := by
      ext k; fin_cases k <;> rfl
    have hB' : ∀ a b : Fin 5, B a b = (![1, 1, 1, 1, 1] : Fin 5 → ℝ) a * hopfEntryB5 m a.1 b.1 :=
      fun a b ↦ by rw [h1, hB_entry]
    simp_rw [hB', hP_entry, hL_entry]
    exact hopfConjugation_nat 1 1 1 1 m i j
  have hdet_mul := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul] at hdet_mul
  have hdet_eq : B.det = L.det :=
    mul_right_cancel₀ hdet_P_ne (hdet_mul.trans (mul_comm hopfBasisP.det L.det))
  have hL_det : L.det = -(2 / 5 : ℝ) * L₄.det := by
    dsimp only [L]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
    rfl
  have hL₄_det : L₄.det = (2 / 625) * hopfWitnessDenom m := by
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [Matrix.det_fin_four_quartic_routh_hurwitz]
    dsimp only [L₄, Matrix.of_apply]
    simp only [hopfEntryQ, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hopfWitnessDenom]
    ring
  rw [hdet_eq, hL_det, hL₄_det]
  ring

private lemma hopfWitness_det_B (m : ℝ) :
    (bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m).det =
      -(4 / 3125) * hopfWitnessDenom m := by
  let B₅ : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m)
  have hB₅ : B₅ = Matrix.of (hopfB5Fun m) := by
    ext i j
    exact hopfWitness_B5_val m i j
  rw [← Matrix.det_reindex_self finSumFinEquiv
    (bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m)]
  change B₅.det = _
  rw [hB₅, hopfB5Fun_det]

private lemma hopfWitness_faceEquilibrium_eq {m : ℝ} (hD : hopfWitnessDenom m ≠ 0) :
    faceEquilibrium (bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m) ∅ =
      hopfWitnessVec m ∘ finSumFinEquiv := by
  have hdet_ne : (bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m).det ≠ 0 := by
    rw [hopfWitness_det_B]
    exact mul_ne_zero (by norm_num) hD
  have hunit :
      IsUnit (survivingMatrix (bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m) ∅) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine Ne.isUnit fun h0 ↦ hdet_ne ?_
    let e : (Fin 3 ⊕ Fin 2) ≃ {i : Fin 3 ⊕ Fin 2 // i ∉ (∅ : Finset (Fin 3 ⊕ Fin 2))} :=
      { toFun := fun i ↦ ⟨i, by simp⟩
        invFun := fun i ↦ i.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hre : Matrix.reindex e e (bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m) =
        survivingMatrix (bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m) ∅ := rfl
    rwa [← Matrix.det_reindex_self e, hre]
  symm
  refine eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hunit
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) ?_
  intro i _
  have heqv : ∃ k : Fin 5, i = finSumFinEquiv.symm k :=
    ⟨finSumFinEquiv i, (finSumFinEquiv.symm_apply_apply i).symm⟩
  rcases heqv with ⟨k, rfl⟩
  rw [Matrix.mulVec, dotProduct, ← finSumFinEquiv.symm.sum_comp, Fin.sum_univ_five]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, hopfWitness_B5_val]
  fin_cases k <;>
    · simp only [hopfWitnessVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]
      norm_num
      field_simp [hD]
      dsimp only [hopfWitnessDenom]
      ring

private lemma hopfWitness_charpoly_factor {m : ℝ} (hD : hopfWitnessDenom m ≠ 0) :
    (Dynamics.lotkaVolterraJacobian (uniformGrowth 3 2 1)
      (bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m)
      (faceEquilibrium (bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m) ∅)).charpoly =
    (X - C (-(2 / 5) * hopfWitnessVec m 0)) * (hopfBlockQ m).charpoly := by
  let B := bipartiteInteractionMatrix hopfWitnessAdj (3 / 5) m
  let x := hopfWitnessVec m
  have hx_eq := hopfWitness_faceEquilibrium_eq hD
  rw [hx_eq]
  let B₅ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.reindex finSumFinEquiv finSumFinEquiv B
  let J₅ : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Dynamics.lotkaVolterraJacobian (uniformGrowth 3 2 1) B (x ∘ finSumFinEquiv))
  let L₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -(2 / 5) * x 0
  let L₅ : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.reindex (finSumFinEquiv (m := 1) (n := 4)) (finSumFinEquiv (m := 1) (n := 4))
      (Matrix.fromBlocks L₁ 0 0 (hopfBlockQ m))
  have hP_det : hopfBasisP.det ≠ 0 := by
    let Pinv : Matrix (Fin 5) (Fin 5) ℝ :=
      Matrix.of fun i j : Fin 5 ↦
        match i.1, j.1 with
        | 0, 0 => 1 / 2 | 0, 1 => -(1 / 2)
        | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
        | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
        | _, _ => 0
    have hP_inv : hopfBasisP * Pinv = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;>
        · dsimp only [hopfBasisP, Pinv, Matrix.of_apply]
          norm_num [Matrix.one_apply]
    have hdet_mul := congrArg Matrix.det hP_inv
    rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
    exact left_ne_zero_of_mul_eq_one hdet_mul
  have hdet_B : B.det ≠ 0 := by
    rw [hopfWitness_det_B]; exact mul_ne_zero (by norm_num) hD
  have hunit : IsUnit (survivingMatrix B ∅) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine Ne.isUnit fun h0 ↦ hdet_B ?_
    let e : (Fin 3 ⊕ Fin 2) ≃ {i : Fin 3 ⊕ Fin 2 // i ∉ (∅ : Finset (Fin 3 ⊕ Fin 2))} :=
      { toFun := fun i ↦ ⟨i, by simp⟩, invFun := fun i ↦ i.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hre : Matrix.reindex e e B = survivingMatrix B ∅ := rfl
    rwa [← Matrix.det_reindex_self e, hre]
  have hx_mul : ∀ i : Fin 5, 1 + (B *ᵥ (x ∘ finSumFinEquiv)) (finSumFinEquiv.symm i) = 0 := by
    intro i
    rw [← hx_eq]
    exact one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit (by simp)
  have hJ₅_entry : ∀ i j : Fin 5, J₅ i j = x i * B₅ i j := by
    intro i j
    simp only [J₅, B₅, Matrix.reindex_apply, Matrix.submatrix_apply,
      Dynamics.lotkaVolterraJacobian_apply, uniformGrowth_apply, Function.comp_apply,
      Equiv.apply_symm_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have h0 := hx_mul i
      linarith
    · have hne : (finSumFinEquiv (m := 3) (n := 2)).symm i ≠
          (finSumFinEquiv (m := 3) (n := 2)).symm j :=
        fun h ↦ hij ((finSumFinEquiv (m := 3) (n := 2)).symm.injective h)
      simp [hne]
  have hx_vec : x = ![x 0, x 0, x 2, x 3, x 4] := by
    ext k; fin_cases k <;> rfl
  have hB₅_entry : ∀ i j : Fin 5, B₅ i j = hopfEntryB5 m i.1 j.1 :=
    hopfWitness_B5_val m
  have hP_entry : ∀ i j : Fin 5, hopfBasisP i j = hopfEntryP i.1 j.1 := fun _ _ ↦ rfl
  have hL₅_entry : ∀ a b : Fin 5, L₅ a b =
      if a.1 = 0 ∧ b.1 = 0 then -(2 / 5) * x 0
      else if 1 ≤ a.1 ∧ 1 ≤ b.1 then hopfEntryQ (x 0) (x 2) (x 3) (x 4) m (a.1 - 1) (b.1 - 1)
      else 0 := fun a b ↦ by
    dsimp only [L₅, L₁]
    rw [reindex_fromBlocks_1_4]
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    interval_cases a <;> interval_cases b <;> rfl
  have hconj : J₅ * hopfBasisP = hopfBasisP * L₅ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∀ k l : Fin 5, J₅ k l = ![x 0, x 0, x 2, x 3, x 4] k * hopfEntryB5 m k.1 l.1 :=
      fun k l ↦ by rw [hJ₅_entry, hB₅_entry, ← hx_vec]
    simp_rw [hL, hP_entry, hL₅_entry]
    exact hopfConjugation_nat (x 0) (x 2) (x 3) (x 4) m i j
  have hchar_J₅ : J₅.charpoly = L₅.charpoly :=
    Matrix.charpoly_eq_of_mul_eq_mul hP_det hconj
  have hchar_L₁ : L₁.charpoly = X - C (-(2 / 5) * x 0) := by
    rw [Matrix.charpoly, Matrix.det_fin_one]
    simp [L₁, Matrix.charmatrix_apply_eq]
  have hchar_L₅ : L₅.charpoly =
      (X - C (-(2 / 5) * hopfWitnessVec m 0)) * (hopfBlockQ m).charpoly := by
    dsimp only [L₅]
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, hchar_L₁]
  rw [← Matrix.charpoly_reindex finSumFinEquiv]
  change J₅.charpoly = _
  rw [hchar_J₅, hchar_L₅]

/-- **Concrete `3 × 2` witness of Hopf stabilization of an unfeasible equilibrium
(`np = 3, na = 2, A = [[1, 1], [1, 1], [1, 0]], c = 3 / 5`)**:
1. Throughout `m ∈ [3 / 4, 4 / 5]`, the coexistence equilibrium `x*(m) = faceEquilibrium (B m) ∅`
   is unfeasible (`x*(m)_{a₁} < 0`);
2. At `m = 3 / 4`, `x*(3 / 4)` is Routh–Hurwitz unstable (`¬ IsHurwitzStable`) with no
   purely imaginary eigenvalues;
3. At `m = 4 / 5`, `x*(4 / 5) = (15 / 4, 15 / 4, 10, 135 / 8, -25 / 8)` is Hurwitz stable,
   nonlinearly Lyapunov stable, and locally exponentially attracting despite having negative
   animal abundance `x*(4 / 5)_{a₁} = -25 / 8 < 0`;
4. There exists a Hopf bifurcation parameter `m_hopf ∈ (3 / 4, 4 / 5)` and frequency `ω ≠ 0`
   at which the Jacobian at the unfeasible equilibrium `x*(m_hopf)` has a purely imaginary
   eigenvalue `i * ω`. -/
theorem threeByTwo_hopf_stabilization_unfeasible_witness :
    let B : ℝ → Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
      bipartiteInteractionMatrix hopfWitnessAdj (3 / 5)
    IsMutualismAdjacency hopfWitnessAdj ∧
    (∀ m ∈ Set.Icc (3 / 4 : ℝ) (4 / 5),
      faceEquilibrium (B m) ∅ (Sum.inr 1) < 0) ∧
    ¬ (Dynamics.lotkaVolterraJacobian (uniformGrowth 3 2 1) (B (3 / 4))
      (faceEquilibrium (B (3 / 4)) ∅)).IsHurwitzStable ∧
    (Dynamics.lotkaVolterraJacobian (uniformGrowth 3 2 1) (B (4 / 5))
      (faceEquilibrium (B (4 / 5)) ∅)).IsHurwitzStable ∧
    ODE.IsLyapunovStable (lvNetField hopfWitnessAdj (3 / 5) (4 / 5) 1)
      (faceEquilibrium (B (4 / 5)) ∅) ∧
    ODE.IsLocallyAsymptoticallyStable (lvNetField hopfWitnessAdj (3 / 5) (4 / 5) 1)
      (faceEquilibrium (B (4 / 5)) ∅) ∧
    (∃ m_hopf ∈ Set.Ioo (3 / 4 : ℝ) (4 / 5), ∃ ω : ℝ, ω ≠ 0 ∧
      aeval (Complex.I * (ω : ℂ)) (Dynamics.lotkaVolterraJacobian (uniformGrowth 3 2 1)
        (B m_hopf) (faceEquilibrium (B m_hopf) ∅)).charpoly = 0) := by
  intro B
  have hAdj : IsMutualismAdjacency hopfWitnessAdj := fun i j ↦ by
    simp only [hopfWitnessAdj, Matrix.of_apply]
    split_ifs <;> simp
  have hD_ne : ∀ m ∈ Set.Icc (3 / 4 : ℝ) (4 / 5), hopfWitnessDenom m ≠ 0 := fun m hm ↦ by
    linarith [(hopfWitnessDenom_bounds hm).1]
  have hunfeas : ∀ m ∈ Set.Icc (3 / 4 : ℝ) (4 / 5),
      faceEquilibrium (B m) ∅ (Sum.inr 1) < 0 := fun m hm ↦ by
    dsimp only [B]
    rw [hopfWitness_faceEquilibrium_eq (hD_ne m hm)]
    have hidx : finSumFinEquiv (Sum.inr (1 : Fin 2)) = (4 : Fin 5) := rfl
    simp only [Function.comp_apply, hidx, (hopfWitnessVec_val m).2.2.2.2]
    obtain ⟨hD_le, _, _, _, hN4_ge⟩ := hopfWitnessDenom_bounds hm
    exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hD1 : hopfWitnessDenom (3 / 4) ≠ 0 := hD_ne (3 / 4) ⟨le_rfl, by norm_num⟩
  have hD2 : hopfWitnessDenom (4 / 5) ≠ 0 := hD_ne (4 / 5) ⟨by norm_num, le_rfl⟩
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hx1_vals : hopfWitnessVec (3 / 4) 0 = 6670 / 5119 ∧
      hopfWitnessVec (3 / 4) 2 = 34720 / 5119 ∧
      hopfWitnessVec (3 / 4) 3 = 50140 / 5119 ∧
      hopfWitnessVec (3 / 4) 4 = -(14960 / 5119) := by
    obtain ⟨h0, _, h2, h3, h4⟩ := hopfWitnessVec_val (3 / 4)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0]; norm_num [hopfWitnessDenom]
    · rw [h2]; norm_num [hopfWitnessDenom]
    · rw [h3]; norm_num [hopfWitnessDenom]
    · rw [h4]; norm_num [hopfWitnessDenom]
  let Q₁ := hopfBlockQ (3 / 4)
  have hQ₁_invs : Q₁.trace = -(80572 / 5119) ∧
      Q₁.principalMinorSum 2 = 77406531 / 26204161 ∧
      Q₁.principalMinorSum 3 = -(590419739488 / 134139100159) ∧
      Q₁.det = 2171358267232 / 134139100159 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.trace_fin_four]
      simp only [Q₁, hopfBlockQ_val, hx1_vals, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
      norm_num
    · rw [Matrix.principalMinorSum_two_fin_four]
      simp only [Q₁, hopfBlockQ_val, hx1_vals, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
      norm_num
    · rw [Matrix.principalMinorSum_three_fin_four]
      simp only [Q₁, hopfBlockQ_val, hx1_vals, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
      norm_num
    · rw [Matrix.det_fin_four_quartic_routh_hurwitz]
      simp only [Q₁, hopfBlockQ_val, hx1_vals, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
      norm_num
  have hQ₁_not_hurw : ¬ Q₁.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_four_iff_minimal]
    rintro ⟨_, _, _, hH⟩
    rw [hQ₁_invs.1, hQ₁_invs.2.1, hQ₁_invs.2.2.1, hQ₁_invs.2.2.2] at hH
    norm_num at hH
  have hJ1_not_hurw : ¬ (Dynamics.lotkaVolterraJacobian (uniformGrowth 3 2 1) (B (3 / 4))
      (faceEquilibrium (B (3 / 4)) ∅)).IsHurwitzStable := by
    intro hH
    apply hQ₁_not_hurw
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    apply Matrix.isHurwitzStable_iff.mp hH z
    dsimp only [B]
    rw [hopfWitness_charpoly_factor hD1, map_mul, hz, mul_zero]
  have hJ1_no_imag : ∀ ω : ℝ, aeval (Complex.I * (ω : ℂ))
      (Dynamics.lotkaVolterraJacobian (uniformGrowth 3 2 1) (B (3 / 4))
        (faceEquilibrium (B (3 / 4)) ∅)).charpoly ≠ 0 := by
    intro ω hz
    dsimp only [B] at hz
    rw [hopfWitness_charpoly_factor hD1, map_mul, mul_eq_zero] at hz
    rcases hz with hlin | hq
    · simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hlin
      have him := congrArg Complex.im hlin
      simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_add, Complex.coe_algebraMap] at him
      subst him
      rw [hx1_vals.1] at hlin
      norm_num at hlin
    · have hchar : Q₁.charpoly = X ^ 4 + C (-Q₁.trace) * X ^ 3 +
          C (Q₁.principalMinorSum 2) * X ^ 2 + C (-Q₁.principalMinorSum 3) * X + C Q₁.det := by
        rw [Matrix.charpoly_fin_four, map_neg, map_neg]; ring
      rw [show (hopfBlockQ (3 / 4)).charpoly = Q₁.charpoly from rfl, hchar] at hq
      refine quartic_no_imag_root_of_hopf_ne ?_ ?_ ω hq
      · rw [hQ₁_invs.2.2.2]; norm_num
      · rw [hQ₁_invs.1, hQ₁_invs.2.1, hQ₁_invs.2.2.1, hQ₁_invs.2.2.2]; norm_num
  have hx2_vals : hopfWitnessVec (4 / 5) 0 = 15 / 4 ∧
      hopfWitnessVec (4 / 5) 2 = 10 ∧
      hopfWitnessVec (4 / 5) 3 = 135 / 8 ∧
      hopfWitnessVec (4 / 5) 4 = -(25 / 8) := by
    obtain ⟨h0, _, h2, h3, h4⟩ := hopfWitnessVec_val (4 / 5)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0]; norm_num [hopfWitnessDenom]
    · rw [h2]; norm_num [hopfWitnessDenom]
    · rw [h3]; norm_num [hopfWitnessDenom]
    · rw [h4]; norm_num [hopfWitnessDenom]
  let Q₂ := hopfBlockQ (4 / 5)
  have hQ₂_invs : Q₂.trace = -(119 / 4) ∧
      Q₂.principalMinorSum 2 = 181 / 4 ∧
      Q₂.principalMinorSum 3 = -(471 / 4) ∧
      Q₂.det = 405 / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.trace_fin_four]
      simp only [Q₂, hopfBlockQ_val, hx2_vals, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
      norm_num
    · rw [Matrix.principalMinorSum_two_fin_four]
      simp only [Q₂, hopfBlockQ_val, hx2_vals, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
      norm_num
    · rw [Matrix.principalMinorSum_three_fin_four]
      simp only [Q₂, hopfBlockQ_val, hx2_vals, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
      norm_num
    · rw [Matrix.det_fin_four_quartic_routh_hurwitz]
      simp only [Q₂, hopfBlockQ_val, hx2_vals, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
      norm_num
  have hQ₂_hurw : Q₂.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_four_iff_minimal]
    rw [hQ₂_invs.1, hQ₂_invs.2.1, hQ₂_invs.2.2.1, hQ₂_invs.2.2.2]
    norm_num
  have hJ2_hurw : (Dynamics.lotkaVolterraJacobian (uniformGrowth 3 2 1) (B (4 / 5))
      (faceEquilibrium (B (4 / 5)) ∅)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    dsimp only [B] at hz
    rw [hopfWitness_charpoly_factor hD2, map_mul, mul_eq_zero] at hz
    rcases hz with hlin | hq
    · simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hlin
      have hre := congrArg Complex.re hlin
      simp only [Complex.coe_algebraMap, Complex.ofReal_re] at hre
      rw [hre, hx2_vals.1]
      norm_num
    · exact Matrix.isHurwitzStable_iff.mp hQ₂_hurw z hq
  have hunit2 : IsUnit (survivingMatrix (B (4 / 5)) ∅) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine Ne.isUnit fun h0 ↦ ?_
    let e : (Fin 3 ⊕ Fin 2) ≃ {i : Fin 3 ⊕ Fin 2 // i ∉ (∅ : Finset (Fin 3 ⊕ Fin 2))} :=
      { toFun := fun i ↦ ⟨i, by simp⟩, invFun := fun i ↦ i.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hre : Matrix.reindex e e (B (4 / 5)) = survivingMatrix (B (4 / 5)) ∅ := rfl
    have hdetB : (B (4 / 5)).det ≠ 0 := by
      dsimp only [B]
      rw [hopfWitness_det_B]; exact mul_ne_zero (by norm_num) hD2
    exact hdetB (by rwa [← Matrix.det_reindex_self e, hre])
  have hJ2_loc : ODE.IsLocallyAsymptoticallyStable (lvNetField hopfWitnessAdj (3 / 5) (4 / 5) 1)
      (faceEquilibrium (B (4 / 5)) ∅) :=
    Dynamics.isLocallyAsymptoticallyStable_lotkaVolterraField_of_isHurwitzStable
      ((Dynamics.isLotkaVolterraEquilibrium_iff).mp
        (isLotkaVolterraEquilibrium_faceEquilibrium_of_isUnit hunit2)) hJ2_hurw
  have hJ2_lya : ODE.IsLyapunovStable (lvNetField hopfWitnessAdj (3 / 5) (4 / 5) 1)
      (faceEquilibrium (B (4 / 5)) ∅) := hJ2_loc.isLyapunovStable
  let M : ℝ → Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ := fun m ↦
    Dynamics.lotkaVolterraJacobian (uniformGrowth 3 2 1) (B m) (faceEquilibrium (B m) ∅)
  have hB_cont : ContinuousOn B (Set.Icc (3 / 4 : ℝ) (4 / 5)) :=
    (continuous_bipartiteInteractionMatrix hopfWitnessAdj (3 / 5)).continuousOn
  have hunit_all : ∀ m ∈ Set.Icc (3 / 4 : ℝ) (4 / 5), IsUnit (survivingMatrix (B m) ∅) := by
    intro m hm
    rw [Matrix.isUnit_iff_isUnit_det]
    refine Ne.isUnit fun h0 ↦ ?_
    let e : (Fin 3 ⊕ Fin 2) ≃ {i : Fin 3 ⊕ Fin 2 // i ∉ (∅ : Finset (Fin 3 ⊕ Fin 2))} :=
      { toFun := fun i ↦ ⟨i, by simp⟩, invFun := fun i ↦ i.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hre : Matrix.reindex e e (B m) = survivingMatrix (B m) ∅ := rfl
    have hdetB : (B m).det ≠ 0 := by
      dsimp only [B]
      rw [hopfWitness_det_B]; exact mul_ne_zero (by norm_num) (hD_ne m hm)
    exact hdetB (by rwa [← Matrix.det_reindex_self e, hre])
  have hx_cont := continuousOn_faceEquilibrium hB_cont hunit_all
  have hM_entry_cont : ∀ i j, ContinuousOn (fun m ↦ M m i j) (Set.Icc (3 / 4 : ℝ) (4 / 5)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have heq : (fun m ↦ M m i i) = fun m ↦
          (1 + (B m *ᵥ faceEquilibrium (B m) ∅) i) + faceEquilibrium (B m) ∅ i * B m i i := by
        ext m; dsimp only [M]; simp [Dynamics.lotkaVolterraJacobian_apply]; ring
      rw [heq]
      have hmv_cont : ContinuousOn (fun m ↦ (B m *ᵥ faceEquilibrium (B m) ∅) i)
          (Set.Icc (3 / 4 : ℝ) (4 / 5)) := by
        have hsum_eq : (fun m ↦ (B m *ᵥ faceEquilibrium (B m) ∅) i) =
            fun m ↦ ∑ k : Fin 3 ⊕ Fin 2, B m i k * faceEquilibrium (B m) ∅ k := rfl
        rw [hsum_eq]
        classical
        have hind : ∀ s : Finset (Fin 3 ⊕ Fin 2),
            ContinuousOn (fun m ↦ ∑ k ∈ s, B m i k * faceEquilibrium (B m) ∅ k)
              (Set.Icc (3 / 4 : ℝ) (4 / 5)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert a s ha ih =>
            have hstep :
                (fun m ↦ ∑ k ∈ insert a s, B m i k * faceEquilibrium (B m) ∅ k) =
                fun m ↦ B m i a * faceEquilibrium (B m) ∅ a +
                  ∑ k ∈ s, B m i k * faceEquilibrium (B m) ∅ k := by
              ext m; exact Finset.sum_insert ha
            rw [hstep]
            exact (((continuous_apply a).comp_continuousOn
              ((continuous_apply i).comp_continuousOn hB_cont)).mul
              ((continuous_apply a).comp_continuousOn hx_cont)).add ih
        exact hind Finset.univ
      exact (continuousOn_const.add hmv_cont).add
        (((continuous_apply i).comp_continuousOn hx_cont).mul
          ((continuous_apply i).comp_continuousOn
            ((continuous_apply i).comp_continuousOn hB_cont)))
    · have heq : (fun m ↦ M m i j) = fun m ↦ faceEquilibrium (B m) ∅ i * B m i j := by
        ext m; dsimp only [M]; simp [Dynamics.lotkaVolterraJacobian_apply, hij]
      rw [heq]
      exact ((continuous_apply i).comp_continuousOn hx_cont).mul
        ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hB_cont))
  have hM_cont : ContinuousOn M (Set.Icc (3 / 4 : ℝ) (4 / 5)) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.mp (hM_entry_cont i j))
  have hdet_M : ∀ m ∈ Set.Icc (3 / 4 : ℝ) (4 / 5), (M m).det ≠ 0 := by
    intro m hm hdet0
    rcases (det_lvNetJacobian_faceEquilibrium_eq_zero_iff (hunit_all m hm)).mp hdet0 with
      ⟨_, hi, _⟩ | ⟨i, _, hx0⟩
    · exact (Finset.notMem_empty _ hi).elim
    · dsimp only [B] at hx0
      rw [hopfWitness_faceEquilibrium_eq (hD_ne m hm)] at hx0
      obtain ⟨hD_le, hN0_le, hN2_le, hN3_le, hN4_ge⟩ := hopfWitnessDenom_bounds hm
      have heqv : ∃ k : Fin 5, i = finSumFinEquiv.symm k :=
        ⟨finSumFinEquiv i, (finSumFinEquiv.symm_apply_apply i).symm⟩
      rcases heqv with ⟨k, rfl⟩
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hx0
      obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := hopfWitnessVec_val m
      fin_cases k
      · dsimp only at hx0; simp only [Fin.zero_eta] at hx0
        rw [hv0, div_eq_zero_iff] at hx0; rcases hx0 with hnum | hden <;> linarith
      · dsimp only at hx0; simp only [Fin.mk_one] at hx0
        rw [hv1, div_eq_zero_iff] at hx0; rcases hx0 with hnum | hden <;> linarith
      · dsimp only at hx0; simp only [Fin.reduceFinMk] at hx0
        rw [hv2, div_eq_zero_iff] at hx0; rcases hx0 with hnum | hden <;> linarith
      · dsimp only at hx0; simp only [Fin.reduceFinMk] at hx0
        rw [hv3, div_eq_zero_iff] at hx0; rcases hx0 with hnum | hden <;> linarith
      · dsimp only at hx0; simp only [Fin.reduceFinMk] at hx0
        rw [hv4, div_eq_zero_iff] at hx0; rcases hx0 with hnum | hden <;> linarith
  obtain ⟨_, hioo⟩ := exists_imag_axis_root_of_hurwitz_transition
    (by norm_num : (3 / 4 : ℝ) < 4 / 5) hM_cont hJ1_not_hurw hJ2_hurw hdet_M
  exact ⟨hAdj, hunfeas, hJ1_not_hurw, hJ2_hurw, hJ2_lya, hJ2_loc, hioo hJ1_no_imag⟩

end ThreeByTwoHopfWitness

end Papers.arxiv_2406_06897
