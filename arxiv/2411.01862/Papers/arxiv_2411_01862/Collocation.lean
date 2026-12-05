

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Collocation method for a
   functional equation arising in behavioral sciences", arXiv:2411.01862,
   https://arxiv.org/abs/2411.01862, DOI: https://doi.org/10.1016/j.cam.2024.116343. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01862.Basic
public import Papers.arxiv_2411_01862.Projection

/-!
# Piecewise-Linear Collocation Scheme, Remark 1 Solvability, and Convergence Part 1

Formalizes the piecewise-linear collocation method on the uniform grid `x_i = i / n` (`0 ≤ i ≤ n`)
of `[0, 1]` for the nonlocal behavioral-science functional equation `u = T u + f`, its equivalent
`2n` algebraic system, unconditional solvability (resolving Remark 1), and Part 1 of the
convergence theorem (Lipschitz-norm error estimate and `C^1`/`C^2` convergence).

## Main declarations

* `Papers.arxiv_2411_01862.IsPiecewiseLinearOnMesh`,
  `Papers.arxiv_2411_01862.isPiecewiseLinearOnMesh_def`,
  `Papers.arxiv_2411_01862.isPiecewiseLinearOnMesh_iff`,
  `Papers.arxiv_2411_01862.isPiecewiseLinearOnMesh_p1Interp01`,
  `Papers.arxiv_2411_01862.p1Interp01_eq_self_iff_isPiecewiseLinearOnMesh`,
  `Papers.arxiv_2411_01862.isPiecewiseLinearOnMesh_iff_exists_H01Icc`,
  `Papers.arxiv_2411_01862.isPiecewiseLinearOnMesh_iff_existsUnique_H01Icc`:
  continuous piecewise-linear mesh functions and equivalence with the range of `p1Interp01`.
* `Papers.arxiv_2411_01862.IsCollocationSol`, `Papers.arxiv_2411_01862.isCollocationSol_def`,
  `Papers.arxiv_2411_01862.isCollocationSol_iff`,
  `Papers.arxiv_2411_01862.isCollocationSol_at_all_nodes`,
  `Papers.arxiv_2411_01862.isCollocationSol_iff_fixedPoint`:
  collocation scheme characterization and equivalence with `w = p1Interp01 n hn (opT c w + c.f)`.
* `Papers.arxiv_2411_01862.IsMeshCoeffContinuous`, `Papers.arxiv_2411_01862.meshAffineFun`,
  `Papers.arxiv_2411_01862.meshAffineFun_eq_on_cell`,
  `Papers.arxiv_2411_01862.continuous_meshAffineFun`,
  `Papers.arxiv_2411_01862.meshCoeffA`, `Papers.arxiv_2411_01862.meshCoeffB`,
  `Papers.arxiv_2411_01862.IsAlgebraicSystemSol`,
  `Papers.arxiv_2411_01862.isAlgebraicSystemSol_iff_isCollocationSol`,
  `Papers.arxiv_2411_01862.collocEquivAlgebraicSystem`:
  the explicit `2n` algebraic system and its bijective correspondence with collocation solutions.
* `Papers.arxiv_2411_01862.projOpT`, `Papers.arxiv_2411_01862.opNorm_projOpT_le`,
  `Papers.arxiv_2411_01862.opNorm_projOpT_lt_one`,
  `Papers.arxiv_2411_01862.contractingWith_projOpT_add`,
  `Papers.arxiv_2411_01862.collocSol`, `Papers.arxiv_2411_01862.collocSol_spec`,
  `Papers.arxiv_2411_01862.collocSol_unique`, `Papers.arxiv_2411_01862.collocSol_eq_invOneSub`,
  `Papers.arxiv_2411_01862.existsUnique_collocSol`,
  `Papers.arxiv_2411_01862.isCollocationSol_collocSol`,
  `Papers.arxiv_2411_01862.existsUnique_isCollocationSol`,
  `Papers.arxiv_2411_01862.existsUnique_isAlgebraicSystemSol`,
  `Papers.arxiv_2411_01862.meshAffineFun_eq_collocSol_of_isAlgebraicSystemSol`:
  unconditional existence and uniqueness of the collocation and `2n` algebraic solutions for all
  `n ≥ 1` under `(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) < 1`.
* `Papers.arxiv_2411_01862.id_sub_projOpT_exactSol_sub_collocSol`,
  `Papers.arxiv_2411_01862.exactSol_sub_collocSol_eq_invOneSub`,
  `Papers.arxiv_2411_01862.exactSol_sub_collocSol_eq_tsum`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_le_opNorm`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_le`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_of_isCollocationSol`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_of_isAlgebraicSystemSol`,
  `Papers.arxiv_2411_01862.tendsto_collocSol_of_contDiffOn`,
  `Papers.arxiv_2411_01862.tendsto_collocSol_continuousMap_of_contDiffOn`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_le_of_contDiffOn`:
  projection error identity, geometric-series representation, Lipschitz-norm convergence bound,
  `C^1` convergence in `H_0^1[0, 1]` and `C([0, 1], ℝ)`, and `O(1 / n)` `C^2` error estimate.

## Source correspondence

`collocation_clean2.tex`, Section 3:
* Eq. (9): `Papers.arxiv_2411_01862.IsPiecewiseLinearOnMesh`,
  `Papers.arxiv_2411_01862.IsCollocationSol`.
* Eq. (10): `Papers.arxiv_2411_01862.IsMeshCoeffContinuous`,
  `Papers.arxiv_2411_01862.meshAffineFun`, `Papers.arxiv_2411_01862.IsAlgebraicSystemSol`,
  `Papers.arxiv_2411_01862.collocEquivAlgebraicSystem`.
* Remark 1 (lines 248–250): resolved unconditionally by
  `Papers.arxiv_2411_01862.existsUnique_isCollocationSol` and
  `Papers.arxiv_2411_01862.existsUnique_isAlgebraicSystemSol`.
* Theorem 2 (Part 1, lines 365–369):
  `Papers.arxiv_2411_01862.id_sub_projOpT_exactSol_sub_collocSol`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_le_opNorm`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_le`.
-/

@[expose] public section

open scoped NNReal Topology

namespace Papers.arxiv_2411_01862

/-! ### Piecewise-linear continuous functions and collocation predicate -/

/-- A function `u : [0, 1] → ℝ` is continuous and piecewise linear on the uniform mesh
`x_i = i / n` (`0 ≤ i ≤ n`) if `u` is continuous and affine on each subinterval `[x_k, x_{k+1}]`. -/
def IsPiecewiseLinearOnMesh (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) : Prop :=
  Continuous u ∧
    ∀ k : Fin n, ∃ a b : ℝ,
      ∀ x : Icc01, (p1Node01 n hn k.castSucc : ℝ) ≤ (x : ℝ) →
        (x : ℝ) ≤ (p1Node01 n hn k.succ : ℝ) → u x = a * (x : ℝ) + b

/-- Definitional formula for `IsPiecewiseLinearOnMesh`. -/
theorem isPiecewiseLinearOnMesh_def (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) :
    IsPiecewiseLinearOnMesh n hn u =
      (Continuous u ∧ ∀ k : Fin n, ∃ a b : ℝ,
        ∀ x : Icc01, (p1Node01 n hn k.castSucc : ℝ) ≤ (x : ℝ) →
          (x : ℝ) ≤ (p1Node01 n hn k.succ : ℝ) → u x = a * (x : ℝ) + b) := rfl

/-- Characterization of `IsPiecewiseLinearOnMesh`. -/
theorem isPiecewiseLinearOnMesh_iff (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) :
    IsPiecewiseLinearOnMesh n hn u ↔
      Continuous u ∧ ∀ k : Fin n, ∃ a b : ℝ,
        ∀ x : Icc01, (p1Node01 n hn k.castSucc : ℝ) ≤ (x : ℝ) →
          (x : ℝ) ≤ (p1Node01 n hn k.succ : ℝ) → u x = a * (x : ℝ) + b := Iff.rfl

/-- Cell-wise slope `a_k` recovered from nodal values of `u` on `[x_k, x_{k+1}]`. -/
noncomputable def meshCoeffA (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) (k : Fin n) : ℝ :=
  (n : ℝ) * (u (p1Node01 n hn k.succ) - u (p1Node01 n hn k.castSucc))

/-- Definitional formula for `meshCoeffA`. -/
theorem meshCoeffA_def (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) (k : Fin n) :
    meshCoeffA n hn u k =
      (n : ℝ) * (u (p1Node01 n hn k.succ) - u (p1Node01 n hn k.castSucc)) := rfl

/-- Cell-wise intercept `b_k` recovered from nodal values of `u` on `[x_k, x_{k+1}]`. -/
noncomputable def meshCoeffB (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) (k : Fin n) : ℝ :=
  (n : ℝ) * ((p1Node01 n hn k.succ : ℝ) * u (p1Node01 n hn k.castSucc) -
    (p1Node01 n hn k.castSucc : ℝ) * u (p1Node01 n hn k.succ))

/-- Definitional formula for `meshCoeffB`. -/
theorem meshCoeffB_def (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) (k : Fin n) :
    meshCoeffB n hn u k =
      (n : ℝ) * ((p1Node01 n hn k.succ : ℝ) * u (p1Node01 n hn k.castSucc) -
        (p1Node01 n hn k.castSucc : ℝ) * u (p1Node01 n hn k.succ)) := rfl

private lemma meshCoeff_linear_eq (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) (k : Fin n) (x : ℝ) :
    meshCoeffA n hn u k * x + meshCoeffB n hn u k =
      (n : ℝ) * ((x - (p1Node01 n hn k.castSucc : ℝ)) * u (p1Node01 n hn k.succ) +
        ((p1Node01 n hn k.succ : ℝ) - x) * u (p1Node01 n hn k.castSucc)) := by
  rw [meshCoeffA_def, meshCoeffB_def]
  ring

private lemma meshCoeff_eval_castSucc (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) (k : Fin n) :
    meshCoeffA n hn u k * (p1Node01 n hn k.castSucc : ℝ) + meshCoeffB n hn u k =
      u (p1Node01 n hn k.castSucc) := by
  rw [meshCoeff_linear_eq, sub_self, zero_mul, zero_add, p1Node01_succ_sub_castSucc, ← mul_assoc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

private lemma meshCoeff_eval_succ (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) (k : Fin n) :
    meshCoeffA n hn u k * (p1Node01 n hn k.succ : ℝ) + meshCoeffB n hn u k =
      u (p1Node01 n hn k.succ) := by
  rw [meshCoeff_linear_eq, sub_self, zero_mul, add_zero, p1Node01_succ_sub_castSucc, ← mul_assoc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

private lemma p1InterpCLM_eq_meshCoeff_on_cell (n : ℕ) (hn : 0 < n) (v : C(Icc01, ℝ))
    (k : Fin n) {x : Icc01} (hx1 : (p1Node01 n hn k.castSucc : ℝ) ≤ (x : ℝ))
    (hx2 : (x : ℝ) ≤ (p1Node01 n hn k.succ : ℝ)) :
    FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v x =
      meshCoeffA n hn v k * (x : ℝ) + meshCoeffB n hn v k := by
  have hx1' : (FiniteElement.p1Node 0 1 zero_lt_one n hn k.castSucc : ℝ) ≤ (x : ℝ) := by
    rwa [← p1Node01_def]
  have hx2' : (x : ℝ) ≤ (FiniteElement.p1Node 0 1 zero_lt_one n hn k.succ : ℝ) := by
    rwa [← p1Node01_def]
  rw [FiniteElement.p1InterpCLM_eq_lineMap 0 1 zero_lt_one n hn v k hx1' hx2',
    AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul, ← p1Node01_def, ← p1Node01_def]
  have hstep_pos : 0 < FiniteElement.p1Step 0 1 n := FiniteElement.p1Step_pos zero_lt_one hn
  have hstep_eq : FiniteElement.p1Step 0 1 n = 1 / (n : ℝ) := by
    rw [← p1Node01_succ_sub_castSucc n hn k, p1Node01_def, p1Node01_def,
      FiniteElement.coe_p1Node_succ_sub_castSucc]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hstep_eq, meshCoeff_linear_eq]
  have h1sub : 1 - ((x : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) / (1 / (n : ℝ)) =
      ((p1Node01 n hn k.succ : ℝ) - (x : ℝ)) * (n : ℝ) := by
    have hmul : ((p1Node01 n hn k.succ : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) * n = 1 := by
      rw [p1Node01_succ_sub_castSucc, one_div_mul_cancel hn0]
    field_simp [hn0]
    linarith
  rw [h1sub]
  field_simp [hn0]
  ring

/-- Every `P₁` nodal interpolant `p1Interp01 n hn v` is continuous and piecewise linear on the
uniform mesh. -/
theorem isPiecewiseLinearOnMesh_p1Interp01 (n : ℕ) (hn : 0 < n) (v : H01Icc) :
    IsPiecewiseLinearOnMesh n hn (p1Interp01 n hn v) := by
  refine ⟨(p1Interp01 n hn v).continuous, fun k ↦
    ⟨meshCoeffA n hn v k, meshCoeffB n hn v k, fun x hx1 hx2 ↦ ?_⟩⟩
  rw [p1Interp01_eq_cell_formula n hn v k hx1 hx2, meshCoeff_linear_eq]

private lemma eq_p1InterpCLM_of_isPiecewiseLinearOnMesh (n : ℕ) (hn : 0 < n) {u : Icc01 → ℝ}
    (hu : IsPiecewiseLinearOnMesh n hn u) (x : Icc01) :
    u x = FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn ⟨u, hu.1⟩ x := by
  obtain ⟨k, hx1, hx2⟩ := FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn x
  rw [← p1Node01_def] at hx1 hx2
  obtain ⟨a, b, hab⟩ := hu.2 k
  let uMap : C(Icc01, ℝ) := ⟨u, hu.1⟩
  have hlt : (p1Node01 n hn k.castSucc : ℝ) < (p1Node01 n hn k.succ : ℝ) :=
    strictMono_p1Node01 n hn Fin.castSucc_lt_succ
  have hux : u x = a * (x : ℝ) + b := hab x hx1 hx2
  have hux0 : u (p1Node01 n hn k.castSucc) = a * (p1Node01 n hn k.castSucc : ℝ) + b :=
    hab (p1Node01 n hn k.castSucc) le_rfl hlt.le
  have hux1 : u (p1Node01 n hn k.succ) = a * (p1Node01 n hn k.succ : ℝ) + b :=
    hab (p1Node01 n hn k.succ) hlt.le le_rfl
  change u x = FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn uMap x
  rw [p1InterpCLM_eq_meshCoeff_on_cell n hn uMap k hx1 hx2, meshCoeff_linear_eq]
  change _ = (n : ℝ) * (((x : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) * u (p1Node01 n hn k.succ) +
    ((p1Node01 n hn k.succ : ℝ) - (x : ℝ)) * u (p1Node01 n hn k.castSucc))
  rw [hux, hux0, hux1]
  have hmul : ((p1Node01 n hn k.succ : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) * n = 1 := by
    rw [p1Node01_succ_sub_castSucc, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')]
  calc a * (x : ℝ) + b
      = (a * (x : ℝ) + b) * (((p1Node01 n hn k.succ : ℝ) -
          (p1Node01 n hn k.castSucc : ℝ)) * n) := by rw [hmul, mul_one]
    _ = (n : ℝ) * (((x : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) *
          (a * (p1Node01 n hn k.succ : ℝ) + b) +
        ((p1Node01 n hn k.succ : ℝ) - (x : ℝ)) *
          (a * (p1Node01 n hn k.castSucc : ℝ) + b)) := by ring

private lemma H01Icc.sum_apply {ι : Type*} (s : Finset ι) (f : ι → H01Icc) (x : Icc01) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, H01Icc.add_apply, ih]

/-- An element `w : H_0^1[0, 1]` is fixed by `p1Interp01 n hn` iff it is piecewise linear on the
uniform mesh. -/
theorem p1Interp01_eq_self_iff_isPiecewiseLinearOnMesh (n : ℕ) (hn : 0 < n) (w : H01Icc) :
    p1Interp01 n hn w = w ↔ IsPiecewiseLinearOnMesh n hn w := by
  constructor
  · intro hw
    rw [← hw]
    exact isPiecewiseLinearOnMesh_p1Interp01 n hn w
  · intro hw
    ext x
    rw [p1Interp01_apply]
    have hmap : w.toContinuousMap = ⟨w, hw.1⟩ := ContinuousMap.ext fun y ↦ w.toContinuousMap_apply y
    rw [hmap]
    exact (eq_p1InterpCLM_of_isPiecewiseLinearOnMesh n hn hw x).symm

/-- A function `u : [0, 1] → ℝ` is continuous, piecewise linear on the uniform mesh, and vanishes
at both endpoints iff it comes from a `w ∈ H_0^1[0, 1]` fixed by `p1Interp01 n hn`. -/
theorem isPiecewiseLinearOnMesh_iff_exists_H01Icc (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) :
    (IsPiecewiseLinearOnMesh n hn u ∧ u pt0 = 0 ∧ u pt1 = 0) ↔
      ∃ w : H01Icc, (w : Icc01 → ℝ) = u ∧ p1Interp01 n hn w = w := by
  constructor
  · rintro ⟨hu, hu0, hu1⟩
    let w : H01Icc :=
      ∑ i : Fin (n + 1),
        if h : 0 < i.val ∧ i.val < n then
          u (p1Node01 n hn i) • p1Hat01Fun n hn i h.1 h.2
        else 0
    have hwu : (w : Icc01 → ℝ) = u := by
      ext x
      rw [H01Icc.sum_apply]
      have hterm : ∀ i : Fin (n + 1),
          (if h : 0 < i.val ∧ i.val < n then
              u (p1Node01 n hn i) • p1Hat01Fun n hn i h.1 h.2 else 0) x =
            u (p1Node01 n hn i) * FiniteElement.p1HatFun 0 1 zero_lt_one n hn i x := by
        intro i
        by_cases h : 0 < i.val ∧ i.val < n
        · rw [dite_eq_left h, H01Icc.smul_apply, p1Hat01Fun_apply]
        · rw [dite_eq_right h, H01Icc.zero_apply]
          have hi_val : i.val = 0 ∨ i.val = n := by omega
          rcases hi_val with hi0 | hin
          · have hi_eq : i = 0 := Fin.ext hi0
            rw [hi_eq, p1Node01_zero, hu0, zero_mul]
          · have hi_eq : i = Fin.last n := Fin.ext (by simpa [Fin.val_last] using hin)
            rw [hi_eq, p1Node01_last, hu1, zero_mul]
      simp_rw [hterm]
      change ∑ i : Fin (n + 1),
          (⟨u, hu.1⟩ : C(Icc01, ℝ)) (FiniteElement.p1Node 0 1 zero_lt_one n hn i) *
            FiniteElement.p1HatFun 0 1 zero_lt_one n hn i x = u x
      rw [← FiniteElement.p1InterpCLM_apply_eval 0 1 zero_lt_one n hn ⟨u, hu.1⟩ x]
      exact (eq_p1InterpCLM_of_isPiecewiseLinearOnMesh n hn hu x).symm
    refine ⟨w, hwu, (p1Interp01_eq_self_iff_isPiecewiseLinearOnMesh n hn w).mpr ?_⟩
    simpa only [hwu] using hu
  · rintro ⟨w, rfl, hw⟩
    refine ⟨?_, w.apply_pt0, w.apply_pt1⟩
    exact (p1Interp01_eq_self_iff_isPiecewiseLinearOnMesh n hn w).mp hw

/-- Unique `H_0^1[0, 1]` correspondence for continuous piecewise-linear mesh functions vanishing at
both endpoints. -/
theorem isPiecewiseLinearOnMesh_iff_existsUnique_H01Icc (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) :
    (IsPiecewiseLinearOnMesh n hn u ∧ u pt0 = 0 ∧ u pt1 = 0) ↔
      ∃! w : H01Icc, (w : Icc01 → ℝ) = u ∧ p1Interp01 n hn w = w := by
  rw [isPiecewiseLinearOnMesh_iff_exists_H01Icc]
  constructor
  · rintro ⟨w, hwu, hw⟩
    refine ⟨w, ⟨hwu, hw⟩, fun w' ⟨hwu', _⟩ ↦ H01Icc.ext fun x ↦ ?_⟩
    rw [congrFun hwu' x, congrFun hwu x]
  · rintro ⟨w, ⟨hwu, hw⟩, _⟩
    exact ⟨w, hwu, hw⟩

/-- Predicate characterizing a continuous piecewise-linear collocation solution on the uniform
mesh `x_i = i / n`. -/
def IsCollocationSol (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) : Prop :=
  IsPiecewiseLinearOnMesh n hn u ∧ u pt0 = 0 ∧ u pt1 = 0 ∧
    ∀ i : Fin (n + 1), 0 < i.val → i.val < n →
      u (p1Node01 n hn i) = opTMap c u (p1Node01 n hn i) + c.f (p1Node01 n hn i)

/-- Definitional formula for `IsCollocationSol`. -/
theorem isCollocationSol_def (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) :
    IsCollocationSol c n hn u =
      (IsPiecewiseLinearOnMesh n hn u ∧ u pt0 = 0 ∧ u pt1 = 0 ∧
        ∀ i : Fin (n + 1), 0 < i.val → i.val < n →
          u (p1Node01 n hn i) = opTMap c u (p1Node01 n hn i) + c.f (p1Node01 n hn i)) := rfl

/-- Characterization of `IsCollocationSol`. -/
theorem isCollocationSol_iff (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) :
    IsCollocationSol c n hn u ↔
      IsPiecewiseLinearOnMesh n hn u ∧ u pt0 = 0 ∧ u pt1 = 0 ∧
        ∀ i : Fin (n + 1), 0 < i.val → i.val < n →
          u (p1Node01 n hn i) = opTMap c u (p1Node01 n hn i) + c.f (p1Node01 n hn i) := Iff.rfl

/-- A collocation solution satisfies the functional equation `u(x_i) = T u(x_i) + f(x_i)` at every
mesh node `x_i` (`0 ≤ i ≤ n`), including the endpoints. -/
theorem isCollocationSol_at_all_nodes {c : AdmissibleCoeffs} {n : ℕ} {hn : 0 < n}
    {u : Icc01 → ℝ} (hu : IsCollocationSol c n hn u) (i : Fin (n + 1)) :
    u (p1Node01 n hn i) = opTMap c u (p1Node01 n hn i) + c.f (p1Node01 n hn i) := by
  by_cases hi0 : 0 < i.val
  · by_cases hin : i.val < n
    · exact hu.2.2.2 i hi0 hin
    · have hi_eq : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hi_eq, p1Node01_last, hu.2.2.1, opTMap_def, c.phi_one, c.phi1Val_pt1, hu.2.2.1,
        c.f.apply_pt1]
      ring
  · have hi_eq : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [hi_eq, p1Node01_zero, hu.2.1, opTMap_def, c.phi_zero, c.phi2Val_pt0, hu.2.1,
      c.f.apply_pt0]
    ring

/-- Equivalence between `IsCollocationSol c n hn u` and the projected fixed-point equation
`w = p1Interp01 n hn (opT c w + c.f)` in `H_0^1[0, 1]`. -/
theorem isCollocationSol_iff_fixedPoint (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n)
    (u : Icc01 → ℝ) :
    IsCollocationSol c n hn u ↔
      ∃ w : H01Icc, (w : Icc01 → ℝ) = u ∧ w = p1Interp01 n hn (opT c w + c.f) := by
  constructor
  · intro hu
    obtain ⟨w, hwu, hw_interp⟩ :=
      (isPiecewiseLinearOnMesh_iff_exists_H01Icc n hn u).mp ⟨hu.1, hu.2.1, hu.2.2.1⟩
    refine ⟨w, hwu, ?_⟩
    conv_lhs => rw [← hw_interp]
    refine H01Icc.ext fun x ↦ ?_
    rw [p1Interp01_apply, p1Interp01_apply,
      FiniteElement.p1InterpCLM_apply_eval, FiniteElement.p1InterpCLM_apply_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [H01Icc.toContinuousMap_apply, H01Icc.toContinuousMap_apply, H01Icc.add_apply]
    have hwu_eval : ∀ z : Icc01, w z = u z := fun z ↦ congrFun hwu z
    have hnode : w (p1Node01 n hn i) = opT c w (p1Node01 n hn i) + c.f (p1Node01 n hn i) := by
      have hall := isCollocationSol_at_all_nodes hu i
      rw [hwu_eval]
      simpa only [opT_apply, opTMap_def, hwu_eval] using hall
    rw [← p1Node01_def, hnode]
  · rintro ⟨w, rfl, hw⟩
    have hpw : IsPiecewiseLinearOnMesh n hn w := by
      rw [hw]
      exact isPiecewiseLinearOnMesh_p1Interp01 n hn (opT c w + c.f)
    refine ⟨hpw, w.apply_pt0, w.apply_pt1, fun i _ _ ↦ ?_⟩
    conv_lhs => rw [hw]
    rw [p1Interp01_apply_node, H01Icc.add_apply, opT_apply, opTMap_def]

/-! ### Explicit `2n` algebraic system and equivalence with collocation -/

/-- Interface continuity conditions `a_k x_{k+1} + b_k = a_{k+1} x_{k+1} + b_{k+1}` (`k + 1 < n`)
for piecewise-affine coefficients `(a, b)` on the uniform mesh. -/
def IsMeshCoeffContinuous (n : ℕ) (hn : 0 < n) (a b : Fin n → ℝ) : Prop :=
  ∀ k : Fin n, ∀ hk : k.val + 1 < n,
    a k * (p1Node01 n hn k.succ : ℝ) + b k =
      a ⟨k.val + 1, hk⟩ * (p1Node01 n hn k.succ : ℝ) + b ⟨k.val + 1, hk⟩

/-- Definitional formula for `IsMeshCoeffContinuous`. -/
theorem isMeshCoeffContinuous_def (n : ℕ) (hn : 0 < n) (a b : Fin n → ℝ) :
    IsMeshCoeffContinuous n hn a b =
      (∀ k : Fin n, ∀ hk : k.val + 1 < n,
        a k * (p1Node01 n hn k.succ : ℝ) + b k =
          a ⟨k.val + 1, hk⟩ * (p1Node01 n hn k.succ : ℝ) + b ⟨k.val + 1, hk⟩) := rfl

/-- Characterization of `IsMeshCoeffContinuous`. -/
theorem isMeshCoeffContinuous_iff (n : ℕ) (hn : 0 < n) (a b : Fin n → ℝ) :
    IsMeshCoeffContinuous n hn a b ↔
      ∀ k : Fin n, ∀ hk : k.val + 1 < n,
        a k * (p1Node01 n hn k.succ : ℝ) + b k =
          a ⟨k.val + 1, hk⟩ * (p1Node01 n hn k.succ : ℝ) + b ⟨k.val + 1, hk⟩ := Iff.rfl

/-- Piecewise-affine function on `[0, 1]` built from cell coefficients `(a, b : Fin n → ℝ)` by
evaluating `a_k x + b_k` on a cell `[x_k, x_{k+1}]` containing `x`. -/
noncomputable def meshAffineFun (n : ℕ) (hn : 0 < n) (a b : Fin n → ℝ) (x : Icc01) : ℝ :=
  let k := (FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn x).choose
  a k * (x : ℝ) + b k

/-- Definitional formula for `meshAffineFun`. -/
theorem meshAffineFun_def (n : ℕ) (hn : 0 < n) (a b : Fin n → ℝ) (x : Icc01) :
    meshAffineFun n hn a b x =
      a (FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn x).choose * (x : ℝ) +
        b (FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn x).choose := rfl

private lemma mesh_cell_agree_ordered {n : ℕ} {hn : 0 < n} {a b : Fin n → ℝ}
    (hcont : IsMeshCoeffContinuous n hn a b) {i j : Fin n} (hij : i < j) {x : Icc01}
    (hi2 : (x : ℝ) ≤ (p1Node01 n hn i.succ : ℝ))
    (hj1 : (p1Node01 n hn j.castSucc : ℝ) ≤ (x : ℝ)) :
    a i * (x : ℝ) + b i = a j * (x : ℝ) + b j := by
  have hnode : p1Node01 n hn j.castSucc ≤ p1Node01 n hn i.succ := hj1.trans hi2
  have hidx : j.castSucc ≤ i.succ := (strictMono_p1Node01 n hn).le_iff_le.mp hnode
  have hval : j.val ≤ i.val + 1 := by simpa [Fin.le_def] using hidx
  have hij_val : i.val < j.val := hij
  have hjeq : j.val = i.val + 1 := by omega
  have hk : i.val + 1 < n := hjeq ▸ j.isLt
  have hj_fin : j = ⟨i.val + 1, hk⟩ := Fin.ext hjeq
  have hx_eq_ge : (p1Node01 n hn i.succ : ℝ) ≤ (x : ℝ) := by
    have hcast : j.castSucc = i.succ :=
      Fin.ext (by simpa [Fin.val_castSucc, Fin.val_succ] using hjeq)
    simpa [hcast] using hj1
  have hx_eq : (x : ℝ) = (p1Node01 n hn i.succ : ℝ) := le_antisymm hi2 hx_eq_ge
  rw [hx_eq, hj_fin]
  exact hcont i hk

private lemma mesh_cell_agree {n : ℕ} {hn : 0 < n} {a b : Fin n → ℝ}
    (hcont : IsMeshCoeffContinuous n hn a b) {i j : Fin n} {x : Icc01}
    (hi1 : (p1Node01 n hn i.castSucc : ℝ) ≤ (x : ℝ))
    (hi2 : (x : ℝ) ≤ (p1Node01 n hn i.succ : ℝ))
    (hj1 : (p1Node01 n hn j.castSucc : ℝ) ≤ (x : ℝ))
    (hj2 : (x : ℝ) ≤ (p1Node01 n hn j.succ : ℝ)) :
    a i * (x : ℝ) + b i = a j * (x : ℝ) + b j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact mesh_cell_agree_ordered hcont hij hi2 hj1
  · rfl
  · exact (mesh_cell_agree_ordered hcont hji hj2 hi1).symm

/-- Under interface continuity `IsMeshCoeffContinuous`, `meshAffineFun n hn a b x` equals
`a k * (x : ℝ) + b k` on every subinterval `[x_k, x_{k+1}]` containing `x`. -/
theorem meshAffineFun_eq_on_cell {n : ℕ} {hn : 0 < n} {a b : Fin n → ℝ}
    (hcont : IsMeshCoeffContinuous n hn a b) (k : Fin n) {x : Icc01}
    (hx1 : (p1Node01 n hn k.castSucc : ℝ) ≤ (x : ℝ))
    (hx2 : (x : ℝ) ≤ (p1Node01 n hn k.succ : ℝ)) :
    meshAffineFun n hn a b x = a k * (x : ℝ) + b k := by
  rw [meshAffineFun_def]
  have hspec := (FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn x).choose_spec
  rw [← p1Node01_def, ← p1Node01_def] at hspec
  exact mesh_cell_agree hcont hspec.1 hspec.2 hx1 hx2

/-- Under interface continuity `IsMeshCoeffContinuous`, `meshAffineFun n hn a b` is continuous on
`[0, 1]`. -/
theorem continuous_meshAffineFun {n : ℕ} {hn : 0 < n} {a b : Fin n → ℝ}
    (hcont : IsMeshCoeffContinuous n hn a b) :
    Continuous (meshAffineFun n hn a b) := by
  rw [continuous_iff_isClosed]
  intro s hs
  let C : Fin n → Set Icc01 := fun k ↦
    {x : Icc01 | (p1Node01 n hn k.castSucc : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (p1Node01 n hn k.succ : ℝ)}
  have hpre : meshAffineFun n hn a b ⁻¹' s =
      ⋃ k : Fin n, C k ∩ (fun x : Icc01 ↦ a k * (x : ℝ) + b k) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, C, Set.mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨k, hk1, hk2⟩ := FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn x
      rw [← p1Node01_def] at hk1 hk2
      refine ⟨k, ⟨hk1, hk2⟩, ?_⟩
      rwa [← meshAffineFun_eq_on_cell hcont k hk1 hk2]
    · rintro ⟨k, ⟨hk1, hk2⟩, hx⟩
      rwa [meshAffineFun_eq_on_cell hcont k hk1 hk2]
  rw [hpre]
  refine isClosed_iUnion_of_finite fun k ↦ IsClosed.inter ?_ ?_
  · have hC : C k = Subtype.val ⁻¹' Set.Icc (p1Node01 n hn k.castSucc : ℝ)
        (p1Node01 n hn k.succ : ℝ) := rfl
    rw [hC]
    exact isClosed_Icc.preimage continuous_subtype_val
  · exact hs.preimage (by fun_prop)

/-- Under `IsMeshCoeffContinuous`, `meshAffineFun n hn a b` is piecewise linear on the uniform
mesh. -/
theorem isPiecewiseLinearOnMesh_meshAffineFun {n : ℕ} {hn : 0 < n} {a b : Fin n → ℝ}
    (hcont : IsMeshCoeffContinuous n hn a b) :
    IsPiecewiseLinearOnMesh n hn (meshAffineFun n hn a b) :=
  ⟨continuous_meshAffineFun hcont, fun k ↦
    ⟨a k, b k, fun _ hx1 hx2 ↦ meshAffineFun_eq_on_cell hcont k hx1 hx2⟩⟩

/-- Predicate characterizing solutions `(a, b) : (Fin n → ℝ) × (Fin n → ℝ)` to the explicit
`2n` algebraic collocation system. -/
def IsAlgebraicSystemSol (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n)
    (a b : Fin n → ℝ) : Prop :=
  IsMeshCoeffContinuous n hn a b ∧
    b ⟨0, hn⟩ = 0 ∧
    a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * 1 + b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 ∧
    ∀ k : Fin n, k.val + 1 < n →
      a k * (p1Node01 n hn k.succ : ℝ) + b k =
        opTMap c (meshAffineFun n hn a b) (p1Node01 n hn k.succ) + c.f (p1Node01 n hn k.succ)

/-- Definitional formula for `IsAlgebraicSystemSol`. -/
theorem isAlgebraicSystemSol_def (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) (a b : Fin n → ℝ) :
    IsAlgebraicSystemSol c n hn a b =
      (IsMeshCoeffContinuous n hn a b ∧ b ⟨0, hn⟩ = 0 ∧
        a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * 1 + b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 ∧
        ∀ k : Fin n, k.val + 1 < n → a k * (p1Node01 n hn k.succ : ℝ) + b k =
          opTMap c (meshAffineFun n hn a b) (p1Node01 n hn k.succ) +
            c.f (p1Node01 n hn k.succ)) := rfl

/-- Characterization of `IsAlgebraicSystemSol`. -/
theorem isAlgebraicSystemSol_iff (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) (a b : Fin n → ℝ) :
    IsAlgebraicSystemSol c n hn a b ↔
      IsMeshCoeffContinuous n hn a b ∧ b ⟨0, hn⟩ = 0 ∧
        a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * 1 + b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 ∧
        ∀ k : Fin n, k.val + 1 < n → a k * (p1Node01 n hn k.succ : ℝ) + b k =
          opTMap c (meshAffineFun n hn a b) (p1Node01 n hn k.succ) +
            c.f (p1Node01 n hn k.succ) := Iff.rfl

private lemma cell_zero_eval_pt0 {n : ℕ} {hn : 0 < n} {a b : Fin n → ℝ}
    (hcont : IsMeshCoeffContinuous n hn a b) :
    meshAffineFun n hn a b pt0 = b ⟨0, hn⟩ := by
  let k0 : Fin n := ⟨0, hn⟩
  have hx0 : (p1Node01 n hn k0.castSucc : ℝ) = 0 := by
    change (p1Node01 n hn 0 : ℝ) = 0
    rw [p1Node01_zero, coe_pt0]
  have hx1 : (p1Node01 n hn k0.castSucc : ℝ) ≤ (pt0 : ℝ) := by rw [hx0, coe_pt0]
  have hx2 : (pt0 : ℝ) ≤ (p1Node01 n hn k0.succ : ℝ) := by
    rw [coe_pt0]
    exact (p1Node01 n hn k0.succ).2.1
  rw [meshAffineFun_eq_on_cell hcont k0 hx1 hx2, coe_pt0, mul_zero, zero_add]

private lemma cell_last_eval_pt1 {n : ℕ} {hn : 0 < n} {a b : Fin n → ℝ}
    (hcont : IsMeshCoeffContinuous n hn a b) :
    meshAffineFun n hn a b pt1 =
      a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * 1 + b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  let kn : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hsucc : kn.succ = Fin.last n := Fin.ext (by simp [kn, Fin.val_last]; omega)
  have hx1_eq : (p1Node01 n hn kn.succ : ℝ) = 1 := by rw [hsucc, p1Node01_last, coe_pt1]
  have hx1 : (p1Node01 n hn kn.castSucc : ℝ) ≤ (pt1 : ℝ) := by
    rw [coe_pt1]
    exact (p1Node01 n hn kn.castSucc).2.2
  have hx2 : (pt1 : ℝ) ≤ (p1Node01 n hn kn.succ : ℝ) := by rw [hx1_eq, coe_pt1]
  rw [meshAffineFun_eq_on_cell hcont kn hx1 hx2, coe_pt1]

/-- Equivalence between `IsAlgebraicSystemSol c n hn a b` and interface continuity together with
`IsCollocationSol c n hn (meshAffineFun n hn a b)`. -/
theorem isAlgebraicSystemSol_iff_isCollocationSol (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n)
    (a b : Fin n → ℝ) :
    IsAlgebraicSystemSol c n hn a b ↔
      IsMeshCoeffContinuous n hn a b ∧ IsCollocationSol c n hn (meshAffineFun n hn a b) := by
  constructor
  · rintro ⟨hcont, hb0, han, hcoll⟩
    refine ⟨hcont, isPiecewiseLinearOnMesh_meshAffineFun hcont, ?_, ?_, ?_⟩
    · rwa [cell_zero_eval_pt0 hcont]
    · rwa [cell_last_eval_pt1 hcont]
    · intro i hi0 hin
      let k : Fin n := ⟨i.val - 1, by omega⟩
      have hk : k.val + 1 < n := by simp [k]; omega
      have hsucc : k.succ = i := Fin.ext (by simp [k]; omega)
      have hlt : (p1Node01 n hn k.castSucc : ℝ) < (p1Node01 n hn k.succ : ℝ) :=
        strictMono_p1Node01 n hn Fin.castSucc_lt_succ
      rw [← hsucc, meshAffineFun_eq_on_cell hcont k hlt.le le_rfl]
      exact hcoll k hk
  · rintro ⟨hcont, _, hu0, hu1, hcoll⟩
    refine ⟨hcont, ?_, ?_, ?_⟩
    · rwa [← cell_zero_eval_pt0 hcont]
    · rwa [← cell_last_eval_pt1 hcont]
    · intro k hk
      have hlt : (p1Node01 n hn k.castSucc : ℝ) < (p1Node01 n hn k.succ : ℝ) :=
        strictMono_p1Node01 n hn Fin.castSucc_lt_succ
      rw [← meshAffineFun_eq_on_cell hcont k hlt.le le_rfl]
      exact hcoll k.succ (Nat.succ_pos k.val) hk

/-- Any solution `(a, b)` to the algebraic system yields a collocation solution
`meshAffineFun n hn a b`. -/
theorem isCollocationSol_meshAffineFun_of_isAlgebraicSystemSol {c : AdmissibleCoeffs} {n : ℕ}
    {hn : 0 < n} {a b : Fin n → ℝ} (hab : IsAlgebraicSystemSol c n hn a b) :
    IsCollocationSol c n hn (meshAffineFun n hn a b) :=
  ((isAlgebraicSystemSol_iff_isCollocationSol c n hn a b).mp hab).2

/-- Nodal coefficients `(meshCoeffA n hn u, meshCoeffB n hn u)` satisfy interface continuity for
any function `u : [0, 1] → ℝ`. -/
theorem isMeshCoeffContinuous_meshCoeff (n : ℕ) (hn : 0 < n) (u : Icc01 → ℝ) :
    IsMeshCoeffContinuous n hn (meshCoeffA n hn u) (meshCoeffB n hn u) := by
  intro k hk
  have hcast : (⟨k.val + 1, hk⟩ : Fin n).castSucc = k.succ :=
    Fin.ext (by simp [Fin.val_succ])
  rw [meshCoeff_eval_succ, ← hcast, meshCoeff_eval_castSucc]

/-- Reconstructing `meshAffineFun` from `(meshCoeffA n hn u, meshCoeffB n hn u)` recovers `u` for
any continuous piecewise-linear function on the mesh. -/
theorem meshAffineFun_meshCoeff_eq {n : ℕ} {hn : 0 < n} {u : Icc01 → ℝ}
    (hu : IsPiecewiseLinearOnMesh n hn u) :
    meshAffineFun n hn (meshCoeffA n hn u) (meshCoeffB n hn u) = u := by
  ext x
  obtain ⟨k, hx1, hx2⟩ := FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn x
  rw [← p1Node01_def] at hx1 hx2
  let uMap : C(Icc01, ℝ) := ⟨u, hu.1⟩
  have hA : meshCoeffA n hn u k = meshCoeffA n hn uMap k := rfl
  have hB : meshCoeffB n hn u k = meshCoeffB n hn uMap k := rfl
  rw [meshAffineFun_eq_on_cell (isMeshCoeffContinuous_meshCoeff n hn u) k hx1 hx2, hA, hB,
    ← p1InterpCLM_eq_meshCoeff_on_cell n hn uMap k hx1 hx2]
  exact (eq_p1InterpCLM_of_isPiecewiseLinearOnMesh n hn hu x).symm

/-- Recovering cell coefficients from `meshAffineFun n hn a b` gives back `(a, b)` under interface
continuity. -/
theorem meshCoeff_eq_of_meshAffineFun {n : ℕ} {hn : 0 < n} {a b : Fin n → ℝ}
    (hcont : IsMeshCoeffContinuous n hn a b) :
    meshCoeffA n hn (meshAffineFun n hn a b) = a ∧
      meshCoeffB n hn (meshAffineFun n hn a b) = b := by
  have hev : ∀ k : Fin n,
      a k * (p1Node01 n hn k.castSucc : ℝ) + b k =
        meshCoeffA n hn (meshAffineFun n hn a b) k * (p1Node01 n hn k.castSucc : ℝ) +
          meshCoeffB n hn (meshAffineFun n hn a b) k ∧
      a k * (p1Node01 n hn k.succ : ℝ) + b k =
        meshCoeffA n hn (meshAffineFun n hn a b) k * (p1Node01 n hn k.succ : ℝ) +
          meshCoeffB n hn (meshAffineFun n hn a b) k := by
    intro k
    have hlt : (p1Node01 n hn k.castSucc : ℝ) < (p1Node01 n hn k.succ : ℝ) :=
      strictMono_p1Node01 n hn Fin.castSucc_lt_succ
    refine ⟨?_, ?_⟩
    · rw [← meshAffineFun_eq_on_cell hcont k le_rfl hlt.le, meshCoeff_eval_castSucc]
    · rw [← meshAffineFun_eq_on_cell hcont k hlt.le le_rfl, meshCoeff_eval_succ]
  have ha : meshCoeffA n hn (meshAffineFun n hn a b) = a := by
    ext k
    have ⟨h1, h2⟩ := hev k
    have hsub : (meshCoeffA n hn (meshAffineFun n hn a b) k - a k) *
        ((p1Node01 n hn k.succ : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) = 0 := by linarith
    rw [p1Node01_succ_sub_castSucc] at hsub
    have hpos : (1 : ℝ) / n ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hpos)
  have hb : meshCoeffB n hn (meshAffineFun n hn a b) = b := by
    ext k
    have h1 := (hev k).1
    rw [ha] at h1
    linarith
  exact ⟨ha, hb⟩

/-- Every collocation solution `u` corresponds to a unique solution `(a, b)` of the `2n`
algebraic system satisfying `meshAffineFun n hn a b = u`. -/
theorem existsUnique_isAlgebraicSystemSol_of_isCollocationSol {c : AdmissibleCoeffs} {n : ℕ}
    {hn : 0 < n} {u : Icc01 → ℝ} (hu : IsCollocationSol c n hn u) :
    ∃! p : (Fin n → ℝ) × (Fin n → ℝ),
      IsAlgebraicSystemSol c n hn p.1 p.2 ∧ meshAffineFun n hn p.1 p.2 = u := by
  have heq : meshAffineFun n hn (meshCoeffA n hn u) (meshCoeffB n hn u) = u :=
    meshAffineFun_meshCoeff_eq hu.1
  have halg : IsAlgebraicSystemSol c n hn (meshCoeffA n hn u) (meshCoeffB n hn u) :=
    (isAlgebraicSystemSol_iff_isCollocationSol c n hn _ _).mpr
      ⟨isMeshCoeffContinuous_meshCoeff n hn u, by simpa only [heq] using hu⟩
  refine ⟨(meshCoeffA n hn u, meshCoeffB n hn u), ⟨halg, heq⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨hab, hfun⟩
  have hpair := meshCoeff_eq_of_meshAffineFun hab.1
  rw [hfun] at hpair
  exact Prod.ext hpair.1.symm hpair.2.symm

/-- Canonical bijection between collocation solutions `{u // IsCollocationSol c n hn u}` and
solutions `{p // IsAlgebraicSystemSol c n hn p.1 p.2}` of the `2n` algebraic system. -/
noncomputable def collocEquivAlgebraicSystem (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) :
    {u : Icc01 → ℝ // IsCollocationSol c n hn u} ≃
      {p : (Fin n → ℝ) × (Fin n → ℝ) // IsAlgebraicSystemSol c n hn p.1 p.2} where
  toFun u :=
    ⟨(meshCoeffA n hn u.1, meshCoeffB n hn u.1),
      (isAlgebraicSystemSol_iff_isCollocationSol c n hn _ _).mpr
        ⟨isMeshCoeffContinuous_meshCoeff n hn u.1, by
          simpa only [meshAffineFun_meshCoeff_eq u.2.1] using u.2⟩⟩
  invFun p :=
    ⟨meshAffineFun n hn p.1.1 p.1.2,
      isCollocationSol_meshAffineFun_of_isAlgebraicSystemSol p.2⟩
  left_inv u := Subtype.ext (meshAffineFun_meshCoeff_eq u.2.1)
  right_inv p := Subtype.ext (by
    have hpair := meshCoeff_eq_of_meshAffineFun p.2.1
    exact Prod.ext hpair.1 hpair.2)

@[simp]
theorem collocEquivAlgebraicSystem_apply (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n)
    (u : {u : Icc01 → ℝ // IsCollocationSol c n hn u}) :
    (collocEquivAlgebraicSystem c n hn u).1 = (meshCoeffA n hn u.1, meshCoeffB n hn u.1) := rfl

@[simp]
theorem collocEquivAlgebraicSystem_symm_apply (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n)
    (p : {p : (Fin n → ℝ) × (Fin n → ℝ) // IsAlgebraicSystemSol c n hn p.1 p.2}) :
    ((collocEquivAlgebraicSystem c n hn).symm p).1 = meshAffineFun n hn p.1.1 p.1.2 := rfl

/-! ### Projected operator `P_h T` and unconditional solvability (Remark 1) -/

/-- The projected collocation operator `P_h T : H_0^1[0, 1] →L[ℝ] H_0^1[0, 1]`. -/
noncomputable def projOpT (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) :
    H01Icc →L[ℝ] H01Icc := (p1Interp01 n hn).comp (opT c)

/-- Definitional formula for `projOpT`. -/
theorem projOpT_def (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) :
    projOpT c n hn = (p1Interp01 n hn).comp (opT c) := rfl

@[simp]
theorem projOpT_apply (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) (u : H01Icc) :
    projOpT c n hn u = p1Interp01 n hn (opT c u) := rfl

/-- Operator norm bound `‖P_h T‖ ≤ ‖T‖`. -/
theorem opNorm_projOpT_le (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) :
    ‖projOpT c n hn‖ ≤ ‖opT c‖ := by
  calc ‖projOpT c n hn‖
      = ‖(p1Interp01 n hn).comp (opT c)‖ := by rw [projOpT_def]
    _ ≤ ‖p1Interp01 n hn‖ * ‖opT c‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖opT c‖ := mul_le_mul_of_nonneg_right (opNorm_p1Interp01_le n hn) (norm_nonneg _)
    _ = ‖opT c‖ := one_mul _

/-- Operator norm bound `‖P_h T‖ ≤ (1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖)`. -/
theorem opNorm_projOpT_le_contractConst (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) :
    ‖projOpT c n hn‖ ≤ contractConst c :=
  (opNorm_projOpT_le c n hn).trans (opNorm_opT_le c)

/-- Under `(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) < 1`, the projected operator `P_h T` is a strict contraction
with `‖P_h T‖ < 1` for every `n ≥ 1`. -/
theorem opNorm_projOpT_lt_one (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) : ‖projOpT c n hn‖ < 1 :=
  (opNorm_projOpT_le_contractConst c n hn).trans_lt hc

/-- Image norm bound `‖P_h T u‖ ≤ (1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) * ‖u‖`. -/
theorem norm_projOpT_le (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) (u : H01Icc) :
    ‖projOpT c n hn u‖ ≤ contractConst c * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm (projOpT c n hn) u).trans
    (mul_le_mul_of_nonneg_right (opNorm_projOpT_le_contractConst c n hn) (norm_nonneg u))

/-- Under `contractConst c < 1`, `u ↦ P_h T u + P_h f` is a strict contraction on `H_0^1[0, 1]`
with constant `(contractConst c).toNNReal`. -/
theorem contractingWith_projOpT_add (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) :
    ContractingWith (contractConst c).toNNReal
      (fun v : H01Icc ↦ projOpT c n hn v + p1Interp01 n hn c.f) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  · rw [← NNReal.coe_lt_one, Real.coe_toNNReal _ (contractConst_nonneg c)]; exact hc
  · rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub,
      Real.coe_toNNReal _ (contractConst_nonneg c)]
    exact norm_projOpT_le c n hn (u - v)

/-- Canonical unique collocation solution `u_h ∈ H_0^1[0, 1]` satisfying `u_h = P_h (T u_h + f)`
for any `n ≥ 1` under `contractConst c < 1`. -/
noncomputable def collocSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) : H01Icc :=
  (contractingWith_projOpT_add c hc n hn).fixedPoint
    (fun v : H01Icc ↦ projOpT c n hn v + p1Interp01 n hn c.f)

/-- Fixed-point equation `collocSol c hc n hn = projOpT c n hn (collocSol c hc n hn) + P_h f`. -/
theorem collocSol_spec (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) :
    collocSol c hc n hn = projOpT c n hn (collocSol c hc n hn) + p1Interp01 n hn c.f :=
  ((contractingWith_projOpT_add c hc n hn).fixedPoint_isFixedPt).symm

/-- Fixed-point equation in projected form `u_h = P_h (T u_h + f)`. -/
theorem collocSol_fixedPoint_eq (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) :
    collocSol c hc n hn = p1Interp01 n hn (opT c (collocSol c hc n hn) + c.f) := by
  rw [map_add, ← projOpT_apply]; exact collocSol_spec c hc n hn

@[simp]
theorem p1Interp01_collocSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) : p1Interp01 n hn (collocSol c hc n hn) = collocSol c hc n hn := by
  conv_lhs => rw [collocSol_fixedPoint_eq c hc n hn]
  rw [p1Interp01_p1Interp01, ← collocSol_fixedPoint_eq c hc n hn]

/-- Uniqueness of solutions to `u = P_h (T u + f)` in `H_0^1[0, 1]`. -/
theorem collocSol_unique (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) {u : H01Icc}
    (hu : u = p1Interp01 n hn (opT c u + c.f)) : u = collocSol c hc n hn := by
  rw [map_add, ← projOpT_apply] at hu
  exact (contractingWith_projOpT_add c hc n hn).fixedPoint_unique hu.symm

/-- Existence and uniqueness of a solution to `u = P_h (T u + f)` in `H_0^1[0, 1]` for all
`n ≥ 1`. -/
theorem existsUnique_collocSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) : ∃! u : H01Icc, u = p1Interp01 n hn (opT c u + c.f) :=
  ⟨collocSol c hc n hn, collocSol_fixedPoint_eq c hc n hn, fun _ hu ↦ collocSol_unique c hc n hn hu⟩

/-- The canonical solution `collocSol c hc n hn` satisfies `IsCollocationSol c n hn`. -/
theorem isCollocationSol_collocSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) : IsCollocationSol c n hn (collocSol c hc n hn) :=
  (isCollocationSol_iff_fixedPoint c n hn _).mpr
    ⟨collocSol c hc n hn, rfl, collocSol_fixedPoint_eq c hc n hn⟩

/-- Every function satisfying `IsCollocationSol c n hn u` agrees pointwise with
`collocSol c hc n hn`. -/
theorem eq_collocSol_of_isCollocationSol {c : AdmissibleCoeffs} (hc : contractConst c < 1)
    {n : ℕ} {hn : 0 < n} {u : Icc01 → ℝ} (hu : IsCollocationSol c n hn u) :
    u = collocSol c hc n hn := by
  obtain ⟨w, rfl, hw⟩ := (isCollocationSol_iff_fixedPoint c n hn u).mp hu
  rw [collocSol_unique c hc n hn hw]

/-- Unconditional existence and uniqueness of a piecewise-linear collocation solution for every
`n ≥ 1` under `contractConst c < 1`. -/
theorem existsUnique_isCollocationSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) : ∃! u : Icc01 → ℝ, IsCollocationSol c n hn u :=
  ⟨collocSol c hc n hn, isCollocationSol_collocSol c hc n hn,
    fun _ hu ↦ eq_collocSol_of_isCollocationSol hc hu⟩

/-- Unconditional existence and uniqueness of a solution `(a, b)` to the `2n` algebraic collocation
system for every `n ≥ 1` under `contractConst c < 1`. -/
theorem existsUnique_isAlgebraicSystemSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) :
    ∃! p : (Fin n → ℝ) × (Fin n → ℝ), IsAlgebraicSystemSol c n hn p.1 p.2 := by
  let u₀ : {u : Icc01 → ℝ // IsCollocationSol c n hn u} :=
    ⟨collocSol c hc n hn, isCollocationSol_collocSol c hc n hn⟩
  let p₀ := collocEquivAlgebraicSystem c n hn u₀
  refine ⟨p₀.1, p₀.2, fun q hq ↦ ?_⟩
  have hcol : IsCollocationSol c n hn (meshAffineFun n hn q.1 q.2) :=
    isCollocationSol_meshAffineFun_of_isAlgebraicSystemSol hq
  have hfun : meshAffineFun n hn q.1 q.2 = u₀.1 := eq_collocSol_of_isCollocationSol hc hcol
  have hsub :
      (⟨q, hq⟩ : {p : (Fin n → ℝ) × (Fin n → ℝ) // IsAlgebraicSystemSol c n hn p.1 p.2}) = p₀ := by
    apply (collocEquivAlgebraicSystem c n hn).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext hfun
  exact congrArg Subtype.val hsub

/-- Any solution `(a, b)` to the `2n` algebraic system generates the canonical collocation solution
`collocSol c hc n hn`. -/
theorem meshAffineFun_eq_collocSol_of_isAlgebraicSystemSol {c : AdmissibleCoeffs}
    (hc : contractConst c < 1) {n : ℕ} {hn : 0 < n} {a b : Fin n → ℝ}
    (hab : IsAlgebraicSystemSol c n hn a b) :
    meshAffineFun n hn a b = collocSol c hc n hn :=
  eq_collocSol_of_isCollocationSol hc (isCollocationSol_meshAffineFun_of_isAlgebraicSystemSol hab)

/-- Neumann-inverse representation `collocSol c hc n hn = (I - P_h T)⁻¹ (P_h f)`. -/
theorem collocSol_eq_invOneSub (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) :
    collocSol c hc n hn =
      invOneSubCLM (projOpT c n hn) (opNorm_projOpT_lt_one c hc n hn) (p1Interp01 n hn c.f) := by
  have hfixed : (ContinuousLinearMap.id ℝ H01Icc - projOpT c n hn) (collocSol c hc n hn) =
      p1Interp01 n hn c.f := by
    rw [_root_.sub_apply, ContinuousLinearMap.id_apply]
    conv_lhs => arg 1; rw [collocSol_spec c hc n hn]
    abel
  have hcomp := congrArg (fun L : H01Icc →L[ℝ] H01Icc ↦ L (collocSol c hc n hn))
    (invOneSubCLM_comp (projOpT c n hn) (opNorm_projOpT_lt_one c hc n hn))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hfixed] at hcomp
  exact hcomp.symm

/-! ### Projection error identity, geometric series, and Lipschitz-norm convergence -/

/-- Exact projection error identity `(I - P_h T)(u - u_h) = u - P_h u`. -/
theorem id_sub_projOpT_exactSol_sub_collocSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) :
    (ContinuousLinearMap.id ℝ H01Icc - projOpT c n hn) (exactSol c hc - collocSol c hc n hn) =
      exactSol c hc - p1Interp01 n hn (exactSol c hc) := by
  have hu : p1Interp01 n hn (exactSol c hc) =
      projOpT c n hn (exactSol c hc) + p1Interp01 n hn c.f := by
    conv_lhs => rw [exactSol_spec c hc]
    rw [map_add, projOpT_apply]
  have huh : collocSol c hc n hn = projOpT c n hn (collocSol c hc n hn) + p1Interp01 n hn c.f :=
    collocSol_spec c hc n hn
  have hdiff : p1Interp01 n hn (exactSol c hc) - collocSol c hc n hn =
      projOpT c n hn (exactSol c hc - collocSol c hc n hn) := by
    conv_lhs => rw [hu, huh]
    rw [map_sub]; abel
  rw [_root_.sub_apply, ContinuousLinearMap.id_apply, ← hdiff]; abel

/-- Neumann-inverse representation `u - u_h = (I - P_h T)⁻¹ (u - P_h u)`. -/
theorem exactSol_sub_collocSol_eq_invOneSub (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) :
    exactSol c hc - collocSol c hc n hn =
      invOneSubCLM (projOpT c n hn) (opNorm_projOpT_lt_one c hc n hn)
        (exactSol c hc - p1Interp01 n hn (exactSol c hc)) := by
  have hcomp := congrArg
    (fun L : H01Icc →L[ℝ] H01Icc ↦ L (exactSol c hc - collocSol c hc n hn))
    (invOneSubCLM_comp (projOpT c n hn) (opNorm_projOpT_lt_one c hc n hn))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    id_sub_projOpT_exactSol_sub_collocSol] at hcomp
  exact hcomp.symm

/-- Geometric-series expansion `u - u_h = ∑' j, (P_h T)^j (u - P_h u)`. -/
theorem exactSol_sub_collocSol_eq_tsum (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) :
    exactSol c hc - collocSol c hc n hn =
      ∑' j : ℕ, ((projOpT c n hn) ^ j) (exactSol c hc - p1Interp01 n hn (exactSol c hc)) :=
  (exactSol_sub_collocSol_eq_invOneSub c hc n hn).trans
    (invOneSubCLM_apply_eq_tsum (projOpT c n hn) (opNorm_projOpT_lt_one c hc n hn) _)

/-- Sharp Lipschitz-norm convergence estimate `‖u - u_h‖ ≤ (1 - ‖T‖)⁻¹ * ‖u - P_h u‖`,
holding unconditionally for every `n ≥ 1`. -/
theorem norm_exactSol_sub_collocSol_le_opNorm (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) :
    ‖exactSol c hc - collocSol c hc n hn‖ ≤
      (1 - ‖opT c‖)⁻¹ * ‖exactSol c hc - p1Interp01 n hn (exactSol c hc)‖ := by
  rw [exactSol_sub_collocSol_eq_invOneSub c hc n hn]
  have h1 : ‖invOneSubCLM (projOpT c n hn) (opNorm_projOpT_lt_one c hc n hn)
      (exactSol c hc - p1Interp01 n hn (exactSol c hc))‖ ≤
      ‖invOneSubCLM (projOpT c n hn) (opNorm_projOpT_lt_one c hc n hn)‖ *
        ‖exactSol c hc - p1Interp01 n hn (exactSol c hc)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖invOneSubCLM (projOpT c n hn) (opNorm_projOpT_lt_one c hc n hn)‖ ≤
      (1 - ‖projOpT c n hn‖)⁻¹ :=
    opNorm_invOneSubCLM_le _ _
  have h3 : (1 - ‖projOpT c n hn‖)⁻¹ ≤ (1 - ‖opT c‖)⁻¹ := by
    have hpos : 0 < 1 - ‖opT c‖ := sub_pos.mpr (opNorm_opT_lt_one c hc)
    have hle : 1 - ‖opT c‖ ≤ 1 - ‖projOpT c n hn‖ := sub_le_sub_left (opNorm_projOpT_le c n hn) 1
    exact inv_anti₀ hpos hle
  exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg _))

/-- Contraction-constant Lipschitz-norm convergence estimate
`‖u - u_h‖ ≤ (1 - (1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖))⁻¹ * ‖u - P_h u‖`. -/
theorem norm_exactSol_sub_collocSol_le (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) :
    ‖exactSol c hc - collocSol c hc n hn‖ ≤
      (1 - contractConst c)⁻¹ * ‖exactSol c hc - p1Interp01 n hn (exactSol c hc)‖ := by
  refine (norm_exactSol_sub_collocSol_le_opNorm c hc n hn).trans ?_
  have hpos : 0 < 1 - contractConst c := sub_pos.mpr hc
  have hle : 1 - contractConst c ≤ 1 - ‖opT c‖ := sub_le_sub_left (opNorm_opT_le c) 1
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hle) (norm_nonneg _)

/-- Any solution `u_h` to the collocation predicate `IsCollocationSol c n hn` satisfies the
sharp Lipschitz error estimate `lipNorm (u - u_h) ≤ (1 - ‖T‖)⁻¹ * ‖u - P_h u‖`. -/
theorem norm_exactSol_sub_of_isCollocationSol {c : AdmissibleCoeffs} (hc : contractConst c < 1)
    {n : ℕ} {hn : 0 < n} {u : Icc01 → ℝ} (hu : IsCollocationSol c n hn u) :
    lipNorm (fun x ↦ exactSol c hc x - u x) ≤
      (1 - ‖opT c‖)⁻¹ * ‖exactSol c hc - p1Interp01 n hn (exactSol c hc)‖ := by
  rw [eq_collocSol_of_isCollocationSol hc hu]
  have hnorm : lipNorm (fun x ↦ (exactSol c hc - collocSol c hc n hn) x) =
      ‖exactSol c hc - collocSol c hc n hn‖ := (H01Icc.norm_def _).symm
  have hfun : (fun x ↦ exactSol c hc x - collocSol c hc n hn x) =
      fun x ↦ (exactSol c hc - collocSol c hc n hn) x := rfl
  rw [hfun, hnorm]
  exact norm_exactSol_sub_collocSol_le_opNorm c hc n hn

/-- Any solution `(a, b)` to the `2n` algebraic system `IsAlgebraicSystemSol c n hn` generates
a piecewise-affine function satisfying `lipNorm (u - u_h) ≤ (1 - ‖T‖)⁻¹ * ‖u - P_h u‖`. -/
theorem norm_exactSol_sub_of_isAlgebraicSystemSol {c : AdmissibleCoeffs}
    (hc : contractConst c < 1) {n : ℕ} {hn : 0 < n} {a b : Fin n → ℝ}
    (hab : IsAlgebraicSystemSol c n hn a b) :
    lipNorm (fun x ↦ exactSol c hc x - meshAffineFun n hn a b x) ≤
      (1 - ‖opT c‖)⁻¹ * ‖exactSol c hc - p1Interp01 n hn (exactSol c hc)‖ :=
  norm_exactSol_sub_of_isCollocationSol hc
    (isCollocationSol_meshAffineFun_of_isAlgebraicSystemSol hab)

/-- `C^1` collocation convergence in the `H_0^1[0, 1]` Lipschitz norm: if `u ∈ C^1[0, 1]`, then
`‖u - u_{1/(n+1)}‖ → 0` as `n → ∞`. -/
theorem tendsto_collocSol_of_contDiffOn (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (hreg : ContDiffOn ℝ 1 (extendIcc (exactSol c hc)) (Set.Icc 0 1)) :
    Filter.Tendsto (fun n ↦ ‖exactSol c hc - collocSol c hc (n + 1) (Nat.succ_pos n)‖)
      Filter.atTop (𝓝 0) := by
  have hlim : Filter.Tendsto
      (fun n ↦ (1 - contractConst c)⁻¹ *
        ‖exactSol c hc - p1Interp01 (n + 1) (Nat.succ_pos n) (exactSol c hc)‖)
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_p1Interp01_of_contDiffOn (exactSol c hc) hreg)
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_exactSol_sub_collocSol_le c hc (n + 1) (Nat.succ_pos n)) hlim

/-- `C^1` collocation convergence `u_{1/(n+1)} → u` in the Banach space `H_0^1[0, 1]`. -/
theorem tendsto_collocSol_H01_of_contDiffOn (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (hreg : ContDiffOn ℝ 1 (extendIcc (exactSol c hc)) (Set.Icc 0 1)) :
    Filter.Tendsto (fun n ↦ collocSol c hc (n + 1) (Nat.succ_pos n))
      Filter.atTop (𝓝 (exactSol c hc)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [norm_sub_rev] using tendsto_collocSol_of_contDiffOn c hc hreg

/-- `C^1` uniform collocation convergence `u_{1/(n+1)} → u` in `C([0, 1], ℝ)`. -/
theorem tendsto_collocSol_continuousMap_of_contDiffOn (c : AdmissibleCoeffs)
    (hc : contractConst c < 1)
    (hreg : ContDiffOn ℝ 1 (extendIcc (exactSol c hc)) (Set.Icc 0 1)) :
    Filter.Tendsto (fun n ↦ (collocSol c hc (n + 1) (Nat.succ_pos n)).toContinuousMap)
      Filter.atTop (𝓝 (exactSol c hc).toContinuousMap) :=
  (H01Icc.toContinuousMapCLM.continuous.tendsto _).comp
    (tendsto_collocSol_H01_of_contDiffOn c hc hreg)

/-- Sharp `O(1 / n)` `C^2` Lipschitz-norm convergence rate in terms of `‖T‖`: if `u ∈ C^2[0, 1]`
and `|u''| ≤ M` on `(0, 1)`, then `‖u - u_h‖ ≤ M / ((1 - ‖T‖) * n)`. -/
theorem norm_exactSol_sub_collocSol_le_opNorm_of_contDiffOn (c : AdmissibleCoeffs)
    (hc : contractConst c < 1) (n : ℕ) (hn : 0 < n)
    (hreg : ContDiffOn ℝ 2 (extendIcc (exactSol c hc)) (Set.Icc 0 1))
    {M : ℝ} (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (extendIcc (exactSol c hc)) x| ≤ M) :
    ‖exactSol c hc - collocSol c hc n hn‖ ≤ M / ((1 - ‖opT c‖) * n) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hpos : 0 < 1 - ‖opT c‖ := sub_pos.mpr (opNorm_opT_lt_one c hc)
  have hproj := norm_sub_p1Interp01_le_of_contDiffOn n hn (exactSol c hc) hreg hM hbdd
  calc ‖exactSol c hc - collocSol c hc n hn‖
      ≤ (1 - ‖opT c‖)⁻¹ * ‖exactSol c hc - p1Interp01 n hn (exactSol c hc)‖ :=
        norm_exactSol_sub_collocSol_le_opNorm c hc n hn
    _ ≤ (1 - ‖opT c‖)⁻¹ * (M / n) := mul_le_mul_of_nonneg_left hproj (inv_nonneg.mpr hpos.le)
    _ = M / ((1 - ‖opT c‖) * n) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- `O(1 / n)` `C^2` Lipschitz-norm convergence rate in terms of `contractConst c`: if
`u ∈ C^2[0, 1]` and `|u''| ≤ M` on `(0, 1)`, then
`‖u - u_h‖ ≤ M / ((1 - (1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖)) * n)`. -/
theorem norm_exactSol_sub_collocSol_le_of_contDiffOn (c : AdmissibleCoeffs)
    (hc : contractConst c < 1) (n : ℕ) (hn : 0 < n)
    (hreg : ContDiffOn ℝ 2 (extendIcc (exactSol c hc)) (Set.Icc 0 1))
    {M : ℝ} (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (extendIcc (exactSol c hc)) x| ≤ M) :
    ‖exactSol c hc - collocSol c hc n hn‖ ≤ M / ((1 - contractConst c) * n) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hpos : 0 < 1 - contractConst c := sub_pos.mpr hc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (1 - contractConst c) * n ≤ (1 - ‖opT c‖) * n :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left (opNorm_opT_le c) 1) hn_pos.le
  exact (norm_exactSol_sub_collocSol_le_opNorm_of_contDiffOn c hc n hn hreg hbdd).trans
    (div_le_div_of_nonneg_left hM (mul_pos hpos hn_pos) hden)

end Papers.arxiv_2411_01862
