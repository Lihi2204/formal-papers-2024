module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu,
   "Error Inhibiting Methods for Finite Elements", arXiv:2407.03338 (v1),
   https://arxiv.org/abs/2407.03338v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2407_03338.Defs
public import Papers.arxiv_2407_03338.LagrangeMass

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous 1D Dirichlet BFD–DG Equivalence and Energy Stability (`arXiv:2407.03338v1`)

Homogeneous 1D Dirichlet BFD spatial operator, first-cell nodal $P_1$ DG weak-form equivalence and
8-parameter penalty uniqueness, interface stability functional $\Theta_{3/2}$ and strict eigenvalue
negativity of $36 h M$, global telescoping DG energy identity across all $N \ge 2$ cells, strict
dissipativity and `IsSemiboundedOp` stability in `bfdDirichletMass` for $c \in [-1, 1]$, intended
domain non-vacuity at $c = -4 / 13$, and sharpness outside $[-1, 1]$.

## Main declarations

* `Papers.arxiv_2407_03338.dirichletCell1B`, `Papers.arxiv_2407_03338.dirichletCellNB`,
  `Papers.arxiv_2407_03338.bfdDirichletMatrix`,
  `Papers.arxiv_2407_03338.dirichletCell1_dg_iff_bfd`,
  `Papers.arxiv_2407_03338.dirichletCell1_penalty_unique`,
  `Papers.arxiv_2407_03338.thetaDirichlet32`, `Papers.arxiv_2407_03338.thetaDirichletMatrix`,
  `Papers.arxiv_2407_03338.eigenvalues_thirtySix_mul_thetaDirichletMatrix_neg`,
  `Papers.arxiv_2407_03338.dotProduct_bfdDirichletMass_bfdDirichletMatrix_eq`,
  `Papers.arxiv_2407_03338.bfdDirichletMatrix_energy_neg`,
  `Papers.arxiv_2407_03338.isSemiboundedOp_bfdDirichletMatrix`.

## Source correspondence

* `16_05_2024.tex` (`arXiv:2407.03338v1`, §2.3.2, lines 1194–1474):
  `\label{Chap3_1}`–`\label{Chap_coeff_solution_10}`, `\label{Theta_expansion}`.

## Formalization Notes
None.
-/

public section
open Set Matrix
namespace Papers.arxiv_2407_03338

/-! ### 1. Homogeneous 1D Dirichlet BFD Blocks and Block-Tridiagonal Matrix -/

/-- Left-boundary $2 \times 2$ diagonal block $B$ on the first cell $I_1 = [0, h]$. -/
noncomputable def dirichletCell1B (h c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (3 * h ^ 2)) • Matrix.of ![![-46 + 15 * c, 17 - 11 * c], ![17 - 15 * c, -30 + 11 * c]]
theorem dirichletCell1B_def (h c : ℝ) : dirichletCell1B h c = (1 / (3 * h ^ 2)) •
    Matrix.of ![![-46 + 15 * c, 17 - 11 * c], ![17 - 15 * c, -30 + 11 * c]] := by rfl
@[simp, grind =] theorem dirichletCell1B_zero_zero (h c : ℝ) :
    dirichletCell1B h c 0 0 = (1 / (3 * h ^ 2)) * (-46 + 15 * c) := by simp [dirichletCell1B]
@[simp, grind =] theorem dirichletCell1B_zero_one (h c : ℝ) :
    dirichletCell1B h c 0 1 = (1 / (3 * h ^ 2)) * (17 - 11 * c) := by simp [dirichletCell1B]
@[simp, grind =] theorem dirichletCell1B_one_zero (h c : ℝ) :
    dirichletCell1B h c 1 0 = (1 / (3 * h ^ 2)) * (17 - 15 * c) := by simp [dirichletCell1B]
@[simp, grind =] theorem dirichletCell1B_one_one (h c : ℝ) :
    dirichletCell1B h c 1 1 = (1 / (3 * h ^ 2)) * (-30 + 11 * c) := by simp [dirichletCell1B]
/-- Right-boundary $2 \times 2$ diagonal block $B_N$ on the last cell $I_N = [\pi - h, \pi]$. -/
noncomputable def dirichletCellNB (h c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (3 * h ^ 2)) • Matrix.of ![![-30 + 11 * c, 17 - 15 * c], ![17 - 11 * c, -46 + 15 * c]]
theorem dirichletCellNB_def (h c : ℝ) : dirichletCellNB h c = (1 / (3 * h ^ 2)) •
    Matrix.of ![![-30 + 11 * c, 17 - 15 * c], ![17 - 11 * c, -46 + 15 * c]] := by rfl
@[simp, grind =] theorem dirichletCellNB_zero_zero (h c : ℝ) :
    dirichletCellNB h c 0 0 = (1 / (3 * h ^ 2)) * (-30 + 11 * c) := by simp [dirichletCellNB]
@[simp, grind =] theorem dirichletCellNB_zero_one (h c : ℝ) :
    dirichletCellNB h c 0 1 = (1 / (3 * h ^ 2)) * (17 - 15 * c) := by simp [dirichletCellNB]
@[simp, grind =] theorem dirichletCellNB_one_zero (h c : ℝ) :
    dirichletCellNB h c 1 0 = (1 / (3 * h ^ 2)) * (17 - 11 * c) := by simp [dirichletCellNB]
@[simp, grind =] theorem dirichletCellNB_one_one (h c : ℝ) :
    dirichletCellNB h c 1 1 = (1 / (3 * h ^ 2)) * (-46 + 15 * c) := by simp [dirichletCellNB]
/-- Full $2N \times 2N$ block-tridiagonal homogeneous 1D Dirichlet BFD discretization matrix on
`Fin N × Fin 2`, assembled from `dirichletCell1B`, `bfdBlockB`, `dirichletCellNB`, `bfdBlockA`, and
`bfdBlockC`. -/
noncomputable def bfdDirichletMatrix (N : ℕ) (h c : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := Matrix.of fun p q ↦
  if p.1.val = q.1.val then if p.1.val = 0 then dirichletCell1B h c p.2 q.2
    else if p.1.val + 1 = N then dirichletCellNB h c p.2 q.2 else bfdBlockB h c p.2 q.2
  else if p.1.val + 1 = q.1.val then bfdBlockC h c p.2 q.2
  else if q.1.val + 1 = p.1.val then bfdBlockA h c p.2 q.2 else 0
theorem bfdDirichletMatrix_def (N : ℕ) (h c : ℝ) : bfdDirichletMatrix N h c = Matrix.of fun p q ↦
    if p.1.val = q.1.val then if p.1.val = 0 then dirichletCell1B h c p.2 q.2
      else if p.1.val + 1 = N then dirichletCellNB h c p.2 q.2 else bfdBlockB h c p.2 q.2
    else if p.1.val + 1 = q.1.val then bfdBlockC h c p.2 q.2
    else if q.1.val + 1 = p.1.val then bfdBlockA h c p.2 q.2 else 0 := by rfl
@[simp, grind =] theorem bfdDirichletMatrix_apply (N : ℕ) (h c : ℝ) (p q : Fin N × Fin 2) :
    bfdDirichletMatrix N h c p q =
      if p.1.val = q.1.val then if p.1.val = 0 then dirichletCell1B h c p.2 q.2
        else if p.1.val + 1 = N then dirichletCellNB h c p.2 q.2 else bfdBlockB h c p.2 q.2
      else if p.1.val + 1 = q.1.val then bfdBlockC h c p.2 q.2
      else if q.1.val + 1 = p.1.val then bfdBlockA h c p.2 q.2 else 0 := by rfl

private lemma sum_fin_pair {N : ℕ} (a b : Fin N) (hab : a ≠ b) (g : Fin N → ℝ)
    (hz : ∀ k : Fin N, k ≠ a → k ≠ b → g k = 0) : (∑ k : Fin N, g k) = g a + g b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun k hk ↦ hz k (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      (Finset.mem_erase.mp hk).1, add_zero]
private lemma sum_fin_triple {N : ℕ} (a b d : Fin N) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (g : Fin N → ℝ) (hz : ∀ k : Fin N, k ≠ a → k ≠ b → k ≠ d → g k = 0) :
    (∑ k : Fin N, g k) = g a + g b + g d := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hbd.symm,
      Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ d⟩⟩),
    Finset.sum_eq_zero fun k hk ↦ by
      have hk1 := Finset.mem_erase.mp hk; have hk2 := Finset.mem_erase.mp hk1.2
      exact hz k (Finset.mem_erase.mp hk2.2).1 hk2.1 hk1.1, add_zero, add_assoc]

/-- Action of `bfdDirichletMatrix N h c` on the first cell $j = 0$ for $2 \le N$. -/
theorem bfdDirichletMatrix_mulVec_first {N : ℕ} (hN : 2 ≤ N) (h c : ℝ) (u : Fin N × Fin 2 → ℝ) :
    (fun r ↦ (bfdDirichletMatrix N h c *ᵥ u) (⟨0, by omega⟩, r)) =
      dirichletCell1B h c *ᵥ (fun s ↦ u (⟨0, by omega⟩, s)) +
        bfdBlockC h c *ᵥ (fun s ↦ u (⟨1, by omega⟩, s)) := by
  ext r; simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.add_apply]
  rw [sum_fin_pair ⟨0, by omega⟩ ⟨1, by omega⟩ (fun e ↦ Nat.zero_ne_one (congr_arg Fin.val e))]
  · simp only [bfdDirichletMatrix_apply, ↓reduceIte, zero_add, show ¬((0 : ℕ) = 1) by decide]
  · intro k hk0 hk1
    simp [bfdDirichletMatrix_apply, show ¬(0 = k.val) from fun e ↦ hk0 (Fin.ext e.symm),
      show ¬((0 : ℕ) + 1 = k.val) from fun e ↦ hk1 (Fin.ext e.symm)]
/-- Action of `bfdDirichletMatrix N h c` on any interior cell $0 < m < N - 1$. -/
theorem bfdDirichletMatrix_mulVec_interior {N m : ℕ} (hm1 : 0 < m) (hm2 : m + 1 < N) (h c : ℝ)
    (u : Fin N × Fin 2 → ℝ) :
    (fun r ↦ (bfdDirichletMatrix N h c *ᵥ u) (⟨m, by omega⟩, r)) =
      bfdBlockA h c *ᵥ (fun s ↦ u (⟨m - 1, by omega⟩, s)) +
        bfdBlockB h c *ᵥ (fun s ↦ u (⟨m, by omega⟩, s)) +
        bfdBlockC h c *ᵥ (fun s ↦ u (⟨m + 1, hm2⟩, s)) := by
  ext r; simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.add_apply]
  rw [sum_fin_triple ⟨m - 1, by omega⟩ ⟨m, by omega⟩ ⟨m + 1, hm2⟩
    (fun e ↦ by have h0 := congr_arg Fin.val e; dsimp at h0; omega)
    (fun e ↦ by have h0 := congr_arg Fin.val e; dsimp at h0; omega)
    (fun e ↦ by have h0 := congr_arg Fin.val e; dsimp at h0; omega)]
  · simp only [bfdDirichletMatrix_apply, show m ≠ 0 by omega, show ¬(m + 1 = N) by omega,
      show ¬(m = m - 1) by omega, show ¬(m + 1 = m - 1) by omega, show m - 1 + 1 = m by omega,
      show ¬(m = m + 1) by omega, ↓reduceIte]
  · intro k hk1 hk2 hk3
    have v1 : k.val ≠ m - 1 := fun e ↦ hk1 (Fin.ext e)
    simp [bfdDirichletMatrix_apply, show ¬(m = k.val) from fun e ↦ hk2 (Fin.ext e.symm),
      show ¬(m + 1 = k.val) from fun e ↦ hk3 (Fin.ext e.symm), show ¬(k.val + 1 = m) by omega]
/-- Action of `bfdDirichletMatrix N h c` on the last cell $j = N - 1$ for $2 \le N$. -/
theorem bfdDirichletMatrix_mulVec_last {N : ℕ} (hN : 2 ≤ N) (h c : ℝ) (u : Fin N × Fin 2 → ℝ) :
    (fun r ↦ (bfdDirichletMatrix N h c *ᵥ u) (⟨N - 1, by omega⟩, r)) =
      bfdBlockA h c *ᵥ (fun s ↦ u (⟨N - 2, by omega⟩, s)) +
        dirichletCellNB h c *ᵥ (fun s ↦ u (⟨N - 1, by omega⟩, s)) := by
  ext r; simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.add_apply]
  rw [sum_fin_pair ⟨N - 2, by omega⟩ ⟨N - 1, by omega⟩
    (fun e ↦ by have h0 := congr_arg Fin.val e; dsimp at h0; omega)]
  · simp only [bfdDirichletMatrix_apply, show N - 1 ≠ 0 by omega, show N - 1 + 1 = N by omega,
      show ¬(N - 1 = N - 2) by omega, show ¬(N = N - 2) by omega,
      show N - 2 + 1 = N - 1 by omega, ↓reduceIte]
  · intro k hk1 hk2
    have v1 : k.val ≠ N - 2 := fun e ↦ hk1 (Fin.ext e)
    have v2 : k.val ≠ N - 1 := fun e ↦ hk2 (Fin.ext e)
    simp [bfdDirichletMatrix_apply, v2.symm, show ¬(N - 1 + 1 = k.val) by omega,
      show ¬(k.val + 1 = N - 1) by omega]

/-! ### 2. First-Cell Nodal $P_1$ DG Equivalence and Penalty Uniqueness -/

/-- Eight-parameter penalty tuple $(C_1, C_2, D_1, D_2, E_1, E_2, F_1, F_2)$ on $I_1 = [0, h]$. -/
abbrev DirichletCell1Penalties := Fin 8 → ℝ
/-- Canonical first-cell DG penalty coefficients $(7/3, 1/2, 14/3, 0, -(8c+5)/18, -(c+1)/18,
(8c+5)/9, 0)$ matching the homogeneous 1D Dirichlet BFD stencil on $I_1 = [0, h]$. -/
noncomputable def dirichletCell1Penalties (c : ℝ) : DirichletCell1Penalties :=
  ![7 / 3, 1 / 2, 14 / 3, 0, -(8 * c + 5) / 18, -(c + 1) / 18, (8 * c + 5) / 9, 0]
theorem dirichletCell1Penalties_def (c : ℝ) : dirichletCell1Penalties c =
    ![7 / 3, 1 / 2, 14 / 3, 0, -(8 * c + 5) / 18, -(c + 1) / 18, (8 * c + 5) / 9, 0] := by rfl
@[simp, grind =] theorem dirichletCell1Penalties_apply (c : ℝ) (k : Fin 8) :
    dirichletCell1Penalties c k =
      (![7 / 3, 1 / 2, 14 / 3, 0, -(8 * c + 5) / 18, -(c + 1) / 18, (8 * c + 5) / 9, 0] :
        Fin 8 → ℝ) k := by rfl
/-- Left-hand side $\int_0^h u_{1, t}(x) v(x)\,dx$ of the first-cell nodal $P_1$ DG weak form. -/
noncomputable def dirichletCell1WeakLHS (h : ℝ) (ut v : Fin 2 → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..h,
    dgCellInterp (bfdCellCenter h 0) h ut x * dgCellInterp (bfdCellCenter h 0) h v x
theorem dirichletCell1WeakLHS_def (h : ℝ) (ut v : Fin 2 → ℝ) :
    dirichletCell1WeakLHS h ut v = ∫ x in (0 : ℝ)..h,
      dgCellInterp (bfdCellCenter h 0) h ut x * dgCellInterp (bfdCellCenter h 0) h v x := by rfl
/-- Right-hand side of the first-cell nodal $P_1$ DG weak formulation on $I_1 = [0, h]$ with
$\alpha = 1, \beta = 0$, cell reconstructions `dgCellInterp`, and penalty tuple $P$. -/
noncomputable def dirichletCell1WeakRHS (h : ℝ) (P : DirichletCell1Penalties)
    (u1 u2 v : Fin 2 → ℝ) : ℝ :=
  let c0 := bfdCellCenter h 0; let c1 := bfdCellCenter h 1
  let u10 := dgCellInterp c0 h u1 0; let u1h := dgCellInterp c0 h u1 h
  let u2h := dgCellInterp c1 h u2 h; let d10 := deriv (dgCellInterp c0 h u1) 0
  let d1h := deriv (dgCellInterp c0 h u1) h; let d2h := deriv (dgCellInterp c1 h u2) h
  let v0 := dgCellInterp c0 h v 0; let vh := dgCellInterp c0 h v h
  let dv0 := deriv (dgCellInterp c0 h v) 0; let dvh := deriv (dgCellInterp c0 h v) h
  (-(∫ x in (0 : ℝ)..h, deriv (dgCellInterp c0 h u1) x * deriv (dgCellInterp c0 h v) x) +
    (d1h * vh - d10 * v0) + (P 0 / h * (u2h - u1h) + P 1 * (d2h - d1h)) * vh -
    (P 2 / h * u10 + P 3 * d10) * v0 + (P 4 * (u2h - u1h) + h * P 5 * (d2h - d1h)) * dvh -
    (P 6 * u10 + h * P 7 * d10) * dv0)
theorem dirichletCell1WeakRHS_def (h : ℝ) (P : DirichletCell1Penalties)
    (u1 u2 v : Fin 2 → ℝ) : dirichletCell1WeakRHS h P u1 u2 v =
      let c0 := bfdCellCenter h 0; let c1 := bfdCellCenter h 1
      let u10 := dgCellInterp c0 h u1 0; let u1h := dgCellInterp c0 h u1 h
      let u2h := dgCellInterp c1 h u2 h; let d10 := deriv (dgCellInterp c0 h u1) 0
      let d1h := deriv (dgCellInterp c0 h u1) h; let d2h := deriv (dgCellInterp c1 h u2) h
      let v0 := dgCellInterp c0 h v 0; let vh := dgCellInterp c0 h v h
      let dv0 := deriv (dgCellInterp c0 h v) 0; let dvh := deriv (dgCellInterp c0 h v) h
      (-(∫ x in (0 : ℝ)..h, deriv (dgCellInterp c0 h u1) x * deriv (dgCellInterp c0 h v) x) +
        (d1h * vh - d10 * v0) + (P 0 / h * (u2h - u1h) + P 1 * (d2h - d1h)) * vh -
        (P 2 / h * u10 + P 3 * d10) * v0 + (P 4 * (u2h - u1h) + h * P 5 * (d2h - d1h)) * dvh -
        (P 6 * u10 + h * P 7 * d10) * dv0) := by rfl

private lemma dirichletCell1WeakLHS_eval (h : ℝ) (ut v : Fin 2 → ℝ) :
    dirichletCell1WeakLHS h ut v = v ⬝ᵥ (bfdCellMass h *ᵥ ut) := by
  have heq := intervalIntegral_dgCellInterp_mul (bfdCellCenter h 0) h ut v
  rw [bfdCellCenter_sub_half, Nat.cast_zero, mul_zero,
    show bfdCellCenter h 0 + h / 2 = h by rw [bfdCellCenter_zero]; ring] at heq
  rw [dirichletCell1WeakLHS_def, heq, dotProduct_mulVec, ← mulVec_transpose,
    bfdCellMass_transpose, dotProduct_comm]
private lemma dgCellInterp_cell0_traces {h : ℝ} (hh : h ≠ 0) (w : Fin 2 → ℝ) :
    dgCellInterp (bfdCellCenter h 0) h w 0 = (3 / 2) * w 0 - (1 / 2) * w 1 ∧
      dgCellInterp (bfdCellCenter h 0) h w h = -(1 / 2) * w 0 + (3 / 2) * w 1 ∧
      dgCellInterp (bfdCellCenter h 1) h w h = (3 / 2) * w 0 - (1 / 2) * w 1 :=
  ⟨by simpa using dgCellInterp_left hh (bfdCellCenter h 0) w,
    by simpa [show bfdCellCenter h 0 + h / 2 = h by rw [bfdCellCenter_zero]; ring] using
      dgCellInterp_right hh (bfdCellCenter h 0) w,
    by simpa [bfdCellCenter_succ h 0,
      show bfdCellCenter h 0 + h / 2 = h by rw [bfdCellCenter_zero]; ring] using
      dgCellInterp_shifted_left hh (bfdCellCenter h 0) w⟩
private lemma integral_deriv_cell0 {h : ℝ} (hh : h ≠ 0) (u1 v : Fin 2 → ℝ) :
    (∫ x in (0 : ℝ)..h, deriv (dgCellInterp (bfdCellCenter h 0) h u1) x *
        deriv (dgCellInterp (bfdCellCenter h 0) h v) x) =
      (4 / h) * (u1 1 - u1 0) * (v 1 - v 0) := by
  have heq := intervalIntegral_deriv_dgCellInterp_mul hh (bfdCellCenter h 0) u1 v
  rwa [bfdCellCenter_sub_half, Nat.cast_zero, mul_zero,
    show bfdCellCenter h 0 + h / 2 = h by rw [bfdCellCenter_zero]; ring] at heq

/-- Exact equivalence between the first-cell nodal $P_1$ DG weak formulation on $I_1 = [0, h]$
(with $\alpha = 1, \beta = 0$ and `dirichletCell1Penalties c`) and $u_{1, t} = B u_1 + C u_2$. -/
theorem dirichletCell1_dg_iff_bfd {h : ℝ} (hh : h ≠ 0) (c : ℝ) (ut u1 u2 : Fin 2 → ℝ) :
    (∀ v : Fin 2 → ℝ, dirichletCell1WeakLHS h ut v =
      dirichletCell1WeakRHS h (dirichletCell1Penalties c) u1 u2 v) ↔
      ut = dirichletCell1B h c *ᵥ u1 + bfdBlockC h c *ᵥ u2 := by
  let rhs : Fin 2 → ℝ := bfdCellMass h *ᵥ (dirichletCell1B h c *ᵥ u1 + bfdBlockC h c *ᵥ u2)
  have hrhs_dot : ∀ v : Fin 2 → ℝ,
      dirichletCell1WeakRHS h (dirichletCell1Penalties c) u1 u2 v = v ⬝ᵥ rhs := fun v ↦ by
    rw [dirichletCell1WeakRHS_def]; dsimp only
    rw [integral_deriv_cell0 hh, (dgCellInterp_cell0_traces hh u1).1,
      (dgCellInterp_cell0_traces hh u1).2.1, (dgCellInterp_cell0_traces hh u2).2.2,
      (dgCellInterp_cell0_traces hh v).1, (dgCellInterp_cell0_traces hh v).2.1]
    simp only [rhs, deriv_dgCellInterp, Pi.add_apply, dotProduct, mulVec, Fin.sum_univ_two,
      Fin.isValue, dirichletCell1Penalties_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, bfdCellMass_zero_zero, bfdCellMass_zero_one, bfdCellMass_one_zero,
      bfdCellMass_one_one, dirichletCell1B_zero_zero, dirichletCell1B_zero_one,
      dirichletCell1B_one_zero, dirichletCell1B_one_one, bfdBlockC_zero_zero, bfdBlockC_zero_one,
      bfdBlockC_one_zero, bfdBlockC_one_one]
    field_simp [hh]; ring
  have hinv_eq : bfdCellMassInv h *ᵥ rhs = dirichletCell1B h c *ᵥ u1 + bfdBlockC h c *ᵥ u2 := by
    rw [mulVec_mulVec, bfdCellMassInv_mul_bfdCellMass hh, one_mulVec]
  simp_rw [dirichletCell1WeakLHS_eval, hrhs_dot, forall_dotProduct_bfdCellMass_eq_iff hh, hinv_eq]
/-- Uniqueness of the eight first-cell DG penalty coefficients matching the BFD equation. -/
theorem dirichletCell1_penalty_unique {h : ℝ} (hh : h ≠ 0) (c : ℝ) (P : DirichletCell1Penalties)
    (hmatch : ∀ u1 u2 v : Fin 2 → ℝ,
      dirichletCell1WeakLHS h (dirichletCell1B h c *ᵥ u1 + bfdBlockC h c *ᵥ u2) v =
        dirichletCell1WeakRHS h P u1 u2 v) :
    P = dirichletCell1Penalties c := by
  let Q : Fin 8 → ℝ := fun k ↦ P k - dirichletCell1Penalties c k
  have hQ : ∀ u1 u2 v : Fin 2 → ℝ,
      (Q 0 * ((3 / 2 * u2 0 - 1 / 2 * u2 1) - (-1 / 2 * u1 0 + 3 / 2 * u1 1)) +
        Q 1 * ((2 * u2 1 - 2 * u2 0) - (2 * u1 1 - 2 * u1 0))) * (-1 / 2 * v 0 + 3 / 2 * v 1) -
      (Q 2 * (3 / 2 * u1 0 - 1 / 2 * u1 1) + Q 3 * (2 * u1 1 - 2 * u1 0)) *
        (3 / 2 * v 0 - 1 / 2 * v 1) +
      (Q 4 * ((3 / 2 * u2 0 - 1 / 2 * u2 1) - (-1 / 2 * u1 0 + 3 / 2 * u1 1)) +
        Q 5 * ((2 * u2 1 - 2 * u2 0) - (2 * u1 1 - 2 * u1 0))) * (2 * v 1 - 2 * v 0) -
      (Q 6 * (3 / 2 * u1 0 - 1 / 2 * u1 1) + Q 7 * (2 * u1 1 - 2 * u1 0)) *
        (2 * v 1 - 2 * v 0) = 0 := fun u1 u2 v ↦ by
    have hd : dirichletCell1WeakRHS h P u1 u2 v =
        dirichletCell1WeakRHS h (dirichletCell1Penalties c) u1 u2 v := by
      rw [← hmatch u1 u2 v]; exact (dirichletCell1_dg_iff_bfd hh c _ u1 u2).mpr rfl v
    rw [dirichletCell1WeakRHS_def, dirichletCell1WeakRHS_def] at hd; dsimp only at hd
    rw [(dgCellInterp_cell0_traces hh u1).1, (dgCellInterp_cell0_traces hh u1).2.1,
      (dgCellInterp_cell0_traces hh u2).2.2, (dgCellInterp_cell0_traces hh v).1,
      (dgCellInterp_cell0_traces hh v).2.1] at hd
    simp only [deriv_dgCellInterp] at hd
    apply mul_left_cancel₀ hh; simp only [Q]; field_simp [hh] at hd ⊢; linarith
  have e1 := hQ ![0, 0] ![1, 1] ![1, 1]; have e2 := hQ ![0, 0] ![1, 1] ![3, 1]
  have e3 := hQ ![0, 0] ![1, 3] ![1, 1]; have e4 := hQ ![0, 0] ![1, 3] ![3, 1]
  have e5 := hQ ![1, 1] ![1, 1] ![1, 1]; have e6 := hQ ![1, 1] ![1, 1] ![1, -1]
  have e7 := hQ ![1, 3] ![0, 0] ![1, 1]; have e8 := hQ ![1, 3] ![0, 0] ![1, -1]
  norm_num at e1 e2 e3 e4 e5 e6 e7 e8
  have q3 : Q 3 = 0 := by linarith
  have q6 : Q 6 = 0 := by linarith
  have q7 : Q 7 = 0 := by linarith
  ext k; exact sub_eq_zero.mp (by fin_cases k <;> assumption : Q k = 0)

/-! ### 3. Interface Functional $\Theta_{3/2}$ and Strict Eigenvalue Negativity -/

/-- Interface stability functional $\Theta_{3/2}$ at $x_{3/2} = h$ on `dgCellInterp`. -/
noncomputable def thetaDirichlet32 (h c β : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  let u1 : Fin 2 → ℝ := ![x 0, x 1]; let u2 : Fin 2 → ℝ := ![x 2, x 3]
  let um := dgCellInterp (bfdCellCenter h 0) h u1 h
  let up := dgCellInterp (bfdCellCenter h 1) h u2 h
  let uxm := deriv (dgCellInterp (bfdCellCenter h 0) h u1) h
  let uxp := deriv (dgCellInterp (bfdCellCenter h 1) h u2) h
  (uxm * um - (β * uxm + (1 - β) * uxp) * up + (-(7 / 3) / h * um - (1 / 2) * uxm) * um -
    ((7 / 3) / h * (up - um) + (-1 / 2 + β) * (uxp - uxm)) * up +
    (-(-(8 * c + 5) / 18) * um - h * (-(c + 1) / 18) * uxm) * uxm -
    ((8 * c + 5) / 18 * (up - um) + h * (-(c + 1) / 18) * (uxp - uxm)) * uxp -
    (1 / 2) * (∫ y in (0 : ℝ)..h, (deriv (dgCellInterp (bfdCellCenter h 0) h u1) y) ^ 2) -
    (1 / 2) * (∫ y in h..(2 * h), (deriv (dgCellInterp (bfdCellCenter h 1) h u2) y) ^ 2))
theorem thetaDirichlet32_def (h c β : ℝ) (x : Fin 4 → ℝ) : thetaDirichlet32 h c β x =
    let u1 : Fin 2 → ℝ := ![x 0, x 1]; let u2 : Fin 2 → ℝ := ![x 2, x 3]
    let um := dgCellInterp (bfdCellCenter h 0) h u1 h
    let up := dgCellInterp (bfdCellCenter h 1) h u2 h
    let uxm := deriv (dgCellInterp (bfdCellCenter h 0) h u1) h
    let uxp := deriv (dgCellInterp (bfdCellCenter h 1) h u2) h
    (uxm * um - (β * uxm + (1 - β) * uxp) * up + (-(7 / 3) / h * um - (1 / 2) * uxm) * um -
      ((7 / 3) / h * (up - um) + (-1 / 2 + β) * (uxp - uxm)) * up +
      (-(-(8 * c + 5) / 18) * um - h * (-(c + 1) / 18) * uxm) * uxm -
      ((8 * c + 5) / 18 * (up - um) + h * (-(c + 1) / 18) * (uxp - uxm)) * uxp -
      (1 / 2) * (∫ y in (0 : ℝ)..h, (deriv (dgCellInterp (bfdCellCenter h 0) h u1) y) ^ 2) -
      (1 / 2) * (∫ y in h..(2 * h), (deriv (dgCellInterp (bfdCellCenter h 1) h u2) y) ^ 2)) := by
  rfl
/-- Symmetric $4 \times 4$ matrix $M$ representing the quadratic form $\Theta_{3/2} = x^T M x$. -/
noncomputable def thetaDirichletMatrix (h c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (36 * h)) • Matrix.of
    ![![3 * (8 * c - 19), 71 - 40 * c, -(1 / 2) * (7 - 8 * c), (1 / 2) * (1 - 8 * c)],
      ![71 - 40 * c, 56 * c - 169, (1 / 2) * (113 - 40 * c), (1 / 2) * (40 * c - 23)],
      ![(1 / 2) * (8 * c - 7), (1 / 2) * (113 - 40 * c), 56 * c - 169, 71 - 40 * c],
      ![(1 / 2) * (1 - 8 * c), (1 / 2) * (40 * c - 23), 71 - 40 * c, 3 * (8 * c - 19)]]
theorem thetaDirichletMatrix_def (h c : ℝ) : thetaDirichletMatrix h c = (1 / (36 * h)) • Matrix.of
    ![![3 * (8 * c - 19), 71 - 40 * c, -(1 / 2) * (7 - 8 * c), (1 / 2) * (1 - 8 * c)],
      ![71 - 40 * c, 56 * c - 169, (1 / 2) * (113 - 40 * c), (1 / 2) * (40 * c - 23)],
      ![(1 / 2) * (8 * c - 7), (1 / 2) * (113 - 40 * c), 56 * c - 169, 71 - 40 * c],
      ![(1 / 2) * (1 - 8 * c), (1 / 2) * (40 * c - 23), 71 - 40 * c, 3 * (8 * c - 19)]] := by rfl
@[simp, grind =] theorem thetaDirichletMatrix_apply (h c : ℝ) (i j : Fin 4) :
    thetaDirichletMatrix h c i j = (1 / (36 * h)) *
      (![![3 * (8 * c - 19), 71 - 40 * c, -(1 / 2) * (7 - 8 * c), (1 / 2) * (1 - 8 * c)],
        ![71 - 40 * c, 56 * c - 169, (1 / 2) * (113 - 40 * c), (1 / 2) * (40 * c - 23)],
        ![(1 / 2) * (8 * c - 7), (1 / 2) * (113 - 40 * c), 56 * c - 169, 71 - 40 * c],
        ![(1 / 2) * (1 - 8 * c), (1 / 2) * (40 * c - 23), 71 - 40 * c, 3 * (8 * c - 19)]] :
        Fin 4 → Fin 4 → ℝ) i j := by rfl

/-- Symmetry (`Matrix.IsHermitian`) of `thetaDirichletMatrix h c`. -/
theorem isHermitian_thetaDirichletMatrix (h c : ℝ) : (thetaDirichletMatrix h c).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [thetaDirichletMatrix_apply] <;> ring
/-- Exact quadratic-form representation $\Theta_{3/2} = x^T M x$ for every $\beta$. -/
theorem thetaDirichlet32_eq_quadratic {h : ℝ} (hh : h ≠ 0) (c β : ℝ) (x : Fin 4 → ℝ) :
    thetaDirichlet32 h c β x = x ⬝ᵥ (thetaDirichletMatrix h c *ᵥ x) := by
  have hint1 : (∫ y in (0 : ℝ)..h,
      (deriv (dgCellInterp (bfdCellCenter h 0) h ![x 0, x 1]) y) ^ 2) =
      (4 / h) * (x 1 - x 0) * (x 1 - x 0) := by
    simp_rw [sq]; simpa using integral_deriv_cell0 hh ![x 0, x 1] ![x 0, x 1]
  have hint2 : (∫ y in h..(2 * h),
      (deriv (dgCellInterp (bfdCellCenter h 1) h ![x 2, x 3]) y) ^ 2) =
      (4 / h) * (x 3 - x 2) * (x 3 - x 2) := by
    simp_rw [sq]
    have heq := intervalIntegral_deriv_dgCellInterp_mul hh (bfdCellCenter h 1) ![x 2, x 3]
      ![x 2, x 3]
    rw [bfdCellCenter_sub_half, Nat.cast_one, mul_one,
      show bfdCellCenter h 1 + h / 2 = 2 * h by
        rw [bfdCellCenter_succ, bfdCellCenter_zero]; ring] at heq
    simpa using heq
  rw [thetaDirichlet32_def]; dsimp only
  rw [hint1, hint2, (dgCellInterp_cell0_traces hh ![x 0, x 1]).2.1,
    (dgCellInterp_cell0_traces hh ![x 2, x 3]).2.2]
  simp only [deriv_dgCellInterp, cons_val_zero, cons_val_one, dotProduct, mulVec,
    Fin.sum_univ_four, Fin.isValue, thetaDirichletMatrix_apply]
  norm_num; field_simp [hh]; ring
/-- Independence of `thetaDirichlet32` from the numerical flux parameter $\beta$. -/
theorem thetaDirichlet32_indep_beta {h : ℝ} (hh : h ≠ 0) (c β₁ β₂ : ℝ) (x : Fin 4 → ℝ) :
    thetaDirichlet32 h c β₁ x = thetaDirichlet32 h c β₂ x := by
  rw [thetaDirichlet32_eq_quadratic hh c β₁ x, thetaDirichlet32_eq_quadratic hh c β₂ x]

private lemma sq_zero {s : ℝ} (hs : s ^ 2 ≤ 0) : s = 0 := by
  by_contra hne; nlinarith [mul_self_pos.mpr hne]
private lemma convex_sos_eq_zero {c A B : ℝ} (hc : -1 ≤ c ∧ c ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hle : ((1 - c) / 2) * A + ((1 + c) / 2) * B ≤ 0) : A = 0 ∨ B = 0 := by
  rcases lt_or_ge 0 ((1 - c) / 2) with h1 | h1
  · exact Or.inl (by nlinarith [mul_nonneg (by linarith : 0 ≤ (1 + c) / 2) hB])
  · exact Or.inr (by nlinarith [mul_nonneg (by linarith : 0 ≤ (1 - c) / 2) hA])
private lemma upper_tri4_zero {x : Fin 4 → ℝ} (c01 c02 c03 c12 c13 c23 : ℝ)
    {k0 k1 k2 k3 : ℝ} (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3)
    (h : k0 * (x 0 + c01 * x 1 + c02 * x 2 + c03 * x 3) ^ 2 +
      k1 * (x 1 + c12 * x 2 + c13 * x 3) ^ 2 + k2 * (x 2 + c23 * x 3) ^ 2 + k3 * (x 3) ^ 2 = 0) :
    x = 0 := by
  set s0 := x 0 + c01 * x 1 + c02 * x 2 + c03 * x 3
  set s1 := x 1 + c12 * x 2 + c13 * x 3; set s2 := x 2 + c23 * x 3
  have z3 := sq_zero (s := x 3) (by nlinarith [sq_nonneg s0, sq_nonneg s1, sq_nonneg s2])
  have z2 := sq_zero (s := s2) (by nlinarith [sq_nonneg s0, sq_nonneg s1, sq_nonneg (x 3)])
  have z1 := sq_zero (s := s1) (by nlinarith [sq_nonneg s0, sq_nonneg s2, sq_nonneg (x 3)])
  have z0 := sq_zero (s := s0) (by nlinarith [sq_nonneg s1, sq_nonneg s2, sq_nonneg (x 3)])
  have x2 : x 2 = 0 := by linarith [show s2 = x 2 + c23 * x 3 from rfl, congr_arg (c23 * ·) z3]
  have x1 : x 1 = 0 := by
    linarith [show s1 = x 1 + c12 * x 2 + c13 * x 3 from rfl, congr_arg (c12 * ·) x2,
      congr_arg (c13 * ·) z3]
  have x0 : x 0 = 0 := by
    linarith [show s0 = x 0 + c01 * x 1 + c02 * x 2 + c03 * x 3 from rfl,
      congr_arg (c01 * ·) x1, congr_arg (c02 * ·) x2, congr_arg (c03 * ·) z3]
  ext i; fin_cases i <;> assumption
private lemma thetaDirichlet_scaled_pos {h c : ℝ} (hh : 0 < h) (hc : -1 ≤ c ∧ c ≤ 1)
    {x : Fin 4 → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ ((-((36 * h) • thetaDirichletMatrix h c)) *ᵥ x) := by
  have hlin : x ⬝ᵥ ((-((36 * h) • thetaDirichletMatrix h c)) *ᵥ x) =
      ((1 - c) / 2) *
        (81 * (x 0 + (-37 / 27) * x 1 + (5 / 54) * x 2 + (-1 / 18) * x 3) ^ 2 +
          (656 / 9) * (x 1 + (-149 / 164) * x 2 + (57 / 164) * x 3) ^ 2 +
          (26919 / 164) * (x 2 + (-4787 / 8973) * x 3) ^ 2 + (75460 / 2991) * (x 3) ^ 2) +
      ((1 + c) / 2) *
        (33 * (x 0 + (-31 / 33) * x 1 + (-1 / 66) * x 2 + (7 / 66) * x 3) ^ 2 +
          (2768 / 33) * (x 1 + (-305 / 692) * x 2 + (-43 / 692) * x 3) ^ 2 +
          (66915 / 692) * (x 2 + (-4601 / 13383) * x 3) ^ 2 + (279380 / 13383) * (x 3) ^ 2) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_four]
    dsimp [thetaDirichletMatrix]; field_simp [hh.ne']; ring
  rw [hlin]; by_contra hle; push Not at hle; apply hx
  rcases convex_sos_eq_zero hc (by positivity) (by positivity) hle with hA0 | hB0
  · exact upper_tri4_zero (-37 / 27) (5 / 54) (-1 / 18) (-149 / 164) (57 / 164) (-4787 / 8973)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0
  · exact upper_tri4_zero (-31 / 33) (-1 / 66) (7 / 66) (-305 / 692) (-43 / 692) (-4601 / 13383)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB0

/-- Symmetry (`Matrix.IsHermitian`) of $(36 h) M$. -/
theorem isHermitian_thirtySix_mul_thetaDirichletMatrix (h c : ℝ) :
    (((36 * h) • thetaDirichletMatrix h c)).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [thetaDirichletMatrix_apply] <;> ring
/-- Strict positive definiteness of $-(36 h) M$ for all $0 < h$ and $-1 \le c \le 1$. -/
theorem posDef_neg_thirtySix_mul_thetaDirichletMatrix {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) : (-((36 * h) • thetaDirichletMatrix h c)).PosDef :=
  PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [thetaDirichletMatrix_apply] <;> ring)
    fun _ hx ↦ by simpa using thetaDirichlet_scaled_pos hh hc hx
/-- Every eigenvalue of $36 h \cdot M$ is strictly negative for all $0 < h$ and $-1 \le c \le 1$. -/
theorem eigenvalues_thirtySix_mul_thetaDirichletMatrix_neg {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) (i : Fin 4) :
    (isHermitian_thirtySix_mul_thetaDirichletMatrix h c).eigenvalues i < 0 := by
  let hH := isHermitian_thirtySix_mul_thetaDirichletMatrix h c
  let v : Fin 4 → ℝ := ⇑(hH.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hH.eigenvectorBasis.orthonormal.ne_zero i (by ext k; exact congr_fun hv0 k)
  have heig : hH.eigenvalues i = v ⬝ᵥ (((36 * h) • thetaDirichletMatrix h c) *ᵥ v) := by
    simpa [v] using hH.eigenvalues_eq i
  have hpos := thetaDirichlet_scaled_pos hh hc hv_ne
  simp only [neg_mulVec, dotProduct_neg] at hpos; linarith
/-- Every eigenvalue of $36 h \cdot M$ is non-positive for all $0 < h$ and $-1 \le c \le 1$. -/
theorem eigenvalues_thirtySix_mul_thetaDirichletMatrix_nonpos {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) (i : Fin 4) :
    (isHermitian_thirtySix_mul_thetaDirichletMatrix h c).eigenvalues i ≤ 0 :=
  (eigenvalues_thirtySix_mul_thetaDirichletMatrix_neg hh hc i).le
/-- Non-positivity of $x^T M x = \Theta_{3/2}$ for all $0 < h$, $-1 \le c \le 1$, and $x$. -/
theorem thetaDirichletMatrix_quad_nonpos {h c : ℝ} (hh : 0 < h) (hc : -1 ≤ c ∧ c ≤ 1)
    (x : Fin 4 → ℝ) : x ⬝ᵥ (thetaDirichletMatrix h c *ᵥ x) ≤ 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos := thetaDirichlet_scaled_pos hh hc hx
    simp only [neg_mulVec, smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul] at hpos
    nlinarith

/-! ### 4. Global Telescoping DG Energy Identity and Strict Semiboundedness -/

/-- Scaled outer-boundary DG energy quadratic form at $x = 0$ (and symmetrically at $x = \pi$). -/
noncomputable def dirichletBoundaryQuad (c u0 u1 : ℝ) : ℝ :=
  let up := 3 / 2 * u0 - 1 / 2 * u1; let ux := -2 * u0 + 2 * u1
  (-(ux * up) - 14 / 3 * up ^ 2 - (8 * c + 5) / 9 * up * ux - 1 / 2 * ux ^ 2)
theorem dirichletBoundaryQuad_def (c u0 u1 : ℝ) : dirichletBoundaryQuad c u0 u1 =
    let up := 3 / 2 * u0 - 1 / 2 * u1; let ux := -2 * u0 + 2 * u1
    (-(ux * up) - 14 / 3 * up ^ 2 - (8 * c + 5) / 9 * up * ux - 1 / 2 * ux ^ 2) := by rfl
/-- Scaled interior-interface DG energy quadratic form across adjacent cells $(I_k, I_{k+1})$. -/
noncomputable def dirichletInterfaceQuad (c u0 u1 u2 u3 : ℝ) : ℝ :=
  let um := -1 / 2 * u0 + 3 / 2 * u1; let up := 3 / 2 * u2 - 1 / 2 * u3
  let uxm := -2 * u0 + 2 * u1; let uxp := -2 * u2 + 2 * u3
  ((-(1 / 2) * uxm ^ 2 + uxm * um + (7 / 3 * (up - um) + 1 / 2 * (uxp - uxm)) * um +
      (-(8 * c + 5) / 18 * (up - um) - (c + 1) / 18 * (uxp - uxm)) * uxm) +
    (-(1 / 2) * uxp ^ 2 - uxp * up - (7 / 3 * (up - um) - 1 / 2 * (uxp - uxm)) * up -
      ((8 * c + 5) / 18 * (up - um) - (c + 1) / 18 * (uxp - uxm)) * uxp))
theorem dirichletInterfaceQuad_def (c u0 u1 u2 u3 : ℝ) :
    dirichletInterfaceQuad c u0 u1 u2 u3 =
      let um := -1 / 2 * u0 + 3 / 2 * u1; let up := 3 / 2 * u2 - 1 / 2 * u3
      let uxm := -2 * u0 + 2 * u1; let uxp := -2 * u2 + 2 * u3
      ((-(1 / 2) * uxm ^ 2 + uxm * um + (7 / 3 * (up - um) + 1 / 2 * (uxp - uxm)) * um +
          (-(8 * c + 5) / 18 * (up - um) - (c + 1) / 18 * (uxp - uxm)) * uxm) +
        (-(1 / 2) * uxp ^ 2 - uxp * up - (7 / 3 * (up - um) - 1 / 2 * (uxp - uxm)) * up -
          ((8 * c + 5) / 18 * (up - um) - (c + 1) / 18 * (uxp - uxm)) * uxp)) := by rfl

private noncomputable def rightHalfQuad (c u0 u1 u2 u3 : ℝ) : ℝ :=
  let um := -1 / 2 * u0 + 3 / 2 * u1; let up := 3 / 2 * u2 - 1 / 2 * u3
  let uxm := -2 * u0 + 2 * u1; let uxp := -2 * u2 + 2 * u3
  (-(1 / 2) * uxm ^ 2 + uxm * um + (7 / 3 * (up - um) + 1 / 2 * (uxp - uxm)) * um +
    (-(8 * c + 5) / 18 * (up - um) - (c + 1) / 18 * (uxp - uxm)) * uxm)
private noncomputable def leftHalfQuad (c um2 um1 u0 u1 : ℝ) : ℝ :=
  let um := -1 / 2 * um2 + 3 / 2 * um1; let up := 3 / 2 * u0 - 1 / 2 * u1
  let uxm := -2 * um2 + 2 * um1; let uxp := -2 * u0 + 2 * u1
  (-(1 / 2) * uxp ^ 2 - uxp * up - (7 / 3 * (up - um) - 1 / 2 * (uxp - uxm)) * up -
    ((8 * c + 5) / 18 * (up - um) - (c + 1) / 18 * (uxp - uxm)) * uxp)
private lemma cellQuad_identities {h : ℝ} (hh : h ≠ 0) (c a0 a1 b0 b1 c0 c1 : ℝ) :
    (![b0, b1] : Fin 2 → ℝ) ⬝ᵥ
        (bfdCellMass h *ᵥ (dirichletCell1B h c *ᵥ ![b0, b1] + bfdBlockC h c *ᵥ ![c0, c1])) =
      (1 / h) * (dirichletBoundaryQuad c b0 b1 + rightHalfQuad c b0 b1 c0 c1) ∧
    (![b0, b1] : Fin 2 → ℝ) ⬝ᵥ
        (bfdCellMass h *ᵥ (bfdBlockA h c *ᵥ ![a0, a1] + bfdBlockB h c *ᵥ ![b0, b1] +
          bfdBlockC h c *ᵥ ![c0, c1])) =
      (1 / h) * (leftHalfQuad c a0 a1 b0 b1 + rightHalfQuad c b0 b1 c0 c1) ∧
    (![b0, b1] : Fin 2 → ℝ) ⬝ᵥ
        (bfdCellMass h *ᵥ (bfdBlockA h c *ᵥ ![a0, a1] + dirichletCellNB h c *ᵥ ![b0, b1])) =
      (1 / h) * (leftHalfQuad c a0 a1 b0 b1 + dirichletBoundaryQuad c b1 b0) := by
  unfold dirichletBoundaryQuad rightHalfQuad leftHalfQuad; refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Pi.add_apply, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, cons_val_zero,
      cons_val_one, bfdCellMass_zero_zero, bfdCellMass_zero_one, bfdCellMass_one_zero,
      bfdCellMass_one_one, dirichletCell1B_zero_zero, dirichletCell1B_zero_one,
      dirichletCell1B_one_zero, dirichletCell1B_one_one, dirichletCellNB_zero_zero,
      dirichletCellNB_zero_one, dirichletCellNB_one_zero, dirichletCellNB_one_one,
      bfdBlockA_zero_zero, bfdBlockA_zero_one, bfdBlockA_one_zero, bfdBlockA_one_one,
      bfdBlockB_zero_zero, bfdBlockB_zero_one, bfdBlockB_one_zero, bfdBlockB_one_one,
      bfdBlockC_zero_zero, bfdBlockC_zero_one, bfdBlockC_one_zero, bfdBlockC_one_one] <;>
    field_simp [hh] <;> ring
private lemma dirichletBoundaryQuad_nonpos_and_eq_zero {c u0 u1 : ℝ} (hc : -1 ≤ c ∧ c ≤ 1) :
    dirichletBoundaryQuad c u0 u1 ≤ 0 ∧
      (dirichletBoundaryQuad c u0 u1 = 0 → u0 = 0 ∧ u1 = 0) := by
  set a0 := u0 - 25 / 63 * u1; set b0 := u0 - 11 / 93 * u1
  have hid : -dirichletBoundaryQuad c u0 u1 =
      ((1 - c) / 2) * (21 / 2 * a0 ^ 2 + 160 / 189 * u1 ^ 2) +
      ((1 + c) / 2) * (31 / 6 * b0 ^ 2 + 544 / 837 * u1 ^ 2) := by
    unfold dirichletBoundaryQuad; simp only [a0, b0]; ring
  have h1 : 0 ≤ (1 - c) / 2 := by linarith
  have h2 : 0 ≤ (1 + c) / 2 := by linarith
  have hnn : 0 ≤ -dirichletBoundaryQuad c u0 u1 := by rw [hid]; positivity
  refine ⟨by linarith, fun h0 ↦ ?_⟩
  have hle : ((1 - c) / 2) * (21 / 2 * a0 ^ 2 + 160 / 189 * u1 ^ 2) +
      ((1 + c) / 2) * (31 / 6 * b0 ^ 2 + 544 / 837 * u1 ^ 2) ≤ 0 := by linarith
  rcases convex_sos_eq_zero hc (by positivity) (by positivity) hle with hA | hB
  · have e1 := sq_zero (s := u1) (by linarith [sq_nonneg a0])
    have e0 := sq_zero (s := a0) (by linarith [sq_nonneg u1])
    exact ⟨by linarith [show a0 = u0 - 25 / 63 * u1 from rfl], e1⟩
  · have e1 := sq_zero (s := u1) (by linarith [sq_nonneg b0])
    have e0 := sq_zero (s := b0) (by linarith [sq_nonneg u1])
    exact ⟨by linarith [show b0 = u0 - 11 / 93 * u1 from rfl], e1⟩
private lemma dirichletInterfaceQuad_nonpos_and_const {c u0 u1 u2 u3 : ℝ}
    (hc : -1 ≤ c ∧ c ≤ 1) :
    dirichletInterfaceQuad c u0 u1 u2 u3 ≤ 0 ∧
      (dirichletInterfaceQuad c u0 u1 u2 u3 = 0 → u1 = u0 ∧ u2 = u1 ∧ u3 = u2) := by
  set d0 := u1 - u0; set d1 := u2 - u1; set d2 := u3 - u2
  set a0 := d0 - 10 / 27 * d1 + 1 / 9 * d2; set a1 := d1 - 15 / 41 * d2
  set b0 := d0 + 2 / 33 * d1 - 7 / 33 * d2; set b1 := d1 + 5 / 173 * d2
  have hid : -dirichletInterfaceQuad c u0 u1 u2 u3 =
      ((1 - c) / 2) * (9 / 4 * a0 ^ 2 + 164 / 81 * a1 ^ 2 + 80 / 41 * d2 ^ 2) +
      ((1 + c) / 2) * (11 / 12 * b0 ^ 2 + 692 / 297 * b1 ^ 2 + 1360 / 1557 * d2 ^ 2) := by
    unfold dirichletInterfaceQuad; simp only [a0, a1, b0, b1, d0, d1, d2]; ring
  have h1 : 0 ≤ (1 - c) / 2 := by linarith
  have h2 : 0 ≤ (1 + c) / 2 := by linarith
  have hnn : 0 ≤ -dirichletInterfaceQuad c u0 u1 u2 u3 := by rw [hid]; positivity
  refine ⟨by linarith, fun h0 ↦ ?_⟩
  have hle : ((1 - c) / 2) * (9 / 4 * a0 ^ 2 + 164 / 81 * a1 ^ 2 + 80 / 41 * d2 ^ 2) +
      ((1 + c) / 2) * (11 / 12 * b0 ^ 2 + 692 / 297 * b1 ^ 2 + 1360 / 1557 * d2 ^ 2) ≤ 0 := by
    linarith
  rcases convex_sos_eq_zero hc (by positivity) (by positivity) hle with hA | hB
  · have e2 := sq_zero (s := d2) (by linarith [sq_nonneg a0, sq_nonneg a1])
    have e1 := sq_zero (s := a1) (by linarith [sq_nonneg a0, sq_nonneg d2])
    have e0 := sq_zero (s := a0) (by linarith [sq_nonneg a1, sq_nonneg d2])
    simp only [a0, a1, d0, d1, d2] at e0 e1 e2; exact ⟨by linarith, by linarith, by linarith⟩
  · have e2 := sq_zero (s := d2) (by linarith [sq_nonneg b0, sq_nonneg b1])
    have e1 := sq_zero (s := b1) (by linarith [sq_nonneg b0, sq_nonneg d2])
    have e0 := sq_zero (s := b0) (by linarith [sq_nonneg b1, sq_nonneg d2])
    simp only [b0, b1, d0, d1, d2] at e0 e1 e2; exact ⟨by linarith, by linarith, by linarith⟩

/-- Global telescoping DG energy identity across all $N \ge 2$ cells in the `bfdDirichletMass`
inner product. -/
theorem dotProduct_bfdDirichletMass_bfdDirichletMatrix_eq {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : h ≠ 0)
    (c : ℝ) (u : Fin N × Fin 2 → ℝ) :
    u ⬝ᵥ (bfdDirichletMass N h *ᵥ (bfdDirichletMatrix N h c *ᵥ u)) =
      (1 / h) *
        (dirichletBoundaryQuad c (u (⟨0, by omega⟩, 0)) (u (⟨0, by omega⟩, 1)) +
          (∑ k ∈ Finset.range (N - 1),
            if hk : k + 1 < N then
              dirichletInterfaceQuad c (u (⟨k, by omega⟩, 0)) (u (⟨k, by omega⟩, 1))
                (u (⟨k + 1, hk⟩, 0)) (u (⟨k + 1, hk⟩, 1))
            else 0) +
          dirichletBoundaryQuad c (u (⟨N - 1, by omega⟩, 1)) (u (⟨N - 1, by omega⟩, 0))) := by
  have hfin2 : ∀ w : Fin 2 → ℝ, w = ![w 0, w 1] := fun w ↦ by ext r; fin_cases r <;> rfl
  let cellTerm (j : Fin N) : ℝ :=
    (fun r ↦ u (j, r)) ⬝ᵥ (bfdCellMass h *ᵥ (fun s ↦ (bfdDirichletMatrix N h c *ᵥ u) (j, s)))
  let f : ℕ → ℝ := fun m ↦ if hm : m < N then cellTerm ⟨m, hm⟩ else 0
  let g : ℕ → ℝ := fun k ↦ if hk : k + 1 < N then dirichletInterfaceQuad c (u (⟨k, by omega⟩, 0))
    (u (⟨k, by omega⟩, 1)) (u (⟨k + 1, hk⟩, 0)) (u (⟨k + 1, hk⟩, 1)) else 0
  have h0 : f 0 = (1 / h) * (dirichletBoundaryQuad c (u (⟨0, by omega⟩, 0))
      (u (⟨0, by omega⟩, 1)) + rightHalfQuad c (u (⟨0, by omega⟩, 0)) (u (⟨0, by omega⟩, 1))
        (u (⟨1, by omega⟩, 0)) (u (⟨1, by omega⟩, 1))) := by
    simp only [f, show 0 < N by omega, ↓reduceDIte, cellTerm, bfdDirichletMatrix_mulVec_first hN]
    rw [hfin2 (fun r ↦ u (⟨0, by omega⟩, r)), hfin2 (fun s ↦ u (⟨1, by omega⟩, s))]
    exact (cellQuad_identities hh c 0 0 _ _ _ _).1
  have hmid : ∀ (m : ℕ) (hm1 : 0 < m) (hm2 : m + 1 < N), f m = (1 / h) *
      (leftHalfQuad c (u (⟨m - 1, by omega⟩, 0)) (u (⟨m - 1, by omega⟩, 1))
        (u (⟨m, by omega⟩, 0)) (u (⟨m, by omega⟩, 1)) + rightHalfQuad c (u (⟨m, by omega⟩, 0))
        (u (⟨m, by omega⟩, 1)) (u (⟨m + 1, hm2⟩, 0)) (u (⟨m + 1, hm2⟩, 1))) := fun m hm1 hm2 ↦ by
    simp only [f, show m < N by omega, ↓reduceDIte, cellTerm,
      bfdDirichletMatrix_mulVec_interior hm1 hm2]
    rw [hfin2 (fun s ↦ u (⟨m - 1, by omega⟩, s)), hfin2 (fun r ↦ u (⟨m, by omega⟩, r)),
      hfin2 (fun s ↦ u (⟨m + 1, hm2⟩, s))]; exact (cellQuad_identities hh c _ _ _ _ _ _).2.1
  have hlast : f (N - 1) = (1 / h) *
      (leftHalfQuad c (u (⟨N - 2, by omega⟩, 0)) (u (⟨N - 2, by omega⟩, 1))
        (u (⟨N - 1, by omega⟩, 0)) (u (⟨N - 1, by omega⟩, 1)) +
        dirichletBoundaryQuad c (u (⟨N - 1, by omega⟩, 1)) (u (⟨N - 1, by omega⟩, 0))) := by
    simp only [f, show N - 1 < N by omega, ↓reduceDIte, cellTerm, bfdDirichletMatrix_mulVec_last hN]
    rw [hfin2 (fun s ↦ u (⟨N - 2, by omega⟩, s)), hfin2 (fun r ↦ u (⟨N - 1, by omega⟩, r))]
    exact (cellQuad_identities hh c _ _ _ _ 0 0).2.2
  have hglue : ∀ u0 u1 u2 u3 : ℝ, rightHalfQuad c u0 u1 u2 u3 + leftHalfQuad c u0 u1 u2 u3 =
      dirichletInterfaceQuad c u0 u1 u2 u3 := fun _ _ _ _ ↦ by
    unfold dirichletInterfaceQuad rightHalfQuad leftHalfQuad; ring
  have hsplit : ∀ (M : ℕ) (hM : M + 1 < N), (∑ m ∈ Finset.range (M + 1), f m) = (1 / h) *
      (dirichletBoundaryQuad c (u (⟨0, by omega⟩, 0)) (u (⟨0, by omega⟩, 1)) +
        (∑ k ∈ Finset.range M, g k) + rightHalfQuad c (u (⟨M, by omega⟩, 0)) (u (⟨M, by omega⟩, 1))
          (u (⟨M + 1, hM⟩, 0)) (u (⟨M + 1, hM⟩, 1))) := by
    intro M; induction M with
    | zero => intro _; rw [Finset.sum_range_one, Finset.sum_range_zero, add_zero, h0]
    | succ M ih =>
      intro hM; rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ,
        hmid (M + 1) (by omega) hM]
      have hgM : g M = dirichletInterfaceQuad c (u (⟨M, by omega⟩, 0)) (u (⟨M, by omega⟩, 1))
          (u (⟨M + 1, by omega⟩, 0)) (u (⟨M + 1, by omega⟩, 1)) := by
        simp only [g, show M + 1 < N by omega, ↓reduceDIte]
      have hm1 : (⟨M + 1 - 1, by omega⟩ : Fin N) = ⟨M, by omega⟩ := Fin.ext rfl
      rw [hm1, hgM, ← hglue]; ring
  rw [bfdDirichletMass_dotProduct_mulVec]
  change (∑ j : Fin N, cellTerm j) = (1 / h) * (_ + (∑ k ∈ Finset.range (N - 1), g k) + _)
  have hsum_eq : (∑ j : Fin N, cellTerm j) = ∑ m ∈ Finset.range N, f m := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [f, j.isLt]
  rw [hsum_eq, congr_arg Finset.range (show N = (N - 1) + 1 by omega), Finset.sum_range_succ,
    congr_arg Finset.range (show N - 1 = (N - 2) + 1 by omega), hsplit (N - 2) (by omega), hlast,
    Finset.sum_range_succ]
  have hidx : (⟨N - 2 + 1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hg_last : g (N - 2) = dirichletInterfaceQuad c (u (⟨N - 2, by omega⟩, 0))
      (u (⟨N - 2, by omega⟩, 1)) (u (⟨N - 1, by omega⟩, 0)) (u (⟨N - 1, by omega⟩, 1)) := by
    simp only [g, show N - 2 + 1 < N by omega, ↓reduceDIte, hidx]
  rw [hidx, hg_last, ← hglue]; ring
/-- Global strict DG energy dissipativity of `bfdDirichletMatrix N h c`: for all $2 \le N$, $0 < h$,
$-1 \le c \le 1$, and $u \ne 0$, the `bfdDirichletMass`-weighted quadratic form is $< 0$. -/
theorem bfdDirichletMatrix_energy_neg {N : ℕ} (hN : 2 ≤ N) {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) {u : Fin N × Fin 2 → ℝ} (hu : u ≠ 0) :
    u ⬝ᵥ (bfdDirichletMass N h *ᵥ (bfdDirichletMatrix N h c *ᵥ u)) < 0 := by
  let g : ℕ → ℝ := fun k ↦ if hk : k + 1 < N then dirichletInterfaceQuad c (u (⟨k, by omega⟩, 0))
    (u (⟨k, by omega⟩, 1)) (u (⟨k + 1, hk⟩, 0)) (u (⟨k + 1, hk⟩, 1)) else 0
  have hg_le : ∀ k, g k ≤ 0 := fun k ↦ by
    dsimp only [g]; split_ifs with hk
    · exact (dirichletInterfaceQuad_nonpos_and_const hc).1
    · exact le_rfl
  rw [dotProduct_bfdDirichletMass_bfdDirichletMatrix_eq hN hh.ne' c u]
  change (1 / h) * (_ + (∑ k ∈ Finset.range (N - 1), g k) + _) < 0
  have hL := (dirichletBoundaryQuad_nonpos_and_eq_zero (u0 := u (⟨0, by omega⟩, 0))
    (u1 := u (⟨0, by omega⟩, 1)) hc).1
  have hR := (dirichletBoundaryQuad_nonpos_and_eq_zero (u0 := u (⟨N - 1, by omega⟩, 1))
    (u1 := u (⟨N - 1, by omega⟩, 0)) hc).1
  have hsum_le : (∑ k ∈ Finset.range (N - 1), g k) ≤ 0 := Finset.sum_nonpos fun k _ ↦ hg_le k
  refine mul_neg_of_pos_of_neg (one_div_pos.mpr hh) ?_
  by_contra hge; push Not at hge
  obtain ⟨hu00, hu01⟩ := (dirichletBoundaryQuad_nonpos_and_eq_zero
    (u0 := u (⟨0, by omega⟩, 0)) (u1 := u (⟨0, by omega⟩, 1)) hc).2 (by linarith)
  have hall_int : ∀ k ∈ Finset.range (N - 1), g k = 0 := fun k hk ↦ neg_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ neg_nonneg.mpr (hg_le j))).mp
      (by rw [Finset.sum_neg_distrib]; linarith) k hk)
  have hcell_zero : ∀ m : ℕ, (hm : m < N) → u (⟨m, hm⟩, 0) = 0 ∧ u (⟨m, hm⟩, 1) = 0 := by
    intro m; induction m with
    | zero => intro _; exact ⟨hu00, hu01⟩
    | succ m ih =>
      intro hm_lt; obtain ⟨hm0, hm1⟩ := ih (by omega)
      have hit := hall_int m (Finset.mem_range.mpr (by omega))
      simp only [g, hm_lt, ↓reduceDIte] at hit
      obtain ⟨_, e2, e3⟩ := (dirichletInterfaceQuad_nonpos_and_const hc).2 hit
      exact ⟨by linarith, by linarith⟩
  apply hu; ext ⟨⟨m, hm⟩, r⟩; fin_cases r
  · exact (hcell_zero m hm).1
  · exact (hcell_zero m hm).2
/-- Global DG energy non-positivity of `bfdDirichletMatrix N h c` in `bfdDirichletMass`. -/
theorem bfdDirichletMatrix_energy_nonpos {N : ℕ} (hN : 2 ≤ N) {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) (u : Fin N × Fin 2 → ℝ) :
    u ⬝ᵥ (bfdDirichletMass N h *ᵥ (bfdDirichletMatrix N h c *ᵥ u)) ≤ 0 := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact (bfdDirichletMatrix_energy_neg hN hh hc hu).le
/-- Matrix-level `bfdDirichletMass`-semiboundedness (`α = 0`) of `bfdDirichletMatrix N h c`. -/
theorem isMatrixSemibounded_bfdDirichletMatrix {N : ℕ} (hN : 2 ≤ N) {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) :
    IsMatrixSemibounded (bfdDirichletMass N h) (bfdDirichletMatrix N h c) 0 := by
  rw [isMatrixSemibounded_iff]; intro v; simpa using bfdDirichletMatrix_energy_nonpos hN hh hc v
/-- Operator-level semiboundedness (`IsSemiboundedOp`, $\alpha = 0$) of
`(bfdDirichletMatrix N h c).toLin'` in the inner product space induced by `bfdDirichletMass N h`. -/
theorem isSemiboundedOp_bfdDirichletMatrix {N : ℕ} (hN : 2 ≤ N) {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) :
    @IsSemiboundedOp (Fin N × Fin 2 → ℝ)
      ((bfdDirichletMass N h).toNormedAddCommGroup (bfdDirichletMass_posDef N hh))
      ((bfdDirichletMass N h).toInnerProductSpace (bfdDirichletMass_posDef N hh).posSemidef)
      (bfdDirichletMatrix N h c).toLin' 0 := by
  rw [isSemiboundedOp_toLin'_ofMatrix_iff (bfdDirichletMass_posDef N hh)]
  exact isMatrixSemibounded_bfdDirichletMatrix hN hh hc
/-- Concrete intended-domain non-vacuity check at $N = 4$ and optimal $c = -4 / 13 \in [-1, 1]$. -/
theorem bfd_dirichlet_optimal_nonvacuity :
    0 < dirichletStep 4 ∧
      (∀ j < 4, ∀ s : Fin 2,
        0 < bfdBlockNode (dirichletStep 4) j s ∧ bfdBlockNode (dirichletStep 4) j s < Real.pi) ∧
      (bfdDirichletMass 4 (dirichletStep 4)).PosDef ∧
      (-((36 * dirichletStep 4) • thetaDirichletMatrix (dirichletStep 4) (-4 / 13))).PosDef ∧
      (∀ u : Fin 4 × Fin 2 → ℝ, u ≠ 0 →
        u ⬝ᵥ (bfdDirichletMass 4 (dirichletStep 4) *ᵥ
          (bfdDirichletMatrix 4 (dirichletStep 4) (-4 / 13) *ᵥ u)) < 0) ∧
      IsMatrixSemibounded (bfdDirichletMass 4 (dirichletStep 4))
        (bfdDirichletMatrix 4 (dirichletStep 4) (-4 / 13)) 0 := by
  have hh : 0 < dirichletStep 4 := dirichletStep_pos (by decide)
  have hc : (-1 : ℝ) ≤ -4 / 13 ∧ (-4 / 13 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨hh, fun j hj s ↦ bfdBlockNode_dirichlet_mem_Ioo hj s, bfdDirichletMass_posDef 4 hh,
    posDef_neg_thirtySix_mul_thetaDirichletMatrix hh hc,
    fun _ hu ↦ bfdDirichletMatrix_energy_neg (by decide) hh hc hu,
    isMatrixSemibounded_bfdDirichletMatrix (by decide) hh hc⟩
/-- Hypothesis-sharpness witness for `thetaDirichletMatrix` outside $[-1, 1]$ at $c = 3$. -/
theorem thetaDirichletMatrix_not_nonpos_at_three {h : ℝ} (hh : 0 < h) :
    ∃ x : Fin 4 → ℝ, 0 < x ⬝ᵥ (thetaDirichletMatrix h 3 *ᵥ x) := ⟨![1, 0, 0, 0], by
  rw [show (![1, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ (thetaDirichletMatrix h 3 *ᵥ ![1, 0, 0, 0]) =
      5 / (12 * h) by
    simp only [dotProduct, mulVec, Fin.sum_univ_four, Fin.isValue, thetaDirichletMatrix_apply]
    norm_num; ring]; positivity⟩
/-- Hypothesis-sharpness witness for global Dirichlet dissipativity outside $[-1, 1]$ at $c = 3$. -/
theorem bfdDirichletMatrix_not_dissipative_at_three {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h) :
    ∃ u : Fin N × Fin 2 → ℝ,
      0 < u ⬝ᵥ (bfdDirichletMass N h *ᵥ (bfdDirichletMatrix N h 3 *ᵥ u)) := by
  let j₀ : Fin N := ⟨0, by omega⟩; let u : Fin N × Fin 2 → ℝ := fun p ↦ if p = (j₀, 0) then 1 else 0
  refine ⟨u, ?_⟩
  have hval : u ⬝ᵥ (bfdDirichletMass N h *ᵥ (bfdDirichletMatrix N h 3 *ᵥ u)) = 7 / (12 * h) := by
    rw [bfdDirichletMass_dotProduct_mulVec, Finset.sum_eq_single j₀ (fun j _ hj ↦ by
      rw [show (fun r ↦ u (j, r)) = 0 from funext fun r ↦ by simp [u, hj], zero_dotProduct])
      (by simp)]
    have hm0 := bfdDirichletMatrix_mulVec_first hN h 3 u
    have hu1 : (fun s : Fin 2 ↦ u (⟨1, by omega⟩, s)) = 0 := funext fun s ↦ by
      simp [u, j₀, show (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ from
        fun e ↦ Nat.one_ne_zero (congr_arg Fin.val e)]
    change (fun r ↦ u (j₀, r)) ⬝ᵥ
      (bfdCellMass h *ᵥ (fun s ↦ (bfdDirichletMatrix N h 3 *ᵥ u) (⟨0, by omega⟩, s))) = _
    rw [hm0, hu1, mulVec_zero, add_zero]
    simp only [u, j₀, Prod.mk.injEq, true_and, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero, bfdCellMass_zero_zero, bfdCellMass_zero_one, bfdCellMass_one_zero,
      bfdCellMass_one_one, dirichletCell1B_zero_zero, dirichletCell1B_zero_one,
      dirichletCell1B_one_zero, dirichletCell1B_one_one]
    field_simp [hh.ne']; ring
  rw [hval]; positivity

end Papers.arxiv_2407_03338
