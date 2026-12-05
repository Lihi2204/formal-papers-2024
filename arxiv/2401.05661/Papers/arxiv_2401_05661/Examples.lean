module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús F. Espinoza, Cynthia G. Esquer-Pérez,
   "Intersection properties of finite disk collections", arXiv:2401.05661,
   https://arxiv.org/abs/2401.05661. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05661.Defs
public import Papers.arxiv_2401_05661.SphereSystems
public import Papers.arxiv_2401_05661.MultiSpherePoles
public import Papers.arxiv_2401_05661.RipsCech
public import Papers.arxiv_2401_05661.AABB

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Examples, Counterexamples, and Non-Vacuity Witnesses

Formalization of the concrete examples in Section 4 (`main.tex`),
the counterexample to the unnumbered 3-disk AABB lower-bound formula, and intended-domain joint
non-vacuity witnesses for the main theorems:

- **Example 13** (`interseccion de AABB por pares no es la AABB`, `main.tex:655-674`):
  `example13System`, `example13_intersection_eq`, `example13_aabb_ne_inter_pair_aabb`.
- **Example 14** (`interseccion de AABB por pares no vacia y D vacio`, `main.tex:678-700`):
  `example14System`, `example14_empty_inter_nonempty_pair_aabb`.
- **3-disk AABB lower-bound formula counterexample** (`main.tex:763-774`):
  `threeDisk_aabb_formula_counterexample` (documented in `README.md` `## Formalization Notes`).
- **Intended-domain joint non-vacuity witnesses**: `witness_multiSphere_3d` and
  `witness_vr_not_cech_2d`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_05661

private lemma euc3_dist_sq (x c : Euc 3) :
    dist x c ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

private lemma mem_aabb_of_bounds3 {m : ℕ} (M : DiskSystem 3 m) (hm : 0 < m) {w : Euc 3}
    {x₀ x₁ x₂ y₀ y₁ y₂ : Euc 3}
    (hx₀ : x₀ ∈ M.intersection) (hx₁ : x₁ ∈ M.intersection) (hx₂ : x₂ ∈ M.intersection)
    (hy₀ : y₀ ∈ M.intersection) (hy₁ : y₁ ∈ M.intersection) (hy₂ : y₂ ∈ M.intersection)
    (hl₀ : x₀ 0 ≤ w 0) (hl₁ : x₁ 1 ≤ w 1) (hl₂ : x₂ 2 ≤ w 2)
    (hu₀ : w 0 ≤ y₀ 0) (hu₁ : w 1 ≤ y₁ 1) (hu₂ : w 2 ≤ y₂ 2) :
    w ∈ M.aabb := by
  refine M.mem_aabb_of_coord_witnesses hm (fun k ↦ ?_) (fun k ↦ ?_)
  · fin_cases k
    · exact ⟨x₀, hx₀, hl₀⟩
    · exact ⟨x₁, hx₁, hl₁⟩
    · exact ⟨x₂, hx₂, hl₂⟩
  · fin_cases k
    · exact ⟨y₀, hy₀, hu₀⟩
    · exact ⟨y₁, hy₁, hu₁⟩
    · exact ⟨y₂, hy₂, hu₂⟩

/-! ### Example 13 (`main.tex:655-674`) -/

/-- **Example 13 disk system** (`interseccion de AABB por pares no es la AABB`,
`main.tex:655-674`): `D₁((4, 1, 0); √2)`, `D₂((4, -1, 0); √2)`, `D₃((0, 0, 0); 3)` in `ℝ³`. -/
public noncomputable def example13System : DiskSystem 3 3 where
  center := ![(!₂[4, 1, 0] : Euc 3), (!₂[4, -1, 0] : Euc 3), (!₂[0, 0, 0] : Euc 3)]
  radius := ![Real.sqrt 2, Real.sqrt 2, 3]
  radius_pos := fun i ↦ by
    fin_cases i
    · exact Real.sqrt_pos.mpr (by norm_num)
    · exact Real.sqrt_pos.mpr (by norm_num)
    · norm_num

/-- **Example 13** (`main.tex:655-674`): `M` intersects at the unique point `(3, 0, 0)`. -/
theorem example13_intersection_eq :
    example13System.intersection = {(!₂[3, 0, 0] : Euc 3)} := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext x
  rw [DiskSystem.mem_intersection_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have h0 : dist x (!₂[4, 1, 0] : Euc 3) ≤ Real.sqrt 2 := by simpa [example13System] using hx 0
    have h1 : dist x (!₂[4, -1, 0] : Euc 3) ≤ Real.sqrt 2 := by simpa [example13System] using hx 1
    have h2 : dist x (!₂[0, 0, 0] : Euc 3) ≤ 3 := by simpa [example13System] using hx 2
    have h0sq : (x 0 - 4) ^ 2 + (x 1 - 1) ^ 2 + (x 2) ^ 2 ≤ 2 := by
      have := euc3_dist_sq x (!₂[4, 1, 0] : Euc 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at this
      nlinarith [dist_nonneg (x := x) (y := !₂[4, 1, 0]), Real.sqrt_nonneg 2]
    have h1sq : (x 0 - 4) ^ 2 + (x 1 + 1) ^ 2 + (x 2) ^ 2 ≤ 2 := by
      have := euc3_dist_sq x (!₂[4, -1, 0] : Euc 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
        sub_neg_eq_add] at this
      nlinarith [dist_nonneg (x := x) (y := !₂[4, -1, 0]), Real.sqrt_nonneg 2]
    have h2sq : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ 9 := by
      have := euc3_dist_sq x (!₂[0, 0, 0] : Euc 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at this
      nlinarith [dist_nonneg (x := x) (y := !₂[0, 0, 0])]
    have hx0 : x 0 = 3 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 2)]
    have hx2 : x 2 = 0 := by nlinarith
    ext i
    fin_cases i <;> simp [hx0, hx1, hx2]
  · rintro rfl i
    fin_cases i
    · have hsq : dist (!₂[3, 0, 0] : Euc 3) (!₂[4, 1, 0] : Euc 3) ^ 2 = 2 := by
        rw [euc3_dist_sq]; simp; norm_num
      change dist (!₂[3, 0, 0] : Euc 3) (!₂[4, 1, 0] : Euc 3) ≤ Real.sqrt 2
      nlinarith [dist_nonneg (x := (!₂[3, 0, 0] : Euc 3)) (y := (!₂[4, 1, 0] : Euc 3)),
        Real.sqrt_nonneg 2]
    · have hsq : dist (!₂[3, 0, 0] : Euc 3) (!₂[4, -1, 0] : Euc 3) ^ 2 = 2 := by
        rw [euc3_dist_sq]; simp; norm_num
      change dist (!₂[3, 0, 0] : Euc 3) (!₂[4, -1, 0] : Euc 3) ≤ Real.sqrt 2
      nlinarith [dist_nonneg (x := (!₂[3, 0, 0] : Euc 3)) (y := (!₂[4, -1, 0] : Euc 3)),
        Real.sqrt_nonneg 2]
    · have hsq : dist (!₂[3, 0, 0] : Euc 3) (!₂[0, 0, 0] : Euc 3) ^ 2 = 9 := by
        rw [euc3_dist_sq]; simp; norm_num
      change dist (!₂[3, 0, 0] : Euc 3) (!₂[0, 0, 0] : Euc 3) ≤ 3
      nlinarith [dist_nonneg (x := (!₂[3, 0, 0] : Euc 3)) (y := (!₂[0, 0, 0] : Euc 3))]

/-- **Example 13** (`main.tex:655-674`): `M` is a Vietoris-Rips system, `AABB(M) = {(3, 0, 0)}`,
and `AABB(M)` is strictly contained in (not equal to) the intersection `⋂_{i < j} B_{i,j}` of
pairwise AABBs. -/
theorem example13_aabb_ne_inter_pair_aabb :
    example13System.IsVietorisRipsSystem ∧
    example13System.aabb = {(!₂[3, 0, 0] : Euc 3)} ∧
    example13System.aabb ≠
      ⋂ p : {p : Fin 3 × Fin 3 // p.1 < p.2},
        (example13System.pairSystem p.1.1 p.1.2).aabb := by
  have hcech : example13System.IsCechSystem :=
    (example13System.isCechSystem_iff).mpr ⟨!₂[3, 0, 0], by rw [example13_intersection_eq]; simp⟩
  have hvr : example13System.IsVietorisRipsSystem :=
    DiskSystem.isCechSystem_imp_isVietorisRipsSystem hcech
  have haabb : example13System.aabb = {(!₂[3, 0, 0] : Euc 3)} :=
    (example13System.aabb_eq_singleton_iff_intersection_eq_singleton _).mpr
      example13_intersection_eq
  refine ⟨hvr, haabb, ?_⟩
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmem_pair : ∀ (i j : Fin 3) (x : Euc 3),
      dist x (example13System.center i) ^ 2 ≤ example13System.radius i ^ 2 →
      dist x (example13System.center j) ^ 2 ≤ example13System.radius j ^ 2 →
      x ∈ (example13System.pairSystem i j).intersection := by
    intro i j x hi hj
    rw [example13System.pairSystem_intersection]
    refine ⟨?_, ?_⟩
    · rw [DiskSystem.mem_disk_iff]
      nlinarith [dist_nonneg (x := x) (y := example13System.center i), example13System.radius_pos i]
    · rw [DiskSystem.mem_disk_iff]
      nlinarith [dist_nonneg (x := x) (y := example13System.center j), example13System.radius_pos j]
  let w : Euc 3 := !₂[3, 0, 1 / 2]
  have hw_in : w ∈ ⋂ p : {p : Fin 3 × Fin 3 // p.1 < p.2},
      (example13System.pairSystem p.1.1 p.1.2).aabb := by
    rw [Set.mem_iInter]
    rintro ⟨⟨i, j⟩, hij⟩
    have hP0 : (!₂[3, 0, 0] : Euc 3) ∈ (example13System.pairSystem i j).intersection := by
      rw [example13System.pairSystem_intersection]
      have hmem : (!₂[3, 0, 0] : Euc 3) ∈ example13System.intersection := by
        rw [example13_intersection_eq]; simp
      exact ⟨(DiskSystem.mem_disk_iff _ _ _).mpr ((DiskSystem.mem_intersection_iff _ _).mp hmem i),
        (DiskSystem.mem_disk_iff _ _ _).mpr ((DiskSystem.mem_intersection_iff _ _).mp hmem j)⟩
    dsimp only at hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · have hQ : (!₂[4, 0, 1] : Euc 3) ∈ (example13System.pairSystem 0 1).intersection := by
        apply hmem_pair
        · rw [euc3_dist_sq]; simp [example13System, hsq2]; norm_num
        · rw [euc3_dist_sq]; simp [example13System, hsq2]; norm_num
      exact mem_aabb_of_bounds3 _ (by decide) hP0 hP0 hP0 hP0 hP0 hQ
        (show (3 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (3 : ℝ) ≤ 3 by norm_num)
        (show (0 : ℝ) ≤ 0 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    · have hQ : (!₂[14 / 5, 7 / 10, 1 / 2] : Euc 3) ∈
          (example13System.pairSystem 0 2).intersection := by
        apply hmem_pair
        · rw [euc3_dist_sq]; simp [example13System, hsq2]; norm_num
        · rw [euc3_dist_sq]; simp [example13System]; norm_num
      exact mem_aabb_of_bounds3 _ (by decide) hP0 hP0 hP0 hP0 hP0 hQ
        (show (3 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (3 : ℝ) ≤ 3 by norm_num)
        (show (0 : ℝ) ≤ 0 by norm_num) (show (1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
    · have hQ : (!₂[14 / 5, -7 / 10, 1 / 2] : Euc 3) ∈
          (example13System.pairSystem 1 2).intersection := by
        apply hmem_pair
        · rw [euc3_dist_sq]; simp [example13System, hsq2]; norm_num
        · rw [euc3_dist_sq]; simp [example13System]; norm_num
      exact mem_aabb_of_bounds3 _ (by decide) hP0 hP0 hP0 hP0 hP0 hQ
        (show (3 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (3 : ℝ) ≤ 3 by norm_num)
        (show (0 : ℝ) ≤ 0 by norm_num) (show (1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
  intro heq
  rw [haabb] at heq
  have hw_eq : w = !₂[3, 0, 0] := Set.mem_singleton_iff.mp (heq ▸ hw_in)
  have h2 : w 2 = (!₂[3, 0, 0] : Euc 3) 2 := congrArg (fun v : Euc 3 ↦ v 2) hw_eq
  simp [w] at h2

/-! ### Example 14 (`main.tex:678-700`) -/

/-- **Example 14 disk system** (`interseccion de AABB por pares no vacia y D vacio`,
`main.tex:678-700`): `D₁((4, 1, 0); √2)`, `D₂((4, -1, 0); √2)`, `D₃((0, 1, 0); √10)`,
`D₄((3, 0, 1); 9/10)` in `ℝ³`. -/
public noncomputable def example14System : DiskSystem 3 4 where
  center := ![(!₂[4, 1, 0] : Euc 3), (!₂[4, -1, 0] : Euc 3),
    (!₂[0, 1, 0] : Euc 3), (!₂[3, 0, 1] : Euc 3)]
  radius := ![Real.sqrt 2, Real.sqrt 2, Real.sqrt 10, 9 / 10]
  radius_pos := fun i ↦ by
    fin_cases i
    · exact Real.sqrt_pos.mpr (by norm_num)
    · exact Real.sqrt_pos.mpr (by norm_num)
    · exact Real.sqrt_pos.mpr (by norm_num)
    · norm_num

/-- **Example 14** (`main.tex:678-700`): `N` is a Vietoris-Rips system with empty full intersection
`⋂_{i=1}^4 D_i = ∅`, yet the intersection `⋂_{i < j} B_{i,j}` of all pairwise AABBs is nonempty
(containing `(3, 0, 1/5)`). -/
theorem example14_empty_inter_nonempty_pair_aabb :
    example14System.IsVietorisRipsSystem ∧
    example14System.intersection = ∅ ∧
    (⋂ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
      (example14System.pairSystem p.1.1 p.1.2).aabb).Nonempty := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hmem_pair : ∀ (i j : Fin 4) (x : Euc 3),
      dist x (example14System.center i) ^ 2 ≤ example14System.radius i ^ 2 →
      dist x (example14System.center j) ^ 2 ≤ example14System.radius j ^ 2 →
      x ∈ (example14System.pairSystem i j).intersection := by
    intro i j x hi hj
    rw [example14System.pairSystem_intersection]
    refine ⟨?_, ?_⟩
    · rw [DiskSystem.mem_disk_iff]
      nlinarith [dist_nonneg (x := x) (y := example14System.center i), example14System.radius_pos i]
    · rw [DiskSystem.mem_disk_iff]
      nlinarith [dist_nonneg (x := x) (y := example14System.center j), example14System.radius_pos j]
  have hP0_01 : (!₂[3, 0, 0] : Euc 3) ∈ (example14System.pairSystem 0 1).intersection := by
    apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq2]; norm_num)
  have hP0_02 : (!₂[3, 0, 0] : Euc 3) ∈ (example14System.pairSystem 0 2).intersection := by
    apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq2, hsq10]; norm_num)
  have hP0_12 : (!₂[3, 0, 0] : Euc 3) ∈ (example14System.pairSystem 1 2).intersection := by
    apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq2, hsq10]; norm_num)
  have hQa_03 : (!₂[3, 1 / 10, 1 / 5] : Euc 3) ∈
      (example14System.pairSystem 0 3).intersection := by
    apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq2]; norm_num)
  have hQb_03 : (!₂[17 / 5, -1 / 10, 2 / 5] : Euc 3) ∈
      (example14System.pairSystem 0 3).intersection := by
    apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq2]; norm_num)
  have hQa_13 : (!₂[3, -1 / 10, 1 / 5] : Euc 3) ∈
      (example14System.pairSystem 1 3).intersection := by
    apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq2]; norm_num)
  have hQb_13 : (!₂[17 / 5, 1 / 10, 2 / 5] : Euc 3) ∈
      (example14System.pairSystem 1 3).intersection := by
    apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq2]; norm_num)
  have hQc1_23 : (!₂[29 / 10, 1 / 10, 1 / 5] : Euc 3) ∈
      (example14System.pairSystem 2 3).intersection := by
    apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq10]; norm_num)
  have hQc2_23 : (!₂[61 / 20, 1 / 2, 3 / 5] : Euc 3) ∈
      (example14System.pairSystem 2 3).intersection := by
    apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq10]; norm_num)
  have hQc3_23 : (!₂[14 / 5, -1 / 10, 4 / 5] : Euc 3) ∈
      (example14System.pairSystem 2 3).intersection := by
    apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq10]; norm_num)
  have hvr : example14System.IsVietorisRipsSystem := by
    rw [DiskSystem.isVietorisRipsSystem_iff]
    intro i j
    have hsym : ∀ a b : Fin 4,
        (example14System.pairSystem a b).intersection.Nonempty →
        (example14System.disk a ∩ example14System.disk b).Nonempty ∧
        (example14System.disk b ∩ example14System.disk a).Nonempty := by
      intro a b h
      rw [example14System.pairSystem_intersection] at h
      exact ⟨h, Set.inter_comm _ _ ▸ h⟩
    fin_cases i <;> fin_cases j
    · exact ⟨example14System.center 0, by simp [DiskSystem.mem_disk_iff,
        (example14System.radius_pos 0).le]⟩
    · exact (hsym 0 1 ⟨_, hP0_01⟩).1
    · exact (hsym 0 2 ⟨_, hP0_02⟩).1
    · exact (hsym 0 3 ⟨_, hQa_03⟩).1
    · exact (hsym 0 1 ⟨_, hP0_01⟩).2
    · exact ⟨example14System.center 1, by simp [DiskSystem.mem_disk_iff,
        (example14System.radius_pos 1).le]⟩
    · exact (hsym 1 2 ⟨_, hP0_12⟩).1
    · exact (hsym 1 3 ⟨_, hQa_13⟩).1
    · exact (hsym 0 2 ⟨_, hP0_02⟩).2
    · exact (hsym 1 2 ⟨_, hP0_12⟩).2
    · exact ⟨example14System.center 2, by simp [DiskSystem.mem_disk_iff,
        (example14System.radius_pos 2).le]⟩
    · exact (hsym 2 3 ⟨_, hQc1_23⟩).1
    · exact (hsym 0 3 ⟨_, hQa_03⟩).2
    · exact (hsym 1 3 ⟨_, hQa_13⟩).2
    · exact (hsym 2 3 ⟨_, hQc1_23⟩).2
    · exact ⟨example14System.center 3, by simp [DiskSystem.mem_disk_iff,
        (example14System.radius_pos 3).le]⟩
  have hempty : example14System.intersection = ∅ := by
    ext x
    simp only [DiskSystem.mem_intersection_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have h0 : dist x (!₂[4, 1, 0] : Euc 3) ≤ Real.sqrt 2 := by simpa [example14System] using hx 0
    have h1 : dist x (!₂[4, -1, 0] : Euc 3) ≤ Real.sqrt 2 := by simpa [example14System] using hx 1
    have h2 : dist x (!₂[0, 1, 0] : Euc 3) ≤ Real.sqrt 10 := by simpa [example14System] using hx 2
    have h3 : dist x (!₂[3, 0, 1] : Euc 3) ≤ 9 / 10 := by simpa [example14System] using hx 3
    have h0sq : (x 0 - 4) ^ 2 + (x 1 - 1) ^ 2 + (x 2) ^ 2 ≤ 2 := by
      have := euc3_dist_sq x (!₂[4, 1, 0] : Euc 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at this
      nlinarith [dist_nonneg (x := x) (y := !₂[4, 1, 0]), Real.sqrt_nonneg 2]
    have h1sq : (x 0 - 4) ^ 2 + (x 1 + 1) ^ 2 + (x 2) ^ 2 ≤ 2 := by
      have := euc3_dist_sq x (!₂[4, -1, 0] : Euc 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
        sub_neg_eq_add] at this
      nlinarith [dist_nonneg (x := x) (y := !₂[4, -1, 0]), Real.sqrt_nonneg 2]
    have h2sq : (x 0) ^ 2 + (x 1 - 1) ^ 2 + (x 2) ^ 2 ≤ 10 := by
      have := euc3_dist_sq x (!₂[0, 1, 0] : Euc 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at this
      nlinarith [dist_nonneg (x := x) (y := !₂[0, 1, 0]), Real.sqrt_nonneg 10]
    have h3sq : (x 0 - 3) ^ 2 + (x 1) ^ 2 + (x 2 - 1) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
      have := euc3_dist_sq x (!₂[3, 0, 1] : Euc 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at this
      nlinarith [dist_nonneg (x := x) (y := !₂[3, 0, 1])]
    have hcomb : 4 * (x 0 - 3) ^ 2 + 4 * (x 1) ^ 2 + 4 * (x 2) ^ 2 =
        ((x 0 - 4) ^ 2 + (x 1 - 1) ^ 2 + (x 2) ^ 2 - 2) +
        2 * ((x 0 - 4) ^ 2 + (x 1 + 1) ^ 2 + (x 2) ^ 2 - 2) +
        ((x 0) ^ 2 + (x 1 - 1) ^ 2 + (x 2) ^ 2 - 10) := by ring
    have hx0 : x 0 = 3 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 2)]
    have hx2 : x 2 = 0 := by nlinarith
    rw [hx0, hx1, hx2] at h3sq
    norm_num at h3sq
  let w : Euc 3 := !₂[3, 0, 1 / 5]
  refine ⟨hvr, hempty, w, ?_⟩
  rw [Set.mem_iInter]
  rintro ⟨⟨i, j⟩, hij⟩
  dsimp only at hij
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · have hQ : (!₂[4, 0, 1] : Euc 3) ∈ (example14System.pairSystem 0 1).intersection := by
      apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq2]; norm_num)
    exact mem_aabb_of_bounds3 _ (by decide) hP0_01 hP0_01 hP0_01 hP0_01 hP0_01 hQ
      (show (3 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num)
      (show (0 : ℝ) ≤ 1 / 5 by norm_num) (show (3 : ℝ) ≤ 3 by norm_num)
      (show (0 : ℝ) ≤ 0 by norm_num) (show (1 / 5 : ℝ) ≤ 1 by norm_num)
  · have hQ : (!₂[3, 1, 1] : Euc 3) ∈ (example14System.pairSystem 0 2).intersection := by
      apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq2, hsq10]; norm_num)
    exact mem_aabb_of_bounds3 _ (by decide) hP0_02 hP0_02 hP0_02 hP0_02 hP0_02 hQ
      (show (3 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num)
      (show (0 : ℝ) ≤ 1 / 5 by norm_num) (show (3 : ℝ) ≤ 3 by norm_num)
      (show (0 : ℝ) ≤ 0 by norm_num) (show (1 / 5 : ℝ) ≤ 1 by norm_num)
  · exact mem_aabb_of_bounds3 _ (by decide) hQa_03 hQb_03 hQa_03 hQa_03 hQa_03 hQa_03
      (show (3 : ℝ) ≤ 3 by norm_num) (show (-1 / 10 : ℝ) ≤ 0 by norm_num)
      (show (1 / 5 : ℝ) ≤ 1 / 5 by norm_num) (show (3 : ℝ) ≤ 3 by norm_num)
      (show (0 : ℝ) ≤ 1 / 10 by norm_num) (show (1 / 5 : ℝ) ≤ 1 / 5 by norm_num)
  · have hQ : (!₂[14 / 5, -2 / 5, 1 / 5] : Euc 3) ∈
        (example14System.pairSystem 1 2).intersection := by
      apply hmem_pair <;> (rw [euc3_dist_sq]; simp [example14System, hsq2, hsq10]; norm_num)
    exact mem_aabb_of_bounds3 _ (by decide) hP0_12 hP0_12 hP0_12 hP0_12 hP0_12 hQ
      (show (3 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num)
      (show (0 : ℝ) ≤ 1 / 5 by norm_num) (show (3 : ℝ) ≤ 3 by norm_num)
      (show (0 : ℝ) ≤ 0 by norm_num) (show (1 / 5 : ℝ) ≤ 1 / 5 by norm_num)
  · exact mem_aabb_of_bounds3 _ (by decide) hQa_13 hQa_13 hQa_13 hQa_13 hQb_13 hQa_13
      (show (3 : ℝ) ≤ 3 by norm_num) (show (-1 / 10 : ℝ) ≤ 0 by norm_num)
      (show (1 / 5 : ℝ) ≤ 1 / 5 by norm_num) (show (3 : ℝ) ≤ 3 by norm_num)
      (show (0 : ℝ) ≤ 1 / 10 by norm_num) (show (1 / 5 : ℝ) ≤ 1 / 5 by norm_num)
  · exact mem_aabb_of_bounds3 _ (by decide) hQc1_23 hQc3_23 hQc1_23 hQc2_23 hQc1_23 hQc1_23
      (show (29 / 10 : ℝ) ≤ 3 by norm_num) (show (-1 / 10 : ℝ) ≤ 0 by norm_num)
      (show (1 / 5 : ℝ) ≤ 1 / 5 by norm_num) (show (3 : ℝ) ≤ 61 / 20 by norm_num)
      (show (0 : ℝ) ≤ 1 / 10 by norm_num) (show (1 / 5 : ℝ) ≤ 1 / 5 by norm_num)

/-! ### Counterexample to the unnumbered 3-disk AABB formula (`main.tex:763-774`) -/

/-- **Counterexample to the unnumbered 3-disk AABB lower-bound formula** (`main.tex:763-774`):
For `D₁ = B̄((0, 1), √2)`, `D₂ = B̄((0, -1), √2)`, `D₃ = B̄((-2, 0), 5/2)` in `ℝ²`:
1. `M` is a Čech (hence Vietoris-Rips) system with `inf π₁(∂D) = -1` (attained at `(-1, 0)`).
2. Branch 1 fails: no single-disk south pole `c_k - r_k e₁` belongs to `D`.
3. Branch 2 fails to produce `-1`: every point of `∂D₁ ∩ ∂D₃` has `x₁ ≥ -9/10 > -1` (while
   `∂D₁ ∩ ∂D₃` is nonempty).
4. Branch 3 ("otherwise") has empty triple sphere intersection `∂D₁ ∩ ∂D₂ ∩ ∂D₃ = ∅`. -/
theorem threeDisk_aabb_formula_counterexample :
    ∃ M : DiskSystem 2 3,
      M.IsCechSystem ∧
      sInf ((fun y : Euc 2 ↦ y 0) '' frontier M.intersection) = -1 ∧
      (∀ k : Fin 3, M.center k - M.radius k • stdBasis 2 0 ∉ M.intersection) ∧
      (M.sphere 0 ∩ M.sphere 2).Nonempty ∧
      (∀ y ∈ M.sphere 0 ∩ M.sphere 2, -9 / 10 ≤ y 0) ∧
      M.sphereIntersection = ∅ := by
  let M : DiskSystem 2 3 :=
    { center := ![(!₂[0, 1] : Euc 2), (!₂[0, -1] : Euc 2), (!₂[-2, 0] : Euc 2)]
      radius := ![Real.sqrt 2, Real.sqrt 2, 5 / 2]
      radius_pos := fun i ↦ by
        fin_cases i
        · exact Real.sqrt_pos.mpr (by norm_num)
        · exact Real.sqrt_pos.mpr (by norm_num)
        · norm_num }
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hP_mem : (!₂[-1, 0] : Euc 2) ∈ M.intersection := by
    rw [DiskSystem.mem_intersection_iff]
    intro i
    fin_cases i
    · have hsq : dist (!₂[-1, 0] : Euc 2) (!₂[0, 1] : Euc 2) ^ 2 = 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
      change dist (!₂[-1, 0] : Euc 2) (!₂[0, 1] : Euc 2) ≤ Real.sqrt 2
      nlinarith [dist_nonneg (x := (!₂[-1, 0] : Euc 2)) (y := (!₂[0, 1] : Euc 2)),
        Real.sqrt_nonneg 2]
    · have hsq : dist (!₂[-1, 0] : Euc 2) (!₂[0, -1] : Euc 2) ^ 2 = 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
      change dist (!₂[-1, 0] : Euc 2) (!₂[0, -1] : Euc 2) ≤ Real.sqrt 2
      nlinarith [dist_nonneg (x := (!₂[-1, 0] : Euc 2)) (y := (!₂[0, -1] : Euc 2)),
        Real.sqrt_nonneg 2]
    · have hsq : dist (!₂[-1, 0] : Euc 2) (!₂[-2, 0] : Euc 2) ^ 2 = 1 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
      change dist (!₂[-1, 0] : Euc 2) (!₂[-2, 0] : Euc 2) ≤ 5 / 2
      nlinarith [dist_nonneg (x := (!₂[-1, 0] : Euc 2)) (y := (!₂[-2, 0] : Euc 2))]
  have hcech : M.IsCechSystem := (M.isCechSystem_iff).mpr ⟨!₂[-1, 0], hP_mem⟩
  have hmin_ge : ∀ y ∈ M.intersection, (-1 : ℝ) ≤ y 0 := by
    intro y hy
    rw [DiskSystem.mem_intersection_iff] at hy
    have h0 : dist y (!₂[0, 1] : Euc 2) ≤ Real.sqrt 2 := by simpa [M] using hy 0
    have h1 : dist y (!₂[0, -1] : Euc 2) ≤ Real.sqrt 2 := by simpa [M] using hy 1
    have h0sq : (y 0) ^ 2 + (y 1 - 1) ^ 2 ≤ 2 := by
      have h := EuclideanSpace.norm_sq_eq (y - !₂[0, 1])
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h
      rw [dist_eq_norm] at h0
      nlinarith [norm_nonneg (y - !₂[0, 1]), Real.sqrt_nonneg 2]
    have h1sq : (y 0) ^ 2 + (y 1 + 1) ^ 2 ≤ 2 := by
      have h := EuclideanSpace.norm_sq_eq (y - !₂[0, -1])
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sub_neg_eq_add] at h
      rw [dist_eq_norm] at h1
      nlinarith [norm_nonneg (y - !₂[0, -1]), Real.sqrt_nonneg 2]
    nlinarith [sq_nonneg (y 1)]
  have hinf : sInf ((fun y : Euc 2 ↦ y 0) '' frontier M.intersection) = -1 := by
    rw [M.sInf_coord_frontier_eq (by decide) hcech 0]
    refine le_antisymm ?_ ?_
    · have := csInf_le (M.bddBelow_coord_image (by decide) 0) ⟨!₂[-1, 0], hP_mem, rfl⟩
      simpa using this
    · refine le_csInf ⟨(!₂[-1, 0] : Euc 2) 0, !₂[-1, 0], hP_mem, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hmin_ge y hy
  have hno_branch1 : ∀ k : Fin 3, M.center k - M.radius k • stdBasis 2 0 ∉ M.intersection := by
    intro k hk
    have hge := hmin_ge _ hk
    fin_cases k
    · change (-1 : ℝ) ≤ (M.center 0 - M.radius 0 • stdBasis 2 0) 0 at hge
      have h0 : (M.center 0 - M.radius 0 • stdBasis 2 0) 0 = -Real.sqrt 2 := by simp [M]
      have hlt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      linarith
    · change (-1 : ℝ) ≤ (M.center 1 - M.radius 1 • stdBasis 2 0) 0 at hge
      have h0 : (M.center 1 - M.radius 1 • stdBasis 2 0) 0 = -Real.sqrt 2 := by simp [M]
      have hlt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      linarith
    · change (-1 : ℝ) ≤ (M.center 2 - M.radius 2 • stdBasis 2 0) 0 at hge
      have h0 : (M.center 2 - M.radius 2 • stdBasis 2 0) 0 = -9 / 2 := by simp [M]; norm_num
      linarith
  have h02_nonempty : (M.sphere 0 ∩ M.sphere 2).Nonempty := by
    rw [M.sphere_eq_metricSphere 0, M.sphere_eq_metricSphere 2]
    have hdiff_ne : M.center 0 ≠ M.center 2 := by
      intro h
      have := congrArg (fun v : Euc 2 ↦ v 0) h
      simp [M] at this
    have hnorm_sq : ‖M.center 2 - M.center 0‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [M, Fin.sum_univ_two]
      norm_num
    have hnorm : ‖M.center 2 - M.center 0‖ = Real.sqrt 5 := by
      nlinarith [norm_nonneg (M.center 2 - M.center 0),
        Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
    have hlow : |M.radius 0 - M.radius 2| ≤ ‖M.center 2 - M.center 0‖ := by
      rw [hnorm]
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val]
      rw [abs_le]
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      constructor <;> nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    have hhigh : ‖M.center 2 - M.center 0‖ ≤ M.radius 0 + M.radius 2 := by
      rw [hnorm]
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val]
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    have heq := twoSphere_inter_eq (M.center 0) (M.center 2) (M.radius 0) (M.radius 2)
      (M.radius_pos 0) (M.radius_pos 2) hdiff_ne hlow hhigh
    rw [heq]
    let c := twoSphereCenter (M.center 0) (M.center 2) (M.radius 0) (M.radius 2)
    let r := twoSphereRadius (M.center 0) (M.center 2) (M.radius 0) (M.radius 2)
    let u : Euc 2 := (1 / Real.sqrt 5) • !₂[1, -2]
    have hu_norm : ‖u‖ = 1 := by
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hu_sq : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [u, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
        nlinarith
      nlinarith [norm_nonneg u]
    have hu_orth : @inner ℝ _ _ (M.center 2 - M.center 0) u = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [M, u]
    have hr_nonneg : 0 ≤ r := twoSphereRadius_nonneg _ _ _ _
    refine ⟨c + r • u, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_nonneg, hu_norm, mul_one]
    · rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
        Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right, hu_orth, mul_zero]
  have h02_ge : ∀ y ∈ M.sphere 0 ∩ M.sphere 2, (-9 / 10 : ℝ) ≤ y 0 := by
    rintro y ⟨hy0, hy2⟩
    rw [M.mem_sphere_iff, dist_eq_norm] at hy0 hy2
    have h0sq : (y 0) ^ 2 + (y 1 - 1) ^ 2 = 2 := by
      have h := EuclideanSpace.norm_sq_eq (y - !₂[0, 1])
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h
      have : ‖y - !₂[0, 1]‖ = Real.sqrt 2 := by simpa [M] using hy0
      rw [this, hsq2] at h
      exact h.symm
    have h2sq : (y 0 + 2) ^ 2 + (y 1) ^ 2 = 25 / 4 := by
      have h := EuclideanSpace.norm_sq_eq (y - !₂[-2, 0])
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sub_neg_eq_add] at h
      have : ‖y - !₂[-2, 0]‖ = 5 / 2 := by simpa [M] using hy2
      rw [this] at h
      linarith
    have hlin : 4 * y 0 + 2 * y 1 = 5 / 4 := by linarith
    have hquad : 320 * (y 0) ^ 2 + 96 * y 0 - 119 = 0 := by
      have hy1 : y 1 = 5 / 8 - 2 * y 0 := by linarith
      rw [hy1] at h0sq
      linarith
    nlinarith [sq_nonneg (y 0 + 9 / 10)]
  have htriple_empty : M.sphereIntersection = ∅ := by
    ext y
    simp only [DiskSystem.mem_sphereIntersection_iff, Set.mem_empty_iff_false, iff_false]
    intro hy
    have h0 := (M.mem_sphere_iff 0 y).mp (hy 0)
    have h1 := (M.mem_sphere_iff 1 y).mp (hy 1)
    have h2 := (M.mem_sphere_iff 2 y).mp (hy 2)
    rw [dist_eq_norm] at h0 h1 h2
    have h0sq : (y 0) ^ 2 + (y 1 - 1) ^ 2 = 2 := by
      have h := EuclideanSpace.norm_sq_eq (y - !₂[0, 1])
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h
      have : ‖y - !₂[0, 1]‖ = Real.sqrt 2 := by simpa [M] using h0
      rw [this, hsq2] at h
      exact h.symm
    have h1sq : (y 0) ^ 2 + (y 1 + 1) ^ 2 = 2 := by
      have h := EuclideanSpace.norm_sq_eq (y - !₂[0, -1])
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sub_neg_eq_add] at h
      have : ‖y - !₂[0, -1]‖ = Real.sqrt 2 := by simpa [M] using h1
      rw [this, hsq2] at h
      exact h.symm
    have h2sq : (y 0 + 2) ^ 2 + (y 1) ^ 2 = 25 / 4 := by
      have h := EuclideanSpace.norm_sq_eq (y - !₂[-2, 0])
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sub_neg_eq_add] at h
      have : ‖y - !₂[-2, 0]‖ = 5 / 2 := by simpa [M] using h2
      rw [this] at h
      linarith
    have hy1 : y 1 = 0 := by linarith
    rw [hy1] at h0sq h2sq
    have hy0_sq : (y 0) ^ 2 = 1 := by linarith
    have hy0_cases : y 0 = 1 ∨ y 0 = -1 := sq_eq_one_iff.mp hy0_sq
    rcases hy0_cases with hpos | hneg <;> linarith
  exact ⟨M, hcech, hinf, hno_branch1, h02_nonempty, h02_ge, htriple_empty⟩

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for Subsection 2.2 (`multiSphere_poles_eq`) and Lemma 2
(`sphereIntersection_trichotomy`): 3 disks in `ℝ³` with affinely independent centers whose
sphere intersection is a nonempty `1`-sphere (`2` points) with `e₃ ∉ span {n₁, n₂}`. -/
theorem witness_multiSphere_3d :
    ∃ M : DiskSystem 3 3,
      InGeneralPosition M.center ∧
      AffineIndependent ℝ M.center ∧
      0 < M.multiSphereRadiusSq ∧
      stdBasis 3 2 ∉ Submodule.span ℝ (Set.range M.normalVec) := by
  let c₀ : Euc 3 := !₂[1, 0, 0]
  let c₁ : Euc 3 := !₂[0, 1, 0]
  let c₂ : Euc 3 := !₂[0, 0, 0]
  let M : DiskSystem 3 3 :=
    { center := ![c₀, c₁, c₂]
      radius := fun _ ↦ 2
      radius_pos := fun _ ↦ by norm_num }
  have hind : AffineIndependent ℝ M.center := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ M.center 2, Fintype.linearIndependent_iff]
    intro g hg i
    have hcard : ∀ x : {x : Fin 3 // x ≠ 2}, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
      rintro ⟨x, hx⟩
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hx
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 2}) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext x; simp [hcard x]
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have h0 := congrArg (fun v : Euc 3 ↦ v 0) hg
    have h1 := congrArg (fun v : Euc 3 ↦ v 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply,
      PiLp.zero_apply, M, c₀, c₁, c₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1
    rcases hcard i with rfl | rfl <;> linarith
  have hgp : InGeneralPosition M.center := by
    rw [inGeneralPosition_iff]
    intro s _
    exact hind.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩
  have hnondeg : stdBasis 3 2 ∉ Submodule.span ℝ (Set.range M.normalVec) := by
    intro hmem
    have hzero : ∀ v ∈ Submodule.span ℝ (Set.range M.normalVec), v 2 = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩
        rw [DiskSystem.normalVec_apply]
        fin_cases j <;> simp [M, c₀, c₁, c₂]
      · simp
      · intro u₁ u₂ _ _ h₁ h₂; simp [h₁, h₂]
      · intro a u _ hu; simp [hu]
    have := hzero _ hmem
    simp at this
  have hrad_pos : 0 < M.multiSphereRadiusSq := by
    have hinter := (M.multiSphere_inter_eq hind).2
    have hpt : (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3) ∈ M.sphereIntersection := by
      rw [DiskSystem.mem_sphereIntersection_iff]
      intro i
      rw [M.mem_sphere_iff]
      have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      fin_cases i
      · have hsq : dist (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3) c₀ ^ 2 = 4 := by
          rw [euc3_dist_sq]; simp [c₀, div_pow, hsq7, hsq2]; norm_num
        change dist (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3) c₀ = 2
        nlinarith [dist_nonneg (x := (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3)) (y := c₀)]
      · have hsq : dist (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3) c₁ ^ 2 = 4 := by
          rw [euc3_dist_sq]; simp [c₁, div_pow, hsq7, hsq2]; norm_num
        change dist (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3) c₁ = 2
        nlinarith [dist_nonneg (x := (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3)) (y := c₁)]
      · have hsq : dist (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3) c₂ ^ 2 = 4 := by
          rw [euc3_dist_sq]; simp [c₂, div_pow, hsq7, hsq2]; norm_num
        change dist (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3) c₂ = 2
        nlinarith [dist_nonneg (x := (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3)) (y := c₂)]
    have hsq_eq := ((hinter _).mp hpt).2
    have hcz : M.multiSphereCenter 2 = 0 := by
      have hmem : M.multiSphereCenter - c₂ ∈ Submodule.span ℝ (Set.range M.normalVec) :=
        M.multiSphereCenter_sub_last_mem_span
      have hzero : ∀ v ∈ Submodule.span ℝ (Set.range M.normalVec), v 2 = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨j, rfl⟩
          rw [DiskSystem.normalVec_apply]
          fin_cases j <;> simp [M, c₀, c₁, c₂]
        · simp
        · intro u₁ u₂ _ _ h₁ h₂; simp [h₁, h₂]
        · intro a u _ hu; simp [hu]
      simpa [c₂] using hzero _ hmem
    have hne : (!₂[1 / 2, 1 / 2, Real.sqrt (7 / 2)] : Euc 3) ≠ M.multiSphereCenter := by
      intro h
      have h2 := congrArg (fun v : Euc 3 ↦ v 2) h
      simp only [Matrix.cons_val, hcz] at h2
      have hpos : 0 < Real.sqrt (7 / 2) := Real.sqrt_pos.mpr (by norm_num)
      linarith
    rw [← hsq_eq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact ⟨M, hgp, hind, hrad_pos, hnondeg⟩

/-- Joint non-vacuity witness for Lemma 16 (`aabb_omitDisk_inverted`) and the bisection branch of
Algorithm 2 (`cechScaleBisect_spec`): 3 disks in `ℝ²` forming a Vietoris-Rips non-Čech system
whose 2-disk subsystems all have nonempty AABB. -/
theorem witness_vr_not_cech_2d :
    ∃ M : DiskSystem 2 3,
      M.IsVietorisRipsSystem ∧
      M.intersection = ∅ ∧
      ∀ j : Fin 3, (M.omitDisk j).aabb.Nonempty := by
  obtain ⟨M₀, hrips, _, hnot⟩ := corollary_cech_system_last_sentence_counterexample
  have hpos : 0 < M₀.ripsScale := by rw [hrips]; norm_num
  let M : DiskSystem 2 3 := M₀.rescale M₀.ripsScale hpos
  have hvr : M.IsVietorisRipsSystem := by
    rw [DiskSystem.isVietorisRipsSystem_iff]
    have h := (M₀.isScaledVietorisRips_iff _).mp (M₀.isScaledVietorisRips_ripsScale (by decide))
    intro i j
    rw [M.disk_inter_nonempty_iff]
    simp only [M, DiskSystem.rescale_center, DiskSystem.rescale_radius]
    linarith [h.2 i j]
  have hempty : M.intersection = ∅ := by
    rw [M₀.rescale_intersection hpos, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    exact hnot ((M₀.isScaledCech_iff _).mpr ⟨hpos.le, hne⟩)
  have hsub : ∀ j : Fin 3, (M.omitDisk j).aabb.Nonempty := by
    intro j
    rw [(M.omitDisk j).aabb_nonempty_iff_isCech, (M.omitDisk j).isCechSystem_iff]
    obtain ⟨x, hx0, hx1⟩ := (M.isVietorisRipsSystem_iff).mp hvr (j.succAbove 0) (j.succAbove 1)
    refine ⟨x, ?_⟩
    rw [DiskSystem.mem_intersection_iff]
    intro k
    fin_cases k
    · simpa using (M.mem_disk_iff _ x).mp hx0
    · simpa using (M.mem_disk_iff _ x).mp hx1
  exact ⟨M, hvr, hempty, hsub⟩

end Papers.arxiv_2401_05661
