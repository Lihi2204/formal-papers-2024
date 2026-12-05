/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Fabio Pasqualetti, Danielle S.
   Bassett, Marcel van Gerven, "Vibrational Control of Complex Networks", arXiv:2408.08263v2,
   https://arxiv.org/abs/2408.08263v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08263.Defs

import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Vibrational Modification of Individual Edges (Section IV)

Formalization of Section IV and Appendix A of *Vibrational Control of Complex Networks*
(`arXiv:2408.08263v2`):

1. **Master nilpotent-pattern sinusoidal averaging lemma**
   (`realizesAveragedMatrix_of_no_two_step`):
   exact averaged matrix formula for any sinusoidal control matrix supported on a pattern with no
   length-2 directed trail.
2. **Direct edge modification (Section IV.A)**:
   - `lemma_direct_design` (`Lemma 2` / `\label{design:direct}`),
   - `theorem_direct_modifiability` (`Theorem 1` / `\label{ctr_bility}`),
   - `corollary_direct_removal` (`Corollary 1` / `\label{coro:rem}`).
3. **Joint same-frequency edge modification (Section IV.B and Appendix A)**:
   - `lemma_joint_design` (`Lemma 3` / `\label{indirect:design}`), covering all three cases
     `(S1)-(S3)`,
   - `theorem_joint_controllability` (`Theorem 2` / `\label{ctr:indirect}`),
   - `corollary_creatability` (`Corollary 2` / `\label{coro:creatable}`).
4. **Example 1 (`example_single_edge_stabilization`)**:
   verification of the 4-node unstable system (`main.tex:389–431`, Figure 4), direct
   stabilization of `(1, 4)`, and unintended creation of edge `(3, 2)` under joint vibration.

## Source correspondence

- `main.tex:256–444` (Section IV) and `main.tex:771–841` (Appendix A).

## Formalization Notes

None (minor prose typos in `main.tex:359` and `\CT_{ij}` notation at `main.tex:348–349` are noted
in `README.md` without changing mathematical content).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2408_08263

/-! ### 1. Master Nilpotent-Pattern Sinusoidal Averaging Lemma -/

section MasterSinusoidal

variable {n : ℕ}

/-- Explicit averaged matrix induced by sinusoidal vibrations `U i j * sin (β i j * s)` on a
nilpotent support `S` (`∀ (i₁, j₁) ∈ S, ∀ (i₂, j₂) ∈ S, j₁ ≠ i₂`). -/
noncomputable def sinusoidalAveragedMatrix (A U β : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (Fin n × Fin n)) [DecidablePred (· ∈ S)] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ A a b - (1 / 2 : ℝ) *
    ∑ c : Fin n, ∑ d : Fin n,
      if (a, c) ∈ S ∧ (d, b) ∈ S ∧ β a c = β d b then
        (U a c / β a c) * A c d * (U d b / β d b)
      else 0

theorem sinusoidalAveragedMatrix_apply (A U β : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (Fin n × Fin n)) [DecidablePred (· ∈ S)] (a b : Fin n) :
    sinusoidalAveragedMatrix A U β S a b = A a b - (1 / 2 : ℝ) *
      ∑ c : Fin n, ∑ d : Fin n,
        if (a, c) ∈ S ∧ (d, b) ∈ S ∧ β a c = β d b then
          (U a c / β a c) * A c d * (U d b / β d b)
        else 0 := rfl

/-- **Master nilpotent-pattern sinusoidal averaging lemma**:
If `U` is supported on `S ⊆ {(i, j) | A i j ≠ 0}`, `S` has no two-step chain (`j₁ ≠ i₂` for all
`(i₁, j₁), (i₂, j₂) ∈ S`), and `β i j > 0` on `S` (or everywhere), then `V = mkSinMatrix U β` is
an admissible vibration realizing `sinusoidalAveragedMatrix A U β S`. -/
theorem realizesAveragedMatrix_of_no_two_step {A U β : Matrix (Fin n) (Fin n) ℝ}
    {S : Set (Fin n × Fin n)} [DecidablePred (· ∈ S)]
    (hA_supp : ∀ p ∈ S, A p.1 p.2 ≠ 0)
    (hU_supp : ∀ i j, (i, j) ∉ S → U i j = 0)
    (hβ_pos : ∀ i j, 0 < β i j)
    (hno2 : ∀ p ∈ S, ∀ q ∈ S, p.2 ≠ q.1) :
    IsAdmissibleVibration A (mkSinMatrix U β) ∧
      RealizesAveragedMatrix A (mkSinMatrix U β) (sinusoidalAveragedMatrix A U β S) := by
  have hVad : IsAdmissibleVibration A (mkSinMatrix U β) := by
    refine isAdmissibleVibration_mkSinMatrix hβ_pos fun i j hij ↦ hU_supp i j fun hS ↦ ?_
    exact hA_supp (i, j) hS hij
  refine ⟨hVad, ?_⟩
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ U i j / β i j
  let P : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s ↦ Matrix.of fun i j ↦ -C i j * Real.cos (β i j * s)
  let Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ 1 + P s
  let Ψinv : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ 1 - P s
  have hC_supp : ∀ i j, (i, j) ∉ S → C i j = 0 := fun i j h ↦ by
    simp [C, hU_supp i j h]
  have hP_supp : ∀ s i j, (i, j) ∉ S → P s i j = 0 := fun s i j h ↦ by
    simp [P, hC_supp i j h]
  have hVP : ∀ s : ℝ, mkSinMatrix U β s * P s = 0 := fun s ↦ by
    ext a b
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hac : (a, c) ∈ S
    · by_cases hcb : (c, b) ∈ S
      · exact absurd rfl (hno2 (a, c) hac (c, b) hcb)
      · simp [hP_supp s c b hcb]
    · simp [mkSinMatrix_apply, hU_supp a c hac]
  have hPP : ∀ s : ℝ, P s * P s = 0 := fun s ↦ by
    ext a b
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hac : (a, c) ∈ S
    · by_cases hcb : (c, b) ∈ S
      · exact absurd rfl (hno2 (a, c) hac (c, b) hcb)
      · simp [hP_supp s c b hcb]
    · simp [hP_supp s a c hac]
  have hP_cont : Continuous P := continuous_matrix fun i j ↦ by
    simp only [P, Matrix.of_apply]; fun_prop
  have hΨ_cont : Continuous Ψ := continuous_const.add hP_cont
  have hΨinv_cont : Continuous Ψinv := continuous_const.sub hP_cont
  have hΨ_deriv : ∀ s : ℝ, ∀ i j,
      HasDerivAt (fun r ↦ Ψ r i j) ((mkSinMatrix U β s * Ψ s) i j) s := fun s i j ↦ by
    have hrhs : (mkSinMatrix U β s * Ψ s) i j = mkSinMatrix U β s i j := by
      simp [Ψ, mul_add, hVP s]
    rw [hrhs]
    have hP_d : HasDerivAt (fun r ↦ P r i j) (mkSinMatrix U β s i j) s := by
      have harg : HasDerivAt (fun r : ℝ ↦ β i j * r) (β i j) s := by
        simpa using (hasDerivAt_id s).const_mul (β i j)
      have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (β i j * r)) (-Real.sin (β i j * s) * β i j) s :=
        (Real.hasDerivAt_cos (β i j * s)).comp s harg
      refine (hcos.const_mul (-C i j)).congr_deriv ?_
      have hβne : β i j ≠ 0 := (hβ_pos i j).ne'
      simp only [C, Matrix.of_apply, mkSinMatrix_apply]
      field_simp [hβne]
    have h1_d : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j) 0 s :=
      hasDerivAt_const s _
    have hsum : HasDerivAt (fun r ↦ Ψ r i j) (0 + mkSinMatrix U β s i j) s :=
      h1_d.add hP_d
    simpa only [zero_add] using hsum
  have h1 : ∀ s : ℝ, Ψ s * Ψinv s = 1 := fun s ↦ by
    simp [Ψ, Ψinv, mul_sub, add_mul, hPP s]
  have h2 : ∀ s : ℝ, Ψinv s * Ψ s = 1 := fun s ↦ by
    simp [Ψ, Ψinv, mul_add, sub_mul, hPP s]
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |C i j|
  have hP_bdd : ∀ s : ℝ, ∀ i j, |P s i j| ≤ ∑ a : Fin n, ∑ b : Fin n, |C a b| := by
    intro s i j
    have hle1 : |P s i j| ≤ |C i j| := by
      dsimp [P]
      rw [abs_mul, abs_neg]
      calc |C i j| * |Real.cos (β i j * s)| ≤ |C i j| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |C i j| := mul_one _
    have hle2 : |C i j| ≤ ∑ b : Fin n, |C i b| :=
      Finset.single_le_sum (fun b _ ↦ abs_nonneg (C i b)) (Finset.mem_univ j)
    have hle3 : ∑ b : Fin n, |C i b| ≤ ∑ a : Fin n, ∑ b : Fin n, |C a b| :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (C a b))
        (Finset.mem_univ i)
    exact hle1.trans (hle2.trans hle3)
  have hΨ_bdd : ∀ s : ℝ, ∀ i j, |Ψ s i j| ≤ M := fun s i j ↦ by
    have h1ij : |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    exact (abs_add_le _ _).trans (add_le_add h1ij (hP_bdd s i j))
  have hΨinv_bdd : ∀ s : ℝ, ∀ i j, |Ψinv s i j| ≤ M := fun s i j ↦ by
    have h1ij : |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    exact (abs_sub _ _).trans (add_le_add h1ij (hP_bdd s i j))
  refine realizesAveragedMatrix_of_hasBoundedPrimitive hΨ_cont hΨinv_cont hΨ_deriv h1 h2
    hΨ_bdd hΨinv_bdd (fun i j ↦ ?_) (fun a b ↦ ?_)
  · have hP_eq : (fun s : ℝ ↦ (Ψ s - 1) i j) = fun s : ℝ ↦ -C i j * Real.cos (β i j * s) := by
      ext s; simp [Ψ, P]
    rw [hP_eq]
    exact (ODE.hasBoundedPrimitive_cos (hβ_pos i j).ne').const_mul (-C i j)
  · have hexpand : (fun s : ℝ ↦ (Ψinv s * A * Ψ s - sinusoidalAveragedMatrix A U β S) a b) =
        fun s : ℝ ↦
          (∑ c : Fin n, (A a c * (-C c b)) * Real.cos (β c b * s)) +
          (∑ c : Fin n, (C a c * A c b) * Real.cos (β a c * s)) +
          ∑ c : Fin n, ∑ d : Fin n,
            (if (a, c) ∈ S ∧ (d, b) ∈ S then
              if β a c = β d b then
                (-(C a c * A c d * C d b)) * (Real.cos (β a c * s) ^ 2 - 1 / 2)
              else
                (-(C a c * A c d * C d b)) * (Real.cos (β a c * s) * Real.cos (β d b * s))
            else 0) := by
      ext s
      have hmat : Ψinv s * A * Ψ s = A + A * P s - P s * A - P s * A * P s := by
        simp [Ψ, Ψinv, mul_add, sub_mul]; abel
      rw [Matrix.sub_apply, hmat]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, sinusoidalAveragedMatrix,
        Matrix.of_apply]
      have hAP : (∑ c : Fin n, A a c * P s c b) =
          ∑ c : Fin n, (A a c * (-C c b)) * Real.cos (β c b * s) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [P]; ring
      have hPA : (∑ c : Fin n, P s a c * A c b) =
          -(∑ c : Fin n, (C a c * A c b) * Real.cos (β a c * s)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [P]; ring
      have hPAP : (∑ d : Fin n, (∑ c : Fin n, P s a c * A c d) * P s d b) =
          ∑ c : Fin n, ∑ d : Fin n, (P s a c * A c d * P s d b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
      have hquad : -(∑ c : Fin n, ∑ d : Fin n, P s a c * A c d * P s d b) +
          (1 / 2 : ℝ) * ∑ c : Fin n, ∑ d : Fin n,
            (if (a, c) ∈ S ∧ (d, b) ∈ S ∧ β a c = β d b then C a c * A c d * C d b else 0) =
          ∑ c : Fin n, ∑ d : Fin n,
            (if (a, c) ∈ S ∧ (d, b) ∈ S then
              if β a c = β d b then
                (-(C a c * A c d * C d b)) * (Real.cos (β a c * s) ^ 2 - 1 / 2)
              else
                (-(C a c * A c d * C d b)) * (Real.cos (β a c * s) * Real.cos (β d b * s))
            else 0) := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        by_cases hac : (a, c) ∈ S <;> by_cases hdb : (d, b) ∈ S
        · by_cases hβ : β a c = β d b
          · simp [P, hac, hdb, hβ, sq]; ring
          · simp [P, hac, hdb, hβ]; ring
        · simp [P, hac, hdb, hC_supp d b hdb]
        · simp [P, hac, hdb, hC_supp a c hac]
        · simp [P, hac, hdb, hC_supp a c hac, hC_supp d b hdb]
      have hC_eq : ∀ x y, C x y = U x y / β x y := fun _ _ ↦ rfl
      calc A a b + (A * P s) a b - (P s * A) a b - (P s * A * P s) a b -
            (A a b - (1 / 2 : ℝ) * ∑ c : Fin n, ∑ d : Fin n,
              if (a, c) ∈ S ∧ (d, b) ∈ S ∧ β a c = β d b then
                (U a c / β a c) * A c d * (U d b / β d b) else 0)
          = (A * P s) a b - (P s * A) a b - (P s * A * P s) a b +
              (1 / 2 : ℝ) * ∑ c : Fin n, ∑ d : Fin n,
                (if (a, c) ∈ S ∧ (d, b) ∈ S ∧ β a c = β d b then
                  C a c * A c d * C d b else 0) := by
            simp_rw [hC_eq]; ring
        _ = (∑ c : Fin n, (A a c * (-C c b)) * Real.cos (β c b * s)) +
              (∑ c : Fin n, (C a c * A c b) * Real.cos (β a c * s)) +
              (-(∑ c : Fin n, ∑ d : Fin n, P s a c * A c d * P s d b) +
                (1 / 2 : ℝ) * ∑ c : Fin n, ∑ d : Fin n,
                  (if (a, c) ∈ S ∧ (d, b) ∈ S ∧ β a c = β d b then
                    C a c * A c d * C d b else 0)) := by
            simp only [Matrix.mul_apply] at hAP hPA hPAP ⊢
            rw [hAP, hPA, hPAP]; ring
        _ = _ := by rw [hquad]
    rw [hexpand]
    refine (ODE.hasBoundedPrimitive_sum Finset.univ _ fun c _ ↦
      (ODE.hasBoundedPrimitive_cos (hβ_pos c b).ne').const_mul _).add ?_ |>.add ?_
    · exact ODE.hasBoundedPrimitive_sum Finset.univ _ fun c _ ↦
        (ODE.hasBoundedPrimitive_cos (hβ_pos a c).ne').const_mul _
    · refine ODE.hasBoundedPrimitive_sum Finset.univ _ fun c _ ↦
        ODE.hasBoundedPrimitive_sum Finset.univ _ fun d _ ↦ ?_
      by_cases hmem : (a, c) ∈ S ∧ (d, b) ∈ S
      · by_cases hβ : β a c = β d b
        · convert (ODE.hasBoundedPrimitive_cos_sq_sub_half (hβ_pos a c).ne').const_mul
            (-(C a c * A c d * C d b)) using 2 with s
          simp only [hmem.1, hmem.2, hβ, and_self, ↓reduceIte]
        · convert (ODE.hasBoundedPrimitive_cos_mul_cos (hβ_pos a c) (hβ_pos d b) hβ).const_mul
            (-(C a c * A c d * C d b)) using 2 with s
          simp only [hmem.1, hmem.2, hβ, and_self, ↓reduceIte]
      · simp only [hmem, ↓reduceIte]
        exact ODE.hasBoundedPrimitive_zero

end MasterSinusoidal

/-! ### 2. Modifying Edges via Direct Vibrations (Section IV.A) -/

section DirectEdges

variable {n : ℕ}

/-- **Direct vibrational control design**:
If `(j, i) ∈ E(A)` and `(i, j) ∈ E(A)` with `A j i < 0` (resp. `0 < A j i`), then for any
`δ > 0`, a direct sinusoidal vibration `v_{ij}(s) = u sin (β s)` with `β > 0` and
`(u / β) ^ 2 = 2 * δ / |A j i|` realizes `Abar = A + δ E_{ij}` (resp. `A - δ E_{ij}`). -/
theorem lemma_direct_design {A : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n}
    (hji : (networkDigraph A).Adj j i) (hopp : (networkDigraph A).Adj i j)
    {δ : ℝ} (hδ : 0 < δ) {u β : ℝ} (hβ : 0 < β)
    (hratio : (u / β) ^ 2 = 2 * δ / |A j i|) :
    let V := mkSinMatrix (Matrix.single i j u) (Matrix.of fun _ _ ↦ β)
    let Abar := A + (if A j i < 0 then δ else -δ) • Matrix.single i j (1 : ℝ)
    IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar := by
  classical
  dsimp only
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j u
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
  let S : Set (Fin n × Fin n) := {(i, j)}
  have hA_supp : ∀ p ∈ S, A p.1 p.2 ≠ 0 := fun p hp ↦ by
    rcases Set.mem_singleton_iff.mp hp with rfl
    exact hji.2
  have hU_supp : ∀ a b, (a, b) ∉ S → U a b = 0 := fun a b hab ↦ by
    have hne : a ≠ i ∨ b ≠ j := by
      by_contra hnot; push Not at hnot; exact hab (by simp [S, hnot.1, hnot.2])
    rcases hne with h | h <;> simp [U, Ne.symm h]
  have hno2 : ∀ p ∈ S, ∀ q ∈ S, p.2 ≠ q.1 := fun p hp q hq ↦ by
    rcases Set.mem_singleton_iff.mp hp with rfl
    rcases Set.mem_singleton_iff.mp hq with rfl
    exact hji.1
  obtain ⟨hVad, hreal⟩ :=
    realizesAveragedMatrix_of_no_two_step (A := A) (U := U) (β := freq) (S := S)
      hA_supp hU_supp (fun _ _ ↦ hβ) hno2
  refine ⟨hVad, ?_⟩
  convert hreal using 1
  ext a b
  have hsin_eq : sinusoidalAveragedMatrix A U freq S a b =
      if a = i ∧ b = j then A i j - (1 / 2 : ℝ) * ((u / β) ^ 2 * A j i) else A a b := by
    by_cases hab : a = i ∧ b = j
    · rcases hab with ⟨rfl, rfl⟩
      have hterm : ∀ c d : Fin n,
          (if (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b then
            (U a c / freq a c) * A c d * (U d b / freq d b) else 0) =
          if c = b ∧ d = a then (u / β) ^ 2 * A b a else 0 := by
        intro c d
        by_cases hcd : c = b ∧ d = a
        · rcases hcd with ⟨rfl, rfl⟩
          have hs1 : (d, c) ∈ S := rfl
          simp only [hs1, freq, Matrix.of_apply, and_self, ↓reduceIte, U,
            Matrix.single_apply_same, sq]
          ring
        · have hnot : ¬ ((a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b) := by
            rintro ⟨h1, h2, _⟩
            exact hcd ⟨congrArg Prod.snd h1, congrArg Prod.fst h2⟩
          simp only [hnot, hcd, ↓reduceIte]
      simp only [sinusoidalAveragedMatrix, Matrix.of_apply]
      simp_rw [hterm]
      rw [Finset.sum_eq_single b (fun c _ hcb ↦ Finset.sum_eq_zero fun d _ ↦ by
        simp [hcb]) (by simp)]
      rw [Finset.sum_eq_single a (fun d _ hda ↦ by simp [hda]) (by simp)]
      simp
    · have hsum : (∑ c : Fin n, ∑ d : Fin n,
          if (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b then
            (U a c / freq a c) * A c d * (U d b / freq d b) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
          split_ifs with h
          · exact False.elim (hab ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.2.1⟩)
          · rfl
      simp only [sinusoidalAveragedMatrix, Matrix.of_apply, hab, ↓reduceIte, hsum, mul_zero,
        sub_zero]
  rw [hsin_eq]
  by_cases hab : a = i ∧ b = j
  · rcases hab with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.single_apply_same, mul_one]
    have hAji_ne : A b a ≠ 0 := hopp.2
    rcases lt_or_gt_of_ne hAji_ne with hneg | hpos
    · have habs : |A b a| = -A b a := abs_of_neg hneg
      have hval : (1 / 2 : ℝ) * ((u / β) ^ 2 * A b a) = -δ := by
        rw [hratio, habs]; field_simp [hneg.ne]
      simp only [hval, hneg, ↓reduceIte]
      ring
    · have habs : |A b a| = A b a := abs_of_pos hpos
      have hval : (1 / 2 : ℝ) * ((u / β) ^ 2 * A b a) = δ := by
        rw [hratio, habs]; field_simp [hpos.ne']
      simp only [hval, hpos.not_gt, ↓reduceIte]
      ring
  · simp only [hab, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 : Matrix.single i j (1 : ℝ) a b = 0 := by
      rcases not_and_or.mp hab with h | h <;> simp [Ne.symm h]
    rw [h0, mul_zero, add_zero]

/-- **Sufficient conditions for direct increasability and decreasability**:
For `(j, i) ∈ E(A)`:
(i) `(j, i)` is directly vibrationally increasable if `(i, j) ∈ E(A)` and `A j i < 0`;
(ii) `(j, i)` is directly vibrationally decreasable if `(i, j) ∈ E(A)` and `0 < A j i`. -/
theorem theorem_direct_modifiability {A : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n}
    (hji : (networkDigraph A).Adj j i) (hopp : (networkDigraph A).Adj i j) :
    (A j i < 0 → IsVibrationallyIncreasable A j i) ∧
    (0 < A j i → IsVibrationallyDecreasable A j i) := by
  refine ⟨fun hneg ↦ ⟨hji, fun δ hδ ↦ ?_⟩, fun hpos ↦ ⟨hji, fun δ hδ ↦ ?_⟩⟩
  · let u : ℝ := Real.sqrt (2 * δ / |A j i|)
    have hratio : (u / 1) ^ 2 = 2 * δ / |A j i| := by
      rw [div_one, Real.sq_sqrt (div_nonneg (by positivity) (abs_nonneg _))]
    obtain ⟨hVad, hreal⟩ := lemma_direct_design hji hopp hδ one_pos hratio
    refine ⟨_, _, hVad, hreal, ?_⟩
    simp [hneg]
  · let u : ℝ := Real.sqrt (2 * δ / |A j i|)
    have hratio : (u / 1) ^ 2 = 2 * δ / |A j i| := by
      rw [div_one, Real.sq_sqrt (div_nonneg (by positivity) (abs_nonneg _))]
    obtain ⟨hVad, hreal⟩ := lemma_direct_design hji hopp hδ one_pos hratio
    refine ⟨_, _, hVad, hreal, ?_⟩
    simp [hpos.not_gt, sub_eq_add_neg]

/-- **Direct vibrational edge removal**:
An edge `(j, i) ∈ E(A)` is directly removable if `(i, j) ∈ E(A)` and `sgn(A i j) = sgn(A j i)`,
using `v_{ij}(s) = u sin (β s)` with `(u / β) ^ 2 = 2 * A i j / A j i` (leaving all other entries
of `A` unchanged). -/
theorem corollary_direct_removal {A : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n}
    (hji : (networkDigraph A).Adj j i) (hopp : (networkDigraph A).Adj i j)
    (hsgn : Real.sign (A i j) = Real.sign (A j i)) :
    IsVibrationallyRemovableEdge A j i ∧
      ∀ {u β : ℝ}, 0 < β → (u / β) ^ 2 = 2 * A i j / A j i →
        let V := mkSinMatrix (Matrix.single i j u) (Matrix.of fun _ _ ↦ β)
        let Abar := A - A i j • Matrix.single i j (1 : ℝ)
        IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar := by
  have hmul_pos : 0 < A i j * A j i := (sign_eq_iff_mul_pos hji.2 hopp.2).mp hsgn
  have hdiv_pos : 0 < A i j / A j i := by
    rcases lt_or_gt_of_ne hopp.2 with hneg | hpos
    · have hij_neg : A i j < 0 := by nlinarith
      exact div_pos_of_neg_of_neg hij_neg hneg
    · have hij_pos : 0 < A i j := by nlinarith
      exact div_pos hij_pos hpos
  have hdesign : ∀ {u β : ℝ}, 0 < β → (u / β) ^ 2 = 2 * A i j / A j i →
      let V := mkSinMatrix (Matrix.single i j u) (Matrix.of fun _ _ ↦ β)
      let Abar := A - A i j • Matrix.single i j (1 : ℝ)
      IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar := by
    intro u β hβ hratio
    rcases lt_or_gt_of_ne hopp.2 with hneg | hpos
    · have hij_neg : A i j < 0 := by nlinarith
      have hratio' : (u / β) ^ 2 = 2 * (-A i j) / |A j i| := by
        rw [abs_of_neg hneg, hratio]; ring
      obtain ⟨hVad, hreal⟩ :=
        lemma_direct_design hji hopp (neg_pos.mpr hij_neg) hβ hratio'
      simpa [hneg, sub_eq_add_neg, neg_smul] using And.intro hVad hreal
    · have hij_pos : 0 < A i j := by nlinarith
      have hratio' : (u / β) ^ 2 = 2 * A i j / |A j i| := by
        rw [abs_of_pos hpos, hratio]
      obtain ⟨hVad, hreal⟩ := lemma_direct_design hji hopp hij_pos hβ hratio'
      simpa [hpos.not_gt, sub_eq_add_neg, neg_smul] using And.intro hVad hreal
  refine ⟨⟨hji, ?_⟩, hdesign⟩
  obtain ⟨hVad, hreal⟩ := hdesign (u := Real.sqrt (2 * A i j / A j i)) (β := 1) one_pos
    (by rw [div_one, Real.sq_sqrt (by rw [mul_div_assoc]; positivity)])
  exact ⟨_, _, hVad, hreal, by simp⟩

end DirectEdges

/-! ### 3. Modifying Edges via Joint Vibrations (Section IV.B & Appendix A) -/

section JointEdges

variable {n : ℕ}

private lemma single_add_single_eq_zero_of_notMem {n : ℕ} {i₁ j₁ i₂ j₂ a b : Fin n}
    {c₁ c₂ : ℝ} (hab : (a, b) ∉ ({(i₁, j₁), (i₂, j₂)} : Set (Fin n × Fin n))) :
    (Matrix.single i₁ j₁ c₁ + Matrix.single i₂ j₂ c₂) a b = 0 := by
  have h1 : a ≠ i₁ ∨ b ≠ j₁ := not_and_or.mp fun h ↦ hab (Or.inl (Prod.ext h.1 h.2))
  have h2 : a ≠ i₂ ∨ b ≠ j₂ := not_and_or.mp fun h ↦ hab (Or.inr (Prod.ext h.1 h.2))
  have hs1 : Matrix.single i₁ j₁ c₁ a b = 0 := by
    rcases h1 with h | h <;> simp [Matrix.single, Ne.symm h]
  have hs2 : Matrix.single i₂ j₂ c₂ a b = 0 := by
    rcases h2 with h | h <;> simp [Matrix.single, Ne.symm h]
  simp [hs1, hs2]

/-- **Joint vibrational control design**:
Given a 3-edge trail `{(j, p), (p, q), (q, i)}` in `G(A)` with `j ≠ i`, injecting same-frequency
sinusoidal vibrations `v_{pj}(s) = u_pj sin (β s)` and `v_{iq}(s) = u_iq sin (β s)` (`β > 0`)
into the two driver edges `(j, p)` and `(q, i)` realizes an averaged matrix `Abar` whose `(i, j)`
entry is `A i j + δ` in all three situations `(S1)-(S3)`:
- `(S1)` `p ≠ i`, `q ≠ j`, `δ = -(u_iq * A q p * u_pj) / (2 * β ^ 2)`;
- `(S2)` `p = i`, `q ≠ j`, `δ = -(u_iq * A q i * u_pj + u_pj ^ 2 * A j i) / (2 * β ^ 2)`;
- `(S3)` `q = j`, `p ≠ i`, `δ = -(u_iq * A j p * u_pj + u_iq ^ 2 * A j i) / (2 * β ^ 2)`. -/
theorem lemma_joint_design {A : Matrix (Fin n) (Fin n) ℝ} {j p q i : Fin n} (hji : j ≠ i)
    (ht : IsTrailThree A j p q i) {u_pj u_iq β : ℝ} (hβ : 0 < β) :
    let U : Matrix (Fin n) (Fin n) ℝ := Matrix.single p j u_pj + Matrix.single i q u_iq
    let V : ℝ → Matrix (Fin n) (Fin n) ℝ := mkSinMatrix U (Matrix.of fun _ _ ↦ β)
    ∃ Abar : Matrix (Fin n) (Fin n) ℝ,
      IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧
      (p ≠ i ∧ q ≠ j → Abar i j = A i j - (u_iq * A q p * u_pj) / (2 * β ^ 2)) ∧
      (p = i ∧ q ≠ j → Abar i j = A i j - (u_iq * A q i * u_pj + u_pj ^ 2 * A j i) / (2 * β ^ 2)) ∧
      (q = j ∧ p ≠ i →
        Abar i j = A i j - (u_iq * A j p * u_pj + u_iq ^ 2 * A j i) / (2 * β ^ 2)) := by
  classical
  dsimp only
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.single p j u_pj + Matrix.single i q u_iq
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
  let S : Set (Fin n × Fin n) := {(p, j), (i, q)}
  have hpj_ne_iq : (p, j) ≠ (i, q) := by
    intro heq
    have hp : p = i := congrArg Prod.fst heq
    have hq : j = q := congrArg Prod.snd heq
    apply ht.2.2.2.2.2
    rw [hp, ← hq]
  have hA_supp : ∀ e ∈ S, A e.1 e.2 ≠ 0 := by
    rintro e (rfl | rfl)
    · exact ht.1.2
    · exact ht.2.2.1.2
  have hU_supp : ∀ a b, (a, b) ∉ S → U a b = 0 := fun _ _ hab ↦
    single_add_single_eq_zero_of_notMem hab
  have hno2 : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.2 ≠ e₂.1 := by
    rintro e₁ (rfl | rfl) e₂ (rfl | rfl)
    · exact ht.1.1
    · exact hji
    · exact ht.2.1.1.symm
    · exact ht.2.2.1.1
  obtain ⟨hVad, hreal⟩ :=
    realizesAveragedMatrix_of_no_two_step (A := A) (U := U) (β := freq) (S := S)
      hA_supp hU_supp (fun _ _ ↦ hβ) hno2
  let Abar := sinusoidalAveragedMatrix A U freq S
  refine ⟨Abar, hVad, hreal, ?_, ?_, ?_⟩
  · rintro ⟨hpi, hqj⟩
    have hU_pj : U p j = u_pj := by
      simp [U, Ne.symm hpi]
    have hU_iq : U i q = u_iq := by
      simp [U, hpi]
    have hsum : (∑ c : Fin n, ∑ d : Fin n,
        if (i, c) ∈ S ∧ (d, j) ∈ S ∧ freq i c = freq d j then
          (U i c / freq i c) * A c d * (U d j / freq d j) else 0) =
        (u_iq * A q p * u_pj) / β ^ 2 := by
      rw [Finset.sum_eq_single q (fun c _ hcq ↦ Finset.sum_eq_zero fun d _ ↦ by
        split_ifs with h
        · rcases h.1 with h1 | h1
          · exact absurd (congrArg Prod.fst h1).symm hpi
          · exact absurd (congrArg Prod.snd h1) hcq
        · rfl) (by simp)]
      rw [Finset.sum_eq_single p (fun d _ hdp ↦ by
        split_ifs with h
        · rcases h.2.1 with h2 | h2
          · exact absurd (congrArg Prod.fst h2) hdp
          · exact absurd (congrArg Prod.snd h2) hqj.symm
        · rfl) (by simp)]
      have hmem1 : (i, q) ∈ S := Or.inr rfl
      have hmem2 : (p, j) ∈ S := Or.inl rfl
      simp only [hmem1, hmem2, freq, Matrix.of_apply, and_self, ↓reduceIte, hU_iq, hU_pj]
      ring
    simp only [Abar, sinusoidalAveragedMatrix, Matrix.of_apply, hsum]
    ring
  · rintro ⟨rfl, hqj⟩
    have hU_pj : U p j = u_pj := by
      simp [U, hqj]
    have hU_pq : U p q = u_iq := by
      simp [U, Ne.symm hqj]
    have hsum : (∑ c : Fin n, ∑ d : Fin n,
        if (p, c) ∈ S ∧ (d, j) ∈ S ∧ freq p c = freq d j then
          (U p c / freq p c) * A c d * (U d j / freq d j) else 0) =
        (u_iq * A q p * u_pj + u_pj ^ 2 * A j p) / β ^ 2 := by
      have hd_single : ∀ c : Fin n,
          (∑ d : Fin n, if (p, c) ∈ S ∧ (d, j) ∈ S ∧ freq p c = freq d j then
            (U p c / freq p c) * A c d * (U d j / freq d j) else 0) =
          if (p, c) ∈ S then (U p c / β) * A c p * (u_pj / β) else 0 := by
        intro c
        rw [Finset.sum_eq_single p (fun d _ hdp ↦ by
          split_ifs with h
          · rcases h.2.1 with h2 | h2
            · exact absurd (congrArg Prod.fst h2) hdp
            · exact absurd (congrArg Prod.snd h2) hqj.symm
          · rfl) (by simp)]
        by_cases hpc : (p, c) ∈ S
        · have hmem2 : (p, j) ∈ S := Or.inl rfl
          simp [hpc, hmem2, freq, hU_pj]
        · simp [hpc]
      simp_rw [hd_single]
      have hS_eq : ∀ c : Fin n, ((p, c) ∈ S) ↔ (c = j ∨ c = q) := fun c ↦ by
        simp [S]
      simp_rw [hS_eq]
      rw [← Finset.sum_filter,
        show Finset.univ.filter (fun c : Fin n ↦ c = j ∨ c = q) = {j, q} from by
          ext c; simp [Finset.mem_insert, Finset.mem_singleton],
        Finset.sum_pair hqj.symm]
      simp only [hU_pj, hU_pq]
      ring
    simp only [Abar, sinusoidalAveragedMatrix, Matrix.of_apply]
    have hsum' : (∑ c : Fin n, ∑ d : Fin n,
        if (p, c) ∈ S ∧ (d, j) ∈ S ∧ freq p c = freq d j then
          (U p c / freq p c) * A c d * (U d j / freq d j) else 0) =
        (u_iq * A q p * u_pj + u_pj ^ 2 * A j p) / β ^ 2 := hsum
    rw [hsum']
    ring
  · rintro ⟨rfl, hpi⟩
    have hU_pq : U p q = u_pj := by
      simp [U, Ne.symm hpi]
    have hU_iq : U i q = u_iq := by
      simp [U, hpi]
    have hsum : (∑ c : Fin n, ∑ d : Fin n,
        if (i, c) ∈ S ∧ (d, q) ∈ S ∧ freq i c = freq d q then
          (U i c / freq i c) * A c d * (U d q / freq d q) else 0) =
        (u_iq * A q p * u_pj + u_iq ^ 2 * A q i) / β ^ 2 := by
      rw [Finset.sum_eq_single q (fun c _ hcq ↦ Finset.sum_eq_zero fun d _ ↦ by
        split_ifs with h
        · rcases h.1 with h1 | h1
          · exact absurd (congrArg Prod.fst h1).symm hpi
          · exact absurd (congrArg Prod.snd h1) hcq
        · rfl) (by simp)]
      have hS_eq : ∀ d : Fin n, ((d, q) ∈ S) ↔ (d = p ∨ d = i) := fun d ↦ by
        simp [S]
      have hterm : ∀ d : Fin n,
          (if (i, q) ∈ S ∧ (d, q) ∈ S ∧ freq i q = freq d q then
            (U i q / freq i q) * A q d * (U d q / freq d q) else 0) =
          if d = p ∨ d = i then (u_iq / β) * A q d * (U d q / β) else 0 := fun d ↦ by
        have hmem1 : (i, q) ∈ S := Or.inr rfl
        simp [hS_eq d, hmem1, freq, hU_iq]
      simp_rw [hterm]
      rw [← Finset.sum_filter,
        show Finset.univ.filter (fun d : Fin n ↦ d = p ∨ d = i) = {p, i} from by
          ext d; simp [Finset.mem_insert, Finset.mem_singleton],
        Finset.sum_pair hpi, hU_pq, hU_iq]
      ring
    simp only [Abar, sinusoidalAveragedMatrix, Matrix.of_apply, hsum]
    ring

/-- **Sufficient condition for joint controllability**:
An edge `(j, i) ∈ E(A)` is vibrationally controllable if there exist `p, q` forming a 3-edge
directed trail `{(j, p), (p, q), (q, i)}` in `G(A)`. -/
theorem theorem_joint_controllability {A : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n}
    (hji : (networkDigraph A).Adj j i) (htrail : ∃ p q : Fin n, IsTrailThree A j p q i) :
    IsVibrationallyControllable A j i := by
  obtain ⟨p, q, ht⟩ := htrail
  have hreal_all : ∀ δ : ℝ, ∃ V Abar,
      IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧ Abar i j = A i j + δ := by
    intro δ
    rcases isTrailThree_cases hji.1 ht with hS1 | ⟨rfl, hqj⟩ | ⟨rfl, hpi⟩
    · have haqp : A q p ≠ 0 := ht.2.1.2
      obtain ⟨Abar, hVad, hreal, h1, _, _⟩ :=
        lemma_joint_design (A := A) (j := j) (p := p) (q := q) (i := i) hji.1 ht
          (u_pj := 1) (u_iq := -2 * δ / A q p) (β := 1) one_pos
      refine ⟨_, Abar, hVad, hreal, ?_⟩
      rw [h1 ⟨hS1.1, hS1.2.1⟩]
      field_simp [haqp]; ring
    · have haqp : A q p ≠ 0 := ht.2.1.2
      obtain ⟨Abar, hVad, hreal, _, h2, _⟩ :=
        lemma_joint_design (A := A) (j := j) (p := p) (q := q) (i := p) hji.1 ht
          (u_pj := 1) (u_iq := (-2 * δ - A j p) / A q p) (β := 1) one_pos
      refine ⟨_, Abar, hVad, hreal, ?_⟩
      rw [h2 ⟨rfl, hqj⟩]
      field_simp [haqp]; ring
    · have haqp : A q p ≠ 0 := ht.2.1.2
      obtain ⟨Abar, hVad, hreal, _, _, h3⟩ :=
        lemma_joint_design (A := A) (j := q) (p := p) (q := q) (i := i) hji.1 ht
          (u_pj := (-2 * δ - A q i) / A q p) (u_iq := 1) (β := 1) one_pos
      refine ⟨_, Abar, hVad, hreal, ?_⟩
      rw [h3 ⟨rfl, hpi⟩]
      field_simp [haqp]; ring
  refine ⟨⟨hji, fun δ _ ↦ hreal_all δ⟩, ⟨hji, fun δ _ ↦ ?_⟩⟩
  simpa only [sub_eq_add_neg] using hreal_all (-δ)

/-- **Joint vibrational edge creatability**:
A non-edge `(j, i) ∉ E(A)` (`j ≠ i`, `A i j = 0`) is vibrationally creatable if there exist
`p, q` such that `{(j, p), (p, q), (q, i)}` is a directed path in `G(A)`. Moreover, any `δ ∈ ℝ`
is achieved at `(i, j)` when `-(u_iq * A q p * u_pj) / (2 * β ^ 2) = δ`. -/
theorem corollary_creatability {A : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n}
    (hne : j ≠ i) (hzero : A i j = 0)
    (hpath : ∃ p q : Fin n, IsPathThree A j p q i) :
    IsVibrationallyCreatable A j i ∧
      ∀ {p q : Fin n}, IsPathThree A j p q i →
        ∀ {u_pj u_iq β : ℝ}, 0 < β →
          ∃ Abar : Matrix (Fin n) (Fin n) ℝ,
            IsAdmissibleVibration A
              (mkSinMatrix (Matrix.single p j u_pj + Matrix.single i q u_iq)
                (Matrix.of fun _ _ ↦ β)) ∧
            RealizesAveragedMatrix A
              (mkSinMatrix (Matrix.single p j u_pj + Matrix.single i q u_iq)
                (Matrix.of fun _ _ ↦ β)) Abar ∧
            Abar i j = -(u_iq * A q p * u_pj) / (2 * β ^ 2) := by
  have hdes : ∀ {p q : Fin n}, IsPathThree A j p q i →
      ∀ {u_pj u_iq β : ℝ}, 0 < β →
        ∃ Abar : Matrix (Fin n) (Fin n) ℝ,
          IsAdmissibleVibration A
            (mkSinMatrix (Matrix.single p j u_pj + Matrix.single i q u_iq)
              (Matrix.of fun _ _ ↦ β)) ∧
          RealizesAveragedMatrix A
            (mkSinMatrix (Matrix.single p j u_pj + Matrix.single i q u_iq)
              (Matrix.of fun _ _ ↦ β)) Abar ∧
          Abar i j = -(u_iq * A q p * u_pj) / (2 * β ^ 2) := by
    intro p q hp u_pj u_iq β hβ
    obtain ⟨Abar, hVad, hreal, h1, _, _⟩ :=
      lemma_joint_design (A := A) hne hp.1 (u_pj := u_pj) (u_iq := u_iq) (β := β) hβ
    refine ⟨Abar, hVad, hreal, ?_⟩
    rw [h1 ⟨hp.2.2.1, hp.2.2.2⟩, hzero, zero_sub]
    ring
  refine ⟨⟨hne, hzero, fun δ _ ↦ ?_⟩, hdes⟩
  obtain ⟨p, q, hp⟩ := hpath
  have haqp : A q p ≠ 0 := hp.1.2.1.2
  obtain ⟨Abar, hVad, hreal, heq⟩ :=
    hdes hp (u_pj := 1) (u_iq := -2 * δ / A q p) (β := 1) one_pos
  refine ⟨_, Abar, hVad, hreal, ?_⟩
  rw [heq]
  field_simp [haqp]

end JointEdges

/-! ### 4. Single-Edge Stabilization Benchmark (`single_edge_stabilization`, Figure 4) -/

section ExampleOne

/-- **Single-edge direct vs joint stabilization benchmark**:
For the unstable 4-node network `A`:
1. `A` is not Hurwitz stable;
2. Direct vibration `v_{30}(s) = 4 sin s` on edge `(0, 3)` (1-indexed `(1, 4)`) produces `A_dir`
   with `A_dir 3 0 = 7` and `A_dir.IsHurwitzStable`, hence vibrationally stabilizes `A`;
3. Joint vibration `v_{10}(s) = 4 sin s`, `v_{32}(s) = -4 sin s` on driver edges `(0, 1)` and
   `(2, 3)` (1-indexed `(1, 2)` and `(3, 4)`) realizes `A_joint` with `A_joint 3 0 = 7`, but
   creates the unintended new edge `(2, 1)` (1-indexed `(3, 2)`) with weight
   `A_joint 1 2 = -8 ≠ 0`. -/
theorem example_single_edge_stabilization :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![![0.1, 0, 0, -1],
        ![1, -1, 0, 0],
        ![0, 1, -0.3, 0],
        ![-1, 0, 1, -0.2]]
    let V_dir : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
      mkSinMatrix (Matrix.single 3 0 4) (Matrix.of fun _ _ ↦ 1)
    let A_dir : Matrix (Fin 4) (Fin 4) ℝ := A + (8 : ℝ) • Matrix.single 3 0 (1 : ℝ)
    let V_joint : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
      mkSinMatrix (Matrix.single 1 0 4 + Matrix.single 3 2 (-4)) (Matrix.of fun _ _ ↦ 1)
    let A_joint : Matrix (Fin 4) (Fin 4) ℝ :=
      A + (8 : ℝ) • Matrix.single 3 0 (1 : ℝ) + (-8 : ℝ) • Matrix.single 1 2 (1 : ℝ)
    ¬ A.IsHurwitzStable ∧
      IsAdmissibleVibration A V_dir ∧ RealizesAveragedMatrix A V_dir A_dir ∧
      A_dir.IsHurwitzStable ∧ IsVibrationallyStabilizable A ∧
      IsAdmissibleVibration A V_joint ∧ RealizesAveragedMatrix A V_joint A_joint ∧
      A_joint 3 0 = 7 ∧ A 1 2 = 0 ∧ A_joint 1 2 = -8 := by
  classical
  dsimp only
  set A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0.1, 0, 0, -1],
      ![1, -1, 0, 0],
      ![0, 1, -0.3, 0],
      ![-1, 0, 1, -0.2]]
  let V_dir : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    mkSinMatrix (Matrix.single 3 0 4) (Matrix.of fun _ _ ↦ 1)
  let A_dir : Matrix (Fin 4) (Fin 4) ℝ := A + (8 : ℝ) • Matrix.single 3 0 (1 : ℝ)
  let V_joint : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    mkSinMatrix (Matrix.single 1 0 4 + Matrix.single 3 2 (-4)) (Matrix.of fun _ _ ↦ 1)
  let A_joint : Matrix (Fin 4) (Fin 4) ℝ :=
    A + (8 : ℝ) • Matrix.single 3 0 (1 : ℝ) + (-8 : ℝ) • Matrix.single 1 2 (1 : ℝ)
  have hnot_A : ¬ A.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_four_iff]
    rintro ⟨_, hpm2, _⟩
    simp only [Matrix.principalMinorSum_two_fin_four, A, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hpm2
    norm_num at hpm2
  -- Direct vibration realization
  have h03 : (networkDigraph A).Adj 0 3 := ⟨by decide, by simp [A]⟩
  have h30 : (networkDigraph A).Adj 3 0 := ⟨by decide, by simp [A]⟩
  obtain ⟨hVdir_ad, hVdir_real⟩ := lemma_direct_design h03 h30 (δ := 8) (by norm_num)
    (u := 4) (β := 1) one_pos (by simp [A]; norm_num)
  have hVdir_real' : RealizesAveragedMatrix A V_dir A_dir := by
    simpa [A, V_dir, A_dir] using hVdir_real
  -- A_dir is Hurwitz stable via quartic Routh-Hurwitz
  have hHur_dir : A_dir.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_four_iff_minimal]
    simp only [Matrix.trace_fin_four, Matrix.principalMinorSum_two_fin_four,
      Matrix.principalMinorSum_three_fin_four, Matrix.det_fin_four_quartic_routh_hurwitz,
      A_dir, A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hstab : IsVibrationallyStabilizable A :=
    hVdir_real'.isVibrationallyStabilizable_of_isHurwitzStable hVdir_ad hHur_dir
  -- Joint vibration realization
  let Uj : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 1 0 4 + Matrix.single 3 2 (-4)
  let Sj : Set (Fin 4 × Fin 4) := {(1, 0), (3, 2)}
  have hAj_supp : ∀ p ∈ Sj, A p.1 p.2 ≠ 0 := by
    rintro p (rfl | rfl) <;> simp [A]
  have hUj_supp : ∀ a b, (a, b) ∉ Sj → Uj a b = 0 := fun _ _ hab ↦
    single_add_single_eq_zero_of_notMem hab
  have hnoj : ∀ p ∈ Sj, ∀ q ∈ Sj, p.2 ≠ q.1 := by
    rintro p (rfl | rfl) q (rfl | rfl) <;> decide
  obtain ⟨hVj_ad, hVj_real⟩ :=
    realizesAveragedMatrix_of_no_two_step (A := A) (U := Uj)
      (β := Matrix.of fun _ _ ↦ (1 : ℝ)) (S := Sj) hAj_supp hUj_supp (fun _ _ ↦ one_pos) hnoj
  have hVj_eq : sinusoidalAveragedMatrix A Uj (Matrix.of fun _ _ ↦ (1 : ℝ)) Sj = A_joint := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [sinusoidalAveragedMatrix, Uj, Sj, A_joint, A, Matrix.single_apply,
        Fin.sum_univ_four] <;>
      norm_num
  rw [hVj_eq] at hVj_real
  refine ⟨hnot_A, hVdir_ad, hVdir_real', hHur_dir, hstab, hVj_ad, hVj_real, ?_, ?_, ?_⟩
  · simp [A]; norm_num
  · simp [A]
  · simp [A]

end ExampleOne

end Papers.arxiv_2408_08263
