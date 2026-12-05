module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14677.TableRepBasis

/-!
# Real Spinor Data Table for Vector Space Dimension $n = 6$, Part D ($Cl_{0,6}$)

This module formalizes every row (Items 1–7) of the real $8 \times 8$ spinor data table for
$Cl_{0,6}[\mathbb{R}(8)]$ in dimension $n = 6$ of Table IX (`spinorTables.tex`, lines 1315–1370)
in A. Acus and A. Dargys, `arXiv:2412.14677v1`, under standard Lean axioms.

## Main declarations

* $Cl_{0,6}[\mathbb{R}(8)]$: `cl06P`, `completeOrthogonalIdempotents_cl06P`, `cl06P₁`,
  `isIdempotentElem_cl06P₁`, `isPrimitiveIdempotent_cl06P₁`, `cl06CornerRingEquiv`,
  `cl06CornerRingEquiv_apply`, `cl06_corner_basis`, `cl06IdealBasis`, `cl06_ideal_span`,
  `cl06GenMat`, `cl06AlgEquiv`, `cl06AlgEquiv_gen`, `cl06Spinor`, `cl06AlgEquiv_spinor`,
  `cl06Spinor_normSq`.

## Source correspondence

* `spinorTables.tex` lines 1315–1370 (`Table IX`): $Cl_{0,6}[\mathbb{R}(8)]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix symmDiff

/-! ### Private local helpers for $n = 6$ blades, integer monomials, and $8 \times 8$ matrices -/

private def bladeSignInt6 (p q : ℕ) (s t : Finset (Fin (p + q))) : ℤ :=
  (-1 : ℤ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, if (i : ℕ) < p then (1 : ℤ) else -1

private lemma realBlade_mul_eq_signInt6 (p q : ℕ) (s t : Finset (Fin (p + q))) :
    realBlade p q s * realBlade p q t =
      (bladeSignInt6 p q s t : ℝ) • realBlade p q (s ∆ t) := by
  rw [realBlade_mul_realBlade]; congr 1; rw [bladeSignInt6, bladeMulSign_def]; push_cast
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, TauCeti.realCliffordWeight_of_lt hi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma realBlade_sq_one_of_sign6 {p q : ℕ} {s : Finset (Fin (p + q))}
    (h : bladeSignInt6 p q s s = 1) : realBlade p q s * realBlade p q s = 1 := by
  rw [realBlade_mul_eq_signInt6, symmDiff_self, Finset.bot_eq_empty, h, Int.cast_one, one_smul,
    realBlade_empty]

private lemma commute_realBlade_of_sign6 {p q : ℕ} {s t : Finset (Fin (p + q))}
    (h : bladeSignInt6 p q s t = bladeSignInt6 p q t s) :
    Commute (realBlade p q s) (realBlade p q t) := by
  rw [Commute, SemiconjBy, realBlade_mul_eq_signInt6, realBlade_mul_eq_signInt6,
    symmDiff_comm t s, h]

private lemma involutionCube_three_eq {p q : ℕ} (u₀ u₁ u₂ : RealCl p q) (b₀ b₁ b₂ : Bool) :
    involutionCube ![u₀, u₁, u₂] ![b₀, b₁, b₂] =
      involutionFactor u₀ b₀ * involutionFactor u₁ b₁ * involutionFactor u₂ b₂ := by
  rw [involutionCube_def]
  change involutionFactor u₀ b₀ * (involutionFactor u₁ b₁ * (involutionFactor u₂ b₂ * 1)) = _
  rw [mul_one, mul_assoc]

private lemma completeOrthogonalIdempotents_three {p q : ℕ} {u₀ u₁ u₂ : RealCl p q}
    (h0 : u₀ * u₀ = 1) (h1 : u₁ * u₁ = 1) (h2 : u₂ * u₂ = 1)
    (h01 : Commute u₀ u₁) (h02 : Commute u₀ u₂) (h12 : Commute u₁ u₂) :
    CompleteOrthogonalIdempotents (involutionCube ![u₀, u₁, u₂]) := by
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact h01 | exact h01.symm
    | exact h02 | exact h02.symm
    | exact h12 | exact h12.symm

private lemma scalarTrace_involutionCube_three_ttt {p q : ℕ} {s₀ s₁ s₂ : Finset (Fin (p + q))}
    (h₀ : s₀ ≠ ∅) (h₁ : s₁ ≠ ∅) (h₂ : s₂ ≠ ∅)
    (h₀₁ : s₀ ∆ s₁ ≠ ∅) (h₀₂ : s₀ ∆ s₂ ≠ ∅) (h₁₂ : s₁ ∆ s₂ ≠ ∅)
    (h₀₁₂ : (s₀ ∆ s₁) ∆ s₂ ≠ ∅) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
      (involutionCube ![realBlade p q s₀, realBlade p q s₁, realBlade p q s₂]
        ![true, true, true]) = (2 : ℝ)⁻¹ ^ 3 := by
  rw [involutionCube_three_eq]
  exact scalarTrace_involutionFactor_mul3_real h₀ h₁ h₂ h₀₁ h₀₂ h₁₂ h₀₁₂

private lemma int_weight_cast (p q : ℕ) (i : Fin (p + q)) :
    ((if (i : ℕ) < p then (1 : ℤ) else -1 : ℤ) : ℝ) = TauCeti.realCliffordWeight p q i := by
  by_cases hi : (i : ℕ) < p
  · simp [hi]
  · simp [hi, TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma real_sq_of_int {p q d : ℕ} {σ : Fin (p + q) → Fin d → Fin d}
    {cInt : Fin (p + q) → Fin d → ℤ} (c : Fin (p + q) → Fin d → ℝ)
    (h : ∀ i r, cInt i r * cInt i (σ i r) = if (i : ℕ) < p then 1 else -1)
    (hcast : ∀ i r, c i r = (cInt i r : ℝ))
    (i : Fin (p + q)) (r : Fin d) :
    c i r * c i (σ i r) = algebraMap ℝ ℝ (TauCeti.realCliffordWeight p q i) := by
  rw [hcast, hcast]
  have hc := congrArg (Int.cast : ℤ → ℝ) (h i r)
  rw [Int.cast_mul] at hc
  exact hc.trans (int_weight_cast p q i)

private lemma real_anti_of_int {p q d : ℕ} {σ : Fin (p + q) → Fin d → Fin d}
    {cInt : Fin (p + q) → Fin d → ℤ} (c : Fin (p + q) → Fin d → ℝ)
    (h : ∀ i j, i ≠ j → ∀ r, cInt i r * cInt j (σ i r) + cInt j r * cInt i (σ j r) = 0)
    (hcast : ∀ i r, c i r = (cInt i r : ℝ))
    (i j : Fin (p + q)) (hij : i ≠ j) (r : Fin d) :
    c i r * c j (σ i r) + c j r * c i (σ j r) = 0 := by
  rw [hcast, hcast, hcast, hcast]
  have hc := congrArg (Int.cast : ℤ → ℝ) (h i j hij r)
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_zero] at hc
  exact hc

private lemma real_adj_of_int {p q d : ℕ} {σ : Fin (p + q) → Fin d → Fin d}
    {cInt : Fin (p + q) → Fin d → ℤ} (c : Fin (p + q) → Fin d → ℝ)
    (h : ∀ i r, cInt i (σ i r) = (if (i : ℕ) < p then 1 else -1) * cInt i r)
    (hcast : ∀ i r, c i r = (cInt i r : ℝ))
    (i : Fin (p + q)) (r : Fin d) :
    star (c i (σ i r)) = TauCeti.realCliffordWeight p q i • c i r := by
  rw [hcast, hcast]
  have hc := congrArg (Int.cast : ℤ → ℝ) (h i r)
  rw [Int.cast_mul, int_weight_cast] at hc
  rw [star_trivial, hc, smul_eq_mul]

private lemma one_add_monoMat_diag {d : ℕ} {σ : Fin d → Fin d} {c : Fin d → ℝ}
    (hσ : ∀ r, σ r = r) :
    (1 : Matrix (Fin d) (Fin d) ℝ) + monoMat σ c = monoMat id (fun r ↦ 1 + c r) := by
  ext r s
  simp only [Matrix.add_apply, Matrix.one_apply, monoMat_apply, hσ r, id_eq]
  by_cases h : r = s
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma monoMat_diag_half_mul3 {d : ℕ} [NeZero d]
    {σ₀ σ₁ σ₂ : Fin d → Fin d} {c₀ c₁ c₂ : Fin d → ℝ}
    (hσ₀ : ∀ r, σ₀ r = r) (hσ₁ : ∀ r, σ₁ r = r) (hσ₂ : ∀ r, σ₂ r = r)
    (h0 : ((2⁻¹ : ℝ) * 2⁻¹ * 2⁻¹) * ((1 + c₀ 0) * (1 + c₁ 0) * (1 + c₂ 0)) = 1)
    (hne : ∀ r : Fin d, r ≠ 0 → (1 + c₀ r) * (1 + c₁ r) * (1 + c₂ r) = 0) :
    ((2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) + monoMat σ₀ c₀)) *
        ((2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) + monoMat σ₁ c₁)) *
        ((2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) + monoMat σ₂ c₂)) = matE 0 0 := by
  rw [one_add_monoMat_diag hσ₀, one_add_monoMat_diag hσ₁, one_add_monoMat_diag hσ₂]
  simp only [smul_mul_smul_comm, monoMat_mul_monoMat]
  ext r s
  simp only [Matrix.smul_apply, monoMat_apply, Function.comp_apply, id_eq, smul_eq_mul,
    matE_apply]
  by_cases hr0 : r = 0
  · by_cases hrs : s = r
    · simp [hr0, hrs, h0]
    · have hs0 : s ≠ 0 := fun h ↦ hrs (h.trans hr0.symm)
      simp [hr0, hs0, Ne.symm hs0]
  · by_cases hrs : s = r
    · simp [hrs, hne r hr0, Ne.symm hr0]
    · simp [hrs, Ne.symm hr0]

private lemma colMat_ext {d : ℕ} {K : Type*} [Zero K] {j : Fin d} {u v : Fin d → K}
    (h : ∀ r : Fin d, u r = v r) :
    colMat j u = colMat j v :=
  congrArg (colMat j) (funext h)

private def singleInt {d : ℕ} (j r : Fin d) : ℤ := if r = j then 1 else 0

private lemma pi_single_eq_int {d : ℕ} (j r : Fin d) :
    (Pi.single j (1 : ℝ) : Fin d → ℝ) r = (singleInt j r : ℝ) := by
  by_cases hr : r = j <;> simp [singleInt, hr]

private lemma monoLift_gen_P₁_col {p q d : ℕ} [NeZero d]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    {σ : Fin (p + q) → Fin d → Fin d} {cInt : Fin (p + q) → Fin d → ℤ}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) fun r ↦ (cInt k r : ℝ))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {k : Fin (p + q)} {i : Fin d}
    (hint : ∀ r : Fin d, cInt k r * singleInt 0 (σ k r) = singleInt i r) :
    ρ (realGen p q k * P₁) = colMat 0 (Pi.single i 1) := by
  rw [map_mul, hgen, hP₁, matE_eq_colMat, monoMat_mul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [pi_single_eq_int 0, pi_single_eq_int i]
  have hc := congrArg (Int.cast : ℤ → ℝ) (hint r)
  simpa [Int.cast_mul] using hc

private lemma monoLift_pair_P₁_col {p q d : ℕ} [NeZero d]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    {σ : Fin (p + q) → Fin d → Fin d} {cInt : Fin (p + q) → Fin d → ℤ}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) fun r ↦ (cInt k r : ℝ))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b : Fin (p + q)} (hab : a < b) {i : Fin d}
    (hint : ∀ r : Fin d,
      cInt a r * (cInt b (σ a r) * singleInt 0 (σ b (σ a r))) = singleInt i r) :
    ρ (realBlade p q {a, b} * P₁) = colMat 0 (Pi.single i 1) := by
  rw [realBlade_pair hab, map_mul, map_mul, hgen, hgen, hP₁, matE_eq_colMat, mul_assoc,
    monoMat_mul_colMat, monoMat_mul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [pi_single_eq_int 0, pi_single_eq_int i]
  have hc := congrArg (Int.cast : ℤ → ℝ) (hint r)
  simpa [Int.cast_mul] using hc

private lemma sum_colMat_single_real {d : ℕ} (j : Fin d) (s : Fin d → ℝ) :
    ∑ i : Fin d, s i • colMat j (Pi.single i (1 : ℝ)) = colMat j s := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, colMat_apply, smul_eq_mul]
  by_cases hc : c = j
  · subst hc; simp [Pi.single_apply]
  · simp [hc]

private lemma linearIndependent_and_span_real8 {p q : ℕ} (hpq : p + q = 6)
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ) {S : Fin 8 → RealCl p q}
    {P₁ : RealCl p q} (hP₁ : IsIdempotentElem P₁)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₁ = (2 : ℝ)⁻¹ ^ 3)
    (hmem : ∀ i : Fin 8, S i ∈ (Ideal.span {P₁} : Ideal (RealCl p q)))
    (hcol : ∀ i : Fin 8, ρ (S i) = colMat 0 (Pi.single i 1)) :
    LinearIndependent ℝ S ∧
      Submodule.span ℝ (Set.range S) =
        (Ideal.span {P₁} : Ideal (RealCl p q)).restrictScalars ℝ ∧
      (Ideal.span (Set.range S) : Ideal (RealCl p q)) = Ideal.span {P₁} := by
  have hli : LinearIndependent ℝ S := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hsum : ρ (∑ i : Fin 8, g i • S i) = colMat 0 g := by
      rw [map_sum]
      simp_rw [map_smul, hcol]
      exact sum_colMat_single_real 0 g
    rw [hg, map_zero, ← colMat_zero 0] at hsum
    exact fun i ↦ congrFun (colMat_injective 0 hsum.symm) i
  have hdim : Module.finrank ℝ (Ideal.span {P₁} : Ideal (RealCl p q)) = 8 := by
    rw [finrank_span_realCl_of_scalarTrace (by omega : 3 ≤ p + q) hP₁ htr, hpq]
    norm_num
  have hsp := ideal_span_eq_of_linearIndependent P₁ S hmem hli hdim
  refine ⟨hli, hsp, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
  · rintro _ ⟨i, rfl⟩; exact hmem i
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hp : P₁ ∈ Submodule.span ℝ (Set.range S) := by
      rw [hsp, Submodule.restrictScalars_mem]
      exact Ideal.subset_span rfl
    have hsub : Submodule.span ℝ (Set.range S) ≤
        (Ideal.span (Set.range S) : Ideal (RealCl p q)).restrictScalars ℝ :=
      Submodule.span_le.mpr fun _ hy ↦ Ideal.subset_span hy
    exact hsub hp

/-! ### $Cl_{0,6}[\mathbb{R}(8)]$ (Table IX Part B) -/

/-- Row 1 idempotent cube $\{P_1, \dots, P_8\}$ of $Cl_{0,6}$ generated by
$(\mathbf{e}_{123}, \mathbf{e}_{145}, \mathbf{e}_{246})$. -/
noncomputable def cl06P (ε : Fin 3 → Bool) : RealCl 0 6 :=
  involutionCube
    ![realBlade 0 6 {0, 1, 2}, realBlade 0 6 {0, 3, 4}, realBlade 0 6 {1, 3, 5}] ε

theorem cl06P_def (ε : Fin 3 → Bool) :
    cl06P ε =
      involutionCube
        ![realBlade 0 6 {0, 1, 2}, realBlade 0 6 {0, 3, 4}, realBlade 0 6 {1, 3, 5}] ε := by
  rfl

/-- `cl06P` forms a complete family of 8 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl06P : CompleteOrthogonalIdempotents cl06P := by
  rw [show cl06P =
      involutionCube ![realBlade 0 6 {0, 1, 2}, realBlade 0 6 {0, 3, 4}, realBlade 0 6 {1, 3, 5}]
      from funext cl06P_def]
  exact completeOrthogonalIdempotents_three
    (realBlade_sq_one_of_sign6 (p := 0) (q := 6) (s := {0, 1, 2}) (by decide))
    (realBlade_sq_one_of_sign6 (p := 0) (q := 6) (s := {0, 3, 4}) (by decide))
    (realBlade_sq_one_of_sign6 (p := 0) (q := 6) (s := {1, 3, 5}) (by decide))
    (commute_realBlade_of_sign6 (p := 0) (q := 6) (s := {0, 1, 2}) (t := {0, 3, 4}) (by decide))
    (commute_realBlade_of_sign6 (p := 0) (q := 6) (s := {0, 1, 2}) (t := {1, 3, 5}) (by decide))
    (commute_realBlade_of_sign6 (p := 0) (q := 6) (s := {0, 3, 4}) (t := {1, 3, 5}) (by decide))

/-- Primitive idempotent
$P_1 = \frac{1}{8}(1 + \mathbf{e}_{123})(1 + \mathbf{e}_{145})(1 + \mathbf{e}_{246})$ of
$Cl_{0,6}$. -/
noncomputable def cl06P₁ : RealCl 0 6 := cl06P ![true, true, true]

theorem cl06P₁_def : cl06P₁ = cl06P ![true, true, true] := by rfl

theorem isIdempotentElem_cl06P₁ : IsIdempotentElem cl06P₁ :=
  completeOrthogonalIdempotents_cl06P.idem _

private def cl06Sigma : Fin 6 → Fin 8 → Fin 8 :=
  ![![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1]]

private def cl06CoeffInt : Fin 6 → Fin 8 → ℤ :=
  ![![-1, 1, 1, -1, 1, -1, -1, 1],
    ![-1, -1, 1, 1, 1, 1, -1, -1],
    ![-1, 1, -1, 1, 1, -1, 1, -1],
    ![-1, -1, -1, -1, 1, 1, 1, 1],
    ![-1, 1, -1, 1, -1, 1, -1, 1],
    ![-1, 1, 1, -1, -1, 1, 1, -1]]

private def cl06Coeff (i : Fin 6) (r : Fin 8) : ℝ := (cl06CoeffInt i r : ℝ)

/-- Row 4 real $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of $Cl_{0,6}$. -/
def cl06GenMat : Fin 6 → Matrix (Fin 8) (Fin 8) ℝ :=
  fun i ↦ monoMat (cl06Sigma i) (cl06Coeff i)

theorem cl06GenMat_def :
    cl06GenMat =
      ![monoMat ![1, 0, 3, 2, 5, 4, 7, 6] ![-1, 1, 1, -1, 1, -1, -1, 1],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5] ![-1, -1, 1, 1, 1, 1, -1, -1],
        monoMat ![3, 2, 1, 0, 7, 6, 5, 4] ![-1, 1, -1, 1, 1, -1, 1, -1],
        monoMat ![4, 5, 6, 7, 0, 1, 2, 3] ![-1, -1, -1, -1, 1, 1, 1, 1],
        monoMat ![5, 4, 7, 6, 1, 0, 3, 2] ![-1, 1, -1, 1, -1, 1, -1, 1],
        monoMat ![6, 7, 4, 5, 2, 3, 0, 1] ![-1, 1, 1, -1, -1, 1, 1, -1]] := by
  funext i; fin_cases i <;>
    (dsimp [cl06GenMat]; congr 1; funext r; fin_cases r <;> simp [cl06Coeff, cl06CoeffInt])

private lemma cl06_hinv : ∀ i r, cl06Sigma i (cl06Sigma i r) = r := by decide

private lemma cl06_hsq_int :
    ∀ i r, cl06CoeffInt i r * cl06CoeffInt i (cl06Sigma i r) =
      if (i : ℕ) < 0 then 1 else -1 := by decide

private lemma cl06_hsq :
    ∀ i r, cl06Coeff i r * cl06Coeff i (cl06Sigma i r) =
      algebraMap ℝ ℝ (TauCeti.realCliffordWeight 0 6 i) :=
  real_sq_of_int (p := 0) (q := 6) cl06Coeff cl06_hsq_int (fun _ _ ↦ rfl)

private lemma cl06_hcomm :
    ∀ i j, i ≠ j → ∀ r, cl06Sigma j (cl06Sigma i r) = cl06Sigma i (cl06Sigma j r) := by
  decide

private lemma cl06_hanti_int :
    ∀ i j, i ≠ j → ∀ r,
      cl06CoeffInt i r * cl06CoeffInt j (cl06Sigma i r) +
        cl06CoeffInt j r * cl06CoeffInt i (cl06Sigma j r) = 0 := by
  decide

private lemma cl06_hanti :
    ∀ i j, i ≠ j → ∀ r,
      cl06Coeff i r * cl06Coeff j (cl06Sigma i r) +
        cl06Coeff j r * cl06Coeff i (cl06Sigma j r) = 0 :=
  real_anti_of_int (p := 0) (q := 6) cl06Coeff cl06_hanti_int (fun _ _ ↦ rfl)

private lemma cl06_hadj_int :
    ∀ i r, cl06CoeffInt i (cl06Sigma i r) =
      (if (i : ℕ) < 0 then 1 else -1) * cl06CoeffInt i r := by decide

private lemma cl06_hadj :
    ∀ i r, star (cl06Coeff i (cl06Sigma i r)) =
      TauCeti.realCliffordWeight 0 6 i • cl06Coeff i r :=
  real_adj_of_int (p := 0) (q := 6) cl06Coeff cl06_hadj_int (fun _ _ ↦ rfl)

private noncomputable def cl06Lift : RealCl 0 6 →ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  monoGenLiftReal cl06Sigma cl06Coeff cl06_hinv cl06_hsq cl06_hcomm cl06_hanti

private lemma cl06Lift_gen (i : Fin 6) : cl06Lift (realGen 0 6 i) = cl06GenMat i :=
  monoGenLiftReal_gen (p := 0) (q := 6)
    cl06Sigma cl06Coeff cl06_hinv cl06_hsq cl06_hcomm cl06_hanti i

private lemma cl06Lift_cl06P₁ : cl06Lift cl06P₁ = matE 0 0 := by
  rw [cl06P₁_def, cl06P_def, involutionCube_three_eq, involutionFactor_true,
    involutionFactor_true, involutionFactor_true,
    realBlade_triple (by decide : (0 : Fin 6) < 1) (by decide : (1 : Fin 6) < 2),
    realBlade_triple (by decide : (0 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4),
    realBlade_triple (by decide : (1 : Fin 6) < 3) (by decide : (3 : Fin 6) < 5)]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  simp only [map_mul, map_smul, map_add, map_one, cl06Lift_gen]
  simp only [cl06GenMat, monoMat_mul_monoMat]
  refine monoMat_diag_half_mul3 (by decide) (by decide) (by decide) ?_ fun r hr ↦ ?_
  · norm_num [cl06Sigma, cl06Coeff, cl06CoeffInt]
  · fin_cases r <;> first
      | exact absurd rfl hr
      | norm_num [cl06Sigma, cl06Coeff, cl06CoeffInt]

/-- Row 3 / Row 5 real 8-element basis of the minimal left ideal $Cl_{0,6} P_1$. -/
noncomputable def cl06IdealBasis : Fin 8 → RealCl 0 6 :=
  ![cl06P₁, realGen 0 6 0 * cl06P₁, realGen 0 6 1 * cl06P₁, realGen 0 6 2 * cl06P₁,
    realGen 0 6 3 * cl06P₁, realGen 0 6 4 * cl06P₁, realGen 0 6 5 * cl06P₁,
    realBlade 0 6 {0, 5} * cl06P₁]

theorem cl06IdealBasis_def :
    cl06IdealBasis =
      ![cl06P₁, realGen 0 6 0 * cl06P₁, realGen 0 6 1 * cl06P₁,
        realGen 0 6 2 * cl06P₁, realGen 0 6 3 * cl06P₁,
        realGen 0 6 4 * cl06P₁, realGen 0 6 5 * cl06P₁,
        realBlade 0 6 {0, 5} * cl06P₁] := by
  rfl

private lemma cl06Lift_idealBasis (i : Fin 8) :
    cl06Lift (cl06IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg :
      ∀ k, cl06Lift (realGen 0 6 k) = monoMat (cl06Sigma k) fun r ↦ (cl06CoeffInt k r : ℝ) :=
    cl06Lift_gen
  fin_cases i <;> dsimp [cl06IdealBasis]
  · exact cl06Lift_cl06P₁.trans (matE_eq_colMat 0 0)
  · exact monoLift_gen_P₁_col cl06Lift hg cl06Lift_cl06P₁ (by decide)
  · exact monoLift_gen_P₁_col cl06Lift hg cl06Lift_cl06P₁ (by decide)
  · exact monoLift_gen_P₁_col cl06Lift hg cl06Lift_cl06P₁ (by decide)
  · exact monoLift_gen_P₁_col cl06Lift hg cl06Lift_cl06P₁ (by decide)
  · exact monoLift_gen_P₁_col cl06Lift hg cl06Lift_cl06P₁ (by decide)
  · exact monoLift_gen_P₁_col cl06Lift hg cl06Lift_cl06P₁ (by decide)
  · exact monoLift_pair_P₁_col cl06Lift hg cl06Lift_cl06P₁ (by decide) (by decide)

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{0,6} \simeq_{\mathbb{R}} M_8(\mathbb{R})$. -/
noncomputable def cl06AlgEquiv : RealCl 0 6 ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  monoGenEquivReal (p := 0) (q := 6) (d := 8) (D := ℝ) 0 cl06Sigma cl06Coeff cl06_hinv
    cl06_hsq cl06_hcomm cl06_hanti cl06_hadj (by rw [Module.finrank_self]; norm_num)
    (colSpan_of_basis_real 0 cl06Lift cl06IdealBasis cl06Lift_idealBasis)

private lemma cl06AlgEquiv_apply_eq (x : RealCl 0 6) : cl06AlgEquiv x = cl06Lift x :=
  monoGenEquivReal_apply (p := 0) (q := 6) (d := 8) (D := ℝ) 0 cl06Sigma cl06Coeff cl06_hinv
    cl06_hsq cl06_hcomm cl06_hanti cl06_hadj _ _ x

@[simp]
theorem cl06AlgEquiv_cl06P₁ : cl06AlgEquiv cl06P₁ = matE 0 0 := by
  rw [cl06AlgEquiv_apply_eq, cl06Lift_cl06P₁]

/-- Row 4 real $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of $Cl_{0,6}$. -/
theorem cl06AlgEquiv_gen :
    (∀ i : Fin 6, cl06AlgEquiv (realGen 0 6 i) = cl06GenMat i) ∧
      cl06AlgEquiv (realGen 0 6 0) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 0 + matE 2 3 - matE 3 2 +
          matE 4 5 - matE 5 4 - matE 6 7 + matE 7 6 ∧
      cl06AlgEquiv (realGen 0 6 1) =
        -(matE 0 2 : Matrix (Fin 8) (Fin 8) ℝ) - matE 1 3 + matE 2 0 + matE 3 1 +
          matE 4 6 + matE 5 7 - matE 6 4 - matE 7 5 ∧
      cl06AlgEquiv (realGen 0 6 2) =
        -(matE 0 3 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 2 - matE 2 1 + matE 3 0 +
          matE 4 7 - matE 5 6 + matE 6 5 - matE 7 4 ∧
      cl06AlgEquiv (realGen 0 6 3) =
        -(matE 0 4 : Matrix (Fin 8) (Fin 8) ℝ) - matE 1 5 - matE 2 6 - matE 3 7 +
          matE 4 0 + matE 5 1 + matE 6 2 + matE 7 3 ∧
      cl06AlgEquiv (realGen 0 6 4) =
        -(matE 0 5 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 4 - matE 2 7 + matE 3 6 -
          matE 4 1 + matE 5 0 - matE 6 3 + matE 7 2 ∧
      cl06AlgEquiv (realGen 0 6 5) =
        -(matE 0 6 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 7 + matE 2 4 - matE 3 5 -
          matE 4 2 + matE 5 3 + matE 6 0 - matE 7 1 := by
  refine ⟨fun i ↦ by rw [cl06AlgEquiv_apply_eq, cl06Lift_gen], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [cl06AlgEquiv_apply_eq, cl06Lift_gen, cl06GenMat, monoMat_eq_sum_matE, Fin.sum_univ_eight]
    simp only [cl06Sigma, cl06Coeff, cl06CoeffInt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_one, Int.cast_neg, one_smul, neg_one_smul]
  all_goals abel

/-- `cl06P₁` is a primitive idempotent in $Cl_{0,6}$. -/
theorem isPrimitiveIdempotent_cl06P₁ : TauCeti.IsPrimitiveIdempotent cl06P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl06AlgEquiv cl06AlgEquiv_cl06P₁

/-- Row 2 ring isomorphism $P_1 Cl_{0,6} P_1 \simeq \mathbb{R}$. -/
noncomputable def cl06CornerRingEquiv : isIdempotentElem_cl06P₁.Corner ≃+* ℝ :=
  cornerRingEquivOfMapMatE 0 cl06AlgEquiv.toRingEquiv isIdempotentElem_cl06P₁
    cl06AlgEquiv_cl06P₁

@[simp]
theorem cl06CornerRingEquiv_apply (x : isIdempotentElem_cl06P₁.Corner) :
    cl06CornerRingEquiv x = cl06AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl06AlgEquiv.toRingEquiv isIdempotentElem_cl06P₁
    cl06AlgEquiv_cl06P₁ x

/-- Row 2 two-sided corner basis $\{P_1 1 P_1\} = \{P_1\}$ mapping to $\{E_{11}\}$. -/
theorem cl06_corner_basis :
    cl06P₁ * 1 * cl06P₁ = cl06P₁ ∧
      cl06AlgEquiv (cl06P₁ * 1 * cl06P₁) = (matE 0 0 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have h1 : cl06P₁ * 1 * cl06P₁ = cl06P₁ := by rw [mul_one, isIdempotentElem_cl06P₁.eq]
  exact ⟨h1, by rw [h1, cl06AlgEquiv_cl06P₁]⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $Cl_{0,6} P_1$. -/
noncomputable def cl06Spinor (s : Fin 8 → ℝ) : RealCl 0 6 :=
  (s 0 • 1 + s 1 • realGen 0 6 0 + s 2 • realGen 0 6 1 + s 3 • realGen 0 6 2 +
      s 4 • realGen 0 6 3 + s 5 • realGen 0 6 4 + s 6 • realGen 0 6 5 +
      s 7 • realBlade 0 6 {0, 5}) * cl06P₁

theorem cl06Spinor_def (s : Fin 8 → ℝ) :
    cl06Spinor s =
      (s 0 • 1 + s 1 • realGen 0 6 0 + s 2 • realGen 0 6 1 + s 3 • realGen 0 6 2 +
          s 4 • realGen 0 6 3 + s 5 • realGen 0 6 4 + s 6 • realGen 0 6 5 +
          s 7 • realBlade 0 6 {0, 5}) * cl06P₁ := by
  rfl

private lemma cl06Spinor_eq_sum (s : Fin 8 → ℝ) :
    cl06Spinor s = ∑ i : Fin 8, s i • cl06IdealBasis i := by
  rw [cl06Spinor_def, Fin.sum_univ_eight]
  simp only [cl06IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_mul, smul_mul_assoc, one_mul, add_assoc]

/-- Row 6 real $8 \times 8$ column-matrix representation $\hat{\Psi}$ of `cl06Spinor s`. -/
theorem cl06AlgEquiv_spinor (s : Fin 8 → ℝ) :
    cl06AlgEquiv (cl06Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℝ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 + s 4 • matE 4 0 + s 5 • matE 5 0 + s 6 • matE 6 0 +
          s 7 • matE 7 0 ∧
      cl06AlgEquiv (cl06Spinor s) = colMat 0 s := by
  have hcol : cl06AlgEquiv (cl06Spinor s) = colMat 0 s := by
    rw [cl06Spinor_eq_sum, map_sum]
    simp_rw [map_smul, cl06AlgEquiv_apply_eq, cl06Lift_idealBasis]
    exact sum_colMat_single_real 0 s
  refine ⟨?_, hcol⟩
  rw [hcol, colMat_eq_sum_matE, Fin.sum_univ_eight, add_assoc, add_assoc, add_assoc, add_assoc,
    add_assoc, add_assoc]

private lemma cl06_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 6) cl06P₁ = (2 : ℝ)⁻¹ ^ 3 := by
  rw [cl06P₁_def, cl06P_def]
  exact scalarTrace_involutionCube_three_ttt (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Row 3: `cl06IdealBasis` is an $\mathbb{R}$-basis of the minimal left ideal $Cl_{0,6} P_1$. -/
theorem cl06_ideal_span :
    LinearIndependent ℝ cl06IdealBasis ∧
      Submodule.span ℝ (Set.range cl06IdealBasis) =
        (Ideal.span {cl06P₁} : Ideal (RealCl 0 6)).restrictScalars ℝ ∧
      (Ideal.span (Set.range cl06IdealBasis) : Ideal (RealCl 0 6)) = Ideal.span {cl06P₁} := by
  have hmem : ∀ i : Fin 8, cl06IdealBasis i ∈ (Ideal.span {cl06P₁} : Ideal (RealCl 0 6)) :=
    fun i ↦ by
      fin_cases i <;> dsimp [cl06IdealBasis]
      · exact Ideal.subset_span rfl
      all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  exact linearIndependent_and_span_real8 (by norm_num) cl06AlgEquiv isIdempotentElem_cl06P₁
    cl06_scalarTrace_P₁ hmem fun i ↦ by rw [cl06AlgEquiv_apply_eq, cl06Lift_idealBasis]

/-- Row 7 squared spinor norm in $Cl_{0,6}$:
$\langle \cliffordconjugate{\Psi} \Psi \rangle_0 = \frac{1}{8}\sum_{i=1}^8 s_i^2$. -/
theorem cl06Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 0 6 (cl06Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 6)
          (star (cl06Spinor s) * cl06Spinor s) ∧
      realSpinorNormSq 0 6 (cl06Spinor s) = (8⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_star (p := 0) (q := 6) (by decide) (cl06Spinor s)
    rw [posIndexFinset_zero, realBlade_empty, show 0 * (0 - 1) / 2 = 0 by norm_num,
      pow_zero, one_smul, one_mul, mul_one] at hdag
    rw [realSpinorNormSq_def, hdag]
  · have hadj : ∀ i : Fin 6,
        (cl06AlgEquiv.toAlgHom (realGen 0 6 i))ᴴ =
          TauCeti.realCliffordWeight 0 6 i • cl06AlgEquiv.toAlgHom (realGen 0 6 i) := fun i ↦ by
      change (cl06AlgEquiv (realGen 0 6 i))ᴴ =
        TauCeti.realCliffordWeight 0 6 i • cl06AlgEquiv (realGen 0 6 i)
      rw [cl06AlgEquiv_apply_eq, cl06Lift_gen, cl06GenMat]
      exact monoMat_conjTranspose_eq (cl06_hinv i) (cl06_hadj i)
    have hv : ∑ r : Fin 8, star (s r) * s r = algebraMap ℝ ℝ (∑ i : Fin 8, s i ^ 2) := by
      simp [pow_two]
    have hn := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl06AlgEquiv.toAlgHom
      cl06AlgEquiv.injective hadj cl06AlgEquiv_cl06P₁ cl06_scalarTrace_P₁
      (cl06AlgEquiv_spinor s).2 hv).1
    rw [hn, show (2 : ℝ)⁻¹ ^ 3 = 8⁻¹ by norm_num]

end Papers.arxiv_2412_14677
