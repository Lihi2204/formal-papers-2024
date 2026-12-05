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
# Real Spinor Data Table for Vector Space Dimension $n = 6$, Part B ($Cl_{4,2}, Cl_{3,3}$)

This module formalizes every row (Items 1–7) of the real $8 \times 8$ spinor data tables in
dimension $n = 6$ of Table VIII (`spinorTables.tex`, lines 1078–1196) in
A. Acus and A. Dargys, `arXiv:2412.14677v1`, covering:

* $Cl_{4,2}[\mathbb{R}(8)]$,
* $Cl_{3,3}[\mathbb{R}(8)]$,

all under standard Lean axioms.

## Main declarations

* $Cl_{4,2}[\mathbb{R}(8)]$: `cl42P`, `completeOrthogonalIdempotents_cl42P`, `cl42P₁`,
  `isIdempotentElem_cl42P₁`, `isPrimitiveIdempotent_cl42P₁`, `cl42CornerRingEquiv`,
  `cl42_corner_basis`, `cl42IdealBasis`, `cl42_ideal_span`, `cl42GenMat`, `cl42AlgEquiv`,
  `cl42AlgEquiv_gen`, `cl42Spinor`, `cl42AlgEquiv_spinor`, `cl42Spinor_normSq`.
* $Cl_{3,3}[\mathbb{R}(8)]$: `cl33P`, `completeOrthogonalIdempotents_cl33P`, `cl33P₁`,
  `isIdempotentElem_cl33P₁`, `isPrimitiveIdempotent_cl33P₁`, `cl33CornerRingEquiv`,
  `cl33_corner_basis`, `cl33IdealBasis`, `cl33_ideal_span`, `cl33GenMat`, `cl33AlgEquiv`,
  `cl33AlgEquiv_gen`, `cl33Spinor`, `cl33AlgEquiv_spinor`, `cl33Spinor_normSq`.

## Source correspondence

* `spinorTables.tex` lines 1078–1134 (`Table VIII`): $Cl_{4,2}[\mathbb{R}(8)]$.
* `spinorTables.tex` lines 1139–1195 (`Table VIII`): $Cl_{3,3}[\mathbb{R}(8)]$.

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

private lemma monoLift_triple_P₁_col {p q d : ℕ} [NeZero d]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    {σ : Fin (p + q) → Fin d → Fin d} {cInt : Fin (p + q) → Fin d → ℤ}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) fun r ↦ (cInt k r : ℝ))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b m : Fin (p + q)}
    (hab : a < b) (hbm : b < m) {i : Fin d}
    (hint : ∀ r : Fin d,
      cInt a r * (cInt b (σ a r) * (cInt m (σ b (σ a r)) * singleInt 0 (σ m (σ b (σ a r))))) =
        singleInt i r) :
    ρ (realBlade p q {a, b, m} * P₁) = colMat 0 (Pi.single i 1) := by
  rw [realBlade_triple hab hbm, map_mul, map_mul, map_mul, hgen, hgen, hgen, hP₁,
    matE_eq_colMat, mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat,
    monoMat_mul_colMat]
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

/-! ### $Cl_{4,2}[\mathbb{R}(8)]$ (Table VIII Part C) -/

/-- Row 1 idempotent cube $\{P_1, \dots, P_8\}$ of $Cl_{4,2}$ generated by
$(\mathbf{e}_1, \mathbf{e}_{25}, \mathbf{e}_{36})$. -/
noncomputable def cl42P (ε : Fin 3 → Bool) : RealCl 4 2 :=
  involutionCube ![realGen 4 2 0, realBlade 4 2 {1, 4}, realBlade 4 2 {2, 5}] ε

theorem cl42P_def (ε : Fin 3 → Bool) :
    cl42P ε =
      involutionCube ![realGen 4 2 0, realBlade 4 2 {1, 4}, realBlade 4 2 {2, 5}] ε := by
  rfl

/-- `cl42P` forms a complete family of 8 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl42P : CompleteOrthogonalIdempotents cl42P := by
  have hcl : cl42P =
      involutionCube ![realBlade 4 2 {0}, realBlade 4 2 {1, 4}, realBlade 4 2 {2, 5}] := by
    funext ε; rw [cl42P_def, realBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_three
    (realBlade_sq_one_of_sign6 (p := 4) (q := 2) (s := {0}) (by decide))
    (realBlade_sq_one_of_sign6 (p := 4) (q := 2) (s := {1, 4}) (by decide))
    (realBlade_sq_one_of_sign6 (p := 4) (q := 2) (s := {2, 5}) (by decide))
    (commute_realBlade_of_sign6 (p := 4) (q := 2) (s := {0}) (t := {1, 4}) (by decide))
    (commute_realBlade_of_sign6 (p := 4) (q := 2) (s := {0}) (t := {2, 5}) (by decide))
    (commute_realBlade_of_sign6 (p := 4) (q := 2) (s := {1, 4}) (t := {2, 5}) (by decide))

/-- Primitive idempotent
$P_1 = \frac{1}{8}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{25})(1 + \mathbf{e}_{36})$ of $Cl_{4,2}$. -/
noncomputable def cl42P₁ : RealCl 4 2 := cl42P ![true, true, true]

theorem cl42P₁_def : cl42P₁ = cl42P ![true, true, true] := by rfl

theorem isIdempotentElem_cl42P₁ : IsIdempotentElem cl42P₁ :=
  completeOrthogonalIdempotents_cl42P.idem _

private def cl42Sigma : Fin 6 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5]]

private def cl42CoeffInt : Fin 6 → Fin 8 → ℤ :=
  ![![1, -1, -1, 1, -1, 1, 1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, -1, 1, -1, 1, -1],
    ![1, -1, -1, 1, 1, -1, -1, 1],
    ![-1, 1, -1, 1, -1, 1, -1, 1],
    ![-1, 1, 1, -1, -1, 1, 1, -1]]

private def cl42Coeff (i : Fin 6) (r : Fin 8) : ℝ := (cl42CoeffInt i r : ℝ)

/-- Row 4 real $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of $Cl_{4,2}$. -/
def cl42GenMat : Fin 6 → Matrix (Fin 8) (Fin 8) ℝ :=
  fun i ↦ monoMat (cl42Sigma i) (cl42Coeff i)

theorem cl42GenMat_def :
    cl42GenMat =
      ![monoMat ![0, 1, 2, 3, 4, 5, 6, 7] ![1, -1, -1, 1, -1, 1, 1, -1],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6] ![1, 1, 1, 1, 1, 1, 1, 1],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5] ![1, -1, 1, -1, 1, -1, 1, -1],
        monoMat ![4, 5, 6, 7, 0, 1, 2, 3] ![1, -1, -1, 1, 1, -1, -1, 1],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6] ![-1, 1, -1, 1, -1, 1, -1, 1],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5] ![-1, 1, 1, -1, -1, 1, 1, -1]] := by
  funext i; fin_cases i <;>
    (dsimp [cl42GenMat]; congr 1; funext r; fin_cases r <;> simp [cl42Coeff, cl42CoeffInt])

private lemma cl42_hinv : ∀ i r, cl42Sigma i (cl42Sigma i r) = r := by decide

private lemma cl42_hsq_int :
    ∀ i r, cl42CoeffInt i r * cl42CoeffInt i (cl42Sigma i r) =
      if (i : ℕ) < 4 then 1 else -1 := by decide

private lemma cl42_hsq :
    ∀ i r, cl42Coeff i r * cl42Coeff i (cl42Sigma i r) =
      algebraMap ℝ ℝ (TauCeti.realCliffordWeight 4 2 i) :=
  real_sq_of_int (p := 4) (q := 2) cl42Coeff cl42_hsq_int (fun _ _ ↦ rfl)

private lemma cl42_hcomm :
    ∀ i j, i ≠ j → ∀ r, cl42Sigma j (cl42Sigma i r) = cl42Sigma i (cl42Sigma j r) := by
  decide

private lemma cl42_hanti_int :
    ∀ i j, i ≠ j → ∀ r,
      cl42CoeffInt i r * cl42CoeffInt j (cl42Sigma i r) +
        cl42CoeffInt j r * cl42CoeffInt i (cl42Sigma j r) = 0 := by
  decide

private lemma cl42_hanti :
    ∀ i j, i ≠ j → ∀ r,
      cl42Coeff i r * cl42Coeff j (cl42Sigma i r) +
        cl42Coeff j r * cl42Coeff i (cl42Sigma j r) = 0 :=
  real_anti_of_int (p := 4) (q := 2) cl42Coeff cl42_hanti_int (fun _ _ ↦ rfl)

private lemma cl42_hadj_int :
    ∀ i r, cl42CoeffInt i (cl42Sigma i r) = (if (i : ℕ) < 4 then 1 else -1) * cl42CoeffInt i r :=
  by decide

private lemma cl42_hadj :
    ∀ i r, star (cl42Coeff i (cl42Sigma i r)) =
      TauCeti.realCliffordWeight 4 2 i • cl42Coeff i r :=
  real_adj_of_int (p := 4) (q := 2) cl42Coeff cl42_hadj_int (fun _ _ ↦ rfl)

private noncomputable def cl42Lift : RealCl 4 2 →ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  monoGenLiftReal cl42Sigma cl42Coeff cl42_hinv cl42_hsq cl42_hcomm cl42_hanti

private lemma cl42Lift_gen (i : Fin 6) : cl42Lift (realGen 4 2 i) = cl42GenMat i :=
  monoGenLiftReal_gen (p := 4) (q := 2)
    cl42Sigma cl42Coeff cl42_hinv cl42_hsq cl42_hcomm cl42_hanti i

private lemma cl42Lift_cl42P₁ : cl42Lift cl42P₁ = matE 0 0 := by
  rw [cl42P₁_def, cl42P_def, involutionCube_three_eq, involutionFactor_true,
    involutionFactor_true, involutionFactor_true,
    realBlade_pair (by decide : (1 : Fin 6) < 4),
    realBlade_pair (by decide : (2 : Fin 6) < 5)]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  rw [map_mul, map_mul, map_smul, map_smul, map_smul, map_add, map_add, map_add, map_one,
    map_mul, map_mul, cl42Lift_gen 0, cl42Lift_gen 1, cl42Lift_gen 4, cl42Lift_gen 2,
    cl42Lift_gen 5]
  simp only [cl42GenMat, monoMat_mul_monoMat]
  refine monoMat_diag_half_mul3 (by decide) (by decide) (by decide) ?_ fun r hr ↦ ?_
  · norm_num [cl42Sigma, cl42Coeff, cl42CoeffInt]
  · fin_cases r <;> first
      | exact absurd rfl hr
      | norm_num [cl42Sigma, cl42Coeff, cl42CoeffInt]

/-- Row 3 / Row 5 real 8-element basis of the minimal left ideal $Cl_{4,2} P_1$. -/
noncomputable def cl42IdealBasis : Fin 8 → RealCl 4 2 :=
  ![cl42P₁, realGen 4 2 1 * cl42P₁, realGen 4 2 2 * cl42P₁, realBlade 4 2 {1, 2} * cl42P₁,
    realGen 4 2 3 * cl42P₁, realBlade 4 2 {1, 3} * cl42P₁, realBlade 4 2 {2, 3} * cl42P₁,
    realBlade 4 2 {1, 2, 3} * cl42P₁]

theorem cl42IdealBasis_def :
    cl42IdealBasis =
      ![cl42P₁, realGen 4 2 1 * cl42P₁, realGen 4 2 2 * cl42P₁,
        realBlade 4 2 {1, 2} * cl42P₁, realGen 4 2 3 * cl42P₁,
        realBlade 4 2 {1, 3} * cl42P₁, realBlade 4 2 {2, 3} * cl42P₁,
        realBlade 4 2 {1, 2, 3} * cl42P₁] := by
  rfl

private lemma cl42Lift_idealBasis (i : Fin 8) :
    cl42Lift (cl42IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg :
      ∀ k, cl42Lift (realGen 4 2 k) = monoMat (cl42Sigma k) fun r ↦ (cl42CoeffInt k r : ℝ) :=
    cl42Lift_gen
  fin_cases i <;> dsimp [cl42IdealBasis]
  · exact cl42Lift_cl42P₁.trans (matE_eq_colMat 0 0)
  · exact monoLift_gen_P₁_col cl42Lift hg cl42Lift_cl42P₁ (by decide)
  · exact monoLift_gen_P₁_col cl42Lift hg cl42Lift_cl42P₁ (by decide)
  · exact monoLift_pair_P₁_col cl42Lift hg cl42Lift_cl42P₁ (by decide) (by decide)
  · exact monoLift_gen_P₁_col cl42Lift hg cl42Lift_cl42P₁ (by decide)
  · exact monoLift_pair_P₁_col cl42Lift hg cl42Lift_cl42P₁ (by decide) (by decide)
  · exact monoLift_pair_P₁_col cl42Lift hg cl42Lift_cl42P₁ (by decide) (by decide)
  · exact monoLift_triple_P₁_col cl42Lift hg cl42Lift_cl42P₁ (by decide) (by decide) (by decide)

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{4,2} \simeq_{\mathbb{R}} M_8(\mathbb{R})$. -/
noncomputable def cl42AlgEquiv : RealCl 4 2 ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  monoGenEquivReal (p := 4) (q := 2) (d := 8) (D := ℝ) 0 cl42Sigma cl42Coeff cl42_hinv
    cl42_hsq cl42_hcomm cl42_hanti cl42_hadj (by rw [Module.finrank_self]; norm_num)
    (colSpan_of_basis_real 0 cl42Lift cl42IdealBasis cl42Lift_idealBasis)

private lemma cl42AlgEquiv_apply_eq (x : RealCl 4 2) : cl42AlgEquiv x = cl42Lift x :=
  monoGenEquivReal_apply (p := 4) (q := 2) (d := 8) (D := ℝ) 0 cl42Sigma cl42Coeff cl42_hinv
    cl42_hsq cl42_hcomm cl42_hanti cl42_hadj _ _ x

@[simp]
theorem cl42AlgEquiv_cl42P₁ : cl42AlgEquiv cl42P₁ = matE 0 0 := by
  rw [cl42AlgEquiv_apply_eq, cl42Lift_cl42P₁]

/-- Row 4 real $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of $Cl_{4,2}$. -/
theorem cl42AlgEquiv_gen :
    (∀ i : Fin 6, cl42AlgEquiv (realGen 4 2 i) = cl42GenMat i) ∧
      cl42AlgEquiv (realGen 4 2 0) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℝ) - matE 1 1 - matE 2 2 + matE 3 3 -
          matE 4 4 + matE 5 5 + matE 6 6 - matE 7 7 ∧
      cl42AlgEquiv (realGen 4 2 1) =
        (matE 0 1 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 0 + matE 2 3 + matE 3 2 +
          matE 4 5 + matE 5 4 + matE 6 7 + matE 7 6 ∧
      cl42AlgEquiv (realGen 4 2 2) =
        (matE 0 2 : Matrix (Fin 8) (Fin 8) ℝ) - matE 1 3 + matE 2 0 - matE 3 1 +
          matE 4 6 - matE 5 7 + matE 6 4 - matE 7 5 ∧
      cl42AlgEquiv (realGen 4 2 3) =
        (matE 0 4 : Matrix (Fin 8) (Fin 8) ℝ) - matE 1 5 - matE 2 6 + matE 3 7 +
          matE 4 0 - matE 5 1 - matE 6 2 + matE 7 3 ∧
      cl42AlgEquiv (realGen 4 2 4) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 0 - matE 2 3 + matE 3 2 -
          matE 4 5 + matE 5 4 - matE 6 7 + matE 7 6 ∧
      cl42AlgEquiv (realGen 4 2 5) =
        -(matE 0 2 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 3 + matE 2 0 - matE 3 1 -
          matE 4 6 + matE 5 7 + matE 6 4 - matE 7 5 := by
  refine ⟨fun i ↦ by rw [cl42AlgEquiv_apply_eq, cl42Lift_gen], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [cl42AlgEquiv_apply_eq, cl42Lift_gen, cl42GenMat, monoMat_eq_sum_matE, Fin.sum_univ_eight]
    simp only [cl42Sigma, cl42Coeff, cl42CoeffInt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_one, Int.cast_neg, one_smul, neg_one_smul]
  all_goals abel

/-- `cl42P₁` is a primitive idempotent in $Cl_{4,2}$. -/
theorem isPrimitiveIdempotent_cl42P₁ : TauCeti.IsPrimitiveIdempotent cl42P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl42AlgEquiv cl42AlgEquiv_cl42P₁

/-- Row 2 ring isomorphism $P_1 Cl_{4,2} P_1 \simeq \mathbb{R}$. -/
noncomputable def cl42CornerRingEquiv : isIdempotentElem_cl42P₁.Corner ≃+* ℝ :=
  cornerRingEquivOfMapMatE 0 cl42AlgEquiv.toRingEquiv isIdempotentElem_cl42P₁
    cl42AlgEquiv_cl42P₁

@[simp]
theorem cl42CornerRingEquiv_apply (x : isIdempotentElem_cl42P₁.Corner) :
    cl42CornerRingEquiv x = cl42AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl42AlgEquiv.toRingEquiv isIdempotentElem_cl42P₁
    cl42AlgEquiv_cl42P₁ x

/-- Row 2 two-sided corner basis $\{P_1 1 P_1\} = \{P_1\}$ mapping to $\{E_{11}\}$. -/
theorem cl42_corner_basis :
    cl42P₁ * 1 * cl42P₁ = cl42P₁ ∧
      cl42AlgEquiv (cl42P₁ * 1 * cl42P₁) = (matE 0 0 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have h1 : cl42P₁ * 1 * cl42P₁ = cl42P₁ := by rw [mul_one, isIdempotentElem_cl42P₁.eq]
  exact ⟨h1, by rw [h1, cl42AlgEquiv_cl42P₁]⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $Cl_{4,2} P_1$. -/
noncomputable def cl42Spinor (s : Fin 8 → ℝ) : RealCl 4 2 :=
  (s 0 • 1 + s 1 • realGen 4 2 1 + s 2 • realGen 4 2 2 + s 3 • realBlade 4 2 {1, 2} +
      s 4 • realGen 4 2 3 + s 5 • realBlade 4 2 {1, 3} + s 6 • realBlade 4 2 {2, 3} +
      s 7 • realBlade 4 2 {1, 2, 3}) * cl42P₁

theorem cl42Spinor_def (s : Fin 8 → ℝ) :
    cl42Spinor s =
      (s 0 • 1 + s 1 • realGen 4 2 1 + s 2 • realGen 4 2 2 + s 3 • realBlade 4 2 {1, 2} +
          s 4 • realGen 4 2 3 + s 5 • realBlade 4 2 {1, 3} + s 6 • realBlade 4 2 {2, 3} +
          s 7 • realBlade 4 2 {1, 2, 3}) * cl42P₁ := by
  rfl

private lemma cl42Spinor_eq_sum (s : Fin 8 → ℝ) :
    cl42Spinor s = ∑ i : Fin 8, s i • cl42IdealBasis i := by
  rw [cl42Spinor_def, Fin.sum_univ_eight]
  simp only [cl42IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_mul, smul_mul_assoc, one_mul, add_assoc]

/-- Row 6 real $8 \times 8$ column-matrix representation $\hat{\Psi}$ of `cl42Spinor s`. -/
theorem cl42AlgEquiv_spinor (s : Fin 8 → ℝ) :
    cl42AlgEquiv (cl42Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℝ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 + s 4 • matE 4 0 + s 5 • matE 5 0 + s 6 • matE 6 0 +
          s 7 • matE 7 0 ∧
      cl42AlgEquiv (cl42Spinor s) = colMat 0 s := by
  have hcol : cl42AlgEquiv (cl42Spinor s) = colMat 0 s := by
    rw [cl42Spinor_eq_sum, map_sum]
    simp_rw [map_smul, cl42AlgEquiv_apply_eq, cl42Lift_idealBasis]
    exact sum_colMat_single_real 0 s
  refine ⟨?_, hcol⟩
  rw [hcol, colMat_eq_sum_matE, Fin.sum_univ_eight, add_assoc, add_assoc, add_assoc, add_assoc,
    add_assoc, add_assoc]

private lemma cl42_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 4 2) cl42P₁ = (2 : ℝ)⁻¹ ^ 3 := by
  rw [cl42P₁_def, cl42P_def, ← realBlade_singleton]
  exact scalarTrace_involutionCube_three_ttt (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Row 3: `cl42IdealBasis` is an $\mathbb{R}$-basis of the minimal left ideal $Cl_{4,2} P_1$. -/
theorem cl42_ideal_span :
    LinearIndependent ℝ cl42IdealBasis ∧
      Submodule.span ℝ (Set.range cl42IdealBasis) =
        (Ideal.span {cl42P₁} : Ideal (RealCl 4 2)).restrictScalars ℝ ∧
      (Ideal.span (Set.range cl42IdealBasis) : Ideal (RealCl 4 2)) = Ideal.span {cl42P₁} := by
  have hmem : ∀ i : Fin 8, cl42IdealBasis i ∈ (Ideal.span {cl42P₁} : Ideal (RealCl 4 2)) :=
    fun i ↦ by
      fin_cases i <;> dsimp [cl42IdealBasis]
      · exact Ideal.subset_span rfl
      all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  exact linearIndependent_and_span_real8 (by norm_num) cl42AlgEquiv isIdempotentElem_cl42P₁
    cl42_scalarTrace_P₁ hmem fun i ↦ by rw [cl42AlgEquiv_apply_eq, cl42Lift_idealBasis]

/-- Row 7 squared spinor norm in $Cl_{4,2}$:
$-\langle \mathbf{e}_{56} \widetilde{\Psi} \mathbf{e}_{56} \Psi \rangle_0 =
\frac{1}{8}\sum_{i=1}^8 s_i^2$. -/
theorem cl42Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 4 2 (cl42Spinor s) =
        -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 4 2)
          (realBlade 4 2 {4, 5} * CliffordAlgebra.reverse (cl42Spinor s) *
            realBlade 4 2 {4, 5} * cl42Spinor s) ∧
      realSpinorNormSq 4 2 (cl42Spinor s) = (8⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_negBlade_reverse (p := 4) (q := 2) (by decide) (cl42Spinor s)
    have h4 : (⟨4, by omega⟩ : Fin 6) = 4 := rfl
    have h5 : (⟨4 + 1, by omega⟩ : Fin 6) = 5 := rfl
    rw [negIndexFinset_two 4, h4, h5, show 2 * (2 + 1) / 2 = 3 by norm_num,
      show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_smul] at hdag
    rw [realSpinorNormSq_def, hdag, neg_mul, map_neg]
  · have hadj : ∀ i : Fin 6,
        (cl42AlgEquiv.toAlgHom (realGen 4 2 i))ᴴ =
          TauCeti.realCliffordWeight 4 2 i • cl42AlgEquiv.toAlgHom (realGen 4 2 i) := fun i ↦ by
      change (cl42AlgEquiv (realGen 4 2 i))ᴴ =
        TauCeti.realCliffordWeight 4 2 i • cl42AlgEquiv (realGen 4 2 i)
      rw [cl42AlgEquiv_apply_eq, cl42Lift_gen, cl42GenMat]
      exact monoMat_conjTranspose_eq (cl42_hinv i) (cl42_hadj i)
    have hv : ∑ r : Fin 8, star (s r) * s r = algebraMap ℝ ℝ (∑ i : Fin 8, s i ^ 2) := by
      simp [pow_two]
    have hn := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl42AlgEquiv.toAlgHom
      cl42AlgEquiv.injective hadj cl42AlgEquiv_cl42P₁ cl42_scalarTrace_P₁
      (cl42AlgEquiv_spinor s).2 hv).1
    rw [hn, show (2 : ℝ)⁻¹ ^ 3 = 8⁻¹ by norm_num]

/-! ### $Cl_{3,3}[\mathbb{R}(8)]$ (Table VIII Part D) -/

/-- Row 1 idempotent cube $\{P_1, \dots, P_8\}$ of $Cl_{3,3}$ generated by
$(\mathbf{e}_1, \mathbf{e}_{24}, \mathbf{e}_{35})$. -/
noncomputable def cl33P (ε : Fin 3 → Bool) : RealCl 3 3 :=
  involutionCube ![realGen 3 3 0, realBlade 3 3 {1, 3}, realBlade 3 3 {2, 4}] ε

theorem cl33P_def (ε : Fin 3 → Bool) :
    cl33P ε =
      involutionCube ![realGen 3 3 0, realBlade 3 3 {1, 3}, realBlade 3 3 {2, 4}] ε := by
  rfl

/-- `cl33P` forms a complete family of 8 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl33P : CompleteOrthogonalIdempotents cl33P := by
  have hcl : cl33P =
      involutionCube ![realBlade 3 3 {0}, realBlade 3 3 {1, 3}, realBlade 3 3 {2, 4}] := by
    funext ε; rw [cl33P_def, realBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_three
    (realBlade_sq_one_of_sign6 (p := 3) (q := 3) (s := {0}) (by decide))
    (realBlade_sq_one_of_sign6 (p := 3) (q := 3) (s := {1, 3}) (by decide))
    (realBlade_sq_one_of_sign6 (p := 3) (q := 3) (s := {2, 4}) (by decide))
    (commute_realBlade_of_sign6 (p := 3) (q := 3) (s := {0}) (t := {1, 3}) (by decide))
    (commute_realBlade_of_sign6 (p := 3) (q := 3) (s := {0}) (t := {2, 4}) (by decide))
    (commute_realBlade_of_sign6 (p := 3) (q := 3) (s := {1, 3}) (t := {2, 4}) (by decide))

/-- Primitive idempotent
$P_1 = \frac{1}{8}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{24})(1 + \mathbf{e}_{35})$ of $Cl_{3,3}$. -/
noncomputable def cl33P₁ : RealCl 3 3 := cl33P ![true, true, true]

theorem cl33P₁_def : cl33P₁ = cl33P ![true, true, true] := by rfl

theorem isIdempotentElem_cl33P₁ : IsIdempotentElem cl33P₁ :=
  completeOrthogonalIdempotents_cl33P.idem _

private def cl33Sigma : Fin 6 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![4, 5, 6, 7, 0, 1, 2, 3]]

private def cl33CoeffInt : Fin 6 → Fin 8 → ℤ :=
  ![![1, -1, -1, 1, -1, 1, 1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, -1, 1, -1, 1, -1],
    ![-1, 1, -1, 1, -1, 1, -1, 1],
    ![-1, 1, 1, -1, -1, 1, 1, -1],
    ![-1, 1, 1, -1, 1, -1, -1, 1]]

private def cl33Coeff (i : Fin 6) (r : Fin 8) : ℝ := (cl33CoeffInt i r : ℝ)

/-- Row 4 real $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of $Cl_{3,3}$. -/
def cl33GenMat : Fin 6 → Matrix (Fin 8) (Fin 8) ℝ :=
  fun i ↦ monoMat (cl33Sigma i) (cl33Coeff i)

theorem cl33GenMat_def :
    cl33GenMat =
      ![monoMat ![0, 1, 2, 3, 4, 5, 6, 7] ![1, -1, -1, 1, -1, 1, 1, -1],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6] ![1, 1, 1, 1, 1, 1, 1, 1],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5] ![1, -1, 1, -1, 1, -1, 1, -1],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6] ![-1, 1, -1, 1, -1, 1, -1, 1],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5] ![-1, 1, 1, -1, -1, 1, 1, -1],
        monoMat ![4, 5, 6, 7, 0, 1, 2, 3] ![-1, 1, 1, -1, 1, -1, -1, 1]] := by
  funext i; fin_cases i <;>
    (dsimp [cl33GenMat]; congr 1; funext r; fin_cases r <;> simp [cl33Coeff, cl33CoeffInt])

private lemma cl33_hinv : ∀ i r, cl33Sigma i (cl33Sigma i r) = r := by decide

private lemma cl33_hsq_int :
    ∀ i r, cl33CoeffInt i r * cl33CoeffInt i (cl33Sigma i r) =
      if (i : ℕ) < 3 then 1 else -1 := by decide

private lemma cl33_hsq :
    ∀ i r, cl33Coeff i r * cl33Coeff i (cl33Sigma i r) =
      algebraMap ℝ ℝ (TauCeti.realCliffordWeight 3 3 i) :=
  real_sq_of_int (p := 3) (q := 3) cl33Coeff cl33_hsq_int (fun _ _ ↦ rfl)

private lemma cl33_hcomm :
    ∀ i j, i ≠ j → ∀ r, cl33Sigma j (cl33Sigma i r) = cl33Sigma i (cl33Sigma j r) := by
  decide

private lemma cl33_hanti_int :
    ∀ i j, i ≠ j → ∀ r,
      cl33CoeffInt i r * cl33CoeffInt j (cl33Sigma i r) +
        cl33CoeffInt j r * cl33CoeffInt i (cl33Sigma j r) = 0 := by
  decide

private lemma cl33_hanti :
    ∀ i j, i ≠ j → ∀ r,
      cl33Coeff i r * cl33Coeff j (cl33Sigma i r) +
        cl33Coeff j r * cl33Coeff i (cl33Sigma j r) = 0 :=
  real_anti_of_int (p := 3) (q := 3) cl33Coeff cl33_hanti_int (fun _ _ ↦ rfl)

private lemma cl33_hadj_int :
    ∀ i r, cl33CoeffInt i (cl33Sigma i r) = (if (i : ℕ) < 3 then 1 else -1) * cl33CoeffInt i r :=
  by decide

private lemma cl33_hadj :
    ∀ i r, star (cl33Coeff i (cl33Sigma i r)) =
      TauCeti.realCliffordWeight 3 3 i • cl33Coeff i r :=
  real_adj_of_int (p := 3) (q := 3) cl33Coeff cl33_hadj_int (fun _ _ ↦ rfl)

private noncomputable def cl33Lift : RealCl 3 3 →ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  monoGenLiftReal cl33Sigma cl33Coeff cl33_hinv cl33_hsq cl33_hcomm cl33_hanti

private lemma cl33Lift_gen (i : Fin 6) : cl33Lift (realGen 3 3 i) = cl33GenMat i :=
  monoGenLiftReal_gen (p := 3) (q := 3)
    cl33Sigma cl33Coeff cl33_hinv cl33_hsq cl33_hcomm cl33_hanti i

private lemma cl33Lift_cl33P₁ : cl33Lift cl33P₁ = matE 0 0 := by
  rw [cl33P₁_def, cl33P_def, involutionCube_three_eq, involutionFactor_true,
    involutionFactor_true, involutionFactor_true,
    realBlade_pair (by decide : (1 : Fin 6) < 3),
    realBlade_pair (by decide : (2 : Fin 6) < 4)]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  rw [map_mul, map_mul, map_smul, map_smul, map_smul, map_add, map_add, map_add, map_one,
    map_mul, map_mul, cl33Lift_gen 0, cl33Lift_gen 1, cl33Lift_gen 3, cl33Lift_gen 2,
    cl33Lift_gen 4]
  simp only [cl33GenMat, monoMat_mul_monoMat]
  refine monoMat_diag_half_mul3 (by decide) (by decide) (by decide) ?_ fun r hr ↦ ?_
  · norm_num [cl33Sigma, cl33Coeff, cl33CoeffInt]
  · fin_cases r <;> first
      | exact absurd rfl hr
      | norm_num [cl33Sigma, cl33Coeff, cl33CoeffInt]

/-- Row 3 / Row 5 real 8-element basis of the minimal left ideal $Cl_{3,3} P_1$. -/
noncomputable def cl33IdealBasis : Fin 8 → RealCl 3 3 :=
  ![cl33P₁, realGen 3 3 1 * cl33P₁, realGen 3 3 2 * cl33P₁, realBlade 3 3 {1, 2} * cl33P₁,
    realGen 3 3 5 * cl33P₁, realBlade 3 3 {1, 5} * cl33P₁, realBlade 3 3 {2, 5} * cl33P₁,
    realBlade 3 3 {1, 2, 5} * cl33P₁]

theorem cl33IdealBasis_def :
    cl33IdealBasis =
      ![cl33P₁, realGen 3 3 1 * cl33P₁, realGen 3 3 2 * cl33P₁,
        realBlade 3 3 {1, 2} * cl33P₁, realGen 3 3 5 * cl33P₁,
        realBlade 3 3 {1, 5} * cl33P₁, realBlade 3 3 {2, 5} * cl33P₁,
        realBlade 3 3 {1, 2, 5} * cl33P₁] := by
  rfl

private lemma cl33Lift_idealBasis (i : Fin 8) :
    cl33Lift (cl33IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg :
      ∀ k, cl33Lift (realGen 3 3 k) = monoMat (cl33Sigma k) fun r ↦ (cl33CoeffInt k r : ℝ) :=
    cl33Lift_gen
  fin_cases i <;> dsimp [cl33IdealBasis]
  · exact cl33Lift_cl33P₁.trans (matE_eq_colMat 0 0)
  · exact monoLift_gen_P₁_col cl33Lift hg cl33Lift_cl33P₁ (by decide)
  · exact monoLift_gen_P₁_col cl33Lift hg cl33Lift_cl33P₁ (by decide)
  · exact monoLift_pair_P₁_col cl33Lift hg cl33Lift_cl33P₁ (by decide) (by decide)
  · exact monoLift_gen_P₁_col cl33Lift hg cl33Lift_cl33P₁ (by decide)
  · exact monoLift_pair_P₁_col cl33Lift hg cl33Lift_cl33P₁ (by decide) (by decide)
  · exact monoLift_pair_P₁_col cl33Lift hg cl33Lift_cl33P₁ (by decide) (by decide)
  · exact monoLift_triple_P₁_col cl33Lift hg cl33Lift_cl33P₁ (by decide) (by decide) (by decide)

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{3,3} \simeq_{\mathbb{R}} M_8(\mathbb{R})$. -/
noncomputable def cl33AlgEquiv : RealCl 3 3 ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  monoGenEquivReal (p := 3) (q := 3) (d := 8) (D := ℝ) 0 cl33Sigma cl33Coeff cl33_hinv
    cl33_hsq cl33_hcomm cl33_hanti cl33_hadj (by rw [Module.finrank_self]; norm_num)
    (colSpan_of_basis_real 0 cl33Lift cl33IdealBasis cl33Lift_idealBasis)

private lemma cl33AlgEquiv_apply_eq (x : RealCl 3 3) : cl33AlgEquiv x = cl33Lift x :=
  monoGenEquivReal_apply (p := 3) (q := 3) (d := 8) (D := ℝ) 0 cl33Sigma cl33Coeff cl33_hinv
    cl33_hsq cl33_hcomm cl33_hanti cl33_hadj _ _ x

@[simp]
theorem cl33AlgEquiv_cl33P₁ : cl33AlgEquiv cl33P₁ = matE 0 0 := by
  rw [cl33AlgEquiv_apply_eq, cl33Lift_cl33P₁]

/-- Row 4 real $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of $Cl_{3,3}$. -/
theorem cl33AlgEquiv_gen :
    (∀ i : Fin 6, cl33AlgEquiv (realGen 3 3 i) = cl33GenMat i) ∧
      cl33AlgEquiv (realGen 3 3 0) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℝ) - matE 1 1 - matE 2 2 + matE 3 3 -
          matE 4 4 + matE 5 5 + matE 6 6 - matE 7 7 ∧
      cl33AlgEquiv (realGen 3 3 1) =
        (matE 0 1 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 0 + matE 2 3 + matE 3 2 +
          matE 4 5 + matE 5 4 + matE 6 7 + matE 7 6 ∧
      cl33AlgEquiv (realGen 3 3 2) =
        (matE 0 2 : Matrix (Fin 8) (Fin 8) ℝ) - matE 1 3 + matE 2 0 - matE 3 1 +
          matE 4 6 - matE 5 7 + matE 6 4 - matE 7 5 ∧
      cl33AlgEquiv (realGen 3 3 3) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 0 - matE 2 3 + matE 3 2 -
          matE 4 5 + matE 5 4 - matE 6 7 + matE 7 6 ∧
      cl33AlgEquiv (realGen 3 3 4) =
        -(matE 0 2 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 3 + matE 2 0 - matE 3 1 -
          matE 4 6 + matE 5 7 + matE 6 4 - matE 7 5 ∧
      cl33AlgEquiv (realGen 3 3 5) =
        -(matE 0 4 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 5 + matE 2 6 - matE 3 7 +
          matE 4 0 - matE 5 1 - matE 6 2 + matE 7 3 := by
  refine ⟨fun i ↦ by rw [cl33AlgEquiv_apply_eq, cl33Lift_gen], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [cl33AlgEquiv_apply_eq, cl33Lift_gen, cl33GenMat, monoMat_eq_sum_matE, Fin.sum_univ_eight]
    simp only [cl33Sigma, cl33Coeff, cl33CoeffInt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_one, Int.cast_neg, one_smul, neg_one_smul]
  all_goals abel

/-- `cl33P₁` is a primitive idempotent in $Cl_{3,3}$. -/
theorem isPrimitiveIdempotent_cl33P₁ : TauCeti.IsPrimitiveIdempotent cl33P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl33AlgEquiv cl33AlgEquiv_cl33P₁

/-- Row 2 ring isomorphism $P_1 Cl_{3,3} P_1 \simeq \mathbb{R}$. -/
noncomputable def cl33CornerRingEquiv : isIdempotentElem_cl33P₁.Corner ≃+* ℝ :=
  cornerRingEquivOfMapMatE 0 cl33AlgEquiv.toRingEquiv isIdempotentElem_cl33P₁
    cl33AlgEquiv_cl33P₁

@[simp]
theorem cl33CornerRingEquiv_apply (x : isIdempotentElem_cl33P₁.Corner) :
    cl33CornerRingEquiv x = cl33AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl33AlgEquiv.toRingEquiv isIdempotentElem_cl33P₁
    cl33AlgEquiv_cl33P₁ x

/-- Row 2 two-sided corner basis $\{P_1 1 P_1\} = \{P_1\}$ mapping to $\{E_{11}\}$. -/
theorem cl33_corner_basis :
    cl33P₁ * 1 * cl33P₁ = cl33P₁ ∧
      cl33AlgEquiv (cl33P₁ * 1 * cl33P₁) = (matE 0 0 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have h1 : cl33P₁ * 1 * cl33P₁ = cl33P₁ := by rw [mul_one, isIdempotentElem_cl33P₁.eq]
  exact ⟨h1, by rw [h1, cl33AlgEquiv_cl33P₁]⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $Cl_{3,3} P_1$. -/
noncomputable def cl33Spinor (s : Fin 8 → ℝ) : RealCl 3 3 :=
  (s 0 • 1 + s 1 • realGen 3 3 1 + s 2 • realGen 3 3 2 + s 3 • realBlade 3 3 {1, 2} +
      s 4 • realGen 3 3 5 + s 5 • realBlade 3 3 {1, 5} + s 6 • realBlade 3 3 {2, 5} +
      s 7 • realBlade 3 3 {1, 2, 5}) * cl33P₁

theorem cl33Spinor_def (s : Fin 8 → ℝ) :
    cl33Spinor s =
      (s 0 • 1 + s 1 • realGen 3 3 1 + s 2 • realGen 3 3 2 + s 3 • realBlade 3 3 {1, 2} +
          s 4 • realGen 3 3 5 + s 5 • realBlade 3 3 {1, 5} + s 6 • realBlade 3 3 {2, 5} +
          s 7 • realBlade 3 3 {1, 2, 5}) * cl33P₁ := by
  rfl

private lemma cl33Spinor_eq_sum (s : Fin 8 → ℝ) :
    cl33Spinor s = ∑ i : Fin 8, s i • cl33IdealBasis i := by
  rw [cl33Spinor_def, Fin.sum_univ_eight]
  simp only [cl33IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_mul, smul_mul_assoc, one_mul, add_assoc]

/-- Row 6 real $8 \times 8$ column-matrix representation $\hat{\Psi}$ of `cl33Spinor s`. -/
theorem cl33AlgEquiv_spinor (s : Fin 8 → ℝ) :
    cl33AlgEquiv (cl33Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℝ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 + s 4 • matE 4 0 + s 5 • matE 5 0 + s 6 • matE 6 0 +
          s 7 • matE 7 0 ∧
      cl33AlgEquiv (cl33Spinor s) = colMat 0 s := by
  have hcol : cl33AlgEquiv (cl33Spinor s) = colMat 0 s := by
    rw [cl33Spinor_eq_sum, map_sum]
    simp_rw [map_smul, cl33AlgEquiv_apply_eq, cl33Lift_idealBasis]
    exact sum_colMat_single_real 0 s
  refine ⟨?_, hcol⟩
  rw [hcol, colMat_eq_sum_matE, Fin.sum_univ_eight, add_assoc, add_assoc, add_assoc, add_assoc,
    add_assoc, add_assoc]

private lemma cl33_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 3) cl33P₁ = (2 : ℝ)⁻¹ ^ 3 := by
  rw [cl33P₁_def, cl33P_def, ← realBlade_singleton]
  exact scalarTrace_involutionCube_three_ttt (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Row 3: `cl33IdealBasis` is an $\mathbb{R}$-basis of the minimal left ideal $Cl_{3,3} P_1$. -/
theorem cl33_ideal_span :
    LinearIndependent ℝ cl33IdealBasis ∧
      Submodule.span ℝ (Set.range cl33IdealBasis) =
        (Ideal.span {cl33P₁} : Ideal (RealCl 3 3)).restrictScalars ℝ ∧
      (Ideal.span (Set.range cl33IdealBasis) : Ideal (RealCl 3 3)) = Ideal.span {cl33P₁} := by
  have hmem : ∀ i : Fin 8, cl33IdealBasis i ∈ (Ideal.span {cl33P₁} : Ideal (RealCl 3 3)) :=
    fun i ↦ by
      fin_cases i <;> dsimp [cl33IdealBasis]
      · exact Ideal.subset_span rfl
      all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  exact linearIndependent_and_span_real8 (by norm_num) cl33AlgEquiv isIdempotentElem_cl33P₁
    cl33_scalarTrace_P₁ hmem fun i ↦ by rw [cl33AlgEquiv_apply_eq, cl33Lift_idealBasis]

/-- Row 7 squared spinor norm in $Cl_{3,3}$:
$-\langle \mathbf{e}_{123} \widetilde{\Psi} \mathbf{e}_{123} \Psi \rangle_0 =
\frac{1}{8}\sum_{i=1}^8 s_i^2$. -/
theorem cl33Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 3 3 (cl33Spinor s) =
        -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 3)
          (realBlade 3 3 {0, 1, 2} * CliffordAlgebra.reverse (cl33Spinor s) *
            realBlade 3 3 {0, 1, 2} * cl33Spinor s) ∧
      realSpinorNormSq 3 3 (cl33Spinor s) = (8⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_reverse (p := 3) (q := 3) (by decide) (cl33Spinor s)
    rw [posIndexFinset_three, show 3 * (3 - 1) / 2 = 3 by norm_num,
      show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_smul] at hdag
    rw [realSpinorNormSq_def, hdag, neg_mul, map_neg]
  · have hadj : ∀ i : Fin 6,
        (cl33AlgEquiv.toAlgHom (realGen 3 3 i))ᴴ =
          TauCeti.realCliffordWeight 3 3 i • cl33AlgEquiv.toAlgHom (realGen 3 3 i) := fun i ↦ by
      change (cl33AlgEquiv (realGen 3 3 i))ᴴ =
        TauCeti.realCliffordWeight 3 3 i • cl33AlgEquiv (realGen 3 3 i)
      rw [cl33AlgEquiv_apply_eq, cl33Lift_gen, cl33GenMat]
      exact monoMat_conjTranspose_eq (cl33_hinv i) (cl33_hadj i)
    have hv : ∑ r : Fin 8, star (s r) * s r = algebraMap ℝ ℝ (∑ i : Fin 8, s i ^ 2) := by
      simp [pow_two]
    have hn := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl33AlgEquiv.toAlgHom
      cl33AlgEquiv.injective hadj cl33AlgEquiv_cl33P₁ cl33_scalarTrace_P₁
      (cl33AlgEquiv_spinor s).2 hv).1
    rw [hn, show (2 : ℝ)⁻¹ ^ 3 = 8⁻¹ by norm_num]

end Papers.arxiv_2412_14677
