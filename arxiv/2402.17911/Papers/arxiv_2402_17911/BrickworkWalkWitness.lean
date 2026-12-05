module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17911.OptimalDepth
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Genuine 4-Qubit Brickwork Twirled-CNOT Random-Walk Witness

Constructs an explicit 4-qubit $d = 2$ brickwork twirled-CNOT `PauliWalkEnsemble` witness
(`fourQubitBrickworkWalk`) starting from `![.Z, .Z, .I, .I]` and proves joint satisfiability
of all trajectory light-cone and butterfly-velocity hypotheses (`expectedFinalWeight = 56 / 27`,
`butterflyVelocity 2 = 227 / 1296`) under standard Lean axioms for `arXiv:2402.17911v2`.

## Main declarations
- `evenCNOTPerm4`, `oddCNOTPerm4`, `fourQubitBrickworkWalk`, `fourQubitBrickworkWalk_satisfies`.

## Source correspondence
- Appendix D.1 (`main.tex:794–822`): `evenCNOTPerm4`, `oddCNOTPerm4`,
  `fourQubitBrickworkWalk`, `fourQubitBrickworkWalk_satisfies`.
-/
public section
namespace Papers.arxiv_2402_17911
open scoped BigOperators

/-! ### 1. Genuine 4-Qubit $d = 2$ Brickwork Twirled-CNOT `PauliWalkEnsemble` Witness -/

/-- Even-bond CNOT permutation on 4-qubit Pauli strings (`(0, 1)` and `(2, 3)`). -/
def evenCNOTPerm4 (Q : PauliString 4) : PauliString 4 :=
  let L := cnotPauliPerm ![Q 0, Q 1]; let R := cnotPauliPerm ![Q 2, Q 3]; ![L 0, L 1, R 0, R 1]
/-- Unfolding formula for `evenCNOTPerm4`. -/
theorem evenCNOTPerm4_def (Q : PauliString 4) : evenCNOTPerm4 Q =
    ![(cnotPauliPerm ![Q 0, Q 1]) 0, (cnotPauliPerm ![Q 0, Q 1]) 1,
      (cnotPauliPerm ![Q 2, Q 3]) 0, (cnotPauliPerm ![Q 2, Q 3]) 1] := by rfl
/-- Odd-bond CNOT permutation on 4-qubit Pauli strings (`(1, 2)` active, `0, 3` fixed). -/
def oddCNOTPerm4 (Q : PauliString 4) : PauliString 4 :=
  let M := cnotPauliPerm ![Q 1, Q 2]; ![Q 0, M 0, M 1, Q 3]
/-- Unfolding formula for `oddCNOTPerm4`. -/
theorem oddCNOTPerm4_def (Q : PauliString 4) : oddCNOTPerm4 Q =
    ![Q 0, (cnotPauliPerm ![Q 1, Q 2]) 0, (cnotPauliPerm ![Q 1, Q 2]) 1, Q 3] := by rfl

private noncomputable def twirlWeight4 (P Q : PauliString 4) : ℝ :=
  ∏ j : Fin 4, singleQubitTwirlTransfer (Q j) (P j)
private noncomputable def layerProb4 (f : PauliString 4 → PauliString 4) (P P' : PauliString 4) :
    ℝ :=
  ∑ Q : PauliString 4, twirlWeight4 P Q * (if P' = f Q then 1 else 0)
private def fourQubitInitPauli : PauliString 4 := ![.Z, .Z, .I, .I]
private noncomputable def fourQubitTrajProb (ω : PauliString 4 × PauliString 4) : ℝ :=
  layerProb4 evenCNOTPerm4 fourQubitInitPauli ω.1 * layerProb4 oddCNOTPerm4 ω.1 ω.2
private noncomputable def fourQubitTrajs : Finset (PauliString 4 × PauliString 4) := by
  classical
  exact Finset.univ.filter fun ω ↦ 0 < fourQubitTrajProb ω
private def fourQubitStepWeight (i : Fin 3) (ω : PauliString 4 × PauliString 4) : ℝ :=
  match i with
  | 0 => (pauliWeightCount fourQubitInitPauli : ℝ)
  | 1 => (pauliWeightCount ω.1 : ℝ) | 2 => (pauliWeightCount ω.2 : ℝ)
private lemma singleQubitTwirlTransfer_nonneg (p q : PauliOp) :
    0 ≤ singleQubitTwirlTransfer p q := by cases p <;> cases q <;> simp
private lemma singleQubitTwirlTransfer_col_sum (p : PauliOp) :
    ∑ q : PauliOp, singleQubitTwirlTransfer q p = 1 := by
  have hu : (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} := by ext q; cases q <;> simp
  rw [hu]; cases p <;> simp <;> norm_num
private lemma layerProb4_nonneg (f : PauliString 4 → PauliString 4) (P P' : PauliString 4) :
    0 ≤ layerProb4 f P P' :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦
    singleQubitTwirlTransfer_nonneg _ _) (by split_ifs <;> norm_num)
private lemma sum_twirlWeight4 (P : PauliString 4) :
    ∑ Q : PauliString 4, twirlWeight4 P Q = 1 := by
  unfold twirlWeight4; rw [← Fintype.prod_sum fun j q ↦ singleQubitTwirlTransfer q (P j)]
  exact Finset.prod_eq_one fun j _ ↦ singleQubitTwirlTransfer_col_sum (P j)
private lemma sum_layerProb4 (f : PauliString 4 → PauliString 4) (P : PauliString 4) :
    ∑ P' : PauliString 4, layerProb4 f P P' = 1 := by
  unfold layerProb4; rw [Finset.sum_comm]
  have hin (Q : PauliString 4) :
      (∑ P' : PauliString 4, twirlWeight4 P Q * (if P' = f Q then 1 else 0)) =
        twirlWeight4 P Q := by rw [← Finset.mul_sum]; simp
  simp_rw [hin]; exact sum_twirlWeight4 P
private lemma fourQubitTrajProb_nonneg (ω : PauliString 4 × PauliString 4)
    (_ : ω ∈ fourQubitTrajs) : 0 ≤ fourQubitTrajProb ω :=
  mul_nonneg (layerProb4_nonneg evenCNOTPerm4 fourQubitInitPauli ω.1)
    (layerProb4_nonneg oddCNOTPerm4 ω.1 ω.2)
private lemma sum_fourQubitTrajProb_filter :
    ∑ ω ∈ fourQubitTrajs, fourQubitTrajProb ω = 1 := by
  classical
  rw [fourQubitTrajs, Finset.sum_filter]
  have hcongr : ∀ ω ∈ (Finset.univ : Finset (PauliString 4 × PauliString 4)),
      (if 0 < fourQubitTrajProb ω then fourQubitTrajProb ω else 0) = fourQubitTrajProb ω := by
    intro ω _
    have h0 := mul_nonneg (layerProb4_nonneg evenCNOTPerm4 fourQubitInitPauli ω.1)
      (layerProb4_nonneg oddCNOTPerm4 ω.1 ω.2)
    split_ifs with hp; · rfl
    · exact (le_antisymm (not_lt.mp hp) h0).symm
  rw [Finset.sum_congr rfl hcongr, Fintype.sum_prod_type]
  simp_rw [fourQubitTrajProb, ← Finset.mul_sum, sum_layerProb4, mul_one, sum_layerProb4]
private lemma fourQubitStepWeight_nonneg (i : Fin 3) (ω : PauliString 4 × PauliString 4)
    (_ : ω ∈ fourQubitTrajs) : 0 ≤ fourQubitStepWeight i ω := by
  fin_cases i <;> simp [fourQubitStepWeight]

/-- Genuine 4-qubit $d = 2$ brickwork twirled-CNOT `PauliWalkEnsemble` starting from
`![.Z, .Z, .I, .I]`, restricted to strictly positive-probability trajectories (`0 < prob ω`). -/
noncomputable def fourQubitBrickworkWalk :
    PauliWalkEnsemble 2 (PauliString 4 × PauliString 4) :=
  ⟨fourQubitTrajs, fourQubitTrajProb, fourQubitTrajProb_nonneg,
    sum_fourQubitTrajProb_filter, fourQubitStepWeight, fourQubitStepWeight_nonneg⟩

private lemma pauliWeightCount_four (P : PauliString 4) :
    pauliWeightCount P = (if P 0 = .I then 0 else 1) + (if P 1 = .I then 0 else 1) +
      (if P 2 = .I then 0 else 1) + (if P 3 = .I then 0 else 1) := by
  rw [pauliWeightCount_def, pauliSupport_def, Finset.card_filter, Fin.sum_univ_four]
  simp only [ne_eq, ite_not]
private def cnotTarget : PauliOp → PauliOp → PauliOp × PauliOp
  | .I, .I => (.I, .I) | .I, .X => (.I, .X) | .I, .Y => (.Z, .Y) | .I, .Z => (.Z, .Z)
  | .X, .I => (.X, .X) | .X, .X => (.X, .I) | .X, .Y => (.Y, .Z) | .X, .Z => (.Y, .Y)
  | .Y, .I => (.Y, .X) | .Y, .X => (.Y, .I) | .Y, .Y => (.X, .Z) | .Y, .Z => (.X, .Y)
  | .Z, .I => (.Z, .I) | .Z, .X => (.Z, .X) | .Z, .Y => (.I, .Y) | .Z, .Z => (.I, .Z)
private lemma pauliMat_cnot_table (q₀ q₁ : PauliOp) (a0 a1 b0 b1 : Fin 2) :
    let s : ℂ := match q₀, q₁ with | .X, .Z | .Y, .Y => -1 | _, _ => 1
    pauliMat q₀ a0 b0 * pauliMat q₁ (a0 + a1) (b0 + b1) =
      s * (pauliMat (cnotTarget q₀ q₁).1 a0 b0 * pauliMat (cnotTarget q₀ q₁).2 a1 b1) := by
  fin_cases a0 <;> fin_cases b0 <;> fin_cases a1 <;> fin_cases b1 <;>
    cases q₀ <;> cases q₁ <;> simp [cnotTarget]
private lemma cnotMat_conj_apply (q₀ q₁ : PauliOp) (x y : Fin 2 → Fin 2) :
    (cnotMat * pauliStringOp ![q₀, q₁] * cnotMat) x y =
      pauliMat q₀ (x 0) (y 0) * pauliMat q₁ (x 0 + x 1) (y 0 + y 1) := by
  have hinv (z : Fin 2 → Fin 2) : (![z 0, z 0 + z 1] = y) ↔ z = ![y 0, y 0 + y 1] := by
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize z 0 = a; generalize z 1 = b; generalize y 0 = c; generalize y 1 = d
    revert a b c d; decide
  rw [Matrix.mul_apply]; simp_rw [cnotMat_apply, hinv, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim,
    Matrix.mul_apply]
  rw [Finset.sum_eq_single ![x 0, x 0 + x 1]]
  · simp [cnotMat_apply, pauliStringOp_apply, Fin.prod_univ_two]
  · intro w _ hw; simp [cnotMat_apply, Ne.symm hw]
  · intro h; exact (h (Finset.mem_univ _)).elim
private lemma cnotPauliPerm_apply_eq (q₀ q₁ : PauliOp) :
    cnotPauliPerm ![q₀, q₁] = ![(cnotTarget q₀ q₁).1, (cnotTarget q₀ q₁).2] := by
  let s : ℂ := match q₀, q₁ with | .X, .Z | .Y, .Y => -1 | _, _ => 1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; cases q₀ <;> cases q₁ <;> simp
  obtain ⟨ε, hε, hconj⟩ := (cnotMat_kronecker_conj_pauliStringOp ![q₀, q₁]).1
  have hmeq : cnotMat * pauliStringOp ![q₀, q₁] * cnotMat =
      s • pauliStringOp ![(cnotTarget q₀ q₁).1, (cnotTarget q₀ q₁).2] := by
    ext x y; rw [cnotMat_conj_apply, Matrix.smul_apply, smul_eq_mul, pauliStringOp_apply,
      Fin.prod_univ_two]; exact pauliMat_cnot_table q₀ q₁ (x 0) (x 1) (y 0) (y 1)
  have htr : ((ε : ℂ) • pauliStringOp (cnotPauliPerm ![q₀, q₁]) *
      pauliStringOp ![(cnotTarget q₀ q₁).1, (cnotTarget q₀ q₁).2]).trace =
      (s • pauliStringOp ![(cnotTarget q₀ q₁).1, (cnotTarget q₀ q₁).2] *
        pauliStringOp ![(cnotTarget q₀ q₁).1, (cnotTarget q₀ q₁).2]).trace := by
    rw [← hconj, hmeq]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, trace_pauliStringOp_mul, trace_pauliStringOp_mul] at htr
  by_contra hne
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_zero] at htr
  rcases hs with h1 | h1 <;> rw [h1] at htr <;> norm_num at htr
private lemma singleQubitTwirl_pair_sum (p₀ p₁ : PauliOp) (f : PauliOp → PauliOp → ℝ) :
    (∑ q₀ : PauliOp, ∑ q₁ : PauliOp,
      singleQubitTwirlTransfer q₀ p₀ * singleQubitTwirlTransfer q₁ p₁ * f q₀ q₁) =
      if p₀ = .I then (if p₁ = .I then f .I .I
        else (1 / 3 : ℝ) * (f .I .X + f .I .Y + f .I .Z))
      else if p₁ = .I then (1 / 3 : ℝ) * (f .X .I + f .Y .I + f .Z .I)
      else (1 / 9 : ℝ) *
        (f .X .X + f .X .Y + f .X .Z + f .Y .X + f .Y .Y + f .Y .Z +
          f .Z .X + f .Z .Y + f .Z .Z) := by
  have hu : (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} := by ext q; cases q <;> simp
  simp_rw [hu]; cases p₀ <;> cases p₁ <;>
    simp [Finset.sum_insert, Finset.sum_singleton] <;> ring
private lemma layer_expectation (f : PauliString 4 → PauliString 4) (P : PauliString 4)
    (g : PauliString 4 → ℝ) :
    ∑ P' : PauliString 4, layerProb4 f P P' * g P' =
      ∑ q₀ : PauliOp, ∑ q₁ : PauliOp, ∑ q₂ : PauliOp, ∑ q₃ : PauliOp,
        singleQubitTwirlTransfer q₀ (P 0) * singleQubitTwirlTransfer q₁ (P 1) *
          singleQubitTwirlTransfer q₂ (P 2) * singleQubitTwirlTransfer q₃ (P 3) *
          g (f ![q₀, q₁, q₂, q₃]) := by
  unfold layerProb4; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have hcol (Q : PauliString 4) :
      (∑ P' : PauliString 4, twirlWeight4 P Q * (if P' = f Q then 1 else 0) * g P') =
        twirlWeight4 P Q * g (f Q) := by
    rw [Finset.sum_eq_single (f Q)]; · simp
    · intro P' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hcol]
  let e : (PauliOp × PauliOp) × (PauliOp × PauliOp) ≃ PauliString 4 :=
    { toFun := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ![a, b, c, d], invFun := fun Q ↦ ((Q 0, Q 1), (Q 2, Q 3))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun Q ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]; simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [twirlWeight4, Fin.prod_univ_four]; simp [mul_assoc]
private lemma sum4_twirl_split (P : PauliString 4) (a₀ a₃ : PauliOp → ℝ)
    (a₁₂ : PauliOp → PauliOp → ℝ) :
    (∑ q₀ : PauliOp, ∑ q₁ : PauliOp, ∑ q₂ : PauliOp, ∑ q₃ : PauliOp,
      singleQubitTwirlTransfer q₀ (P 0) * singleQubitTwirlTransfer q₁ (P 1) *
        singleQubitTwirlTransfer q₂ (P 2) * singleQubitTwirlTransfer q₃ (P 3) *
        (a₀ q₀ + a₃ q₃ + a₁₂ q₁ q₂)) =
      (∑ q₀, singleQubitTwirlTransfer q₀ (P 0) * a₀ q₀) +
        (∑ q₃, singleQubitTwirlTransfer q₃ (P 3) * a₃ q₃) +
        ∑ q₁, ∑ q₂, singleQubitTwirlTransfer q₁ (P 1) * singleQubitTwirlTransfer q₂ (P 2) *
          a₁₂ q₁ q₂ := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hsum4 (f₀ f₁ f₂ f₃ : PauliOp → ℝ) :
      (∑ q₀ : PauliOp, ∑ q₁ : PauliOp, ∑ q₂ : PauliOp, ∑ q₃ : PauliOp,
        f₀ q₀ * f₁ q₁ * f₂ q₂ * f₃ q₃) =
      (∑ q₀, f₀ q₀) * (∑ q₁, f₁ q₁) * (∑ q₂, f₂ q₂) * (∑ q₃, f₃ q₃) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : (∑ q₀, ∑ q₁, ∑ q₂, ∑ q₃, singleQubitTwirlTransfer q₀ (P 0) *
      singleQubitTwirlTransfer q₁ (P 1) * singleQubitTwirlTransfer q₂ (P 2) *
      singleQubitTwirlTransfer q₃ (P 3) * a₀ q₀) =
      ∑ q₀, singleQubitTwirlTransfer q₀ (P 0) * a₀ q₀ := by
    have hr (q₀ q₁ q₂ q₃ : PauliOp) :
        singleQubitTwirlTransfer q₀ (P 0) * singleQubitTwirlTransfer q₁ (P 1) *
          singleQubitTwirlTransfer q₂ (P 2) * singleQubitTwirlTransfer q₃ (P 3) * a₀ q₀ =
        (singleQubitTwirlTransfer q₀ (P 0) * a₀ q₀) * singleQubitTwirlTransfer q₁ (P 1) *
          singleQubitTwirlTransfer q₂ (P 2) * singleQubitTwirlTransfer q₃ (P 3) := by ring
    simp_rw [hr]
    rw [hsum4, singleQubitTwirlTransfer_col_sum, singleQubitTwirlTransfer_col_sum,
      singleQubitTwirlTransfer_col_sum, mul_one, mul_one, mul_one]
  have h2 : (∑ q₀, ∑ q₁, ∑ q₂, ∑ q₃, singleQubitTwirlTransfer q₀ (P 0) *
      singleQubitTwirlTransfer q₁ (P 1) * singleQubitTwirlTransfer q₂ (P 2) *
      singleQubitTwirlTransfer q₃ (P 3) * a₃ q₃) =
      ∑ q₃, singleQubitTwirlTransfer q₃ (P 3) * a₃ q₃ := by
    have hr (q₀ q₁ q₂ q₃ : PauliOp) :
        singleQubitTwirlTransfer q₀ (P 0) * singleQubitTwirlTransfer q₁ (P 1) *
          singleQubitTwirlTransfer q₂ (P 2) * singleQubitTwirlTransfer q₃ (P 3) * a₃ q₃ =
        singleQubitTwirlTransfer q₀ (P 0) * singleQubitTwirlTransfer q₁ (P 1) *
          singleQubitTwirlTransfer q₂ (P 2) *
          (singleQubitTwirlTransfer q₃ (P 3) * a₃ q₃) := by ring
    simp_rw [hr]
    rw [hsum4, singleQubitTwirlTransfer_col_sum, singleQubitTwirlTransfer_col_sum,
      singleQubitTwirlTransfer_col_sum, one_mul, one_mul, one_mul]
  have h3 : (∑ q₀, ∑ q₁, ∑ q₂, ∑ q₃, singleQubitTwirlTransfer q₀ (P 0) *
      singleQubitTwirlTransfer q₁ (P 1) * singleQubitTwirlTransfer q₂ (P 2) *
      singleQubitTwirlTransfer q₃ (P 3) * a₁₂ q₁ q₂) =
      ∑ q₁, ∑ q₂, singleQubitTwirlTransfer q₁ (P 1) * singleQubitTwirlTransfer q₂ (P 2) *
        a₁₂ q₁ q₂ := by
    have hs (q₀ : PauliOp) :
        (∑ q₁, ∑ q₂, ∑ q₃, singleQubitTwirlTransfer q₀ (P 0) *
          singleQubitTwirlTransfer q₁ (P 1) * singleQubitTwirlTransfer q₂ (P 2) *
          singleQubitTwirlTransfer q₃ (P 3) * a₁₂ q₁ q₂) =
        singleQubitTwirlTransfer q₀ (P 0) * (∑ q₁, ∑ q₂, singleQubitTwirlTransfer q₁ (P 1) *
          singleQubitTwirlTransfer q₂ (P 2) * a₁₂ q₁ q₂) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      have hr (q₃ : PauliOp) :
          singleQubitTwirlTransfer q₀ (P 0) * singleQubitTwirlTransfer q₁ (P 1) *
            singleQubitTwirlTransfer q₂ (P 2) * singleQubitTwirlTransfer q₃ (P 3) * a₁₂ q₁ q₂ =
          (singleQubitTwirlTransfer q₀ (P 0) * (singleQubitTwirlTransfer q₁ (P 1) *
            singleQubitTwirlTransfer q₂ (P 2) * a₁₂ q₁ q₂)) *
            singleQubitTwirlTransfer q₃ (P 3) := by ring
      simp_rw [hr, ← Finset.mul_sum, singleQubitTwirlTransfer_col_sum, mul_one]
    simp_rw [hs, ← Finset.sum_mul, singleQubitTwirlTransfer_col_sum, one_mul]
  rw [h1, h2, h3]
private lemma layerProbOdd4_expected_weight (P₁ : PauliString 4) :
    ∑ P₂ : PauliString 4, layerProb4 oddCNOTPerm4 P₁ P₂ * (pauliWeightCount P₂ : ℝ) =
      (if P₁ 0 = .I then (0 : ℝ) else 1) + (if P₁ 3 = .I then (0 : ℝ) else 1) +
        (if P₁ 1 = .I then (if P₁ 2 = .I then 0 else 5 / 3)
         else (if P₁ 2 = .I then 5 / 3 else 14 / 9)) := by
  rw [layer_expectation]
  have hwt (q₀ q₁ q₂ q₃ : PauliOp) :
      (pauliWeightCount (oddCNOTPerm4 ![q₀, q₁, q₂, q₃]) : ℝ) =
        (if q₀ = .I then (0 : ℝ) else 1) + (if q₃ = .I then 0 else 1) +
          ((if (cnotPauliPerm ![q₁, q₂]) 0 = .I then (0 : ℝ) else 1) +
            (if (cnotPauliPerm ![q₁, q₂]) 1 = .I then 0 else 1)) := by
    rw [pauliWeightCount_four]; push_cast; simp [oddCNOTPerm4_def]; ring
  simp_rw [hwt]; rw [sum4_twirl_split]
  have hq (p : PauliOp) :
      (∑ q : PauliOp, singleQubitTwirlTransfer q p * (if q = .I then (0 : ℝ) else 1)) =
        if p = .I then 0 else 1 := by
    have hu : (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} := by ext q; cases q <;> simp
    rw [hu]; cases p <;> simp <;> norm_num
  rw [hq (P₁ 0), hq (P₁ 3), singleQubitTwirl_pair_sum]
  have hc (a b : PauliOp) :
      ((if (cnotPauliPerm ![a, b]) 0 = .I then (0 : ℝ) else 1) +
        (if (cnotPauliPerm ![a, b]) 1 = .I then 0 else 1)) =
      match a, b with
      | .I, .I => 0 | .I, .X => 1 | .I, .Y => 2 | .I, .Z => 2
      | .X, .I => 2 | .X, .X => 1 | .X, .Y => 2 | .X, .Z => 2
      | .Y, .I => 2 | .Y, .X => 1 | .Y, .Y => 2 | .Y, .Z => 2
      | .Z, .I => 1 | .Z, .X => 2 | .Z, .Y => 1 | .Z, .Z => 1 := by
    cases a <;> cases b <;> simp [cnotPauliPerm_apply_eq, cnotTarget] <;> norm_num
  simp_rw [hc]; cases P₁ 1 <;> cases P₁ 2 <;> simp <;> norm_num
private lemma fourQubitBrickworkWalk_step_cone_all (ω : PauliString 4 × PauliString 4) (i : Fin 2) :
    fourQubitBrickworkWalk.stepWeight i.castSucc ω ≤ 2 + 2 * (i : ℝ) := by
  fin_cases i
  · change (pauliWeightCount fourQubitInitPauli : ℝ) ≤ 2 + 2 * ((0 : ℕ) : ℝ)
    rw [pauliWeightCount_four]; simp [fourQubitInitPauli]
  · change (pauliWeightCount ω.1 : ℝ) ≤ 2 + 2 * ((1 : ℕ) : ℝ)
    have hle : pauliWeightCount ω.1 ≤ 4 := by rw [pauliWeightCount_four]; split_ifs <;> omega
    exact_mod_cast hle
private lemma fourQubitBrickworkWalk_step_cone :
    ∀ ω ∈ fourQubitBrickworkWalk.trajs, ∀ i : Fin 2,
      fourQubitBrickworkWalk.stepWeight i.castSucc ω ≤ 2 + 2 * (i : ℝ) :=
  fun ω _ i ↦ fourQubitBrickworkWalk_step_cone_all ω i
private lemma fourQubitBrickworkWalk_expectedFinalWeight :
    fourQubitBrickworkWalk.expectedFinalWeight = 56 / 27 := by
  classical
  rw [PauliWalkEnsemble.expectedFinalWeight_def]
  change ∑ ω ∈ fourQubitTrajs, fourQubitTrajProb ω * (pauliWeightCount ω.2 : ℝ) = 56 / 27
  rw [fourQubitTrajs, Finset.sum_filter]
  have hcongr : ∀ ω ∈ (Finset.univ : Finset (PauliString 4 × PauliString 4)),
      (if 0 < fourQubitTrajProb ω then fourQubitTrajProb ω * (pauliWeightCount ω.2 : ℝ) else 0) =
        fourQubitTrajProb ω * (pauliWeightCount ω.2 : ℝ) := by
    intro ω _
    have h0 := mul_nonneg (layerProb4_nonneg evenCNOTPerm4 fourQubitInitPauli ω.1)
      (layerProb4_nonneg oddCNOTPerm4 ω.1 ω.2)
    split_ifs with hp; · rfl
    · rw [le_antisymm (not_lt.mp hp) h0, zero_mul]
  rw [Finset.sum_congr rfl hcongr, Fintype.sum_prod_type]
  simp_rw [fourQubitTrajProb, mul_assoc, ← Finset.mul_sum, layerProbOdd4_expected_weight,
    layer_expectation]
  have hq23 (q₀ q₁ : PauliOp) (g : PauliOp → PauliOp → ℝ) :
      (∑ q₂ : PauliOp, ∑ q₃ : PauliOp,
        singleQubitTwirlTransfer q₀ (fourQubitInitPauli 0) *
          singleQubitTwirlTransfer q₁ (fourQubitInitPauli 1) *
          singleQubitTwirlTransfer q₂ (fourQubitInitPauli 2) *
          singleQubitTwirlTransfer q₃ (fourQubitInitPauli 3) * g q₂ q₃) =
        singleQubitTwirlTransfer q₀ .Z * singleQubitTwirlTransfer q₁ .Z * g .I .I := by
    have hu : (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} := by ext q; cases q <;> simp
    simp_rw [hu]; simp [fourQubitInitPauli, mul_assoc]
  simp_rw [hq23]
  have hval (a b : PauliOp) :
      ((if (evenCNOTPerm4 ![a, b, .I, .I]) 0 = .I then (0 : ℝ) else 1) +
        (if (evenCNOTPerm4 ![a, b, .I, .I]) 3 = .I then 0 else 1) +
        (if (evenCNOTPerm4 ![a, b, .I, .I]) 1 = .I then
          (if (evenCNOTPerm4 ![a, b, .I, .I]) 2 = .I then 0 else 5 / 3)
         else (if (evenCNOTPerm4 ![a, b, .I, .I]) 2 = .I then 5 / 3 else 14 / 9))) =
        match a, b with
        | .I, .I => 0 | .I, .X => 5 / 3 | .I, .Y => 8 / 3 | .I, .Z => 8 / 3
        | .X, .I => 8 / 3 | .X, .X => 1 | .X, .Y => 8 / 3 | .X, .Z => 8 / 3
        | .Y, .I => 8 / 3 | .Y, .X => 1 | .Y, .Y => 8 / 3 | .Y, .Z => 8 / 3
        | .Z, .I => 1 | .Z, .X => 8 / 3 | .Z, .Y => 5 / 3 | .Z, .Z => 5 / 3 := by
    cases a <;> cases b <;>
      simp [evenCNOTPerm4_def, cnotPauliPerm_apply_eq, cnotTarget] <;> norm_num
  simp_rw [hval, singleQubitTwirl_pair_sum]; norm_num

/-- Joint satisfiability and exact numerical characterization of `fourQubitBrickworkWalk`:
`expectedFinalWeight = 56 / 27`, `butterflyVelocity 2 = 227 / 1296` (so
`0 < butterflyVelocity 2 ≤ 1 / 2`), pre-layer light-cone growth, and both `shadowNormLog3Bound`
inequalities for `lam ≥ 0`. -/
theorem fourQubitBrickworkWalk_satisfies :
    fourQubitBrickworkWalk.expectedFinalWeight = 56 / 27 ∧
    fourQubitBrickworkWalk.butterflyVelocity 2 = 227 / 1296 ∧
    0 < fourQubitBrickworkWalk.butterflyVelocity 2 ∧
    fourQubitBrickworkWalk.butterflyVelocity 2 ≤ 1 / 2 ∧
    (∀ ω ∈ fourQubitBrickworkWalk.trajs, ∀ i : Fin 2,
      fourQubitBrickworkWalk.stepWeight i.castSucc ω ≤ 2 + 2 * (i : ℝ)) ∧
    ∀ {lam : ℝ}, 0 ≤ lam →
      Real.logb 3 (fourQubitBrickworkWalk.noisyPauliWeightPre lam)⁻¹ ≤
          shadowNormLog3Bound 2 lam 2 ∧
        Real.logb 3 (fourQubitBrickworkWalk.noiselessPauliWeight /
            (fourQubitBrickworkWalk.noisyPauliWeightPre lam) ^ 2) ≤
          shadowNormLog3Bound 2 (2 * lam) 2 := by
  have hexp := fourQubitBrickworkWalk_expectedFinalWeight
  have hbp : bulkParticleDensity 2 = 96 / 125 := by
    rw [bulkParticleDensity_def, bulkHoleProb_def, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [catalan_zero, catalan_one]
  have hvB : fourQubitBrickworkWalk.butterflyVelocity 2 = 227 / 1296 := by
    rw [PauliWalkEnsemble.butterflyVelocity_def, hexp, hbp]; norm_num
  refine ⟨hexp, hvB, by rw [hvB]; norm_num, by rw [hvB]; norm_num,
    fourQubitBrickworkWalk_step_cone, fun hlam ↦ ?_⟩
  exact ⟨shadowNormLog3_inv_noisyPauliWeightPre_le fourQubitBrickworkWalk (by norm_num) hlam
      (fun ω _ _ i ↦ fourQubitBrickworkWalk_step_cone_all ω i) (by rw [hvB]; norm_num),
    shadowNormLog3_sq_noisyPauliWeightPre_le fourQubitBrickworkWalk (by norm_num) hlam
      (fun ω _ _ i ↦ fourQubitBrickworkWalk_step_cone_all ω i) (by rw [hvB]; norm_num)⟩

end Papers.arxiv_2402_17911
