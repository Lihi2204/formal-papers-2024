module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.LenstraEllipsoidDefs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness and Completeness of the Dyadic Shallow-Cut Ellipsoid Algorithm

This module proves soundness and completeness of `shallowCutEllipsoid` from
`Papers.arxiv_2410_14272.LenstraEllipsoidDefs`, completing the ellipsoid rounding component of
**Theorem 7 (`thm:lenstra`, `main.tex:286-289`)**.

## Main results

* `Papers.arxiv_2410_14272.shallowCutEllipsoid_sound`: every returned `(Qint, cint)` defines a
  positive definite ellipsoid `E(Q, c)` with `(1 / (4 p)) E(Q, c) ⊆ K_{1/2}` and bounded integer
  entries.
* `Papers.arxiv_2410_14272.shallowCutEllipsoid_complete`: whenever `K_{1/2} ⊆ B(0, 2^expR)`
  contains a Euclidean ball `B(y₀, 2^(-expMin))`, `shallowCutEllipsoid` succeeds and
  `K_{1/2} ⊆ E(Q, c)`.
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib Cslib.Complexity Matrix Mathlib.Tactic.Matrix

/-! ### Shared constraint-test and rounding-error lemmas -/

private lemma constraintViolated_false_iff {p S : ℕ} (hp : 1 ≤ p) (hS : 0 < S)
    {Q : List (List ℤ)} {c : List ℤ} (hQ : (toRealMat p S Q).PosDef)
    (ineq : IntegerProgram.Inequality) :
    constraintViolated p S Q c ineq = false ↔
      let aR : Fin p → ℝ := fun j => (ineq.coeffs.getD j.val 0 : ℝ)
      aR ⬝ᵥ toRealVec p S c + (1 / (4 * (p : ℝ))) * Real.sqrt (aR ⬝ᵥ (toRealMat p S Q *ᵥ aR)) ≤
        (ineq.rhs : ℝ) + 1 / 2 := by
  dsimp only
  set aR : Fin p → ℝ := fun j => (ineq.coeffs.getD j.val 0 : ℝ)
  have hS0 : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hac :
      aR ⬝ᵥ toRealVec p S c = ((ListMatrix.dotProduct p ineq.coeffs c : ℤ) : ℝ) / (S : ℝ) := by
    rw [ListMatrix.dotProduct_eq]
    simp only [dotProduct, toRealVec_apply, aR, ofList_apply]
    push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hqa : aR ⬝ᵥ (toRealMat p S Q *ᵥ aR) = (intQuadForm p Q ineq.coeffs : ℝ) / (S : ℝ) :=
    (intQuadForm_eq_real p S hS Q ineq.coeffs).symm
  have hqa_nn : 0 ≤ (intQuadForm p Q ineq.coeffs : ℝ) / (S : ℝ) := by
    rw [← hqa]; simpa using hQ.posSemidef.dotProduct_mulVec_nonneg aR
  have hqa_int_nn : 0 ≤ (intQuadForm p Q ineq.coeffs : ℝ) := by
    have := mul_nonneg hqa_nn hS0.le
    rwa [div_mul_cancel₀ _ hS0.ne'] at this
  rw [constraintViolated_eq]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
  set ac := ListMatrix.dotProduct p ineq.coeffs c
  set slack := (2 * ineq.rhs + 1) * (S : ℤ) - 2 * ac
  set qa := intQuadForm p Q ineq.coeffs
  have hslackR :
      (slack : ℝ) = 2 * (S : ℝ) * ((ineq.rhs : ℝ) + 1 / 2 - aR ⬝ᵥ toRealVec p S c) := by
    dsimp only [slack]; rw [hac]; push_cast; field_simp [hS0.ne']
  have hq_sqrt : Real.sqrt ((qa : ℝ) / (S : ℝ)) = Real.sqrt ((S : ℝ) * (qa : ℝ)) / (S : ℝ) := by
    rw [Real.sqrt_div hqa_int_nn, Real.sqrt_mul hS0.le]
    field_simp [hS0.ne', (Real.sqrt_pos.mpr hS0).ne']
    rw [Real.sq_sqrt hS0.le]
  constructor
  · rintro ⟨hs_nn, hsq⟩
    have hsR : (0 : ℝ) ≤ (slack : ℝ) := by exact_mod_cast hs_nn
    have hsqR : (S : ℝ) * (qa : ℝ) ≤ (4 * (p : ℝ) ^ 2) * (slack : ℝ) ^ 2 := by
      have h' : ((S : ℤ) * qa : ℝ) ≤ ((4 * (p * p : ℕ) : ℤ) * (slack * slack) : ℝ) := by
        exact_mod_cast hsq
      push_cast at h'
      linarith [show (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 by ring,
        show (slack : ℝ) * (slack : ℝ) = (slack : ℝ) ^ 2 by ring]
    have hsqrt : Real.sqrt ((S : ℝ) * (qa : ℝ)) ≤ 2 * (p : ℝ) * (slack : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      linarith [show (2 * (p : ℝ) * (slack : ℝ)) ^ 2 = 4 * (p : ℝ) ^ 2 * (slack : ℝ) ^ 2 by ring]
    rw [hqa, hq_sqrt]
    have hdiv : (1 / (4 * (p : ℝ))) * (Real.sqrt ((S : ℝ) * (qa : ℝ)) / (S : ℝ)) ≤
        (slack : ℝ) / (2 * (S : ℝ)) := by
      calc (1 / (4 * (p : ℝ))) * (Real.sqrt ((S : ℝ) * (qa : ℝ)) / (S : ℝ))
          ≤ (1 / (4 * (p : ℝ))) * ((2 * (p : ℝ) * (slack : ℝ)) / (S : ℝ)) := by gcongr
        _ = (slack : ℝ) / (2 * (S : ℝ)) := by field_simp [hp0.ne', hS0.ne']; ring
    rw [hslackR] at hdiv
    have hcancel : 2 * (S : ℝ) * ((ineq.rhs : ℝ) + 1 / 2 - aR ⬝ᵥ toRealVec p S c) /
        (2 * (S : ℝ)) = (ineq.rhs : ℝ) + 1 / 2 - aR ⬝ᵥ toRealVec p S c := by
      field_simp [hS0.ne']
    linarith
  · intro hle
    have h0 : 0 ≤ (1 / (4 * (p : ℝ))) * Real.sqrt (aR ⬝ᵥ (toRealMat p S Q *ᵥ aR)) := by positivity
    have hsR : 0 ≤ (slack : ℝ) := by rw [hslackR]; nlinarith
    have hs_nn : 0 ≤ slack := by exact_mod_cast hsR
    have hsqrt_le : Real.sqrt ((S : ℝ) * (qa : ℝ)) ≤ 2 * (p : ℝ) * (slack : ℝ) := by
      rw [hqa, hq_sqrt] at hle
      have h1 : Real.sqrt ((S : ℝ) * (qa : ℝ)) / (4 * (p : ℝ) * (S : ℝ)) ≤
          (ineq.rhs : ℝ) + 1 / 2 - aR ⬝ᵥ toRealVec p S c := by
        calc Real.sqrt ((S : ℝ) * (qa : ℝ)) / (4 * (p : ℝ) * (S : ℝ))
            = (1 / (4 * (p : ℝ))) * (Real.sqrt ((S : ℝ) * (qa : ℝ)) / (S : ℝ)) := by
              field_simp [hp0.ne', hS0.ne']
          _ ≤ (ineq.rhs : ℝ) + 1 / 2 - aR ⬝ᵥ toRealVec p S c := by linarith
      rw [div_le_iff₀ (by positivity)] at h1
      rw [hslackR]; linarith
    have hsqR : (S : ℝ) * (qa : ℝ) ≤ 4 * (p : ℝ) ^ 2 * (slack : ℝ) ^ 2 := by
      have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
      rw [Real.mul_self_sqrt (mul_nonneg hS0.le hqa_int_nn)] at h
      linarith [show (2 * (p : ℝ) * (slack : ℝ)) * (2 * (p : ℝ) * (slack : ℝ)) =
        4 * (p : ℝ) ^ 2 * (slack : ℝ) ^ 2 by ring]
    have hsq : (S : ℤ) * qa ≤ (4 * (p * p : ℕ) : ℤ) * (slack * slack) := by
      have : ((S : ℤ) * qa : ℝ) ≤ ((4 * (p * p : ℕ) : ℤ) * (slack * slack) : ℝ) := by
        push_cast; linarith [show (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 by ring,
          show (slack : ℝ) * (slack : ℝ) = (slack : ℝ) ^ 2 by ring]
      exact_mod_cast this
    exact ⟨hs_nn, hsq⟩

/-- Core rounding analysis for one shallow-cut shape update: symmetry, entrywise error `≤ 1 / S`,
positive definiteness, and Loewner lower/upper bounds against `shallowCutShape`. -/
private lemma roundedShape_spec {p S : ℕ} (hp : 2 ≤ p) (hS : 0 < S)
    (Q : List (List ℤ)) (a : List ℤ)
    (hsym : ∀ i j, i < p → j < p → rowEntry Q i j = rowEntry Q j i)
    (hpd : (toRealMat p S Q).PosDef)
    (hDa_pos : 0 < ListMatrix.dotProduct p a (intMatVec p Q a)) :
    let v := intMatVec p Q a
    let Da := ListMatrix.dotProduct p a v
    let p2 := p * p
    let κNum := 32 * p2 + 1
    let κDen := 32 * p2
    let τNum := 16 * p2 - 1
    let τDen := 16 * (p2 - 1)
    let σDen := (p + 1) * (4 * p - 1)
    let qDen := κDen * τDen * σDen * Da.toNat
    let QNew := tabulateTable p p fun i j =>
      let i' := min i j; let j' := max i j
      let rawNum : ℤ := ((κNum * τNum : ℕ) : ℤ) *
        (((σDen : ℤ) * Da) * rowEntry Q i' j' -
          ((6 * p : ℕ) : ℤ) * (v.getD i' 0 * v.getD j' 0))
      intDivPos rawNum qDen + if i = j then ((2 * p : ℕ) : ℤ) else 0
    let aR : Fin p → ℝ := fun j => (a.getD j.val 0 : ℝ)
    let Qex := shallowCutShape (toRealMat p S Q) aR
    let κ : ℝ := 1 + 1 / (32 * (p : ℝ) ^ 2)
    aR ≠ 0 ∧
    IsTableShape p p QNew ∧
    (∀ i j, i < p → j < p → rowEntry QNew i j = rowEntry QNew j i) ∧
    (toRealMat p S QNew).PosDef ∧
    (∀ u : Fin p → ℝ, κ * (u ⬝ᵥ (Qex *ᵥ u)) ≤ u ⬝ᵥ (toRealMat p S QNew *ᵥ u)) ∧
    (∀ u : Fin p → ℝ, u ⬝ᵥ (toRealMat p S QNew *ᵥ u) ≤
      κ * (u ⬝ᵥ (Qex *ᵥ u)) + (3 * (p : ℝ) / (S : ℝ)) * (u ⬝ᵥ u)) := by
  dsimp only
  set v := intMatVec p Q a
  set Da := ListMatrix.dotProduct p a v
  set p2 := p * p
  set κNum := 32 * p2 + 1
  set κDen := 32 * p2
  set τNum := 16 * p2 - 1
  set τDen := 16 * (p2 - 1)
  set σDen := (p + 1) * (4 * p - 1)
  set qDen := κDen * τDen * σDen * Da.toNat
  let fQ : ℕ → ℕ → ℤ := fun i j =>
    let i' := min i j; let j' := max i j
    let rawNum : ℤ := ((κNum * τNum : ℕ) : ℤ) *
      (((σDen : ℤ) * Da) * rowEntry Q i' j' -
        ((6 * p : ℕ) : ℤ) * (v.getD i' 0 * v.getD j' 0))
    intDivPos rawNum qDen + if i = j then ((2 * p : ℕ) : ℤ) else 0
  set QNew := tabulateTable p p fQ
  set QR := toRealMat p S Q
  set aR : Fin p → ℝ := fun j => (a.getD j.val 0 : ℝ)
  set Qex := shallowCutShape QR aR
  set κ : ℝ := 1 + 1 / (32 * (p : ℝ) ^ 2)
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hDa_eq : (Da : ℝ) / (S : ℝ) = aR ⬝ᵥ (QR *ᵥ aR) := intQuadForm_eq_real p S hS Q a
  have ha_ne : aR ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero, dotProduct_zero] at hDa_eq
    have hDaR : (0 : ℝ) < (Da : ℝ) := by exact_mod_cast hDa_pos
    exact (div_pos hDaR hSR).ne' hDa_eq
  have hQex_pd : Qex.PosDef := posDef_shallowCutShape hpd ha_ne (by simpa using hp)
  have hqDen_pos : 0 < qDen := by
    have hp2 : 4 ≤ p2 := by dsimp only [p2]; nlinarith
    have h1 : 0 < κDen := by omega
    have h2 : 0 < τDen := by omega
    have h3 : 0 < σDen := by dsimp only [σDen]; exact Nat.mul_pos (by omega) (by omega)
    have h4 : 0 < Da.toNat := by omega
    positivity
  have hsym' : ∀ i j, i < p → j < p → rowEntry QNew i j = rowEntry QNew j i := by
    intro i j hi hj
    rw [rowEntry_tabulateTable_of_lt _ hi hj, rowEntry_tabulateTable_of_lt _ hj hi]
    dsimp only [fQ]; rw [min_comm i j, max_comm i j]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  have hQnew_symm : (toRealMat p S QNew).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, toRealMat_apply]
    rw [hsym' j.val i.val j.isLt i.isLt]
  set E : Matrix (Fin p) (Fin p) ℝ :=
    toRealMat p S QNew - κ • Qex - ((2 * (p : ℝ)) / (S : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hE_le : ∀ i j : Fin p, |E i j| ≤ 1 / (S : ℝ) := by
    intro i j
    have hi := i.isLt; have hj := j.isLt
    have hent : toRealMat p S QNew i j =
        (intDivPos (((κNum * τNum : ℕ) : ℤ) *
          (((σDen : ℤ) * Da) * rowEntry Q (min i.val j.val) (max i.val j.val) -
            ((6 * p : ℕ) : ℤ) * (v.getD (min i.val j.val) 0 *
              v.getD (max i.val j.val) 0))) qDen : ℝ) / (S : ℝ) +
        (if i = j then (2 * (p : ℝ)) / (S : ℝ) else 0) := by
      simp only [toRealMat_apply, QNew, rowEntry_tabulateTable_of_lt _ hi hj, fQ]
      split_ifs with h1 h2 h2
      · push_cast; rw [add_div]
      · exact absurd (Fin.ext h1) h2
      · exact absurd (congrArg Fin.val h2) h1
      · simp
    have hsym_ij : rowEntry Q (min i.val j.val) (max i.val j.val) = rowEntry Q i.val j.val := by
      rcases le_total i.val j.val with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, hsym j.val i.val hj hi]
    have hv_prod : v.getD (min i.val j.val) 0 * v.getD (max i.val j.val) 0 =
        v.getD i.val 0 * v.getD j.val 0 := by
      rcases le_total i.val j.val with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, mul_comm]
    have hv_eq : ∀ k : Fin p, (v.getD k.val 0 : ℝ) / (S : ℝ) = (QR *ᵥ aR) k := fun k => by
      rw [intMatVec_getD p Q a k.isLt]
      simp only [mulVec, dotProduct, QR, toRealMat_apply, aR]
      push_cast; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hDa_toNat : (Da.toNat : ℝ) = (Da : ℝ) := by
      have : (Da.toNat : ℤ) = Da := Int.toNat_of_nonneg hDa_pos.le
      exact_mod_cast this
    have hexact : ((((κNum * τNum : ℕ) : ℤ) *
        (((σDen : ℤ) * Da) * rowEntry Q (min i.val j.val) (max i.val j.val) -
          ((6 * p : ℕ) : ℤ) * (v.getD (min i.val j.val) 0 *
            v.getD (max i.val j.val) 0)) : ℤ) : ℝ) / ((qDen : ℝ) * (S : ℝ)) =
        (κ • Qex) i j := by
      rw [hsym_ij, hv_prod]
      have hQa_pos : 0 < aR ⬝ᵥ (QR *ᵥ aR) := by simpa using hpd.dotProduct_mulVec_pos ha_ne
      have hDaQ : (Da : ℝ) = (S : ℝ) * (aR ⬝ᵥ (QR *ᵥ aR)) := by
        rw [← hDa_eq]; field_simp [hSR.ne']
      have hvi : (v.getD i.val 0 : ℝ) = (S : ℝ) * (QR *ᵥ aR) i := by
        rw [← hv_eq i]; field_simp [hSR.ne']
      have hvj : (v.getD j.val 0 : ℝ) = (S : ℝ) * (QR *ᵥ aR) j := by
        rw [← hv_eq j]; field_simp [hSR.ne']
      have hQij : (rowEntry Q i.val j.val : ℝ) = (S : ℝ) * QR i j := by
        simp only [QR, toRealMat_apply]; field_simp [hSR.ne']
      have hdd : vecMulVec (shallowCutDir QR aR) (shallowCutDir QR aR) i j =
          ((QR *ᵥ aR) i * (QR *ᵥ aR) j) / (aR ⬝ᵥ (QR *ᵥ aR)) := by
        simp only [vecMulVec_apply, shallowCutDir_eq, Pi.smul_apply, smul_eq_mul]
        field_simp [hQa_pos.ne', (Real.sqrt_pos.mpr hQa_pos).ne']
        rw [Real.sq_sqrt hQa_pos.le]; ring
      have hp2_ge : 1 ≤ p * p := by nlinarith
      have h4p_ge : 1 ≤ 4 * p := by omega
      have hκN : (κNum : ℝ) = 32 * (p : ℝ) ^ 2 + 1 := by dsimp only [κNum, p2]; push_cast; ring
      have hκD : (κDen : ℝ) = 32 * (p : ℝ) ^ 2 := by dsimp only [κDen, p2]; push_cast; ring
      have hτN : (τNum : ℝ) = 16 * (p : ℝ) ^ 2 - 1 := by
        dsimp only [τNum, p2]; rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
      have hτD : (τDen : ℝ) = 16 * ((p : ℝ) ^ 2 - 1) := by
        dsimp only [τDen, p2]; rw [Nat.cast_mul, Nat.cast_sub hp2_ge]; push_cast; ring
      have hσD : (σDen : ℝ) = ((p : ℝ) + 1) * (4 * (p : ℝ) - 1) := by
        dsimp only [σDen]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h4p_ge]; push_cast; ring
      have hqDR : (qDen : ℝ) = (κDen : ℝ) * (τDen : ℝ) * (σDen : ℝ) * (Da : ℝ) := by
        dsimp only [qDen]; push_cast; rw [hDa_toNat]
      have hκ_eq : κ = (κNum : ℝ) / (κDen : ℝ) := by
        rw [hκN, hκD]; dsimp only [κ]; field_simp [show (p : ℝ) ≠ 0 by linarith]
      simp only [Matrix.smul_apply, Qex, shallowCutShape_eq, Fintype.card_fin, Matrix.sub_apply,
        smul_eq_mul, hdd]
      push_cast
      rw [hκ_eq, hqDR, hκN, hκD, hτN, hτD, hσD, hDaQ, hvi, hvj, hQij]
      have hpos1 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
      have hpos2 : (0 : ℝ) < 4 * (p : ℝ) - 1 := by linarith
      have hpos3 : (0 : ℝ) < (p : ℝ) + 1 := by linarith
      have hpos4 : (0 : ℝ) < (p : ℝ) := by linarith
      set A : ℝ := 32 * (p : ℝ) ^ 2
      set B : ℝ := 16 * ((p : ℝ) ^ 2 - 1)
      set C : ℝ := ((p : ℝ) + 1) * (4 * (p : ℝ) - 1)
      set D : ℝ := aR ⬝ᵥ (QR *ᵥ aR)
      have hA : A ≠ 0 := by positivity
      have hB : B ≠ 0 := by positivity
      have hC : C ≠ 0 := by positivity
      have hD : D ≠ 0 := hQa_pos.ne'
      have hden : A * B * C * ((S : ℝ) * D) * (S : ℝ) ≠ 0 := by positivity
      rw [div_eq_iff hden]
      have hRHS : (32 * (p : ℝ) ^ 2 + 1) / A *
          ((16 * (p : ℝ) ^ 2 - 1) / B *
            (QR i j - 6 * (p : ℝ) / C * ((QR *ᵥ aR) i * (QR *ᵥ aR) j / D))) *
          (A * B * C * ((S : ℝ) * D) * (S : ℝ)) =
          (32 * (p : ℝ) ^ 2 + 1) * (16 * (p : ℝ) ^ 2 - 1) *
            (C * ((S : ℝ) * D) * ((S : ℝ) * QR i j) -
              6 * (p : ℝ) * (((S : ℝ) * (QR *ᵥ aR) i) * ((S : ℝ) * (QR *ᵥ aR) j))) := by
        have h1 : (32 * (p : ℝ) ^ 2 + 1) / A * A = 32 * (p : ℝ) ^ 2 + 1 := div_mul_cancel₀ _ hA
        have h2 : (16 * (p : ℝ) ^ 2 - 1) / B * B = 16 * (p : ℝ) ^ 2 - 1 := div_mul_cancel₀ _ hB
        have h3 : 6 * (p : ℝ) / C * C = 6 * (p : ℝ) := div_mul_cancel₀ _ hC
        have h4 : (QR *ᵥ aR) i * (QR *ᵥ aR) j / D * D = (QR *ᵥ aR) i * (QR *ᵥ aR) j :=
          div_mul_cancel₀ _ hD
        calc (32 * (p : ℝ) ^ 2 + 1) / A *
              ((16 * (p : ℝ) ^ 2 - 1) / B *
                (QR i j - 6 * (p : ℝ) / C * ((QR *ᵥ aR) i * (QR *ᵥ aR) j / D))) *
              (A * B * C * ((S : ℝ) * D) * (S : ℝ))
            = ((32 * (p : ℝ) ^ 2 + 1) / A * A) * ((16 * (p : ℝ) ^ 2 - 1) / B * B) *
              (QR i j * (C * ((S : ℝ) * D) * (S : ℝ)) -
                (6 * (p : ℝ) / C * C) * ((QR *ᵥ aR) i * (QR *ᵥ aR) j / D * D) *
                  ((S : ℝ) * (S : ℝ))) := by ring
          _ = (32 * (p : ℝ) ^ 2 + 1) * (16 * (p : ℝ) ^ 2 - 1) *
              (C * ((S : ℝ) * D) * ((S : ℝ) * QR i j) -
                6 * (p : ℝ) * (((S : ℝ) * (QR *ᵥ aR) i) * ((S : ℝ) * (QR *ᵥ aR) j))) := by
              rw [h1, h2, h3, h4]; ring
      rw [hRHS]
    let rawNum : ℤ := (((κNum * τNum : ℕ) : ℤ) *
      (((σDen : ℤ) * Da) * rowEntry Q (min i.val j.val) (max i.val j.val) -
        ((6 * p : ℕ) : ℤ) * (v.getD (min i.val j.val) 0 *
          v.getD (max i.val j.val) 0)))
    have hdiv := intDivPos_real_bounds rawNum hqDen_pos
    have hE_eq : E i j =
        (intDivPos rawNum qDen : ℝ) / (S : ℝ) - (rawNum : ℝ) / ((qDen : ℝ) * (S : ℝ)) := by
      simp only [E, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hent,
        hexact, rawNum]
      split_ifs <;> ring
    rw [hE_eq, abs_le]
    have h1 := (div_lt_div_iff_of_pos_right hSR).mpr hdiv.1
    have h2 := (div_le_div_iff_of_pos_right hSR).mpr hdiv.2
    rw [sub_div, div_div] at h1; rw [div_div] at h2
    constructor <;> linarith
  have hdecomp : toRealMat p S QNew =
      κ • Qex + ((2 * (p : ℝ)) / (S : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ) + E := by
    simp only [E]; abel
  have hlo : ∀ u : Fin p → ℝ, κ * (u ⬝ᵥ (Qex *ᵥ u)) ≤ u ⬝ᵥ (toRealMat p S QNew *ᵥ u) := by
    intro u
    rw [hdecomp, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hEu := abs_quadForm_le_card_mul (div_nonneg zero_le_one hSR.le) hE_le u
    rw [Fintype.card_fin] at hEu
    have hElo := (abs_le.mp hEu).1
    have huu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have hbump : 0 ≤ (p : ℝ) / (S : ℝ) * (u ⬝ᵥ u) := by positivity
    have h1 : (p : ℝ) * (1 / (S : ℝ)) * (u ⬝ᵥ u) = (p : ℝ) / (S : ℝ) * (u ⬝ᵥ u) := by ring
    have h2 : (2 * (p : ℝ) / (S : ℝ)) * (u ⬝ᵥ u) = 2 * ((p : ℝ) / (S : ℝ) * (u ⬝ᵥ u)) := by ring
    linarith
  have hhi : ∀ u : Fin p → ℝ, u ⬝ᵥ (toRealMat p S QNew *ᵥ u) ≤
      κ * (u ⬝ᵥ (Qex *ᵥ u)) + (3 * (p : ℝ) / (S : ℝ)) * (u ⬝ᵥ u) := by
    intro u
    rw [hdecomp, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hEu := abs_quadForm_le_card_mul (div_nonneg zero_le_one hSR.le) hE_le u
    rw [Fintype.card_fin] at hEu
    have hEhi := (abs_le.mp hEu).2
    have h3p : (2 * (p : ℝ) / (S : ℝ)) * (u ⬝ᵥ u) + (p : ℝ) * (1 / (S : ℝ)) * (u ⬝ᵥ u) =
        (3 * (p : ℝ) / (S : ℝ)) * (u ⬝ᵥ u) := by ring
    linarith
  have hQnew_pd : (toRealMat p S QNew).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hQnew_symm, fun u hu => ?_⟩
    have hpos : 0 < u ⬝ᵥ (Qex *ᵥ u) := by
      simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hQex_pd).2 hu
    have hκ_pos : 0 < κ := by positivity
    simpa only [star_trivial] using (mul_pos hκ_pos hpos).trans_le (hlo u)
  exact ⟨ha_ne, isTableShape_tabulateTable _ _ _, hsym', hQnew_pd, hlo, hhi⟩

private lemma ellipsoidInit_inv (inp : EllipsoidInput) (hp : 2 ≤ inp.dim) :
    let p := inp.dim; let S := 2 ^ ellipsoidPrec inp; let st := ellipsoidInit inp
    IsTableShape p p st.shape ∧
    (∀ i j, i < p → j < p → rowEntry st.shape i j = rowEntry st.shape j i) ∧
    toRealMat p S st.shape = (((2 : ℝ) ^ inp.expR) ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) ∧
    toRealVec p S st.center = 0 ∧
    (toRealMat p S st.shape).PosDef ∧
    st.center.length = p ∧
    (∀ row ∈ st.shape, ∀ z ∈ row, z.natAbs ≤ 2 ^ ellipsoidBoundExp inp) ∧
    (∀ z ∈ st.center, z.natAbs ≤ 2 ^ ellipsoidBoundExp inp) := by
  simp only [ellipsoidInit_shape, ellipsoidInit_center]
  set p := inp.dim; set S := 2 ^ ellipsoidPrec inp
  have hsym0 : ∀ i j, i < p → j < p →
      rowEntry (tabulateTable p p fun i j =>
        if i = j then ((2 ^ (ellipsoidPrec inp + 2 * inp.expR) : ℕ) : ℤ) else 0) i j =
      rowEntry (tabulateTable p p fun i j =>
        if i = j then ((2 ^ (ellipsoidPrec inp + 2 * inp.expR) : ℕ) : ℤ) else 0) j i := by
    intro i j hi hj
    rw [rowEntry_tabulateTable_of_lt _ hi hj, rowEntry_tabulateTable_of_lt _ hj hi]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  have hmat0 : toRealMat p S (tabulateTable p p fun i j =>
        if i = j then ((2 ^ (ellipsoidPrec inp + 2 * inp.expR) : ℕ) : ℤ) else 0) =
      (((2 : ℝ) ^ inp.expR) ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext i j
    simp only [toRealMat_apply, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs with h1 h2 h2
    · dsimp only [S]
      rw [Int.cast_natCast, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ (by positivity), mul_comm 2 inp.expR, pow_mul, mul_one]
    · exact absurd (Fin.ext h1) h2
    · exact absurd (congrArg Fin.val h2) h1
    · simp only [Int.cast_zero, zero_div, mul_zero]
  have hvec0 : toRealVec p S (List.replicate p 0) = 0 := by
    ext i
    simp only [toRealVec_apply, List.getD_eq_getElem?_getD, List.getElem?_replicate, i.isLt,
      ↓reduceIte,
      Option.getD_some, Int.cast_zero, zero_div, Pi.zero_apply]
  have hpd0 : (toRealMat p S (tabulateTable p p fun i j =>
        if i = j then ((2 ^ (ellipsoidPrec inp + 2 * inp.expR) : ℕ) : ℤ) else 0)).PosDef := by
    rw [hmat0]; exact PosDef.sq_smul_one (by positivity)
  refine ⟨isTableShape_tabulateTable _ _ _, hsym0, hmat0, hvec0, hpd0, by simp, ?_, ?_⟩
  · intro row hrow z hz
    obtain ⟨i, j, hi, hj, rfl⟩ := exists_rowEntry_eq_of_mem hrow hz
    rw [length_tabulateTable] at hi; rw [length_of_mem_tabulateTable hrow] at hj
    rw [rowEntry_tabulateTable_of_lt _ hi hj]
    split_ifs
    · rw [Int.natAbs_natCast]
      exact Nat.pow_le_pow_right (by omega)
        (by simp only [ellipsoidBoundExp_eq, ellipsoidW_eq]; omega)
    · simp
  · intro z hz; obtain ⟨rfl⟩ := (List.mem_replicate.mp hz).2; simp

private lemma ellipsoid_found_implies_inactive (inp : EllipsoidInput) (k : ℕ) :
    let st := (ellipsoidStep (mkEllipsoidParams inp))^[k] (ellipsoidInit inp)
    st.found = true → st.active = false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ellipsoidStep_eq]
    dsimp only
    split_ifs with ha
    · exact ih
    · cases (mkEllipsoidParams inp).constraints.find? _ with
      | none => intro _; rfl
      | some _ => dsimp only; split_ifs <;> intro h <;> cases h

/-! ### Soundness theorem -/

/-- **Soundness of `shallowCutEllipsoid`**: whenever `shallowCutEllipsoid inp = some (Qint, cint)`
with `2 ≤ inp.dim`, `Q = Qint / S` is symmetric positive definite, every entry of `Qint` and `cint`
has magnitude at most `2 ^ ellipsoidBoundExp inp`, and the shrunk ellipsoid `(1 / (4 p)) E(Q, c)`
lies inside the fattened polytope `K_{1/2}`. -/
theorem shallowCutEllipsoid_sound (inp : EllipsoidInput) (hp : 2 ≤ inp.dim)
    {Qint : List (List ℤ)} {cint : List ℤ}
    (hres : shallowCutEllipsoid inp = some (Qint, cint)) :
    IsTableShape inp.dim inp.dim Qint ∧
    cint.length = inp.dim ∧
    (∀ row ∈ Qint, ∀ z ∈ row, z.natAbs ≤ 2 ^ ellipsoidBoundExp inp) ∧
    (∀ z ∈ cint, z.natAbs ≤ 2 ^ ellipsoidBoundExp inp) ∧
    (toRealMat inp.dim (2 ^ ellipsoidPrec inp) Qint).PosDef ∧
    ∀ x : Fin inp.dim → ℝ,
      (x - toRealVec inp.dim (2 ^ ellipsoidPrec inp) cint) ⬝ᵥ
        ((toRealMat inp.dim (2 ^ ellipsoidPrec inp) Qint)⁻¹ *ᵥ
          (x - toRealVec inp.dim (2 ^ ellipsoidPrec inp) cint)) ≤
        1 / (16 * (inp.dim : ℝ) ^ 2) →
      x ∈ fattenedPolytope inp.dim inp.constraints := by
  set p := inp.dim
  set S := 2 ^ ellipsoidPrec inp
  have hS_pos : 0 < S := Nat.two_pow_pos _
  have hInv : ∀ k : ℕ,
      let st := (ellipsoidStep (mkEllipsoidParams inp))^[k] (ellipsoidInit inp)
      IsTableShape p p st.shape ∧
      (∀ i j, i < p → j < p → rowEntry st.shape i j = rowEntry st.shape j i) ∧
      (toRealMat p S st.shape).PosDef ∧
      st.center.length = p ∧
      (∀ row ∈ st.shape, ∀ z ∈ row, z.natAbs ≤ 2 ^ ellipsoidBoundExp inp) ∧
      (∀ z ∈ st.center, z.natAbs ≤ 2 ^ ellipsoidBoundExp inp) ∧
      (st.found = true → ∀ ineq ∈ inp.constraints,
        constraintViolated p S st.shape st.center ineq = false) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨hsh, hsym, _, _, hpd, hlen, hbdQ, hbdC⟩ := ellipsoidInit_inv inp hp
      exact ⟨hsh, hsym, hpd, hlen, hbdQ, hbdC, fun h => by simp at h⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hsh, hsym, hpd, hlen, hbdQ, hbdC, hfound⟩ := ih
      set st := (ellipsoidStep (mkEllipsoidParams inp))^[k] (ellipsoidInit inp)
      dsimp only [ellipsoidStep_eq, mkEllipsoidParams_dim, mkEllipsoidParams_constraints,
        mkEllipsoidParams_scale, mkEllipsoidParams_minQuad, mkEllipsoidParams_maxEntry]
      split_ifs with hact
      · exact ⟨hsh, hsym, hpd, hlen, hbdQ, hbdC, hfound⟩
      · cases hfind : inp.constraints.find? (constraintViolated p S st.shape st.center) with
        | none =>
          dsimp only
          refine ⟨hsh, hsym, hpd, hlen, hbdQ, hbdC, fun _ ineq hineq => ?_⟩
          exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind ineq hineq)
        | some ineq =>
          dsimp only
          split_ifs with hg hok
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg hok
            have hrs := roundedShape_spec hp hS_pos st.shape ineq.coeffs hsym hpd hg.2
            obtain ⟨_, hsh', hsym', hpd', _, _⟩ := hrs
            refine ⟨hsh', hsym', hpd', by rw [List.length_map, List.length_range], ?_, ?_,
              fun hf => by cases hf⟩
            · intro row hrow z hz
              exact decide_eq_true_eq.mp (List.all_eq_true.mp
                (List.all_eq_true.mp hok.1 row hrow) z hz)
            · intro z hz
              exact decide_eq_true_eq.mp (List.all_eq_true.mp hok.2 z hz)
          · exact ⟨hsh, hsym, hpd, hlen, hbdQ, hbdC, fun hf => by cases hf⟩
          · exact ⟨hsh, hsym, hpd, hlen, hbdQ, hbdC, fun hf => by cases hf⟩
  rw [shallowCutEllipsoid_eq] at hres
  dsimp only at hres
  split_ifs at hres with hfinal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres)
  obtain ⟨hsh, _, hpd, hlen, hbdQ, hbdC, hfound⟩ := hInv (ellipsoidSteps inp)
  have hall := hfound hfinal
  refine ⟨hsh, hlen, hbdQ, hbdC, hpd, fun x hx ineq hineq => ?_⟩
  have hnv := (constraintViolated_false_iff (by omega) hS_pos hpd ineq).mp (hall ineq hineq)
  set Q := toRealMat p S _
  set c := toRealVec p S _
  set aR : Fin p → ℝ := fun j => (ineq.coeffs.getD j.val 0 : ℝ)
  set y : Fin p → ℝ := c + (4 * (p : ℝ)) • (x - c)
  have hy_sub : y - c = (4 * (p : ℝ)) • (x - c) := by simp [y]
  have hyE : y ∈ ellipsoid Q c := by
    rw [mem_ellipsoid, hy_sub, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    calc 4 * (p : ℝ) * (4 * (p : ℝ) * ((x - c) ⬝ᵥ (Q⁻¹ *ᵥ (x - c))))
        = (16 * (p : ℝ) ^ 2) * ((x - c) ⬝ᵥ (Q⁻¹ *ᵥ (x - c))) := by ring
      _ ≤ (16 * (p : ℝ) ^ 2) * (1 / (16 * (p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 := by field_simp [hpR.ne']
  have hsup := dotProduct_sub_le_sqrt_of_mem_ellipsoid hpd hyE aR
  rw [hy_sub, dotProduct_smul, smul_eq_mul] at hsup
  have hax : aR ⬝ᵥ (x - c) ≤ (1 / (4 * (p : ℝ))) * Real.sqrt (aR ⬝ᵥ (Q *ᵥ aR)) := by
    have hp4 : (0 : ℝ) < 4 * (p : ℝ) := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hp4]; linarith
  have hlin : aR ⬝ᵥ x = aR ⬝ᵥ c + aR ⬝ᵥ (x - c) := by rw [dotProduct_sub]; ring
  change aR ⬝ᵥ x ≤ (ineq.rhs : ℝ) + 1 / 2
  linarith

/-! ### Completeness theorem -/

private lemma roundedCenter_coord_err {p S : ℕ} (hp : 2 ≤ p) (hS : 0 < S)
    {Q : List (List ℤ)} {c a : List ℤ}
    (hpd : (toRealMat p S Q).PosDef)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hDa_pos : 0 < ListMatrix.dotProduct p a (intMatVec p Q a))
    (haQ_ge : r₀ ^ 2 ≤ (fun j : Fin p => (a.getD j.val 0 : ℝ)) ⬝ᵥ
      (toRealMat p S Q *ᵥ fun j => (a.getD j.val 0 : ℝ)))
    (htr_ge : r₀ ^ 2 ≤ (toRealMat p S Q).trace) :
    let v := intMatVec p Q a
    let Da := ListMatrix.dotProduct p a v
    let s := natSqrtFloor (Da.toNat * S) + 1
    let cNew := (List.range p).map fun i =>
      c.getD i 0 - intDivPos (3 * (S : ℤ) * v.getD i 0) (4 * (p + 1) * s)
    let aR : Fin p → ℝ := fun j => (a.getD j.val 0 : ℝ)
    ∀ i : Fin p,
      |toRealVec p S cNew i - shallowCutCenter (toRealMat p S Q) (toRealVec p S c) aR i| ≤
        2 * Real.sqrt (toRealMat p S Q).trace / ((S : ℝ) * r₀) := by
  intro v Da s cNew aR i
  set QR := toRealMat p S Q
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hDa_eq : (Da : ℝ) / (S : ℝ) = aR ⬝ᵥ (QR *ᵥ aR) := intQuadForm_eq_real p S hS Q a
  have hQa_pos : 0 < aR ⬝ᵥ (QR *ᵥ aR) := (sq_pos_of_pos hr₀).trans_le haQ_ge
  have hDa_toNat : (Da.toNat : ℝ) = (Da : ℝ) := by
    have : (Da.toNat : ℤ) = Da := Int.toNat_of_nonneg hDa_pos.le
    exact_mod_cast this
  have hDaS_eq : ((Da.toNat * S : ℕ) : ℝ) = (S : ℝ) ^ 2 * (aR ⬝ᵥ (QR *ᵥ aR)) := by
    rw [Nat.cast_mul, hDa_toNat, ← hDa_eq]; field_simp [hSR.ne']
  have hsqrt_spec := natSqrtFloor_spec (Da.toNat * S)
  have hs_gt : (S : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)) < (s : ℝ) := by
    have h1 : ((Da.toNat * S : ℕ) : ℝ) < ((s : ℕ) : ℝ) ^ 2 := by
      have h' : ((Da.toNat * S : ℕ) : ℝ) < ((s * s : ℕ) : ℝ) := by exact_mod_cast hsqrt_spec.2
      simpa [sq] using h'
    rw [hDaS_eq, show (S : ℝ) ^ 2 * (aR ⬝ᵥ (QR *ᵥ aR)) =
      ((S : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))) ^ 2 by rw [mul_pow, Real.sq_sqrt hQa_pos.le]] at h1
    exact (le_abs_self _).trans_lt ((sq_lt_sq.mp h1).trans_eq (abs_of_nonneg (by positivity)))
  have hs_le : (s : ℝ) - 1 ≤ (S : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)) := by
    have h1 : ((natSqrtFloor (Da.toNat * S) : ℕ) : ℝ) ^ 2 ≤ ((Da.toNat * S : ℕ) : ℝ) := by
      have h' : ((natSqrtFloor (Da.toNat * S) * natSqrtFloor (Da.toNat * S) : ℕ) : ℝ) ≤
          ((Da.toNat * S : ℕ) : ℝ) := by exact_mod_cast hsqrt_spec.1
      simpa [sq] using h'
    rw [hDaS_eq, show (S : ℝ) ^ 2 * (aR ⬝ᵥ (QR *ᵥ aR)) =
      ((S : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))) ^ 2 by rw [mul_pow, Real.sq_sqrt hQa_pos.le]] at h1
    have hs1 : (s : ℝ) - 1 = (natSqrtFloor (Da.toNat * S) : ℝ) := by
      dsimp only [s]; push_cast; ring
    rw [hs1]
    exact (le_abs_self _).trans ((sq_le_sq.mp h1).trans_eq (abs_of_nonneg (by positivity)))
  have hs_pos : 0 < 4 * (p + 1) * s := by positivity
  have hdiv := intDivPos_real_bounds (3 * (S : ℤ) * v.getD i.val 0) hs_pos
  have hci : toRealVec p S cNew i =
      toRealVec p S c i -
        (intDivPos (3 * (S : ℤ) * v.getD i.val 0) (4 * (p + 1) * s) : ℝ) / (S : ℝ) := by
    simp only [toRealVec_apply, cNew, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
    push_cast; rw [sub_div]
  have hcex_i : shallowCutCenter QR (toRealVec p S c) aR i =
      toRealVec p S c i -
        (3 / (4 * ((p : ℝ) + 1))) * ((QR *ᵥ aR) i / Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))) := by
    simp only [shallowCutCenter_eq, shallowCutDir_eq, Fintype.card_fin, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  have hvi_eq : (v.getD i.val 0 : ℝ) = (S : ℝ) * (QR *ᵥ aR) i := by
    rw [intMatVec_getD p Q a i.isLt]
    simp only [mulVec, dotProduct, QR, toRealMat_apply, aR]
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by field_simp [hSR.ne']
  have hQa_i_le : |(QR *ᵥ aR) i| ≤ Real.sqrt QR.trace * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)) := by
    have hcs := hpd.star_dotProduct_mulVec_mul_le (Pi.single i (1 : ℝ)) aR
    simp only [star_trivial, dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcs
    have hQi_le : QR i i ≤ QR.trace := by
      rw [Matrix.trace]
      exact Finset.single_le_sum (fun l _ => (posDef_diag_pos hpd l).le) (Finset.mem_univ i)
    have hsq : ((QR *ᵥ aR) i) ^ 2 ≤ QR.trace * (aR ⬝ᵥ (QR *ᵥ aR)) := by
      calc ((QR *ᵥ aR) i) ^ 2
          = (∑ x : Fin p, QR i x * aR x) * (∑ x : Fin p, QR i x * aR x) := by
            simp [mulVec, dotProduct, sq]
        _ ≤ QR i i * (aR ⬝ᵥ (QR *ᵥ aR)) := hcs
        _ ≤ QR.trace * (aR ⬝ᵥ (QR *ᵥ aR)) := mul_le_mul_of_nonneg_right hQi_le hQa_pos.le
    rw [← Real.sqrt_mul (by linarith [sq_nonneg r₀] : 0 ≤ QR.trace)]
    exact Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hsq)
  have hterm1 : |(intDivPos (3 * (S : ℤ) * v.getD i.val 0) (4 * (p + 1) * s) : ℝ) / (S : ℝ) -
      (3 * (S : ℝ) * (QR *ᵥ aR) i) / (4 * ((p : ℝ) + 1) * (s : ℝ))| ≤ 1 / (S : ℝ) := by
    have heq : (3 * (S : ℝ) * (QR *ᵥ aR) i) / (4 * ((p : ℝ) + 1) * (s : ℝ)) =
        ((3 * (S : ℤ) * v.getD i.val 0 : ℤ) : ℝ) /
          (((4 * (p + 1) * s : ℕ) : ℝ) * (S : ℝ)) := by
      push_cast; rw [hvi_eq]
      field_simp [hSR.ne', show (s : ℝ) ≠ 0 by positivity, show (p : ℝ) + 1 ≠ 0 by positivity]
    rw [heq, abs_le]
    have h1 := (div_lt_div_iff_of_pos_right hSR).mpr hdiv.1
    have h2 := (div_le_div_iff_of_pos_right hSR).mpr hdiv.2
    rw [sub_div, div_div] at h1; rw [div_div] at h2
    constructor <;> linarith
  have hterm2 : |(3 * (S : ℝ) * (QR *ᵥ aR) i) / (4 * ((p : ℝ) + 1) * (s : ℝ)) -
      (3 / (4 * ((p : ℝ) + 1))) * ((QR *ᵥ aR) i / Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)))| ≤
      Real.sqrt QR.trace / ((S : ℝ) * r₀) := by
    have hsqrt_pos : 0 < Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)) := Real.sqrt_pos.mpr hQa_pos
    have hsR_pos : 0 < (s : ℝ) := by positivity
    have hfactor : (3 * (S : ℝ) * (QR *ᵥ aR) i) / (4 * ((p : ℝ) + 1) * (s : ℝ)) -
        (3 / (4 * ((p : ℝ) + 1))) * ((QR *ᵥ aR) i / Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))) =
        -(3 / (4 * ((p : ℝ) + 1))) * (QR *ᵥ aR) i *
          (((s : ℝ) - (S : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))) /
            ((s : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)))) := by
      field_simp [hsR_pos.ne', hsqrt_pos.ne', show (p : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [hfactor, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 3 / (4 * ((p : ℝ) + 1)))]
    have hnum_le : |(s : ℝ) - (S : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hden_ge : (S : ℝ) * (aR ⬝ᵥ (QR *ᵥ aR)) ≤ (s : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)) := by
      have := mul_le_mul_of_nonneg_right hs_gt.le hsqrt_pos.le
      rwa [mul_assoc, Real.mul_self_sqrt hQa_pos.le] at this
    have hfrac_le : |((s : ℝ) - (S : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))) /
        ((s : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)))| ≤ 1 / ((S : ℝ) * (aR ⬝ᵥ (QR *ᵥ aR))) := by
      rw [abs_div, abs_of_pos (mul_pos hsR_pos hsqrt_pos)]
      calc |(s : ℝ) - (S : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))| /
            ((s : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)))
          ≤ 1 / ((s : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))) := by gcongr
        _ ≤ 1 / ((S : ℝ) * (aR ⬝ᵥ (QR *ᵥ aR))) :=
            one_div_le_one_div_of_le (mul_pos hSR hQa_pos) hden_ge
    have hc3 : 3 / (4 * ((p : ℝ) + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hsq_r0 : r₀ ≤ Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)) := by
      rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_le_sqrt haQ_ge
    calc 3 / (4 * ((p : ℝ) + 1)) * |(QR *ᵥ aR) i| *
          |((s : ℝ) - (S : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))) /
            ((s : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)))|
        ≤ 1 * (Real.sqrt QR.trace * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))) *
          (1 / ((S : ℝ) * (aR ⬝ᵥ (QR *ᵥ aR)))) := by
          have h1 := mul_le_mul hc3 hQa_i_le (abs_nonneg _) zero_le_one
          exact mul_le_mul h1 hfrac_le (abs_nonneg _) (by positivity)
      _ = Real.sqrt QR.trace / ((S : ℝ) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR))) := by
          field_simp [hSR.ne', hQa_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hQa_pos.le]
      _ ≤ Real.sqrt QR.trace / ((S : ℝ) * r₀) := by gcongr
  have h1_le : 1 / (S : ℝ) ≤ Real.sqrt QR.trace / ((S : ℝ) * r₀) := by
    have h1 : r₀ ≤ Real.sqrt QR.trace := by
      rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_le_sqrt htr_ge
    calc 1 / (S : ℝ) = r₀ / ((S : ℝ) * r₀) := by field_simp [hSR.ne', hr₀.ne']
      _ ≤ Real.sqrt QR.trace / ((S : ℝ) * r₀) := by gcongr
  have hdiff : toRealVec p S cNew i - shallowCutCenter QR (toRealVec p S c) aR i =
      -((intDivPos (3 * (S : ℤ) * v.getD i.val 0) (4 * (p + 1) * s) : ℝ) / (S : ℝ) -
        (3 * (S : ℝ) * (QR *ᵥ aR) i) / (4 * ((p : ℝ) + 1) * (s : ℝ))) -
      ((3 * (S : ℝ) * (QR *ᵥ aR) i) / (4 * ((p : ℝ) + 1) * (s : ℝ)) -
        (3 / (4 * ((p : ℝ) + 1))) * ((QR *ᵥ aR) i / Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)))) := by
    rw [hci, hcex_i]; ring
  calc |toRealVec p S cNew i - shallowCutCenter QR (toRealVec p S c) aR i|
      ≤ |-((intDivPos (3 * (S : ℤ) * v.getD i.val 0) (4 * (p + 1) * s) : ℝ) / (S : ℝ) -
          (3 * (S : ℝ) * (QR *ᵥ aR) i) / (4 * ((p : ℝ) + 1) * (s : ℝ)))| +
        |(3 * (S : ℝ) * (QR *ᵥ aR) i) / (4 * ((p : ℝ) + 1) * (s : ℝ)) -
          (3 / (4 * ((p : ℝ) + 1))) * ((QR *ᵥ aR) i / Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)))| := by
        rw [hdiff]; exact abs_sub _ _
    _ ≤ 1 / (S : ℝ) + Real.sqrt QR.trace / ((S : ℝ) * r₀) := by rw [abs_neg]; linarith
    _ ≤ 2 * Real.sqrt QR.trace / ((S : ℝ) * r₀) := by
        have h2 : 2 * Real.sqrt QR.trace / ((S : ℝ) * r₀) =
            Real.sqrt QR.trace / ((S : ℝ) * r₀) + Real.sqrt QR.trace / ((S : ℝ) * r₀) := by ring
        linarith

/-- **Completeness of `shallowCutEllipsoid`**: if `2 ≤ inp.dim`, `K_{1/2} ⊆ B(0, 2^expR)`, and
`B(y₀, 2^(-expMin)) ⊆ K_{1/2}`, then `shallowCutEllipsoid inp` succeeds with some `(Qint, cint)`
such that `K_{1/2} ⊆ E(Qint / S, cint / S)`. -/
theorem shallowCutEllipsoid_complete (inp : EllipsoidInput) (hp : 2 ≤ inp.dim)
    (houter : ∀ x ∈ fattenedPolytope inp.dim inp.constraints,
      x ⬝ᵥ x ≤ ((2 : ℝ) ^ inp.expR) ^ 2)
    {y₀ : Fin inp.dim → ℝ}
    (hinner : {x | (x - y₀) ⬝ᵥ (x - y₀) ≤ ((2 : ℝ) ^ inp.expMin)⁻¹ ^ 2} ⊆
      fattenedPolytope inp.dim inp.constraints) :
    ∃ Qint cint, shallowCutEllipsoid inp = some (Qint, cint) ∧
      fattenedPolytope inp.dim inp.constraints ⊆
        ellipsoid (toRealMat inp.dim (2 ^ ellipsoidPrec inp) Qint)
          (toRealVec inp.dim (2 ^ ellipsoidPrec inp) cint) := by
  let p := inp.dim
  let W := ellipsoidW inp
  let q := ellipsoidPrec inp
  let S := 2 ^ q
  let N := ellipsoidSteps inp
  let par := mkEllipsoidParams inp
  let R : ℝ := (2 : ℝ) ^ inp.expR
  let r₀ : ℝ := ((2 : ℝ) ^ inp.expMin)⁻¹
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hS_pos : 0 < S := Nat.two_pow_pos _
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have hR_pos : 0 < R := by positivity
  have hr₀_pos : 0 < r₀ := by positivity
  have hLoop : ∀ k ≤ N,
      let st := (ellipsoidStep par)^[k] (ellipsoidInit inp)
      (∀ i j, i < p → j < p → rowEntry st.shape i j = rowEntry st.shape j i) ∧
      (toRealMat p S st.shape).PosDef ∧
      fattenedPolytope p inp.constraints ⊆
        ellipsoid (toRealMat p S st.shape) (toRealVec p S st.center) ∧
      (st.found = true ∨
        (st.active = true ∧
          (toRealMat p S st.shape).det ≤ Real.exp (-(k : ℝ) / (16 * (p : ℝ))) * R ^ (2 * p) ∧
          (toRealMat p S st.shape).trace ≤
            Real.exp (3 * (k : ℝ) / (2 * (p : ℝ) ^ 2)) * ((p : ℝ) * R ^ 2))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Function.iterate_zero_apply]
      obtain ⟨_, hsym0, hmat0, hvec0, hpd0, _, _, _⟩ := ellipsoidInit_inv inp hp
      refine ⟨hsym0, hpd0, ?_,
        Or.inr ⟨by simp only [ellipsoidInit_active, decide_eq_true_eq]; exact hp,
        ?_, ?_⟩⟩
      · intro x hx
        rw [hmat0, hvec0, ellipsoid_sq_smul_one hR_pos.ne']
        simpa only [Set.mem_ofPred_eq, sub_zero] using houter x hx
      · rw [hmat0, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul]
        dsimp only [R]; simp
      · rw [hmat0, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
        dsimp only [R]; simp [mul_comm]
    | succ k ih =>
      intro hkN
      obtain ⟨hsym, hpd, hsub, hst⟩ := ih (Nat.le_of_succ_le hkN)
      rw [Function.iterate_succ_apply']
      set st := (ellipsoidStep par)^[k] (ellipsoidInit inp)
      rcases hst with hfound | ⟨hact, hdet, htr⟩
      · have hactF : st.active = false := ellipsoid_found_implies_inactive inp k hfound
        have heq : ellipsoidStep par st = st := by simp [ellipsoidStep_eq, hactF]
        rw [heq]; exact ⟨hsym, hpd, hsub, Or.inl hfound⟩
      · cases hfind : inp.constraints.find? (constraintViolated p S st.shape st.center) with
        | none =>
          have hstep : ellipsoidStep par st = { st with active := false, found := true } := by
            rw [ellipsoidStep_eq]
            simp only [par, mkEllipsoidParams_dim, mkEllipsoidParams_constraints,
              mkEllipsoidParams_scale, mkEllipsoidParams_minQuad, mkEllipsoidParams_maxEntry]
            simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            change (match inp.constraints.find? (constraintViolated p S st.shape st.center) with
              | none => { st with active := false, found := true }
              | some _ => _) = _
            rw [hfind]
          rw [hstep]
          exact ⟨hsym, hpd, hsub, Or.inl rfl⟩
        | some ineq =>
          have hviol : constraintViolated p S st.shape st.center ineq = true :=
            List.find?_some hfind
          have hineq_mem : ineq ∈ inp.constraints := List.mem_of_find?_eq_some hfind
          set Q := toRealMat p S st.shape
          set c := toRealVec p S st.center
          set a := ineq.coeffs
          set aR : Fin p → ℝ := fun j => (a.getD j.val 0 : ℝ)
          set v := intMatVec p st.shape a
          set Da := ListMatrix.dotProduct p a v
          have hball_Q : ∀ u : Fin p → ℝ, r₀ ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u) :=
            posDef_quadForm_ge_of_ball_subset hpd hr₀_pos (hinner.trans hsub)
          have ha_ne : aR ≠ 0 := by
            intro h0
            have hy₀_mem : y₀ ∈ fattenedPolytope p inp.constraints :=
              hinner (by rw [Set.mem_ofPred_eq, sub_self, dotProduct_zero]; exact sq_nonneg r₀)
            have hineq_y := hy₀_mem ineq hineq_mem
            have hsum0 : ∑ j : Fin p, (a.getD j.val 0 : ℝ) * y₀ j = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have h0j : (a.getD j.val 0 : ℝ) = 0 := by simpa [aR] using congrFun h0 j
                rw [h0j, zero_mul]
            rw [hsum0] at hineq_y
            have hnv : constraintViolated p S st.shape st.center ineq = false := by
              rw [constraintViolated_false_iff (by omega) hS_pos hpd ineq]
              change aR ⬝ᵥ c + (1 / (4 * (p : ℝ))) * Real.sqrt (aR ⬝ᵥ (Q *ᵥ aR)) ≤
                (ineq.rhs : ℝ) + 1 / 2
              rw [h0]; simp; linarith
            rw [hnv] at hviol; cases hviol
          have ha_norm1 : (1 : ℝ) ≤ aR ⬝ᵥ aR := by
            have hex : ∃ j : Fin p, a.getD j.val 0 ≠ 0 := by
              by_contra hall; push Not at hall
              apply ha_ne; funext j; simp only [aR, hall j, Int.cast_zero, Pi.zero_apply]
            obtain ⟨j₀, hj₀⟩ := hex
            have h1 : (1 : ℝ) ≤ (aR j₀) * (aR j₀) := by
              have h1z : (1 : ℤ) ≤ (a.getD j₀.val 0) * (a.getD j₀.val 0) := by
                rcases lt_or_gt_of_ne hj₀ with h | h <;> nlinarith only [h]
              dsimp only [aR]
              exact_mod_cast h1z
            exact h1.trans (Finset.single_le_sum (fun j _ => mul_self_nonneg (aR j))
              (Finset.mem_univ j₀))
          have hDa_eq : (Da : ℝ) / (S : ℝ) = aR ⬝ᵥ (Q *ᵥ aR) :=
            intQuadForm_eq_real p S hS_pos st.shape a
          have haQ_ge : r₀ ^ 2 ≤ aR ⬝ᵥ (Q *ᵥ aR) := by
            have := hball_Q aR; nlinarith only [this, ha_norm1, sq_nonneg r₀]
          have hDa_ge_min : (par.minQuad : ℤ) ≤ Da := by
            have hq_ge : 2 * inp.expMin ≤ q := by
              simp only [q, ellipsoidPrec_eq, ellipsoidW_eq]; omega
            have hminR : (par.minQuad : ℝ) = (S : ℝ) * r₀ ^ 2 := by
              simp only [par, mkEllipsoidParams_minQuad, S, r₀]
              rw [inv_pow, ← pow_mul, mul_comm inp.expMin 2, Nat.cast_pow, Nat.cast_pow,
                Nat.cast_ofNat]
              have hsub_add : (2 : ℝ) ^ (q - 2 * inp.expMin) * (2 : ℝ) ^ (2 * inp.expMin) =
                  (2 : ℝ) ^ q := by rw [← pow_add, Nat.sub_add_cancel hq_ge]
              field_simp [show (2 : ℝ) ^ (2 * inp.expMin) ≠ 0 by positivity]
              exact hsub_add
            have hDaR : (par.minQuad : ℝ) ≤ (Da : ℝ) := by
              rw [hminR]
              have := mul_le_mul_of_nonneg_left haQ_ge hSR.le
              rwa [← hDa_eq, mul_div_cancel₀ _ hSR.ne'] at this
            exact_mod_cast hDaR
          have hmin_pos : 0 < par.minQuad := Nat.two_pow_pos _
          have hDa_pos : 0 < Da := by omega
          have hguard : (decide (2 ≤ p) && decide ((par.minQuad : ℤ) ≤ Da) &&
              decide (0 < Da)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hp, hDa_ge_min⟩, hDa_pos⟩
          -- Reuse `roundedShape_spec` and `roundedCenter_coord_err`!
          have hrs := roundedShape_spec hp hS_pos st.shape a hsym hpd hDa_pos
          dsimp only at hrs
          obtain ⟨_, _, hsym', hQnew_pd, hQnew_lo, hQnew_hi_raw⟩ := hrs
          set Qex := shallowCutShape Q aR
          set cex := shallowCutCenter Q c aR
          have hQex_pd : Qex.PosDef := posDef_shallowCutShape hpd ha_ne (by simpa using hp)
          -- `K_{1/2} ⊆ E(Qex, cex)`
          have hsub_ex : fattenedPolytope p inp.constraints ⊆ ellipsoid Qex cex := by
            have hgt : (ineq.rhs : ℝ) + 1 / 2 <
                aR ⬝ᵥ c + (1 / (4 * (p : ℝ))) * Real.sqrt (aR ⬝ᵥ (Q *ᵥ aR)) := by
              by_contra hle; push Not at hle
              have := (constraintViolated_false_iff (by omega) hS_pos hpd ineq).mpr hle
              rw [this] at hviol; cases hviol
            intro x hx
            apply ellipsoid_inter_shallowHalfspace_subset hpd ha_ne (by simpa using hp) c
            refine ⟨hsub hx, ?_⟩
            rw [Set.mem_ofPred_eq, Fintype.card_fin, dotProduct_sub]
            have hx_ineq : aR ⬝ᵥ x ≤ (ineq.rhs : ℝ) + 1 / 2 := hx ineq hineq_mem
            linarith
          have hball_Qex : ∀ u : Fin p → ℝ, r₀ ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Qex *ᵥ u) :=
            posDef_quadForm_ge_of_ball_subset hQex_pd hr₀_pos (hinner.trans hsub_ex)
          -- Upper Loewner bound `QnewR ≼ (1 + 3/(64 p²)) Qex`
          have hprec_vol : 3 * (p : ℝ) / (S : ℝ) ≤ (1 / (64 * (p : ℝ) ^ 2)) * r₀ ^ 2 := by
            have hpow2 : (p : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * p) := by
              have h3 : p ^ 3 ≤ (2 ^ p) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
              rw [← pow_mul, mul_comm p 3] at h3; exact_mod_cast h3
            have hS_big : (192 : ℝ) * (p : ℝ) ^ 3 ≤ (S : ℝ) * r₀ ^ 2 := by
              have hq_ge : 2 * inp.expMin + 3 * p + 8 ≤ q := by
                simp only [q, ellipsoidPrec_eq, ellipsoidW_eq]; omega
              have hpow_le : (2 : ℝ) ^ (3 * p + 8) ≤ (2 : ℝ) ^ (q - 2 * inp.expMin) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have h192 : (192 : ℝ) * (p : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * p + 8) := by
                rw [pow_add]; norm_num
                nlinarith only [hpow2, show (0 : ℝ) ≤ (p : ℝ) ^ 3 by positivity]
              have hSr : (S : ℝ) * r₀ ^ 2 = (2 : ℝ) ^ (q - 2 * inp.expMin) := by
                dsimp only [S, r₀]
                rw [inv_pow, ← pow_mul, mul_comm inp.expMin 2, Nat.cast_pow, Nat.cast_ofNat]
                have hadd : (2 : ℝ) ^ q = (2 : ℝ) ^ (q - 2 * inp.expMin) *
                    (2 : ℝ) ^ (2 * inp.expMin) := by
                  rw [← pow_add, Nat.sub_add_cancel (by omega)]
                rw [hadd, mul_inv_cancel_right₀ (by positivity)]
              linarith
            rw [div_le_iff₀ hSR]
            calc 3 * (p : ℝ) = (1 / (64 * (p : ℝ) ^ 2)) * (192 * (p : ℝ) ^ 3) := by
                  field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
              _ ≤ (1 / (64 * (p : ℝ) ^ 2)) * ((S : ℝ) * r₀ ^ 2) := by gcongr
              _ = 1 / (64 * (p : ℝ) ^ 2) * r₀ ^ 2 * (S : ℝ) := by ring
          set QNew := tabulateTable p p fun i j =>
            let i' := min i j; let j' := max i j
            let rawNum : ℤ := (((32 * (p * p) + 1) * (16 * (p * p) - 1) : ℕ) : ℤ) *
              (((((p + 1) * (4 * p - 1)) : ℕ) : ℤ) * Da * rowEntry st.shape i' j' -
                ((6 * p : ℕ) : ℤ) * (v.getD i' 0 * v.getD j' 0))
            intDivPos rawNum (32 * (p * p) * (16 * (p * p - 1)) * ((p + 1) * (4 * p - 1)) *
              Da.toNat) + if i = j then ((2 * p : ℕ) : ℤ) else 0
          set s := natSqrtFloor (Da.toNat * S) + 1
          set cNew := (List.range p).map fun i =>
            st.center.getD i 0 - intDivPos (3 * (S : ℤ) * v.getD i 0) (4 * (p + 1) * s)
          set QnewR := toRealMat p S QNew
          set cnewR := toRealVec p S cNew
          have hQnew_hi : ∀ u : Fin p → ℝ,
              u ⬝ᵥ (QnewR *ᵥ u) ≤ (1 + 3 / (64 * (p : ℝ) ^ 2)) * (u ⬝ᵥ (Qex *ᵥ u)) := by
            intro u
            have h1 := hQnew_hi_raw u
            have huu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
            have hle_ball : (3 * (p : ℝ) / (S : ℝ)) * (u ⬝ᵥ u) ≤
                (1 / (64 * (p : ℝ) ^ 2)) * (u ⬝ᵥ (Qex *ᵥ u)) := by
              calc (3 * (p : ℝ) / (S : ℝ)) * (u ⬝ᵥ u)
                  ≤ ((1 / (64 * (p : ℝ) ^ 2)) * r₀ ^ 2) * (u ⬝ᵥ u) :=
                    mul_le_mul_of_nonneg_right hprec_vol huu_nn
                _ = (1 / (64 * (p : ℝ) ^ 2)) * (r₀ ^ 2 * (u ⬝ᵥ u)) := by ring
                _ ≤ (1 / (64 * (p : ℝ) ^ 2)) * (u ⬝ᵥ (Qex *ᵥ u)) :=
                    mul_le_mul_of_nonneg_left (hball_Qex u) (by positivity)
            have hadd : (1 + 1 / (32 * (p : ℝ) ^ 2)) + 1 / (64 * (p : ℝ) ^ 2) =
                1 + 3 / (64 * (p : ℝ) ^ 2) := by
              field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
            have h1' : u ⬝ᵥ (QnewR *ᵥ u) ≤
                (1 + 1 / (32 * (p : ℝ) ^ 2)) * (u ⬝ᵥ (Qex *ᵥ u)) +
                  (3 * (p : ℝ) / (S : ℝ)) * (u ⬝ᵥ u) := h1
            have hdist : ((1 + 1 / (32 * (p : ℝ) ^ 2)) + 1 / (64 * (p : ℝ) ^ 2)) *
                (u ⬝ᵥ (Qex *ᵥ u)) =
                (1 + 1 / (32 * (p : ℝ) ^ 2)) * (u ⬝ᵥ (Qex *ᵥ u)) +
                  (1 / (64 * (p : ℝ) ^ 2)) * (u ⬝ᵥ (Qex *ᵥ u)) := by ring
            rw [← hadd, hdist]; linarith only [h1', hle_ball]
          -- Trace bound on `Q`
          have htr_Q_le : Q.trace ≤ (2 : ℝ) ^ (98 * W + p + 2) := by
            have hk_le : (k : ℝ) ≤ 32 * (p : ℝ) ^ 2 * (W : ℝ) := by
              have hknat : k ≤ 32 * p * p * W := by
                change k + 1 ≤ 32 * p * p * W + 1 at hkN; omega
              have h' : (k : ℝ) ≤ ((32 * p * p * W : ℕ) : ℝ) := by exact_mod_cast hknat
              push_cast at h'
              linarith only [h', show (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 by ring,
                show 32 * (p : ℝ) * (p : ℝ) * (W : ℝ) = 32 * (p : ℝ) ^ 2 * (W : ℝ) by ring]
            have hexp_arg : 3 * (k : ℝ) / (2 * (p : ℝ) ^ 2) ≤ ((48 * W : ℕ) : ℝ) := by
              rw [div_le_iff₀ (by positivity)]; push_cast
              nlinarith only [hk_le, show 0 ≤ (p : ℝ) ^ 2 by positivity]
            have h48 : Real.exp (3 * (k : ℝ) / (2 * (p : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (96 * W) := by
              calc Real.exp (3 * (k : ℝ) / (2 * (p : ℝ) ^ 2))
                  ≤ Real.exp ((48 * W : ℕ) : ℝ) := Real.exp_le_exp.mpr hexp_arg
                _ ≤ (4 : ℝ) ^ (48 * W) := exp_nat_le_four_pow (48 * W)
                _ = (2 : ℝ) ^ (96 * W) := by
                    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; congr 1; omega
            have hp2p : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
            have hR2W : R ^ 2 ≤ (2 : ℝ) ^ (2 * W) := by
              dsimp only [R]; rw [← pow_mul, mul_comm inp.expR 2]
              exact pow_le_pow_right₀ (by norm_num) (by simp only [W, ellipsoidW_eq]; omega)
            calc Q.trace ≤ Real.exp (3 * (k : ℝ) / (2 * (p : ℝ) ^ 2)) * ((p : ℝ) * R ^ 2) := htr
              _ ≤ (2 : ℝ) ^ (96 * W) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 * W)) := by gcongr
              _ = (2 : ℝ) ^ (98 * W + p) := by rw [← pow_add, ← pow_add]; congr 1; omega
              _ ≤ (2 : ℝ) ^ (98 * W + p + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          have htr_Q_ge : r₀ ^ 2 ≤ Q.trace := by
            have h0 : Fin p := ⟨0, by omega⟩
            have h1 := hball_Q (Pi.single h0 1)
            simp only [dotProduct, mulVec, Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one,
              zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
            have hle_tr : Q h0 h0 ≤ Q.trace := by
              rw [Matrix.trace]
              exact Finset.single_le_sum (fun l _ => (posDef_diag_pos hpd l).le)
                (Finset.mem_univ h0)
            exact h1.trans hle_tr
          -- Perturbed center containment via `roundedCenter_coord_err`
          have hc_err := roundedCenter_coord_err hp hS_pos (c := st.center) hpd hr₀_pos hDa_pos
            haQ_ge htr_Q_ge
          have hc_pert : (64 * (p : ℝ) ^ 2 + 1) * ((cnewR - cex) ⬝ᵥ (cnewR - cex)) ≤
              r₀ ^ 2 / (128 * (p : ℝ) ^ 2) := by
            have hdot_le : (cnewR - cex) ⬝ᵥ (cnewR - cex) ≤
                (p : ℝ) * (4 * Q.trace / ((S : ℝ) ^ 2 * r₀ ^ 2)) := by
              calc (cnewR - cex) ⬝ᵥ (cnewR - cex)
                  = ∑ i : Fin p, (cnewR i - cex i) ^ 2 := by simp [dotProduct, sq]
                _ ≤ ∑ _i : Fin p, (2 * Real.sqrt Q.trace / ((S : ℝ) * r₀)) ^ 2 :=
                    Finset.sum_le_sum fun i _ => by
                      rw [← sq_abs]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hc_err i) 2
                _ = (p : ℝ) * (4 * Q.trace / ((S : ℝ) ^ 2 * r₀ ^ 2)) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith [sq_nonneg r₀])]
                    ring
            have hbig : (64 * (p : ℝ) ^ 2 + 1) * ((p : ℝ) * (4 * Q.trace)) *
                (128 * (p : ℝ) ^ 2) ≤ (S : ℝ) ^ 2 * r₀ ^ 4 := by
              have h65 : (64 * (p : ℝ) ^ 2 + 1) * ((p : ℝ) * 4) * (128 * (p : ℝ) ^ 2) ≤
                  (2 : ℝ) ^ (5 * p + 16) := by
                have hp5 : (p : ℝ) ^ 5 ≤ (2 : ℝ) ^ (5 * p) := by
                  have h : p ^ 5 ≤ (2 ^ p) ^ 5 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5
                  rw [← pow_mul, mul_comm p 5] at h; exact_mod_cast h
                have h65p : 64 * (p : ℝ) ^ 2 + 1 ≤ 65 * (p : ℝ) ^ 2 := by nlinarith only [hpR]
                have hprod : (64 * (p : ℝ) ^ 2 + 1) * ((p : ℝ) * 4) * (128 * (p : ℝ) ^ 2) ≤
                    33280 * (p : ℝ) ^ 5 := by
                  have hnn : 0 ≤ ((p : ℝ) * 4) * (128 * (p : ℝ) ^ 2) := by positivity
                  have := mul_le_mul_of_nonneg_right h65p hnn
                  linarith only [this,
                    show 65 * (p : ℝ) ^ 2 * ((p : ℝ) * 4 * (128 * (p : ℝ) ^ 2)) =
                      33280 * (p : ℝ) ^ 5 by ring,
                    show (64 * (p : ℝ) ^ 2 + 1) * ((p : ℝ) * 4) * (128 * (p : ℝ) ^ 2) =
                      (64 * (p : ℝ) ^ 2 + 1) * ((p : ℝ) * 4 * (128 * (p : ℝ) ^ 2)) by ring]
                have h216 : (33280 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
                calc _ ≤ 33280 * (p : ℝ) ^ 5 := hprod
                  _ ≤ (2 : ℝ) ^ 16 * (2 : ℝ) ^ (5 * p) := by gcongr
                  _ = (2 : ℝ) ^ (5 * p + 16) := by rw [← pow_add, add_comm]
              have hSr4 : (S : ℝ) ^ 2 * r₀ ^ 4 = (2 : ℝ) ^ (2 * q - 4 * inp.expMin) := by
                dsimp only [S, r₀]
                have hq4 : 4 * inp.expMin ≤ 2 * q := by
                  simp only [q, ellipsoidPrec_eq, ellipsoidW_eq]; omega
                rw [inv_pow, ← pow_mul, mul_comm inp.expMin 4, Nat.cast_pow, Nat.cast_ofNat,
                  ← pow_mul, mul_comm q 2]
                have hadd : (2 : ℝ) ^ (2 * q) = (2 : ℝ) ^ (2 * q - 4 * inp.expMin) *
                    (2 : ℝ) ^ (4 * inp.expMin) := by
                  rw [← pow_add, Nat.sub_add_cancel hq4]
                rw [hadd, mul_inv_cancel_right₀ (by positivity)]
              rw [hSr4]
              calc (64 * (p : ℝ) ^ 2 + 1) * ((p : ℝ) * (4 * Q.trace)) * (128 * (p : ℝ) ^ 2)
                  = ((64 * (p : ℝ) ^ 2 + 1) * ((p : ℝ) * 4) * (128 * (p : ℝ) ^ 2)) * Q.trace := by
                    ring
                _ ≤ (2 : ℝ) ^ (5 * p + 16) * (2 : ℝ) ^ (98 * W + p + 2) :=
                    mul_le_mul h65 htr_Q_le (by linarith [sq_nonneg r₀]) (by positivity)
                _ = (2 : ℝ) ^ (98 * W + 6 * p + 18) := by rw [← pow_add]; congr 1; omega
                _ ≤ (2 : ℝ) ^ (2 * q - 4 * inp.expMin) :=
                    pow_le_pow_right₀ (by norm_num)
                      (by simp only [q, ellipsoidPrec_eq, W, ellipsoidW_eq]; omega)
            calc (64 * (p : ℝ) ^ 2 + 1) * ((cnewR - cex) ⬝ᵥ (cnewR - cex))
                ≤ (64 * (p : ℝ) ^ 2 + 1) * ((p : ℝ) * (4 * Q.trace / ((S : ℝ) ^ 2 * r₀ ^ 2))) :=
                  mul_le_mul_of_nonneg_left hdot_le (by positivity)
              _ = ((64 * (p : ℝ) ^ 2 + 1) * ((p : ℝ) * (4 * Q.trace))) /
                    ((S : ℝ) ^ 2 * r₀ ^ 2) := by
                  ring
              _ ≤ r₀ ^ 2 / (128 * (p : ℝ) ^ 2) := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  linarith [show (S : ℝ) ^ 2 * r₀ ^ 2 * r₀ ^ 2 = (S : ℝ) ^ 2 * r₀ ^ 4 by ring]
          have hsub_new : fattenedPolytope p inp.constraints ⊆ ellipsoid QnewR cnewR :=
            hsub_ex.trans (ellipsoid_perturbed_subset hp hQex_pd hQnew_pd hr₀_pos
              hQnew_lo hball_Qex hc_pert)
          -- Next determinant & trace bounds
          have hdet_new : QnewR.det ≤
              Real.exp (-((k + 1 : ℕ) : ℝ) / (16 * (p : ℝ))) * R ^ (2 * p) := by
            have h1 := det_perturbed_shallowCut_le hp hpd hQnew_pd ha_ne hQnew_hi
            calc QnewR.det ≤ Real.exp (-1 / (16 * (p : ℝ))) * Q.det := h1
              _ ≤ Real.exp (-1 / (16 * (p : ℝ))) *
                    (Real.exp (-(k : ℝ) / (16 * (p : ℝ))) * R ^ (2 * p)) :=
                  mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le
              _ = Real.exp (-((k + 1 : ℕ) : ℝ) / (16 * (p : ℝ))) * R ^ (2 * p) := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
          have htr_new : QnewR.trace ≤
              Real.exp (3 * ((k + 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2)) * ((p : ℝ) * R ^ 2) := by
            have htr1 : QnewR.trace ≤ (1 + 3 / (64 * (p : ℝ) ^ 2)) * Qex.trace := by
              rw [Matrix.trace, Matrix.trace, Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ => ?_
              have hi := hQnew_hi (Pi.single i 1)
              simpa [dotProduct, mulVec, Pi.single_apply] using hi
            have htr2 := trace_shallowCutShape_le Q aR (by simpa using hp)
            rw [Fintype.card_fin] at htr2
            have hfac : (1 + 3 / (64 * (p : ℝ) ^ 2)) *
                ((16 * (p : ℝ) ^ 2 - 1) / (16 * ((p : ℝ) ^ 2 - 1))) ≤
                1 + 3 / (2 * (p : ℝ) ^ 2) := by
              have htau : (16 * (p : ℝ) ^ 2 - 1) / (16 * ((p : ℝ) ^ 2 - 1)) ≤
                  1 + 5 / (4 * (p : ℝ) ^ 2) := by
                rw [div_le_iff₀ (by nlinarith only [hpR] : 0 < 16 * ((p : ℝ) ^ 2 - 1))]
                have hdiff : (1 + 5 / (4 * (p : ℝ) ^ 2)) * (16 * ((p : ℝ) ^ 2 - 1)) -
                    (16 * (p : ℝ) ^ 2 - 1) = (5 * (p : ℝ) ^ 2 - 20) / ((p : ℝ) ^ 2) := by
                  field_simp [show (p : ℝ) ≠ 0 by linarith only [hpR]]; ring
                linarith only [hdiff, div_nonneg (show (0 : ℝ) ≤ 5 * (p : ℝ) ^ 2 - 20 by
                    nlinarith only [hpR]) (show (0 : ℝ) ≤ (p : ℝ) ^ 2 by positivity)]
              have hprod : (1 + 3 / (64 * (p : ℝ) ^ 2)) * (1 + 5 / (4 * (p : ℝ) ^ 2)) ≤
                  1 + 3 / (2 * (p : ℝ) ^ 2) := by
                have hdiff : (1 + 3 / (2 * (p : ℝ) ^ 2)) -
                    (1 + 3 / (64 * (p : ℝ) ^ 2)) * (1 + 5 / (4 * (p : ℝ) ^ 2)) =
                    (52 * (p : ℝ) ^ 2 - 15) / (256 * (p : ℝ) ^ 4) := by
                  field_simp [show (p : ℝ) ≠ 0 by linarith only [hpR]]; ring
                linarith only [hdiff, div_nonneg (show (0 : ℝ) ≤ 52 * (p : ℝ) ^ 2 - 15 by
                    nlinarith only [hpR]) (show (0 : ℝ) ≤ 256 * (p : ℝ) ^ 4 by positivity)]
              exact (mul_le_mul_of_nonneg_left htau (by positivity)).trans hprod
            have hexp_fac : 1 + 3 / (2 * (p : ℝ) ^ 2) ≤ Real.exp (3 / (2 * (p : ℝ) ^ 2)) := by
              linarith only [Real.add_one_le_exp (3 / (2 * (p : ℝ) ^ 2))]
            have hQtr_nn : 0 ≤ Q.trace := (posDef_diag_pos hpd ⟨0, by omega⟩).le.trans
              (Finset.single_le_sum (fun l _ => (posDef_diag_pos hpd l).le)
                (Finset.mem_univ (⟨0, by omega⟩ : Fin p)))
            calc QnewR.trace
                ≤ (1 + 3 / (64 * (p : ℝ) ^ 2)) *
                    (((16 * (p : ℝ) ^ 2 - 1) / (16 * ((p : ℝ) ^ 2 - 1))) * Q.trace) :=
                  htr1.trans (mul_le_mul_of_nonneg_left htr2 (by positivity))
              _ = ((1 + 3 / (64 * (p : ℝ) ^ 2)) *
                    ((16 * (p : ℝ) ^ 2 - 1) / (16 * ((p : ℝ) ^ 2 - 1)))) * Q.trace := by ring
              _ ≤ Real.exp (3 / (2 * (p : ℝ) ^ 2)) * Q.trace :=
                  mul_le_mul_of_nonneg_right (hfac.trans hexp_fac) hQtr_nn
              _ ≤ Real.exp (3 / (2 * (p : ℝ) ^ 2)) *
                    (Real.exp (3 * (k : ℝ) / (2 * (p : ℝ) ^ 2)) * ((p : ℝ) * R ^ 2)) :=
                  mul_le_mul_of_nonneg_left htr (Real.exp_pos _).le
              _ = Real.exp (3 * ((k + 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2)) * ((p : ℝ) * R ^ 2) := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
          -- Bit-size guard `okQ && okC = true`
          have htr_new_le : QnewR.trace ≤ (2 : ℝ) ^ (98 * W + p + 4) := by
            have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 32 * (p : ℝ) ^ 2 * (W : ℝ) + 1 := by
              have h' : ((k + 1 : ℕ) : ℝ) ≤ ((32 * p * p * W + 1 : ℕ) : ℝ) := by
                exact_mod_cast hkN
              push_cast at h' ⊢
              linarith only [h',
                show 32 * (p : ℝ) * (p : ℝ) * (W : ℝ) = 32 * (p : ℝ) ^ 2 * (W : ℝ) by ring]
            have hexp_arg : 3 * ((k + 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2) ≤
                ((48 * W + 1 : ℕ) : ℝ) := by
              rw [div_le_iff₀ (by positivity)]; push_cast at hk1_le ⊢
              nlinarith only [hk1_le, hpR, show 0 ≤ (p : ℝ) ^ 2 by positivity]
            have h48 : Real.exp (3 * ((k + 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2)) ≤
                (2 : ℝ) ^ (96 * W + 2) := by
              calc Real.exp (3 * ((k + 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2))
                  ≤ Real.exp ((48 * W + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr hexp_arg
                _ ≤ (4 : ℝ) ^ (48 * W + 1) := exp_nat_le_four_pow (48 * W + 1)
                _ = (2 : ℝ) ^ (96 * W + 2) := by
                    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; congr 1; omega
            have hp2p : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
            have hR2W : R ^ 2 ≤ (2 : ℝ) ^ (2 * W) := by
              dsimp only [R]; rw [← pow_mul, mul_comm inp.expR 2]
              exact pow_le_pow_right₀ (by norm_num) (by simp only [W, ellipsoidW_eq]; omega)
            calc QnewR.trace
                ≤ Real.exp (3 * ((k + 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2)) * ((p : ℝ) * R ^ 2) :=
                  htr_new
              _ ≤ (2 : ℝ) ^ (96 * W + 2) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 * W)) := by gcongr
              _ = (2 : ℝ) ^ (98 * W + p + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
              _ ≤ (2 : ℝ) ^ (98 * W + p + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hokQ : (QNew.all fun row => row.all fun z => decide (z.natAbs ≤ par.maxEntry)) =
              true := by
            rw [List.all_eq_true]; intro row hrow; rw [List.all_eq_true]; intro z hz
            rw [decide_eq_true_eq]
            obtain ⟨i, j, hi, hj, rfl⟩ := exists_rowEntry_eq_of_mem hrow hz
            rw [length_tabulateTable] at hi; rw [length_of_mem_tabulateTable hrow] at hj
            have hle := posDef_entry_abs_le_trace hQnew_pd ⟨i, hi⟩ ⟨j, hj⟩
            have hQij : |QnewR ⟨i, hi⟩ ⟨j, hj⟩| = ((rowEntry QNew i j).natAbs : ℝ) / (S : ℝ) := by
              simp only [QnewR, toRealMat_apply, abs_div, abs_of_pos hSR]
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [hQij, div_le_iff₀ hSR] at hle
            have hbound : ((rowEntry QNew i j).natAbs : ℝ) ≤ (2 : ℝ) ^ ellipsoidBoundExp inp := by
              calc ((rowEntry QNew i j).natAbs : ℝ) ≤ QnewR.trace * (S : ℝ) := hle
                _ ≤ (2 : ℝ) ^ (98 * W + p + 4) * (2 : ℝ) ^ q := by
                    dsimp only [S]; rw [Nat.cast_pow, Nat.cast_ofNat]; gcongr
                _ = (2 : ℝ) ^ (q + 98 * W + p + 4) := by rw [← pow_add]; congr 1; omega
                _ ≤ (2 : ℝ) ^ ellipsoidBoundExp inp :=
                    pow_le_pow_right₀ (by norm_num)
                      (by simp only [ellipsoidBoundExp_eq, q, W, p]; omega)
            have : (par.maxEntry : ℝ) = (2 : ℝ) ^ ellipsoidBoundExp inp := by
              simp only [par, mkEllipsoidParams_maxEntry]; push_cast; rfl
            rw [← this] at hbound; exact_mod_cast hbound
          have hokC : (cNew.all fun z => decide (z.natAbs ≤ par.maxEntry)) = true := by
            rw [List.all_eq_true]; intro z hz; rw [decide_eq_true_eq]
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
            rw [List.mem_range] at hi
            have hy₀_mem : y₀ ∈ fattenedPolytope p inp.constraints :=
              hinner (by rw [Set.mem_ofPred_eq, sub_self, dotProduct_zero]; exact sq_nonneg r₀)
            have hy₀_E : y₀ ∈ ellipsoid QnewR cnewR := hsub_new hy₀_mem
            have htr_pos : 0 < QnewR.trace := (posDef_diag_pos hQnew_pd ⟨0, by omega⟩).trans_le
              (Finset.single_le_sum (fun l _ => (posDef_diag_pos hQnew_pd l).le)
                (Finset.mem_univ (⟨0, by omega⟩ : Fin p)))
            have htrI_pd : (QnewR.trace • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
              rw [Matrix.posDef_iff_dotProduct_mulVec]
              refine ⟨?_, fun x hx => ?_⟩
              · ext a b; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
              · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
                obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
                exact mul_pos htr_pos (lt_of_lt_of_le (mul_self_pos.mpr hj)
                  (Finset.single_le_sum (fun l _ => mul_self_nonneg (x l)) (Finset.mem_univ j)))
            have hdiff_sq : (y₀ - cnewR) ⬝ᵥ (y₀ - cnewR) ≤ QnewR.trace := by
              have hinv := posDef_inv_le_inv hQnew_pd htrI_pd
                (fun u => by
                  simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using
                    posDef_quadForm_le_trace hQnew_pd u) (y₀ - cnewR)
              have hsmul : (QnewR.trace • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
                  QnewR.trace⁻¹ • 1 := by
                refine inv_eq_left_inv ?_
                rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ htr_pos.ne', one_smul]
              rw [hsmul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
                inv_mul_le_iff₀ htr_pos] at hinv
              rw [mem_ellipsoid] at hy₀_E
              nlinarith only [hinv, hy₀_E, htr_pos]
            have hy₀_R : y₀ ⬝ᵥ y₀ ≤ R ^ 2 := houter y₀ hy₀_mem
            have hy₀_i : |y₀ ⟨i, hi⟩| ≤ R := by
              have h0 : (y₀ ⟨i, hi⟩) ^ 2 ≤ y₀ ⬝ᵥ y₀ := by
                simpa [sq, dotProduct] using
                  Finset.single_le_sum (fun l _ => mul_self_nonneg (y₀ l))
                    (Finset.mem_univ (⟨i, hi⟩ : Fin p))
              have h1 : (y₀ ⟨i, hi⟩) ^ 2 ≤ R ^ 2 := h0.trans hy₀_R
              exact (sq_le_sq.mp h1).trans_eq (abs_of_pos hR_pos)
            have hdiff_i : |y₀ ⟨i, hi⟩ - cnewR ⟨i, hi⟩| ≤ QnewR.trace + 1 := by
              have h0 : (y₀ ⟨i, hi⟩ - cnewR ⟨i, hi⟩) ^ 2 ≤ (y₀ - cnewR) ⬝ᵥ (y₀ - cnewR) := by
                simpa [sq, dotProduct] using Finset.single_le_sum
                  (fun l _ => mul_self_nonneg ((y₀ - cnewR) l))
                  (Finset.mem_univ (⟨i, hi⟩ : Fin p))
              have h1 : (y₀ ⟨i, hi⟩ - cnewR ⟨i, hi⟩) ^ 2 ≤ QnewR.trace := h0.trans hdiff_sq
              have hsq' : (y₀ ⟨i, hi⟩ - cnewR ⟨i, hi⟩) ^ 2 ≤ (QnewR.trace + 1) ^ 2 := by
                nlinarith only [h1, htr_pos]
              exact (sq_le_sq.mp hsq').trans_eq (abs_of_pos (by linarith only [htr_pos]))
            have hci_abs : |cnewR ⟨i, hi⟩| ≤ (2 : ℝ) ^ (98 * W + p + 6) := by
              have htri : |cnewR ⟨i, hi⟩| ≤ |y₀ ⟨i, hi⟩| + |y₀ ⟨i, hi⟩ - cnewR ⟨i, hi⟩| := by
                simpa using abs_sub (y₀ ⟨i, hi⟩) (y₀ ⟨i, hi⟩ - cnewR ⟨i, hi⟩)
              have hR_le : R ≤ (2 : ℝ) ^ (98 * W + p + 4) := by
                dsimp only [R]
                exact pow_le_pow_right₀ (by norm_num) (by simp only [W, ellipsoidW_eq]; omega)
              have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (98 * W + p + 4) := one_le_pow₀ (by norm_num)
              have hpow6 : (2 : ℝ) ^ (98 * W + p + 6) = 4 * (2 : ℝ) ^ (98 * W + p + 4) := by
                rw [show 98 * W + p + 6 = (98 * W + p + 4) + 2 by omega, pow_add]; ring
              linarith only [htri, hy₀_i, hdiff_i, hR_le, htr_new_le, h1_le, hpow6]
            have hci_eq : |cnewR ⟨i, hi⟩| =
                ((st.center.getD i 0 - intDivPos (3 * (S : ℤ) * v.getD i 0)
                  (4 * (p + 1) * s)).natAbs : ℝ) / (S : ℝ) := by
              simp only [cnewR, toRealVec_apply, cNew, List.getD_eq_getElem?_getD,
                List.getElem?_map,
                List.getElem?_range hi, Option.map_some, Option.getD_some, abs_div, abs_of_pos hSR]
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [hci_eq, div_le_iff₀ hSR] at hci_abs
            have hbound : ((st.center.getD i 0 - intDivPos (3 * (S : ℤ) * v.getD i 0)
                (4 * (p + 1) * s)).natAbs : ℝ) ≤ (2 : ℝ) ^ ellipsoidBoundExp inp := by
              calc _ ≤ (2 : ℝ) ^ (98 * W + p + 6) * (S : ℝ) := hci_abs
                _ = (2 : ℝ) ^ (98 * W + p + 6) * (2 : ℝ) ^ q := by
                    congr 1; dsimp only [S]; rw [Nat.cast_pow, Nat.cast_ofNat]
                _ = (2 : ℝ) ^ (q + 98 * W + p + 6) := by rw [← pow_add]; congr 1; omega
                _ ≤ (2 : ℝ) ^ ellipsoidBoundExp inp :=
                    pow_le_pow_right₀ (by norm_num)
                      (by simp only [ellipsoidBoundExp_eq, q, W, p]; omega)
            have : (par.maxEntry : ℝ) = (2 : ℝ) ^ ellipsoidBoundExp inp := by
              simp only [par, mkEllipsoidParams_maxEntry]; push_cast; rfl
            rw [← this] at hbound; exact_mod_cast hbound
          have hstep : ellipsoidStep par st =
              { active := true, found := false, shape := QNew, center := cNew } := by
            have hokQC : ((QNew.all fun row => row.all fun z =>
                decide (z.natAbs ≤ par.maxEntry)) &&
                (cNew.all fun z => decide (z.natAbs ≤ par.maxEntry))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨hokQ, hokC⟩
            have hp_eq : par.dim = p := rfl
            have hS_eq : par.scale = S := rfl
            have hc_eq : par.constraints = inp.constraints := rfl
            rw [ellipsoidStep_eq]
            simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp_eq, hS_eq, hc_eq,
              hfind]
            have hguard' : (decide (2 ≤ p) && decide ((par.minQuad : ℤ) ≤ Da) &&
                decide (0 < Da)) = true := hguard
            change (if (decide (2 ≤ p) && decide ((par.minQuad : ℤ) ≤ Da) &&
                decide (0 < Da)) = true then
              if ((QNew.all fun row => row.all fun z => decide (z.natAbs ≤ par.maxEntry)) &&
                  (cNew.all fun z => decide (z.natAbs ≤ par.maxEntry))) = true then
                { active := true, found := false, shape := QNew, center := cNew }
              else { st with active := false, found := false }
            else { st with active := false, found := false }) = _
            simp only [hguard', hokQC, ↓reduceIte]
          rw [hstep]
          exact ⟨hsym', hQnew_pd, hsub_new, Or.inr ⟨rfl, hdet_new, htr_new⟩⟩
  obtain ⟨_, hpdN, hsubN, hstN⟩ := hLoop N le_rfl
  set final := (ellipsoidStep par)^[N] (ellipsoidInit inp)
  have hfoundN : final.found = true := by
    rcases hstN with hfound | ⟨_, hdetN, _⟩
    · exact hfound
    · exfalso
      have hdet_ge : r₀ ^ (2 * p) ≤ (toRealMat p S final.shape).det := by
        simpa only [Fintype.card_fin] using
          pow_le_det_of_ball_subset hpdN hr₀_pos (hinner.trans hsubN)
      have harg : (2 * p * W : ℕ) < (N : ℝ) / (16 * (p : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        have hnat : (2 * p * W) * (16 * p) < 32 * p * p * W + 1 := by
          have : (2 * p * W) * (16 * p) = 32 * p * p * W := by ring
          omega
        have hreal : (((2 * p * W) * (16 * p) : ℕ) : ℝ) < ((32 * p * p * W + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa only [N, ellipsoidSteps_eq, Nat.cast_mul, Nat.cast_ofNat] using hreal
      have hexp_lt : Real.exp (-(N : ℝ) / (16 * (p : ℝ))) < ((2 : ℝ) ^ (2 * p * W))⁻¹ := by
        rw [neg_div, Real.exp_neg]
        apply inv_strictAnti₀ (by positivity)
        exact (two_pow_le_exp_nat (2 * p * W)).trans_lt (Real.exp_lt_exp.mpr harg)
      have hR_ratio : ((2 : ℝ) ^ (2 * p * W))⁻¹ * R ^ (2 * p) ≤ r₀ ^ (2 * p) := by
        dsimp only [R, r₀]
        rw [inv_pow, ← pow_mul, ← pow_mul, inv_mul_le_iff₀ (by positivity)]
        have h1 : (2 : ℝ) ^ (2 * p * inp.expR) * (2 : ℝ) ^ (2 * p * inp.expMin) ≤
            (2 : ℝ) ^ (2 * p * W) := by
          rw [← pow_add]
          have hexp : 2 * p * inp.expR + 2 * p * inp.expMin ≤ 2 * p * W := by
            have : 2 * p * inp.expR + 2 * p * inp.expMin = 2 * p * (inp.expR + inp.expMin) := by
              ring
            rw [this]
            exact Nat.mul_le_mul_left _ (by simp only [W, ellipsoidW_eq]; omega)
          exact pow_le_pow_right₀ (by norm_num) hexp
        rw [mul_comm inp.expR (2 * p), mul_comm inp.expMin (2 * p)]
        calc (2 : ℝ) ^ (2 * p * inp.expR)
            = ((2 : ℝ) ^ (2 * p * inp.expR) * (2 : ℝ) ^ (2 * p * inp.expMin)) *
              ((2 : ℝ) ^ (2 * p * inp.expMin))⁻¹ := by
              field_simp [show (2 : ℝ) ^ (2 * p * inp.expMin) ≠ 0 by positivity]
          _ ≤ (2 : ℝ) ^ (2 * p * W) * ((2 : ℝ) ^ (2 * p * inp.expMin))⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      have hlt : Real.exp (-(N : ℝ) / (16 * (p : ℝ))) * R ^ (2 * p) < r₀ ^ (2 * p) :=
        (mul_lt_mul_of_pos_right hexp_lt (by positivity)).trans_le hR_ratio
      linarith
  refine ⟨final.shape, final.center, ?_, hsubN⟩
  simp [shallowCutEllipsoid_eq, final, par, N, hfoundN]

end Papers.arxiv_2410_14272
