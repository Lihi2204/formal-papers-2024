module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.MainTheorem
public import Papers.arxiv_2410_13053.PowerConeInvariant
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Section 5: Other Applications of O-Minimality (Propositions 14, 15, 16)

This module formalizes Section 5 of Karimov (`arXiv:2410.13053`, `main.tex:925–993`):

1. **Proposition 14 (`thm:last-sec-invariants`, `main.tex:940–949`)**:
   * `prop_invariants_part1`: `M^n · S ∩ T ≠ ∅ ↔ D^n · S ∩ C^{-n} · T ≠ ∅` for all `n`.
   * `computeInvariantDichotomyThreshold`, `prop_invariants_part2`: computes `N : ℕ` separating the
     eventual-intersection case (i) from the eventual-disjointness case (ii).
   * `prop_invariants_part3_sufficiency`: repaired sufficiency theorem — under trajectory safety
     (`∀ n, Disjoint (M^n · S) T`) and condition (ii), there exists a semialgebraic (hence
     `ℝ_exp`-definable) separating invariant `ℐ`.
   * `prop_invariants_literal_part3_false` & `prop_invariants_ii_without_safety_false`: Case-2
     disproofs of the literal biconditional on `main.tex:947` (both with `(i)` as printed and with
     `(ii)` lacking initial-step safety).
2. **Proposition 15 (`thm:rsp-inv`, `main.tex:955–963`)**:
   * `prop_rsp_inv` and `prop_rsp_inv_of_realAlg`: every positive instance of the Robust Safety
     Problem (`∃ ε > 0, ∀ n, Disjoint (M^n · B(S, ε)) T`) admits a semialgebraic separating
     invariant.
   * `prop_rsp_inv_converse_false`: 1D counterexample showing the converse fails (`main.tex:963`).
   * `prop_rsp_inv_nondegenerate_witness`: unconditional 2D joint-hypothesis witness.
3. **Proposition 16 (`thm:edon`, `main.tex:974–983`)**:
   * `visitFrequency`, `prop_edon_first_eq`: exact step-`k` equivalence and equality of
     finite-horizon visit frequencies.
   * `prop_edon_main_false_one_dim` & `prop_edon_main_false_circle_orbit`: Case-2 disproofs of the
     literal measure equality on `main.tex:982` (both 1D and non-degenerate 3D infinite circular
     orbit), showing `μ = 0` while `ν(L ∩ (𝒟 · s)) = 1` for every probability measure `ν` on
     `𝒟 · s`.

## Main definitions

* `Papers.arxiv_2410_13053.computeInvariantDichotomyThreshold`: computable threshold `N` for
  Proposition 14(2).
* `Papers.arxiv_2410_13053.visitFrequency`: finite-horizon visit frequency of `(M^k s)` in `T`.

## Main results

* `Papers.arxiv_2410_13053.prop_invariants_part1`: Proposition 14(1).
* `Papers.arxiv_2410_13053.prop_invariants_part2`: Proposition 14(2).
* `Papers.arxiv_2410_13053.prop_invariants_part3_sufficiency`: repaired sufficiency for
  Proposition 14(3).
* `Papers.arxiv_2410_13053.prop_invariants_literal_part3_false`: Case-2 disproof of the literal
  Proposition 14(3) statement (`main.tex:947`).
* `Papers.arxiv_2410_13053.prop_rsp_inv`: Proposition 15.
* `Papers.arxiv_2410_13053.prop_rsp_inv_converse_false`: 1D counterexample to the converse of
  Proposition 15 (`main.tex:963`).
* `Papers.arxiv_2410_13053.prop_edon_first_eq`: Proposition 16 frequency identity.
* `Papers.arxiv_2410_13053.prop_edon_main_false_circle_orbit`: non-degenerate 3D infinite-orbit
  Case-2 disproof of Proposition 16 (`main.tex:982`).
-/

namespace Papers.arxiv_2410_13053

open Filter FirstOrder FirstOrder.Language Set
open scoped Topology ENNReal Matrix

public section

/-! ### Proposition 14 (`thm:last-sec-invariants`): Separating invariants -/

/-- **Proposition 14(1) (`thm:last-sec-invariants`, `main.tex:945`)**: For all `n ∈ ℕ`,
`M^n · S` intersects `T` iff `D^n · S` intersects `C^{-n} · T`. -/
theorem prop_invariants_part1 {d : ℕ} {M C D : Matrix (Fin d) (Fin d) ℝ}
    (hCD : IsDecomposition M C D) (S T : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    (matImage (M ^ n) S ∩ T).Nonempty ↔
      (matImage (D ^ n) S ∩ matPreimage (C ^ n) T).Nonempty :=
  nonempty_inter_matImage_pow_iff hCD.2.2.1 hCD.2.2.2 S T n

/-- Computable `langOR` formula on `Fin (0 + 1 + m)` encoding `(𝒟 · S) ∩ Z_n ≠ ∅`, where `Z_n`
is defined by `φZn(y, n, ρ^n)`. -/
def intersectsRotSetFormula {d m : ℕ} (φ𝒟 : langOR.Formula (Fin (d * d)))
    (φS : langOR.Formula (Fin d)) (φZn : langOR.Formula (Fin (d + 1 + m))) :
    langOR.Formula (Fin (0 + 1 + m)) :=
  let K := d * d + d + d
  let N := K + (0 + 1 + m)
  let Amat := orMatVar (n := N) d 0 (by omega)
  let xVec := orVecVar (n := N) d (d * d) (by omega)
  let yVec := orVecVar (n := N) d (d * d + d) (by omega)
  let embA : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  let embS : Fin d → Fin N := fun i ↦ ⟨d * d + i.val, by omega⟩
  let embZn : Fin (d + 1 + m) → Fin N := fun idx ↦
    if idx.val < d then ⟨d * d + d + idx.val, by omega⟩
    else ⟨K + (idx.val - d), by omega⟩
  orExistsMany K (orAnd (orRelabel embA φ𝒟)
    (orAnd (orRelabel embS φS)
      (orAnd (orVecEq yVec (orMatMulVec Amat xVec)) (orRelabel embZn φZn))))

private theorem realizeOR_intersectsRotSetFormula {d m : ℕ}
    {φ𝒟 : langOR.Formula (Fin (d * d))} {𝒟 : Set (Matrix (Fin d) (Fin d) ℝ)}
    (h𝒟 : RepresentsMatrixSet φ𝒟 𝒟)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : RepresentsSet φS S)
    {φZn : langOR.Formula (Fin (d + 1 + m))} {ρ : Fin m → ℝ}
    {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hZ : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Z n ↔ RealizeOR φZn (evalExpArg x.ofLp n ρ))
    (n : ℕ) :
    RealizeOR (intersectsRotSetFormula φ𝒟 φS φZn) (evalExpArg (Fin.elim0 : Fin 0 → ℝ) n ρ) ↔
      (matSetImage 𝒟 S ∩ Z n).Nonempty := by
  set K := d * d + d + d
  set N := K + (0 + 1 + m)
  simp only [intersectsRotSetFormula, realizeOR_orExistsMany, realizeOR_orAnd,
    realizeOR_orRelabel, realizeOR_orVecEq, realizeVecTerm_orMatMulVec]
  constructor
  · rintro ⟨w, hAw, hxS, hy_eq, hyZ⟩
    let A : Matrix (Fin d) (Fin d) ℝ :=
      realizeMatTerm (orMatVar (n := N) d 0 (by omega)) (Fin.addCases w (evalExpArg Fin.elim0 n ρ))
    have hA_flat : (Fin.addCases w (evalExpArg Fin.elim0 n ρ) ∘
        fun k : Fin (d * d) ↦ (⟨k.val, by omega⟩ : Fin N)) = flattenMatrix A := by
      ext k
      simp only [Function.comp_apply, flattenMatrix_apply, A]
      rw [realizeMatTerm_orMatVar]
      congr 1; apply Fin.ext; dsimp only
      rw [Nat.zero_add, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hA_flat] at hAw
    let x : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d) (by omega))
        (Fin.addCases w (evalExpArg Fin.elim0 n ρ)))
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega))
        (Fin.addCases w (evalExpArg Fin.elim0 n ρ)))
    have hS_arg : (Fin.addCases w (evalExpArg Fin.elim0 n ρ) ∘
        fun i : Fin d ↦ (⟨d * d + i.val, by omega⟩ : Fin N)) = x.ofLp := by
      ext i
      change _ = realizeVecTerm (orVecVar (n := N) d (d * d) (by omega))
        (Fin.addCases w (evalExpArg Fin.elim0 n ρ)) i
      rw [realizeVecTerm_orVecVar]; rfl
    rw [hS_arg] at hxS
    have hZn_arg : (Fin.addCases w (evalExpArg Fin.elim0 n ρ) ∘ fun idx : Fin (d + 1 + m) ↦
        if idx.val < d then (⟨d * d + d + idx.val, by omega⟩ : Fin N)
        else ⟨K + (idx.val - d), by omega⟩) = evalExpArg y.ofLp n ρ := by
      ext idx
      simp only [Function.comp_apply]
      split_ifs with h1
      · rw [evalExpArg_lt _ _ _ h1]
        change _ = realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega))
          (Fin.addCases w (evalExpArg Fin.elim0 n ρ)) ⟨idx.val, h1⟩
        rw [realizeVecTerm_orVecVar]
      · have hidx : (⟨K + (idx.val - d), by omega⟩ : Fin N) =
            Fin.natAdd K (⟨idx.val - d, by omega⟩ : Fin (0 + 1 + m)) := by
          apply Fin.ext; dsimp
        rw [hidx, Fin.addCases_right]
        by_cases hEq : idx.val = d
        · rw [evalExpArg_eq _ _ _ (by dsimp; omega), evalExpArg_eq _ _ _ hEq]
        · rw [evalExpArg_gt _ _ _ (by dsimp; omega), evalExpArg_gt _ _ _ (by omega)]
          congr 2
    rw [hZn_arg] at hyZ
    refine ⟨y, mem_matSetImage.mpr ⟨A, (h𝒟 A).mp hAw, x, (hS x).mp hxS, ?_⟩, (hZ n y).mpr hyZ⟩
    ext i; exact (congrFun hy_eq i).symm
  · rintro ⟨y, hy_img, hyZn⟩
    rw [mem_matSetImage] at hy_img
    obtain ⟨A, hA_mem, x, hx_mem, hy_eq⟩ := hy_img
    let w : Fin K → ℝ := fun idx ↦
      if h1 : idx.val < d * d then flattenMatrix A ⟨idx.val, h1⟩
      else if h2 : idx.val < d * d + d then x.ofLp ⟨idx.val - d * d, by omega⟩
      else y.ofLp ⟨idx.val - (d * d + d), by omega⟩
    have hleft : ∀ (t : ℕ) (ht : t < K),
        Fin.addCases w (evalExpArg Fin.elim0 n ρ) ⟨t, by omega⟩ = w ⟨t, ht⟩ := fun t ht ↦ by
      have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd (0 + 1 + m) ⟨t, ht⟩ := rfl
      rw [hidx, Fin.addCases_left]
    have hwA : realizeMatTerm (orMatVar (n := N) d 0 (by omega))
        (Fin.addCases w (evalExpArg Fin.elim0 n ρ)) = A := by
      ext a b
      rw [realizeMatTerm_orMatVar]
      have hlt := (finProdFinEquiv (a, b)).isLt
      rw [hleft _ (by omega)]
      simp only [w, Nat.zero_add, hlt, ↓reduceDIte]
      have hfin : (⟨(finProdFinEquiv (a, b)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (a, b) :=
        rfl
      rw [hfin, flattenMatrix_finProdFinEquiv]
    have hwX : realizeVecTerm (orVecVar (n := N) d (d * d) (by omega))
        (Fin.addCases w (evalExpArg Fin.elim0 n ρ)) = x.ofLp := by
      ext i
      rw [realizeVecTerm_orVecVar, hleft _ (by omega)]
      have h1 : ¬(d * d + i.val < d * d) := by omega
      have h2 : d * d + i.val < d * d + d := by omega
      simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hwY : realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega))
        (Fin.addCases w (evalExpArg Fin.elim0 n ρ)) = y.ofLp := by
      ext i
      rw [realizeVecTerm_orVecVar, hleft _ (by omega)]
      have h1 : ¬(d * d + d + i.val < d * d) := by omega
      have h2 : ¬(d * d + d + i.val < d * d + d) := by omega
      simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · have hA_flat : (Fin.addCases w (evalExpArg Fin.elim0 n ρ) ∘
          fun k : Fin (d * d) ↦ (⟨k.val, by omega⟩ : Fin N)) = flattenMatrix A := by
        ext k; rw [Function.comp_apply, hleft _ (by omega)]; simp only [w, k.isLt, ↓reduceDIte]
      rw [hA_flat]; exact (h𝒟 A).mpr hA_mem
    · have hS_arg : (Fin.addCases w (evalExpArg Fin.elim0 n ρ) ∘
          fun i : Fin d ↦ (⟨d * d + i.val, by omega⟩ : Fin N)) = x.ofLp := by
        ext i; have := congrFun hwX i; rw [realizeVecTerm_orVecVar] at this; exact this
      rw [hS_arg]; exact (hS x).mpr hx_mem
    · rw [hwA, hwX, hwY, ← hy_eq]; rfl
    · have hZn_arg : (Fin.addCases w (evalExpArg Fin.elim0 n ρ) ∘ fun idx : Fin (d + 1 + m) ↦
          if idx.val < d then (⟨d * d + d + idx.val, by omega⟩ : Fin N)
          else ⟨K + (idx.val - d), by omega⟩) = evalExpArg y.ofLp n ρ := by
        ext idx
        simp only [Function.comp_apply]
        split_ifs with h1
        · rw [evalExpArg_lt _ _ _ h1]
          have := congrFun hwY ⟨idx.val, h1⟩
          rw [realizeVecTerm_orVecVar] at this; exact this
        · have hidx : (⟨K + (idx.val - d), by omega⟩ : Fin N) =
              Fin.natAdd K (⟨idx.val - d, by omega⟩ : Fin (0 + 1 + m)) := by
            apply Fin.ext; dsimp
          rw [hidx, Fin.addCases_right]
          by_cases hEq : idx.val = d
          · rw [evalExpArg_eq _ _ _ (by dsimp; omega), evalExpArg_eq _ _ _ hEq]
          · rw [evalExpArg_gt _ _ _ (by dsimp; omega), evalExpArg_gt _ _ _ (by omega)]
            congr 2
      rw [hZn_arg]; exact (hZ n y).mp hyZn

/-- **Proposition 14(2) (computable threshold)**: Given representations of `(C, D, S, T)`,
computes `N : ℕ` beyond which `(𝒟 · S) ∩ (C^{-n} · T)` has constant emptiness/nonemptiness. -/
def computeInvariantDichotomyThreshold {d : ℕ}
    (φC φD : Fin d → Fin d → langOR.Formula (Fin 1))
    (φS φT : langOR.Formula (Fin d)) : ℕ :=
  let φ𝒟 := computeRotationClosure φD
  let φZn := computeScalingPreimageFormula φC φT
  let φρ := extractScalingPosEigInv φC (scalingPosEigCount φC)
  computeEventualThreshold (intersectsRotSetFormula φ𝒟 φS φZn) φρ Fin.elim0

/-- **Proposition 14(2) (`thm:last-sec-invariants`, `main.tex:946`)**: For
`N = computeInvariantDichotomyThreshold φC φD φS φT`, either
(i) for all `n ≥ N`, `(𝒟 · S) ∩ (C^{-n} · T)` is nonempty, or
(ii) for all `n ≥ N`, `𝒟 · S` is disjoint from `C^{-n} · T`. -/
theorem prop_invariants_part2 {d : ℕ}
    {φC φD : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M C D : Matrix (Fin d) (Fin d) ℝ} (hCD : IsDecomposition M C D)
    (hC : RepresentsMatrix φC C) (hD : RepresentsMatrix φD D)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : RepresentsSet φS S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))} (hT : RepresentsSet φT T) :
    let N := computeInvariantDichotomyThreshold φC φD φS φT
    (∀ n ≥ N, (matSetImage (rotClosure D) S ∩ matPreimage (C ^ n) T).Nonempty) ∨
      (∀ n ≥ N, Disjoint (matSetImage (rotClosure D) S) (matPreimage (C ^ n) T)) := by
  have h𝒟 := computeRotationClosure_spec hD hCD.2.1
  obtain ⟨ρ, _, hρ_pos, _, hrep_inv, hZn⟩ := computeScalingPreimageFormula_spec hC hCD.1 hT
  let φ := intersectsRotSetFormula (computeRotationClosure φD) φS
    (computeScalingPreimageFormula φC φT)
  let φρ := extractScalingPosEigInv φC (scalingPosEigCount φC)
  have hcast : (fun i : Fin 0 ↦ ((Fin.elim0 i : ℚ) : ℝ)) = Fin.elim0 := by
    ext i; exact Fin.elim0 i
  dsimp only
  by_cases hT_ev : RealizeOR (computeEventualTrue φ φρ) (fun i : Fin 0 ↦ ((Fin.elim0 i : ℚ) : ℝ))
  · left
    intro n hn
    have h1 := (computeEventualThreshold_iff φ hrep_inv (fun j ↦ inv_pos.mpr (hρ_pos j))
      Fin.elim0 hn).mpr hT_ev
    rw [hcast, realizeOR_intersectsRotSetFormula h𝒟 hS hZn] at h1
    exact h1
  · right
    intro n hn
    have h1 : ¬ RealizeOR φ (evalExpArg (fun i : Fin 0 ↦ ((Fin.elim0 i : ℚ) : ℝ)) n
        (fun j ↦ (ρ j)⁻¹)) := by
      rw [computeEventualThreshold_iff φ hrep_inv (fun j ↦ inv_pos.mpr (hρ_pos j)) Fin.elim0 hn]
      exact hT_ev
    rw [hcast, realizeOR_intersectsRotSetFormula h𝒟 hS hZn, Set.not_nonempty_iff_eq_empty,
      ← Set.disjoint_iff_inter_eq_empty] at h1
    exact h1

/-- **Repaired sufficiency for Proposition 14(3) (`thm:last-sec-invariants`)**: Under trajectory
safety (`∀ n, Disjoint (M^n · S) T`) and eventual disjointness of `𝒟 · S` from `C^{-n} · T`
(condition (ii)), there exists a parameter-free semialgebraic (and hence `ℝ_exp`-definable)
invariant `ℐ` of `M` separating `S` from `T`. -/
theorem prop_invariants_part3_sufficiency {d : ℕ} {M C D : Matrix (Fin d) (Fin d) ℝ}
    (hCD : IsDecomposition M C D) (hC_alg : IsRealAlgMatrix C) (hD_alg : IsRealAlgMatrix D)
    {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hS_semi : IsSemialgebraicZero S) (hT_semi : IsSemialgebraicZero T)
    (hsafe : ∀ n : ℕ, Disjoint (matImage (M ^ n) S) T)
    (hii : ∃ N : ℕ, ∀ n ≥ N, Disjoint (matSetImage (rotClosure D) S) (matPreimage (C ^ n) T)) :
    ∃ ℐ : Set (EuclideanSpace ℝ (Fin d)),
      IsSemialgebraicZero ℐ ∧ IsExpDefinable ℐ ∧ SeparatesInvariant M S T ℐ := by
  obtain ⟨ℐ, hℐ_semi, hℐ_sep⟩ :=
    exists_semialgebraic_separating_invariant hCD hC_alg hD_alg hS_semi hT_semi hsafe hii
  exact ⟨ℐ, hℐ_semi, hℐ_semi.isExpDefinable, hℐ_sep⟩

/-- Helper: the 1×1 identity matrix is both scaling and rotation. -/
private theorem isDecomposition_one_dim_one :
    IsDecomposition (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 := by
  have hspec : ∀ μ ∈ spectrum ℂ ((1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal), μ = 1 := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    have hdet : (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) μ -
        (1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal).det = μ - 1 := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hdet] at hμ
    exact sub_eq_zero.mp hμ
  refine ⟨fun μ hμ ↦ by rw [hspec μ hμ]; simp, ⟨?_, fun μ hμ ↦ by rw [hspec μ hμ]; simp⟩,
    by simp, by simp⟩
  rw [Matrix.isComplexificationDiagonalizable_iff]
  refine ⟨1, fun _ ↦ (1 : ℂ), ?_⟩
  ext i j; fin_cases i; fin_cases j; simp

/-- **Case-2 disproof of the literal Proposition 14(3) statement (`main.tex:947`)**: For `d = 1`,
`M = C = D = 1`, `S = {0}`, `T = {0}`, all standing hypotheses of Proposition 14 hold, condition
(i) (`∀ n ≥ 0, (𝒟 · S ∩ C^{-n} · T).Nonempty`) holds, yet no separating invariant exists (neither
`ℝ_exp`-definable nor arbitrary) because `0 ∈ S ∩ T`. -/
theorem prop_invariants_literal_part3_false :
    ∃ (d : ℕ) (M C D : Matrix (Fin d) (Fin d) ℝ) (S T : Set (EuclideanSpace ℝ (Fin d))),
      IsDecomposition M C D ∧ IsRealAlgMatrix M ∧ IsRealAlgMatrix C ∧ IsRealAlgMatrix D ∧
      S.Nonempty ∧ Bornology.IsBounded S ∧ IsSemialgebraicZero S ∧ IsSemialgebraicZero T ∧
      IsLimitShape (fun n ↦ matPreimage (C ^ n) T)
        (kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T)) ∧
      (∀ n : ℕ, (matSetImage (rotClosure D) S ∩ matPreimage (C ^ n) T).Nonempty) ∧
      ¬ (∃ ℐ : Set (EuclideanSpace ℝ (Fin d)), IsExpDefinable ℐ ∧ SeparatesInvariant M S T ℐ) := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let s₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 0)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {s₀}
  have halg : IsRealAlgMatrix M := fun i j ↦ by
    fin_cases i; fin_cases j; change IsAlgebraic ℚ (1 : ℝ); exact isAlgebraic_one
  have hS_semi : IsSemialgebraicZero S := by
    refine ⟨orEq (orFreeVar 0) orZero, fun x ↦ ?_⟩
    simp only [realizeOR_orEq, realizeTermOR_orFreeVar, realizeTermOR_orZero, S,
      Set.mem_singleton_iff]
    constructor
    · intro h0; ext i; fin_cases i; exact h0
    · intro hx; rw [hx]
  have hpre : ∀ n : ℕ, matPreimage (M ^ n) S = S := fun n ↦ by
    ext x
    simp only [mem_matPreimage, M, one_pow]
    have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) x = x := by ext i; simp
    rw [h1]
  have hlim_eq : kuratowskiLimsup (fun n ↦ matPreimage (M ^ n) S) = S := by
    ext x
    rw [mem_kuratowskiLimsup_iff]
    simp only [hpre, S, Set.mem_singleton_iff, exists_eq_left]
    constructor
    · intro h
      by_contra hne
      obtain ⟨_, _, hlt⟩ := h (dist x s₀) (dist_pos.mpr hne) 0
      exact lt_irrefl _ hlt
    · rintro rfl ε hε N
      exact ⟨N, le_rfl, by simpa using hε⟩
  have hL : IsLimitShape (fun n ↦ matPreimage (M ^ n) S)
      (kuratowskiLimsup (fun n ↦ matPreimage (M ^ n) S)) := by
    refine ⟨?_, rfl⟩
    ext x
    rw [hlim_eq]
    change x ∈ S ↔ Filter.Tendsto (fun n ↦ Metric.infEDist x (matPreimage (M ^ n) S))
      Filter.atTop (𝓝 0)
    rw [tendsto_infEDist_zero_iff]
    simp only [hpre, S, Set.mem_singleton_iff, exists_eq_left]
    constructor
    · rintro rfl ε hε; exact ⟨0, fun _ _ ↦ by simpa using hε⟩
    · intro h
      by_contra hne
      obtain ⟨N, hN⟩ := h (dist x s₀) (dist_pos.mpr hne)
      exact lt_irrefl _ (hN N le_rfl)
  have hcond_i : ∀ n : ℕ, (matSetImage (rotClosure M) S ∩ matPreimage (M ^ n) S).Nonempty := by
    intro n
    refine ⟨s₀, ?_, ?_⟩
    · rw [mem_matSetImage]
      exact ⟨1, by simpa [M] using pow_mem_rotClosure M 0, s₀, Set.mem_singleton _, by ext i; simp⟩
    · rw [hpre]; exact Set.mem_singleton _
  have hno_inv : ¬ ∃ ℐ : Set (EuclideanSpace ℝ (Fin 1)),
      IsExpDefinable ℐ ∧ SeparatesInvariant M S S ℐ := by
    rintro ⟨ℐ, _, _, hSub, hDisj⟩
    exact Set.disjoint_left.mp hDisj (hSub (Set.mem_singleton s₀)) (Set.mem_singleton s₀)
  exact ⟨1, M, M, M, S, S, isDecomposition_one_dim_one, halg, halg, halg,
    ⟨s₀, Set.mem_singleton _⟩, Bornology.isBounded_singleton, hS_semi, hS_semi, hL,
    hcond_i, hno_inv⟩

/-- Helper: `C = !![2]` is a 1D scaling matrix with `C^n = !![2^n]`. -/
private theorem isScalingMatrix_two_1d :
    IsScalingMatrix (!![(2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  have hdet : (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) μ -
      (!![(2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal).det = μ - 2 := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hdet] at hμ
  have hμ2 : μ = 2 := sub_eq_zero.mp hμ
  rw [hμ2]; simp

private theorem pow_two_1d (n : ℕ) :
    (!![(2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) ^ n = !![(2 : ℝ) ^ n] := by
  induction n with
  | zero => ext i j; fin_cases i; fin_cases j; simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, pow_succ]

/-- **Case-2 disproof of Proposition 14(3) under `(ii)` alone (without trajectory safety)**: For
`d = 1`, `M = C = !![2]`, `D = 1`, `S = {1}`, `T = {1}`, all standing hypotheses of Proposition 14
hold and condition (ii) holds for all `n ≥ 1` (`𝒟 · S = {1}` is disjoint from
`C^{-n} · T = {2^{-n}}`), yet no separating invariant exists because `1 ∈ M^0 · S ∩ T`. -/
theorem prop_invariants_ii_without_safety_false :
    ∃ (d : ℕ) (M C D : Matrix (Fin d) (Fin d) ℝ) (S T : Set (EuclideanSpace ℝ (Fin d))),
      IsDecomposition M C D ∧ IsRealAlgMatrix M ∧ IsRealAlgMatrix C ∧ IsRealAlgMatrix D ∧
      S.Nonempty ∧ Bornology.IsBounded S ∧ IsSemialgebraicZero S ∧ IsSemialgebraicZero T ∧
      IsLimitShape (fun n ↦ matPreimage (C ^ n) T)
        (kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T)) ∧
      (∀ n ≥ 1, Disjoint (matSetImage (rotClosure D) S) (matPreimage (C ^ n) T)) ∧
      ¬ (∃ ℐ : Set (EuclideanSpace ℝ (Fin d)), IsExpDefinable ℐ ∧ SeparatesInvariant M S T ℐ) := by
  let C : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let s₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let s₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 0)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {s₁}
  have hCD : IsDecomposition C C D :=
    ⟨isScalingMatrix_two_1d, isDecomposition_one_dim_one.2.1, by simp [D], by simp [D]⟩
  have hC_alg : IsRealAlgMatrix C := fun i j ↦ by
    fin_cases i; fin_cases j; change IsAlgebraic ℚ (2 : ℝ); exact isAlgebraic_natCast 2
  have hD_alg : IsRealAlgMatrix D := fun i j ↦ by
    fin_cases i; fin_cases j; change IsAlgebraic ℚ (1 : ℝ); exact isAlgebraic_one
  have hS_semi : IsSemialgebraicZero S := by
    refine ⟨orEq (orFreeVar 0) orOne, fun x ↦ ?_⟩
    simp only [realizeOR_orEq, realizeTermOR_orFreeVar, realizeTermOR_orOne, S,
      Set.mem_singleton_iff]
    constructor
    · intro h1; ext i; fin_cases i; exact h1
    · intro hx; rw [hx]
  have hCpow : ∀ n : ℕ, C ^ n = !![(2 : ℝ) ^ n] := pow_two_1d
  have hpre : ∀ n : ℕ, matPreimage (C ^ n) S = {WithLp.toLp 2 (fun _ ↦ ((2 : ℝ)⁻¹) ^ n)} := by
    intro n
    ext x
    rw [mem_matPreimage, hCpow n, Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h0 : (2 : ℝ) ^ n * x.ofLp 0 = 1 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hx
        rw [toEuclideanLin_apply_ofLp] at h
        simpa [Matrix.mulVec, dotProduct, s₁] using h
      ext i; fin_cases i
      have hxeq : x.ofLp 0 = ((2 : ℝ)⁻¹) ^ n := by
        rw [inv_pow]
        exact eq_inv_of_mul_eq_one_right h0
      simpa using hxeq
    · intro hx
      rw [hx]
      ext i; fin_cases i
      rw [toEuclideanLin_apply_ofLp]
      simp [Matrix.mulVec, dotProduct, s₁, inv_pow]
  have hlim_eq : kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) S) = {s₀} := by
    ext x
    rw [mem_kuratowskiLimsup_iff]
    simp only [hpre, Set.mem_singleton_iff, exists_eq_left]
    have hdist : ∀ n : ℕ, dist x (WithLp.toLp 2 (fun _ ↦ ((2 : ℝ)⁻¹) ^ n)) =
        |x.ofLp 0 - ((2 : ℝ)⁻¹) ^ n| := fun n ↦ by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    simp only [hdist]
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    constructor
    · intro h
      ext i; fin_cases i
      by_contra hne
      have hpos : 0 < |x.ofLp 0| := abs_pos.mpr hne
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (|x.ofLp 0| / 2) (by linarith)
      obtain ⟨n, hn, hlt⟩ := h (|x.ofLp 0| / 2) (by linarith) N
      have hpow : |((2 : ℝ)⁻¹) ^ n| < |x.ofLp 0| / 2 := by
        simpa [Real.dist_eq] using hN n hn
      have htri : |x.ofLp 0| ≤ |x.ofLp 0 - ((2 : ℝ)⁻¹) ^ n| + |((2 : ℝ)⁻¹) ^ n| := by
        calc |x.ofLp 0| = |(x.ofLp 0 - ((2 : ℝ)⁻¹) ^ n) + ((2 : ℝ)⁻¹) ^ n| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    · rintro rfl ε hε N
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      refine ⟨max N M, le_max_left _ _, ?_⟩
      have hpow : |((2 : ℝ)⁻¹) ^ max N M| < ε := by
        simpa [Real.dist_eq] using hM (max N M) (le_max_right _ _)
      simpa [s₀] using hpow
  have hL : IsLimitShape (fun n ↦ matPreimage (C ^ n) S)
      (kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) S)) := by
    refine ⟨?_, rfl⟩
    ext x
    rw [hlim_eq]
    change x ∈ ({s₀} : Set _) ↔ Filter.Tendsto
      (fun n ↦ Metric.infEDist x (matPreimage (C ^ n) S)) Filter.atTop (𝓝 0)
    rw [tendsto_infEDist_zero_iff]
    simp only [hpre, Set.mem_singleton_iff, exists_eq_left]
    have hdist : ∀ n : ℕ, dist x (WithLp.toLp 2 (fun _ ↦ ((2 : ℝ)⁻¹) ^ n)) =
        |x.ofLp 0 - ((2 : ℝ)⁻¹) ^ n| := fun n ↦ by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    simp only [hdist]
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    constructor
    · rintro rfl ε hε
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      refine ⟨M, fun n hn ↦ ?_⟩
      have hpow : |((2 : ℝ)⁻¹) ^ n| < ε := by simpa [Real.dist_eq] using hM n hn
      simpa [s₀] using hpow
    · intro h
      have hmem : x ∈ kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) S) := by
        rw [mem_kuratowskiLimsup_iff]
        intro ε hε N
        obtain ⟨M, hM⟩ := h ε hε
        refine ⟨max N M, le_max_left _ _, ?_⟩
        simp only [hpre, Set.mem_singleton_iff, exists_eq_left, hdist]
        exact hM (max N M) (le_max_right _ _)
      rwa [hlim_eq] at hmem
  have hrotD : rotClosure D = {1} := by
    apply Set.Subset.antisymm
    · exact rotClosure_subset_of_isClosed isClosed_singleton fun n ↦ by simp [D]
    · intro A hA
      rw [Set.mem_singleton_iff] at hA
      rw [hA]
      simpa [D] using pow_mem_rotClosure D 0
  have hcond_ii : ∀ n ≥ 1, Disjoint (matSetImage (rotClosure D) S) (matPreimage (C ^ n) S) := by
    intro n hn
    refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    rw [mem_matSetImage, hrotD] at hy1
    obtain ⟨A, hA, x, hx, rfl⟩ := hy1
    rw [Set.mem_singleton_iff] at hA hx
    subst hA; subst hx
    rw [hpre, Set.mem_singleton_iff] at hy2
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hy2
    simp only [toEuclideanLin_apply_ofLp, Matrix.one_mulVec, s₁] at h0
    have hlt : ((2 : ℝ)⁻¹) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hno_inv : ¬ ∃ ℐ : Set (EuclideanSpace ℝ (Fin 1)),
      IsExpDefinable ℐ ∧ SeparatesInvariant C S S ℐ := by
    rintro ⟨ℐ, _, _, hSub, hDisj⟩
    exact Set.disjoint_left.mp hDisj (hSub (Set.mem_singleton s₁)) (Set.mem_singleton s₁)
  exact ⟨1, C, C, D, S, S, hCD, hC_alg, hC_alg, hD_alg, ⟨s₁, Set.mem_singleton _⟩,
    Bornology.isBounded_singleton, hS_semi, hS_semi, hL, hcond_ii, hno_inv⟩

/-! ### Proposition 15 (`thm:rsp-inv`): Robust Safety implies a semialgebraic invariant -/

/-- **Proposition 15 (`thm:rsp-inv`, `main.tex:955–959`)**: Given a commuting decomposition `(C, D)`
of `M` over `(ℝ ∩ ℚ̄)^{d × d}`, a bounded semialgebraic initial set `S`, and a semialgebraic target
set `T`, if there exists `ε > 0` such that `M^n · B(S, ε)` is disjoint from `T` for all `n ∈ ℕ`,
then there exists a parameter-free semialgebraic `M`-invariant `ℐ` separating `S` from `T`. -/
theorem prop_rsp_inv {d : ℕ} {M C D : Matrix (Fin d) (Fin d) ℝ}
    (hCD : IsDecomposition M C D) (hC_alg : IsRealAlgMatrix C) (hD_alg : IsRealAlgMatrix D)
    {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hS_bdd : Bornology.IsBounded S)
    (hS_semi : IsSemialgebraicZero S) (hT_semi : IsSemialgebraicZero T)
    (hrsp : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, Disjoint (matImage (M ^ n) (Metric.thickening ε S)) T) :
    ∃ ℐ : Set (EuclideanSpace ℝ (Fin d)), IsSemialgebraicZero ℐ ∧ SeparatesInvariant M S T ℐ := by
  obtain ⟨ε, hε_pos, hε_avoid⟩ := hrsp
  have hsafe : ∀ n : ℕ, Disjoint (matImage (M ^ n) S) T := fun n ↦
    (hε_avoid n).mono_left fun y hy ↦ by
      rw [mem_matImage] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, Metric.self_subset_thickening hε_pos S hx, rfl⟩
  obtain ⟨φC, hC⟩ := exists_representsMatrix_of_isRealAlgMatrix hC_alg
  obtain ⟨φT, hT⟩ := hT_semi
  obtain ⟨hL_lim, _⟩ := computeScalingLimitShape_spec hC hCD.1 hT
  have hmu23 : mu2 M S T = mu3 D S (kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T)) :=
    claim_mu2_eq_mu3 hCD hS_bdd hL_lim
  have hε_le_mu1 : ENNReal.ofReal ε ≤ mu1 M S T := le_sSup ⟨ε, hε_pos.le, rfl, hε_avoid⟩
  have hr_lt : ENNReal.ofReal (ε / 2) <
      mu3 D S (kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T)) := by
    rw [← hmu23]
    have h1 : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
      (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (by linarith)
    exact lt_of_lt_of_le h1 (hε_le_mu1.trans (mu1_le_mu2 M S T))
  obtain ⟨N, hN⟩ := eventually_disjoint_rotClosure_thickening hCD.2.1 hS_bdd hL_lim
    (by linarith : (0 : ℝ) ≤ ε / 2) hr_lt
  have hev : ∃ N : ℕ, ∀ n ≥ N, Disjoint (matSetImage (rotClosure D) S) (matPreimage (C ^ n) T) :=
    ⟨N, fun n hn ↦ (hN n hn).mono_left fun y hy ↦ by
      rw [mem_matSetImage] at hy ⊢
      obtain ⟨A, hA, x, hx, rfl⟩ := hy
      exact ⟨A, hA, x, Metric.self_subset_thickening (by linarith) S hx, rfl⟩⟩
  exact exists_semialgebraic_separating_invariant hCD hC_alg hD_alg hS_semi ⟨φT, hT⟩ hsafe hev

/-- **Proposition 15 (matrix-only form)**: For any real algebraic matrix `M ∈ (ℝ ∩ ℚ̄)^{d × d}`,
bounded semialgebraic `S`, and semialgebraic `T`, a positive instance of the Robust Safety Problem
admits a parameter-free semialgebraic separating invariant. -/
theorem prop_rsp_inv_of_realAlg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM_alg : IsRealAlgMatrix M) {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hS_bdd : Bornology.IsBounded S)
    (hS_semi : IsSemialgebraicZero S) (hT_semi : IsSemialgebraicZero T)
    (hrsp : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, Disjoint (matImage (M ^ n) (Metric.thickening ε S)) T) :
    ∃ ℐ : Set (EuclideanSpace ℝ (Fin d)), IsSemialgebraicZero ℐ ∧ SeparatesInvariant M S T ℐ := by
  obtain ⟨φM, hM⟩ := exists_representsMatrix_of_isRealAlgMatrix hM_alg
  obtain ⟨C, D, hCD, _, _, hC_alg, hD_alg⟩ := computeDecomposition_spec hM
  exact prop_rsp_inv hCD.1 hC_alg hD_alg hS_bdd hS_semi hT_semi hrsp

/-- **Converse of Proposition 15 fails in `d = 1` (`main.tex:963`)**: For `M = 1`, `S = {0}`,
`T = { x | 0 < x 0 }`, the half-line `ℐ = { x | x 0 ≤ 0 }` is a semialgebraic separating invariant,
yet no `ε > 0` makes `M^n · B(S, ε)` disjoint from `T` for all `n`. -/
theorem prop_rsp_inv_converse_false :
    ∃ (M : Matrix (Fin 1) (Fin 1) ℝ) (S T ℐ : Set (EuclideanSpace ℝ (Fin 1))),
      IsRealAlgMatrix M ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      IsSemialgebraicZero S ∧ IsSemialgebraicZero T ∧
      IsSemialgebraicZero ℐ ∧ SeparatesInvariant M S T ℐ ∧
      ¬ (∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, Disjoint (matImage (M ^ n) (Metric.thickening ε S)) T) := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let s₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 0)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {s₀}
  let T : Set (EuclideanSpace ℝ (Fin 1)) := { x | (0 : ℝ) < x.ofLp 0 }
  let ℐ : Set (EuclideanSpace ℝ (Fin 1)) := { x | x.ofLp 0 ≤ (0 : ℝ) }
  have hM_alg : IsRealAlgMatrix M := fun i j ↦ by
    fin_cases i; fin_cases j; change IsAlgebraic ℚ (1 : ℝ); exact isAlgebraic_one
  have hS_semi : IsSemialgebraicZero S := by
    refine ⟨orEq (orFreeVar 0) orZero, fun x ↦ ?_⟩
    simp only [realizeOR_orEq, realizeTermOR_orFreeVar, realizeTermOR_orZero, S,
      Set.mem_singleton_iff]
    constructor
    · intro h0; ext i; fin_cases i; exact h0
    · intro hx; rw [hx]
  have hT_semi : IsSemialgebraicZero T := ⟨orLt orZero (orFreeVar 0), fun x ↦ by
    simp [T, realizeOR_orLt, realizeTermOR_orZero, realizeTermOR_orFreeVar]⟩
  have hℐ_semi : IsSemialgebraicZero ℐ := ⟨orLe (orFreeVar 0) orZero, fun x ↦ by
    simp [ℐ, realizeOR_orLe, realizeTermOR_orZero, realizeTermOR_orFreeVar]⟩
  have hsep : SeparatesInvariant M S T ℐ := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rw [mem_matImage] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have : Matrix.toEuclideanLin M x = x := by ext i; simp [M]
      rwa [this]
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]; simp [ℐ, s₀]
    · refine Set.disjoint_left.mpr fun x hxI hxT ↦ ?_
      change x.ofLp 0 ≤ 0 at hxI
      change 0 < x.ofLp 0 at hxT
      linarith
  have hnot_rsp : ¬ ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, Disjoint (matImage (M ^ n) (Metric.thickening ε S)) T := by
    rintro ⟨ε, hε_pos, hall⟩
    let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ ε / 2)
    have hp_th : p ∈ Metric.thickening ε S := by
      refine Metric.mem_thickening_iff.mpr ⟨s₀, Set.mem_singleton _, ?_⟩
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [p, s₀, WithLp.ofLp_sub, Pi.sub_apply, sub_zero,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      rw [abs_of_pos (by linarith)]
      linarith
    have hp_img : p ∈ matImage (M ^ 0) (Metric.thickening ε S) := by
      rw [mem_matImage]
      exact ⟨p, hp_th, by simp [pow_zero]⟩
    have hp_T : p ∈ T := by change (0 : ℝ) < ε / 2; linarith
    exact Set.disjoint_left.mp (hall 0) hp_img hp_T
  exact ⟨M, S, T, ℐ, hM_alg, ⟨s₀, Set.mem_singleton _⟩, Bornology.isBounded_singleton,
    hS_semi, hT_semi, hℐ_semi, hsep, hnot_rsp⟩

/-- Unconditional non-degenerate 2D joint-hypothesis witness for `prop_rsp_inv_of_realAlg`
(reusing the 2D `90°`-rotation system from `thm_main_nondegenerate_witness`). -/
theorem prop_rsp_inv_nondegenerate_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (S T : Set (EuclideanSpace ℝ (Fin 2))),
      IsRealAlgMatrix M ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      IsSemialgebraicZero S ∧ IsSemialgebraicZero T ∧ M ≠ 1 ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, Disjoint (matImage (M ^ n) (Metric.thickening ε S)) T) := by
  obtain ⟨φM, M, φS, φT, S, T, hM, hS, hS_ne, hS_bdd, hT, _, hM_ne, hmu1_pos, _⟩ :=
    thm_main_nondegenerate_witness
  have hM_alg : IsRealAlgMatrix M := fun i j ↦ isAlgebraic_of_representsRealAlg (hM i j)
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < mu1 M S T := by
    rcases eq_or_ne (mu1 M S T) ⊤ with htop | hntop
    · exact ⟨1, zero_lt_one, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < (mu1 M S T).toReal := ENNReal.toReal_pos hmu1_pos.ne' hntop
      refine ⟨(mu1 M S T).toReal / 2, by linarith, ?_⟩
      have h1 : ENNReal.ofReal ((mu1 M S T).toReal / 2) < ENNReal.ofReal (mu1 M S T).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal hntop] at h1
  obtain ⟨ε, hε_pos, hε_lt⟩ := hε_ex
  have hall : ∀ n : ℕ, Disjoint (matImage (M ^ n) (Metric.thickening ε S)) T := fun n ↦
    disjoint_of_lt_stepMargin hε_pos.le
      (lt_of_lt_of_le hε_lt (by rw [mu1_eq_iInf_stepMargin]; exact iInf_le _ n))
  exact ⟨M, S, T, hM_alg, hS_ne, hS_bdd, ⟨φS, hS⟩, ⟨φT, hT⟩, hM_ne, ⟨ε, hε_pos, hall⟩⟩

/-! ### Proposition 16 (`thm:edon`): Visit frequencies and Case-2 disproofs -/

/-- Finite-horizon visit frequency `|{0 ≤ k < n | M^k s ∈ T}| / n` (Proposition 16). -/
noncomputable def visitFrequency {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (T : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ := by
  classical
  exact (((Finset.range n).filter (fun k ↦ Matrix.toEuclideanLin (M ^ k) s ∈ T)).card : ℝ) /
    (n : ℝ)

/-- **Proposition 16 (`thm:edon`, first equality, `main.tex:980`)**: For every commuting
decomposition `(C, D)` of `M`, every `s ∈ ℝ^d`, and every `k : ℕ`,
`M^k s ∈ T ↔ D^k s ∈ C^{-k} · T`; consequently the finite-horizon visit frequencies are identically
equal for all `n : ℕ`. -/
theorem prop_edon_first_eq {d : ℕ} {M C D : Matrix (Fin d) (Fin d) ℝ}
    (hCD : IsDecomposition M C D) (s : EuclideanSpace ℝ (Fin d))
    (T : Set (EuclideanSpace ℝ (Fin d))) :
    (∀ k : ℕ, Matrix.toEuclideanLin (M ^ k) s ∈ T ↔
      Matrix.toEuclideanLin (D ^ k) s ∈ matPreimage (C ^ k) T) ∧
    (∀ n : ℕ, visitFrequency M s T n =
      (by classical
          exact (((Finset.range n).filter
            (fun k ↦ Matrix.toEuclideanLin (D ^ k) s ∈ matPreimage (C ^ k) T)).card : ℝ) /
            (n : ℝ))) := by
  have hstep : ∀ k : ℕ, Matrix.toEuclideanLin (M ^ k) s ∈ T ↔
      Matrix.toEuclideanLin (D ^ k) s ∈ matPreimage (C ^ k) T := by
    intro k
    rw [mem_matPreimage]
    have hpow : M ^ k = C ^ k * D ^ k := by
      rw [hCD.2.2.1]
      exact (Commute.mul_pow hCD.2.2.2 k)
    have hlin : Matrix.toEuclideanLin (M ^ k) s =
        Matrix.toEuclideanLin (C ^ k) (Matrix.toEuclideanLin (D ^ k) s) := by
      rw [hpow]
      ext i
      change ((C ^ k * D ^ k) *ᵥ s.ofLp) i = (C ^ k *ᵥ (D ^ k *ᵥ s.ofLp)) i
      rw [Matrix.mulVec_mulVec]
    rw [hlin]
  refine ⟨hstep, fun n ↦ ?_⟩
  unfold visitFrequency
  congr 1
  exact_mod_cast congrArg Finset.card
    (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; rw [hstep k])

/-- **Case-2 disproof of Proposition 16 (`main.tex:982`, 1D)**: For `d = 1`, `M = C = !![2]`,
`D = 1`, `s = 0`, `T = [1, ∞)`, all standing hypotheses of Proposition 16 hold, the limit shape of
`(C^{-n} · T)` is `L = [0, ∞)`, `M^k s ∉ T` for all `k` so `visitFrequency M s T → 0`, yet
`𝒟 · s = {0} ⊆ L`, so for every measurable space and probability measure `ν` on `𝒟 · s`,
`(ν { y | y.1 ∈ L }).toReal = 1 ≠ 0`. -/
theorem prop_edon_main_false_one_dim :
    ∃ (d : ℕ) (M C D : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d))
      (T L : Set (EuclideanSpace ℝ (Fin d))),
      IsDecomposition M C D ∧ IsRealAlgMatrix M ∧ IsRealAlgMatrix C ∧ IsRealAlgMatrix D ∧
      IsRealAlgVec s ∧ IsSemialgebraicZero T ∧
      IsLimitShape (fun n ↦ matPreimage (C ^ n) T) L ∧
      Filter.Tendsto (visitFrequency M s T) Filter.atTop (𝓝 0) ∧
      (∀ [MeasurableSpace { y // y ∈ matSetImage (rotClosure D) {s} }]
        (ν : MeasureTheory.Measure { y // y ∈ matSetImage (rotClosure D) {s} })
        [MeasureTheory.IsProbabilityMeasure ν],
        (ν { y | y.1 ∈ L }).toReal = 1) ∧
      ¬ (∃ (_ : MeasurableSpace { y // y ∈ matSetImage (rotClosure D) {s} })
          (ν : MeasureTheory.Measure { y // y ∈ matSetImage (rotClosure D) {s} }),
          MeasureTheory.IsProbabilityMeasure ν ∧
          Filter.Tendsto (visitFrequency M s T) Filter.atTop
            (𝓝 (ν { y | y.1 ∈ L }).toReal)) := by
  let C : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let s : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 0)
  let T : Set (EuclideanSpace ℝ (Fin 1)) := { x | (1 : ℝ) ≤ x.ofLp 0 }
  let L : Set (EuclideanSpace ℝ (Fin 1)) := { x | (0 : ℝ) ≤ x.ofLp 0 }
  have hCD : IsDecomposition C C D :=
    ⟨isScalingMatrix_two_1d, isDecomposition_one_dim_one.2.1, by simp [D], by simp [D]⟩
  have hC_alg : IsRealAlgMatrix C := fun i j ↦ by
    fin_cases i; fin_cases j; change IsAlgebraic ℚ (2 : ℝ); exact isAlgebraic_natCast 2
  have hD_alg : IsRealAlgMatrix D := fun i j ↦ by
    fin_cases i; fin_cases j; change IsAlgebraic ℚ (1 : ℝ); exact isAlgebraic_one
  have hs_alg : IsRealAlgVec s := fun i ↦ by
    fin_cases i; change IsAlgebraic ℚ (0 : ℝ); exact isAlgebraic_zero
  have hT_semi : IsSemialgebraicZero T := ⟨orLe orOne (orFreeVar 0), fun x ↦ by
    simp [T, realizeOR_orLe, realizeTermOR_orOne, realizeTermOR_orFreeVar]⟩
  have hCpow : ∀ n : ℕ, C ^ n = !![(2 : ℝ) ^ n] := pow_two_1d
  have hpre : ∀ n : ℕ, matPreimage (C ^ n) T = { x | ((2 : ℝ)⁻¹) ^ n ≤ x.ofLp 0 } := by
    intro n
    ext x
    rw [mem_matPreimage, hCpow n]
    change (1 : ℝ) ≤ (Matrix.toEuclideanLin !![(2 : ℝ) ^ n] x).ofLp 0 ↔
      ((2 : ℝ)⁻¹) ^ n ≤ x.ofLp 0
    rw [toEuclideanLin_apply_ofLp]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [inv_pow]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
      rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at this
    · intro h
      have := mul_le_mul_of_nonneg_left h hpos.le
      rwa [mul_inv_cancel₀ hpos.ne'] at this
  have htend2 : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim_eq : kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T) = L := by
    ext x
    rw [mem_kuratowskiLimsup_iff]
    constructor
    · intro h
      change (0 : ℝ) ≤ x.ofLp 0
      by_contra hneg; push Not at hneg
      obtain ⟨n, _, y, hy, hdist⟩ := h (-x.ofLp 0) (by linarith) 0
      rw [hpre] at hy
      have hy0 : ((2 : ℝ)⁻¹) ^ n ≤ y.ofLp 0 := hy
      have hd : |x.ofLp 0 - y.ofLp 0| = dist x y := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      have hpow_pos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := by positivity
      have hge : -x.ofLp 0 ≤ |x.ofLp 0 - y.ofLp 0| := by
        rw [abs_of_neg (by linarith)]; linarith
      linarith
    · intro hx ε hε N
      change (0 : ℝ) ≤ x.ofLp 0 at hx
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend2) ε hε
      let n := max N M
      let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ max (x.ofLp 0) (((2 : ℝ)⁻¹) ^ n))
      refine ⟨n, le_max_left _ _, y, ?_, ?_⟩
      · rw [hpre]; exact (le_max_right _ _ : ((2 : ℝ)⁻¹) ^ n ≤ y.ofLp 0)
      · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp only [y, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs]
        have hpow : |((2 : ℝ)⁻¹) ^ n| < ε := by
          simpa [Real.dist_eq] using hM n (le_max_right _ _)
        have hpow_nn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
        rw [abs_of_nonneg hpow_nn] at hpow
        rcases le_total (x.ofLp 0) (((2 : ℝ)⁻¹) ^ n) with hle | hge
        · rw [max_eq_right hle, abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left hge, sub_self, abs_zero]; exact hε
  have hL : IsLimitShape (fun n ↦ matPreimage (C ^ n) T) L := by
    refine ⟨?_, hlim_eq.symm⟩
    ext x
    rw [hlim_eq]
    change x ∈ L ↔ Filter.Tendsto (fun n ↦ Metric.infEDist x (matPreimage (C ^ n) T))
      Filter.atTop (𝓝 0)
    rw [tendsto_infEDist_zero_iff]
    constructor
    · intro hx ε hε
      change (0 : ℝ) ≤ x.ofLp 0 at hx
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend2) ε hε
      refine ⟨M, fun n hn ↦ ?_⟩
      let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ max (x.ofLp 0) (((2 : ℝ)⁻¹) ^ n))
      refine ⟨y, by rw [hpre]; exact (le_max_right _ _ : ((2 : ℝ)⁻¹) ^ n ≤ y.ofLp 0), ?_⟩
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [y, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_abs]
      have hpow : |((2 : ℝ)⁻¹) ^ n| < ε := by simpa [Real.dist_eq] using hM n hn
      have hpow_nn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
      rw [abs_of_nonneg hpow_nn] at hpow
      rcases le_total (x.ofLp 0) (((2 : ℝ)⁻¹) ^ n) with hle | hge
      · rw [max_eq_right hle, abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left hge, sub_self, abs_zero]; exact hε
    · intro h
      have hmem : x ∈ kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T) := by
        rw [mem_kuratowskiLimsup_iff]
        intro ε hε N
        obtain ⟨M, hM⟩ := h ε hε
        exact ⟨max N M, le_max_left _ _, hM (max N M) (le_max_right _ _)⟩
      rwa [hlim_eq] at hmem
  have hfreq0 : ∀ n : ℕ, visitFrequency C s T n = 0 := by
    intro n
    unfold visitFrequency
    have hzero : ∀ (inst : DecidablePred fun k ↦ Matrix.toEuclideanLin (C ^ k) s ∈ T),
        (((@Finset.filter ℕ (fun k ↦ Matrix.toEuclideanLin (C ^ k) s ∈ T) inst
          (Finset.range n)).card : ℝ) / (n : ℝ)) = 0 := fun inst ↦ by
      have hempty : @Finset.filter ℕ (fun k ↦ Matrix.toEuclideanLin (C ^ k) s ∈ T) inst
          (Finset.range n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        change (1 : ℝ) ≤ (Matrix.toEuclideanLin (C ^ k) s).ofLp 0 at hk
        rw [toEuclideanLin_apply_ofLp, hCpow k] at hk
        simp [Matrix.mulVec, dotProduct, s] at hk
        linarith
      rw [hempty]; simp
    exact hzero _
  have hfreq_tend : Filter.Tendsto (visitFrequency C s T) Filter.atTop (𝓝 0) := by
    rw [show visitFrequency C s T = fun _ ↦ 0 from funext hfreq0]
    exact tendsto_const_nhds
  have horb_sub : matSetImage (rotClosure D) {s} ⊆ L := by
    intro y hy
    rw [mem_matSetImage] at hy
    obtain ⟨A, _, x, hx, rfl⟩ := hy
    rw [Set.mem_singleton_iff] at hx; subst hx
    change (0 : ℝ) ≤ (Matrix.toEuclideanLin A s).ofLp 0
    rw [toEuclideanLin_apply_ofLp]
    simp [Matrix.mulVec, dotProduct, s]
  have hnu_one : ∀ [MeasurableSpace { y // y ∈ matSetImage (rotClosure D) {s} }]
      (ν : MeasureTheory.Measure { y // y ∈ matSetImage (rotClosure D) {s} })
      [MeasureTheory.IsProbabilityMeasure ν], (ν { y | y.1 ∈ L }).toReal = 1 := by
    intro _ ν _
    have huniv : ({ y : { y // y ∈ matSetImage (rotClosure D) {s} } | y.1 ∈ L } : Set _) =
        Set.univ := Set.eq_univ_of_forall fun y ↦ horb_sub y.2
    rw [huniv, MeasureTheory.measure_univ]
    simp
  refine ⟨1, C, C, D, s, T, L, hCD, hC_alg, hC_alg, hD_alg, hs_alg, hT_semi, hL, hfreq_tend,
    fun {_} ν _ ↦ hnu_one ν, ?_⟩
  rintro ⟨_, ν, hprob, htend⟩
  have h1 : (ν { y | y.1 ∈ L }).toReal = 1 := @hnu_one _ ν hprob
  have h01 : (0 : ℝ) = (ν { y | y.1 ∈ L }).toReal := tendsto_nhds_unique hfreq_tend htend
  rw [h1] at h01
  norm_num at h01

/-- Integer Gaussian-integer recurrence `(a_n, b_n)` for `(3 + 4i)^n`. -/
private def pythRec : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := pythRec n
    (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

private theorem pythRec_mod5 (n : ℕ) (hn : 1 ≤ n) :
    (pythRec n).1 % 5 = 3 ∧ (pythRec n).2 % 5 = 4 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [pythRec]
      dsimp only
      omega

private theorem pythRec_eq_pow (n : ℕ) :
    ((⟨(3 : ℝ) / 5, 4 / 5⟩ : ℂ) ^ n).re = ((pythRec n).1 : ℝ) / (5 : ℝ) ^ n ∧
    ((⟨(3 : ℝ) / 5, 4 / 5⟩ : ℂ) ^ n).im = ((pythRec n).2 : ℝ) / (5 : ℝ) ^ n := by
  induction n with
  | zero => simp [pythRec]
  | succ n ih =>
    rw [pow_succ, Complex.mul_re, Complex.mul_im, ih.1, ih.2]
    simp only [pythRec, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    constructor <;> ring

private theorem pyth_pow_ne_one {n : ℕ} (hn : 1 ≤ n) :
    (⟨(3 : ℝ) / 5, 4 / 5⟩ : ℂ) ^ n ≠ 1 := by
  intro heq
  have him : ((⟨(3 : ℝ) / 5, 4 / 5⟩ : ℂ) ^ n).im = 0 := by rw [heq]; simp
  rw [(pythRec_eq_pow n).2] at him
  have h5ne : ((5 : ℝ) ^ n) ≠ 0 := by positivity
  have hb0R : ((pythRec n).2 : ℝ) = 0 := (div_eq_zero_iff.mp him).resolve_right h5ne
  have hb0 : (pythRec n).2 = 0 := by exact_mod_cast hb0R
  have hmod := (pythRec_mod5 n hn).2
  omega

/-- **Case-2 disproof of Proposition 16 (`main.tex:982`, non-degenerate 3D infinite circular
orbit)**: `M = diag(R_{3/5,4/5}, 2)`, `C = diag(1, 1, 2)`, `D = diag(R_{3/5,4/5}, 1)`,
`s = (1, 0, 0)`, `T = { x | 1 ≤ x 2 }`, `L = { x | 0 ≤ x 2 }`. Every standing hypothesis of
Proposition 16 holds, the orbit closure `𝒟 · s` is infinite (a full circle in the `x₂ = 0` plane),
`visitFrequency M s T → 0`, yet `𝒟 · s ⊆ L`, so for every measurable space and probability measure
`ν` on `𝒟 · s`, `(ν { y | y.1 ∈ L }).toReal = 1 ≠ 0`. -/
theorem prop_edon_main_false_circle_orbit :
    ∃ (d : ℕ) (M C D : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d))
      (T L : Set (EuclideanSpace ℝ (Fin d))),
      IsDecomposition M C D ∧ IsRealAlgMatrix M ∧ IsRealAlgMatrix C ∧ IsRealAlgMatrix D ∧
      IsRealAlgVec s ∧ IsSemialgebraicZero T ∧
      IsLimitShape (fun n ↦ matPreimage (C ^ n) T) L ∧
      (matSetImage (rotClosure D) {s}).Infinite ∧
      Filter.Tendsto (visitFrequency M s T) Filter.atTop (𝓝 0) ∧
      (∀ [MeasurableSpace { y // y ∈ matSetImage (rotClosure D) {s} }]
        (ν : MeasureTheory.Measure { y // y ∈ matSetImage (rotClosure D) {s} })
        [MeasureTheory.IsProbabilityMeasure ν],
        (ν { y | y.1 ∈ L }).toReal = 1) ∧
      ¬ (∃ (_ : MeasurableSpace { y // y ∈ matSetImage (rotClosure D) {s} })
          (ν : MeasureTheory.Measure { y // y ∈ matSetImage (rotClosure D) {s} }),
          MeasureTheory.IsProbabilityMeasure ν ∧
          Filter.Tendsto (visitFrequency M s T) Filter.atTop
            (𝓝 (ν { y | y.1 ∈ L }).toReal)) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![3 / 5, -4 / 5, 0; 4 / 5, 3 / 5, 0; 0, 0, 2]
  let C : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 2]
  let D : Matrix (Fin 3) (Fin 3) ℝ := !![3 / 5, -4 / 5, 0; 4 / 5, 3 / 5, 0; 0, 0, 1]
  let s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let T : Set (EuclideanSpace ℝ (Fin 3)) := { x | (1 : ℝ) ≤ x.ofLp 2 }
  let L : Set (EuclideanSpace ℝ (Fin 3)) := { x | (0 : ℝ) ≤ x.ofLp 2 }
  have hC_scal : IsScalingMatrix C := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    have hdet : (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ - C.map Complex.ofReal).det =
        (μ - 1) * (μ - 1) * (μ - 2) := by
      simp only [C, Matrix.det_fin_three, Algebra.algebraMap_eq_smul_one, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
      norm_num
    rw [hdet, mul_eq_zero, mul_eq_zero] at hμ
    rcases hμ with (h1 | h1) | h2
    · have : μ = 1 := sub_eq_zero.mp h1; rw [this]; simp
    · have : μ = 1 := sub_eq_zero.mp h1; rw [this]; simp
    · have : μ = 2 := sub_eq_zero.mp h2; rw [this]; simp
  let z₀ : ℂ := ⟨(3 : ℝ) / 5, 4 / 5⟩
  let z₁ : ℂ := ⟨(3 : ℝ) / 5, -(4 / 5)⟩
  have hD_rot : IsRotationMatrix D := by
    let P : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; -Complex.I, Complex.I, 0; 0, 0, 1]
    let Q : Matrix (Fin 3) (Fin 3) ℂ :=
      !![(1 : ℂ) / 2, Complex.I / 2, 0; 1 / 2, -Complex.I / 2, 0; 0, 0, 1]
    have hPQ : P * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf
      simp [Complex.I_sq]
    have hQP : Q * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
        simp [Complex.I_sq] <;> norm_num
    let uP : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
    have hdiag : ((uP⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) *
        D.map Complex.ofReal * uP = Matrix.diagonal ![z₀, z₁, 1] := by
      change Q * D.map Complex.ofReal * P = Matrix.diagonal ![z₀, z₁, 1]
      ext i j; fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;>
        simp [Q, D, P, z₀, z₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    refine ⟨?_, ?_⟩
    · rw [Matrix.isComplexificationDiagonalizable_iff]
      exact ⟨uP, ![z₀, z₁, 1], hdiag⟩
    · intro μ hμ
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
      have hdet_eq : (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ - D.map Complex.ofReal).det =
          (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ - Matrix.diagonal ![z₀, z₁, 1]).det := by
        have hconj : Q * (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ - D.map Complex.ofReal) * P =
            algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ - Matrix.diagonal ![z₀, z₁, 1] := by
          rw [mul_sub, sub_mul]
          have hdiag' : Q * D.map Complex.ofReal * P = Matrix.diagonal ![z₀, z₁, 1] := hdiag
          rw [hdiag']
          congr 1
          simp [Algebra.algebraMap_eq_smul_one, hQP]
        have hd := congrArg Matrix.det hconj
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQP,
          Matrix.det_one, one_mul] at hd
        exact hd
      rw [hdet_eq, Matrix.det_fin_three] at hμ
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, sub_zero, mul_zero, add_zero, zero_mul, sub_self,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at hμ
      have hfac : (μ - z₀) * (μ - z₁) * (μ - 1) = 0 := by
        linear_combination hμ
      rw [mul_eq_zero, mul_eq_zero] at hfac
      rcases hfac with (h0 | h1) | h2
      · have : μ = z₀ := sub_eq_zero.mp h0
        rw [this, Complex.norm_def, Complex.normSq_apply]
        simp only [z₀]; norm_num
      · have : μ = z₁ := sub_eq_zero.mp h1
        rw [this, Complex.norm_def, Complex.normSq_apply]
        simp only [z₁]; norm_num
      · have : μ = 1 := sub_eq_zero.mp h2; rw [this]; simp
  have hCD : IsDecomposition M C D := by
    refine ⟨hC_scal, hD_rot, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, C, D, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, D, Matrix.mul_apply, Fin.sum_univ_three]
  have hrat_alg : ∀ q : ℚ, IsAlgebraic ℚ (q : ℝ) := fun q ↦ isAlgebraic_algebraMap q
  have h35 : IsAlgebraic ℚ ((3 : ℝ) / 5) := by simpa using hrat_alg (3 / 5)
  have h45 : IsAlgebraic ℚ ((4 : ℝ) / 5) := by simpa using hrat_alg (4 / 5)
  have hm45 : IsAlgebraic ℚ (-(4 : ℝ) / 5) := by simpa using hrat_alg (-4 / 5)
  have hM_alg : IsRealAlgMatrix M := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact isAlgebraic_zero | exact isAlgebraic_natCast 2
            | exact h35 | exact hm45 | exact h45
  have hC_alg : IsRealAlgMatrix C := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact isAlgebraic_zero | exact isAlgebraic_one | exact isAlgebraic_natCast 2
  have hD_alg : IsRealAlgMatrix D := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact isAlgebraic_zero | exact isAlgebraic_one
            | exact h35 | exact hm45 | exact h45
  have hs_alg : IsRealAlgVec s := fun i ↦ by
    fin_cases i <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
  have hT_semi : IsSemialgebraicZero T := ⟨orLe orOne (orFreeVar 2), fun x ↦ by
    simp [T, realizeOR_orLe, realizeTermOR_orOne, realizeTermOR_orFreeVar]⟩
  have hC_pow : ∀ n : ℕ, C ^ n = !![1, 0, 0; 0, 1, 0; 0, 0, (2 : ℝ) ^ n] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
  have hpre : ∀ n : ℕ, matPreimage (C ^ n) T = { x | ((2 : ℝ)⁻¹) ^ n ≤ x.ofLp 2 } := by
    intro n
    ext x
    have hrow2 : (Matrix.toEuclideanLin (C ^ n) x).ofLp 2 = (2 : ℝ) ^ n * x.ofLp 2 := by
      rw [toEuclideanLin_apply_ofLp, hC_pow n]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [mem_matPreimage]
    change (1 : ℝ) ≤ (Matrix.toEuclideanLin (C ^ n) x).ofLp 2 ↔ ((2 : ℝ)⁻¹) ^ n ≤ x.ofLp 2
    rw [hrow2, inv_pow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
      rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at this
    · intro h
      have := mul_le_mul_of_nonneg_left h hpos.le
      rwa [mul_inv_cancel₀ hpos.ne'] at this
  have htend2 : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdist_y : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      dist x (WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, t]) = |x.ofLp 2 - t| := fun x t ↦ by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hlim_eq : kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T) = L := by
    ext x
    rw [mem_kuratowskiLimsup_iff]
    constructor
    · intro h
      change (0 : ℝ) ≤ x.ofLp 2
      by_contra hneg; push Not at hneg
      obtain ⟨n, _, y, hy, hdist⟩ := h (-x.ofLp 2) (by linarith) 0
      rw [hpre] at hy
      have hy2 : ((2 : ℝ)⁻¹) ^ n ≤ y.ofLp 2 := hy
      have hcoord : |x.ofLp 2 - y.ofLp 2| ≤ dist x y := by
        have hsq : (x.ofLp 2 - y.ofLp 2) ^ 2 ≤ dist x y ^ 2 := by
          rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]
        have h1 : 0 ≤ dist x y := dist_nonneg
        rw [abs_le]; constructor <;> nlinarith
      have hpow_pos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := by positivity
      have hge : -x.ofLp 2 ≤ |x.ofLp 2 - y.ofLp 2| := by
        rw [abs_of_neg (by linarith)]; linarith
      linarith
    · intro hx ε hε N
      change (0 : ℝ) ≤ x.ofLp 2 at hx
      obtain ⟨M', hM'⟩ := (Metric.tendsto_atTop.mp htend2) ε hε
      let n := max N M'
      let y : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, max (x.ofLp 2) (((2 : ℝ)⁻¹) ^ n)]
      refine ⟨n, le_max_left _ _, y, ?_, ?_⟩
      · rw [hpre]; change ((2 : ℝ)⁻¹) ^ n ≤ y.ofLp 2
        simp only [y, Matrix.cons_val_two]
        exact le_max_right _ _
      · rw [hdist_y]
        have hpow : |((2 : ℝ)⁻¹) ^ n| < ε := by
          simpa [Real.dist_eq] using hM' n (le_max_right _ _)
        have hpow_nn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
        rw [abs_of_nonneg hpow_nn] at hpow
        rcases le_total (x.ofLp 2) (((2 : ℝ)⁻¹) ^ n) with hle | hge
        · rw [max_eq_right hle, abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left hge, sub_self, abs_zero]; exact hε
  have hL : IsLimitShape (fun n ↦ matPreimage (C ^ n) T) L := by
    refine ⟨?_, hlim_eq.symm⟩
    ext x
    rw [hlim_eq]
    change x ∈ L ↔ Filter.Tendsto (fun n ↦ Metric.infEDist x (matPreimage (C ^ n) T))
      Filter.atTop (𝓝 0)
    rw [tendsto_infEDist_zero_iff]
    constructor
    · intro hx ε hε
      change (0 : ℝ) ≤ x.ofLp 2 at hx
      obtain ⟨M', hM'⟩ := (Metric.tendsto_atTop.mp htend2) ε hε
      refine ⟨M', fun n hn ↦ ?_⟩
      let y : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, max (x.ofLp 2) (((2 : ℝ)⁻¹) ^ n)]
      refine ⟨y, ?_, ?_⟩
      · rw [hpre]; change ((2 : ℝ)⁻¹) ^ n ≤ y.ofLp 2
        simp only [y, Matrix.cons_val_two]
        exact le_max_right _ _
      · rw [hdist_y]
        have hpow : |((2 : ℝ)⁻¹) ^ n| < ε := by simpa [Real.dist_eq] using hM' n hn
        have hpow_nn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
        rw [abs_of_nonneg hpow_nn] at hpow
        rcases le_total (x.ofLp 2) (((2 : ℝ)⁻¹) ^ n) with hle | hge
        · rw [max_eq_right hle, abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left hge, sub_self, abs_zero]; exact hε
    · intro h
      have hmem : x ∈ kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T) := by
        rw [mem_kuratowskiLimsup_iff]
        intro ε hε N
        obtain ⟨M', hM'⟩ := h ε hε
        exact ⟨max N M', le_max_left _ _, hM' (max N M') (le_max_right _ _)⟩
      rwa [hlim_eq] at hmem
  have hD_pow : ∀ n : ℕ,
      D ^ n = !![(z₀ ^ n).re, -(z₀ ^ n).im, 0; (z₀ ^ n).im, (z₀ ^ n).re, 0; 0, 0, 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, z₀, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Complex.mul_re,
          Complex.mul_im] <;> ring
  have hM_pow2 : ∀ n : ℕ, (Matrix.toEuclideanLin (M ^ n) s).ofLp 2 = 0 := by
    intro n
    have hpow : M ^ n = C ^ n * D ^ n := by
      rw [hCD.2.2.1]; exact Commute.mul_pow hCD.2.2.2 n
    rw [toEuclideanLin_apply_ofLp, hpow, hC_pow, hD_pow]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, s]
  have hfreq0 : ∀ n : ℕ, visitFrequency M s T n = 0 := by
    intro n
    unfold visitFrequency
    have hzero : ∀ (inst : DecidablePred fun k ↦ Matrix.toEuclideanLin (M ^ k) s ∈ T),
        (((@Finset.filter ℕ (fun k ↦ Matrix.toEuclideanLin (M ^ k) s ∈ T) inst
          (Finset.range n)).card : ℝ) / (n : ℝ)) = 0 := fun inst ↦ by
      have hempty : @Finset.filter ℕ (fun k ↦ Matrix.toEuclideanLin (M ^ k) s ∈ T) inst
          (Finset.range n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        change (1 : ℝ) ≤ (Matrix.toEuclideanLin (M ^ k) s).ofLp 2 at hk
        rw [hM_pow2 k] at hk
        linarith
      rw [hempty]; simp
    exact hzero _
  have hfreq_tend : Filter.Tendsto (visitFrequency M s T) Filter.atTop (𝓝 0) := by
    rw [show visitFrequency M s T = fun _ ↦ 0 from funext hfreq0]
    exact tendsto_const_nhds
  have hinj : Function.Injective (fun n : ℕ ↦ Matrix.toEuclideanLin (D ^ n) s) := by
    intro a b hab
    have hre : (z₀ ^ a).re = (z₀ ^ b).re := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hab
      simpa [hD_pow, toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_three, s]
        using this
    have him : (z₀ ^ a).im = (z₀ ^ b).im := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hab
      simpa [hD_pow, toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_three, s]
        using this
    have hzeq : z₀ ^ a = z₀ ^ b := Complex.ext hre him
    have hz0_ne : z₀ ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [z₀] at this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : z₀ ^ (b - a) = 1 := by
        have hmul : z₀ ^ a * z₀ ^ (b - a) = z₀ ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, hzeq, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero a hz0_ne) hmul
      exact pyth_pow_ne_one (by omega) h1
    · have h1 : z₀ ^ (a - b) = 1 := by
        have hmul : z₀ ^ b * z₀ ^ (a - b) = z₀ ^ b * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le, ← hzeq, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero b hz0_ne) hmul
      exact pyth_pow_ne_one (by omega) h1
  have hinf : (matSetImage (rotClosure D) {s}).Infinite :=
    Set.infinite_of_injective_forall_mem hinj fun n ↦
      mem_matSetImage.mpr ⟨D ^ n, pow_mem_rotClosure D n, s, Set.mem_singleton _, rfl⟩
  have hrot_zero20 : ∀ A ∈ rotClosure D, A 2 0 = 0 := by
    have hcl : IsClosed { A : Matrix (Fin 3) (Fin 3) ℝ | A 2 0 = 0 } :=
      isClosed_eq ((continuous_apply 0).comp (continuous_apply 2)) continuous_const
    have hsub : rotClosure D ⊆ { A : Matrix (Fin 3) (Fin 3) ℝ | A 2 0 = 0 } :=
      rotClosure_subset_of_isClosed hcl fun n ↦ by simp [hD_pow]
    exact fun A hA ↦ hsub hA
  have horb_sub : matSetImage (rotClosure D) {s} ⊆ L := by
    intro y hy
    rw [mem_matSetImage] at hy
    obtain ⟨A, hA, x, hx, rfl⟩ := hy
    rw [Set.mem_singleton_iff] at hx; subst hx
    change (0 : ℝ) ≤ (Matrix.toEuclideanLin A s).ofLp 2
    rw [toEuclideanLin_apply_ofLp]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, s, hrot_zero20 A hA]
  have hnu_one : ∀ [MeasurableSpace { y // y ∈ matSetImage (rotClosure D) {s} }]
      (ν : MeasureTheory.Measure { y // y ∈ matSetImage (rotClosure D) {s} })
      [MeasureTheory.IsProbabilityMeasure ν], (ν { y | y.1 ∈ L }).toReal = 1 := by
    intro _ ν _
    have huniv : ({ y : { y // y ∈ matSetImage (rotClosure D) {s} } | y.1 ∈ L } : Set _) =
        Set.univ := Set.eq_univ_of_forall fun y ↦ horb_sub y.2
    rw [huniv, MeasureTheory.measure_univ]
    simp
  refine ⟨3, M, C, D, s, T, L, hCD, hM_alg, hC_alg, hD_alg, hs_alg, hT_semi, hL, hinf,
    hfreq_tend, fun {_} ν _ ↦ hnu_one ν, ?_⟩
  rintro ⟨_, ν, hprob, htend⟩
  have h1 : (ν { y | y.1 ∈ L }).toReal = 1 := @hnu_one _ ν hprob
  have h01 : (0 : ℝ) = (ν { y | y.1 ∈ L }).toReal := tendsto_nhds_unique hfreq_tend htend
  rw [h1] at h01
  norm_num at h01

end

end Papers.arxiv_2410_13053
