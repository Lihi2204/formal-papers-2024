module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_16.ETsparseHom
public import Papers.lipics_icalp_2024_16.ETsparseCompiler

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous Reverse Trichotomy, Compiler, and Theorem 2 (Part 2)

This module completes Section 3.4 of `lipics-icalp-2024-16`:

* `homEtSparsePoly_reverse_trichotomy` (Lemmas 37–38 & Proposition 39, using Claim 25 to force
  `x₀` and `y₀` into distinct singletons and `sparsity_homogeneous_le_affineSubst` to eliminate
  affine translations).
* Polynomial-time sparse compiler `compileHomETSparse`, parameter selector `etParamsPart2`,
  and Theorem 2 (Part 2): `theorem2_part2_reducible` and `theorem2_part2`.
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib Cslib.Complexity MvPolynomial Turing.MultiTapeTM

section HomReverseTrichotomy

variable (F : Type*) [Field F]

/-- Reverse direction trichotomy for `homEtSparsePoly` over `[CharZero F]`. -/
theorem homEtSparsePoly_reverse_trichotomy [CharZero F] {ψ : Normalized3CNF}
    {p : HomETSparseParams} (hwf : ψ.WellFormed 3) (hv : ValidHomETSparseParams ψ p)
    (A : Matrix.GeneralLinearGroup (Fin (2 * ψ.numVars + 2)) F)
    (b : Fin (2 * ψ.numVars + 2) → F) :
    p.d1 + 1 ≤ sparsity (affineSubst A.1 b (homEtSparsePoly F ψ p)) ∨
    (1 + (ψ.numVars - 1) * (p.d3 + 3) + (p.d2 + 3) ≤
        sparsity (affineSubst A.1 b (homEtSparsePoly F ψ p)) ∧
      p.d2 + 1 ≤ sparsity (affineSubst A.1 b (homEtSparsePoly F ψ p))) ∨
    (1 + (ψ.numVars - 1) * (p.d3 + 3) + (2 * p.d3 + 3) ≤
        sparsity (affineSubst A.1 b (homEtSparsePoly F ψ p)) ∧
      ∃ s : ℕ, (p.d3 + 1) ^ 3 ≤ s ^ 2 ∧
        s ≤ sparsity (affineSubst A.1 b (homEtSparsePoly F ψ p))) ∨
    (∃ u : ℕ → Bool,
      1 + ψ.numVars * (p.d3 + 3) ≤ sparsity (affineSubst A.1 b (homEtSparsePoly F ψ p)) ∧
      ∀ k ∈ Finset.range ψ.clauses.length,
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).eval u = false →
        1 + ψ.numVars * (p.d3 + 3) + (p.d4 + 1) ^ 3 ≤
          sparsity (affineSubst A.1 b (homEtSparsePoly F ψ p))) := by
  classical
  have hhom := homEtSparsePoly_isHomogeneous F hwf hv
  have hb_le : sparsity (linearSubst A.1 (homEtSparsePoly F ψ p)) ≤
      sparsity (affineSubst A.1 b (homEtSparsePoly F ψ p)) :=
    sparsity_homogeneous_le_affineSubst hhom A.1 b
  have hbounds := homEtSparsePoly_sparsity_bounds F hwf hv
  have hf_ne : homEtSparsePoly F ψ p ≠ 0 := hbounds.1
  have hf'_ne : linearSubst A.1 (homEtSparsePoly F ψ p) ≠ 0 := by
    intro h0
    apply hf_ne
    calc homEtSparsePoly F ψ p
        = linearSubst (A⁻¹).1 (linearSubst A.1 (homEtSparsePoly F ψ p)) := by
          rw [linearSubst_linearSubst, show A.1 * (A⁻¹).1 = (A * A⁻¹).1 from rfl,
            mul_inv_cancel, Units.val_one, linearSubst_one]
      _ = 0 := by rw [h0, map_zero]
  have hdvd_xy := homEtSparsePoly_dvd_X_pow F hwf hv
  let L : Fin (2 * ψ.numVars + 2) → MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
    fun v ↦ linearSubst A.1 (X v)
  have hL_lin : ∀ v, IsLinearForm (L v) := fun v ↦ (isLinearForm_linearSubst_X A v).1
  have hL_ne : ∀ v, L v ≠ 0 := fun v ↦ (isLinearForm_linearSubst_X A v).2
  let Lx0 := L (homVarX0 ψ.numVars)
  let Ly0 := L (homVarY0 ψ.numVars)
  by_cases hcard_x0 : 2 ≤ Lx0.vars.card
  · refine Or.inl ?_
    have hdvd : Lx0 ^ p.d1 ∣ linearSubst A.1 (homEtSparsePoly F ψ p) := by
      rw [← map_pow]
      exact map_dvd _ hdvd_xy.1
    exact (sparsity_ge_of_linearForm_pow_dvd hf'_ne (hL_lin _) hcard_x0 hdvd).trans hb_le
  · by_cases hcard_y0 : 2 ≤ Ly0.vars.card
    · refine Or.inl ?_
      have hdvd : Ly0 ^ p.d1 ∣ linearSubst A.1 (homEtSparsePoly F ψ p) := by
        rw [← map_pow]
        exact map_dvd _ hdvd_xy.2
      exact (sparsity_ge_of_linearForm_pow_dvd hf'_ne (hL_lin _) hcard_y0 hdvd).trans hb_le
    · obtain ⟨u₀, α₀, hα₀, hLx0_eq⟩ := isLinearForm_eq_C_mul_X_of_card_le_one
        (hL_lin (homVarX0 ψ.numVars)) (hL_ne _) (by dsimp only [Lx0] at hcard_x0; omega)
      obtain ⟨v₀, β₀, hβ₀, hLy0_eq⟩ := isLinearForm_eq_C_mul_X_of_card_le_one
        (hL_lin (homVarY0 ψ.numVars)) (hL_ne _) (by dsimp only [Ly0] at hcard_y0; omega)
      have huv0 : u₀ ≠ v₀ := by
        intro heq
        subst heq
        have hli := Fintype.linearIndependent_iff.mp (linearIndependent_linearSubst_X A)
          (fun v ↦ if v = homVarX0 ψ.numVars then β₀ else if v = homVarY0 ψ.numVars then -α₀ else 0)
        have hsum : ∑ v : Fin (2 * ψ.numVars + 2),
            (if v = homVarX0 ψ.numVars then β₀ else if v = homVarY0 ψ.numVars then -α₀ else 0) •
              linearSubst A.1 (X v) = 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (homVarX0 ψ.numVars)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
              ⟨(homVarX0_ne_homVarY0 _).symm, Finset.mem_univ (homVarY0 ψ.numVars)⟩)]
          have h1 : (if homVarX0 ψ.numVars = homVarX0 ψ.numVars then β₀ else
              if homVarX0 ψ.numVars = homVarY0 ψ.numVars then -α₀ else 0) • Lx0 =
              β₀ • Lx0 := by simp [Lx0]
          have h2 : (if homVarY0 ψ.numVars = homVarX0 ψ.numVars then β₀ else
              if homVarY0 ψ.numVars = homVarY0 ψ.numVars then -α₀ else 0) • Ly0 =
              (-α₀) • Ly0 := by simp [Ly0, (homVarX0_ne_homVarY0 _).symm]
          have h3 : ∑ v ∈ (Finset.univ.erase (homVarX0 ψ.numVars)).erase (homVarY0 ψ.numVars),
              (if v = homVarX0 ψ.numVars then β₀ else
                if v = homVarY0 ψ.numVars then -α₀ else 0) • L v = 0 := by
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            have hv1 : v ≠ homVarY0 ψ.numVars := (Finset.mem_erase.mp hv).1
            have hv2 : v ≠ homVarX0 ψ.numVars :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            simp [hv1, hv2]
          change _ + (_ + _) = 0
          rw [h1, h2, h3, add_zero]
          dsimp only [Lx0, Ly0]
          rw [hLx0_eq, hLy0_eq, smul_eq_C_mul, smul_eq_C_mul, map_neg]
          ring
        have hzero := hli hsum (homVarX0 ψ.numVars)
        exact hβ₀ (by simpa using hzero)
      have hn : 3 ≤ ψ.numVars := hwf.2.1
      have hm : 1 ≤ ψ.clauses.length := hwf.2.2.1
      have hfd_all : ∀ d, FullSparsityDeg F d := fun _ ↦ Or.inl ringChar.eq_zero
      let Lx : Fin ψ.numVars → MvPolynomial (Fin (2 * ψ.numVars + 2)) F := fun i ↦ L (homVarX i)
      let Ly : Fin ψ.numVars → MvPolynomial (Fin (2 * ψ.numVars + 2)) F := fun i ↦ L (homVarY i)
      let Top' : MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
        (C α₀ * X u₀) ^ p.d1 * (C β₀ * X v₀) ^ (homTotalDeg ψ p - p.d1)
      let Q1' : Fin ψ.numVars → MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
        fun i ↦ (C α₀ * X u₀) ^ (homTotalDeg ψ p - (3 * i.1 + 2) * p.d1 - p.d2) *
          (C β₀ * X v₀) ^ ((3 * i.1 + 2) * p.d1) * Lx i ^ p.d2
      let Q2' : Fin ψ.numVars → MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
        fun i ↦ (C α₀ * X u₀) ^ (homTotalDeg ψ p - (3 * i.1 + 3) * p.d1 - p.d3) *
          (C β₀ * X v₀) ^ ((3 * i.1 + 3) * p.d1) * Ly i ^ p.d3
      let Q3' : Fin ψ.numVars → MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
        fun i ↦ (C α₀ * X u₀) ^ (homTotalDeg ψ p - (3 * i.1 + 4) * p.d1 - p.d3) *
          (C β₀ * X v₀) ^ ((3 * i.1 + 4) * p.d1) * (Ly i + Lx i) ^ p.d3
      let R' : ℕ → MvPolynomial (Fin (2 * ψ.numVars + 2)) F := fun k ↦
        linearSubst A.1 (homClausePoly F ψ p k
          (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩))
      let clamp : ℕ → Fin ψ.numVars := fun idx ↦ ⟨min idx (ψ.numVars - 1), by omega⟩
      have hAx0' : linearSubst A.1 (X (homVarX0 ψ.numVars)) = C α₀ * X u₀ := hLx0_eq
      have hAy0' : linearSubst A.1 (X (homVarY0 ψ.numVars)) = C β₀ * X v₀ := hLy0_eq
      have hTop_eq : linearSubst A.1 (homTopTerm F ψ p) = Top' := by
        dsimp only [Top']; rw [homTopTerm_spec]
        rw [map_mul, map_pow, map_pow, hAx0', hAy0']
      have hQ_eq : ∀ i : Fin ψ.numVars,
          linearSubst A.1 (homQ1 F ψ p i + homQ2 F ψ p i + homQ3 F ψ p i) =
            Q1' i + Q2' i + Q3' i := by
        intro i
        dsimp only [Q1', Q2', Q3', Lx, Ly]
        rw [homQ1_spec, homQ2_spec, homQ3_spec]
        simp only [map_add, map_mul, map_pow, hAx0', hAy0', L]
      have hR_eq : ∀ k : ℕ, R' k =
          (C α₀ * X u₀) ^ (homTotalDeg ψ p - (3 * ψ.numVars + k + 2) * p.d1 - 3 * p.d4) *
          (C β₀ * X v₀) ^ ((3 * ψ.numVars + k + 2) * p.d1) *
          (let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
           let j1 : Fin ψ.numVars := clamp c.l1.1
           let j2 : Fin ψ.numVars := clamp c.l2.1
           let j3 : Fin ψ.numVars := clamp c.l3.1
           (Ly j1 + C (literalCoeff F c.l1.2) * Lx j1) ^ p.d4 *
           (Ly j2 + C (literalCoeff F c.l2.2) * Lx j2) ^ p.d4 *
           (Ly j3 + C (literalCoeff F c.l3.2) * Lx j3) ^ p.d4) := by
        intro k
        dsimp only [R']; rw [homClausePoly_spec]
        split_ifs with hn0
        · exfalso; omega
        · simp only [map_mul, map_pow, map_add, algHom_C, algebraMap_eq, hAx0', hAy0']
          rfl
      have hdeg_lin : ∀ (ℓ : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) (d : ℕ),
          IsLinearForm ℓ → (ℓ ^ d).totalDegree ≤ d := fun ℓ d hℓ ↦ by
        simpa only [one_mul] using (hℓ.pow d).totalDegree_le
      have hQ1_b : ∀ i : Fin ψ.numVars, ∀ m ∈ (Q1' i).support,
          (3 * i.1 + 2) * p.d1 ≤ m v₀ ∧ m v₀ ≤ (3 * i.1 + 2) * p.d1 + p.d2 := fun i ↦
        hom_degree_bounds_of_two_pows F huv0 hα₀ hβ₀ (hdeg_lin (Lx i) p.d2 (hL_lin _))
      have hQ2_b : ∀ i : Fin ψ.numVars, ∀ m ∈ (Q2' i).support,
          (3 * i.1 + 3) * p.d1 ≤ m v₀ ∧ m v₀ ≤ (3 * i.1 + 3) * p.d1 + p.d3 := fun i ↦
        hom_degree_bounds_of_two_pows F huv0 hα₀ hβ₀ (hdeg_lin (Ly i) p.d3 (hL_lin _))
      have hQ3_b : ∀ i : Fin ψ.numVars, ∀ m ∈ (Q3' i).support,
          (3 * i.1 + 4) * p.d1 ≤ m v₀ ∧ m v₀ ≤ (3 * i.1 + 4) * p.d1 + p.d3 := fun i ↦
        hom_degree_bounds_of_two_pows F huv0 hα₀ hβ₀
          (hdeg_lin (Ly i + Lx i) p.d3 ((hL_lin _).add (hL_lin _)))
      have hR_b : ∀ k : ℕ, ∀ m ∈ (R' k).support,
          (3 * ψ.numVars + k + 2) * p.d1 ≤ m v₀ ∧
            m v₀ ≤ (3 * ψ.numVars + k + 2) * p.d1 + 3 * p.d4 := by
        intro k
        have hlit : ∀ (j : Fin ψ.numVars) (pol : Bool),
            ((Ly j + C (literalCoeff F pol) * Lx j) ^ p.d4).totalDegree ≤ p.d4 :=
          fun j pol ↦ hdeg_lin (Ly j + C (literalCoeff F pol) * Lx j) p.d4
            ((hL_lin (homVarY j)).add (isHomogeneous_C_mul (hL_lin (homVarX j)) _))
        rw [hR_eq k]
        refine hom_degree_bounds_of_two_pows F huv0 hα₀ hβ₀
          ((totalDegree_mul _ _).trans ((Nat.add_le_add ((totalDegree_mul _ _).trans
            (Nat.add_le_add (hlit _ _) (hlit _ _))) (hlit _ _)).trans (by omega)))
      have hTop_b : ∀ m ∈ Top'.support, homTotalDeg ψ p - p.d1 ≤ m v₀ ∧
        m v₀ ≤ homTotalDeg ψ p - p.d1 :=
        fun m hm ↦ by
          simpa only [Top', mul_one, add_zero] using hom_degree_bounds_of_two_pows F huv0 hα₀ hβ₀
            (by simp : (1 : MvPolynomial (Fin (2 * ψ.numVars + 2)) F).totalDegree ≤ 0)
            m (by simpa [Top'] using hm)
      have hQ_disj_all : ∀ i ∈ (Finset.univ : Finset (Fin ψ.numVars)),
          ∀ m ∈ (Q1' i + Q2' i + Q3' i).support,
            (3 * i.1 + 2) * p.d1 ≤ m v₀ ∧ m v₀ ≤ (3 * i.1 + 4) * p.d1 + p.d3 := by
        intro i _ m hm
        have h24d : (3 * i.1 + 2) * p.d1 + p.d2 ≤ (3 * i.1 + 4) * p.d1 := by
          have := hv.d2_lt_d1; nlinarith
        have h23 : (3 * i.1 + 2) * p.d1 ≤ (3 * i.1 + 3) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        have h34 : (3 * i.1 + 3) * p.d1 ≤ (3 * i.1 + 4) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        have h24 : (3 * i.1 + 2) * p.d1 ≤ (3 * i.1 + 4) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        rcases Finset.mem_union.mp (support_add hm) with h12 | h3
        · rcases Finset.mem_union.mp (support_add h12) with h1 | h2
          · obtain ⟨hlo, hhi⟩ := hQ1_b i m h1; refine ⟨hlo, by omega⟩
          · obtain ⟨hlo, hhi⟩ := hQ2_b i m h2; refine ⟨by omega, by omega⟩
        · obtain ⟨hlo, hhi⟩ := hQ3_b i m h3; refine ⟨by omega, hhi⟩
      have hdisj_Q : ((Finset.univ : Finset (Fin ψ.numVars)) : Set (Fin ψ.numVars)).PairwiseDisjoint
          fun i ↦ (Q1' i + Q2' i + Q3' i).support := by
        intro i _ j _ hij
        by_cases hlt : i.1 < j.1
        · exact disjoint_support_of_degreeSeparatedIn (degreeSeparatedIn_of_interval
            (hQ_disj_all i (Finset.mem_univ i)) (hQ_disj_all j (Finset.mem_univ j))
            (by have := hv.d3_lt_d1; nlinarith))
        · have hgt : j.1 < i.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (fun h ↦ hij (Fin.ext h.symm))
          exact (disjoint_support_of_degreeSeparatedIn (degreeSeparatedIn_of_interval
            (hQ_disj_all j (Finset.mem_univ j)) (hQ_disj_all i (Finset.mem_univ i))
            (by have := hv.d3_lt_d1; nlinarith))).symm
      have hdisj_R : ((Finset.range ψ.clauses.length : Finset ℕ) : Set ℕ).PairwiseDisjoint
          fun k ↦ (R' k).support := by
        intro k₁ _ k₂ _ hk
        by_cases hlt : k₁ < k₂
        · exact disjoint_support_of_degreeSeparatedIn (degreeSeparatedIn_of_interval
            (hR_b k₁) (hR_b k₂) (by have := hv.three_d4_lt_d1; nlinarith))
        · have hgt : k₂ < k₁ := by omega
          exact (disjoint_support_of_degreeSeparatedIn (degreeSeparatedIn_of_interval
            (hR_b k₂) (hR_b k₁) (by have := hv.three_d4_lt_d1; nlinarith))).symm
      have hsp_eq : sparsity (linearSubst A.1 (homEtSparsePoly F ψ p)) =
          1 + (∑ i : Fin ψ.numVars, (sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i))) +
            ∑ k ∈ Finset.range ψ.clauses.length, sparsity (R' k) := by
        have htop_sp1 : sparsity Top' = 1 := by
          dsimp only [Top']
          rw [← mul_one ((C α₀ * X u₀) ^ _ * (C β₀ * X v₀) ^ _),
            sparsity_two_pows_mul F hα₀ hβ₀,
            show (1 : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) = monomial 0 1 from rfl,
            sparsity_monomial one_ne_zero]
        have hf_eq : linearSubst A.1 (homEtSparsePoly F ψ p) =
            Top' + (∑ i : Fin ψ.numVars, (Q1' i + Q2' i + Q3' i)) +
              ∑ k ∈ Finset.range ψ.clauses.length, R' k := by
          rw [homEtSparsePoly_spec, map_add, map_add, hTop_eq, map_sum, map_sum]
          congr 1
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hQ_eq i
        rw [hf_eq]
        have hsep_Q_R : DegreeSeparatedIn v₀ (∑ i : Fin ψ.numVars, (Q1' i + Q2' i + Q3' i))
            (∑ k ∈ Finset.range ψ.clauses.length, R' k) := by
          refine degreeSeparatedIn_of_interval ?_ ?_ (lo₁ := 0)
              (hi₁ := (3 * ψ.numVars + 1) * p.d1 + p.d3)
              (lo₂ := (3 * ψ.numVars + 2) * p.d1)
              (hi₂ := (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 + 3 * p.d4) ?_
          · intro m hm_s
            rcases Finset.mem_biUnion.mp (support_sum hm_s) with ⟨i, _, hi⟩
            have hbi := hQ_disj_all i (Finset.mem_univ i) m hi
            have hmul : (3 * i.1 + 4) * p.d1 ≤ (3 * ψ.numVars + 1) * p.d1 :=
              Nat.mul_le_mul_right _ (by omega)
            exact ⟨Nat.zero_le _, by omega⟩
          · intro m hm_s
            rcases Finset.mem_biUnion.mp (support_sum hm_s) with ⟨k, hk, hmk⟩
            rw [Finset.mem_range] at hk
            have hbk := hR_b k m hmk
            have hlo : (3 * ψ.numVars + 2) * p.d1 ≤ (3 * ψ.numVars + k + 2) * p.d1 :=
              Nat.mul_le_mul_right _ (by omega)
            have hhi : (3 * ψ.numVars + k + 2) * p.d1 ≤
                (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 :=
              Nat.mul_le_mul_right _ (by omega)
            exact ⟨by omega, by omega⟩
          · have := hv.d3_lt_d1; nlinarith
        have hsep_top_rest : DegreeSeparatedIn v₀ Top'
            ((∑ i : Fin ψ.numVars, (Q1' i + Q2' i + Q3' i)) +
              ∑ k ∈ Finset.range ψ.clauses.length, R' k) := by
          let hi1 := (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 + 3 * p.d4
          have hsep_rev : DegreeSeparatedIn v₀
              ((∑ i : Fin ψ.numVars, (Q1' i + Q2' i + Q3' i)) +
                ∑ k ∈ Finset.range ψ.clauses.length, R' k)
              Top' := by
            refine degreeSeparatedIn_of_interval ?_ hTop_b
              (lo₁ := 0) (hi₁ := hi1)
              (lo₂ := homTotalDeg ψ p - p.d1) (hi₂ := homTotalDeg ψ p - p.d1) ?_
            · intro m hm_s
              rcases Finset.mem_union.mp (support_add hm_s) with hq | hr
              · rcases Finset.mem_biUnion.mp (support_sum hq) with ⟨i, _, hi⟩
                have hbi := hQ_disj_all i (Finset.mem_univ i) m hi
                have h1 : (3 * i.1 + 4) * p.d1 + p.d3 ≤ (3 * ψ.numVars + 2) * p.d1 := by
                  have := hv.d3_lt_d1
                  nlinarith [i.2]
                have h2 : (3 * ψ.numVars + 2) * p.d1 ≤ hi1 := by
                  dsimp only [hi1]
                  have : (3 * ψ.numVars + 2) * p.d1 ≤
                      (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 :=
                    Nat.mul_le_mul_right _ (by omega)
                  omega
                exact ⟨Nat.zero_le _, by omega⟩
              · rcases Finset.mem_biUnion.mp (support_sum hr) with ⟨k, hk, hmk⟩
                rw [Finset.mem_range] at hk
                have hbk := hR_b k m hmk
                have hmul : (3 * ψ.numVars + k + 2) * p.d1 ≤
                    (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 :=
                  Nat.mul_le_mul_right _ (by omega)
                exact ⟨Nat.zero_le _, by dsimp only [hi1]; omega⟩
            · dsimp only [hi1]; rw [homTotalDeg_spec]
              have := hv.three_d4_lt_d1
              have hsub : (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 - p.d1 =
                  (3 * ψ.numVars + ψ.clauses.length + 3) * p.d1 := by
                have hadd : (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 =
                    (3 * ψ.numVars + ψ.clauses.length + 3) * p.d1 + p.d1 := by ring
                rw [hadd, Nat.add_sub_cancel]
              rw [hsub]
              have hmul : (3 * ψ.numVars + ψ.clauses.length + 2) * p.d1 ≤
                  (3 * ψ.numVars + ψ.clauses.length + 3) * p.d1 := Nat.mul_le_mul_right _ (by omega)
              nlinarith
          exact fun m₁ hm₁ m₂ hm₂ h ↦ hsep_rev m₂ hm₂ m₁ hm₁ h.symm
        rw [add_assoc, sparsity_add_of_degreeSeparatedIn hsep_top_rest, htop_sp1,
          sparsity_add_of_degreeSeparatedIn hsep_Q_R,
          sparsity_sum_of_pairwise_disjoint_support _ _ hdisj_Q,
          sparsity_sum_of_pairwise_disjoint_support _ _ hdisj_R, ← add_assoc]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h12 : DegreeSeparatedIn v₀ (Q1' i) (Q2' i) := degreeSeparatedIn_of_interval
          (hQ1_b i) (hQ2_b i) (by have := hv.d2_lt_d1; nlinarith)
        have h13 : DegreeSeparatedIn v₀ (Q1' i) (Q3' i) := degreeSeparatedIn_of_interval
          (hQ1_b i) (hQ3_b i) (by have := hv.d2_lt_d1; nlinarith)
        have h23 : DegreeSeparatedIn v₀ (Q2' i) (Q3' i) := degreeSeparatedIn_of_interval
          (hQ2_b i) (hQ3_b i) (by have := hv.d3_lt_d1; nlinarith)
        have h123 : DegreeSeparatedIn v₀ (Q1' i) (Q2' i + Q3' i) := fun m₁ hm₁ m₂ hm₂ ↦
          (Finset.mem_union.mp (support_add hm₂)).elim (h12 m₁ hm₁ m₂) (h13 m₁ hm₁ m₂)
        rw [add_assoc, sparsity_add_of_degreeSeparatedIn h123,
          sparsity_add_of_degreeSeparatedIn h23, add_assoc]
      have hsp_Q1 : ∀ i : Fin ψ.numVars, sparsity (Q1' i) = sparsity (Lx i ^ p.d2) := fun i ↦
        sparsity_two_pows_mul F hα₀ hβ₀ _ _ _
      have hsp_Q2 : ∀ i : Fin ψ.numVars, sparsity (Q2' i) = sparsity (Ly i ^ p.d3) := fun i ↦
        sparsity_two_pows_mul F hα₀ hβ₀ _ _ _
      have hsp_Q3 : ∀ i : Fin ψ.numVars,
          sparsity (Q3' i) = sparsity ((Ly i + Lx i) ^ p.d3) := fun i ↦
        sparsity_two_pows_mul F hα₀ hβ₀ _ _ _
      have hsp_ge1 : ∀ {ℓ : MvPolynomial (Fin (2 * ψ.numVars + 2)) F} (d : ℕ),
          ℓ ≠ 0 → 1 ≤ sparsity (ℓ ^ d) := fun d hne ↦
        Nat.succ_le_of_lt (sparsity_pos_iff.mpr (pow_ne_zero d hne))
      have hLx_ne : ∀ i, Lx i ≠ 0 := fun i ↦ hL_ne (homVarX i)
      have hLy_ne : ∀ i, Ly i ≠ 0 := fun i ↦ hL_ne (homVarY i)
      have hli_pair : ∀ (i : Fin ψ.numVars) (a b : F),
          a • Lx i + b • Ly i = 0 → a = 0 ∧ b = 0 := by
        intro i a b hab
        have hli := Fintype.linearIndependent_iff.mp (linearIndependent_linearSubst_X A)
          (fun v ↦ if v = homVarX i then a else if v = homVarY i then b else 0)
        have hsum : ∑ v : Fin (2 * ψ.numVars + 2),
            (if v = homVarX i then a else if v = homVarY i then b else 0) •
              linearSubst A.1 (X v) = 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (homVarX i)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
              ⟨(homVarX_ne_homVarY i i).symm, Finset.mem_univ (homVarY i)⟩)]
          have h1 : (if homVarX i = homVarX i then a else
              if homVarX i = homVarY i then b else 0) • L (homVarX i) = a • Lx i := by
            simp [Lx]
          have h2 : (if homVarY i = homVarX i then a else if homVarY i = homVarY i then b else 0) •
              L (homVarY i) = b • Ly i := by
            simp [Ly, (homVarX_ne_homVarY i i).symm]
          have h3 : ∑ v ∈ (Finset.univ.erase (homVarX i)).erase (homVarY i),
              (if v = homVarX i then a else if v = homVarY i then b else 0) • L v = 0 := by
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            have hv1 : v ≠ homVarY i := (Finset.mem_erase.mp hv).1
            have hv2 : v ≠ homVarX i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            simp [hv1, hv2]
          change _ + (_ + _) = 0
          rw [h1, h2, h3, add_zero, hab]
        exact ⟨by simpa using hli hsum (homVarX i),
          by simpa [(homVarX_ne_homVarY i i).symm] using hli hsum (homVarY i)⟩
      have hLyx_ne : ∀ i, Ly i + Lx i ≠ 0 := fun i h0 ↦
        one_ne_zero (hli_pair i 1 1 (by rw [one_smul, one_smul, add_comm (Lx i) (Ly i), h0])).1
      have hQi_ge : ∀ i : Fin ψ.numVars,
          p.d3 + 3 ≤ sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i) := by
        intro i
        have hs1 := hsp_ge1 p.d2 (hLx_ne i)
        have hs2 := hsp_ge1 p.d3 (hLy_ne i)
        have hs3 := hsp_ge1 p.d3 (hLyx_ne i)
        rw [← hsp_Q1 i] at hs1; rw [← hsp_Q2 i] at hs2; rw [← hsp_Q3 i] at hs3
        by_cases hbx_i : 2 ≤ (Lx i).vars.card
        · have hQ1_big : p.d2 + 1 ≤ sparsity (Q1' i) := by
            rw [hsp_Q1 i]
            exact sparsity_linearForm_pow_ge_two_vars (hL_lin _) hbx_i (hfd_all p.d2)
          have := hv.two_d3_le_d2; omega
        · obtain ⟨v_i, α_i, hα_i, hLx_i⟩ := isLinearForm_eq_C_mul_X_of_card_le_one
            (hL_lin (homVarX i)) (hLx_ne i) (by dsimp only [Lx] at hbx_i; omega)
          have hpair := linearForm_pair_of_indep (hL_lin (homVarX i)) (hL_lin (homVarY i))
            (hli_pair i) hα_i hLx_i
          by_cases hy2 : 2 ≤ (Ly i).vars.card
          · have hQ2_big : p.d3 + 1 ≤ sparsity (Q2' i) := by
              rw [hsp_Q2 i]
              exact sparsity_linearForm_pow_ge_two_vars (hL_lin _) hy2 (hfd_all p.d3)
            omega
          · have hyx2 : 2 ≤ (Ly i + Lx i).vars.card := by
              have h0 : (Ly i + C (0 : F) * Lx i).vars.card ≤ 1 := by simp; omega
              obtain ⟨_, _, _, _, _, _, _, hfor⟩ := hpair.1 0 h0
              have := (hfor 1 one_ne_zero).2
              rw [map_one, one_mul] at this
              dsimp only [Lx, Ly]
              omega
            have hQ3_big : p.d3 + 1 ≤ sparsity (Q3' i) := by
              rw [hsp_Q3 i]
              exact sparsity_linearForm_pow_ge_two_vars ((hL_lin _).add (hL_lin _)) hyx2
                (hfd_all p.d3)
            omega
      have hsum_erase : ∀ (j : Fin ψ.numVars) (f : Fin ψ.numVars → ℕ),
          (∀ i, p.d3 + 3 ≤ f i) →
            (ψ.numVars - 1) * (p.d3 + 3) + f j ≤ ∑ i : Fin ψ.numVars, f i := by
        intro j f hf
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j), add_comm]
        refine Nat.add_le_add le_rfl ?_
        calc (ψ.numVars - 1) * (p.d3 + 3)
            = (Finset.univ.erase j).card * (p.d3 + 3) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
          _ = ∑ _i ∈ Finset.univ.erase j, (p.d3 + 3) := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ Finset.univ.erase j, f i := Finset.sum_le_sum fun i _ ↦ hf i
      by_cases hcase2 : ∃ j : Fin ψ.numVars, 2 ≤ (Lx j).vars.card
      · obtain ⟨j, hj⟩ := hcase2
        refine Or.inr (Or.inl ?_)
        have hs2 := hsp_ge1 p.d3 (hLy_ne j)
        have hs3 := hsp_ge1 p.d3 (hLyx_ne j)
        rw [← hsp_Q2 j] at hs2; rw [← hsp_Q3 j] at hs3
        have hQ1_big : p.d2 + 1 ≤ sparsity (Q1' j) := by
          rw [hsp_Q1 j]
          exact sparsity_linearForm_pow_ge_two_vars (hL_lin (homVarX j)) hj (hfd_all p.d2)
        have hj_sum : p.d2 + 3 ≤ sparsity (Q1' j) + sparsity (Q2' j) + sparsity (Q3' j) := by omega
        have htot := hsum_erase j (fun i ↦ sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i))
          hQi_ge
        have hge_main : 1 + (ψ.numVars - 1) * (p.d3 + 3) + (p.d2 + 3) ≤
            sparsity (linearSubst A.1 (homEtSparsePoly F ψ p)) := by
          rw [hsp_eq]; omega
        exact ⟨hge_main.trans hb_le, (by omega : p.d2 + 1 ≤ _).trans (hge_main.trans hb_le)⟩
      · push Not at hcase2
        choose vx α hα hLx using fun i : Fin ψ.numVars ↦
          isLinearForm_eq_C_mul_X_of_card_le_one (hL_lin (homVarX i)) (hLx_ne i)
            (by have := hcase2 i; dsimp only [Lx] at this; omega)
        by_cases hcase3 : ∃ j : Fin ψ.numVars,
            3 ≤ (Ly j).vars.card ∨ 3 ≤ (Ly j + Lx j).vars.card
        · obtain ⟨j, hj⟩ := hcase3
          refine Or.inr (Or.inr (Or.inl ?_))
          have hs1 := hsp_ge1 p.d2 (hLx_ne j)
          rw [← hsp_Q1 j] at hs1
          have hpair := linearForm_pair_of_indep (hL_lin (homVarX j)) (hL_lin (homVarY j))
            (hli_pair j) (hα j) (hLx j)
          have hq23_s : p.d3 + 1 ≤ sparsity (Q2' j) ∧ p.d3 + 1 ≤ sparsity (Q3' j) ∧
              ∃ s : ℕ, (p.d3 + 1) ^ 3 ≤ s ^ 2 ∧ (s = sparsity (Q2' j) ∨ s = sparsity (Q3' j)) := by
            rcases hj with hly3 | hlyx3
            · have hlyx2 : 2 ≤ (Ly j + Lx j).vars.card := by
                by_contra hlt2
                have h1 : (Ly j + C (1 : F) * Lx j).vars.card ≤ 1 := by
                  rw [map_one, one_mul]; omega
                obtain ⟨w, _, _, _, _, hsub, _, _⟩ := hpair.1 1 h1
                have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
                dsimp only [Lx, Ly] at hle2 hly3
                omega
              have hq2 := sparsity_linearForm_pow_ge_two_vars (hL_lin (homVarY j))
                (by dsimp only [Ly] at hly3; omega) (hfd_all p.d3)
              have hq3 := sparsity_linearForm_pow_ge_two_vars
                ((hL_lin (homVarY j)).add (hL_lin (homVarX j))) hlyx2 (hfd_all p.d3)
              rw [← hsp_Q2 j] at hq2; rw [← hsp_Q3 j] at hq3
              refine ⟨hq2, hq3, sparsity (Q2' j), ?_, Or.inl rfl⟩
              rw [hsp_Q2 j]
              exact pow_three_le_sq_sparsity_linearForm_pow_three_vars (hL_lin (homVarY j))
                (by dsimp only [Ly] at hly3; exact hly3) (hfd_all p.d3)
            · have hly2 : 2 ≤ (Ly j).vars.card := by
                by_contra hlt2
                have h0 : (Ly j + C (0 : F) * Lx j).vars.card ≤ 1 := by simp; omega
                obtain ⟨w, _, _, _, _, _, hsub, _⟩ := hpair.1 0 h0
                have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
                dsimp only [Lx, Ly] at hle2 hlyx3
                omega
              have hq2 := sparsity_linearForm_pow_ge_two_vars (hL_lin (homVarY j)) hly2
                (hfd_all p.d3)
              have hq3 := sparsity_linearForm_pow_ge_two_vars
                ((hL_lin (homVarY j)).add (hL_lin (homVarX j)))
                (by dsimp only [Lx, Ly] at hlyx3; omega) (hfd_all p.d3)
              rw [← hsp_Q2 j] at hq2; rw [← hsp_Q3 j] at hq3
              refine ⟨hq2, hq3, sparsity (Q3' j), ?_, Or.inr rfl⟩
              rw [hsp_Q3 j]
              exact pow_three_le_sq_sparsity_linearForm_pow_three_vars
                ((hL_lin (homVarY j)).add (hL_lin (homVarX j)))
                (by dsimp only [Lx, Ly] at hlyx3; exact hlyx3) (hfd_all p.d3)
          obtain ⟨hq2, hq3, s, hs3, hs_eq⟩ := hq23_s
          have hj_sum : 2 * p.d3 + 3 ≤ sparsity (Q1' j) + sparsity (Q2' j) + sparsity (Q3' j) := by
            omega
          have htot := hsum_erase j
            (fun i ↦ sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i)) hQi_ge
          have hge_main : 1 + (ψ.numVars - 1) * (p.d3 + 3) + (2 * p.d3 + 3) ≤
              sparsity (linearSubst A.1 (homEtSparsePoly F ψ p)) := by
            rw [hsp_eq]; omega
          have hs_le : s ≤ sparsity (linearSubst A.1 (homEtSparsePoly F ψ p)) := by
            rw [hsp_eq]
            have hle_j : sparsity (Q1' j) + sparsity (Q2' j) + sparsity (Q3' j) ≤
                ∑ i : Fin ψ.numVars, (sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i)) :=
              Finset.single_le_sum (f := fun i ↦ sparsity (Q1' i) + sparsity (Q2' i) +
                sparsity (Q3' i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            rcases hs_eq with rfl | rfl <;> omega
          exact ⟨hge_main.trans hb_le, s, hs3, hs_le.trans hb_le⟩
        · push Not at hcase3
          refine Or.inr (Or.inr (Or.inr ?_))
          have hw_pair : ∀ i : Fin ψ.numVars,
              ∃ w : Fin (2 * ψ.numVars + 2),
                (Ly i).vars ⊆ {vx i, w} ∧ (Ly i + Lx i).vars ⊆ {vx i, w} := by
            intro i
            have h1 := (hcase3 i).1
            have h2 := (hcase3 i).2
            dsimp only [Lx, Ly] at h1 h2
            exact (linearForm_pair_of_indep (hL_lin (homVarX i)) (hL_lin (homVarY i))
              (hli_pair i) (hα i) (hLx i)).2 (by omega) (by omega)
          choose w hwy hwyx using hw_pair
          have hli_uv : LinearIndependent F (Sum.elim Lx Ly) := by
            let emb : Fin ψ.numVars ⊕ Fin ψ.numVars ↪ Fin (2 * ψ.numVars + 2) :=
              { toFun := Sum.elim homVarX homVarY
                inj' := by
                  rintro (i | i) (j | j) h
                  · exact congrArg Sum.inl (homVarX_injective h)
                  · exact absurd h (homVarX_ne_homVarY i j)
                  · exact absurd h (homVarX_ne_homVarY j i).symm
                  · exact congrArg Sum.inr (homVarY_injective h) }
            have hfun : Sum.elim Lx Ly = (fun v ↦ linearSubst A.1 (X v)) ∘ emb := by
              funext x; rcases x with i | i <;> rfl
            rw [hfun]
            exact (linearIndependent_linearSubst_X A).comp emb emb.injective
          have hdisj_vw : ∀ i j : Fin ψ.numVars, i ≠ j →
              Disjoint ({vx i, w i} : Finset (Fin (2 * ψ.numVars + 2))) ({vx j, w j}) :=
            pairwise_disjoint_pairs_of_linearIndep (by omega) Lx Ly hli_uv
              (fun i ↦ hL_lin (homVarX i)) (fun i ↦ hL_lin (homVarY i)) vx w
              (fun i ↦ by dsimp only [Lx]; rw [hLx i, vars_C_mul _ (hα i), vars_X])
              hwy
          let u : ℕ → Bool := fun j ↦
            if h : j < ψ.numVars then decide ((Ly ⟨j, h⟩ + Lx ⟨j, h⟩).vars.card ≤ 1) else false
          have hu_iff : ∀ j : Fin ψ.numVars, u j.1 = true ↔ (Ly j + Lx j).vars.card ≤ 1 := by
            intro j
            dsimp only [u]
            split_ifs with h
            · rw [decide_eq_true_eq]
            · exact absurd j.2 h
          have hbase_q : 1 + ψ.numVars * (p.d3 + 3) ≤
              1 + ∑ i : Fin ψ.numVars, (sparsity (Q1' i) + sparsity (Q2' i) +
                sparsity (Q3' i)) := by
            refine Nat.add_le_add_left ?_ 1
            calc ψ.numVars * (p.d3 + 3)
                = ∑ _i : Fin ψ.numVars, (p.d3 + 3) := by simp [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ i : Fin ψ.numVars, _ := Finset.sum_le_sum fun i _ ↦ hQi_ge i
          refine ⟨u, (by rw [hsp_eq]; omega : 1 + ψ.numVars * (p.d3 + 3) ≤
              sparsity (linearSubst A.1 (homEtSparsePoly F ψ p))).trans hb_le, fun k hk hfalse ↦ ?_⟩
          rw [Finset.mem_range] at hk
          let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
          have hc_mem : c ∈ ψ.clauses := by
            dsimp only [c]
            rw [list_getD_eq_getElem _ _ _ hk]
            exact List.getElem_mem hk
          have hc_wf := hwf.2.2.2.1 c hc_mem
          let j1 : Fin ψ.numVars := clamp c.l1.1
          let j2 : Fin ψ.numVars := clamp c.l2.1
          let j3 : Fin ψ.numVars := clamp c.l3.1
          have hj1_eq : j1.1 = c.l1.1 := Nat.min_eq_left (by omega)
          have hj2_eq : j2.1 = c.l2.1 := Nat.min_eq_left (by omega)
          have hj3_eq : j3.1 = c.l3.1 := Nat.min_eq_left (by omega)
          have hj12 : j1 ≠ j2 := fun h ↦ hc_wf.2.2.2.1 (by rw [← hj1_eq, ← hj2_eq, h])
          have hj13 : j1 ≠ j3 := fun h ↦ hc_wf.2.2.2.2.1 (by rw [← hj1_eq, ← hj3_eq, h])
          have hj23 : j2 ≠ j3 := fun h ↦ hc_wf.2.2.2.2.2 (by rw [← hj2_eq, ← hj3_eq, h])
          have hlit_sp : ∀ (j : Fin ψ.numVars) (pol : Bool), u j.1 ≠ pol →
              p.d4 + 1 ≤ sparsity ((Ly j + C (literalCoeff F pol) * Lx j) ^ p.d4) ∧
              ((Ly j + C (literalCoeff F pol) * Lx j) ^ p.d4).vars ⊆ {vx j, w j} := by
            intro j pol hne
            have hvars_sub : (Ly j + C (literalCoeff F pol) * Lx j).vars ⊆ {vx j, w j} := by
              cases pol
              · simp only [literalCoeff_spec, Bool.false_eq_true, ↓reduceIte, map_zero, zero_mul,
                  add_zero]
                exact hwy j
              · simp only [literalCoeff_spec, ↓reduceIte, map_one, one_mul]
                exact hwyx j
            refine ⟨?_, (vars_pow _ _).trans hvars_sub⟩
            cases pol
            · have huj : u j.1 = true := by
                cases h : u j.1
                · exact absurd h hne
                · rfl
              have hcard1 : (Ly j + Lx j).vars.card ≤ 1 := (hu_iff j).mp huj
              have hpair := linearForm_pair_of_indep (hL_lin (homVarX j)) (hL_lin (homVarY j))
                (hli_pair j) (hα j) (hLx j)
              have h1' : (L (homVarY j) + C (1 : F) * L (homVarX j)).vars.card ≤ 1 := by
                rw [map_one, one_mul]; exact hcard1
              obtain ⟨_, _, _, _, _, _, _, hfor⟩ := hpair.1 1 h1'
              have hy2 : 2 ≤ (L (homVarY j)).vars.card := by
                have h2 := (hfor 0 zero_ne_one).2
                rw [map_zero, zero_mul, add_zero] at h2
                omega
              have hsp := sparsity_linearForm_pow_ge_two_vars
                (hL_lin (homVarY j)) hy2 (hfd_all p.d4)
              simpa [literalCoeff_spec] using hsp
            · have huj : u j.1 = false := by
                cases h : u j.1
                · rfl
                · exact absurd h hne
              have hnot1 : ¬ (Ly j + Lx j).vars.card ≤ 1 := fun h ↦
                Bool.false_ne_true (huj.symm.trans ((hu_iff j).mpr h))
              have hyx2 : 2 ≤ (L (homVarY j) + L (homVarX j)).vars.card := by
                dsimp only [Lx, Ly] at hnot1; omega
              have hsp := sparsity_linearForm_pow_ge_two_vars
                ((hL_lin (homVarY j)).add (hL_lin (homVarX j))) hyx2 (hfd_all p.d4)
              simpa [literalCoeff_spec] using hsp
          simp only [Clause3.eval_spec, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfalse
          have hR_sp_aux : ∀ (k' : ℕ) (i1 i2 i3 : Fin ψ.numVars) (p1 p2 p3 : Bool),
              i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 → u i1.1 ≠ p1 → u i2.1 ≠ p2 → u i3.1 ≠ p3 →
              (p.d4 + 1) ^ 3 ≤ sparsity
                ((C α₀ * X u₀) ^ (homTotalDeg ψ p - (3 * ψ.numVars + k' + 2) * p.d1 - 3 * p.d4) *
                  (C β₀ * X v₀) ^ ((3 * ψ.numVars + k' + 2) * p.d1) *
                  ((Ly i1 + C (literalCoeff F p1) * Lx i1) ^ p.d4 *
                   (Ly i2 + C (literalCoeff F p2) * Lx i2) ^ p.d4 *
                   (Ly i3 + C (literalCoeff F p3) * Lx i3) ^ p.d4)) := by
            intro k' i1 i2 i3 p1 p2 p3 h12 h13 h23 hp1 hp2 hp3
            have hf1 := hlit_sp i1 p1 hp1
            have hf2 := hlit_sp i2 p2 hp2
            have hf3 := hlit_sp i3 p3 hp3
            rw [sparsity_two_pows_mul F hα₀ hβ₀]
            rw [sparsity_mul3_of_disjoint_vars _ _ _
              ((hdisj_vw i1 i2 h12).mono hf1.2 hf2.2)
              ((hdisj_vw i1 i3 h13).mono hf1.2 hf3.2)
              ((hdisj_vw i2 i3 h23).mono hf2.2 hf3.2)]
            calc (p.d4 + 1) ^ 3 = (p.d4 + 1) * (p.d4 + 1) * (p.d4 + 1) := by ring
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hf1.1 hf2.1) hf3.1
          have hRk_sp : (p.d4 + 1) ^ 3 ≤ sparsity (R' k) := by
            rw [hR_eq k]
            exact hR_sp_aux k j1 j2 j3 c.l1.2 c.l2.2 c.l3.2 hj12 hj13 hj23
              (by rw [hj1_eq]; exact hfalse.1.1)
              (by rw [hj2_eq]; exact hfalse.1.2)
              (by rw [hj3_eq]; exact hfalse.2)
          have hsingle : sparsity (R' k) ≤ ∑ r ∈ Finset.range ψ.clauses.length, sparsity (R' r) :=
            Finset.single_le_sum (f := fun r ↦ sparsity (R' r))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)
          have hR_sum_ge : (p.d4 + 1) ^ 3 ≤
              ∑ r ∈ Finset.range ψ.clauses.length, sparsity (R' r) := hRk_sp.trans hsingle
          have hfin : 1 + ψ.numVars * (p.d3 + 3) + (p.d4 + 1) ^ 3 ≤
              sparsity (linearSubst A.1 (homEtSparsePoly F ψ p)) := by
            rw [hsp_eq]; omega
          exact hfin.trans hb_le

end HomReverseTrichotomy

/-! ### Polynomial-Time Sparse Compiler and Theorem 2 (Part 2) -/

section HomCompilerAndTheorem2

/-- Equivalence between `HomETSparseParams` and `ℕ × ℕ × ℕ × ℕ`. -/
@[expose] def homEtParamsEquiv : HomETSparseParams ≃ ℕ × ℕ × ℕ × ℕ where
  toFun p := (p.d1, p.d2, p.d3, p.d4)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Specification equation for `homEtParamsEquiv.symm`. -/
theorem homEtParamsEquiv_symm_spec (q : ℕ × ℕ × ℕ × ℕ) :
    homEtParamsEquiv.symm q = ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩ := rfl

/-- Unary encoding of `HomETSparseParams`. -/
@[expose] def encHomETSparseParams : HomETSparseParams ↪ List Bool :=
  homEtParamsEquiv.toEmbedding.trans
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))

/-- Specification equation for `encHomETSparseParams`. -/
theorem encHomETSparseParams_spec (p : HomETSparseParams) :
    encHomETSparseParams p =
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) (homEtParamsEquiv p) := rfl

@[fun_prop]
theorem computableInPolyTime_homParams_d1 :
    ComputableInPolyTime HomETSparseParams.d1 encHomETSparseParams encUnary :=
  (ComputableInPolyTime.fst encUnary (encPair encUnary (encPair encUnary encUnary))).comp
    (ComputableInPolyTime.of_eq (f := homEtParamsEquiv) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_homParams_d2 :
    ComputableInPolyTime HomETSparseParams.d2 encHomETSparseParams encUnary :=
  ((ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp
    (ComputableInPolyTime.snd encUnary
      (encPair encUnary (encPair encUnary encUnary)))).comp
    (ComputableInPolyTime.of_eq (f := homEtParamsEquiv) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_homParams_d3 :
    ComputableInPolyTime HomETSparseParams.d3 encHomETSparseParams encUnary :=
  ((ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.snd encUnary
        (encPair encUnary (encPair encUnary encUnary))))).comp
    (ComputableInPolyTime.of_eq (f := homEtParamsEquiv) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_homParams_d4 :
    ComputableInPolyTime HomETSparseParams.d4 encHomETSparseParams encUnary :=
  ((ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.snd encUnary
        (encPair encUnary (encPair encUnary encUnary))))).comp
    (ComputableInPolyTime.of_eq (f := homEtParamsEquiv) fun _ ↦ rfl)

/-- Compile `(ψ, par)` into a `SparsePoly` representing `homEtSparsePoly F ψ par`. -/
@[expose] def compileHomETSparse (ψ : Normalized3CNF) (par : HomETSparseParams) : SparsePoly :=
  let n := ψ.numVars
  let D := homTotalDeg ψ par
  let varTerms : List (ℤ × List (ℕ × ℕ)) :=
    (List.range n).flatMap fun i ↦
      [((1 : ℤ), [(0, D - (3 * i + 2) * par.d1 - par.d2), (1, (3 * i + 2) * par.d1),
          (2 + i, par.d2)]),
       ((1 : ℤ), [(0, D - (3 * i + 3) * par.d1 - par.d3), (1, (3 * i + 3) * par.d1),
          (2 + n + i, par.d3)])] ++
      ((List.range (par.d3 + 1)).map fun j ↦
        ((Nat.choose par.d3 j : ℤ),
          [(0, D - (3 * i + 4) * par.d1 - par.d3), (1, (3 * i + 4) * par.d1),
            (2 + n + i, j), (2 + i, par.d3 - j)]))
  let clauseTerms : List (ℤ × List (ℕ × ℕ)) :=
    (List.range ψ.clauses.length).flatMap fun k ↦
      let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
      let l1 := litPowTerms (2 + n + min c.l1.1 (n - 1)) (2 + min c.l1.1 (n - 1)) par.d4 c.l1.2
      let l2 := litPowTerms (2 + n + min c.l2.1 (n - 1)) (2 + min c.l2.1 (n - 1)) par.d4 c.l2.2
      let l3 := litPowTerms (2 + n + min c.l3.1 (n - 1)) (2 + min c.l3.1 (n - 1)) par.d4 c.l3.2
      mulTermLists
        [((1 : ℤ), [(0, D - (3 * n + k + 2) * par.d1 - 3 * par.d4), (1, (3 * n + k + 2) * par.d1)])]
        (mulTermLists (mulTermLists l1 l2) l3)
  ⟨2 * n + 2, [((1 : ℤ), [(0, par.d1), (1, D - par.d1)])] ++ varTerms ++ clauseTerms⟩

/-- Exact evaluation theorem: `(compileHomETSparse ψ par).toMvPoly F` equals
`homEtSparsePoly F ψ par` when `1 ≤ ψ.numVars`. -/
theorem compileHomETSparse_toMvPoly (F : Type*) [CommRing F] {ψ : Normalized3CNF}
    (hn : 1 ≤ ψ.numVars) (par : HomETSparseParams) :
    (compileHomETSparse ψ par).toMvPoly F = homEtSparsePoly F ψ par := by
  have hsum_range : ∀ (m : ℕ) (f : ℕ → MvPolynomial (Fin (2 * ψ.numVars + 2)) F),
      ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ]
  have hsum_fin : ∀ (m : ℕ) (f : Fin m → MvPolynomial (Fin (2 * ψ.numVars + 2)) F),
      (∑ i : Fin m, f i) = ∑ i ∈ Finset.range m, if h : i < m then f ⟨i, h⟩ else 0 := by
    intro m f
    trans (∑ i : Fin m, if h : (i : ℕ) < m then f ⟨i.1, h⟩ else 0)
    · refine Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    · exact Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < m then f ⟨i, h⟩ else 0) m
  have hflatMap : ∀ {α : Type} (l : List α) (g : α → List (ℤ × List (ℕ × ℕ))),
      (SparsePoly.mk (2 * ψ.numVars + 2) (l.flatMap g)).toMvPoly F =
        (l.map fun x ↦ (SparsePoly.mk (2 * ψ.numVars + 2) (g x)).toMvPoly F).sum := by
    intro α l g
    induction l with
    | nil => simp [SparsePoly.toMvPoly_spec]
    | cons a l ih =>
      rw [List.flatMap_cons, SparsePoly.toMvPoly_append, ih, List.map_cons, List.sum_cons]
  dsimp only [compileHomETSparse]
  rw [SparsePoly.toMvPoly_append, SparsePoly.toMvPoly_append]
  have htop : (SparsePoly.mk (2 * ψ.numVars + 2)
      [((1 : ℤ), [(0, par.d1), (1, homTotalDeg ψ par - par.d1)])]).toMvPoly F =
      homTopTerm F ψ par := by
    simp [SparsePoly.toMvPoly_spec, homTopTerm_spec, homVarX0_spec, homVarY0_spec]
  have hvar : (SparsePoly.mk (2 * ψ.numVars + 2) ((List.range ψ.numVars).flatMap fun i ↦
      [((1 : ℤ), [(0, homTotalDeg ψ par - (3 * i + 2) * par.d1 - par.d2),
          (1, (3 * i + 2) * par.d1), (2 + i, par.d2)]),
       ((1 : ℤ), [(0, homTotalDeg ψ par - (3 * i + 3) * par.d1 - par.d3),
          (1, (3 * i + 3) * par.d1), (2 + ψ.numVars + i, par.d3)])] ++
      ((List.range (par.d3 + 1)).map fun j ↦
        ((Nat.choose par.d3 j : ℤ),
          [(0, homTotalDeg ψ par - (3 * i + 4) * par.d1 - par.d3),
           (1, (3 * i + 4) * par.d1), (2 + ψ.numVars + i, j), (2 + i, par.d3 - j)])))).toMvPoly F =
      ∑ i : Fin ψ.numVars, (homQ1 F ψ par i + homQ2 F ψ par i + homQ3 F ψ par i) := by
    rw [hflatMap, hsum_range, hsum_fin]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp only [hi, ↓reduceDIte]
    rw [SparsePoly.toMvPoly_append]
    have hq12 : (SparsePoly.mk (2 * ψ.numVars + 2)
        [((1 : ℤ), [(0, homTotalDeg ψ par - (3 * i + 2) * par.d1 - par.d2),
            (1, (3 * i + 2) * par.d1), (2 + i, par.d2)]),
         ((1 : ℤ), [(0, homTotalDeg ψ par - (3 * i + 3) * par.d1 - par.d3),
            (1, (3 * i + 3) * par.d1), (2 + ψ.numVars + i, par.d3)])]).toMvPoly F =
        homQ1 F ψ par ⟨i, hi⟩ + homQ2 F ψ par ⟨i, hi⟩ := by
      rw [SparsePoly.toMvPoly_spec, homQ1_spec, homQ2_spec, homVarX0_spec, homVarY0_spec,
        homVarX_spec, homVarY_spec]
      have hx0 : 0 < 2 * ψ.numVars + 2 := by omega
      have hy0 : 1 < 2 * ψ.numVars + 2 := by omega
      have hxi : 2 + i < 2 * ψ.numVars + 2 := by omega
      have hyi : 2 + ψ.numVars + i < 2 * ψ.numVars + 2 := by omega
      simp only [hx0, hy0, hxi, hyi, ↓reduceDIte, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, Int.cast_one, map_one, one_mul, mul_one,
        add_zero]
      ring
    have hq3 : (SparsePoly.mk (2 * ψ.numVars + 2)
        ((List.range (par.d3 + 1)).map fun j ↦
          ((Nat.choose par.d3 j : ℤ),
            [(0, homTotalDeg ψ par - (3 * i + 4) * par.d1 - par.d3),
             (1, (3 * i + 4) * par.d1), (2 + ψ.numVars + i, j), (2 + i, par.d3 - j)]))).toMvPoly F =
        homQ3 F ψ par ⟨i, hi⟩ := by
      have hx0 : 0 < 2 * ψ.numVars + 2 := by omega
      have hy0 : 1 < 2 * ψ.numVars + 2 := by omega
      have hxi : 2 + i < 2 * ψ.numVars + 2 := by omega
      have hyi : 2 + ψ.numVars + i < 2 * ψ.numVars + 2 := by omega
      rw [SparsePoly.toMvPoly_spec, List.map_map]
      simp only [Function.comp_def, Int.cast_natCast, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, hx0, hy0, hxi, hyi, ↓reduceDIte]
      rw [hsum_range, homQ3_spec, homVarX0_spec, homVarY0_spec, homVarX_spec, homVarY_spec]
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [C_eq_natCast]; ring
    rw [hq12, hq3, add_assoc]
  have hcl : (SparsePoly.mk (2 * ψ.numVars + 2) ((List.range ψ.clauses.length).flatMap fun k ↦
      let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
      let l1 := litPowTerms (2 + ψ.numVars + min c.l1.1 (ψ.numVars - 1))
        (2 + min c.l1.1 (ψ.numVars - 1)) par.d4 c.l1.2
      let l2 := litPowTerms (2 + ψ.numVars + min c.l2.1 (ψ.numVars - 1))
        (2 + min c.l2.1 (ψ.numVars - 1)) par.d4 c.l2.2
      let l3 := litPowTerms (2 + ψ.numVars + min c.l3.1 (ψ.numVars - 1))
        (2 + min c.l3.1 (ψ.numVars - 1)) par.d4 c.l3.2
      mulTermLists [((1 : ℤ), [(0, homTotalDeg ψ par - (3 * ψ.numVars + k + 2) * par.d1 -
          3 * par.d4), (1, (3 * ψ.numVars + k + 2) * par.d1)])]
        (mulTermLists (mulTermLists l1 l2) l3))).toMvPoly F =
      ∑ k ∈ Finset.range ψ.clauses.length,
        homClausePoly F ψ par k (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩) := by
    rw [hflatMap, hsum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [homClausePoly_spec]
    split_ifs with hn0
    · exfalso; omega
    · rw [SparsePoly.toMvPoly_mulTermLists,
        SparsePoly.toMvPoly_mulTermLists, SparsePoly.toMvPoly_mulTermLists]
      have hx0 : (SparsePoly.mk (2 * ψ.numVars + 2)
          [((1 : ℤ), [(0, homTotalDeg ψ par - (3 * ψ.numVars + k + 2) * par.d1 - 3 * par.d4),
            (1, (3 * ψ.numVars + k + 2) * par.d1)])]).toMvPoly F =
          X (homVarX0 ψ.numVars) ^ (homTotalDeg ψ par - (3 * ψ.numVars + k + 2) * par.d1 -
            3 * par.d4) *
            X (homVarY0 ψ.numVars) ^ ((3 * ψ.numVars + k + 2) * par.d1) := by
        simp [SparsePoly.toMvPoly_spec, homVarX0_spec, homVarY0_spec]
      have hl1 := SparsePoly.toMvPoly_litPowTerms F (n := 2 * ψ.numVars + 2)
        (yVar := 2 + ψ.numVars + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l1.1
          (ψ.numVars - 1))
        (xVar := 2 + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l1.1
          (ψ.numVars - 1))
        (d := par.d4) (by omega) (by omega)
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l1.2
      have hl2 := SparsePoly.toMvPoly_litPowTerms F (n := 2 * ψ.numVars + 2)
        (yVar := 2 + ψ.numVars + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l2.1
          (ψ.numVars - 1))
        (xVar := 2 + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l2.1
          (ψ.numVars - 1))
        (d := par.d4) (by omega) (by omega)
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l2.2
      have hl3 := SparsePoly.toMvPoly_litPowTerms F (n := 2 * ψ.numVars + 2)
        (yVar := 2 + ψ.numVars + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l3.1
          (ψ.numVars - 1))
        (xVar := 2 + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l3.1
          (ψ.numVars - 1))
        (d := par.d4) (by omega) (by omega)
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l3.2
      rw [hx0, hl1, hl2, hl3]
      rfl
  rw [htop, hvar, hcl]
  rfl

/-- `compileHomETSparse` is computable in polynomial time with unary exponents. -/
@[fun_prop]
theorem computableInPolyTime_compileHomETSparse :
    ComputableInPolyTime (fun q : Normalized3CNF × HomETSparseParams ↦ compileHomETSparse q.1 q.2)
      (encPair encNormalized3CNF encHomETSparseParams) encSparsePolyUnary := by
  let encIn := encPair encNormalized3CNF encHomETSparseParams
  have hD : ComputableInPolyTime (fun q : Normalized3CNF × HomETSparseParams ↦ homTotalDeg q.1 q.2)
      encIn encUnary := by
    simp_rw [homTotalDeg_spec]; fun_prop
  have hvar : ComputableInPolyTime
      (fun q : Normalized3CNF × HomETSparseParams ↦
        (List.range q.1.numVars).flatMap fun i ↦
          [((1 : ℤ), [(0, homTotalDeg q.1 q.2 - (3 * i + 2) * q.2.d1 - q.2.d2),
              (1, (3 * i + 2) * q.2.d1), (2 + i, q.2.d2)]),
           ((1 : ℤ), [(0, homTotalDeg q.1 q.2 - (3 * i + 3) * q.2.d1 - q.2.d3),
              (1, (3 * i + 3) * q.2.d1), (2 + q.1.numVars + i, q.2.d3)])] ++
          ((List.range (q.2.d3 + 1)).map fun j ↦
            ((Nat.choose q.2.d3 j : ℤ),
              [(0, homTotalDeg q.1 q.2 - (3 * i + 4) * q.2.d1 - q.2.d3),
                (1, (3 * i + 4) * q.2.d1), (2 + q.1.numVars + i, j), (2 + i, q.2.d3 - j)])))
      encIn encTermListUnary := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have hD' : ComputableInPolyTime
        (fun qi : (Normalized3CNF × HomETSparseParams) × ℕ ↦ homTotalDeg qi.1.1 qi.1.2)
        (encPair encIn encUnary) encUnary :=
      hD.comp (by fun_prop)
    have h12 : ComputableInPolyTime
        (fun qi : (Normalized3CNF × HomETSparseParams) × ℕ ↦
          [((1 : ℤ), [(0, homTotalDeg qi.1.1 qi.1.2 - (3 * qi.2 + 2) * qi.1.2.d1 - qi.1.2.d2),
              (1, (3 * qi.2 + 2) * qi.1.2.d1), (2 + qi.2, qi.1.2.d2)]),
           ((1 : ℤ), [(0, homTotalDeg qi.1.1 qi.1.2 - (3 * qi.2 + 3) * qi.1.2.d1 - qi.1.2.d3),
              (1, (3 * qi.2 + 3) * qi.1.2.d1), (2 + qi.1.1.numVars + qi.2, qi.1.2.d3)])])
        (encPair encIn encUnary) encTermListUnary := by
      simp_rw [homTotalDeg_spec]; fun_prop
    have h3 : ComputableInPolyTime
        (fun qi : (Normalized3CNF × HomETSparseParams) × ℕ ↦
          (List.range (qi.1.2.d3 + 1)).map fun j ↦
            ((Nat.choose qi.1.2.d3 j : ℤ),
              [(0, homTotalDeg qi.1.1 qi.1.2 - (3 * qi.2 + 4) * qi.1.2.d1 - qi.1.2.d3),
                (1, (3 * qi.2 + 4) * qi.1.2.d1), (2 + qi.1.1.numVars + qi.2, j),
                (2 + qi.2, qi.1.2.d3 - j)]))
        (encPair encIn encUnary) encTermListUnary := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      have hc : ComputableInPolyTime
          (fun p : ((Normalized3CNF × HomETSparseParams) × ℕ) × ℕ ↦
            (Nat.choose p.1.1.2.d3 p.2 : ℤ))
          (encPair (encPair encIn encUnary) encUnary) encIntBin :=
        ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.binary_choose' (by fun_prop) (by fun_prop))
      exact hc.prod (by simp_rw [homTotalDeg_spec]; fun_prop)
    exact ComputableInPolyTime.listAppend' h12 h3
  have hcl : ComputableInPolyTime
      (fun q : Normalized3CNF × HomETSparseParams ↦
        (List.range q.1.clauses.length).flatMap fun k ↦
          let c := q.1.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
          let l1 := litPowTerms (2 + q.1.numVars + min c.l1.1 (q.1.numVars - 1))
            (2 + min c.l1.1 (q.1.numVars - 1)) q.2.d4 c.l1.2
          let l2 := litPowTerms (2 + q.1.numVars + min c.l2.1 (q.1.numVars - 1))
            (2 + min c.l2.1 (q.1.numVars - 1)) q.2.d4 c.l2.2
          let l3 := litPowTerms (2 + q.1.numVars + min c.l3.1 (q.1.numVars - 1))
            (2 + min c.l3.1 (q.1.numVars - 1)) q.2.d4 c.l3.2
          mulTermLists [((1 : ℤ), [(0, homTotalDeg q.1 q.2 -
            (3 * q.1.numVars + k + 2) * q.2.d1 - 3 * q.2.d4),
            (1, (3 * q.1.numVars + k + 2) * q.2.d1)])]
            (mulTermLists (mulTermLists l1 l2) l3))
      encIn encTermListUnary := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have hclauses : ComputableInPolyTime
        (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦ qk.1.1.clauses)
        (encPair encIn encUnary) (encList encClause3) := by fun_prop
    have hk : ComputableInPolyTime
        (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦ qk.2)
        (encPair encIn encUnary) encUnary := by fun_prop
    have hc : ComputableInPolyTime
        (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦
          qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)
        (encPair encIn encUnary) encClause3 :=
      ComputableInPolyTime.listGetDWithInput hclauses hk
        (⟨(0, false), (0, false), (0, false)⟩ : Clause3)
    have hnv : ComputableInPolyTime
        (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦ qk.1.1.numVars)
        (encPair encIn encUnary) encUnary := by fun_prop
    have hd4 : ComputableInPolyTime
        (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦ qk.1.2.d4)
        (encPair encIn encUnary) encUnary := by fun_prop
    have hlit : ∀ (proj : Clause3 → ℕ × Bool),
        ComputableInPolyTime proj encClause3 (encPair encUnary encBool) →
        ComputableInPolyTime
          (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦
            let l := proj (qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)
            litPowTerms (2 + qk.1.1.numVars + min l.1 (qk.1.1.numVars - 1))
              (2 + min l.1 (qk.1.1.numVars - 1)) qk.1.2.d4 l.2)
          (encPair encIn encUnary) encTermListUnary := by
      intro proj hproj
      have hl : ComputableInPolyTime
          (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦
            proj (qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩))
          (encPair encIn encUnary) (encPair encUnary encBool) := hproj.comp hc
      have hv : ComputableInPolyTime
          (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦
            (proj (qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)).1)
          (encPair encIn encUnary) encUnary :=
        (ComputableInPolyTime.fst encUnary encBool).comp hl
      have hpol : ComputableInPolyTime
          (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦
            (proj (qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)).2)
          (encPair encIn encUnary) encBool :=
        (ComputableInPolyTime.snd encUnary encBool).comp hl
      have hmin : ComputableInPolyTime
          (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦
            min (proj (qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)).1
              (qk.1.1.numVars - 1))
          (encPair encIn encUnary) encUnary :=
        ComputableInPolyTime.unary_min' hv (by fun_prop)
      exact computableInPolyTime_litPowTerms (by fun_prop) (by fun_prop) hd4 hpol
    have hl1 := hlit Clause3.l1 computableInPolyTime_clause_l1
    have hl2 := hlit Clause3.l2 computableInPolyTime_clause_l2
    have hl3 := hlit Clause3.l3 computableInPolyTime_clause_l3
    have hx0 : ComputableInPolyTime
        (fun qk : (Normalized3CNF × HomETSparseParams) × ℕ ↦
          [((1 : ℤ), [(0, homTotalDeg qk.1.1 qk.1.2 -
            (3 * qk.1.1.numVars + qk.2 + 2) * qk.1.2.d1 - 3 * qk.1.2.d4),
            (1, (3 * qk.1.1.numVars + qk.2 + 2) * qk.1.2.d1)])])
        (encPair encIn encUnary) encTermListUnary := by
      simp_rw [homTotalDeg_spec]; fun_prop
    exact computableInPolyTime_mulTermLists hx0 (computableInPolyTime_mulTermLists
      (computableInPolyTime_mulTermLists hl1 hl2) hl3)
  have htop : ComputableInPolyTime (fun q : Normalized3CNF × HomETSparseParams ↦
      [((1 : ℤ), [(0, q.2.d1), (1, homTotalDeg q.1 q.2 - q.2.d1)])])
      encIn encTermListUnary := by
    simp_rw [homTotalDeg_spec]; fun_prop
  have hterms : ComputableInPolyTime
      (fun q : Normalized3CNF × HomETSparseParams ↦ (compileHomETSparse q.1 q.2).terms)
      encIn encTermListUnary :=
    ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' htop hvar) hcl
  have hmk : ComputableInPolyTime
      (fun q : Normalized3CNF × HomETSparseParams ↦
        (2 * q.1.numVars + 2, (compileHomETSparse q.1 q.2).terms))
      encIn (encPair encUnary encTermListUnary) :=
    (by fun_prop : ComputableInPolyTime (fun q : Normalized3CNF × HomETSparseParams ↦
      2 * q.1.numVars + 2) encIn encUnary).prod hterms
  exact ((ComputableInPolyTime.of_eq (f := SparsePoly.equivProd.symm)
    fun _ ↦ by simp [encSparsePolyUnary_spec, SparsePoly.equivProd_symm_spec]).comp hmk).of_enc_eq
    fun _ ↦ rfl

/-- Parameter selection for Theorem 2 Part 2 (`HomETsparse` over characteristic `0`), chosen so
`d₁ = homEtTargetSparsity ψ (etParamsPart2 ψ) = 1 + n (d₃ + 3) + m (d₄ + 1)^2`. -/
@[expose] def etParamsPart2 (ψ : Normalized3CNF) : HomETSparseParams :=
  let d4 := ψ.clauses.length
  let d3 := ψ.clauses.length * (d4 + 1) ^ 2 + 1
  let d2 := 2 * d3
  let d1 := 1 + ψ.numVars * (d3 + 3) + ψ.clauses.length * (d4 + 1) ^ 2
  ⟨d1, d2, d3, d4⟩

/-- `etParamsPart2 ψ` satisfies `ValidHomETSparseParams ψ` whenever `2 ≤ ψ.numVars` and
`1 ≤ ψ.clauses.length`. -/
theorem etParamsPart2_valid {ψ : Normalized3CNF} (hn : 2 ≤ ψ.numVars)
    (hm : 1 ≤ ψ.clauses.length) :
    ValidHomETSparseParams ψ (etParamsPart2 ψ) := by
  dsimp only [etParamsPart2]
  have hd3 : (ψ.clauses.length + 1) ^ 2 + 1 ≤
      ψ.clauses.length * (ψ.clauses.length + 1) ^ 2 + 1 := by
    have := Nat.mul_le_mul_right ((ψ.clauses.length + 1) ^ 2) hm
    omega
  have hn_mul : 2 * (ψ.clauses.length * (ψ.clauses.length + 1) ^ 2 + 1 + 3) ≤
      ψ.numVars * (ψ.clauses.length * (ψ.clauses.length + 1) ^ 2 + 1 + 3) :=
    Nat.mul_le_mul_right _ hn
  have hsq : 3 * ψ.clauses.length + 1 ≤ 2 * ((ψ.clauses.length + 1) ^ 2 + 1) := by
    nlinarith
  refine ⟨?_, ?_, ?_, le_rfl, le_rfl, le_rfl⟩ <;> dsimp only <;> omega

/-- `etParamsPart2` is computable in polynomial time from `encNormalized3CNF` to
`encHomETSparseParams`. -/
@[fun_prop]
theorem computableInPolyTime_etParamsPart2 :
    ComputableInPolyTime etParamsPart2 encNormalized3CNF encHomETSparseParams := by
  have htup : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
      ((etParamsPart2 ψ).d1, (etParamsPart2 ψ).d2, (etParamsPart2 ψ).d3, (etParamsPart2 ψ).d4))
      encNormalized3CNF (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) := by
    dsimp only [etParamsPart2]; fun_prop
  exact (ComputableInPolyTime.of_eq (f := homEtParamsEquiv.symm)
    fun _ ↦ by simp [encHomETSparseParams, homEtParamsEquiv]).comp htup

/-- Theorem 2 (Part 2), reduction form: `ThreeSAT` reduces in polynomial time to
`HomETsparse F` for every field `F` of characteristic `0`. -/
theorem theorem2_part2_reducible (F : Type*) [Field F] [CharZero F] :
    PolyTimeReducible encCNF encETsparse ThreeSAT (HomETsparse F) := by
  refine polyTimeReducible_ThreeSAT_EUThreeSAT.trans ⟨fun φ ↦
      let ψ := normalize3CNF 3 φ
      let par := etParamsPart2 ψ
      (compileHomETSparse ψ par, homEtTargetSparsity ψ par), ?_, ?_⟩
  · have hnorm : ComputableInPolyTime (normalize3CNF 3) encCNF encNormalized3CNF := by fun_prop
    have hpoly : ComputableInPolyTime (fun φ ↦
        compileHomETSparse (normalize3CNF 3 φ) (etParamsPart2 (normalize3CNF 3 φ)))
        encCNF encSparsePolyUnary :=
      computableInPolyTime_compileHomETSparse.comp
        (hnorm.prod (computableInPolyTime_etParamsPart2.comp hnorm))
    have hs_unary : ComputableInPolyTime (fun φ ↦
        homEtTargetSparsity (normalize3CNF 3 φ) (etParamsPart2 (normalize3CNF 3 φ)))
        encCNF encUnary := by
      simp_rw [homEtTargetSparsity_spec]; fun_prop
    exact hpoly.prod (computableInPolyTime_unaryToNat.comp hs_unary)
  · intro φ
    let ψ := normalize3CNF 3 φ
    let par := etParamsPart2 ψ
    have hwf : ψ.WellFormed 3 := normalize3CNF_wellFormed 3 φ
    have hn3 : 3 ≤ ψ.numVars := hwf.2.1
    have hv : ValidHomETSparseParams ψ par :=
      etParamsPart2_valid (by omega) hwf.2.2.1
    have hsatisf_iff : ψ.Satisfiable ↔ φ ∈ EUThreeSAT := normalize3CNF_satisfiable_iff 3 φ
    change φ ∈ EUThreeSAT ↔ _
    rw [← hsatisf_iff]
    dsimp only
    change ψ.Satisfiable ↔ (compileHomETSparse ψ par, homEtTargetSparsity ψ par) ∈ HomETsparse F
    have hhom_ev : (compileHomETSparse ψ par).toMvPoly F = homEtSparsePoly F ψ par :=
      compileHomETSparse_toMvPoly F (by omega) par
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨⟨homTotalDeg ψ par, ?_⟩, homForwardMatrix F ψ.numVars u, 0, ?_⟩
      · rw [hhom_ev]; exact homEtSparsePoly_isHomogeneous F hwf hv
      · rw [hhom_ev]; exact homEtSparsePoly_forward F hwf hu
    · rintro ⟨_, A, b, hsp⟩
      rw [hhom_ev] at hsp
      have htri := homEtSparsePoly_reverse_trichotomy F hwf hv A b
      rcases htri with h1 | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨u, _, hu⟩
      · have hd1_eq : homEtTargetSparsity ψ par = par.d1 := rfl
        exact absurd (h1.trans hsp) (by omega)
      · have : homEtTargetSparsity ψ par + 1 ≤
            1 + (ψ.numVars - 1) * (par.d3 + 3) + (par.d2 + 3) := by
          rw [homEtTargetSparsity_spec]
          have h23 : 2 * par.d3 ≤ par.d2 := hv.two_d3_le_d2
          have h3ge : ψ.clauses.length * (par.d4 + 1) ^ 2 + 1 ≤ par.d3 := hv.d3_ge
          have hmul : ψ.numVars * (par.d3 + 3) = (ψ.numVars - 1) * (par.d3 + 3) + (par.d3 + 3) := by
            rw [← Nat.succ_mul, show (ψ.numVars - 1).succ = ψ.numVars by omega]
          omega
        exact absurd (this.trans h2 |>.trans hsp) (by omega)
      · have : homEtTargetSparsity ψ par + 1 ≤
            1 + (ψ.numVars - 1) * (par.d3 + 3) + (2 * par.d3 + 3) := by
          rw [homEtTargetSparsity_spec]
          have h3ge : ψ.clauses.length * (par.d4 + 1) ^ 2 + 1 ≤ par.d3 := hv.d3_ge
          have hmul : ψ.numVars * (par.d3 + 3) = (ψ.numVars - 1) * (par.d3 + 3) + (par.d3 + 3) := by
            rw [← Nat.succ_mul, show (ψ.numVars - 1).succ = ψ.numVars by omega]
          omega
        exact absurd (this.trans h3 |>.trans hsp) (by omega)
      · refine ⟨u, ?_⟩
        rw [Normalized3CNF.eval_spec, List.all_eq_true]
        intro c hc
        by_contra hcf
        have hfb : c.eval u = false := Bool.eq_false_iff.mpr hcf
        obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hc
        have hk_range : k ∈ Finset.range ψ.clauses.length := Finset.mem_range.mpr hk
        have hfalse_k : (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).eval u =
            false := by
          rw [list_getD_eq_getElem _ _ _ hk, hkc]
          exact hfb
        have hge := hu k hk_range hfalse_k
        have hcomp : homEtTargetSparsity ψ par + 1 ≤
            1 + ψ.numVars * (par.d3 + 3) + (par.d4 + 1) ^ 3 := by
          rw [homEtTargetSparsity_spec]
          have h4 : ψ.clauses.length ≤ par.d4 := hv.d4_ge
          have hmul : ψ.clauses.length * (par.d4 + 1) ^ 2 ≤ par.d4 * (par.d4 + 1) ^ 2 :=
            Nat.mul_le_mul_right _ h4
          have hcube : par.d4 * (par.d4 + 1) ^ 2 + 1 ≤ (par.d4 + 1) ^ 3 := by nlinarith
          omega
        exact absurd (hcomp.trans hge |>.trans hsp) (by omega)

/-- Theorem 2 (Part 2): `HomETsparse F` is `NP`-hard over every field `F` of characteristic `0`. -/
theorem theorem2_part2 (F : Type*) [Field F] [CharZero F] :
    NPHard encETsparse (HomETsparse F) :=
  ThreeSAT_npHard.trans (theorem2_part2_reducible F)

end HomCompilerAndTheorem2

end Papers.lipics_icalp_2024_16
