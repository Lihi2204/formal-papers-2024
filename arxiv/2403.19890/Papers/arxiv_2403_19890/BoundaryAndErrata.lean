module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin D. Stubbs, Simon Becker, Lin Lin, "On
   the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems",
   arXiv:2403.19890 (v1), https://arxiv.org/abs/2403.19890. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19890.TBGValleySpin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 1.2 Open Conjecture, `1 × 1` Grid Counterexamples, and Non-Vacuity Witness

This module states the Section 1.2 many-body ground-state span conjecture as a canonical `Prop`,
constructs explicit `nkx = nky = 1` counterexamples on `exampleTBG2ZeroMode` and
`exampleCoulombPotential` demonstrating that a grid non-degeneracy hypothesis is necessary in
Theorems 1–3 (`thm:tbg-2`, `thm:tbg-2-valley`, `thm:tbg-2-valley-spin`) (while `∃ k₀, k₀ ≠ -k₀`,
i.e. `3 ≤ max nkx nky`, is the sufficient condition used in the paper's proofs), and verifies joint
intended-domain non-vacuity of all hypotheses of Theorems 1–3 on genuine chiral TBG-2 data.

## Main declarations

- `Papers.arxiv_2403_19890.ManyBodyGroundStatesSpanConjecture`,
  `Papers.arxiv_2403_19890.manyBodyGroundStatesSpanConjecture_iff`: the Section 1.2 open
  conjecture on the span of Hartree-Fock ground states.
- `Papers.arxiv_2403_19890.tbg2_spinless_counterexample_1x1`,
  `Papers.arxiv_2403_19890.tbg2_valley_counterexample_1x1`,
  `Papers.arxiv_2403_19890.tbg2_valley_spin_counterexample_1x1`: explicit `nkx = nky = 1`
  counterexamples for Theorems 1–3.
- `Papers.arxiv_2403_19890.exists_tbg2_intended_domain_witness`: joint non-vacuity witness for
  Theorems 1–3 on `exampleTBG2ZeroMode` and `exampleCoulombPotential`.

## Source correspondence

Formalizes the Section 1.2 Conjecture and the boundary analysis of Theorems 1–3 (`thm:tbg-2`,
`thm:tbg-2-valley`, `thm:tbg-2-valley-spin`) of `arXiv:2403.19890v1`, including the
`nkx = nky = 1` counterexamples when no grid non-degeneracy hypothesis is assumed (see
`README.md#formalization-notes`).
-/

public section

open QuantumInformation
open scoped ComplexOrder InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2403_19890

section ConjectureErrataAndNonVacuity

/-- Open conjecture on the many-body ground-state manifold: every many-body ground state of a
frustration-free flat-band interacting Hamiltonian `Ĥ_FBI` lies in the `ℂ`-linear span of its
half-filled Hartree-Fock (Slater determinant) ground states. -/
def ManyBodyGroundStatesSpanConjecture {M nkx nky : ℕ} [NeZero nkx] [NeZero nky]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S) : Prop :=
  ∀ Φ : FermionicFock (ModeIndex M nkx nky), IsManyBodyGroundState S V Φ →
    Φ ∈ Submodule.span ℂ { Ψ : FermionicFock (ModeIndex M nkx nky) |
      ∃ v : Fin (M * nkx * nky) → EuclideanSpace ℂ (ModeIndex M nkx nky),
        Orthonormal ℂ v ∧ Ψ = slaterDet v ∧ IsManyBodyGroundState S V Ψ }

lemma manyBodyGroundStatesSpanConjecture_iff {M nkx nky : ℕ} [NeZero nkx] [NeZero nky]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S) :
    ManyBodyGroundStatesSpanConjecture S V ↔
      ∀ Φ : FermionicFock (ModeIndex M nkx nky), IsManyBodyGroundState S V Φ →
        Φ ∈ Submodule.span ℂ { Ψ : FermionicFock (ModeIndex M nkx nky) |
          ∃ v : Fin (M * nkx * nky) → EuclideanSpace ℂ (ModeIndex M nkx nky),
            Orthonormal ℂ v ∧ Ψ = slaterDet v ∧ IsManyBodyGroundState S V Ψ } := by rfl

private lemma gridAssumption_one_by_one {M : ℕ} {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (S : FlatBandSystem M 1 1 ℋ) :
    S.GridAssumption :=
  S.gridAssumption_iff.mpr fun k k' ↦ ⟨0, fun _ ↦ k, rfl, Subsingleton.elim k k', Fin.elim0⟩

private lemma spinless_1x1_formFactor_scalar (Z : TBG2ZeroMode) (q' : ℤ × ℤ) :
    (tbgSpinlessBloch Z 1 1).toFlatBandSystem.formFactorGrid 0 q' 0 0 =
      (tbgSpinlessBloch Z 1 1).toFlatBandSystem.formFactorGrid 0 q' 1 1 := by
  have hrec : q' = recipLift 1 1 q' := by ext <;> simp [recipLift_apply]
  rw [hrec]
  have hsum := tbgSpinlessBloch_sum_rule Z 1 1 q'
  have htr : (∑ k : KGrid 1 1,
      ((tbgSpinlessBloch Z 1 1).toFlatBandSystem.formFactorGrid k (recipLift 1 1 q') *
        Matrix.diagonal ![1, -1]).trace) =
      (tbgSpinlessBloch Z 1 1).toFlatBandSystem.formFactorGrid 0 (recipLift 1 1 q') 0 0 -
      (tbgSpinlessBloch Z 1 1).toFlatBandSystem.formFactorGrid 0 (recipLift 1 1 q') 1 1 := by
    rw [Finset.sum_eq_single (0 : KGrid 1 1) (fun k _ hk ↦ absurd (Subsingleton.elim k 0) hk)
      (by simp)]
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag, Matrix.mul_diagonal, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_neg]; ring
  rw [htr, sub_eq_zero] at hsum; exact hsum

/-- Spinless chiral TBG-2 counterexample on the `1 × 1` grid `K = {0}`: `GridAssumption` holds
automatically and `Λ_0(q')` is scalar, so `(1/2) [[1, 1], [1, 1]]` is a half-filled Hartree-Fock
ground state distinct from `diag(1, 0)` and `diag(0, 1)`. -/
theorem tbg2_spinless_counterexample_1x1 :
    let S := (tbgSpinlessBloch exampleTBG2ZeroMode 1 1).toFlatBandSystem
    let V := exampleCoulombPotential S
    let P₀ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • !![1, 1; 1, 1]
    let P : Matrix (ModeIndex 1 1 1) (ModeIndex 1 1 1) ℂ := Matrix.of fun a b ↦ P₀ a.band b.band
    S.GridAssumption ∧ IsHFGroundState S V P ∧
      block P 0 0 ≠ Matrix.diagonal ![1, 0] ∧ block P 0 0 ≠ Matrix.diagonal ![0, 1] := by
  intro S V P₀ P
  refine ⟨gridAssumption_one_by_one S, ?_, ?_, ?_⟩
  · have htrans : IsTranslationInvariant P :=
      (isTranslationInvariant_iff P).mpr fun k k' hne ↦ absurd (Subsingleton.elim k k') hne
    have hdiag : ∀ k : KGrid 1 1, block P k k = P₀ := fun k ↦ by ext m n; simp [P]
    rw [block_diag_const_isHFGroundState_iff S V htrans hdiag]
    have hff_scalar (q' : ℤ × ℤ) :
        S.formFactorGrid 0 q' = (S.formFactorGrid 0 q' 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hsc := spinless_1x1_formFactor_scalar exampleTBG2ZeroMode q'
      have h01 := tbgSpinlessBloch_formFactor_diag exampleTBG2ZeroMode 1 1 0 q' 0 1 (by decide)
      have h10 := tbgSpinlessBloch_formFactor_diag exampleTBG2ZeroMode 1 1 0 q' 1 0 (by decide)
      ext i j; dsimp only [S]
      fin_cases i <;> fin_cases j <;> simp [h01, h10, hsc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [P₀]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [P₀, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.trace, Fin.sum_univ_two]
      simp only [Matrix.diag, P₀, Matrix.smul_apply, smul_eq_mul, Fin.isValue]; norm_num
    · intro G
      rw [Finset.sum_eq_single (0 : KGrid 1 1) (fun k _ hk ↦ absurd (Subsingleton.elim k 0) hk)
        (by simp), hff_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
      have htr0 : (P₀ - (1 / 2 : ℂ) • 1).trace = 0 := by
        rw [Matrix.trace, Fin.sum_univ_two]
        simp only [Matrix.diag, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, P₀, Fin.isValue]; norm_num
      rw [htr0, mul_zero]
    · intro k q'
      rw [Subsingleton.elim k 0, hff_scalar]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · intro heq; have := congrFun (congrFun heq 0) 1; norm_num [P, P₀] at this
  · intro heq; have := congrFun (congrFun heq 0) 1; norm_num [P, P₀] at this

/-- Valleyful spinless chiral TBG-2 counterexample on the `1 × 1` grid `K = {0}`: `GridAssumption`
holds and `(1/2) [[1,1,0,0],[1,1,0,0],[0,0,1,1],[0,0,1,1]]` is a half-filled Hartree-Fock ground
state outside all three `U(2) × U(2)` orbits. -/
theorem tbg2_valley_counterexample_1x1 :
    let S := (tbgValleyBloch exampleTBG2ZeroMode 1 1).toFlatBandSystem
    let V := exampleCoulombPotential S
    let P₀ : Matrix (Fin 4) (Fin 4) ℂ :=
      (1 / 2 : ℂ) • !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1]
    let P : Matrix (ModeIndex 2 1 1) (ModeIndex 2 1 1) ℂ := Matrix.of fun a b ↦ P₀ a.band b.band
    S.GridAssumption ∧ IsHFGroundState S V P ∧
      ∀ (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) (R₀ : Matrix (Fin 4) (Fin 4) ℂ),
        (R₀ = Matrix.diagonal ![1, 0, 0, 1] ∨ R₀ = Matrix.diagonal ![1, 1, 0, 0] ∨
         R₀ = Matrix.diagonal ![0, 1, 1, 0]) →
        block P 0 0 ≠ valleySymGroup U₁ U₂ * R₀ * (valleySymGroup U₁ U₂)ᴴ := by
  intro S V P₀ P
  refine ⟨gridAssumption_one_by_one S, ?_, ?_⟩
  · have htrans : IsTranslationInvariant P :=
      (isTranslationInvariant_iff P).mpr fun k k' hne ↦ absurd (Subsingleton.elim k k') hne
    have hdiag : ∀ k : KGrid 1 1, block P k k = P₀ := fun k ↦ by ext m n; simp [P]
    rw [block_diag_const_isHFGroundState_iff S V htrans hdiag]
    have hff_scalar (q' : ℤ × ℤ) :
        S.formFactorGrid 0 q' =
          ((tbgSpinlessBloch exampleTBG2ZeroMode 1 1).toFlatBandSystem.formFactorGrid 0 q' 0 0) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      have hsc := spinless_1x1_formFactor_scalar exampleTBG2ZeroMode q'
      rw [show S.formFactorGrid 0 q' = _ from
        tbgValleyBloch_formFactor_eq exampleTBG2ZeroMode 1 1 0 q']
      ext i j; fin_cases i <;> fin_cases j <;> simp [hsc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [P₀]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [P₀, Matrix.mul_apply, Fin.sum_univ_four]
    · rw [Matrix.trace, Fin.sum_univ_four]
      simp only [Matrix.diag, P₀, Matrix.smul_apply, smul_eq_mul, Fin.isValue]; norm_num
    · intro G
      rw [Finset.sum_eq_single (0 : KGrid 1 1) (fun k _ hk ↦ absurd (Subsingleton.elim k 0) hk)
        (by simp), hff_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
      have htr0 : (P₀ - (1 / 2 : ℂ) • 1).trace = 0 := by
        norm_num [P₀, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
      rw [htr0, mul_zero]
    · intro k q'
      rw [Subsingleton.elim k 0, hff_scalar]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · intro U₁ U₂ R₀ hR₀ heq
    have hcomm_orbit : chernOpValley * (valleySymGroup U₁ U₂ * R₀ * (valleySymGroup U₁ U₂)ᴴ) -
        (valleySymGroup U₁ U₂ * R₀ * (valleySymGroup U₁ U₂)ᴴ) * chernOpValley = 0 := by
      have hR_blk : ∃ f g : Fin 2 → ℂ,
          R₀ = valleyPerm *
            (Matrix.fromBlocks (Matrix.diagonal f) 0 0 (Matrix.diagonal g)).submatrix
              (finHalfSumEquiv2) (finHalfSumEquiv2) * valleyPerm := by
        rcases hR₀ with rfl | rfl | rfl
        · exact ⟨![1, 1], ![0, 0], by simpa using (valley_block_diagonal_eq ![1, 1] ![0, 0]).symm⟩
        · exact ⟨![1, 0], ![0, 1], by simpa using (valley_block_diagonal_eq ![1, 0] ![0, 1]).symm⟩
        · exact ⟨![0, 0], ![1, 1], by simpa using (valley_block_diagonal_eq ![0, 0] ![1, 1]).symm⟩
      obtain ⟨f, g, hR⟩ := hR_blk
      rw [hR, valley_unitary_conj_blockDiag, sub_eq_zero, chernOpValley_def]
      exact (valley_diag_comm_of_blockDiag 1 (-1) _ _).symm
    rw [← heq] at hcomm_orbit
    have h01 := congrFun (congrFun hcomm_orbit 0) 1
    norm_num [chernOpValley_def, P, P₀, Matrix.mul_diagonal, Matrix.diagonal_mul] at h01

/-- Valleyful and spinful chiral TBG-2 counterexample on the `1 × 1` grid `K = {0}`:
`GridAssumption` holds and a Chern-mixing half-filled orthogonal projection is a Hartree-Fock
ground state outside all five `U(4) × U(4)` orbits. -/
theorem tbg2_valley_spin_counterexample_1x1 :
    let S := (tbgValleySpinBloch exampleTBG2ZeroMode 1 1).toFlatBandSystem
    let V := exampleCoulombPotential S
    let P₀ : Matrix (Fin 8) (Fin 8) ℂ := Matrix.of fun i j ↦
      if i.val / 2 = j.val / 2 then (1 / 2 : ℂ) else 0
    let P : Matrix (ModeIndex 4 1 1) (ModeIndex 4 1 1) ℂ := Matrix.of fun a b ↦ P₀ a.band b.band
    S.GridAssumption ∧ IsHFGroundState S V P ∧
      ∀ (U₁ U₂ : Matrix.unitaryGroup (Fin 4) ℂ) (R₀ : Matrix (Fin 8) (Fin 8) ℂ),
        (R₀ = Matrix.diagonal ![1, 0, 0, 1, 1, 0, 0, 1] ∨
         R₀ = Matrix.diagonal ![1, 1, 0, 1, 1, 0, 0, 0] ∨
         R₀ = Matrix.diagonal ![1, 1, 1, 1, 0, 0, 0, 0] ∨
         R₀ = Matrix.diagonal ![0, 0, 1, 0, 0, 1, 1, 1] ∨
         R₀ = Matrix.diagonal ![0, 1, 1, 0, 0, 1, 1, 0]) →
        block P 0 0 ≠ valleySpinSymGroup U₁ U₂ * R₀ * (valleySpinSymGroup U₁ U₂)ᴴ := by
  intro S V P₀ P
  refine ⟨gridAssumption_one_by_one S, ?_, ?_⟩
  · have htrans : IsTranslationInvariant P :=
      (isTranslationInvariant_iff P).mpr fun k k' hne ↦ absurd (Subsingleton.elim k k') hne
    have hdiag : ∀ k : KGrid 1 1, block P k k = P₀ := fun k ↦ by ext m n; simp [P]
    rw [block_diag_const_isHFGroundState_iff S V htrans hdiag]
    have hff_scalar (q' : ℤ × ℤ) :
        S.formFactorGrid 0 q' =
          ((tbgSpinlessBloch exampleTBG2ZeroMode 1 1).toFlatBandSystem.formFactorGrid 0 q' 0 0) •
            (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
      have hsc := spinless_1x1_formFactor_scalar exampleTBG2ZeroMode q'
      rw [show S.formFactorGrid 0 q' = _ from
        tbgValleySpinBloch_formFactor_eq exampleTBG2ZeroMode 1 1 0 q']
      ext i j; fin_cases i <;> fin_cases j <;> simp [hsc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [P₀]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [P₀, Matrix.mul_apply, Fin.sum_univ_eight]
    · norm_num [P₀, Matrix.trace, Matrix.diag, Fin.sum_univ_eight]
    · intro G
      rw [Finset.sum_eq_single (0 : KGrid 1 1) (fun k _ hk ↦ absurd (Subsingleton.elim k 0) hk)
        (by simp), hff_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
      have htr0 : (P₀ - (1 / 2 : ℂ) • 1).trace = 0 := by
        norm_num [P₀, Matrix.trace, Matrix.diag, Fin.sum_univ_eight]
      rw [htr0, mul_zero]
    · intro k q'
      rw [Subsingleton.elim k 0, hff_scalar]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · intro U₁ U₂ R₀ hR₀ heq
    have hcomm_orbit : chernOpValleySpin *
          (valleySpinSymGroup U₁ U₂ * R₀ * (valleySpinSymGroup U₁ U₂)ᴴ) -
        (valleySpinSymGroup U₁ U₂ * R₀ * (valleySpinSymGroup U₁ U₂)ᴴ) * chernOpValleySpin = 0 := by
      have hR_blk : ∃ f g : Fin 4 → ℂ,
          R₀ = valleySpinPermᴴ *
            (Matrix.fromBlocks (Matrix.diagonal f) 0 0 (Matrix.diagonal g)).submatrix
              (finHalfSumEquiv4) (finHalfSumEquiv4) * valleySpinPerm := by
        rcases hR₀ with rfl | rfl | rfl | rfl | rfl
        · exact ⟨![1, 1, 1, 1], ![0, 0, 0, 0],
            by simpa using (valleySpin_block_diagonal_eq ![1, 1, 1, 1] ![0, 0, 0, 0]).symm⟩
        · exact ⟨![1, 1, 1, 0], ![1, 0, 0, 0],
            by simpa using (valleySpin_block_diagonal_eq ![1, 1, 1, 0] ![1, 0, 0, 0]).symm⟩
        · exact ⟨![1, 1, 0, 0], ![1, 1, 0, 0],
            by simpa using (valleySpin_block_diagonal_eq ![1, 1, 0, 0] ![1, 1, 0, 0]).symm⟩
        · exact ⟨![0, 0, 0, 1], ![0, 1, 1, 1],
            by simpa using (valleySpin_block_diagonal_eq ![0, 0, 0, 1] ![0, 1, 1, 1]).symm⟩
        · exact ⟨![0, 0, 0, 0], ![1, 1, 1, 1],
            by simpa using (valleySpin_block_diagonal_eq ![0, 0, 0, 0] ![1, 1, 1, 1]).symm⟩
      obtain ⟨f, g, hR⟩ := hR_blk
      rw [hR, valleySpin_unitary_conj_blockDiag, sub_eq_zero, chernOpValleySpin_def]
      exact (valleySpin_diag_comm_of_blockDiag 1 (-1) _ _).symm
    rw [← heq] at hcomm_orbit
    have h01 := congrFun (congrFun hcomm_orbit 0) 1
    norm_num [chernOpValleySpin_def, P, P₀, Matrix.mul_diagonal, Matrix.diagonal_mul] at h01

private lemma exists_k_ne_neg_of_three_le {nkx nky : ℕ} [NeZero nkx] [NeZero nky]
    (h : 3 ≤ max nkx nky) : ∃ k₀ : KGrid nkx nky, k₀ ≠ -k₀ := by
  have hz (n : ℕ) [NeZero n] (hn : 3 ≤ n) : ∃ a : ZMod n, a ≠ -a := by
    refine ⟨(1 : ZMod n), fun h1 ↦ ?_⟩
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      calc ((2 : ℕ) : ZMod n) = (1 : ZMod n) + 1 := by norm_num
        _ = (-1 : ZMod n) + 1 := by rw [← h1]
        _ = 0 := neg_add_cancel 1
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).mp h2)
    omega
  rcases le_max_iff.mp h with hx | hy
  · obtain ⟨a, ha⟩ := hz nkx hx; exact ⟨(a, 0), fun h1 ↦ ha (congrArg Prod.fst h1)⟩
  · obtain ⟨b, hb⟩ := hz nky hy; exact ⟨(0, b), fun h1 ↦ hb (congrArg Prod.snd h1)⟩

/-- **Joint intended-domain non-vacuity for Theorems 1–3**: on the genuine non-degenerate chiral
TBG-2 zero mode `exampleTBG2ZeroMode`, there exists a finite Brillouin-zone grid `(nkx, nky)` with
`nkx ≥ 3` and `nky ≥ 3` simultaneously satisfying `GridAssumption` for the spinless, valleyful,
and valley-plus-spin models, `∃ k₀ : KGrid nkx nky, k₀ ≠ -k₀`, and carrying explicit Hartree-Fock
ground states for all three models. -/
theorem exists_tbg2_intended_domain_witness :
    ∃ (nkx nky : ℕ) (_ : NeZero nkx) (_ : NeZero nky),
      3 ≤ nkx ∧ 3 ≤ nky ∧
      (tbgSpinlessBloch exampleTBG2ZeroMode nkx nky).toFlatBandSystem.GridAssumption ∧
      (tbgValleyBloch exampleTBG2ZeroMode nkx nky).toFlatBandSystem.GridAssumption ∧
      (tbgValleySpinBloch exampleTBG2ZeroMode nkx nky).toFlatBandSystem.GridAssumption ∧
      (∃ k₀ : KGrid nkx nky, k₀ ≠ -k₀) ∧
      (∃ P₁, IsHFGroundState (tbgSpinlessBloch exampleTBG2ZeroMode nkx nky).toFlatBandSystem
        (exampleCoulombPotential _) P₁) ∧
      (∃ P₂, IsHFGroundState (tbgValleyBloch exampleTBG2ZeroMode nkx nky).toFlatBandSystem
        (exampleCoulombPotential _) P₂) ∧
      (∃ P₃, IsHFGroundState (tbgValleySpinBloch exampleTBG2ZeroMode nkx nky).toFlatBandSystem
        (exampleCoulombPotential _) P₃) := by
  obtain ⟨N₀, _, hN₀⟩ := exists_gridAssumption_tbg exampleTBG2ZeroMode
  let N := max N₀ 3
  have hN3 : 3 ≤ N := le_max_right N₀ 3
  have : NeZero N := ⟨by omega⟩
  obtain ⟨hg1, hg2, hg3⟩ := hN₀ N N (le_max_left N₀ 3) (le_max_left N₀ 3)
  have hk0 : ∃ k₀ : KGrid N N, k₀ ≠ -k₀ := exists_k_ne_neg_of_three_le (by omega)
  refine ⟨N, N, inferInstance, inferInstance, hN3, hN3, hg1, hg2, hg3, hk0, ?_, ?_, ?_⟩
  · let P₁ : Matrix (ModeIndex 1 N N) (ModeIndex 1 N N) ℂ :=
      Matrix.of fun a b ↦ if a.mom = b.mom then Matrix.diagonal ![1, 0] a.band b.band else 0
    refine ⟨P₁, (tbg2_spinless_ground_states exampleTBG2ZeroMode _ hg1 hk0 P₁).mpr
      ⟨(isTranslationInvariant_iff P₁).mpr fun k k' hne ↦ by ext m n; simp [P₁, hne],
        Or.inl fun k ↦ by ext m n; simp [P₁]⟩⟩
  · let P₂ : Matrix (ModeIndex 2 N N) (ModeIndex 2 N N) ℂ :=
      Matrix.of fun a b ↦ if a.mom = b.mom then Matrix.diagonal ![1, 0, 0, 1] a.band b.band else 0
    refine ⟨P₂, (tbg2_valley_ground_states exampleTBG2ZeroMode _ hg2 hk0 P₂).mpr
      ⟨(isTranslationInvariant_iff P₂).mpr fun k k' hne ↦ by ext m n; simp [P₂, hne],
        1, 1, Matrix.diagonal ![1, 0, 0, 1],
        Or.inl rfl, fun k ↦ by rw [valley_qh_orbit_pos 1 1]; ext m n; simp [P₂]⟩⟩
  · let P₃ : Matrix (ModeIndex 4 N N) (ModeIndex 4 N N) ℂ :=
      Matrix.of fun a b ↦
        if a.mom = b.mom then Matrix.diagonal ![1, 0, 0, 1, 1, 0, 0, 1] a.band b.band else 0
    refine ⟨P₃, (tbg2_valley_spin_ground_states exampleTBG2ZeroMode _ hg3 hk0 P₃).mpr
      ⟨(isTranslationInvariant_iff P₃).mpr fun k k' hne ↦ by ext m n; simp [P₃, hne],
        1, 1, Matrix.diagonal ![1, 0, 0, 1, 1, 0, 0, 1], Or.inl rfl, fun k ↦ ?_⟩⟩
    rw [valleySpinSymGroup_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext m n; simp [P₃]

end ConjectureErrataAndNonVacuity

end Papers.arxiv_2403_19890
