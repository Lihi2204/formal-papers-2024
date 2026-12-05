module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Arati, P. Devaraj, Shankhadeep Mondal,
   "Optimal dual pairs of frames for erasures", arXiv:2412.15709,
   https://arxiv.org/abs/2412.15709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2412_15709.Frobenius
public import Papers.arxiv_2412_15709.NumericalRadius
public import Papers.arxiv_2412_15709.Spectral

/-!
# Relations Between Frobenius, Spectral, and Numerical-Radius Optimal Dual Pairs

Comparative analysis of the `1`-erasure optimal dual pairs under the Frobenius norm, spectral
radius, and numerical radius, strictness of the inclusions via the `3`-vector frame in `ℂ²`,
equivalence of the three criteria for tight frames with their canonical duals, and concrete
non-degenerate intended-domain witnesses (the complex Mercedes--Benz equiangular Parseval frame)
inhabiting all multi-erasure optimality hypotheses simultaneously.

Note on inner-product convention: Lean's `⟪x, y⟫_ℂ` is conjugate-linear in `x` and linear in `y`,
whereas the source preprint writes `\langle y, x \rangle` linearly in the first argument and
conjugate-linearly in the second.

## Main declarations

* `frobOptimalOne_subset_specOptimalOne`, `mem_specOptimalOne_of_mem_frobOptimalOne`:
  `\mathcal{F}^{(1)} \subseteq \mathcal{R}^{(1)}`.
* `frobOptimalOne_eq_numOptimalOne`, `mem_frobOptimalOne_iff_mem_numOptimalOne`:
  `\mathcal{F}^{(1)} = \mathcal{N}^{(1)}`.
* `numOptimalOne_subset_specOptimalOne`, `mem_specOptimalOne_of_mem_numOptimalOne`:
  `\mathcal{N}^{(1)} \subseteq \mathcal{R}^{(1)}`.
* `mem_specOptimalOne_example5point2`, `not_mem_frobOptimalOne_example5point2`,
  `exists_mem_specOptimalOne_not_mem_frobOptimalOne`,
  `exists_mem_specOptimalOne_not_mem_numOptimalOne`: strictness witnesses showing the converses of
  `\mathcal{F}^{(1)} \subseteq \mathcal{R}^{(1)}` and
  `\mathcal{N}^{(1)} \subseteq \mathcal{R}^{(1)}` need not hold.
* `canonicalDual_mem_optimalOne_tfae_of_isTight`: for any tight frame `F`, membership of
  `(F, canonicalDual ℂ F)` in `\mathcal{F}^{(1)}`, `\mathcal{R}^{(1)}`, and `\mathcal{N}^{(1)}`
  are equivalent.
* `mercedesBenzComplex`, `isEqualNormParseval_mercedesBenzComplex`,
  `isEquiangular_mercedesBenzComplex`, `isTwoUniform_mercedesBenzComplex`,
  `mem_frobOptimalDualPairs_mercedesBenzComplex`, `mem_specOptimalTwo_mercedesBenzComplex`,
  `mem_numOptimalOne_mercedesBenzComplex`: concrete `(3, 2)` complex equiangular Parseval frame
  witnessing joint intended-domain non-vacuity across all optimal-erasure characterizations.

## Source correspondence

Corresponds to Section 6 ("Relations between the optimal dual pairs", lines 505--528) of
`main.tex`:
* `T:6.1`: `frobOptimalOne_subset_specOptimalOne`, `frobOptimalOne_eq_numOptimalOne`,
  `numOptimalOne_subset_specOptimalOne`.
* Non-converse remark (line 515) via `Eg:5.2`: `mem_specOptimalOne_example5point2`,
  `not_mem_frobOptimalOne_example5point2`, `exists_mem_specOptimalOne_not_mem_frobOptimalOne`,
  `exists_mem_specOptimalOne_not_mem_numOptimalOne`.
* Tight-frame canonical-dual equivalence (lines 517--528):
  `canonicalDual_mem_optimalOne_tfae_of_isTight`.
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2412_15709

section InclusionRelations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Every `1`-erasure Frobenius optimal dual pair is `1`-erasure numerically optimal, and vice
versa: `FrobOptimalDualPairs H N 1 = NumOptimalDualPairs H N 1`. -/
theorem frobOptimalOne_eq_numOptimalOne (N : ℕ) :
    FrobOptimalDualPairs H N 1 = NumOptimalDualPairs H N 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext ⟨F, G⟩
    have hf : ∀ A B : Fin 0 → H, frobMaxError A B 1 = 0 := fun A B ↦ by
      have hempty : erasureSubsets 0 1 = ∅ := by
        ext Λ
        simp only [mem_erasureSubsets_iff, Finset.notMem_empty, iff_false]
        intro hcard
        have hle := Finset.card_le_univ Λ
        simp only [Fintype.card_fin] at hle
        omega
      simp [frobMaxError_def, hempty]
    have hn : ∀ A B : Fin 0 → H, numMaxError A B 1 = 0 := fun A B ↦ by
      have hempty : erasureSubsets 0 1 = ∅ := by
        ext Λ
        simp only [mem_erasureSubsets_iff, Finset.notMem_empty, iff_false]
        intro hcard
        have hle := Finset.card_le_univ Λ
        simp only [Fintype.card_fin] at hle
        omega
      simp [numMaxError_def, hempty]
    have hf0 : frobOptInf H 0 1 = 0 := by
      rw [frobOptInf_succ]
      have hsub : (fun p : (Fin 0 → H) × (Fin 0 → H) ↦ frobMaxError p.1 p.2 1) ''
          FrobOptimalDualPairs H 0 0 ⊆ {0} := by
        rintro _ ⟨p, _, rfl⟩
        exact Set.mem_singleton_iff.mpr (hf p.1 p.2)
      rcases Set.eq_empty_or_nonempty (FrobOptimalDualPairs H 0 0) with hemp | ⟨p₀, hp₀⟩
      · simp [hemp]
      · have himg :
            (fun p : (Fin 0 → H) × (Fin 0 → H) ↦ frobMaxError p.1 p.2 1) ''
              FrobOptimalDualPairs H 0 0 = {0} :=
          Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ⟨p₀, hp₀, hf p₀.1 p₀.2⟩)
        rw [himg, csInf_singleton]
    have hn0 : numOptInf H 0 1 = 0 := by
      rw [numOptInf_succ]
      have hsub : (fun p : (Fin 0 → H) × (Fin 0 → H) ↦ numMaxError p.1 p.2 1) ''
          NumOptimalDualPairs H 0 0 ⊆ {0} := by
        rintro _ ⟨p, _, rfl⟩
        exact Set.mem_singleton_iff.mpr (hn p.1 p.2)
      rcases Set.eq_empty_or_nonempty (NumOptimalDualPairs H 0 0) with hemp | ⟨p₀, hp₀⟩
      · simp [hemp]
      · have himg :
            (fun p : (Fin 0 → H) × (Fin 0 → H) ↦ numMaxError p.1 p.2 1) ''
              NumOptimalDualPairs H 0 0 = {0} :=
          Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ⟨p₀, hp₀, hn p₀.1 p₀.2⟩)
        rw [himg, csInf_singleton]
    simp only [mem_frobOptimalDualPairs_succ, mem_frobOptimalDualPairs_zero,
      mem_numOptimalDualPairs_succ, mem_numOptimalDualPairs_zero, hf F G, hn F G, hf0, hn0]
  · ext ⟨F, G⟩
    rw [mem_frobOptimalOne_iff hN, mem_numOptimalOne_iff hN]

/-- Pointwise membership equivalence `(F, G) ∈ FrobOptimalDualPairs H N 1 ↔
(F, G) ∈ NumOptimalDualPairs H N 1`. -/
theorem mem_frobOptimalOne_iff_mem_numOptimalOne {N : ℕ} {F G : Fin N → H} :
    (F, G) ∈ FrobOptimalDualPairs H N 1 ↔ (F, G) ∈ NumOptimalDualPairs H N 1 := by
  rw [frobOptimalOne_eq_numOptimalOne N]

/-- Every `1`-erasure Frobenius optimal dual pair is `1`-erasure spectrally optimal:
`FrobOptimalDualPairs H N 1 ⊆ SpecOptimalDualPairs H N 1`. -/
theorem frobOptimalOne_subset_specOptimalOne (N : ℕ) :
    FrobOptimalDualPairs H N 1 ⊆ SpecOptimalDualPairs H N 1 := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  intro ⟨F, G⟩ hmem
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hpair : IsDualPair F G := isDualPair_of_mem_frobOptimalDualPairs hmem
    have hdim : finrank ℂ H = 0 := Nat.eq_zero_of_le_zero (finrank_le_card_of_isDualPair hpair)
    exact specOptimalDualPairs_antitone 0 (by omega : 1 ≤ 2)
      (mem_specOptimalTwo_of_finrank_eq hdim hpair)
  · exact (mem_specOptimalOne_iff_isOneUniform hN).mpr (isOneUniform_of_mem_frobOptimalOne hN hmem)

/-- Pointwise inclusion from `FrobOptimalDualPairs H N 1` to `SpecOptimalDualPairs H N 1`. -/
theorem mem_specOptimalOne_of_mem_frobOptimalOne {N : ℕ} {F G : Fin N → H}
    (h : (F, G) ∈ FrobOptimalDualPairs H N 1) :
    (F, G) ∈ SpecOptimalDualPairs H N 1 :=
  frobOptimalOne_subset_specOptimalOne N h

/-- Every `1`-erasure numerically optimal dual pair is `1`-erasure spectrally optimal:
`NumOptimalDualPairs H N 1 ⊆ SpecOptimalDualPairs H N 1`. -/
theorem numOptimalOne_subset_specOptimalOne (N : ℕ) :
    NumOptimalDualPairs H N 1 ⊆ SpecOptimalDualPairs H N 1 := by
  rw [← frobOptimalOne_eq_numOptimalOne N]
  exact frobOptimalOne_subset_specOptimalOne N

/-- Pointwise inclusion from `NumOptimalDualPairs H N 1` to `SpecOptimalDualPairs H N 1`. -/
theorem mem_specOptimalOne_of_mem_numOptimalOne {N : ℕ} {F G : Fin N → H}
    (h : (F, G) ∈ NumOptimalDualPairs H N 1) :
    (F, G) ∈ SpecOptimalDualPairs H N 1 :=
  numOptimalOne_subset_specOptimalOne N h

end InclusionRelations

section StrictInclusions

/-- `(example5point2Frame, example5point2Dual)` is `1`-erasure spectrally optimal in
`EuclideanSpace ℂ (Fin 2)`. -/
theorem mem_specOptimalOne_example5point2 :
    (example5point2Frame, example5point2Dual) ∈
      SpecOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1 :=
  (mem_specOptimalOne_iff_isOneUniform (by norm_num : 0 < 3)).mpr isOneUniform_example5point2

/-- `(example5point2Frame, example5point2Dual)` is not `1`-erasure Frobenius optimal in
`EuclideanSpace ℂ (Fin 2)`. -/
theorem not_mem_frobOptimalOne_example5point2 :
    (example5point2Frame, example5point2Dual) ∉
      FrobOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1 := by
  rw [frobOptimalOne_eq_numOptimalOne 3]
  exact not_mem_numOptimalOne_example5point2

/-- Strictness witness for `FrobOptimalDualPairs ⊂ SpecOptimalDualPairs` at `m = 1`. -/
theorem exists_mem_specOptimalOne_not_mem_frobOptimalOne :
    ∃ F G : Fin 3 → EuclideanSpace ℂ (Fin 2),
      (F, G) ∈ SpecOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1 ∧
        (F, G) ∉ FrobOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1 :=
  ⟨example5point2Frame, example5point2Dual,
    mem_specOptimalOne_example5point2, not_mem_frobOptimalOne_example5point2⟩

/-- Strictness witness for `NumOptimalDualPairs ⊂ SpecOptimalDualPairs` at `m = 1`. -/
theorem exists_mem_specOptimalOne_not_mem_numOptimalOne :
    ∃ F G : Fin 3 → EuclideanSpace ℂ (Fin 2),
      (F, G) ∈ SpecOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1 ∧
        (F, G) ∉ NumOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1 :=
  ⟨example5point2Frame, example5point2Dual,
    mem_specOptimalOne_example5point2, not_mem_numOptimalOne_example5point2⟩

end StrictInclusions

section TightEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local instance instCompleteRel : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- For any tight frame `F`, `1`-erasure optimality of `(F, canonicalDual ℂ F)` under the
Frobenius norm, the spectral radius, and the numerical radius are all equivalent. -/
theorem canonicalDual_mem_optimalOne_tfae_of_isTight {N : ℕ} {A : ℝ} {F : Fin N → H}
    (hF : FiniteFrame.IsTight ℂ A F) :
    List.TFAE
      [ (F, FiniteFrame.canonicalDual ℂ F) ∈ FrobOptimalDualPairs H N 1,
        (F, FiniteFrame.canonicalDual ℂ F) ∈ SpecOptimalDualPairs H N 1,
        (F, FiniteFrame.canonicalDual ℂ F) ∈ NumOptimalDualPairs H N 1 ] := by
  tfae_have 1 → 2 := fun h ↦ mem_specOptimalOne_of_mem_frobOptimalOne h
  tfae_have 2 → 3 := fun h ↦ by
    rw [← mem_frobOptimalOne_iff_mem_numOptimalOne]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hdual := isDualPair_canonicalDual hF.isFrame
      have hf0 : frobMaxError F (FiniteFrame.canonicalDual ℂ F) 1 = 0 := by
        have hempty : erasureSubsets 0 1 = ∅ := by
          ext Λ
          simp only [mem_erasureSubsets_iff, Finset.notMem_empty, iff_false]
          intro hcard
          have hle := Finset.card_le_univ Λ
          simp only [Fintype.card_fin] at hle
          omega
        simp [frobMaxError_def, hempty]
      have hinf0 : frobOptInf H 0 1 = 0 := by
        rw [frobOptInf_succ]
        have hsub :
            (fun p : (Fin 0 → H) × (Fin 0 → H) ↦ frobMaxError p.1 p.2 1) ''
              FrobOptimalDualPairs H 0 0 ⊆ {0} := by
          rintro _ ⟨p, _, rfl⟩
          have hempty : erasureSubsets 0 1 = ∅ := by
            ext Λ
            simp only [mem_erasureSubsets_iff, Finset.notMem_empty, iff_false]
            intro hcard
            have hle := Finset.card_le_univ Λ
            simp only [Fintype.card_fin] at hle
            omega
          exact Set.mem_singleton_iff.mpr (by simp [frobMaxError_def, hempty])
        have himg :
            (fun p : (Fin 0 → H) × (Fin 0 → H) ↦ frobMaxError p.1 p.2 1) ''
              FrobOptimalDualPairs H 0 0 = {0} :=
          Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr
            ⟨(F, FiniteFrame.canonicalDual ℂ F),
              mem_frobOptimalDualPairs_zero.mpr hdual, hf0⟩)
        rw [himg, csInf_singleton]
      exact mem_frobOptimalDualPairs_succ.mpr
        ⟨mem_frobOptimalDualPairs_zero.mpr hdual, hf0.trans hinf0.symm⟩
    · have h1u : IsOneUniform F (FiniteFrame.canonicalDual ℂ F) :=
        (mem_specOptimalOne_iff_isOneUniform hN).mp h
      refine (mem_frobOptimalOne_iff hN).mpr ⟨h1u.isDualPair, fun i ↦ ?_⟩
      have hnorm_eq :
          ‖F i‖ * ‖FiniteFrame.canonicalDual ℂ F i‖ =
            ‖⟪FiniteFrame.canonicalDual ℂ F i, F i⟫_ℂ‖ := by
        rw [canonicalDual_eq_inv_smul_of_isTight hF i, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hF.pos.le, inner_smul_left,
          Complex.conj_inv, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hF.pos.le) (sq_nonneg _))]
        ring
      rw [hnorm_eq, h1u.inner_eq_div hN i, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  tfae_have 3 → 1 := fun h ↦ mem_frobOptimalOne_iff_mem_numOptimalOne.mpr h
  tfae_finish

end TightEquivalence

section IntendedDomainWitness

/-- Concrete `(3, 2)` complex equiangular Parseval frame (normalized Mercedes--Benz frame) in
`EuclideanSpace ℂ (Fin 2)`. -/
def mercedesBenzComplex : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => ((Real.sqrt (2 / 3) : ℝ) : ℂ) • WithLp.toLp 2 ![1, 0]
  | 1 => ((Real.sqrt (2 / 3) : ℝ) : ℂ) • WithLp.toLp 2 ![(-1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]
  | 2 =>
      ((Real.sqrt (2 / 3) : ℝ) : ℂ) • WithLp.toLp 2 ![(-1 / 2 : ℂ), -((Real.sqrt 3 / 2 : ℝ) : ℂ)]

private lemma norm_sq_finTwo_complex (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma inner_toLp_finTwo (a b : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪WithLp.toLp 2 ![(a : ℂ), (b : ℂ)], x⟫_ℂ = (a : ℂ) * x 0 + (b : ℂ) * x 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def,
    Complex.conj_ofReal]
  change x.ofLp 0 * (a : ℂ) + x.ofLp 1 * (b : ℂ) = (a : ℂ) * x 0 + (b : ℂ) * x 1
  ring

private lemma norm_sq_add_sub_complex (a b : ℂ) :
    ‖-(1 / 2 : ℂ) * a + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * b‖ ^ 2 +
        ‖-(1 / 2 : ℂ) * a - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * b‖ ^ 2 =
      (1 / 2 : ℝ) * ‖a‖ ^ 2 + (3 / 2 : ℝ) * ‖b‖ ^ 2 := by
  have h1 : ‖-(1 / 2 : ℂ) * a‖ ^ 2 = (1 / 4 : ℝ) * ‖a‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    norm_num
  have h2 : ‖((Real.sqrt 3 / 2 : ℝ) : ℂ) * b‖ ^ 2 = (3 / 4 : ℝ) * ‖b‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hpar : ∀ u v : ℂ, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  rw [hpar (-(1 / 2 : ℂ) * a) (((Real.sqrt 3 / 2 : ℝ) : ℂ) * b), h1, h2]
  ring

/-- `mercedesBenzComplex` is a Parseval frame for `EuclideanSpace ℂ (Fin 2)`. -/
theorem isParseval_mercedesBenzComplex : FiniteFrame.IsParseval ℂ mercedesBenzComplex := by
  intro x
  rw [Fin.sum_univ_three, norm_sq_finTwo_complex]
  have hs23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hsc : ‖((Real.sqrt (2 / 3) : ℝ) : ℂ)‖ ^ 2 = 2 / 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hs23]
  have h0 : ⟪mercedesBenzComplex 0, x⟫_ℂ = ((Real.sqrt (2 / 3) : ℝ) : ℂ) * x 0 := by
    change ⟪((Real.sqrt (2 / 3) : ℝ) : ℂ) • WithLp.toLp 2 ![1, 0], x⟫_ℂ = _
    have hs : (WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)] : EuclideanSpace ℂ (Fin 2)) =
        WithLp.toLp 2 ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by simp
    rw [inner_smul_left, Complex.conj_ofReal, hs, inner_toLp_finTwo]
    simp
  have h1 :
      ⟪mercedesBenzComplex 1, x⟫_ℂ =
        ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
          (-(1 / 2 : ℂ) * x 0 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * x 1) := by
    change ⟪((Real.sqrt (2 / 3) : ℝ) : ℂ) •
      WithLp.toLp 2 ![(-1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)], x⟫_ℂ = _
    have hs :
        (WithLp.toLp 2 ![(-1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)] :
            EuclideanSpace ℂ (Fin 2)) =
          WithLp.toLp 2 ![((-1 / 2 : ℝ) : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)] := by
      ext i
      fin_cases i <;> norm_num
    rw [inner_smul_left, Complex.conj_ofReal, hs, inner_toLp_finTwo]
    norm_num
  have h2 :
      ⟪mercedesBenzComplex 2, x⟫_ℂ =
        ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
          (-(1 / 2 : ℂ) * x 0 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * x 1) := by
    change ⟪((Real.sqrt (2 / 3) : ℝ) : ℂ) •
      WithLp.toLp 2 ![(-1 / 2 : ℂ), -((Real.sqrt 3 / 2 : ℝ) : ℂ)], x⟫_ℂ = _
    have hs :
        (WithLp.toLp 2 ![(-1 / 2 : ℂ), -((Real.sqrt 3 / 2 : ℝ) : ℂ)] :
            EuclideanSpace ℂ (Fin 2)) =
          WithLp.toLp 2 ![((-1 / 2 : ℝ) : ℂ), ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)] := by
      ext i
      fin_cases i <;> norm_num
    rw [inner_smul_left, Complex.conj_ofReal, hs, inner_toLp_finTwo]
    push_cast
    ring
  rw [h0, h1, h2, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, hsc]
  have hsum := norm_sq_add_sub_complex (x 0) (x 1)
  nlinarith

/-- The canonical dual of `mercedesBenzComplex` equals `mercedesBenzComplex`. -/
theorem canonicalDual_mercedesBenzComplex :
    FiniteFrame.canonicalDual ℂ mercedesBenzComplex = mercedesBenzComplex :=
  canonicalDual_eq_self_of_isParseval isParseval_mercedesBenzComplex

/-- `mercedesBenzComplex` is an equal-norm Parseval frame. -/
theorem isEqualNormParseval_mercedesBenzComplex :
    FiniteFrame.IsEqualNormParseval ℂ mercedesBenzComplex := by
  refine ⟨isParseval_mercedesBenzComplex, FiniteFrame.isEqualNorm_iff_norm_sq.mpr ?_⟩
  have hnorm : ∀ i : Fin 3, ‖mercedesBenzComplex i‖ ^ 2 = 2 / 3 := fun i ↦ by
    have hs23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsc : ‖((Real.sqrt (2 / 3) : ℝ) : ℂ)‖ ^ 2 = 2 / 3 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hs23]
    fin_cases i
    · change ‖((Real.sqrt (2 / 3) : ℝ) : ℂ) • WithLp.toLp 2 ![1, 0]‖ ^ 2 = 2 / 3
      rw [norm_smul, mul_pow, hsc, norm_sq_finTwo_complex]
      simp
    · change ‖((Real.sqrt (2 / 3) : ℝ) : ℂ) •
        WithLp.toLp 2 ![(-1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]‖ ^ 2 = 2 / 3
      rw [norm_smul, mul_pow, hsc, norm_sq_finTwo_complex]
      change 2 / 3 * (‖(-1 / 2 : ℂ)‖ ^ 2 + ‖((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ^ 2) = 2 / 3
      have ha : ‖(-1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
      have hb : ‖((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ^ 2 = 3 / 4 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, hs3]
        norm_num
      rw [ha, hb]
      norm_num
    · change ‖((Real.sqrt (2 / 3) : ℝ) : ℂ) •
        WithLp.toLp 2 ![(-1 / 2 : ℂ), -((Real.sqrt 3 / 2 : ℝ) : ℂ)]‖ ^ 2 = 2 / 3
      rw [norm_smul, mul_pow, hsc, norm_sq_finTwo_complex]
      change 2 / 3 * (‖(-1 / 2 : ℂ)‖ ^ 2 + ‖-((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ^ 2) = 2 / 3
      have ha : ‖(-1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
      have hb : ‖-((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ^ 2 = 3 / 4 := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, hs3]
        norm_num
      rw [ha, hb]
      norm_num
  intro i j
  rw [hnorm i, hnorm j]

private lemma mercedesBenzComplex_inner_offDiag {a b : Fin 3} (hab : a ≠ b) :
    ⟪mercedesBenzComplex a, mercedesBenzComplex b⟫_ℂ = -(1 / 3 : ℂ) := by
  have hs23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc : ((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt (2 / 3) : ℝ) : ℂ) = (2 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, hs23]
    norm_num
  have hsc3 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = (3 / 4 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hsq3 : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
      have h : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = Real.sqrt 3 ^ 2 / 4 := by ring
      rw [h, hs3]
    rw [hsq3]
    norm_num
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · change ⟪((Real.sqrt (2 / 3) : ℝ) : ℂ) • WithLp.toLp 2 ![1, 0],
      ((Real.sqrt (2 / 3) : ℝ) : ℂ) •
        WithLp.toLp 2 ![(-1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]⟫_ℂ = -(1 / 3 : ℂ)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
        (((Real.sqrt (2 / 3) : ℝ) : ℂ) *
          ((-1 / 2 : ℂ) * star (1 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * star (0 : ℂ))) =
      -(1 / 3 : ℂ)
    rw [star_one, star_zero, mul_one, mul_zero, add_zero, ← mul_assoc, hsc]
    norm_num
  · change ⟪((Real.sqrt (2 / 3) : ℝ) : ℂ) • WithLp.toLp 2 ![1, 0],
      ((Real.sqrt (2 / 3) : ℝ) : ℂ) •
        WithLp.toLp 2 ![(-1 / 2 : ℂ), -((Real.sqrt 3 / 2 : ℝ) : ℂ)]⟫_ℂ = -(1 / 3 : ℂ)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
        (((Real.sqrt (2 / 3) : ℝ) : ℂ) *
          ((-1 / 2 : ℂ) * star (1 : ℂ) + -((Real.sqrt 3 / 2 : ℝ) : ℂ) * star (0 : ℂ))) =
      -(1 / 3 : ℂ)
    rw [star_one, star_zero, mul_one, mul_zero, add_zero, ← mul_assoc, hsc]
    norm_num
  · change ⟪((Real.sqrt (2 / 3) : ℝ) : ℂ) •
      WithLp.toLp 2 ![(-1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)],
      ((Real.sqrt (2 / 3) : ℝ) : ℂ) • WithLp.toLp 2 ![1, 0]⟫_ℂ = -(1 / 3 : ℂ)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
        (((Real.sqrt (2 / 3) : ℝ) : ℂ) *
          ((1 : ℂ) * star (-1 / 2 : ℂ) + (0 : ℂ) * star ((Real.sqrt 3 / 2 : ℝ) : ℂ))) =
      -(1 / 3 : ℂ)
    have hst : star (-1 / 2 : ℂ) = (-1 / 2 : ℂ) := by norm_num
    rw [hst, one_mul, zero_mul, add_zero, ← mul_assoc, hsc]
    norm_num
  · exact absurd rfl hab
  · change ⟪((Real.sqrt (2 / 3) : ℝ) : ℂ) •
      WithLp.toLp 2 ![(-1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)],
      ((Real.sqrt (2 / 3) : ℝ) : ℂ) •
        WithLp.toLp 2 ![(-1 / 2 : ℂ), -((Real.sqrt 3 / 2 : ℝ) : ℂ)]⟫_ℂ = -(1 / 3 : ℂ)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
        (((Real.sqrt (2 / 3) : ℝ) : ℂ) *
          ((-1 / 2 : ℂ) * star (-1 / 2 : ℂ) +
            -((Real.sqrt 3 / 2 : ℝ) : ℂ) * star ((Real.sqrt 3 / 2 : ℝ) : ℂ))) =
      -(1 / 3 : ℂ)
    have hst1 : star (-1 / 2 : ℂ) = (-1 / 2 : ℂ) := by norm_num
    have hst2 : star ((Real.sqrt 3 / 2 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal]
    rw [hst1, hst2]
    calc
      ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
          (((Real.sqrt (2 / 3) : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) * (-1 / 2) +
              -((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ)))
          = (((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt (2 / 3) : ℝ) : ℂ)) *
              (1 / 4 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) := by ring
      _ = (2 / 3 : ℂ) * (1 / 4 - 3 / 4) := by rw [hsc, hsc3]
      _ = -(1 / 3 : ℂ) := by norm_num
  · change ⟪((Real.sqrt (2 / 3) : ℝ) : ℂ) •
      WithLp.toLp 2 ![(-1 / 2 : ℂ), -((Real.sqrt 3 / 2 : ℝ) : ℂ)],
      ((Real.sqrt (2 / 3) : ℝ) : ℂ) • WithLp.toLp 2 ![1, 0]⟫_ℂ = -(1 / 3 : ℂ)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
        (((Real.sqrt (2 / 3) : ℝ) : ℂ) *
          ((1 : ℂ) * star (-1 / 2 : ℂ) + (0 : ℂ) * star (-((Real.sqrt 3 / 2 : ℝ) : ℂ)))) =
      -(1 / 3 : ℂ)
    have hst : star (-1 / 2 : ℂ) = (-1 / 2 : ℂ) := by norm_num
    rw [hst, one_mul, zero_mul, add_zero, ← mul_assoc, hsc]
    norm_num
  · change ⟪((Real.sqrt (2 / 3) : ℝ) : ℂ) •
      WithLp.toLp 2 ![(-1 / 2 : ℂ), -((Real.sqrt 3 / 2 : ℝ) : ℂ)],
      ((Real.sqrt (2 / 3) : ℝ) : ℂ) •
        WithLp.toLp 2 ![(-1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]⟫_ℂ = -(1 / 3 : ℂ)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
        (((Real.sqrt (2 / 3) : ℝ) : ℂ) *
          ((-1 / 2 : ℂ) * star (-1 / 2 : ℂ) +
            ((Real.sqrt 3 / 2 : ℝ) : ℂ) * star (-((Real.sqrt 3 / 2 : ℝ) : ℂ)))) =
      -(1 / 3 : ℂ)
    have hst1 : star (-1 / 2 : ℂ) = (-1 / 2 : ℂ) := by norm_num
    have hst2 : star (-((Real.sqrt 3 / 2 : ℝ) : ℂ)) = -((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
      rw [star_neg, RCLike.star_def, Complex.conj_ofReal]
    rw [hst1, hst2]
    calc
      ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
          (((Real.sqrt (2 / 3) : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) * (-1 / 2) +
              ((Real.sqrt 3 / 2 : ℝ) : ℂ) * -((Real.sqrt 3 / 2 : ℝ) : ℂ)))
          = (((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt (2 / 3) : ℝ) : ℂ)) *
              (1 / 4 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) := by ring
      _ = (2 / 3 : ℂ) * (1 / 4 - 3 / 4) := by rw [hsc, hsc3]
      _ = -(1 / 3 : ℂ) := by norm_num
  · exact absurd rfl hab

/-- `mercedesBenzComplex` is equiangular with off-diagonal inner-product modulus `1 / 3`. -/
theorem isEquiangular_mercedesBenzComplex : IsEquiangular mercedesBenzComplex := by
  refine ⟨isEqualNormParseval_mercedesBenzComplex.isEqualNorm, 1 / 3, fun i j hij ↦ ?_⟩
  rw [mercedesBenzComplex_inner_offDiag hij, norm_neg]
  norm_num

/-- `(mercedesBenzComplex, mercedesBenzComplex)` is a `2`-uniform dual pair in
`EuclideanSpace ℂ (Fin 2)`. -/
theorem isTwoUniform_mercedesBenzComplex :
    IsTwoUniform mercedesBenzComplex mercedesBenzComplex := by
  have hpair : IsDualPair mercedesBenzComplex mercedesBenzComplex :=
    isDualPair_self_of_isParseval isParseval_mercedesBenzComplex
  have h1u : IsOneUniform mercedesBenzComplex mercedesBenzComplex := by
    refine ⟨hpair, 2 / 3, fun i ↦ ?_⟩
    have hnorm : ‖mercedesBenzComplex i‖ ^ 2 = 2 / 3 := by
      have h := isEqualNormParseval_mercedesBenzComplex.norm_sq_eq_finrank_div_card i
      simpa using h
    have hself := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (mercedesBenzComplex i)
    rw [RCLike.ofReal_eq_complex_ofReal] at hself
    rw [hself, ← Complex.ofReal_pow, hnorm]
    norm_num
  obtain ⟨c, hc⟩ := isEquiangular_mercedesBenzComplex.2
  refine ⟨h1u, ((c ^ 2 : ℝ) : ℂ), fun i j hij ↦ ?_⟩
  rw [← inner_conj_symm (mercedesBenzComplex j) (mercedesBenzComplex i), mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hc i j hij]

/-- `(mercedesBenzComplex, mercedesBenzComplex)` is `m`-erasure Frobenius optimal for every
`1 ≤ m ≤ 3`. -/
theorem mem_frobOptimalDualPairs_mercedesBenzComplex {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    (mercedesBenzComplex, mercedesBenzComplex) ∈
      FrobOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 m := by
  have hopt1 : (mercedesBenzComplex, mercedesBenzComplex) ∈
      FrobOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1 := by
    have h := (canonicalDual_mem_frobOptimalOne_iff_isEqualNorm (by norm_num : 0 < 3)
      isParseval_mercedesBenzComplex.isTight).mpr
        isEqualNormParseval_mercedesBenzComplex.isEqualNorm
    rwa [canonicalDual_mercedesBenzComplex] at h
  have hex : ∃ p ∈ FrobOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1,
      ∃ c : ℝ, ∀ i j : Fin 3, i ≠ j → (⟪p.2 j, p.2 i⟫_ℂ * ⟪p.1 i, p.1 j⟫_ℂ).re = c := by
    refine ⟨(mercedesBenzComplex, mercedesBenzComplex), hopt1, (1 / 9 : ℝ), fun i j hij ↦ ?_⟩
    have hprod : ⟪mercedesBenzComplex j, mercedesBenzComplex i⟫_ℂ *
        ⟪mercedesBenzComplex i, mercedesBenzComplex j⟫_ℂ =
        ((‖⟪mercedesBenzComplex i, mercedesBenzComplex j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (mercedesBenzComplex j) (mercedesBenzComplex i), mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hprod, Complex.ofReal_re, mercedesBenzComplex_inner_offDiag hij, norm_neg]
    norm_num
  have htfae := (canonicalDual_mem_frobOptimal_tfae_of_isTight (by norm_num : 0 < 3)
    isParseval_mercedesBenzComplex.isTight hex).out 1 2
  rw [canonicalDual_mercedesBenzComplex] at htfae
  exact htfae.mpr isTwoUniform_mercedesBenzComplex m hm1 hm3

/-- `(mercedesBenzComplex, mercedesBenzComplex)` is `2`-erasure spectrally optimal in
`EuclideanSpace ℂ (Fin 2)`. -/
theorem mem_specOptimalTwo_mercedesBenzComplex :
    (mercedesBenzComplex, mercedesBenzComplex) ∈
      SpecOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 2 :=
  (mem_specOptimalTwo_iff_isTwoUniform (by simp : finrank ℂ (EuclideanSpace ℂ (Fin 2)) < 3)
    ⟨(mercedesBenzComplex, mercedesBenzComplex), isTwoUniform_mercedesBenzComplex⟩).mpr
    isTwoUniform_mercedesBenzComplex

/-- `(mercedesBenzComplex, mercedesBenzComplex)` is `1`-erasure numerically optimal in
`EuclideanSpace ℂ (Fin 2)`. -/
theorem mem_numOptimalOne_mercedesBenzComplex :
    (mercedesBenzComplex, mercedesBenzComplex) ∈
      NumOptimalDualPairs (EuclideanSpace ℂ (Fin 2)) 3 1 :=
  mem_frobOptimalOne_iff_mem_numOptimalOne.mp
    (mem_frobOptimalDualPairs_mercedesBenzComplex le_rfl (by norm_num))

end IntendedDomainWitness

end Papers.arxiv_2412_15709
