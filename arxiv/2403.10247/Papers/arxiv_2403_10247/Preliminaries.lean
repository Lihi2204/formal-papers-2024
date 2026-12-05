module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermina Fongi, María Celeste Gonzalez,
   "Proper splittings of Hilbert space operators", arXiv:2403.10247 (v1),
   https://arxiv.org/abs/2403.10247, DOI: https://doi.org/10.1016/j.jmaa.2024.129093.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenroseOrder
public import PaperLib.Analysis.InnerProductSpace.OperatorOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_10247.Defs
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

/-!
# Preliminaries on Operator Factorizations, Generalized Inverses, and Operator Orders

Operator-theoretic preliminary results for *Proper splittings of Hilbert space operators* by
Guillermina Fongi and María Celeste Gonzalez (`arXiv:2403.10247v1`), proved under standard Lean
axioms:

## Main declarations

- `douglas_range_tfae_paper`, `existsUnique_douglasReducedSolution`,
  `ker_douglasReducedSolution`, `douglas_norm_formula_erratum_counterexample`,
  `opNorm_sq_rightFactorThru_eq_sInf`, `opNorm_rightFactorThru_eq_sInf_sq`: Douglas'
  range-inclusion equivalence with strict positive scalar bound, existence, uniqueness, and
  kernel identity for the Douglas reduced solution, a concrete `1 × 1` counterexample to the
  unsquared norm identity printed in the source text, and the repaired squared-norm and
  squared-parameter infimum formulas.
- `eq_moorePenrose_iff_rangeProj`, `existsUnique_moorePenrose_rangeProj`,
  `moorePenrose_eq_rightFactorThru_rangeProj`: four-equation range-projection characterization and
  Douglas reduced-solution characterization of the Moore–Penrose inverse on closed-range
  operators.
- `moorePenrose_comp_eq_iff_range`, `moorePenrose_comp_of_isSelfAdjoint_comm`: reverse-order law
  characterization for products of closed-range operators and its specialization to commuting
  Hermitian operators.
- `loewner_moorePenrose_antitone`, `loewner_of_moorePenrose_le`,
  `loewner_disjoint_of_le_and_moorePenrose_le`,
  `le_iff_opSpectralRadius_sqrt_moorePenrose`: two-imply-third Loewner antitonicity relations for
  closed-range positive operators and the infinite-dimensional Baksalary–Liski–Trenkler spectral
  radius characterization of the Loewner order.
- `existsUnique_groupInverse`, `groupInverse_conditions_tfae`,
  `isClosed_range_of_exists_isGroupInverse`, `range_and_ker_groupInverse`,
  `comp_groupInverse_and_groupInverse_comp`, `exists_isGroupInverse_adjoint_iff`,
  `exists_isGroupInverse_of_range_eq_range_adjoint`,
  `groupInverse_eq_moorePenrose_iff_ep`:
  characterizations and structural properties of split operators, the group inverse, and EP
  operators.
- `modulus_eq_sqrt_adjoint_comp_self`, `eq_polarFactor_iff_isPartialIsometry_ker_comp`,
  `existsUnique_polarDecomposition`, `moorePenrose_polarDecomposition`,
  `self_le_modulus_of_isSelfAdjoint`: uniqueness and Moore–Penrose/Loewner properties of the
  polar decomposition.
- `starOrder_iff_rangeProj`, `minusOrder_iff_exists_idempotent_range_closure`,
  `sharpOrder_iff_idempotent_range_ker`, `minusOrder_of_range_directSum`,
  `starOrder_iff_orthogonal_range_sum`, `sharpOrder_iff_range_directSum_of_isSplitOperator`:
  canonical projection characterizations and range-decomposition criteria for the star, minus,
  and sharp operator orders.

## Source correspondence

- `main.tex`, Section 2 (`Preliminaries`, lines 164–286):
  Douglas' theorem (`teoD`, lines 172–182), Moore–Penrose characterizations (lines 187–195),
  `\label{dagger de AB con rg iguales}` (lines 201–202), `\label{ROL-autoadjuntos}`
  (lines 204–210), `\label{lowner-order}` (lines 214–221), `\label{BLT}` (lines 224–232),
  `\label{group inverse conditions}` and group-inverse/EP/polar-decomposition preliminaries
  (lines 236–253), `\label{ordenes}` (lines 260–269), and `\label{caracterizaciones ordenes}`
  (lines 274–281).

## Formalization Notes

- In `main.tex` (line 181), the norm of the Douglas reduced
  solution `X_r` of `T X = S` is printed as `‖X_r‖ = inf {λ : S S* ≤ λ T T*}` without squaring
  `‖X_r‖` (or `λ`, and with `0 ≤ λ` needed when `S = T = 0`). On `EuclideanSpace ℂ (Fin 1)` with
  `T = 1` and `S = 2 • 1`, `‖X_r‖ = 2` while `inf {λ : S S* ≤ λ T T*} = 4`
  (`douglas_norm_formula_erratum_counterexample`). The sharp identities
  `‖X_r‖ ^ 2 = inf {λ ≥ 0 : S S* ≤ λ T T*}` and `‖X_r‖ = inf {λ ≥ 0 : S S* ≤ λ ^ 2 T T*}` are
  proved in `opNorm_sq_rightFactorThru_eq_sInf` and `opNorm_rightFactorThru_eq_sInf_sq`.
-/

public section

open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2403_10247

section Preliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Douglas' factorization theorem, Erratum 1, and repaired norm formulas -/

/-- Three-way range-inclusion and operator-factorization equivalence on `H →L[ℂ] H` with strict
positivity `0 < lam` in the Gram-operator bound `S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)`.
-/
theorem douglas_range_tfae_paper (S T : H →L[ℂ] H) :
    [S.range ≤ T.range,
      ∃ lam : ℝ, 0 < lam ∧ S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint),
      ∃ R : H →L[ℂ] H, T ∘L R = S].TFAE := by
  tfae_have 1 ↔ 3 := S.range_le_iff_exists_comp_eq T
  tfae_have 3 → 2 := by
    rintro ⟨R, hR⟩
    let c : ℝ := ‖R‖ + 1
    have hc_pos : 0 < c := by positivity
    have hex : ∃ D : H →L[ℂ] H, T ∘L D = S ∧ ‖D‖ ≤ c := ⟨R, hR, by simp [c]⟩
    have hbound : S ∘L S.adjoint ≤ ((c ^ 2 : ℝ) : ℂ) • (T ∘L T.adjoint) :=
      ((S.douglas_range_le_tfae T hc_pos.le).out 3 2).mp hex
    exact ⟨c ^ 2, sq_pos_of_pos hc_pos, hbound⟩
  tfae_have 2 → 3 := by
    rintro ⟨lam, hlam, hle⟩
    have hsq : ((Real.sqrt lam ^ 2 : ℝ) : ℂ) = (lam : ℂ) := by
      rw [Real.sq_sqrt hlam.le]
    rw [← hsq] at hle
    obtain ⟨D, hD, -⟩ :=
      ((S.douglas_range_le_tfae T (Real.sqrt_nonneg lam)).out 2 3).mp hle
    exact ⟨D, hD⟩
  tfae_finish

/-- Existence and uniqueness of the Douglas reduced solution `X_r` to `T ∘L X = S` with
`X.range ≤ T.kerᗮ` whenever `S.range ≤ T.range`. -/
theorem existsUnique_douglasReducedSolution {S T : H →L[ℂ] H} (h : S.range ≤ T.range) :
    ∃! X : H →L[ℂ] H, T ∘L X = S ∧ X.range ≤ T.kerᗮ :=
  S.existsUnique_comp_eq_and_range_le_orthogonal_ker h

/-- When `S.range ≤ T.range`, the Douglas reduced solution `S.rightFactorThru T` has the same
kernel as `S`. -/
theorem ker_douglasReducedSolution {S T : H →L[ℂ] H} (h : S.range ≤ T.range) :
    (S.rightFactorThru T).ker = S.ker := by
  rw [← reducedSolution_orthogonal_ker S T]
  exact ker_reducedSolution h

/-- Counterexample on `EuclideanSpace ℂ (Fin 1)` with `T = 1` and `S = (2 : ℂ) • 1` showing that
the unsquared quantity `sInf {lam : ℝ | S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)}` equals `4`
whereas `‖S.rightFactorThru T‖ = 2`. -/
theorem douglas_norm_formula_erratum_counterexample :
    let T : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) := 1
    let S : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) := (2 : ℂ) • 1
    S.range ≤ T.range ∧
      ‖S.rightFactorThru T‖ = 2 ∧
      BddBelow {lam : ℝ | S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)} ∧
      Set.Nonempty {lam : ℝ | S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)} ∧
      sInf {lam : ℝ | S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)} = 4 ∧
      ‖S.rightFactorThru T‖ ≠
        sInf {lam : ℝ | S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)} := by
  dsimp only
  set H₁ := EuclideanSpace ℂ (Fin 1)
  let T : H₁ →L[ℂ] H₁ := 1
  let S : H₁ →L[ℂ] H₁ := (2 : ℂ) • 1
  have hrange : S.range ≤ T.range := by
    rintro y -
    exact ⟨y, rfl⟩
  have hXr : S.rightFactorThru T = S := by
    symm
    refine (S.eq_rightFactorThru_iff hrange).mpr ⟨by ext x; simp [T], ?_⟩
    have hker : T.ker = ⊥ := by
      ext x
      simp [T]
    rw [hker, Submodule.bot_orthogonal_eq_top]
    exact le_top
  have hnorm : ‖S.rightFactorThru T‖ = 2 := by
    rw [hXr]
    simp [S, norm_smul]
  have hTadj : T ∘L T.adjoint = 1 := by
    have : T.adjoint = 1 := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact star_one _
    rw [this]; rfl
  have hSadj : S ∘L S.adjoint = (4 : ℂ) • (1 : H₁ →L[ℂ] H₁) := by
    have : S.adjoint = (2 : ℂ) • (1 : H₁ →L[ℂ] H₁) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      simp [S]
    rw [this]
    ext x
    simp [S, smul_smul]
    norm_num
  have hset : {lam : ℝ | S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)} = Set.Ici 4 := by
    ext lam
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, hTadj, hSadj]
    constructor
    · intro hle
      let e₀ : H₁ := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
      have he₀_ne : e₀ ≠ 0 := by
        intro h0
        exact one_ne_zero (congr_fun (congrArg WithLp.ofLp h0) 0)
      have hsq_pos : 0 < ‖e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he₀_ne)
      have hpos := (ContinuousLinearMap.le_def.mp hle).2 e₀
      simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, smul_apply,
        one_apply_eq_self, inner_sub_left, inner_smul_left, map_sub] at hpos
      have hre1 : RCLike.re (starRingEnd ℂ (lam : ℂ) * ⟪e₀, e₀⟫_ℂ) = lam * ‖e₀‖ ^ 2 := by
        rw [Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]
      have hre2 : RCLike.re (starRingEnd ℂ (4 : ℂ) * ⟪e₀, e₀⟫_ℂ) = 4 * ‖e₀‖ ^ 2 := by
        have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
        rw [h4, Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]
      rw [hre1, hre2] at hpos
      nlinarith
    · intro hlam
      let a : H₁ →L[ℂ] H₁ := (Real.sqrt (lam - 4) : ℂ) • 1
      have hsq_eq : star a * a = (lam : ℂ) • (1 : H₁ →L[ℂ] H₁) - (4 : ℂ) • 1 := by
        have hre : ((Real.sqrt (lam - 4) : ℂ) * (Real.sqrt (lam - 4) : ℂ)) =
            (lam : ℂ) - 4 := by
          norm_cast
          exact Real.mul_self_sqrt (sub_nonneg.mpr hlam)
        have hstar : star a = a := by
          simp [a]
        rw [hstar, smul_mul_smul_comm, mul_one, hre, sub_smul]
      rw [← sub_nonneg, ← hsq_eq]
      exact star_mul_self_nonneg a
  have hsInf : sInf {lam : ℝ | S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)} = 4 := by
    rw [hset, csInf_Ici]
  refine ⟨hrange, hnorm, hset ▸ bddBelow_Ici, hset ▸ Set.nonempty_Ici, hsInf, ?_⟩
  rw [hnorm, hsInf]
  norm_num

/-- For `S.range ≤ T.range`, the set of nonnegative constants `lam` satisfying
`S ∘L S.adjoint ≤ ((lam ^ 2 : ℝ) : ℂ) • (T ∘L T.adjoint)` equals `Set.Ici ‖S.rightFactorThru T‖`.
-/
theorem douglas_sq_bound_set_eq_Ici {S T : H →L[ℂ] H} (h : S.range ≤ T.range) :
    {lam : ℝ | 0 ≤ lam ∧ S ∘L S.adjoint ≤ ((lam ^ 2 : ℝ) : ℂ) • (T ∘L T.adjoint)} =
      Set.Ici ‖S.rightFactorThru T‖ := by
  ext lam
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨hlam, hle⟩
    obtain ⟨D, hD, hDnorm⟩ := ((S.douglas_range_le_tfae T hlam).out 2 3).mp hle
    exact (S.opNorm_rightFactorThru_le hD).trans hDnorm
  · intro hge
    have hlam : 0 ≤ lam := (norm_nonneg _).trans hge
    have hex : ∃ D : H →L[ℂ] H, T ∘L D = S ∧ ‖D‖ ≤ lam :=
      ⟨S.rightFactorThru T, S.comp_rightFactorThru h, hge⟩
    exact ⟨hlam, ((S.douglas_range_le_tfae T hlam).out 3 2).mp hex⟩

/-- For `S.range ≤ T.range`, the set of nonnegative constants `lam` satisfying
`S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)` equals `Set.Ici (‖S.rightFactorThru T‖ ^ 2)`. -/
theorem douglas_bound_set_eq_Ici {S T : H →L[ℂ] H} (h : S.range ≤ T.range) :
    {lam : ℝ | 0 ≤ lam ∧ S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)} =
      Set.Ici (‖S.rightFactorThru T‖ ^ 2) := by
  ext lam
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨hlam, hle⟩
    have hsq : ((Real.sqrt lam ^ 2 : ℝ) : ℂ) = (lam : ℂ) := by
      rw [Real.sq_sqrt hlam]
    rw [← hsq] at hle
    have hmem : Real.sqrt lam ∈ Set.Ici ‖S.rightFactorThru T‖ := by
      rw [← douglas_sq_bound_set_eq_Ici h]
      exact ⟨Real.sqrt_nonneg lam, hle⟩
    exact (Real.le_sqrt (norm_nonneg _) hlam).mp hmem
  · intro hge
    have hlam : 0 ≤ lam := (sq_nonneg _).trans hge
    have hmem : Real.sqrt lam ∈
        {c : ℝ | 0 ≤ c ∧ S ∘L S.adjoint ≤ ((c ^ 2 : ℝ) : ℂ) • (T ∘L T.adjoint)} := by
      rw [douglas_sq_bound_set_eq_Ici h]
      exact (Real.le_sqrt (norm_nonneg _) hlam).mpr hge
    rcases hmem with ⟨-, hle⟩
    rw [Real.sq_sqrt hlam] at hle
    exact ⟨hlam, hle⟩

/-- Repaired squared-norm formula for the Douglas reduced solution: when `S.range ≤ T.range`,
`‖S.rightFactorThru T‖ ^ 2` is the infimum of `lam ≥ 0` such that
`S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)`. -/
theorem opNorm_sq_rightFactorThru_eq_sInf {S T : H →L[ℂ] H} (h : S.range ≤ T.range) :
    ‖S.rightFactorThru T‖ ^ 2 =
      sInf {lam : ℝ | 0 ≤ lam ∧ S ∘L S.adjoint ≤ (lam : ℂ) • (T ∘L T.adjoint)} := by
  rw [douglas_bound_set_eq_Ici h, csInf_Ici]

/-- Repaired norm formula for the Douglas reduced solution: when `S.range ≤ T.range`,
`‖S.rightFactorThru T‖` is the infimum of `lam ≥ 0` such that
`S ∘L S.adjoint ≤ ((lam ^ 2 : ℝ) : ℂ) • (T ∘L T.adjoint)`. -/
theorem opNorm_rightFactorThru_eq_sInf_sq {S T : H →L[ℂ] H} (h : S.range ≤ T.range) :
    ‖S.rightFactorThru T‖ =
      sInf {lam : ℝ | 0 ≤ lam ∧ S ∘L S.adjoint ≤ ((lam ^ 2 : ℝ) : ℂ) • (T ∘L T.adjoint)} := by
  rw [douglas_sq_bound_set_eq_Ici h, csInf_Ici]

/-! ### 2. Moore–Penrose inverse characterizations -/

/-- Four-equation characterization of the Moore–Penrose inverse `T.moorePenrose hT` of a
closed-range operator `T` via `rangeProj T` and `rangeProj T.adjoint`. -/
theorem eq_moorePenrose_iff_rangeProj {T : H →L[ℂ] H} (hT : IsClosed (T.range : Set H))
    (X : H →L[ℂ] H) :
    X = T.moorePenrose hT ↔
      T ∘L X ∘L T = T ∧ X ∘L T ∘L X = X ∧
        T ∘L X = rangeProj T ∧ X ∘L T = rangeProj T.adjoint := by
  have : CompleteSpace T.range := hT.completeSpace_coe
  have hTadj : IsClosed (T.adjoint.range : Set H) :=
    T.isClosed_range_adjoint_of_isClosed_range hT
  have : CompleteSpace T.adjoint.range := hTadj.completeSpace_coe
  rw [rangeProj_eq_starProjection_of_hasOrthogonalProjection hT,
    rangeProj_eq_starProjection_of_hasOrthogonalProjection hTadj]
  exact T.eq_moorePenrose_iff_proj_eqs hT X

/-- Existence and uniqueness of the operator satisfying the four Moore–Penrose range-projection
equations for a closed-range operator `T`. -/
theorem existsUnique_moorePenrose_rangeProj {T : H →L[ℂ] H} (hT : IsClosed (T.range : Set H)) :
    ∃! X : H →L[ℂ] H,
      T ∘L X ∘L T = T ∧ X ∘L T ∘L X = X ∧
        T ∘L X = rangeProj T ∧ X ∘L T = rangeProj T.adjoint :=
  ⟨T.moorePenrose hT, (eq_moorePenrose_iff_rangeProj hT _).mp rfl,
    fun X hX ↦ (eq_moorePenrose_iff_rangeProj hT X).mpr hX⟩

/-- For a closed-range operator `T`, the Moore–Penrose inverse `T.moorePenrose hT` coincides with
the Douglas reduced solution `(rangeProj T).rightFactorThru T` of `T ∘L X = rangeProj T`. -/
theorem moorePenrose_eq_rightFactorThru_rangeProj {T : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) :
    T.moorePenrose hT = (rangeProj T).rightFactorThru T := by
  have : CompleteSpace T.range := hT.completeSpace_coe
  rw [rangeProj_eq_starProjection_of_hasOrthogonalProjection hT]
  exact T.moorePenrose_eq_rightFactorThru_starProjection hT

/-! ### 3. Reverse-order law for the Moore–Penrose inverse -/

/-- Necessary and sufficient range-inclusion conditions for the reverse-order law
`(S ∘L T)⁺ = T⁺ ∘L S⁺` when `S`, `T`, and `S ∘L T` have closed ranges. -/
theorem moorePenrose_comp_eq_iff_range {S T : H →L[ℂ] H}
    (hS : IsClosed (S.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hST : IsClosed ((S ∘L T).range : Set H)) :
    (S ∘L T).moorePenrose hST = T.moorePenrose hT ∘L S.moorePenrose hS ↔
      (S.adjoint ∘L S ∘L T).range ≤ T.range ∧
        (T ∘L T.adjoint ∘L S.adjoint).range ≤ S.adjoint.range :=
  ContinuousLinearMap.moorePenrose_comp_eq_iff hT hS hST

/-- Reverse-order law `(S ∘L T)⁺ = T⁺ ∘L S⁺` for commuting self-adjoint closed-range operators
`S, T : H →L[ℂ] H` whose composition `S ∘L T` has closed range. -/
theorem moorePenrose_comp_of_isSelfAdjoint_comm {S T : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hScl : IsClosed (S.range : Set H)) (hTcl : IsClosed (T.range : Set H))
    (hcomm : S ∘L T = T ∘L S) (hSTcl : IsClosed ((S ∘L T).range : Set H)) :
    (S ∘L T).moorePenrose hSTcl = T.moorePenrose hTcl ∘L S.moorePenrose hScl := by
  have hSadj : S.adjoint = S := by rw [← ContinuousLinearMap.star_eq_adjoint, hS.star_eq]
  have hTadj : T.adjoint = T := by rw [← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]
  refine (moorePenrose_comp_eq_iff_range hScl hTcl hSTcl).mpr ⟨?_, ?_⟩
  · have h1 : S.adjoint ∘L S ∘L T = T ∘L (S ∘L S) := by
      rw [hSadj, hcomm, ← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.comp_assoc]
    rw [h1]
    rintro _ ⟨x, rfl⟩
    exact ⟨(S ∘L S) x, rfl⟩
  · have h2 : T ∘L T.adjoint ∘L S.adjoint = S.adjoint ∘L (T ∘L T) := by
      rw [hTadj, hSadj, ← hcomm, ← ContinuousLinearMap.comp_assoc, ← hcomm,
        ContinuousLinearMap.comp_assoc]
    rw [h2]
    rintro _ ⟨x, rfl⟩
    exact ⟨(T ∘L T) x, rfl⟩

/-! ### 4. Loewner order antitonicity and Baksalary–Liski–Trenkler criterion -/

/-- If `0 ≤ S ≤ T` are closed-range positive operators satisfying `Disjoint S.range T.ker` and
`Disjoint T.range S.ker`, then `T.moorePenrose hT ≤ S.moorePenrose hS`. -/
theorem loewner_moorePenrose_antitone {S T : H →L[ℂ] H} (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hS : IsClosed (S.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hST : S ≤ T) (hd : Disjoint S.range T.ker ∧ Disjoint T.range S.ker) :
    T.moorePenrose hT ≤ S.moorePenrose hS :=
  ContinuousLinearMap.moorePenrose_antitone_of_disjoint hS0 hT0 hS hT hST hd

/-- If `0 ≤ S, T` are closed-range positive operators satisfying
`T.moorePenrose hT ≤ S.moorePenrose hS`, `Disjoint S.range T.ker`, and `Disjoint T.range S.ker`,
then `S ≤ T`. -/
theorem loewner_of_moorePenrose_le {S T : H →L[ℂ] H} (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hS : IsClosed (S.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hinv : T.moorePenrose hT ≤ S.moorePenrose hS)
    (hd : Disjoint S.range T.ker ∧ Disjoint T.range S.ker) :
    S ≤ T :=
  ContinuousLinearMap.le_of_moorePenrose_le_of_disjoint hS0 hT0 hS hT hinv hd

/-- If `0 ≤ S ≤ T` are closed-range positive operators satisfying
`T.moorePenrose hT ≤ S.moorePenrose hS`, then `Disjoint S.range T.ker` and
`Disjoint T.range S.ker`. -/
theorem loewner_disjoint_of_le_and_moorePenrose_le {S T : H →L[ℂ] H}
    (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hS : IsClosed (S.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hST : S ≤ T) (hinv : T.moorePenrose hT ≤ S.moorePenrose hS) :
    Disjoint S.range T.ker ∧ Disjoint T.range S.ker :=
  ContinuousLinearMap.disjoint_range_ker_of_le_of_moorePenrose_le hS0 hT0 hS hT hST hinv

private lemma sqrt_comp_adjoint_self {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    CFC.sqrt A ∘L (CFC.sqrt A).adjoint = A := by
  have hsa : (CFC.sqrt A).adjoint = CFC.sqrt A := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq]
  rw [hsa]
  exact CFC.sqrt_mul_sqrt_self A hA

private lemma range_sqrt_eq_of_isClosed_range {T : H →L[ℂ] H} (hT0 : 0 ≤ T)
    (hT : IsClosed (T.range : Set H)) :
    (CFC.sqrt T).range = T.range := by
  let RT := CFC.sqrt T
  have hRTcl : IsClosed (RT.range : Set H) :=
    ContinuousLinearMap.isClosed_range_sqrt_of_isClosed_range hT0 hT
  have hsaT : T.adjoint = T := by
    rw [← ContinuousLinearMap.star_eq_adjoint, (IsSelfAdjoint.of_nonneg hT0).star_eq]
  have hsaRT : RT.adjoint = RT := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq]
  have hker : RT.ker = T.ker := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hx
      have hsq : RT (RT x) = T x :=
        DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self T hT0) x
      rw [← hsq, hx, map_zero]
    · intro hx
      have h0 : ⟪RT x, RT x⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hsaRT]
        have hsq : RT (RT x) = T x :=
          DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self T hT0) x
        rw [hsq, hx, inner_zero_left]
      exact inner_self_eq_zero.mp h0
  have hT_orth : T.ker = T.rangeᗮ := by simpa only [hsaT] using T.orthogonal_range.symm
  have hRT_orth : RT.ker = RT.rangeᗮ := by simpa only [hsaRT] using RT.orthogonal_range.symm
  rw [← hT.submodule_topologicalClosure_eq, ← hRTcl.submodule_topologicalClosure_eq,
    ← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.orthogonal_orthogonal_eq_closure,
    ← hRT_orth, hker, hT_orth]

/-- Infinite-dimensional Baksalary–Liski–Trenkler Loewner-order criterion: for positive operators
`S, T : H →L[ℂ] H` with `T` of closed range, `S ≤ T` holds if and only if
`opSpectralRadius (CFC.sqrt S ∘L T.moorePenrose hT ∘L CFC.sqrt S) ≤ 1` and
`(CFC.sqrt S).range ≤ T.range`. -/
theorem le_iff_opSpectralRadius_sqrt_moorePenrose {S T : H →L[ℂ] H}
    (hS0 : 0 ≤ S) (hT0 : 0 ≤ T) (hT : IsClosed (T.range : Set H)) :
    S ≤ T ↔
      opSpectralRadius (CFC.sqrt S ∘L T.moorePenrose hT ∘L CFC.sqrt S) ≤ 1 ∧
        (CFC.sqrt S).range ≤ T.range := by
  let RS := CFC.sqrt S
  let RT := CFC.sqrt T
  have hRTcl : IsClosed (RT.range : Set H) :=
    ContinuousLinearMap.isClosed_range_sqrt_of_isClosed_range hT0 hT
  let GT := RT.moorePenrose hRTcl
  have hGT_eq : GT = CFC.sqrt (T.moorePenrose hT) :=
    ContinuousLinearMap.moorePenrose_sqrt_eq_sqrt_moorePenrose hT0 hT
  have hGT_sq : GT ∘L GT = T.moorePenrose hT := by
    rw [hGT_eq]
    exact CFC.sqrt_mul_sqrt_self (T.moorePenrose hT)
      (ContinuousLinearMap.moorePenrose_nonneg hT hT0)
  have hRS_adj : RS.adjoint = RS := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg S)).star_eq]
  have hGT_adj : GT.adjoint = GT := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (ContinuousLinearMap.isSelfAdjoint_moorePenrose hRTcl
        (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T))).star_eq]
  have hGram : (GT ∘L RS).adjoint ∘L (GT ∘L RS) = RS ∘L T.moorePenrose hT ∘L RS := by
    calc (GT ∘L RS).adjoint ∘L (GT ∘L RS)
        = (RS.adjoint ∘L GT.adjoint) ∘L (GT ∘L RS) := by rw [ContinuousLinearMap.adjoint_comp]
      _ = RS ∘L (GT ∘L GT) ∘L RS := by simp only [hRS_adj, hGT_adj, ContinuousLinearMap.comp_assoc]
      _ = RS ∘L T.moorePenrose hT ∘L RS := by rw [hGT_sq]
  have hsaM : IsSelfAdjoint (RS ∘L T.moorePenrose hT ∘L RS) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ← hGram,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hrho_eq : opSpectralRadius (RS ∘L T.moorePenrose hT ∘L RS) = ‖GT ∘L RS‖ ^ 2 := by
    rw [opSpectralRadius_eq_opNorm_of_isSelfAdjoint hsaM, ← hGram,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def,
      CStarRing.norm_star_mul_self, sq]
  have hRT_range : RT.range = T.range := range_sqrt_eq_of_isClosed_range hT0 hT
  have hXr_eq : ∀ hRle : RS.range ≤ RT.range, RS.rightFactorThru RT = GT ∘L RS := by
    intro hRle
    symm
    refine (RS.eq_rightFactorThru_iff hRle).mpr ⟨?_, ?_⟩
    · rw [← ContinuousLinearMap.comp_assoc, comp_moorePenrose_eq_rangeProj hRTcl]
      ext x
      rw [ContinuousLinearMap.comp_apply, rangeProj_def]
      exact Submodule.starProjection_eq_self_iff.mpr
        (RT.range.le_topologicalClosure (hRle (LinearMap.mem_range_self _ x)))
    · rintro _ ⟨x, rfl⟩
      exact RT.moorePenrose_apply_mem_ker_orthogonal hRTcl (RS x)
  have hRS_gram : RS ∘L RS.adjoint = S := sqrt_comp_adjoint_self hS0
  have hRT_gram : RT ∘L RT.adjoint = T := sqrt_comp_adjoint_self hT0
  constructor
  · intro hST
    have h1_mem :
        (1 : ℝ) ∈ {c : ℝ | 0 ≤ c ∧ RS ∘L RS.adjoint ≤ ((c ^ 2 : ℝ) : ℂ) • (RT ∘L RT.adjoint)} := by
      refine ⟨zero_le_one, ?_⟩
      simpa [hRS_gram, hRT_gram] using hST
    obtain ⟨D, hD, -⟩ := ((RS.douglas_range_le_tfae RT zero_le_one).out 2 3).mp h1_mem.2
    have hRle : RS.range ≤ RT.range := (RS.range_le_iff_exists_comp_eq RT).mpr ⟨D, hD⟩
    have hnorm_le : ‖RS.rightFactorThru RT‖ ≤ 1 := by
      rwa [douglas_sq_bound_set_eq_Ici hRle, Set.mem_Ici] at h1_mem
    rw [hrho_eq, ← hXr_eq hRle, ← hRT_range]
    refine ⟨?_, hRle⟩
    nlinarith [norm_nonneg (RS.rightFactorThru RT)]
  · rintro ⟨hrho, hRle_T⟩
    have hRle : RS.range ≤ RT.range := hRT_range.symm ▸ hRle_T
    rw [hrho_eq, ← hXr_eq hRle] at hrho
    have h1_mem : (1 : ℝ) ∈
        {lam : ℝ | 0 ≤ lam ∧ RS ∘L RS.adjoint ≤ (lam : ℂ) • (RT ∘L RT.adjoint)} := by
      rwa [douglas_bound_set_eq_Ici hRle, Set.mem_Ici]
    simpa [hRS_gram, hRT_gram] using h1_mem.2

/-! ### 5. Split operators, group inverse, EP operators, and polar decomposition -/

/-- Existence and uniqueness of the group inverse `T♯` satisfying `T X T = T`, `X T X = X`, and
`T X = X T` for any split operator `T : H →L[ℂ] H`. -/
theorem existsUnique_groupInverse {T : H →L[ℂ] H} (hT : T.IsSplitOperator) :
    ∃! X : H →L[ℂ] H, T ∘L X ∘L T = T ∧ X ∘L T ∘L X = X ∧ T ∘L X = X ∘L T := by
  refine ⟨T.groupInverse hT, (T.isGroupInverse_iff _).mp (T.isGroupInverse_groupInverse hT), ?_⟩
  intro X hX
  exact (T.eq_groupInverse_iff_isGroupInverse hT X).mpr ((T.isGroupInverse_iff X).mpr hX)

/-- Three-way characterization of group invertibility on `H →L[ℂ] H`: direct-sum complementation
`IsCompl T.range T.ker`, range/kernel stability `(T ^ 2).range = T.range ∧ (T ^ 2).ker = T.ker`,
and existence of a bounded group inverse `X`. -/
theorem groupInverse_conditions_tfae (T : H →L[ℂ] H) :
    [IsCompl T.range T.ker,
      (T ^ 2).range = T.range ∧ (T ^ 2).ker = T.ker,
      ∃ X : H →L[ℂ] H, T.IsGroupInverse X].TFAE := by
  rw [← T.isSplitOperator_iff]
  exact T.isSplitOperator_tfae

/-- Every operator `T : H →L[ℂ] H` admitting a bounded group inverse has closed range. -/
theorem isClosed_range_of_exists_isGroupInverse {T : H →L[ℂ] H}
    (h : ∃ X : H →L[ℂ] H, T.IsGroupInverse X) :
    IsClosed (T.range : Set H) := by
  rcases h with ⟨X, hX⟩
  exact hX.isSplitOperator.isClosed_range

/-- For any split operator `T : H →L[ℂ] H`, the group inverse `T.groupInverse hT` has the same
range and kernel as `T`. -/
theorem range_and_ker_groupInverse {T : H →L[ℂ] H} (hT : T.IsSplitOperator) :
    (T.groupInverse hT).range = T.range ∧ (T.groupInverse hT).ker = T.ker :=
  ⟨T.range_groupInverse hT, T.ker_groupInverse hT⟩

/-- For any split operator `T : H →L[ℂ] H`, both `T ∘L T.groupInverse hT` and
`T.groupInverse hT ∘L T` equal the oblique projection `T.rangeKerProj hT` onto `T.range` along
`T.ker`. -/
theorem comp_groupInverse_and_groupInverse_comp {T : H →L[ℂ] H} (hT : T.IsSplitOperator) :
    T ∘L T.groupInverse hT = T.rangeKerProj hT ∧
      T.groupInverse hT ∘L T = T.rangeKerProj hT :=
  ⟨T.comp_groupInverse_eq_rangeKerProj hT, T.groupInverse_comp_eq_rangeKerProj hT⟩

/-- A bounded operator `T : H →L[ℂ] H` admits a bounded group inverse if and only if its adjoint
`T.adjoint` admits a bounded group inverse. -/
theorem exists_isGroupInverse_adjoint_iff (T : H →L[ℂ] H) :
    (∃ X : H →L[ℂ] H, T.adjoint.IsGroupInverse X) ↔ ∃ X : H →L[ℂ] H, T.IsGroupInverse X := by
  rw [← T.adjoint.isSplitOperator_iff_exists_isGroupInverse,
    ← T.isSplitOperator_iff_exists_isGroupInverse]
  exact T.isSplitOperator_adjoint_iff

/-- Every EP operator `T : H →L[ℂ] H` (`IsClosed (T.range : Set H)` and
`T.range = T.adjoint.range`) is a split operator and therefore admits a bounded group inverse. -/
theorem exists_isGroupInverse_of_range_eq_range_adjoint {T : H →L[ℂ] H}
    (hcl : IsClosed (T.range : Set H)) (hr : T.range = T.adjoint.range) :
    T.IsSplitOperator ∧ ∃ X : H →L[ℂ] H, T.IsGroupInverse X := by
  have hsplit : T.IsSplitOperator :=
    T.isSplitOperator_of_isClosed_range_of_range_eq_range_adjoint hcl hr
  exact ⟨hsplit, (T.isSplitOperator_iff_exists_isGroupInverse).mp hsplit⟩

/-- For a split operator `T : H →L[ℂ] H`, the group inverse `T.groupInverse hT` coincides with the
Moore–Penrose inverse `T.moorePenrose hT.isClosed_range` if and only if `T` is an EP operator
(`IsClosed (T.range : Set H)` and `T.range = T.adjoint.range`). -/
theorem groupInverse_eq_moorePenrose_iff_ep {T : H →L[ℂ] H} (hT : T.IsSplitOperator) :
    T.groupInverse hT = T.moorePenrose hT.isClosed_range ↔
      IsClosed (T.range : Set H) ∧ T.range = T.adjoint.range := by
  rw [T.groupInverse_eq_moorePenrose_iff hT]
  exact ⟨fun hr ↦ ⟨hT.isClosed_range, hr⟩, And.right⟩

/-- The modulus `T.modulus` of `T : H →L[ℂ] H` equals the positive square root
`CFC.sqrt (T.adjoint ∘L T)`. -/
theorem modulus_eq_sqrt_adjoint_comp_self (T : H →L[ℂ] H) :
    T.modulus = CFC.sqrt (T.adjoint ∘L T) :=
  T.modulus_eq_sqrt

/-- Uniqueness characterization of the polar factor `T.polarFactor`: an operator `U : H →L[ℂ] H`
equals `T.polarFactor` if and only if `U` is a partial isometry with `U.ker = T.ker` satisfying
`T = U ∘L T.modulus`. -/
theorem eq_polarFactor_iff_isPartialIsometry_ker_comp {T U : H →L[ℂ] H} :
    U = T.polarFactor ↔ U.IsPartialIsometry ∧ U.ker = T.ker ∧ T = U ∘L T.modulus := by
  constructor
  · rintro rfl
    exact ⟨T.isPartialIsometry_polarFactor, T.ker_polarFactor, T.polarFactor_comp_modulus.symm⟩
  · rintro ⟨-, hker, hcomp⟩
    refine T.eq_polarFactor hcomp.symm fun x hx ↦ ?_
    exact LinearMap.mem_ker.mp (hker.symm ▸ hx)

/-- Existence and uniqueness of the partial-isometry factor `U_T` with `U_T.ker = T.ker` in the
polar decomposition `T = U_T ∘L T.modulus`. -/
theorem existsUnique_polarDecomposition (T : H →L[ℂ] H) :
    ∃! U : H →L[ℂ] H, U.IsPartialIsometry ∧ U.ker = T.ker ∧ T = U ∘L T.modulus :=
  ⟨T.polarFactor, eq_polarFactor_iff_isPartialIsometry_ker_comp.mp rfl,
    fun _ hU ↦ eq_polarFactor_iff_isPartialIsometry_ker_comp.mpr hU⟩

/-- Polar-decomposition formula `T⁺ = |T|⁺ ∘L U_T*` for the Moore–Penrose inverse of a
closed-range operator `T : H →L[ℂ] H`. -/
theorem moorePenrose_polarDecomposition {T : H →L[ℂ] H} (hT : IsClosed (T.range : Set H)) :
    T.moorePenrose hT =
      T.modulus.moorePenrose (T.isClosed_range_modulus_of_isClosed_range hT) ∘L
        T.polarFactor.adjoint :=
  T.moorePenrose_eq_modulus_moorePenrose_comp_adjoint_polarFactor hT

/-- Every self-adjoint operator `T : H →L[ℂ] H` satisfies `T ≤ T.modulus` in the Loewner order. -/
theorem self_le_modulus_of_isSelfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    T ≤ T.modulus :=
  ContinuousLinearMap.le_modulus_of_isSelfAdjoint hT

/-! ### 6. Star, minus, and sharp operator orders and range decompositions -/

/-- Canonical range-projection characterization of the star order on `H →L[ℂ] H`: `S.StarOrder T`
holds if and only if `S = rangeProj S ∘L T` and `S.adjoint = rangeProj S.adjoint ∘L T.adjoint`. -/
theorem starOrder_iff_rangeProj (S T : H →L[ℂ] H) :
    S.StarOrder T ↔
      S = rangeProj S ∘L T ∧ S.adjoint = rangeProj S.adjoint ∘L T.adjoint := by
  rw [rangeProj_def, rangeProj_def]
  exact S.starOrder_iff_starProjection T

/-- Canonical range-fixing characterization of the minus order on `H →L[ℂ] H`: `S.MinusOrder T`
holds if and only if there exist bounded idempotents `P` and `Q` with ranges
`S.range.topologicalClosure` and `S.adjoint.range.topologicalClosure` satisfying `S = P ∘L T` and
`S.adjoint = Q ∘L T.adjoint`. -/
theorem minusOrder_iff_exists_idempotent_range_closure (S T : H →L[ℂ] H) :
    S.MinusOrder T ↔
      ∃ P Q : H →L[ℂ] H,
        IsIdempotentElem P ∧ P.range = S.range.topologicalClosure ∧
          IsIdempotentElem Q ∧ Q.range = S.adjoint.range.topologicalClosure ∧
          S = P ∘L T ∧ S.adjoint = Q ∘L T.adjoint :=
  S.minusOrder_iff_exists_range_eq_closure T

/-- Direct-sum range-decomposition sufficient condition for the minus order: if `T.range` is the
algebraic direct sum of `S.range` and `(T - S).range` and `T.adjoint.range` is the algebraic
direct sum of `S.adjoint.range` and `(T.adjoint - S.adjoint).range`, then `S.MinusOrder T`. -/
theorem minusOrder_of_range_directSum {S T : H →L[ℂ] H}
    (h1 : Disjoint S.range (T - S).range)
    (h2 : T.range = S.range ⊔ (T - S).range)
    (h3 : Disjoint S.adjoint.range (T.adjoint - S.adjoint).range)
    (h4 : T.adjoint.range = S.adjoint.range ⊔ (T.adjoint - S.adjoint).range) :
    S.MinusOrder T :=
  ContinuousLinearMap.minusOrder_of_range_decomp h1 h2 h3 h4

/-- Orthogonal range-sum characterization of the star order on `H →L[ℂ] H`: `S.StarOrder T` holds
if and only if `T.range` decomposes orthogonally into `S.range` and `(T - S).range`, and
`T.adjoint.range` decomposes orthogonally into `S.adjoint.range` and
`(T.adjoint - S.adjoint).range`. -/
theorem starOrder_iff_orthogonal_range_sum (S T : H →L[ℂ] H) :
    S.StarOrder T ↔
      (S.range ⟂ (T - S).range ∧ T.range = S.range ⊔ (T - S).range) ∧
        (S.adjoint.range ⟂ (T.adjoint - S.adjoint).range ∧
          T.adjoint.range = S.adjoint.range ⊔ (T.adjoint - S.adjoint).range) :=
  S.starOrder_iff_orthogonal_range_decomp T

/-- Range-decomposition characterization of the sharp order for split (group-invertible)
operators: when `S.IsSplitOperator`, `S.SharpOrder T` holds if and only if `T.range` is the
algebraic direct sum of `S.range` and `(T - S).range` with `(T - S).range ≤ S.ker` and
`S.range ≤ (T - S).ker`. -/
theorem sharpOrder_iff_range_directSum_of_isSplitOperator {S T : H →L[ℂ] H}
    (hS : S.IsSplitOperator) :
    S.SharpOrder T ↔
      Disjoint S.range (T - S).range ∧ T.range = S.range ⊔ (T - S).range ∧
        (T - S).range ≤ S.ker ∧ S.range ≤ (T - S).ker :=
  ContinuousLinearMap.sharpOrder_iff_range_decomp ((S.isSplitOperator_iff).mp hS)

end Preliminaries

section SharpOrderPreliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Defining idempotent characterization of the sharp order on `H →L[ℂ] H`. -/
theorem sharpOrder_iff_idempotent_range_ker (S T : H →L[ℂ] H) :
    S.SharpOrder T ↔
      S = T ∨ ∃ Q : H →L[ℂ] H,
        IsIdempotentElem Q ∧ Q.range = S.range ∧ Q.ker = S.ker ∧
          S = Q ∘L T ∧ S = T ∘L Q :=
  S.sharpOrder_iff T

end SharpOrderPreliminaries

end Papers.arxiv_2403_10247
