module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Gouveia, Amy Wiebe, "A Yannakakis-type
   theorem for lifts of affine semigroups", arXiv:2407.14764, https://arxiv.org/abs/2407.14764,
   DOI: https://doi.org/10.1137/24m1683470. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14764.NonnegIntRank
public import Papers.arxiv_2407_14764.SlackEmbedding
public import Papers.arxiv_2407_14764.ToricVariety

/-!
# Yannakakis-Type Theorem for Affine Semigroups, Grading-Lift Dimension, and Example 4.7

Equivalence between minimal lift size of a positive affine semigroup, minimal embedding
dimension of a toric grading lift, and nonnegative integer rank of its slack matrix under standard
Lean axioms.

## Main declarations

- Lift lower bound: `exists_mul_slackMatrix_mul_transpose_of_isSemigroupLift`,
  `nonnegIntRank_le_card_minGenSet_of_isSemigroupLift`, `nonnegIntRank_le_minLiftSize`
- Row-semigroup lift & upper bound: `slackLiftHom`, `rowCoordDual`,
  `isSemigroupLift_slackLiftHom`, `minLiftSize_le_nonnegIntRank`
- Yannakakis & grading-lift theorems: `minLiftSize_eq_nonnegIntRank`,
  `exists_slackMatrix_minLiftSize_eq_nonnegIntRank`,
  `minGradingLiftEmbeddingDim_eq_nonnegIntRank`
- Example 4.7: `ex43PrimalGen`, `ex43DualGen`, `ex47SlackMatrix`, `isSlackMatrixOf_ex43Semigroup`,
  `ex47LeftFactor`, `ex47RightFactor`, `ex47LeftFactor_mul_ex47RightFactor`,
  `nonnegIntRank_ex47SlackMatrix`, `minLiftSize_ex43Semigroup`,
  `minGradingLiftEmbeddingDim_ex43Semigroup`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`):
- Theorem 4.6 (`\label{thm:YanSemigroups}`, lines 406–428): `minLiftSize_eq_nonnegIntRank` and
  its upper/lower bound lemmas.
- Theorem 4.12 (final sentence, line 530): `minGradingLiftEmbeddingDim_eq_nonnegIntRank`.
- Example 4.7 (lines 430–442): `ex47SlackMatrix`, `ex47LeftFactor`, `ex47RightFactor`,
  `nonnegIntRank_ex47SlackMatrix`, `minLiftSize_ex43Semigroup`.
-/

public section

namespace Papers.arxiv_2407_14764

open Function Matrix
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ

/-! ### 1. Yannakakis-Type Theorem for Lifts of Positive Affine Semigroups -/

section YannakakisTheorem

variable {n m k l k' l' r : ℕ}

private lemma exists_nsmul_of_mem_closure_range {d s : ℕ} (v : Fin s → E (Fin d)) {u : E (Fin d)}
    (hu : u ∈ AddSubmonoid.closure (Set.range v)) : ∃ c : Fin s → ℕ, u = ∑ i, c i • v i :=
  AddSubmonoid.closure_induction (motive := fun w _ ↦ ∃ c : Fin s → ℕ, w = ∑ i, c i • v i)
    (by rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
      rw [h₁, h₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_nsmul _ _ _).symm⟩) hu

private lemma sum_nsmul_apply {s d : ℕ} (c : Fin s → ℕ) (v : Fin s → E (Fin d)) (j : Fin d) :
    (∑ q, c q • v q) j = ∑ q, (c q : ℝ) * v q j := by
  rw [← realVecToEuclidean_symm_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, realVecToEuclidean_symm_apply]

/-- Every affine semigroup lift `ι : Γ →+ Γ'` induces a nonnegative integer factorization
`S = D * S' * Cᵀ` between any slack matrix `S` of `Γ` and any slack matrix `S'` of `Γ'`. -/
theorem exists_mul_slackMatrix_mul_transpose_of_isSemigroupLift
    {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'}
    (h : IsSemigroupLift Γ Γ' ι) {S : Matrix (Fin k) (Fin l) ℕ} (hS : IsSlackMatrixOf Γ S)
    {S' : Matrix (Fin k') (Fin l') ℕ} (hS' : IsSlackMatrixOf Γ' S') :
    ∃ (D : Matrix (Fin k) (Fin k') ℕ) (C : Matrix (Fin l) (Fin l') ℕ), S = D * S' * Cᵀ := by
  obtain ⟨hΓ, hΓ', _⟩ := isSemigroupLift_iff.mp h
  obtain ⟨a, b, ha, hb, hSab⟩ := isSlackMatrixOf_iff.mp hS
  obtain ⟨a', b', ha', hb', hS'ab⟩ := isSlackMatrixOf_iff.mp hS'
  have ha_gen := (isMinimalGeneratingFamily_iff_closure.mp ha).1
  have hb_gen := (isMinimalGeneratingFamily_iff_closure.mp hb).1
  have ha'_gen := (isMinimalGeneratingFamily_iff_closure.mp ha').1
  have hb'_gen := (isMinimalGeneratingFamily_iff_closure.mp hb').1
  have ha_mem : ∀ i, a i ∈ Γ := fun i ↦ ha_gen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩
  have hb_mem : ∀ j, b j ∈ dualSemigroup Γ :=
    fun j ↦ hb_gen ▸ AddSubmonoid.subset_closure ⟨j, rfl⟩
  have hsurj := (isSemigroupLift_iff_surjective_liftAdjoint hΓ hΓ' ι).mp h
  choose y' hy' using fun j : Fin l ↦ hsurj ⟨b j, hb_mem j⟩
  choose cRow hcRow using fun j : Fin l ↦
    exists_nsmul_of_mem_closure_range b' (by rw [hb'_gen]; exact (y' j).2)
  choose dRow hdRow using fun i : Fin k ↦
    exists_nsmul_of_mem_closure_range a' (by rw [ha'_gen]; exact (ι ⟨a i, ha_mem i⟩).2)
  let D : Matrix (Fin k) (Fin k') ℕ := Matrix.of dRow
  let C : Matrix (Fin l) (Fin l') ℕ := Matrix.of cRow
  refine ⟨D, C, Matrix.ext fun i j ↦ Nat.cast_injective (R := ℝ) ?_⟩
  have hij : ((S i j : ℕ) : ℝ) =
      ⟪(ι ⟨a i, ha_mem i⟩ : E (Fin m)), (y' j : E (Fin m))⟫_ℝ := by
    rw [hSab i j, ← show (liftAdjoint hΓ.1 hΓ'.1 ι (y' j) : E (Fin n)) = b j from
      congrArg Subtype.val (hy' j)]
    exact inner_liftAdjoint hΓ.1 hΓ'.1 ι (y' j) ⟨a i, ha_mem i⟩
  rw [hij]
  have hdi : (ι ⟨a i, ha_mem i⟩ : E (Fin m)) = ∑ q, dRow i q • a' q := hdRow i
  have hcj : (y' j : E (Fin m)) = ∑ p, cRow j p • b' p := hcRow j
  rw [hdi, hcj, inner_sum]
  simp only [sum_inner, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left, real_inner_smul_right,
    ← hS'ab]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, D, C, Matrix.of_apply, Nat.cast_sum,
    Nat.cast_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Any affine semigroup lift `ι : Γ →+ Γ'` yields `S.nonnegIntRank ≤ S'.nonnegIntRank` for slack
matrices `S` of `Γ` and `S'` of `Γ'`. -/
theorem nonnegIntRank_le_nonnegIntRank_of_isSemigroupLift
    {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'}
    (h : IsSemigroupLift Γ Γ' ι) {S : Matrix (Fin k) (Fin l) ℕ} (hS : IsSlackMatrixOf Γ S)
    {S' : Matrix (Fin k') (Fin l') ℕ} (hS' : IsSlackMatrixOf Γ' S') :
    S.nonnegIntRank ≤ S'.nonnegIntRank := by
  obtain ⟨D, C, rfl⟩ := exists_mul_slackMatrix_mul_transpose_of_isSemigroupLift h hS hS'
  exact (nonnegIntRank_mul_le_left (D * S') Cᵀ).trans (nonnegIntRank_mul_le_right D S')

/-- Any affine semigroup lift `ι : Γ →+ Γ'` bounds the nonnegative integer rank of any slack
matrix `S` of `Γ` above by `(minGenSet Γ').card`. -/
theorem nonnegIntRank_le_card_minGenSet_of_isSemigroupLift
    {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'}
    (h : IsSemigroupLift Γ Γ' ι) {S : Matrix (Fin k) (Fin l) ℕ} (hS : IsSlackMatrixOf Γ S) :
    S.nonnegIntRank ≤ (minGenSet Γ').card := by
  obtain ⟨S', hS'⟩ := exists_isSlackMatrixOf (isSemigroupLift_iff.mp h).2.1
  exact (nonnegIntRank_le_nonnegIntRank_of_isSemigroupLift h hS hS').trans <| by
    simpa using nonnegIntRank_le_card_left S'

/-- Any affine semigroup lift `ι : Γ →+ Γ'` bounds `S.nonnegIntRank` above by `liftSize Γ'`. -/
theorem nonnegIntRank_le_liftSize_of_isSemigroupLift
    {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'}
    (h : IsSemigroupLift Γ Γ' ι) {S : Matrix (Fin k) (Fin l) ℕ} (hS : IsSlackMatrixOf Γ S) :
    S.nonnegIntRank ≤ liftSize Γ' := by
  rw [liftSize_eq_card_minGenSet]
  exact nonnegIntRank_le_card_minGenSet_of_isSemigroupLift h hS

/-- Lower bound in Yannakakis' theorem: the nonnegative integer rank of any slack matrix of a
positive affine semigroup `Γ` is at most `minLiftSize Γ`. -/
theorem nonnegIntRank_le_minLiftSize {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : IsSlackMatrixOf Γ S) : S.nonnegIntRank ≤ minLiftSize Γ := by
  obtain ⟨m, Γ', ι, hlift, hcard⟩ := exists_isSemigroupLift_minLiftSize hΓ
  exact hcard ▸ nonnegIntRank_le_card_minGenSet_of_isSemigroupLift hlift hS

/-- If `Vᵀ * W = S` over `ℕ`, then every row of `S` is a nonnegative integer combination of the
rows of `W`, so `rowSemigroup (S.map Nat.cast) ≤ rowSemigroup (W.map Nat.cast)`. -/
theorem rowSemigroup_le_of_transpose_mul {V : Matrix (Fin r) (Fin k) ℕ}
    {W : Matrix (Fin r) (Fin l) ℕ} {S : Matrix (Fin k) (Fin l) ℕ} (hVW : Vᵀ * W = S) :
    rowSemigroup (S.map (Nat.cast : ℕ → ℤ)) ≤ rowSemigroup (W.map (Nat.cast : ℕ → ℤ)) := by
  rw [rowSemigroup_def, AddSubmonoid.closure_le]
  rintro _ ⟨i, rfl⟩
  have hrow : rowVec (S.map (Nat.cast : ℕ → ℤ)) i =
      ∑ q : Fin r, V q i • rowVec (W.map (Nat.cast : ℕ → ℤ)) q := by
    ext j
    have hij := congr_fun (congr_fun hVW i) j
    rw [sum_nsmul_apply, rowVec_apply, Matrix.map_apply, Int.cast_natCast, ← hij,
      Matrix.mul_apply]
    simp [Matrix.transpose_apply]
  rw [hrow]
  exact sum_mem fun q _ ↦
    nsmul_mem (rowSemigroup_def _ ▸ AddSubmonoid.subset_closure ⟨q, rfl⟩) (V q i)

/-- Semigroup homomorphism `Γ →+ rowSemigroup (W.map Nat.cast)` sending each primal generator
`a i` to the `i`-th row of `S = Vᵀ * W`. -/
noncomputable def slackLiftHom {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsPositiveAffineSemigroup Γ)
    {S : Matrix (Fin k) (Fin l) ℕ} {a : Fin k → E (Fin n)} {b : Fin l → E (Fin n)}
    (ha : IsMinimalGeneratingFamily Γ a) (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) {V : Matrix (Fin r) (Fin k) ℕ}
    {W : Matrix (Fin r) (Fin l) ℕ} (hVW : Vᵀ * W = S) :
    Γ →+ rowSemigroup (W.map (Nat.cast : ℕ → ℤ)) :=
  (AddSubmonoid.inclusion (rowSemigroup_le_of_transpose_mul hVW)).comp
    (slackRowAddEquivOfGenerators hΓ ha hb hS).toAddMonoidHom

lemma slackLiftHom_def {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsPositiveAffineSemigroup Γ)
    {S : Matrix (Fin k) (Fin l) ℕ} {a : Fin k → E (Fin n)} {b : Fin l → E (Fin n)}
    (ha : IsMinimalGeneratingFamily Γ a) (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) {V : Matrix (Fin r) (Fin k) ℕ}
    {W : Matrix (Fin r) (Fin l) ℕ} (hVW : Vᵀ * W = S) :
    slackLiftHom hΓ ha hb hS hVW =
      (AddSubmonoid.inclusion (rowSemigroup_le_of_transpose_mul hVW)).comp
        (slackRowAddEquivOfGenerators hΓ ha hb hS).toAddMonoidHom := by rfl

/-- Evaluating `slackLiftHom` at `x ∈ Γ` returns `⟨x, b j⟩` in coordinate `j`. -/
@[simp, grind =] theorem coe_slackLiftHom_apply {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ} {a : Fin k → E (Fin n)}
    {b : Fin l → E (Fin n)} (ha : IsMinimalGeneratingFamily Γ a)
    (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) {V : Matrix (Fin r) (Fin k) ℕ}
    {W : Matrix (Fin r) (Fin l) ℕ} (hVW : Vᵀ * W = S) (x : Γ) (j : Fin l) :
    (slackLiftHom hΓ ha hb hS hVW x : E (Fin l)) j = ⟪(x : E (Fin n)), b j⟫_ℝ := by
  rw [slackLiftHom_def]
  exact coe_slackRowAddEquivOfGenerators_apply hΓ ha hb hS x j

/-- `slackLiftHom` maps each primal minimal generator `a i` to the `i`-th row of `S`. -/
theorem slackLiftHom_generator {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsPositiveAffineSemigroup Γ)
    {S : Matrix (Fin k) (Fin l) ℕ} {a : Fin k → E (Fin n)} {b : Fin l → E (Fin n)}
    (ha : IsMinimalGeneratingFamily Γ a) (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) {V : Matrix (Fin r) (Fin k) ℕ}
    {W : Matrix (Fin r) (Fin l) ℕ} (hVW : Vᵀ * W = S) (i : Fin k) :
    (slackLiftHom hΓ ha hb hS hVW
      ⟨a i, (isMinimalGeneratingFamily_iff_closure.mp ha).1 ▸
        AddSubmonoid.subset_closure (Set.mem_range_self i)⟩ : E (Fin l)) =
      rowVec (S.map (Nat.cast : ℕ → ℤ)) i := by
  rw [slackLiftHom_def]
  exact slackRowAddEquivOfGenerators_generator hΓ ha hb hS i

/-- Each standard basis vector `e_j` lies in `dualSemigroup (stdOrthantSemigroup l)`. -/
theorem natVecToEuclidean_single_mem_dualSemigroup_stdOrthant (j : Fin l) :
    natVecToEuclidean (Pi.single j 1) ∈ dualSemigroup (stdOrthantSemigroup l) := by
  rw [dualSemigroup_stdOrthantSemigroup, ← mrange_natVecToEuclidean]
  exact ⟨Pi.single j 1, rfl⟩

/-- Canonical dual element in `dualSemigroup (rowSemigroup (W.map Nat.cast))` representing the
`j`-th coordinate functional `u ↦ u j` (pullback of `e_j` along the inclusion into `ℤ_+ˡ`). -/
noncomputable def rowCoordDual (W : Matrix (Fin r) (Fin l) ℕ) (j : Fin l) :
    dualSemigroup (rowSemigroup (W.map (Nat.cast : ℕ → ℤ))) :=
  liftAdjoint (isPositiveAffineSemigroup_rowSemigroup_natCast W).1
    (isPositiveAffineSemigroup_stdOrthantSemigroup l).1
    (AddSubmonoid.inclusion (rowSemigroup_natCast_le_stdOrthantSemigroup W))
    ⟨natVecToEuclidean (Pi.single j 1), natVecToEuclidean_single_mem_dualSemigroup_stdOrthant j⟩

lemma rowCoordDual_def (W : Matrix (Fin r) (Fin l) ℕ) (j : Fin l) :
    rowCoordDual W j = liftAdjoint (isPositiveAffineSemigroup_rowSemigroup_natCast W).1
      (isPositiveAffineSemigroup_stdOrthantSemigroup l).1
      (AddSubmonoid.inclusion (rowSemigroup_natCast_le_stdOrthantSemigroup W))
      ⟨natVecToEuclidean (Pi.single j 1),
        natVecToEuclidean_single_mem_dualSemigroup_stdOrthant j⟩ := by
  rfl

/-- Pairing any `u ∈ rowSemigroup (W.map Nat.cast)` against `rowCoordDual W j` extracts `u j`. -/
@[simp, grind =] theorem inner_rowCoordDual (W : Matrix (Fin r) (Fin l) ℕ) (j : Fin l)
    (u : rowSemigroup (W.map (Nat.cast : ℕ → ℤ))) :
    ⟪(u : E (Fin l)), (rowCoordDual W j : E (Fin l))⟫_ℝ = (u : E (Fin l)) j := by
  rw [rowCoordDual_def, inner_liftAdjoint]
  change ⟪(u : E (Fin l)), natVecToEuclidean (Pi.single j 1)⟫_ℝ = _
  rw [PiLp.inner_apply]
  simp [natVecToEuclidean_apply, Pi.single_apply]

/-- Pulling back `rowCoordDual W j` along `slackLiftHom` recovers `b j`. -/
theorem liftAdjoint_slackLiftHom_rowCoordDual {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ} {a : Fin k → E (Fin n)}
    {b : Fin l → E (Fin n)} (ha : IsMinimalGeneratingFamily Γ a)
    (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) {V : Matrix (Fin r) (Fin k) ℕ}
    {W : Matrix (Fin r) (Fin l) ℕ} (hVW : Vᵀ * W = S) (j : Fin l) :
    liftAdjoint hΓ.1 (isPositiveAffineSemigroup_rowSemigroup_natCast W).1
      (slackLiftHom hΓ ha hb hS hVW) (rowCoordDual W j) =
      ⟨b j, (isMinimalGeneratingFamily_iff_closure.mp hb).1 ▸
        AddSubmonoid.subset_closure (Set.mem_range_self j)⟩ := by
  refine (dualSemigroup_ext_iff hΓ.1).mpr fun x ↦ ?_
  rw [inner_liftAdjoint, inner_rowCoordDual, coe_slackLiftHom_apply]

/-- `slackLiftHom` is an affine semigroup lift of `Γ` into `rowSemigroup (W.map Nat.cast)`. -/
theorem isSemigroupLift_slackLiftHom {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ} {a : Fin k → E (Fin n)}
    {b : Fin l → E (Fin n)} (ha : IsMinimalGeneratingFamily Γ a)
    (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) {V : Matrix (Fin r) (Fin k) ℕ}
    {W : Matrix (Fin r) (Fin l) ℕ} (hVW : Vᵀ * W = S) :
    IsSemigroupLift Γ (rowSemigroup (W.map (Nat.cast : ℕ → ℤ)))
      (slackLiftHom hΓ ha hb hS hVW) := by
  refine isSemigroupLift_of_forall_mem_closure hΓ
    (isPositiveAffineSemigroup_rowSemigroup_natCast W) (slackLiftHom hΓ ha hb hS hVW)
    (isMinimalGeneratingFamily_iff_closure.mp hb).1 ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨(rowCoordDual W j : E (Fin l)), (rowCoordDual W j).2, fun x ↦ ?_⟩
  rw [inner_rowCoordDual, coe_slackLiftHom_apply]

/-- The row semigroup of `W.map Nat.cast` for an `r × l` matrix `W` has minimal generating set
cardinality at most `r`. -/
theorem card_minGenSet_rowSemigroup_le (W : Matrix (Fin r) (Fin l) ℕ) :
    (minGenSet (rowSemigroup (W.map (Nat.cast : ℕ → ℤ)))).card ≤ r := by
  have hsub : minGenSet (rowSemigroup (W.map (Nat.cast : ℕ → ℤ))) ⊆
      Finset.univ.image (rowVec (W.map (Nat.cast : ℕ → ℤ))) := by
    rw [← Finset.coe_subset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact minGenSet_subset_of_closure_eq (isPositiveAffineSemigroup_rowSemigroup_natCast W)
      (rowSemigroup_def _).symm
  calc
    (minGenSet (rowSemigroup (W.map (Nat.cast : ℕ → ℤ)))).card
        ≤ (Finset.univ.image (rowVec (W.map (Nat.cast : ℕ → ℤ)))).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
    _ = r := by simp

/-- The lift size of `rowSemigroup (W.map Nat.cast)` for an `r × l` matrix `W` is at most `r`. -/
theorem liftSize_rowSemigroup_le (W : Matrix (Fin r) (Fin l) ℕ) :
    liftSize (rowSemigroup (W.map (Nat.cast : ℕ → ℤ))) ≤ r := by
  rw [liftSize_eq_card_minGenSet]; exact card_minGenSet_rowSemigroup_le W

/-- Any nonnegative integer factorization of size `r` of a slack matrix of `Γ` produces a
semigroup lift of size at most `r`, so `minLiftSize Γ ≤ r`. -/
theorem minLiftSize_le_of_hasNonnegIntFactorization {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : IsSlackMatrixOf Γ S) (hr : HasNonnegIntFactorization S r) : minLiftSize Γ ≤ r := by
  obtain ⟨a, b, ha, hb, hentry⟩ := isSlackMatrixOf_iff.mp hS
  obtain ⟨V, W, hVW⟩ := hr
  exact (minLiftSize_le_of_isSemigroupLift
    (isSemigroupLift_slackLiftHom hΓ ha hb hentry hVW)).trans (card_minGenSet_rowSemigroup_le W)

/-- Upper bound in Yannakakis' theorem: `minLiftSize Γ ≤ S.nonnegIntRank`. -/
theorem minLiftSize_le_nonnegIntRank {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : IsSlackMatrixOf Γ S) : minLiftSize Γ ≤ S.nonnegIntRank :=
  minLiftSize_le_of_hasNonnegIntFactorization hΓ hS
    (nonnegIntRank_le_iff_hasNonnegIntFactorization.mp le_rfl)

/-- Yannakakis-type theorem for affine semigroups: `minLiftSize Γ = S.nonnegIntRank` for any
positive affine semigroup `Γ` and slack matrix `S` of `Γ`. -/
theorem minLiftSize_eq_nonnegIntRank {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : IsSlackMatrixOf Γ S) : minLiftSize Γ = S.nonnegIntRank :=
  le_antisymm (minLiftSize_le_nonnegIntRank hΓ hS) (nonnegIntRank_le_minLiftSize hΓ hS)

/-- Existential form of the Yannakakis-type theorem: every positive affine semigroup `Γ` admits a
slack matrix `S` with `minLiftSize Γ = S.nonnegIntRank`. -/
theorem exists_slackMatrix_minLiftSize_eq_nonnegIntRank {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) :
    ∃ (k l : ℕ) (S : Matrix (Fin k) (Fin l) ℕ),
      IsSlackMatrixOf Γ S ∧ minLiftSize Γ = S.nonnegIntRank := by
  obtain ⟨S, hS⟩ := exists_isSlackMatrixOf hΓ
  exact ⟨_, _, S, hS, minLiftSize_eq_nonnegIntRank hΓ hS⟩

/-- Embedding-dimension formula for grading lifts: the minimal embedding dimension of a grading lift
of `Spec(ℂ[Γ])` equals `S.nonnegIntRank`. -/
theorem minGradingLiftEmbeddingDim_eq_nonnegIntRank {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : IsSlackMatrixOf Γ S) : minGradingLiftEmbeddingDim Γ = S.nonnegIntRank :=
  (minGradingLiftEmbeddingDim_eq_minLiftSize hΓ).trans (minLiftSize_eq_nonnegIntRank hΓ hS)

/-- Existential form of the grading-lift embedding-dimension formula. -/
theorem exists_slackMatrix_minGradingLiftEmbeddingDim_eq_nonnegIntRank
    {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsPositiveAffineSemigroup Γ) :
    ∃ (k l : ℕ) (S : Matrix (Fin k) (Fin l) ℕ),
      IsSlackMatrixOf Γ S ∧ minGradingLiftEmbeddingDim Γ = S.nonnegIntRank := by
  obtain ⟨S, hS⟩ := exists_isSlackMatrixOf hΓ
  exact ⟨_, _, S, hS, minGradingLiftEmbeddingDim_eq_nonnegIntRank hΓ hS⟩

end YannakakisTheorem

/-! ### 2. Example 4.7: `5 × 5` Slack Matrix and Exact Rank-`4` Factorization -/

section Example47

/-- Ordered minimal generating family `((1, 0), (5, 12), (3, 7), (1, 2), (1, 1))` of
`ex43Semigroup`. -/
noncomputable def ex43PrimalGen (i : Fin 5) : E (Fin 2) := match i with
  | 0 => intVecToEuclidean ![1, 0] | 1 => intVecToEuclidean ![5, 12]
  | 2 => intVecToEuclidean ![3, 7] | 3 => intVecToEuclidean ![1, 2]
  | 4 => intVecToEuclidean ![1, 1]

lemma ex43PrimalGen_def : ex43PrimalGen = fun i : Fin 5 ↦ match i with
    | 0 => intVecToEuclidean ![1, 0] | 1 => intVecToEuclidean ![5, 12]
    | 2 => intVecToEuclidean ![3, 7] | 3 => intVecToEuclidean ![1, 2]
    | 4 => intVecToEuclidean ![1, 1] := by rfl

@[simp, grind =] theorem ex43PrimalGen_apply (i : Fin 5) : ex43PrimalGen i = match i with
    | 0 => intVecToEuclidean ![1, 0] | 1 => intVecToEuclidean ![5, 12]
    | 2 => intVecToEuclidean ![3, 7] | 3 => intVecToEuclidean ![1, 2]
    | 4 => intVecToEuclidean ![1, 1] := by rfl

/-- Ordered minimal generating family `((0, 1), (12, -5), (1, 0), (3, -1), (5, -2))` of
`dualSemigroup ex43Semigroup`. -/
noncomputable def ex43DualGen (j : Fin 5) : E (Fin 2) := match j with
  | 0 => intVecToEuclidean ![0, 1] | 1 => intVecToEuclidean ![12, -5]
  | 2 => intVecToEuclidean ![1, 0] | 3 => intVecToEuclidean ![3, -1]
  | 4 => intVecToEuclidean ![5, -2]

lemma ex43DualGen_def : ex43DualGen = fun j : Fin 5 ↦ match j with
    | 0 => intVecToEuclidean ![0, 1] | 1 => intVecToEuclidean ![12, -5]
    | 2 => intVecToEuclidean ![1, 0] | 3 => intVecToEuclidean ![3, -1]
    | 4 => intVecToEuclidean ![5, -2] := by rfl

@[simp, grind =] theorem ex43DualGen_apply (j : Fin 5) : ex43DualGen j = match j with
    | 0 => intVecToEuclidean ![0, 1] | 1 => intVecToEuclidean ![12, -5]
    | 2 => intVecToEuclidean ![1, 0] | 3 => intVecToEuclidean ![3, -1]
    | 4 => intVecToEuclidean ![5, -2] := by rfl

private lemma diffLattice_ex43Semigroup_eq : diffLattice ex43Semigroup = stdLattice 2 := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr fun _ hx ↦ ?_) ?_
  · obtain ⟨z, hz, _⟩ := mem_ex43Semigroup_iff.mp hx; exact ⟨z, hz⟩
  · rintro _ ⟨z, rfl⟩
    have h10 : intVecToEuclidean ![1, 0] ∈ diffLattice ex43Semigroup :=
      AddSubgroup.subset_closure (mem_ex43Semigroup_iff.mpr ⟨![1, 0], rfl, by decide, by decide⟩)
    have h01 : intVecToEuclidean ![0, 1] ∈ diffLattice ex43Semigroup := by
      rw [show intVecToEuclidean ![0, 1] =
          intVecToEuclidean ![1, 1] - intVecToEuclidean ![1, 0] by
        rw [← map_sub]; congr 1; ext j; fin_cases j <;> decide]
      exact sub_mem (AddSubgroup.subset_closure
        (mem_ex43Semigroup_iff.mpr ⟨![1, 1], rfl, by decide, by decide⟩)) h10
    rw [show intVecToEuclidean z = z 0 • intVecToEuclidean ![1, 0] +
        z 1 • intVecToEuclidean ![0, 1] by
      rw [← map_zsmul, ← map_zsmul, ← map_add]; congr 1; ext j; fin_cases j <;> simp]
    exact add_mem (zsmul_mem h10 _) (zsmul_mem h01 _)

private lemma mem_dualSemigroup_ex43Semigroup_iff' {y : E (Fin 2)} :
    y ∈ dualSemigroup ex43Semigroup ↔
      ∃ w : Fin 2 → ℤ, intVecToEuclidean w = y ∧ 0 ≤ w 0 ∧ 0 ≤ 5 * w 0 + 12 * w 1 := by
  rw [mem_dualSemigroup_iff_forall_mem, diffLattice_ex43Semigroup_eq, dualLattice_stdLattice,
    mem_stdLattice_iff]
  refine ⟨fun ⟨⟨w, hw⟩, hcone⟩ ↦ ⟨w, hw, ?_, ?_⟩, fun ⟨w, hw, hw0, hw12⟩ ↦ ⟨⟨w, hw⟩, ?_⟩⟩
  · have h := hcone (intVecToEuclidean ![1, 0])
      (mem_ex43Semigroup_iff.mpr ⟨![1, 0], rfl, by decide, by decide⟩)
    rw [← hw, inner_intVecToEuclidean] at h
    exact_mod_cast (by simpa [dotProduct] using h : (0 : ℝ) ≤ w 0)
  · have h := hcone (intVecToEuclidean ![5, 12])
      (mem_ex43Semigroup_iff.mpr ⟨![5, 12], rfl, by decide, by decide⟩)
    rw [← hw, inner_intVecToEuclidean] at h
    exact_mod_cast (by simpa [dotProduct] using h : (0 : ℝ) ≤ 5 * (w 0 : ℝ) + 12 * w 1)
  · intro x hx; obtain ⟨z, rfl, hz1, hz12⟩ := mem_ex43Semigroup_iff.mp hx
    rw [← hw, inner_intVecToEuclidean]
    have h12 : 0 ≤ 12 * (z ⬝ᵥ w) := by
      have hid : 12 * (z ⬝ᵥ w) = w 0 * (12 * z 0 - 5 * z 1) + (5 * w 0 + 12 * w 1) * z 1 := by
        simp [dotProduct]; ring
      rw [hid]; exact add_nonneg (mul_nonneg hw0 (by omega)) (mul_nonneg hw12 hz1)
    exact_mod_cast (by omega : 0 ≤ z ⬝ᵥ w)

private lemma eq_zero_vec2' (z : Fin 2 → ℤ) (h : z 0 = 0 ∧ z 1 = 0) : z = 0 := by
  ext i; fin_cases i <;> simp [h.1, h.2]

/-- `ex43PrimalGen` is a minimal generating family of `ex43Semigroup`. -/
theorem isMinimalGeneratingFamily_ex43PrimalGen :
    IsMinimalGeneratingFamily ex43Semigroup ex43PrimalGen := by
  have hinj : Injective ex43PrimalGen := fun i₁ i₂ h ↦ by
    have h1 := congrArg (fun v : E (Fin 2) ↦ v 1) h
    fin_cases i₁ <;> fin_cases i₂ <;> simp at h1 ⊢
  refine (isMinimalGeneratingFamily_iff isPositiveAffineSemigroup_ex43Semigroup).mpr ⟨hinj, ?_⟩
  have himg : Finset.univ.image ex43PrimalGen = minGenSet ex43Semigroup := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ ?_) ?_
    · rw [mem_minGenSet_iff isPositiveAffineSemigroup_ex43Semigroup]
      refine ⟨by fin_cases i <;> exact mem_ex43Semigroup_iff.mpr ⟨_, rfl, by decide, by decide⟩,
        by fin_cases i <;> rw [ex43PrimalGen_apply, ← map_zero intVecToEuclidean] <;>
          exact intVecToEuclidean_injective.ne (by decide), fun y hy z hz hyw ↦ ?_⟩
      obtain ⟨zy, rfl, hy1, hy2⟩ := mem_ex43Semigroup_iff.mp hy
      obtain ⟨zw, rfl, hw1, hw2⟩ := mem_ex43Semigroup_iff.mp hz
      fin_cases i
      all_goals
        rw [ex43PrimalGen_apply, ← map_add] at hyw
        have heq := intVecToEuclidean_injective hyw
        have h0 := congrFun heq 0; have h1 := congrFun heq 1; simp at h0 h1
        have hor : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0) := by
          first
          | omega
          | have hlo : 0 ≤ zy 0 := by omega
            have hhi : zy 0 ≤ 3 := by omega
            interval_cases zy 0 <;> omega
        exact hor.imp (fun h ↦ by rw [eq_zero_vec2' zy h, map_zero])
          (fun h ↦ by rw [eq_zero_vec2' zw h, map_zero])
    · rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin,
        card_minGenSet_ex43Semigroup]
  rw [← himg, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- `ex43DualGen` is a minimal generating family of `dualSemigroup ex43Semigroup`. -/
theorem isMinimalGeneratingFamily_ex43DualGen :
    IsMinimalGeneratingFamily (dualSemigroup ex43Semigroup) ex43DualGen := by
  have hinj : Injective ex43DualGen := fun j₁ j₂ h ↦ by
    have h0 := congrArg (fun v : E (Fin 2) ↦ v 0) h
    fin_cases j₁ <;> fin_cases j₂ <;> simp at h0 ⊢
  refine (isMinimalGeneratingFamily_iff isPositiveAffineSemigroup_ex43Semigroup.dualSemigroup).mpr
    ⟨hinj, ?_⟩
  have hdpos := isPositiveAffineSemigroup_ex43Semigroup.dualSemigroup
  have himg : Finset.univ.image ex43DualGen = minGenSet (dualSemigroup ex43Semigroup) := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j _ ↦ ?_) ?_
    · rw [mem_minGenSet_iff hdpos]
      refine ⟨by fin_cases j <;>
          exact mem_dualSemigroup_ex43Semigroup_iff'.mpr ⟨_, rfl, by decide, by decide⟩,
        by fin_cases j <;> rw [ex43DualGen_apply, ← map_zero intVecToEuclidean] <;>
          exact intVecToEuclidean_injective.ne (by decide), fun y hy z hz hyz ↦ ?_⟩
      obtain ⟨zy, rfl, hy1, hy2⟩ := mem_dualSemigroup_ex43Semigroup_iff'.mp hy
      obtain ⟨zw, rfl, hw1, hw2⟩ := mem_dualSemigroup_ex43Semigroup_iff'.mp hz
      fin_cases j
      all_goals
        rw [ex43DualGen_apply, ← map_add] at hyz
        have heq := intVecToEuclidean_injective hyz
        have h0 := congrFun heq 0; have h1 := congrFun heq 1; simp at h0 h1
        have hor : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0) := by
          first
          | omega
          | have hlo : 0 ≤ zy 0 := by omega
            have hhi : zy 0 ≤ 5 := by omega
            interval_cases zy 0 <;> omega
        exact hor.imp (fun h ↦ by rw [eq_zero_vec2' zy h, map_zero])
          (fun h ↦ by rw [eq_zero_vec2' zw h, map_zero])
    · rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin,
        card_minGenSet_dualSemigroup_ex43Semigroup]
  rw [← himg, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- The `5 × 5` slack matrix of `ex43Semigroup`. -/
def ex47SlackMatrix : Matrix (Fin 5) (Fin 5) ℕ := of fun i j ↦ match i, j with
  | 0, 0 => 0 | 0, 1 => 12 | 0, 2 => 1 | 0, 3 => 3 | 0, 4 => 5
  | 1, 0 => 12 | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 3 | 1, 4 => 1
  | 2, 0 => 7 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 2 | 2, 4 => 1
  | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1
  | 4, 0 => 1 | 4, 1 => 7 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 3

lemma ex47SlackMatrix_def : ex47SlackMatrix = of fun (i j : Fin 5) ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 12 | 0, 2 => 1 | 0, 3 => 3 | 0, 4 => 5
    | 1, 0 => 12 | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 3 | 1, 4 => 1
    | 2, 0 => 7 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 2 | 2, 4 => 1
    | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1
    | 4, 0 => 1 | 4, 1 => 7 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 3 := by rfl

@[simp, grind =] theorem ex47SlackMatrix_apply (i j : Fin 5) : ex47SlackMatrix i j =
    match i, j with
    | 0, 0 => 0 | 0, 1 => 12 | 0, 2 => 1 | 0, 3 => 3 | 0, 4 => 5
    | 1, 0 => 12 | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 3 | 1, 4 => 1
    | 2, 0 => 7 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 2 | 2, 4 => 1
    | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1
    | 4, 0 => 1 | 4, 1 => 7 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 3 := by rfl

/-- Entrywise pairing identity `ex47SlackMatrix i j = ⟨ex43PrimalGen i, ex43DualGen j⟩`. -/
theorem ex47SlackMatrix_eq_inner (i j : Fin 5) :
    ((ex47SlackMatrix i j : ℕ) : ℝ) = ⟪ex43PrimalGen i, ex43DualGen j⟫_ℝ := by
  fin_cases i <;> fin_cases j <;>
    rw [ex43PrimalGen_apply, ex43DualGen_apply, inner_intVecToEuclidean] <;>
    norm_num [dotProduct, Fin.sum_univ_two]

/-- `ex47SlackMatrix` is a slack matrix of `ex43Semigroup`. -/
theorem isSlackMatrixOf_ex43Semigroup : IsSlackMatrixOf ex43Semigroup ex47SlackMatrix :=
  isSlackMatrixOf_iff.mpr ⟨ex43PrimalGen, ex43DualGen, isMinimalGeneratingFamily_ex43PrimalGen,
    isMinimalGeneratingFamily_ex43DualGen, ex47SlackMatrix_eq_inner⟩

/-- The `5 × 4` nonnegative integer left factor of `ex47SlackMatrix`. -/
def ex47LeftFactor : Matrix (Fin 5) (Fin 4) ℕ := of fun i k ↦ match i, k with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 0 | 0, 3 => 1 | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1 | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1
  | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => 0 | 4, 3 => 1

lemma ex47LeftFactor_def : ex47LeftFactor = of fun (i : Fin 5) (k : Fin 4) ↦ match i, k with
    | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1
    | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1
    | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => 0 | 4, 3 => 1 := by rfl

@[simp, grind =] theorem ex47LeftFactor_apply (i : Fin 5) (k : Fin 4) : ex47LeftFactor i k =
    match i, k with
    | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1
    | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1
    | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => 0 | 4, 3 => 1 := by rfl

/-- The `4 × 5` nonnegative integer right factor of `ex47SlackMatrix`. -/
def ex47RightFactor : Matrix (Fin 4) (Fin 5) ℕ := of fun k j ↦ match k, j with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0
  | 1, 0 => 0 | 1, 1 => 6 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2
  | 2, 0 => 6 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 0
  | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1

lemma ex47RightFactor_def : ex47RightFactor = of fun (k : Fin 4) (j : Fin 5) ↦ match k, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0
    | 1, 0 => 0 | 1, 1 => 6 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2
    | 2, 0 => 6 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 0
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1 := by rfl

@[simp, grind =] theorem ex47RightFactor_apply (k : Fin 4) (j : Fin 5) : ex47RightFactor k j =
    match k, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0
    | 1, 0 => 0 | 1, 1 => 6 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2
    | 2, 0 => 6 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 0
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1 := by rfl

/-- Explicit size-`4` nonnegative integer factorization `ex47LeftFactor * ex47RightFactor =
ex47SlackMatrix`. -/
theorem ex47LeftFactor_mul_ex47RightFactor :
    ex47LeftFactor * ex47RightFactor = ex47SlackMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The `5 × 5` slack matrix `ex47SlackMatrix` has nonnegative integer rank at most `4`. -/
theorem nonnegIntRank_ex47SlackMatrix_le_four : ex47SlackMatrix.nonnegIntRank ≤ 4 :=
  nonnegIntRank_le_iff.mpr ⟨ex47LeftFactor, ex47RightFactor, ex47LeftFactor_mul_ex47RightFactor⟩

private lemma nat_mul_eq_one {a b : ℕ} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp_all

private lemma exists_third_fin3 {k₁ k₂ : Fin 3} (hne : k₁ ≠ k₂) :
    ∃ k₀ : Fin 3, ∀ f : Fin 3 → ℕ, ∑ k, f k = f k₀ + f k₁ + f k₂ := by
  rcases k₁ with ⟨i₁, hi₁⟩; rcases k₂ with ⟨i₂, hi₂⟩
  have hne' : i₁ ≠ i₂ := fun h ↦ hne (Fin.ext h)
  refine ⟨⟨3 - (i₁ + i₂), by omega⟩, fun f ↦ ?_⟩
  rw [Fin.sum_univ_three]; interval_cases i₁ <;> interval_cases i₂ <;> simp_all <;> omega

private lemma not_hasFactorizationOfSize_three_ex47SlackMatrix :
    ¬ ex47SlackMatrix.HasFactorizationOfSize 3 := by
  rw [hasFactorizationOfSize_iff_sum_vecMulVec]
  rintro ⟨u, v, hsum⟩
  have he : ∀ i j : Fin 5, ∑ k : Fin 3, u k i * v k j = ex47SlackMatrix i j := fun i j ↦ by
    simpa [Matrix.sum_apply, vecMulVec_apply] using congr_fun (congr_fun hsum i) j
  have h01 : ∑ k : Fin 3, u k 0 * v k 1 = 12 := he 0 1
  have h10 : ∑ k : Fin 3, u k 1 * v k 0 = 12 := he 1 0
  have h00 : ∀ k : Fin 3, u k 0 = 0 ∨ v k 0 = 0 := fun k ↦ Nat.mul_eq_zero.mp <| by
    have := he 0 0; rw [ex47SlackMatrix_apply, Finset.sum_eq_zero_iff] at this
    exact this k (Finset.mem_univ k)
  have h11 : ∀ k : Fin 3, u k 1 = 0 ∨ v k 1 = 0 := fun k ↦ Nat.mul_eq_zero.mp <| by
    have := he 1 1; rw [ex47SlackMatrix_apply, Finset.sum_eq_zero_iff] at this
    exact this k (Finset.mem_univ k)
  obtain ⟨k₁, _, hk₁⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : Fin 3, u k 0 * v k 1 ≠ 0)
  obtain ⟨k₂, _, hk₂⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : Fin 3, u k 1 * v k 0 ≠ 0)
  have hu₁0 : u k₁ 0 ≠ 0 := left_ne_zero_of_mul hk₁
  have hv₁1 : v k₁ 1 ≠ 0 := right_ne_zero_of_mul hk₁
  have hv₁0 : v k₁ 0 = 0 := (h00 k₁).resolve_left hu₁0
  have hu₁1 : u k₁ 1 = 0 := (h11 k₁).resolve_right hv₁1
  have hu₂1 : u k₂ 1 ≠ 0 := left_ne_zero_of_mul hk₂
  have hv₂0 : v k₂ 0 ≠ 0 := right_ne_zero_of_mul hk₂
  have hu₂0 : u k₂ 0 = 0 := (h00 k₂).resolve_right hv₂0
  have hv₂1 : v k₂ 1 = 0 := (h11 k₂).resolve_left hu₂1
  have hk₁₂ : k₁ ≠ k₂ := fun h ↦ hu₁0 (h ▸ hu₂0)
  obtain ⟨k₀, hsumk⟩ := exists_third_fin3 hk₁₂
  have he3 : ∀ i j : Fin 5, u k₀ i * v k₀ j + u k₁ i * v k₁ j + u k₂ i * v k₂ j =
      ex47SlackMatrix i j := fun i j ↦ (hsumk fun k ↦ u k i * v k j).symm.trans (he i j)
  by_cases hu₀0 : u k₀ 0 = 0 <;> by_cases hu₀1 : u k₀ 1 = 0
  · have h02 := he3 0 2; have h04 := he3 0 4; have h12 := he3 1 2; have h14 := he3 1 4
    have h30 := he3 3 0; have h32 := he3 3 2; have h34 := he3 3 4; have h40 := he3 4 0
    simp only [ex47SlackMatrix_apply, hu₀0, hu₀1, hu₂0, hu₁1, zero_mul, zero_add,
      add_zero] at h02 h04 h12 h14
    simp only [ex47SlackMatrix_apply, hv₁0, mul_zero, add_zero] at h30 h40
    simp only [ex47SlackMatrix_apply] at h32 h34
    have h02' := nat_mul_eq_one h02; have h14' := nat_mul_eq_one h14
    have hv₁4 : v k₁ 4 = 5 := by simpa [h02'.1] using h04
    have hv₂2 : v k₂ 2 = 5 := by simpa [h14'.1] using h12
    rw [hv₁4] at h34; rw [hv₂2] at h32
    have hu₁3 : u k₁ 3 = 0 := by omega
    have hu₂3 : u k₂ 3 = 0 := by omega
    simp only [hu₁3, hu₂3, zero_mul, add_zero] at h30 h32
    have h32' := nat_mul_eq_one h32
    have hv₀0 : v k₀ 0 = 2 := by simpa [h32'.1] using h30
    have hv₂0_12 : v k₂ 0 = 12 := by
      have h10' := he3 1 0
      simp only [ex47SlackMatrix_apply, hu₀1, hu₁1, zero_mul, zero_add] at h10'
      simpa [h14'.1] using h10'
    rw [hv₀0, hv₂0_12] at h40; omega
  · have hv₀1 : v k₀ 1 = 0 := (h11 k₀).resolve_left hu₀1
    have h21 := he3 2 1; have h01' := he3 0 1; have h02 := he3 0 2
    simp only [ex47SlackMatrix_apply, hv₀1, hv₂1, mul_zero, zero_add, add_zero] at h21 h01'
    simp only [ex47SlackMatrix_apply, hu₀0, hu₂0, zero_mul, zero_add, add_zero] at h02
    have hu₁0_12 : u k₁ 0 = 12 := by simpa [(nat_mul_eq_one h21).2] using h01'
    rw [hu₁0_12] at h02; omega
  · have hv₀0 : v k₀ 0 = 0 := (h00 k₀).resolve_left hu₀0
    have h40 := he3 4 0; have h10' := he3 1 0; have h12 := he3 1 2
    simp only [ex47SlackMatrix_apply, hv₀0, hv₁0, mul_zero, zero_add, add_zero] at h40 h10'
    simp only [ex47SlackMatrix_apply, hu₀1, hu₁1, zero_mul, zero_add, add_zero] at h12
    have hu₂1_12 : u k₂ 1 = 12 := by simpa [(nat_mul_eq_one h40).2] using h10'
    rw [hu₂1_12] at h12; omega
  · have hv₀0 : v k₀ 0 = 0 := (h00 k₀).resolve_left hu₀0
    have hv₀1 : v k₀ 1 = 0 := (h11 k₀).resolve_left hu₀1
    have h40 := he3 4 0; have h30 := he3 3 0; have h21 := he3 2 1; have h31 := he3 3 1
    simp only [ex47SlackMatrix_apply, hv₀0, hv₁0, mul_zero, zero_add, add_zero] at h40 h30
    simp only [ex47SlackMatrix_apply, hv₀1, hv₂1, mul_zero, zero_add, add_zero] at h21 h31
    have hu₂3 : u k₂ 3 = 2 := by simpa [(nat_mul_eq_one h40).2] using h30
    have hu₁3 : u k₁ 3 = 2 := by simpa [(nat_mul_eq_one h21).2] using h31
    have h32 := he3 3 2; have h34 := he3 3 4
    simp only [ex47SlackMatrix_apply, hu₁3, hu₂3] at h32 h34
    have hv₁2 : v k₁ 2 = 0 := by omega
    have hv₂2 : v k₂ 2 = 0 := by omega
    have hv₁4 : v k₁ 4 = 0 := by omega
    have hv₂4 : v k₂ 4 = 0 := by omega
    have h02 := he3 0 2; have h04 := he3 0 4; have h22 := he3 2 2; have h24 := he3 2 4
    simp only [ex47SlackMatrix_apply, hv₁2, hv₂2, hv₁4, hv₂4, mul_zero,
      add_zero] at h02 h04 h22 h24
    have h02' := nat_mul_eq_one h02
    have hv₀4 : v k₀ 4 = 5 := by simpa [h02'.1] using h04
    have hu₀2 : u k₀ 2 = 3 := by simpa [h02'.2] using h22
    rw [hu₀2, hv₀4] at h24; omega

/-- The `5 × 5` slack matrix `ex47SlackMatrix` has exact nonnegative integer rank `4`. -/
theorem nonnegIntRank_ex47SlackMatrix : ex47SlackMatrix.nonnegIntRank = 4 := by
  refine le_antisymm nonnegIntRank_ex47SlackMatrix_le_four ?_
  rw [← not_lt, Nat.lt_succ_iff, nonnegIntRank_le_iff]
  exact not_hasFactorizationOfSize_three_ex47SlackMatrix

/-- The minimal lift size of `ex43Semigroup` equals `4`. -/
theorem minLiftSize_ex43Semigroup : minLiftSize ex43Semigroup = 4 :=
  (minLiftSize_eq_nonnegIntRank isPositiveAffineSemigroup_ex43Semigroup
    isSlackMatrixOf_ex43Semigroup).trans nonnegIntRank_ex47SlackMatrix

/-- The minimal grading-lift embedding dimension of `Spec(ℂ[ex43Semigroup])` equals `4`. -/
theorem minGradingLiftEmbeddingDim_ex43Semigroup :
    minGradingLiftEmbeddingDim ex43Semigroup = 4 :=
  (minGradingLiftEmbeddingDim_eq_nonnegIntRank isPositiveAffineSemigroup_ex43Semigroup
    isSlackMatrixOf_ex43Semigroup).trans nonnegIntRank_ex47SlackMatrix

end Example47

end Papers.arxiv_2407_14764
