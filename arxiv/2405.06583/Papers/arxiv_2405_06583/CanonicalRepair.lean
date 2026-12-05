module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Kruglik, Han Mao Kiah, Son Hoang
   Dau, Eitan Yaakobi, "Private Repair of a Single Erasure in Reed-Solomon Codes",
   arXiv:2405.06583 (v1), https://arxiv.org/abs/2405.06583. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06583.SecretSharing

/-!
# Canonical Random Repair Schemes, Evaluation Matrices, and Remark 1

This module formalizes Definitions 5–6, scalar-query $t$-privacy, and Remark 1 of Section IV
(*A Lower Bound on Repair Bandwidth*) of Kruglik, Kiah, Dau, and Yaakobi, *"Private Repair of a
Single Erasure in Reed-Solomon Codes"* (`arXiv:2405.06583v1`), under standard Lean axioms:

1. **Definition 5 (`\label{def:CRRS}`, `CanonicalRandomRepairScheme`) and Definition 6
   (Evaluation matrix)**:
   `CanonicalRandomRepairScheme` packages the polynomials $P_i^{(j^*)}(X)$, denominator function
   $Q^{(j^*)}(\alpha)$, randomness distribution `randPMF`, random mask polynomial $R_r(X)$, and
   parity-check polynomials $r_i(X) \in K[X]_{< |I| - k}$, together with scalar-query $t$-privacy
   (`IsTPrivate`, `isTPrivate_iff_marginal_eq`) and the realized linear repair evaluation matrix
   (`evalMatrix`, `isLinearRepairEvalMatrix`).
2. **Remark 1 (`secretSharingCRRS`)**:
   Realizes `secretSharingScheme` (Construction II) as a `CanonicalRandomRepairScheme` with
   $P_i^{(j^*)}(X) = L_W(u_i(X - \alpha_{j^*}))$,
   $Q^{(j^*)}(\alpha) = (\alpha - \alpha_{j^*})^{-1}$, and
   $R \sim \mathrm{Unif}(\mathrm{ValidMaskPoly}\, K\, t\, \alpha_{j^*})$, proving
   `secretSharingCRRS_isTPrivate`.
-/

public section

open scoped ENNReal
open Polynomial TauCeti InformationTheory

namespace Papers.arxiv_2405_06583

/-! ### Part 1: Definition 5 (CRRS), Scalar-Query Privacy, and Definition 6 (Eval Matrix) -/

section CRRSModel

/-- **Definition 5 (`\label{def:CRRS}`, `full_version.tex:562-568`)**: a canonical random
(linear) repair scheme (CRRS) for single-erasure repair of $\mathrm{RS}(\alpha, k)$ over $K / B$,
corresponding to polynomials $\{P_i^{(j^*)}(X)\}$, denominator function $Q^{(j^*)}(x)$, random
mask polynomial $R_r(X)$, and parity-check polynomials $r_i(X) \in K[X]_{< |I| - k}$ factoring on
helpers $j \neq j^*$ as $r_i(\alpha_j) = P_i^{(j^*)}(\alpha_j) Q^{(j^*)}(\alpha_j) R_r(\alpha_j)$
with full $B$-rank at row $j^*$. -/
structure CanonicalRandomRepairScheme (B K ι ιB : Type*)
    [Field B] [Field K] [Algebra B K] [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α) (k : ℕ) where
  /-- Polynomial family $P_i^{(j^*)}(X) \in K[X]$ indexed by target `jStar` and column `i`. -/
  polyP : ι → ιB → K[X]
  /-- Helper denominator / query shaping function $Q^{(j^*)}(x) \in K$. -/
  queryQ : ι → K → K
  /-- Private randomness space for target coordinate `jStar`. -/
  Rand : ι → Type*
  /-- Distribution of the repair node's private randomness for target `jStar`. -/
  randPMF : ∀ jStar : ι, PMF (Rand jStar)
  /-- Mask polynomial $R_r(X) \in K[X]$ determined by randomness draw `r`. -/
  maskPoly : ∀ jStar : ι, Rand jStar → K[X]
  /-- Parity-check polynomials $r_i(X) \in K[X]_{< |I| - k}$ realizing the dual codewords. -/
  parityPoly : ∀ jStar : ι, Rand jStar → ιB → K[X]
  /-- Dual-code degree condition: every $r_i$ belongs to $K[X]_{< |I| - k}$. -/
  parityPoly_mem_degreeLT :
    ∀ (jStar : ι) (r : Rand jStar) (i : ιB),
      parityPoly jStar r i ∈ Polynomial.degreeLT K (Fintype.card ι - k)
  /-- Helper factorization: for $j \neq j^*$,
  $r_i(\alpha_j) = P_i^{(j^*)}(\alpha_j) Q^{(j^*)}(\alpha_j) R_r(\alpha_j)$. -/
  parityPoly_eval_ne :
    ∀ (jStar : ι) (r : Rand jStar) (i : ιB) {j : ι}, j ≠ jStar →
      (parityPoly jStar r i).eval (α j) =
        (polyP jStar i).eval (α j) * queryQ jStar (α j) * (maskPoly jStar r).eval (α j)
  /-- Target row recoverability: at row $j^*$, the dual codeword entries
  $\{\lambda_{\alpha_{j^*}} r_i(\alpha_{j^*})\}_{i \in \iota_B}$ span $K$ over $B$. -/
  target_row_span_top :
    ∀ (jStar : ι) (r : Rand jStar), r ∈ (randPMF jStar).support →
      Submodule.span B (Set.range fun i : ιB ↦
        (grsNodalUnit hα jStar : K) * (parityPoly jStar r i).eval (α jStar)) = ⊤

namespace CanonicalRandomRepairScheme

variable {B K ι ιB : Type*} [Field B] [Field K] [Algebra B K] [Fintype ι] [DecidableEq ι]
  {α : ι → K} {hα : Function.Injective α} {k : ℕ}

/-- Single scalar query $\mathsf{Q}^{(j^*)}(\alpha_j) = Q^{(j^*)}(\alpha_j) R_r(\alpha_j) \in K$
sent to helper node $j \neq j^*$ in Definition 5. -/
def scalarQuery (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (jStar : ι) (r : S.Rand jStar) (j : {j : ι // j ≠ jStar}) : K :=
  S.queryQ jStar (α j.1) * (S.maskPoly jStar r).eval (α j.1)

/-- Evaluation lemma for `CanonicalRandomRepairScheme.scalarQuery`. -/
@[simp]
theorem scalarQuery_apply (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (jStar : ι) (r : S.Rand jStar) (j : {j : ι // j ≠ jStar}) :
    S.scalarQuery jStar r j = S.queryQ jStar (α j.1) * (S.maskPoly jStar r).eval (α j.1) := by
  rfl

/-- **Definition 6 (`full_version.tex:578-588`)**: the $|I| \times |\iota_B|$ evaluation matrix
$\mathbb{M}^{(j^*)}$ with entries $M_{j, i} = \lambda_{\alpha_j} r_i(\alpha_j)$ for a CRRS draw
`r : S.Rand jStar`. -/
noncomputable def evalMatrix (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (jStar : ι) (r : S.Rand jStar) : Matrix ι ιB K :=
  Matrix.of fun j i ↦ (grsNodalUnit hα j : K) * (S.parityPoly jStar r i).eval (α j)

/-- Entry evaluation lemma for `CanonicalRandomRepairScheme.evalMatrix`. -/
@[simp]
theorem evalMatrix_apply (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (jStar : ι) (r : S.Rand jStar) (j : ι) (i : ιB) :
    S.evalMatrix jStar r j i = (grsNodalUnit hα j : K) * (S.parityPoly jStar r i).eval (α j) := by
  rfl

/-- Helper-row $B$-rank bandwidth $\sum_{j \neq j^*} \dim_B \mathrm{span}_B \{M_{j, i}\}$ of
`S.evalMatrix jStar r`. -/
noncomputable def rowBandwidth (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (jStar : ι) (r : S.Rand jStar) : ℕ :=
  ∑ j ∈ Finset.univ.erase jStar,
    Module.finrank B (Submodule.span B (Set.range (S.evalMatrix jStar r j)))

/-- Definitional unfolding of `CanonicalRandomRepairScheme.rowBandwidth`. -/
theorem rowBandwidth_def (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (jStar : ι) (r : S.Rand jStar) :
    S.rowBandwidth jStar r =
      ∑ j ∈ Finset.univ.erase jStar,
        Module.finrank B (Submodule.span B (Set.range (S.evalMatrix jStar r j))) := by
  rfl

/-- Every realized CRRS evaluation matrix `S.evalMatrix jStar r` ($r \in \mathrm{support}$) is a
valid `InformationTheory.IsLinearRepairEvalMatrix` for `reedSolomonCode α k` with bandwidth
`S.rowBandwidth jStar r`. -/
theorem isLinearRepairEvalMatrix (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (hk : k ≤ Fintype.card ι) (jStar : ι) {r : S.Rand jStar}
    (hr : r ∈ (S.randPMF jStar).support) :
    IsLinearRepairEvalMatrix (reedSolomonCode α k) B jStar (S.evalMatrix jStar r)
      (S.rowBandwidth jStar r) := by
  rw [isLinearRepairEvalMatrix_iff]
  refine ⟨?_, ?_, rfl⟩
  · intro i
    rw [euclideanDual_reedSolomonCode hα hk, mem_grsCode]
    exact ⟨S.parityPoly jStar r i, S.parityPoly_mem_degreeLT jStar r i, fun _ ↦ rfl⟩
  · have hrow : Set.range (S.evalMatrix jStar r jStar) = Set.range fun i : ιB ↦
        (grsNodalUnit hα jStar : K) * (S.parityPoly jStar r i).eval (α jStar) := by
      ext x
      simp [evalMatrix]
    rw [hrow, S.target_row_span_top jStar r hr, finrank_top]

/-- Scalar query profile of a CRRS at $\omega = \langle j^*, r \rangle$. -/
def queryProfile (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (ω : Σ j : ι, S.Rand j) (u : ι) : Option K :=
  if h : u = ω.1 then none else some (S.scalarQuery ω.1 ω.2 ⟨u, h⟩)

/-- Joint distribution over $\Sigma j : \iota, \mathrm{Rand}(j)$ under a uniform target prior
$j^* \sim \mathrm{Unif}(\iota)$. -/
noncomputable def jointPMF [Nonempty ι] (S : CanonicalRandomRepairScheme B K ι ιB hα k) :
    PMF (Σ j : ι, S.Rand j) :=
  (uniformPMF ι).bind fun j ↦ (S.randPMF j).map (Sigma.mk j)

/-- Point mass formula for `CanonicalRandomRepairScheme.jointPMF`. -/
@[simp]
theorem jointPMF_apply [Nonempty ι] (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (j : ι) (r : S.Rand j) :
    S.jointPMF ⟨j, r⟩ = (Fintype.card ι : ℝ≥0∞)⁻¹ * S.randPMF j r := by
  classical
  simp only [jointPMF, PMF.bind_apply, uniformPMF_apply]
  rw [tsum_eq_single j]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single r]
    · simp
    · intro r' hr'
      have hne : (⟨j, r⟩ : Σ i, S.Rand i) ≠ ⟨j, r'⟩ := by
        intro h
        cases h
        exact hr' rfl
      simp only [hne, ↓reduceIte]
  · intro j' hj'
    simp [PMF.map_apply, hj'.symm]

/-- Coalition scalar-query event observed by helper subset $J \subseteq I$. -/
def coalitionEvent (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (J : Finset ι) (qObs : J → K) : Set (Σ j : ι, S.Rand j) :=
  {ω | ∀ u : J, S.queryProfile ω u.1 = some (qObs u)}

/-- Marginal randomness fiber at candidate target $j \notin J$ producing scalar queries `qObs`. -/
def marginalCoalitionEvent (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    {J : Finset ι} (j : ι) (hj : j ∉ J) (qObs : J → K) : Set (S.Rand j) :=
  {r | ∀ u : J, S.scalarQuery j r ⟨u.1, fun h ↦ hj (h ▸ u.2)⟩ = qObs u}

/-- Membership characterization for `CanonicalRandomRepairScheme.marginalCoalitionEvent`. -/
@[simp]
theorem mem_marginalCoalitionEvent (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    {J : Finset ι} (j : ι) (hj : j ∉ J) (qObs : J → K) (r : S.Rand j) :
    r ∈ S.marginalCoalitionEvent j hj qObs ↔
      ∀ u : J, S.scalarQuery j r ⟨u.1, fun h ↦ hj (h ▸ u.2)⟩ = qObs u := Iff.rfl

/-- Scalar-query $t$-privacy of a CRRS: for every helper coalition $J$ ($|J| \le t$), every
realizable scalar query tuple `qObs : J → K`, and every $j^* \notin J$,
$\Pr(\beta = j^* \mid \{Q^{(\beta)}(\alpha_u) R(\alpha_u) = q_{\mathrm{obs}}(u)\}_{u \in J}) =
(|I| - |J|)^{-1}$. -/
def IsTPrivate [Nonempty ι] (S : CanonicalRandomRepairScheme B K ι ιB hα k) (t : ℕ) : Prop :=
  ∀ (J : Finset ι), J.card ≤ t →
    ∀ (qObs : J → K),
      S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs) ≠ 0 →
        ∀ jStar : ι, jStar ∉ J →
          discreteCondProb S.jointPMF {ω | ω.1 = jStar} (S.coalitionEvent J qObs) =
            ((Fintype.card ι - J.card : ℕ) : ℝ≥0∞)⁻¹

private lemma jointPMF_inter_target_eq_of_notMem [Nonempty ι]
    (S : CanonicalRandomRepairScheme B K ι ιB hα k) (J : Finset ι) (qObs : J → K)
    {j : ι} (hj : j ∉ J) :
    S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs ∩ {ω | ω.1 = j}) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ *
        (S.randPMF j).toOuterMeasure (S.marginalCoalitionEvent j hj qObs) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  have hlhs : ∀ ω : Σ i : ι, S.Rand i,
      (S.coalitionEvent J qObs ∩ {ω | ω.1 = j}).indicator S.jointPMF ω =
        if h : ω.1 = j then
          (Fintype.card ι : ℝ≥0∞)⁻¹ *
            (S.marginalCoalitionEvent j hj qObs).indicator (S.randPMF j) (h ▸ ω.2)
        else 0 := by
    rintro ⟨j', r'⟩
    by_cases hj' : j' = j
    · subst hj'
      by_cases hr : r' ∈ S.marginalCoalitionEvent j' hj qObs
      · have hmem : (⟨j', r'⟩ : Σ i, S.Rand i) ∈
            S.coalitionEvent J qObs ∩ {ω | ω.1 = j'} := by
          refine ⟨fun u ↦ ?_, rfl⟩
          have hne : u.1 ≠ j' := fun h ↦ hj (h ▸ u.2)
          simp only [queryProfile, hne, ↓reduceDIte, Option.some.injEq]
          exact hr u
        simp [hmem, hr]
      · have hnot : (⟨j', r'⟩ : Σ i, S.Rand i) ∉
            S.coalitionEvent J qObs ∩ {ω | ω.1 = j'} := by
          rintro ⟨hc, _⟩
          apply hr
          intro u
          have hne : u.1 ≠ j' := fun h ↦ hj (h ▸ u.2)
          have hcu := hc u
          simp only [queryProfile, hne, ↓reduceDIte, Option.some.injEq] at hcu
          exact hcu
        simp [hnot, hr]
    · simp [hj']
  simp_rw [hlhs]
  rw [tsum_sigma', tsum_eq_single j]
  · simp
  · intro j' hj'
    simp [hj']

private lemma jointPMF_coalitionEvent_eq [Nonempty ι]
    (S : CanonicalRandomRepairScheme B K ι ιB hα k) (J : Finset ι) (qObs : J → K) :
    S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ *
        ∑ j ∈ (Finset.univ.filter (· ∉ J)).attach,
          (S.randPMF j.1).toOuterMeasure
            (S.marginalCoalitionEvent j.1 (Finset.mem_filter.mp j.2).2 qObs) := by
  classical
  let f : ι → Set (Σ j : ι, S.Rand j) := fun j ↦ S.coalitionEvent J qObs ∩ {ω | ω.1 = j}
  have hunion : S.coalitionEvent J qObs = ⋃ j : ι, f j := by
    ext ω
    simp [f]
  let _ : MeasurableSpace (Σ j : ι, S.Rand j) := ⊤
  have _ : MeasurableSingletonClass (Σ j : ι, S.Rand j) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hdisj : Pairwise (Function.onFun Disjoint f) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω (hi : ω ∈ f i) (hj' : ω ∈ f j) ↦ hij (hi.2.symm.trans hj'.2)
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, hunion,
    MeasureTheory.measure_iUnion hdisj (fun _ ↦ MeasurableSpace.measurableSet_top)]
  simp_rw [PMF.toMeasure_apply_eq_toOuterMeasure, f, tsum_fintype]
  have hmem_zero : ∀ j ∈ J, S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs ∩ {ω | ω.1 = j}) =
      0 := by
    intro j hj
    have hempty : S.coalitionEvent J qObs ∩ {ω | ω.1 = j} = ∅ := by
      ext ⟨j', r'⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hc, rfl⟩
      have hu := hc ⟨j', hj⟩
      simp [queryProfile] at hu
    simp [hempty]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∉ J)]
  have hzero_sum : ∑ j ∈ Finset.univ.filter (fun x ↦ ¬ x ∉ J),
      S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs ∩ {ω | ω.1 = j}) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ hmem_zero j ?_
    simpa using (Finset.mem_filter.mp hj).2
  rw [hzero_sum, add_zero, Finset.mul_sum]
  symm
  calc ∑ j ∈ (Finset.univ.filter (· ∉ J)).attach,
        (Fintype.card ι : ℝ≥0∞)⁻¹ * (S.randPMF j.1).toOuterMeasure
          (S.marginalCoalitionEvent j.1 (Finset.mem_filter.mp j.2).2 qObs)
      = ∑ j ∈ (Finset.univ.filter (· ∉ J)).attach,
          S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs ∩ {ω | ω.1 = j.1}) := by
        refine Finset.sum_congr rfl fun j _ ↦
          (jointPMF_inter_target_eq_of_notMem S J qObs (Finset.mem_filter.mp j.2).2).symm
    _ = ∑ j ∈ Finset.univ.filter (· ∉ J),
          S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs ∩ {ω | ω.1 = j}) :=
        Finset.sum_attach (Finset.univ.filter (· ∉ J))
          (fun j ↦ S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs ∩ {ω | ω.1 = j}))

private lemma crrs_toOuterMeasure_ne_top {Ω : Type*} (p : PMF Ω) (E : Set Ω) :
    p.toOuterMeasure E ≠ ∞ := by
  have huniv : p.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
    exact p.tsum_coe
  have hle : p.toOuterMeasure E ≤ p.toOuterMeasure Set.univ :=
    p.toOuterMeasure.mono (Set.subset_univ E)
  exact ne_top_of_le_ne_top (huniv ▸ ENNReal.one_ne_top) hle

/-- **Marginal-probability characterization of CRRS scalar-query $t$-privacy**: a CRRS `S` is
$t$-private iff for every coalition $J$ ($|J| \le t$), every scalar query tuple `qObs : J → K`,
and all candidate targets $j_1, j_2 \notin J$, the marginal query probabilities match. -/
theorem isTPrivate_iff_marginal_eq [Nonempty ι]
    (S : CanonicalRandomRepairScheme B K ι ιB hα k) (t : ℕ) :
    S.IsTPrivate t ↔
      ∀ (J : Finset ι), J.card ≤ t →
        ∀ (qObs : J → K) (j₁ j₂ : ι) (hj₁ : j₁ ∉ J) (hj₂ : j₂ ∉ J),
          (S.randPMF j₁).toOuterMeasure (S.marginalCoalitionEvent j₁ hj₁ qObs) =
            (S.randPMF j₂).toOuterMeasure (S.marginalCoalitionEvent j₂ hj₂ qObs) := by
  have hn0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hntop : (Fintype.card ι : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hninv0 : (Fintype.card ι : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hntop
  have hninvtop : (Fintype.card ι : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hn0
  constructor
  · intro hpriv J hJ qObs j₁ j₂ hj₁ hj₂
    by_cases hE : S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs) = 0
    · rw [jointPMF_coalitionEvent_eq, mul_eq_zero] at hE
      have hsum0 := hE.resolve_left hninv0
      rw [Finset.sum_eq_zero_iff] at hsum0
      have h1 := hsum0 ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩ (Finset.mem_attach _ _)
      have h2 := hsum0 ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂⟩⟩ (Finset.mem_attach _ _)
      exact h1.trans h2.symm
    · have h1 := hpriv J hJ qObs hE j₁ hj₁
      have h2 := hpriv J hJ qObs hE j₂ hj₂
      rw [discreteCondProb_eq, jointPMF_inter_target_eq_of_notMem S J qObs hj₁] at h1
      rw [discreteCondProb_eq, jointPMF_inter_target_eq_of_notMem S J qObs hj₂] at h2
      have hEtop := crrs_toOuterMeasure_ne_top S.jointPMF (S.coalitionEvent J qObs)
      have hEinv0 : (S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs))⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr hEtop
      have hEinvtop : (S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs))⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.mpr hE
      have heq := (ENNReal.mul_right_inj hEinv0 hEinvtop).mp (h1.trans h2.symm)
      exact (ENNReal.mul_right_inj hninv0 hninvtop).mp heq
  · intro hmarg J hJ qObs hE jStar hjStar
    rw [discreteCondProb_eq, jointPMF_inter_target_eq_of_notMem S J qObs hjStar,
      jointPMF_coalitionEvent_eq]
    have hcard_filt : (Finset.univ.filter (· ∉ J)).card = Fintype.card ι - J.card := by
      have h := Finset.card_sdiff_of_subset (Finset.subset_univ J)
      rw [Finset.card_univ] at h
      rw [← h]
      congr 1
      ext x
      simp
    have hcongr : (∑ j ∈ (Finset.univ.filter (· ∉ J)).attach,
        (S.randPMF j.1).toOuterMeasure
          (S.marginalCoalitionEvent j.1 (Finset.mem_filter.mp j.2).2 qObs)) =
        ∑ _j ∈ (Finset.univ.filter (· ∉ J)).attach,
          (S.randPMF jStar).toOuterMeasure (S.marginalCoalitionEvent jStar hjStar qObs) :=
      Finset.sum_congr rfl fun j _ ↦
        hmarg J hJ qObs j.1 jStar (Finset.mem_filter.mp j.2).2 hjStar
    rw [hcongr, Finset.sum_const, Finset.card_attach, hcard_filt, nsmul_eq_mul]
    set p := (S.randPMF jStar).toOuterMeasure (S.marginalCoalitionEvent jStar hjStar qObs)
    have hE' : (Fintype.card ι : ℝ≥0∞)⁻¹ * (((Fintype.card ι - J.card : ℕ) : ℝ≥0∞) * p) ≠ 0 := by
      rwa [jointPMF_coalitionEvent_eq, hcongr, Finset.sum_const, Finset.card_attach, hcard_filt,
        nsmul_eq_mul] at hE
    have hm0 : ((Fintype.card ι - J.card : ℕ) : ℝ≥0∞) ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul hE')
    have hmtop : ((Fintype.card ι - J.card : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hp0 : p ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hE')
    have hptop : p ≠ ∞ := crrs_toOuterMeasure_ne_top _ _
    have hc0 : (Fintype.card ι : ℝ≥0∞)⁻¹ * p ≠ 0 := mul_ne_zero hninv0 hp0
    have hctop : (Fintype.card ι : ℝ≥0∞)⁻¹ * p ≠ ∞ := ENNReal.mul_ne_top hninvtop hptop
    have hrew : (Fintype.card ι : ℝ≥0∞)⁻¹ * (((Fintype.card ι - J.card : ℕ) : ℝ≥0∞) * p) =
        ((Fintype.card ι - J.card : ℕ) : ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞)⁻¹ * p) := by ring
    rw [hrew, ENNReal.mul_inv (Or.inl hm0) (Or.inl hmtop), mul_assoc,
      ENNReal.inv_mul_cancel hc0 hctop, mul_one]

end CanonicalRandomRepairScheme

end CRRSModel

/-! ### Part 2: Remark 1 (Construction II as a CRRS) -/

section RemarkOne

/-- Parity-check degree bound for Construction II with mask $R \in K[X]_{< t}$. -/
theorem secretSharingParityCheckPoly_validMask_mem_degreeLT {B K ι : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K] [Fintype ι]
    (W : Submodule B K) {k t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k)
    {ui : K} (hui : ui ≠ 0) (β : K) {R : K[X]} (hR : R ∈ Polynomial.degreeLT K t) :
    secretSharingParityCheckPoly W ui β R ∈ Polynomial.degreeLT K (Fintype.card ι - k) := by
  rw [secretSharingParityCheckPoly_def]
  by_cases hR0 : R = 0
  · rw [hR0, mul_zero]
    exact Submodule.zero_mem _
  · have hq0 : subspaceParityCheckPoly W ui β ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval β) h0
      rw [subspaceParityCheckPoly_def, eval_subspacePolynomialQuot_self, eval_zero] at hev
      exact mul_ne_zero hui (subspacePolynomialLinearCoeff_ne_zero W) hev
    have hmul0 : subspaceParityCheckPoly W ui β * R ≠ 0 := mul_ne_zero hq0 hR0
    have hq_nat : (subspaceParityCheckPoly W ui β).natDegree =
        Fintype.card B ^ Module.finrank B W - 1 := by
      rw [subspaceParityCheckPoly_def]
      exact natDegree_subspacePolynomialQuot W hui β
    have hR_nat : R.natDegree < t :=
      (natDegree_lt_iff_degree_lt hR0).mpr (mem_degreeLT.mp hR)
    have hpow : 1 ≤ Fintype.card B ^ Module.finrank B W := Nat.one_le_pow _ _ Fintype.card_pos
    rw [mem_degreeLT, degree_eq_natDegree hmul0, natDegree_mul hq0 hR0, hq_nat, Nat.cast_lt]
    omega

/-- **Remark 1 (`full_version.tex:570-572`)**: Construction II (`secretSharingScheme`) is a
canonical random repair scheme with $P_i^{(j^*)}(X) = L_W(u_i(X - \alpha_{j^*}))$,
$Q^{(j^*)}(x) = (x - \alpha_{j^*})^{-1}$, and mask
$R \sim \mathrm{Unif}(\mathrm{ValidMaskPoly})$. -/
@[expose]
noncomputable def secretSharingCRRS {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    (k : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k) :
    CanonicalRandomRepairScheme B K ι ιB hα k where
  polyP jStar i := W.subspacePolynomial.comp (C (u i) * (X - C (α jStar)))
  queryQ jStar x := (x - α jStar)⁻¹
  Rand jStar := ValidMaskPoly K t (α jStar)
  randPMF jStar := @uniformPMF (ValidMaskPoly K t (α jStar)) inferInstance
    (nonempty_validMaskPoly ht (α jStar))
  maskPoly _ R := R.1.1
  parityPoly jStar R i := secretSharingParityCheckPoly W (u i) (α jStar) R.1.1
  parityPoly_mem_degreeLT jStar R i :=
    secretSharingParityCheckPoly_validMask_mem_degreeLT W ht hk (u.ne_zero i) (α jStar) R.1.2
  parityPoly_eval_ne jStar R i {_j} _hj := by
    rw [eval_secretSharingParityCheckPoly, subspaceParityCheckPoly_def,
      eval_subspacePolynomialQuot_of_ne W (u i) (hα.ne _hj), div_eq_mul_inv, eval_comp,
      eval_mul, eval_C, eval_sub, eval_X, eval_C]
  target_row_span_top jStar R _ := by
    let c : K :=
      subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) * R.1.1.eval (α jStar)
    have hc : c ≠ 0 := mul_ne_zero
      (mul_ne_zero (subspacePolynomialLinearCoeff_ne_zero W) (grsNodalUnit hα jStar).ne_zero) R.2
    rw [Submodule.eq_top_iff']
    intro x
    have hx : c⁻¹ * x = ∑ i : ιB, u.repr (c⁻¹ * x) i • u i := (u.sum_repr (c⁻¹ * x)).symm
    have hmul : x = ∑ i : ιB, u.repr (c⁻¹ * x) i •
        ((grsNodalUnit hα jStar : K) *
          (secretSharingParityCheckPoly W (u i) (α jStar) R.1.1).eval (α jStar)) := by
      calc x = c * (c⁻¹ * x) := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        _ = c * ∑ i : ιB, u.repr (c⁻¹ * x) i • u i := by
            congr 1
        _ = ∑ i : ιB, u.repr (c⁻¹ * x) i • (c * u i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Algebra.smul_def, Algebra.smul_def]
            ring
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            rw [eval_secretSharingParityCheckPoly, subspaceParityCheckPoly_def,
              eval_subspacePolynomialQuot_self]
            dsimp [c]
            ring
    rw [hmul]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Polynomial factor $P_i^{(j^*)}(X)$ of `secretSharingCRRS`. -/
@[simp]
theorem secretSharingCRRS_polyP {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    (k : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k)
    (jStar : ι) (i : ιB) :
    (secretSharingCRRS hα W u k ht hk).polyP jStar i =
      W.subspacePolynomial.comp (C (u i) * (X - C (α jStar))) := by rfl

/-- Query denominator $Q^{(j^*)}(x) = (x - \alpha_{j^*})^{-1}$ of `secretSharingCRRS`. -/
@[simp]
theorem secretSharingCRRS_queryQ {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    (k : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k)
    (jStar : ι) (x : K) :
    (secretSharingCRRS hα W u k ht hk).queryQ jStar x = (x - α jStar)⁻¹ := by rfl

/-- Mask polynomial projection of `secretSharingCRRS`. -/
@[simp]
theorem secretSharingCRRS_maskPoly {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    (k : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k)
    (jStar : ι) (R : ValidMaskPoly K t (α jStar)) :
    (secretSharingCRRS hα W u k ht hk).maskPoly jStar R = R.1.1 := by rfl

/-- Parity-check polynomial of `secretSharingCRRS`. -/
@[simp]
theorem secretSharingCRRS_parityPoly {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    (k : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k)
    (jStar : ι) (R : ValidMaskPoly K t (α jStar)) (i : ιB) :
    (secretSharingCRRS hα W u k ht hk).parityPoly jStar R i =
      secretSharingParityCheckPoly W (u i) (α jStar) R.1.1 := by rfl

/-- `secretSharingCRRS` achieves scalar-query $t$-privacy (`IsTPrivate t`), matching
Construction II's scalar query $\kappa_j = R(\alpha_j) / (\alpha_j - \alpha_{j^*})$. -/
theorem secretSharingCRRS_isTPrivate {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    (k : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k) :
    (secretSharingCRRS hα W u k ht hk).IsTPrivate t := by
  classical
  have hdim_le : Module.finrank B W ≤ Module.finrank B K := Submodule.finrank_le W
  by_cases hm : Module.finrank B W < Module.finrank B K
  · have hpos : 0 < Module.finrank B K - Module.finrank B W := Nat.sub_pos_of_lt hm
    let h₀ : Fin (Module.finrank B K - Module.finrank B W) := ⟨0, hpos⟩
    let χ : Module.Basis (Fin (Module.finrank B K - Module.finrank B W)) B
        (subspacePolynomialRange W) :=
      Module.finBasisOfFinrankEq B (subspacePolynomialRange W) (finrank_subspacePolynomialRange W)
    let S₀ := secretSharingScheme hα W u χ k ht
    have hpriv₀ : S₀.IsTPrivate t :=
      (theorem_secret_sharing_private_repair hα W rfl u χ ht hk).2.1
    rw [PrivateRepairScheme.isTPrivate_iff_marginal_eq] at hpriv₀
    rw [CanonicalRandomRepairScheme.isTPrivate_iff_marginal_eq]
    intro J hJ qObs j₁ j₂ hj₁ hj₂
    let qVec : J → Fin (Module.finrank B K - Module.finrank B W) → K :=
      fun v h ↦ qObs v * ((χ h : K) * (grsNodalUnit hα v.1 : K))
    have hbridge : ∀ (j : ι) (hj : j ∉ J),
        (secretSharingCRRS hα W u k ht hk).marginalCoalitionEvent j hj qObs =
          S₀.marginalCoalitionEvent j hj qVec := by
      intro j hj
      refine Set.ext fun R ↦ ?_
      let R₀ : S₀.Rand j := R
      rw [CanonicalRandomRepairScheme.mem_marginalCoalitionEvent]
      change _ ↔ R₀ ∈ S₀.marginalCoalitionEvent j hj qVec
      rw [PrivateRepairScheme.mem_marginalCoalitionEvent]
      constructor
      · intro hR v
        ext h
        have hv := hR v
        dsimp [secretSharingCRRS, CanonicalRandomRepairScheme.scalarQuery] at hv
        have hq : R.1.1.eval (α v.1) / (α v.1 - α j) = qObs v := by
          rw [div_eq_mul_inv, mul_comm]
          exact hv
        change secretSharingQuery hα W χ j R.1.1 ⟨v.1, _⟩ h =
          qObs v * ((χ h : K) * (grsNodalUnit hα v.1 : K))
        rw [secretSharingQuery_apply, hq, mul_assoc]
      · intro hR v
        have hv0 := congrFun (hR v) h₀
        change secretSharingQuery hα W χ j R.1.1 ⟨v.1, _⟩ h₀ =
          qObs v * ((χ h₀ : K) * (grsNodalUnit hα v.1 : K)) at hv0
        rw [secretSharingQuery_apply, mul_assoc] at hv0
        have hfac : (χ h₀ : K) * (grsNodalUnit hα v.1 : K) ≠ 0 :=
          mul_ne_zero (Subtype.coe_ne_coe.mpr (χ.ne_zero h₀)) (grsNodalUnit hα v.1).ne_zero
        have hdiv : R.1.1.eval (α v.1) / (α v.1 - α j) = qObs v :=
          mul_right_cancel₀ hfac hv0
        dsimp [secretSharingCRRS, CanonicalRandomRepairScheme.scalarQuery]
        rw [mul_comm, ← div_eq_mul_inv]
        exact hdiv
    rw [hbridge j₁ hj₁, hbridge j₂ hj₂]
    exact hpriv₀ J hJ qVec j₁ j₂ hj₁ hj₂
  · have hdim_eq : Module.finrank B W = Module.finrank B K := by omega
    have hpow_eq : Fintype.card B ^ Module.finrank B W = Fintype.card K := by
      rw [hdim_eq, ← Module.card_eq_pow_finrank (K := B) (V := K)]
    have hcard_le : Fintype.card ι ≤ Fintype.card K := Fintype.card_le_of_injective α hα
    have ht1 : t = 1 := by omega
    subst ht1
    rw [CanonicalRandomRepairScheme.isTPrivate_iff_marginal_eq]
    intro J hJ qObs j₁ j₂ hj₁ hj₂
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hJ with hJ0 | hJ1
    · rw [Finset.card_eq_zero] at hJ0
      subst hJ0
      have hU : ∀ (j : ι) (hj : j ∉ (∅ : Finset ι)),
          (secretSharingCRRS hα W u k ht hk).marginalCoalitionEvent j hj qObs = Set.univ := by
        intro j hj
        ext R
        simp only [CanonicalRandomRepairScheme.mem_marginalCoalitionEvent, Set.mem_univ, iff_true]
        intro v
        exact (Finset.notMem_empty v.1 v.2).elim
      rw [hU j₁ hj₁, hU j₂ hj₂]
      simp only [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hJ1
      let S := secretSharingCRRS hα W u k ht hk
      have hcard_eq : Fintype.card (ValidMaskPoly K 1 (α j₁)) =
          Fintype.card (ValidMaskPoly K 1 (α j₂)) := by
        rw [card_validMaskPoly ht, card_validMaskPoly ht]
      have hfilt_card : ∀ (j : ι) (hj : j ∉ ({v₀} : Finset ι)),
          (@Finset.filter (S.Rand j) (· ∈ S.marginalCoalitionEvent j hj qObs)
              (Classical.decPred _) (@Finset.univ _ (instFintypeValidMaskPoly 1 (α j)))).card =
            if qObs ⟨v₀, Finset.mem_singleton_self v₀⟩ = 0 then 0 else 1 := by
        intro j hj
        have hdiff : α v₀ - α j ≠ 0 :=
          sub_ne_zero.mpr (hα.ne fun h ↦ hj (h ▸ Finset.mem_singleton_self v₀))
        let q0 : K := qObs ⟨v₀, Finset.mem_singleton_self v₀⟩
        have hdeg_C : ∀ (R : ValidMaskPoly K 1 (α j)),
            R.1.1 = C (R.1.1.coeff 0) := fun R ↦ by
          refine eq_C_of_degree_le_zero ?_
          by_cases h0 : R.1.1 = 0
          · simp [h0]
          · have hn : R.1.1.natDegree < 1 :=
              (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp R.1.2)
            have hnat0 : R.1.1.natDegree = 0 := by omega
            rw [degree_eq_natDegree h0, hnat0]
            rfl
        by_cases hq0 : q0 = 0
        · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hq0 hne, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro R _ hR
          rw [CanonicalRandomRepairScheme.mem_marginalCoalitionEvent] at hR
          have hv := hR ⟨v₀, Finset.mem_singleton_self v₀⟩
          dsimp [S, secretSharingCRRS, CanonicalRandomRepairScheme.scalarQuery] at hv
          change (α v₀ - α j)⁻¹ * (R : ValidMaskPoly K 1 (α j)).1.1.eval (α v₀) = q0 at hv
          rw [hq0, mul_eq_zero] at hv
          have hev0 : (R : ValidMaskPoly K 1 (α j)).1.1.eval (α v₀) = 0 :=
            hv.resolve_left (inv_ne_zero hdiff)
          have hC := hdeg_C R
          rw [hC, eval_C] at hev0
          apply (R : ValidMaskPoly K 1 (α j)).2
          rw [hC, eval_C]
          exact hev0
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0]
          let cVal : K := q0 * (α v₀ - α j)
          have hcVal : cVal ≠ 0 := mul_ne_zero hq0 hdiff
          have hcDeg : C cVal ∈ Polynomial.degreeLT K 1 := by
            rw [mem_degreeLT]
            exact degree_C_le.trans_lt (by norm_num)
          let Rtarget : S.Rand j := (⟨⟨C cVal, hcDeg⟩, by simpa using hcVal⟩ :
            ValidMaskPoly K 1 (α j))
          refine Finset.card_eq_one.mpr
            ⟨Rtarget, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
          · rw [Finset.mem_filter]
            refine ⟨@Finset.mem_univ (ValidMaskPoly K 1 (α j))
              (instFintypeValidMaskPoly 1 (α j)) Rtarget, ?_⟩
            rw [CanonicalRandomRepairScheme.mem_marginalCoalitionEvent]
            rintro ⟨v, hv⟩
            have hv_eq : v = v₀ := Finset.mem_singleton.mp hv
            subst hv_eq
            dsimp [S, secretSharingCRRS, CanonicalRandomRepairScheme.scalarQuery, Rtarget, cVal]
            rw [eval_C, mul_comm, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
          · intro R hR
            rw [Finset.mem_filter, CanonicalRandomRepairScheme.mem_marginalCoalitionEvent] at hR
            have hv := hR.2 ⟨v₀, Finset.mem_singleton_self v₀⟩
            dsimp [S, secretSharingCRRS, CanonicalRandomRepairScheme.scalarQuery] at hv
            have hev : (R : ValidMaskPoly K 1 (α j)).1.1.eval (α v₀) = cVal := by
              dsimp [cVal, q0]
              have hv' : (α v₀ - α j)⁻¹ * (R : ValidMaskPoly K 1 (α j)).1.1.eval (α v₀) =
                  qObs ⟨v₀, Finset.mem_singleton_self v₀⟩ := hv
              rw [← hv', mul_comm ((α v₀ - α j)⁻¹) _, mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
            have hC := hdeg_C R
            rw [hC, eval_C] at hev
            exact Subtype.ext (Subtype.ext (by rw [hC, hev]))
      have hmeas : ∀ (j : ι) (hj : j ∉ ({v₀} : Finset ι)),
          (S.randPMF j).toOuterMeasure (S.marginalCoalitionEvent j hj qObs) =
            ((@Finset.filter (S.Rand j) (· ∈ S.marginalCoalitionEvent j hj qObs)
                (Classical.decPred _) (@Finset.univ _ (instFintypeValidMaskPoly 1 (α j)))).card :
              ℝ≥0∞) * (Fintype.card (ValidMaskPoly K 1 (α j)) : ℝ≥0∞)⁻¹ := by
        intro j hj
        change (@uniformPMF (ValidMaskPoly K 1 (α j)) inferInstance
            (nonempty_validMaskPoly ht (α j))).toOuterMeasure
            (S.marginalCoalitionEvent j hj qObs) = _
        exact @toOuterMeasure_uniformPMF_apply (ValidMaskPoly K 1 (α j)) inferInstance
          (nonempty_validMaskPoly ht (α j)) (S.marginalCoalitionEvent j hj qObs)
          (Classical.decPred _)
      rw [show (secretSharingCRRS hα W u k ht hk) = S from rfl]
      rw [hmeas j₁ hj₁, hmeas j₂ hj₂, hfilt_card j₁ hj₁, hfilt_card j₂ hj₂, hcard_eq]

end RemarkOne

end Papers.arxiv_2405_06583
