module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v2), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2412_19503.DurfeeDecomposition
public import Papers.arxiv_2412_19503.MexQSeries

/-!
# Theorem 1, Corollary 2, and Section 8 Even-`sqrank` Parity Identity

Formalization of Sections 2, 7, and 8 of Taichiro Takagi, *A polynomial bosonic form of
statistical configuration sums and the odd/even minimal excludant in integer partitions*
(`arXiv:2412.19503v2`, `takagi2024_2_revised_eps.tex`), establishing:
1. Partition counts `countSqrank` (`\mathrm{ps}^{(r)}(n)`) and `countRerank`
   (`\mathrm{pr}^{(r)}(n)`), and Section 7 slices `\mathscr{S}^{[n; r]}` (`sqrankSlice`) and
   `\mathscr{R}^{[n; r]}` (`rerankSlice`),
2. Generating-series factorization (`\eqref{eq:2024dec6_3}`, `\eqref{eq:2024dec6_4}`) and
   summation (`hasSum_countSqrank`, `hasSum_countRerank`),
3. **Theorem 1**: `countSqrank_eq_countMexOdd` and
   `countRerank_eq_countMexEven`,
4. **Corollary 2**: `card_even_rerank_eq_countMexEvenModFour`, and
5. **Section 8 remark**: `card_even_sqrank_eq_countMexOddModFour`,
   `countMexOddModFour_eq_card_even_parts`, and `card_even_sqrank_eq_card_even_parts`
   ($p_{2, 1}(n) = p_e(n)$).

## Main declarations

- `Papers.arxiv_2412_19503.countRankStat`, `Papers.arxiv_2412_19503.countSqrank`,
  `Papers.arxiv_2412_19503.countRerank`, `Papers.arxiv_2412_19503.rankSlice`,
  `Papers.arxiv_2412_19503.sqrankSlice`, `Papers.arxiv_2412_19503.rerankSlice`:
  generalized rank counts and `(n, r)` Durfee-rectangle slices.
- `Papers.arxiv_2412_19503.rankSliceCardEquiv`,
  `Papers.arxiv_2412_19503.rankSliceSeries_eq`,
  `Papers.arxiv_2412_19503.sqrankSliceSeries_eq`,
  `Papers.arxiv_2412_19503.rerankSliceSeries_eq`,
  `Papers.arxiv_2412_19503.hasSum_countSqrank`,
  `Papers.arxiv_2412_19503.hasSum_countRerank`: Section 7 energy-preserving bijection and
  generating power series.
- `Papers.arxiv_2412_19503.countSqrank_eq_countMexOdd`,
  `Papers.arxiv_2412_19503.countRerank_eq_countMexEven`: **Theorem 1**.
- `Papers.arxiv_2412_19503.card_even_rerank_eq_countMexEvenModFour`: **Corollary 2**.
- `Papers.arxiv_2412_19503.card_even_sqrank_eq_countMexOddModFour`,
  `Papers.arxiv_2412_19503.countMexOddModFour_eq_card_even_parts`,
  `Papers.arxiv_2412_19503.card_even_sqrank_eq_card_even_parts`: Section 8 remark
  establishing $p_{2, 1}(n) = p_e(n)$.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v2`):
  - Section 2:
    `countSqrank_eq_countMexOdd`, `countRerank_eq_countMexEven`,
    `card_even_rerank_eq_countMexEvenModFour`.
  - Section 7 (`\label{sec7}`, `\eqref{eq:2024dec6_3}`, `\eqref{eq:2024dec6_4}`,
    lines 1541–1588): `countSqrank`, `countRerank`, `sqrankSlice`, `rerankSlice`,
    `rankSliceCardEquiv`, `sqrankSliceSeries_eq`, `rerankSliceSeries_eq`, `hasSum_countSqrank`,
    `hasSum_countRerank`.
  - Section 8 (`\label{sec8}`, lines 1601–1608):
    `card_even_sqrank_eq_countMexOddModFour`, `countMexOddModFour_eq_card_even_parts`,
    `card_even_sqrank_eq_card_even_parts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open YoungDiagram QAnalogue PowerSeries
open scoped BigOperators Finset Polynomial PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Counts `countSqrank`, `countRerank`, and Section 7 Slices -/

section RankCountsAndSlices

/-- Number of partitions of `n` having `rankStat a (ofPartition p) = r`. -/
noncomputable def countRankStat (a r n : ℕ) : ℕ :=
  #{p : n.Partition | rankStat a (ofPartition p) = r}

theorem countRankStat_def (a r n : ℕ) :
    countRankStat a r n = #{p : n.Partition | rankStat a (ofPartition p) = r} := by rfl

/-- Partition count $\mathrm{ps}^{(r)}(n) = \#\{\lambda \vdash n \mid \mathrm{sqrank}(\lambda)
= r\}$ (Section 7, line 1573). -/
noncomputable def countSqrank (r n : ℕ) : ℕ := countRankStat 0 r n

theorem countSqrank_def (r n : ℕ) :
    countSqrank r n = #{p : n.Partition | sqrank (ofPartition p) = r} := by
  rw [countSqrank, countRankStat_def]; simp_rw [sqrank_def]

/-- Partition count $\mathrm{pr}^{(r)}(n) = \#\{\lambda \vdash n \mid \mathrm{rerank}(\lambda)
= r\}$ (Section 7, line 1574). -/
noncomputable def countRerank (r n : ℕ) : ℕ := countRankStat 1 r n

theorem countRerank_def (r n : ℕ) :
    countRerank r n = #{p : n.Partition | rerank (ofPartition p) = r} := by
  rw [countRerank, countRankStat_def]; simp_rw [rerank_def]

theorem countRankStat_eq_zero_of_lt {a r n : ℕ} (h : n < r * (r + a)) :
    countRankStat a r n = 0 := by
  rw [countRankStat_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hle1 : r ≤ durfeeRectSide a (ofPartition p) :=
    hp ▸ rankStat_le_durfeeRectSide a (ofPartition p)
  have hle2 := durfeeRectSide_mul_add_le_card a (ofPartition p)
  rw [card_ofPartition] at hle2
  have hmul : r * (r + a) ≤
      durfeeRectSide a (ofPartition p) * (durfeeRectSide a (ofPartition p) + a) :=
    Nat.mul_le_mul hle1 (Nat.add_le_add_right hle1 a)
  omega

/-- Partition slice $\{\mu \mid f^{(a)}(\mu) = r \land n_a(\mu) = n\}$. -/
abbrev rankSlice (a n r : ℕ) : Type :=
  {μ : YoungDiagram // rankStat a μ = r ∧ durfeeRectSide a μ = n}

/-- Section 7 slice $\mathscr{S}^{[n; r]} = \{\lambda \mid \mathrm{sqrank}(\lambda) = r \land
n_0(\lambda) = n\}$ (line 1543). -/
abbrev sqrankSlice (n r : ℕ) : Type := rankSlice 0 n r

/-- Section 7 slice $\mathscr{R}^{[n; r]} = \{\lambda \mid \mathrm{rerank}(\lambda) = r \land
n_1(\lambda) = n\}$ (line 1545). -/
abbrev rerankSlice (n r : ℕ) : Type := rankSlice 1 n r

/-- Finiteness of the energy-`M` slice of `rankSlice a n r`. -/
noncomputable scoped instance instFintypeRankSliceCardEq (a n r M : ℕ) :
    Fintype {μ : rankSlice a n r // μ.1.card = M} := by
  classical
  exact Fintype.ofEquiv
    {μ : {μ : YoungDiagram // μ.card = M} // rankStat a μ.1 = r ∧ durfeeRectSide a μ.1 = n}
    { toFun := fun μ ↦ ⟨⟨μ.1.1, μ.2⟩, μ.1.2⟩
      invFun := fun μ ↦ ⟨⟨μ.1.1, μ.2⟩, μ.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Energy-`M` equivalence realizing Corollary 13's map $\Phi^{(a)}$ on the generalized Durfee
rectangle decomposition (`\eqref{eq:2024dec6_3}`, `\eqref{eq:2024dec6_4}`). -/
def rankSliceCardEquiv (a n r M : ℕ) :
    {μ : rankSlice a n r // μ.1.card = M} ≃
      {q : BoundedPartsEps n (n + a) r × PartsLe (2 * n + a) //
        n * (n + a) + q.1.1.1.card + q.2.1.card = M} where
  toFun μ :=
    let p := durfeeRectDecompEquiv n a ⟨μ.1.1, μ.1.2.2⟩
    let phi := phiEquiv n a p
    have hsymm : ofDurfeeRectDecomp n a p.1 p.2 = μ.1.1 := by
      have hl := congrArg Subtype.val
        ((durfeeRectDecompEquiv n a).symm_apply_apply ⟨μ.1.1, μ.1.2.2⟩)
      dsimp only at hl
      rwa [durfeeRectDecompEquiv_symm_apply] at hl
    have hrk : frobeniusEps1 phi.1.1 n = r := by
      dsimp only [phi]
      rw [← Prod.eta p, phiEquiv_fst, ← rankStat_ofDurfeeRectDecomp n a p.1 p.2, hsymm]
      exact μ.1.2.1
    have hcard : n * (n + a) + phi.1.1.card + phi.2.1.card = M := by
      have hphi : p.1.1.card + p.2.1.card = phi.1.1.card + phi.2.1.card :=
        card_phiEquiv n a p.1 p.2
      have hdur := card_ofDurfeeRectDecomp n a p.1 p.2
      rw [hsymm, μ.2] at hdur
      omega
    ⟨(⟨phi.1, hrk⟩, phi.2), hcard⟩
  invFun q :=
    let p := (phiEquiv n a).symm (q.1.1.1, q.1.2)
    let μ := (durfeeRectDecompEquiv n a).symm p
    have hphi : phiEquiv n a p = (q.1.1.1, q.1.2) := (phiEquiv n a).apply_symm_apply _
    have hstrip : stripPsi₁ n a p.1 = q.1.1.1 := by
      have h := congrArg Prod.fst hphi
      rwa [← Prod.eta p, phiEquiv_fst] at h
    have hrk : rankStat a μ.1 = r := by
      dsimp only [μ]
      rw [durfeeRectDecompEquiv_symm_apply, rankStat_ofDurfeeRectDecomp, hstrip]
      exact q.1.1.2
    have hcard : μ.1.card = M := by
      have hdur := card_durfeeRectDecompEquiv_symm n a p
      have hphi_card := card_phiEquiv n a p.1 p.2
      rw [show phiEquiv n a (p.1, p.2) = phiEquiv n a p from rfl, hphi] at hphi_card
      dsimp only [μ] at hdur ⊢; dsimp only at hphi_card; have := q.2; omega
    ⟨⟨μ.1, hrk, μ.2⟩, hcard⟩
  left_inv μ := by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    rw [Prod.mk.eta, (phiEquiv n a).symm_apply_apply]
    exact congrArg Subtype.val ((durfeeRectDecompEquiv n a).symm_apply_apply ⟨μ.1.1, μ.1.2.2⟩)
  right_inv q := by
    have h1 : (durfeeRectDecompEquiv n a)
        ⟨((durfeeRectDecompEquiv n a).symm ((phiEquiv n a).symm (q.1.1.1, q.1.2))).1,
          ((durfeeRectDecompEquiv n a).symm ((phiEquiv n a).symm (q.1.1.1, q.1.2))).2⟩ =
        (phiEquiv n a).symm (q.1.1.1, q.1.2) := by
      rw [Subtype.coe_eta]; exact (durfeeRectDecompEquiv n a).apply_symm_apply _
    have h2 : phiEquiv n a ((phiEquiv n a).symm (q.1.1.1, q.1.2)) = (q.1.1.1, q.1.2) :=
      (phiEquiv n a).apply_symm_apply _
    apply Subtype.ext; ext1
    · apply Subtype.ext; dsimp only; rw [h1]; exact congrArg Prod.fst h2
    · dsimp only; rw [h1]; exact congrArg Prod.snd h2

/-- Finiteness of the energy-`M` slice of `BoundedPartsEps n l r`. -/
noncomputable scoped instance instFintypeBoundedPartsEpsCardEq (n l r M : ℕ) :
    Fintype {π : BoundedPartsEps n l r // π.1.1.card = M} := by
  classical
  exact Fintype.ofEquiv {π : BoundedParts n l // frobeniusEps1 π.1 n = r ∧ π.1.card = M}
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma constantCoeff_qPochhammer_X' {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.constantCoeff (QAnalogue.qPochhammer (X : R⟦X⟧) X k) = 1 := by
  rw [QAnalogue.qPochhammer_self_eq_prod_range, map_prod]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

private theorem partsLeSeries_eq_invOfUnit (R : Type*) [CommRing R] (l : ℕ) :
    PowerSeries.mk (fun M ↦ (Fintype.card {μ : PartsLe l // μ.1.card = M} : R)) =
      invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X l) 1 := by
  have hcard : ∀ M, Fintype.card {μ : PartsLe l // μ.1.card = M} =
      Fintype.card {ν : AtMostParts l // ν.1.card = M} := fun M ↦
    Fintype.card_congr (atMostPartsCardEquivPartsLe l M).symm
  simp_rw [hcard]
  have hmul := atMostPartsSeries_mul_qPochhammer R l
  set P := QAnalogue.qPochhammer (X : R⟦X⟧) X l
  have hinv := PowerSeries.mul_invOfUnit P 1 (by simpa using constantCoeff_qPochhammer_X' l)
  calc PowerSeries.mk (fun M ↦ (Fintype.card {ν : AtMostParts l // ν.1.card = M} : R))
      = PowerSeries.mk (fun M ↦ (Fintype.card {ν : AtMostParts l // ν.1.card = M} : R)) *
          (P * invOfUnit P 1) := by rw [hinv, mul_one]
    _ = invOfUnit P 1 := by rw [← mul_assoc, hmul, one_mul]

private lemma card_rankSlice_eq_antidiagonal (a n r M : ℕ) :
    Fintype.card {μ : rankSlice a n r // μ.1.card = M} =
      if n * (n + a) ≤ M then
        ∑ ab ∈ Finset.antidiagonal (M - n * (n + a)),
          Fintype.card {π : BoundedPartsEps n (n + a) r // π.1.1.card = ab.1} *
            Fintype.card {μ : PartsLe (2 * n + a) // μ.1.card = ab.2}
      else 0 := by
  classical
  split_ifs with hle
  · let e1 : {q : BoundedPartsEps n (n + a) r × PartsLe (2 * n + a) //
          n * (n + a) + q.1.1.1.card + q.2.1.card = M} ≃
        {q : BoundedPartsEps n (n + a) r × PartsLe (2 * n + a) //
          q.1.1.1.card + q.2.1.card = M - n * (n + a)} :=
      { toFun := fun q ↦ ⟨q.1, by have := q.2; omega⟩
        invFun := fun q ↦ ⟨q.1, by have := q.2; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e2 := (rankSliceCardEquiv a n r M).trans
      (e1.trans (prodAntidiagSliceEquiv
        (fun π : BoundedPartsEps n (n + a) r ↦ π.1.1.card)
        (fun μ : PartsLe (2 * n + a) ↦ μ.1.card) (M - n * (n + a))))
    rw [Fintype.card_congr e2, Fintype.card_sigma]
    simp_rw [Fintype.card_prod]
    exact Finset.sum_coe_sort (Finset.antidiagonal (M - n * (n + a))) fun ab ↦
      Fintype.card {π : BoundedPartsEps n (n + a) r // π.1.1.card = ab.1} *
        Fintype.card {μ : PartsLe (2 * n + a) // μ.1.card = ab.2}
  · exact Fintype.card_eq_zero_iff.mpr
      ⟨fun μ ↦ hle (by have := (rankSliceCardEquiv a n r M μ).2; omega)⟩

/-- Generating series of `rankSlice a n r` in `R⟦X⟧` (`\eqref{eq:2024dec6_3}` and
`\eqref{eq:2024dec6_4}`). -/
theorem rankSliceSeries_eq (R : Type*) [CommRing R] (a n r : ℕ) :
    PowerSeries.mk (fun M ↦ (Fintype.card {μ : rankSlice a n r // μ.1.card = M} : R)) =
      (X : R⟦X⟧) ^ (n * (n + a)) *
        algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n a r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + a)) 1 := by
  have h1 : algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n a r) =
      PowerSeries.mk fun K ↦
        (Fintype.card {π : BoundedPartsEps n (n + a) r // π.1.1.card = K} : R) := by
    ext K
    rw [coeff_mk, algebraMap_apply', coeff_map, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.coeff_coe, coeff_bosonicZ_eq_card_boundedPartsEps (R := R) n a r K]
    congr 1; exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  rw [h1, ← partsLeSeries_eq_invOfUnit R (2 * n + a), mul_assoc]
  ext M; rw [coeff_mk, coeff_X_pow_mul', card_rankSlice_eq_antidiagonal]
  split_ifs with hle
  · rw [coeff_mul, Nat.cast_sum]
    exact Finset.sum_congr rfl fun ab _ ↦ by simp
  · simp

/-- Section 7 slice identity `\eqref{eq:2024dec6_3}` for $\mathscr{S}^{[n; r]}$. -/
theorem sqrankSliceSeries_eq (R : Type*) [CommRing R] (n r : ℕ) :
    PowerSeries.mk (fun M ↦ (Fintype.card {μ : sqrankSlice n r // μ.1.card = M} : R)) =
      (X : R⟦X⟧) ^ (n ^ 2) *
        algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n 0 r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1 := by
  simpa only [sq, add_zero] using rankSliceSeries_eq R 0 n r

/-- Section 7 slice identity `\eqref{eq:2024dec6_4}` for $\mathscr{R}^{[n; r]}$. -/
theorem rerankSliceSeries_eq (R : Type*) [CommRing R] (n r : ℕ) :
    PowerSeries.mk (fun M ↦ (Fintype.card {μ : rerankSlice n r // μ.1.card = M} : R)) =
      (X : R⟦X⟧) ^ (n ^ 2 + n) *
        algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n 1 r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1 := by
  simpa only [mul_add, sq, mul_one] using rankSliceSeries_eq R 1 n r

private theorem countRankStat_eq_sum_range (a r M : ℕ) :
    countRankStat a r M =
      ∑ n ∈ Finset.range (M + 1), Fintype.card {μ : rankSlice a n r // μ.1.card = M} := by
  classical
  let ePart : {p : M.Partition // rankStat a (ofPartition p) = r} ≃
      Σ n : Finset.range (M + 1), {μ : rankSlice a n.1 r // μ.1.card = M} :=
    { toFun := fun p ↦
        let μ := ofPartition p.1
        have hcard : μ.card = M := card_ofPartition p.1
        have hlt : durfeeRectSide a μ < M + 1 := by
          have hle := durfeeRectSide_mul_add_le_card a μ; rw [hcard] at hle
          have : durfeeRectSide a μ ≤ durfeeRectSide a μ * (durfeeRectSide a μ + a) := by
            rcases Nat.eq_zero_or_pos (durfeeRectSide a μ) with hz | hpos
            · simp [hz]
            · exact Nat.le_mul_of_pos_right _ (by omega)
          omega
        ⟨⟨durfeeRectSide a μ, Finset.mem_range.mpr hlt⟩, ⟨⟨μ, p.2, rfl⟩, hcard⟩⟩
      invFun := fun q ↦
        ⟨equivPartition ⟨q.2.1.1, q.2.2⟩, by
          change rankStat a (ofPartition (q.2.1.1.toPartition q.2.2)) = r
          rw [ofPartition_toPartition]; exact q.2.1.2.1⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        change (ofPartition p.1).toPartition (card_ofPartition p.1) = p.1
        exact toPartition_ofPartition
      right_inv := fun q ↦ by
        rcases q with ⟨⟨n, hn⟩, ⟨⟨μ, hrk, hdur⟩, hcard⟩⟩
        have hof : ofPartition (equivPartition ⟨μ, hcard⟩) = μ := ofPartition_toPartition hcard
        have hns : durfeeRectSide a (ofPartition (equivPartition ⟨μ, hcard⟩)) = n := by
          rw [hof, hdur]
        refine Sigma.ext (Subtype.ext hns) ?_
        have hsub : ∀ (m : ℕ) (ν : YoungDiagram) (hν : ν = μ) (hrkν : rankStat a ν = r)
            (hmn : m = n) (hdurν : durfeeRectSide a ν = m) (hcardν : ν.card = M),
            HEq (⟨⟨ν, hrkν, hdurν⟩, hcardν⟩ : {μ : rankSlice a m r // μ.1.card = M})
                (⟨⟨μ, hrk, hdur⟩, hcard⟩ : {μ : rankSlice a n r // μ.1.card = M}) := by
          rintro _ _ rfl _ rfl _ _; exact HEq.rfl
        exact hsub _ _ hof (by rw [hof]; exact hrk) hns rfl (by rw [hof, hcard]) }
  have hL : countRankStat a r M =
      Fintype.card {p : M.Partition // rankStat a (ofPartition p) = r} := by
    rw [countRankStat_def, Fintype.card_subtype]
  rw [hL, Fintype.card_congr ePart, Fintype.card_sigma]
  exact Finset.sum_coe_sort (Finset.range (M + 1)) fun n ↦
    Fintype.card {μ : rankSlice a n r // μ.1.card = M}

/-- Generating series expansion for `countRankStat a r` in `R⟦X⟧`. -/
theorem hasSum_countRankStat (R : Type*) [CommRing R] [TopologicalSpace R] (a r : ℕ) :
    HasSum
      (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n * (n + a)) *
        algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n a r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + a)) 1)
      (PowerSeries.mk fun M ↦ (countRankStat a r M : R)) := by
  have hle : ∀ d n, d + 1 ≤ n → d + 1 ≤ n * (n + a) := fun d n hn ↦ by
    have : 1 ≤ n + a := by omega
    exact hn.trans (Nat.le_mul_of_pos_right n this)
  refine hasSum_of_X_pow_dvd_sum_sub (· + 1) (fun d n hn ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (hle d n hn)) _) _) fun d ↦ ?_
  simp_rw [← rankSliceSeries_eq R a]
  rw [map_sum]; simp_rw [coeff_mk]; rw [countRankStat_eq_sum_range, Nat.cast_sum]

/-- Generating series expansion for $\mathrm{ps}^{(r)}(n)$ in `R⟦X⟧` (Section 7, line 1579). -/
theorem hasSum_countSqrank (R : Type*) [CommRing R] [TopologicalSpace R] (r : ℕ) :
    HasSum
      (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n ^ 2) *
        algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n 0 r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1)
      (PowerSeries.mk fun M ↦ (countSqrank r M : R)) := by
  simpa only [sq, add_zero, countSqrank] using hasSum_countRankStat R 0 r

/-- Generating series expansion for $\mathrm{pr}^{(r)}(n)$ in `R⟦X⟧` (Section 7, line 1581). -/
theorem hasSum_countRerank (R : Type*) [CommRing R] [TopologicalSpace R] (r : ℕ) :
    HasSum
      (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n ^ 2 + n) *
        algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n 1 r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1)
      (PowerSeries.mk fun M ↦ (countRerank r M : R)) := by
  simpa only [mul_add, sq, mul_one, countRerank] using hasSum_countRankStat R 1 r

end RankCountsAndSlices

/-! ### 2. Theorem 1 and Corollary 2 -/

section MainTheoremAndCorollary

/-- **Theorem 1, part 1**: for every `r, n ∈ ℕ`, the number of partitions of
`n` with `sqrank(λ) = r` equals $p^{(r)}_{2, 1}(n)$, the number of partitions of `n` with
$\mathrm{mex}_{2, 1}(\lambda) = 2r + 1$. -/
theorem countSqrank_eq_countMexOdd (r n : ℕ) : countSqrank r n = countMexOdd r n := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have heq := (hasSum_countSqrank ℤ r).unique (hasSum_countMexOdd (R := ℤ) r)
  have hcoeff := congrArg (PowerSeries.coeff n) heq
  simp only [coeff_mk] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- **Theorem 1, part 2**: for every `r, n ∈ ℕ`, the number of partitions of
`n` with `rerank(λ) = r` equals $p^{(r)}_{2, 2}(n)$, the number of partitions of `n` with
$\mathrm{mex}_{2, 2}(\lambda) = 2r + 2$. -/
theorem countRerank_eq_countMexEven (r n : ℕ) : countRerank r n = countMexEven r n := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have heq := (hasSum_countRerank ℤ r).unique (hasSum_countMexEven (R := ℤ) r)
  have hcoeff := congrArg (PowerSeries.coeff n) heq
  simp only [coeff_mk] at hcoeff
  exact Int.ofNat.inj hcoeff

private lemma card_even_rankStat_eq_sum_range (a n : ℕ) :
    #{p : n.Partition | Even (rankStat a (ofPartition p))} =
      ∑ m ∈ Finset.range (n + 1), countRankStat a (2 * m) n := by
  have hbi : ({p : n.Partition | Even (rankStat a (ofPartition p))} : Finset n.Partition) =
      (Finset.range (n + 1)).biUnion fun m ↦
        ({p : n.Partition | rankStat a (ofPartition p) = 2 * m} : Finset n.Partition) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_, by omega⟩, fun ⟨m, _, hm⟩ ↦ ⟨m, by omega⟩⟩
    have hle1 : rankStat a (ofPartition p) ≤ durfeeRectSide a (ofPartition p) :=
      rankStat_le_durfeeRectSide a (ofPartition p)
    have hle2 := durfeeRectSide_mul_add_le_card a (ofPartition p)
    rw [card_ofPartition] at hle2
    have hm_le : 2 * m ≤ n := by
      rcases Nat.eq_zero_or_pos (durfeeRectSide a (ofPartition p)) with hz | hpos
      · omega
      · exact (by omega : 2 * m ≤ rankStat a (ofPartition p)).trans
          (hle1.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hle2))
    omega
  rw [hbi, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · intro m₁ _ m₂ _ hne; exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂; omega

/-- **Corollary 2**: the number of partitions of `n` with even `rerank` equals
$p_{2, 2}(n)$ (answering Andrews–Newman Question II). -/
theorem card_even_rerank_eq_countMexEvenModFour (n : ℕ) :
    #{p : n.Partition | Even (rerank (ofPartition p))} = countMexEvenModFour n := by
  rw [countMexEvenModFour_eq_sum_range]
  simp_rw [rerank_def]
  rw [card_even_rankStat_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ countRerank_eq_countMexEven (2 * m) n

end MainTheoremAndCorollary

/-! ### 3. Section 8 Remark: Even `sqrank`, $p_{2, 1}(n)$, and $p_e(n)$ -/

section Section8EvenParts

/-- First statement of Section 8 (`\label{sec8}`, line 1603): the number of partitions of `n`
with even `sqrank` equals $p_{2, 1}(n)$. -/
theorem card_even_sqrank_eq_countMexOddModFour (n : ℕ) :
    #{p : n.Partition | Even (sqrank (ofPartition p))} = countMexOddModFour n := by
  rw [countMexOddModFour_eq_sum_range]
  simp_rw [sqrank_def]
  rw [card_even_rankStat_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ countSqrank_eq_countMexOdd (2 * m) n

private lemma coeff_two_mul_countMexOddModFour_mul_pentagonal (n : ℕ) :
    PowerSeries.coeff n (2 * (PowerSeries.mk fun k ↦ (countMexOddModFour k : ℤ)) *
        pentagonalSeries ℤ) =
      PowerSeries.coeff n (1 + rescale (-1) (ramanujanPhi ℤ)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hsum_even :
      HasSum (fun m : ℕ ↦ PowerSeries.mk fun k ↦ (countMexOdd (2 * m) k : ℤ))
        (PowerSeries.mk fun k ↦ (countMexOddModFour k : ℤ)) := by
    refine hasSum_of_X_pow_dvd_sum_sub (· + 1) (fun d m hm ↦ ?_) fun d ↦ ?_
    · rw [X_pow_dvd_iff]; intro k hk; rw [coeff_mk]
      have hk0 : countMexOdd (2 * m) k = 0 := countMexOdd_eq_zero_of_lt (by nlinarith)
      simp [hk0]
    · rw [map_sum]; simp_rw [coeff_mk]; rw [countMexOddModFour_eq_sum_range, Nat.cast_sum]
  have hterm : ∀ m : ℕ,
      (PowerSeries.mk fun k ↦ (countMexOdd (2 * m) k : ℤ)) * pentagonalSeries ℤ =
        (X : ℤ⟦X⟧) ^ ((2 * m) ^ 2) - (X : ℤ⟦X⟧) ^ ((2 * m + 1) ^ 2) := fun m ↦ by
    rw [mk_countMexOdd_eq_sub_mul_invOfUnit, WithPiTopology.tprod_one_sub_X_pow ℤ, mul_assoc,
      invOfUnit_mul _ 1 (by simp [constantCoeff_pentagonalSeries]), mul_one]
  have hsum_prod :
      HasSum (fun m : ℕ ↦ (X : ℤ⟦X⟧) ^ ((2 * m) ^ 2) - (X : ℤ⟦X⟧) ^ ((2 * m + 1) ^ 2))
        ((PowerSeries.mk fun k ↦ (countMexOddModFour k : ℤ)) * pentagonalSeries ℤ) := by
    simpa only [hterm] using hsum_even.mul_right (pentagonalSeries ℤ)
  have hdvd : (X : ℤ⟦X⟧) ^ (n + 1) ∣
      (∑ m ∈ Finset.range (n + 1),
          ((X : ℤ⟦X⟧) ^ ((2 * m) ^ 2) - (X : ℤ⟦X⟧) ^ ((2 * m + 1) ^ 2))) -
        (PowerSeries.mk fun k ↦ (countMexOddModFour k : ℤ)) * pentagonalSeries ℤ :=
    X_pow_dvd_sum_sub_of_hasSum hsum_prod fun m hm ↦
      dvd_sub (pow_dvd_pow _ (by nlinarith)) (pow_dvd_pow _ (by nlinarith))
  have hcoeff1 :
      PowerSeries.coeff n
          ((PowerSeries.mk fun k ↦ (countMexOddModFour k : ℤ)) * pentagonalSeries ℤ) =
        ∑ m ∈ Finset.range (n + 1),
          ((if n = (2 * m) ^ 2 then (1 : ℤ) else 0) -
            (if n = (2 * m + 1) ^ 2 then (1 : ℤ) else 0)) := by
    rw [← coeff_eq_of_X_pow_dvd_sub hdvd, map_sum]
    simp only [map_sub, coeff_X_pow]
  rw [mul_assoc, two_mul, map_add, hcoeff1, ← two_mul, map_add, coeff_one, coeff_rescale,
    coeff_ramanujanPhi_eq_ite_isSquare]
  rcases eq_or_ne n 0 with rfl | hn0
  · have hzero : (∑ m ∈ Finset.range (0 + 1),
        ((if 0 = (2 * m) ^ 2 then (1 : ℤ) else 0) -
          (if 0 = (2 * m + 1) ^ 2 then (1 : ℤ) else 0))) = 1 := by decide
    rw [hzero]; simp
  · simp only [hn0, ↓reduceIte, zero_add]
    by_cases hsq : IsSquare n
    · obtain ⟨k, hk⟩ := hsq
      have hkeq : n = k ^ 2 := by rw [hk, sq]
      rw [ite_eq_left ⟨k, hk⟩, hkeq, show (-1 : ℤ) ^ k ^ 2 = if Even k then 1 else -1 by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [ite_eq_left ⟨j, rfl⟩,
            (show Even ((j + j) ^ 2) from ⟨2 * j ^ 2, by ring⟩).neg_one_pow]
        · rw [ite_eq_right (fun ⟨m, hm⟩ ↦ by omega),
            (show Odd ((2 * j + 1) ^ 2) from ⟨2 * j ^ 2 + 2 * j, by ring⟩).neg_one_pow]]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hjpos : 1 ≤ j :=
          Nat.pos_of_ne_zero fun hj0 ↦ hn0 (by
            rw [hj0, add_zero, show (0 : ℕ) ^ 2 = 0 by decide] at hkeq; exact hkeq)
        have hjlt : j < n + 1 := by rw [hkeq]; nlinarith
        have hsum : (∑ m ∈ Finset.range ((j + j) ^ 2 + 1),
            ((if (j + j) ^ 2 = (2 * m) ^ 2 then (1 : ℤ) else 0) -
              (if (j + j) ^ 2 = (2 * m + 1) ^ 2 then (1 : ℤ) else 0))) = 1 := by
          rw [← hkeq, Finset.sum_eq_single j]
          · have h1 : n = (2 * j) ^ 2 := by rw [hkeq]; ring
            simp [h1]
          · intro m _ hmj
            have h1 : n ≠ (2 * m) ^ 2 := by
              rw [hkeq]; intro heq
              have := congrArg Nat.sqrt heq
              rw [show (j + j) ^ 2 = (j + j) * (j + j) by ring, Nat.sqrt_eq,
                show (2 * m) ^ 2 = (2 * m) * (2 * m) by ring, Nat.sqrt_eq] at this
              omega
            have h2 : n ≠ (2 * m + 1) ^ 2 := by
              rw [hkeq]; intro heq
              have := congrArg Nat.sqrt heq
              rw [show (j + j) ^ 2 = (j + j) * (j + j) by ring, Nat.sqrt_eq,
                show (2 * m + 1) ^ 2 = (2 * m + 1) * (2 * m + 1) by ring, Nat.sqrt_eq] at this
              omega
            simp [h1, h2]
          · intro hmem; exact absurd (Finset.mem_range.mpr hjlt) hmem
        rw [ite_eq_left ⟨j, rfl⟩, hsum]; norm_num
      · have hjlt : j < n + 1 := by rw [hkeq]; nlinarith
        have hsum : (∑ m ∈ Finset.range ((2 * j + 1) ^ 2 + 1),
            ((if (2 * j + 1) ^ 2 = (2 * m) ^ 2 then (1 : ℤ) else 0) -
              (if (2 * j + 1) ^ 2 = (2 * m + 1) ^ 2 then (1 : ℤ) else 0))) = -1 := by
          rw [← hkeq, Finset.sum_eq_single j]
          · have h2 : n = (2 * j + 1) ^ 2 := hkeq
            simp [h2]
          · intro m _ hmj
            have h1 : n ≠ (2 * m) ^ 2 := by
              rw [hkeq]; intro heq
              have := congrArg Nat.sqrt heq
              rw [show (2 * j + 1) ^ 2 = (2 * j + 1) * (2 * j + 1) by ring, Nat.sqrt_eq,
                show (2 * m) ^ 2 = (2 * m) * (2 * m) by ring, Nat.sqrt_eq] at this
              omega
            have h2 : n ≠ (2 * m + 1) ^ 2 := by
              rw [hkeq]; intro heq
              have := congrArg Nat.sqrt heq
              rw [show (2 * j + 1) ^ 2 = (2 * j + 1) * (2 * j + 1) by ring, Nat.sqrt_eq,
                show (2 * m + 1) ^ 2 = (2 * m + 1) * (2 * m + 1) by ring, Nat.sqrt_eq] at this
              omega
            simp [h1, h2]
          · intro hmem; exact absurd (Finset.mem_range.mpr hjlt) hmem
        rw [ite_eq_right (fun ⟨m, hm⟩ ↦ by omega), hsum]; norm_num
    · have hsum : (∑ m ∈ Finset.range (n + 1),
          ((if n = (2 * m) ^ 2 then (1 : ℤ) else 0) -
            (if n = (2 * m + 1) ^ 2 then (1 : ℤ) else 0))) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by
          have h1 : n ≠ (2 * m) ^ 2 := fun h ↦ hsq ⟨2 * m, by rw [h, sq]⟩
          have h2 : n ≠ (2 * m + 1) ^ 2 := fun h ↦ hsq ⟨2 * m + 1, by rw [h, sq]⟩
          simp [h1, h2]
      rw [ite_eq_right hsq, hsum]; ring

private lemma tprod_one_add_mul_genFun_alt {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] :
    (∏' i : ℕ, (1 + (X : R⟦X⟧) ^ (i + 1))) *
      Nat.Partition.genFun (fun _ k ↦ (-1 : R) ^ k) = 1 := by
  rw [Nat.Partition.genFun_eq_tprod]
  have hterm : ∀ i : ℕ, (1 + (X : R⟦X⟧) ^ (i + 1)) *
      (1 + ∑' j : ℕ, ((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = 1 := fun i ↦ by
    set w : R⟦X⟧ := -((X : R⟦X⟧) ^ (i + 1))
    have hw : constantCoeff w = 0 := by simp [w]
    have hpow : ∀ j : ℕ, w ^ (j + 1) = ((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) :=
      fun j ↦ by rw [show w = (-1 : R) • (X : R⟦X⟧) ^ (i + 1) by simp [w], smul_pow, ← pow_mul]
    have hs : Summable fun j : ℕ ↦ w ^ j := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hw
    have h0 : 1 + ∑' j : ℕ, ((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) =
        ∑' j : ℕ, w ^ j := by
      simp_rw [← hpow]; rw [← pow_zero w, ← hs.tsum_eq_zero_add]
    have hm := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hw
    rw [h0]; calc (1 + (X : R⟦X⟧) ^ (i + 1)) * (∑' j : ℕ, w ^ j)
        = (∑' j : ℕ, w ^ j) * (1 - w) := by simp [w, sub_neg_eq_add, mul_comm]
      _ = 1 := hm
  have hd1 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ (i + 1)) - 1 :=
    fun d ↦ ⟨d, fun i hi ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩
  have hd2 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣
      (1 + ∑' j : ℕ, ((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) - 1 := fun d ↦
    ⟨d, fun i hi ↦ by
      rw [add_sub_cancel_left, X_pow_dvd_iff]; intro k hk
      have hs := (Nat.Partition.summable_genFun_term (fun _ c ↦ (-1 : R) ^ c) i).hasSum.map
        (coeff k) (WithPiTopology.continuous_coeff R k)
      have h0 : (fun j : ℕ ↦ coeff k (((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)))) =
          fun _ ↦ 0 := funext fun j ↦ by
        have hne : k ≠ (i + 1) * (j + 1) := by nlinarith
        rw [map_smul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
      have hts := hs.tsum_eq
      change (∑' j : ℕ, coeff k (((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)))) =
        coeff k (∑' j : ℕ, ((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) at hts
      rw [← hts, h0, tsum_zero]⟩
  rw [tprod_mul_tprod hd1 hd2]; simp_rw [hterm, tprod_one]

/-- Section 8 remark (`\label{sec8}`, lines 1604–1607): $p_{2, 1}(n) = p_e(n)$, where $p_e(n)$
counts the partitions of `n` into an even number of parts. -/
theorem countMexOddModFour_eq_card_even_parts (n : ℕ) :
    countMexOddModFour n = #{p : n.Partition | Even p.parts.card} := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  set P := pentagonalSeries ℤ
  set PartS := Nat.Partition.partitionSeries ℤ
  set G_alt := Nat.Partition.genFun (fun _ k ↦ (-1 : ℤ) ^ k)
  set Q_plus := ∏' m : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m + 1))
  set Q_odd := ∏' m : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * m + 1))
  have h1 : 2 * (PowerSeries.mk fun k ↦ (countMexOddModFour k : ℤ)) * P =
      1 + rescale (-1) (ramanujanPhi ℤ) :=
    PowerSeries.ext coeff_two_mul_countMexOddModFour_mul_pentagonal
  have h2 : Q_plus * (1 + rescale (-1) (ramanujanPhi ℤ)) = Q_plus + P := by
    rw [rescale_neg_one_ramanujanPhi_eq_tprod]
    calc Q_plus * (1 + Q_odd ^ 2 * expand 2 (NeZero.ne 2) P)
        = Q_plus + (Q_plus * Q_odd) * (Q_odd * expand 2 (NeZero.ne 2) P) := by ring
      _ = Q_plus + P := by
          rw [tprod_one_add_succ_mul_tprod_one_sub_odd, tprod_one_sub_odd_mul_expand_two, one_mul]
  have hPP : P * PartS = 1 := Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ
  have hQG : Q_plus * G_alt = 1 := tprod_one_add_mul_genFun_alt
  have hseries : 2 * (PowerSeries.mk fun k ↦ (countMexOddModFour k : ℤ)) = PartS + G_alt := by
    calc 2 * (PowerSeries.mk fun k ↦ (countMexOddModFour k : ℤ))
        = (2 * (PowerSeries.mk fun k ↦ (countMexOddModFour k : ℤ)) * P) * PartS *
            (Q_plus * G_alt) := by rw [mul_assoc _ P PartS, hPP, mul_one, hQG, mul_one]
      _ = (Q_plus * (1 + rescale (-1) (ramanujanPhi ℤ))) * PartS * G_alt := by rw [h1]; ring
      _ = (Q_plus + P) * PartS * G_alt := by rw [h2]
      _ = (Q_plus * G_alt) * PartS + (P * PartS) * G_alt := by ring
      _ = PartS + G_alt := by rw [hQG, hPP, one_mul, one_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [two_mul, map_add, coeff_mk, ← two_mul, map_add, Nat.Partition.coeff_partitionSeries,
    Nat.Partition.coeff_genFun] at hcoeff
  have hprod : ∀ p : n.Partition,
      p.parts.toFinsupp.prod (fun _ k ↦ (-1 : ℤ) ^ k) = (-1 : ℤ) ^ p.parts.card := fun p ↦ by
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    have hc : p.parts.card = ∑ x ∈ p.parts.toFinset, p.parts.count x := by
      conv_lhs => rw [← Multiset.toFinset_sum_count_eq p.parts]
    rw [hc, Finset.prod_pow_eq_pow_sum]; rfl
  simp_rw [hprod] at hcoeff
  have hrhs : (Fintype.card n.Partition : ℤ) + ∑ p : n.Partition, (-1 : ℤ) ^ p.parts.card =
      2 * (#{p : n.Partition | Even p.parts.card} : ℤ) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      ← Finset.sum_add_distrib]
    have hite : ∀ p : n.Partition,
        (1 : ℤ) + (-1 : ℤ) ^ p.parts.card = 2 * if Even p.parts.card then (1 : ℤ) else 0 :=
      fun p ↦ by
        split_ifs with hev
        · rw [hev.neg_one_pow]; norm_num
        · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num
    simp_rw [hite, ← Finset.mul_sum, Finset.sum_boole]
  rw [hrhs] at hcoeff; omega

/-- Section 8 conclusion (`\label{sec8}`, lines 1601–1607): the number of partitions of `n`
with even `sqrank` equals $p_e(n)$, the number of partitions of `n` into an even number of parts.
-/
theorem card_even_sqrank_eq_card_even_parts (n : ℕ) :
    #{p : n.Partition | Even (sqrank (ofPartition p))} = #{p : n.Partition | Even p.parts.card} :=
  (card_even_sqrank_eq_countMexOddModFour n).trans (countMexOddModFour_eq_card_even_parts n)

end Section8EvenParts

end Papers.arxiv_2412_19503
