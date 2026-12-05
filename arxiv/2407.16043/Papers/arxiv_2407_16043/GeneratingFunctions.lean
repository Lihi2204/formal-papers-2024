module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16043.EmptyGeneratingFunction
public import Papers.arxiv_2407_16043.RemainderDiagramBlowUp
public import Papers.arxiv_2407_16043.WeakMajorSum

/-!
# Multivariate Generating Functions for Non-Empty Remainder Sequences (`arXiv:2407.16043`)

Multivariate formal power series identities in `MvPowerSeries (Fin 3) A` (with $q = X_0$,
$R = X_1$, $C = X_2$, and $Q = q^s$) for integer partitions $\lambda$ with fixed non-empty
remainder sequence $\boldsymbol{\rho}_s(\lambda) = \boldsymbol{\rho}$ (`1 ≤ m`) weighted by
$R^{r_s(\lambda)} C^{c_s(\lambda)} q^{|\lambda|}$ (`rc.tex`).

## Main declarations

- **Strictly increasing and general remainder sequences**: `PosTuple`, `bracketSeries`,
  `partSeries_eq_formalSum`, `partSeries_eq_of_pairwise_lt`.
- **Simplified general generating function**: `wmaj_le_choose_two`,
  `pow_wmaj_mul_partSeries_eq`, `partSeries_eq_theogen`.

## Source correspondence

- `Lemma \ref{inc}` (`rc.tex:842-869`): `partSeries_eq_of_pairwise_lt`.
- `Lemma \ref{gen}` (`rc.tex:894-917`): `partSeries_eq_formalSum`.
- `Theorem \ref{theogen}` (`rc.tex:921-934`): `pow_wmaj_mul_partSeries_eq`,
  `partSeries_eq_theogen`.
-/

public section

namespace Papers.arxiv_2407_16043

open QAnalogue

/-! ### General and Strictly Increasing Remainder Sequences (`Lemmas \ref{gen}` & `\ref{inc}`) -/

/-- Strictly increasing $1$-based position tuples $1 \le \gamma_0 < \dots < \gamma_{m-1}$. -/
abbrev PosTuple (m : ℕ) : Type := {γ : Fin m → ℕ // StrictMono γ ∧ ∀ j, 1 ≤ γ j}

private noncomputable def subIncFinset (m N : ℕ) : Finset (PosTuple m) := by
  classical
  exact (increasingTuplesUpTo m N).subtype fun γ ↦ StrictMono γ ∧ ∀ j, 1 ≤ γ j

private lemma mem_subIncFinset_iff {m N : ℕ} {γ : PosTuple m} :
    γ ∈ subIncFinset m N ↔ ∀ j, γ.1 j ≤ N := by
  classical
  dsimp only [subIncFinset]
  rw [Finset.mem_subtype, mem_increasingTuplesUpTo_iff]
  exact ⟨fun ⟨_, hf⟩ j ↦ (hf j).2, fun hle ↦ ⟨γ.2.1, fun j ↦ ⟨γ.2.2 j, hle j⟩⟩⟩

private lemma sum_subIncFinset {M : Type*} [AddCommMonoid M] (m N : ℕ) (f : PosTuple m → M) :
    ∑ γ ∈ subIncFinset m N, f γ =
      ∑ γ ∈ increasingTuplesUpTo m N,
        if h : StrictMono γ ∧ ∀ j, 1 ≤ γ j then f ⟨γ, h⟩ else 0 := by
  classical
  let g : (Fin m → ℕ) → M := fun γ ↦ if h : StrictMono γ ∧ ∀ j, 1 ≤ γ j then f ⟨γ, h⟩ else 0
  have hfg : ∀ γ ∈ subIncFinset m N, f γ = g γ.1 := fun ⟨_, hγ⟩ _ ↦ by
    dsimp only [g]; rw [dite_eq_left hγ]
  rw [Finset.sum_congr rfl hfg]
  dsimp only [subIncFinset]
  exact Finset.sum_subtype_of_mem g fun γ hγ ↦ by
    have hγ' := mem_increasingTuplesUpTo_iff.mp hγ
    exact ⟨hγ'.1, fun j ↦ (hγ'.2 j).1⟩

/-- The inner bracket series $R^{i - m} + \sum_{k \ge 1} \frac{C Q^k}{(C Q; Q)_k}
R^{\max(i - m, k - m)}$ appearing in `Lemmas \ref{inc}`, `\ref{gen}` and `Theorem \ref{theogen}`. -/
noncomputable def bracketSeries (s m i : ℕ) (A : Type*) [Semiring A] : MvPowerSeries (Fin 3) A :=
  MvPowerSeries.X 1 ^ (i - m) +
    formalSum fun k : {k : ℕ // 1 ≤ k} ↦
      cqSeries s k.1 A * MvPowerSeries.X 1 ^ max (i - m) (k.1 - m)

/-- Explicit unfolding of `bracketSeries`. -/
lemma bracketSeries_def (s m i : ℕ) (A : Type*) [Semiring A] :
    bracketSeries s m i A =
      MvPowerSeries.X 1 ^ (i - m) +
        formalSum fun k : {k : ℕ // 1 ≤ k} ↦
          cqSeries s k.1 A * MvPowerSeries.X 1 ^ max (i - m) (k.1 - m) := by rfl

/-- `[R^r C^c]`-slice of `bracketSeries s m i A`. -/
lemma coeffRC_bracketSeries (s m i r c : ℕ) (A : Type*) [CommSemiring A] :
    coeffRC r c (bracketSeries s m i A) =
      (if r = i - m ∧ c = 0 then 1 else 0) +
        ∑ k ∈ Finset.Icc 1 (r + m),
          if max (i - m) (k - m) = r then coeffRC 0 c (cqSeries s k A) else 0 := by
  rw [bracketSeries_def, coeffRC_add, coeffRC_X_one_pow]
  congr 1
  have hterm (k : ℕ) :
      coeffRC r c (cqSeries s k A * MvPowerSeries.X 1 ^ max (i - m) (k - m)) =
        if max (i - m) (k - m) = r then coeffRC 0 c (cqSeries s k A) else 0 := by
    rw [mul_comm, coeffRC_X_one_pow_mul]
    by_cases hle : max (i - m) (k - m) ≤ r
    · simp only [hle, ↓reduceIte]
      by_cases heq : max (i - m) (k - m) = r
      · rw [heq, Nat.sub_self, ite_eq_left rfl]
      · have hne : r - max (i - m) (k - m) ≠ 0 := by omega
        simp [heq, hne]
    · have hne : max (i - m) (k - m) ≠ r := by omega
      simp [hle, hne]
  rw [coeffRC_formalSum_eq_sum r c _ (subIccFinset 1 (r + m)), sum_subIccFinset]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [dite_eq_left (Finset.mem_Icc.mp hk).1]; exact hterm k
  · intro k hk; rw [mem_subIccFinset_iff] at hk
    rw [hterm k.1]; exact ite_eq_right (by omega)

/-- `coeffRC r c (bracketSeries s m i A) = 0` whenever `r + m < i`. -/
lemma coeffRC_bracketSeries_eq_zero_of_lt {s m i r c : ℕ} (h : r + m < i) (A : Type*)
    [CommSemiring A] : coeffRC r c (bracketSeries s m i A) = 0 := by
  rw [coeffRC_bracketSeries, ite_eq_right (by omega), zero_add]
  exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

section QuotientDecomp

private def idxList {m : ℕ} (γ : Fin m → ℕ) : List ℕ := List.ofFn fun j ↦ γ j - 1

private lemma idxList_pairwise_lt {m : ℕ} (γ : PosTuple m) : (idxList γ.1).Pairwise (· < ·) := by
  rw [idxList, List.pairwise_iff_getElem]
  intro j₁ j₂ hj₁ hj₂ hlt
  rw [List.length_ofFn] at hj₁ hj₂; rw [List.getElem_ofFn, List.getElem_ofFn]
  exact Nat.sub_lt_sub_right (γ.2.2 ⟨j₁, hj₁⟩) (γ.2.1 hlt)

private lemma posSeq_eq_ofFn_iff_rowIdxSeq {s n m : ℕ} {lam : Nat.Partition n} (γ : PosTuple m) :
    posSeq s lam = List.ofFn γ.1 ↔ rowIdxSeq s lam = idxList γ.1 := by
  constructor
  · intro h
    refine List.ext_getElem (by
      have := congrArg List.length h; simpa [posSeq_def, idxList] using this) fun k hk₁ hk₂ ↦ ?_
    have hk' : k < (posSeq s lam).length := by rw [posSeq_def, List.length_map]; exact hk₁
    have hidx_len : k < (List.ofFn γ.1).length := by
      rw [List.length_ofFn]; rw [idxList, List.length_ofFn] at hk₂; exact hk₂
    have hpos_k : (posSeq s lam)[k]'hk' = (rowIdxSeq s lam)[k]'hk₁ + 1 := by
      simp [posSeq_def]
    have hget : (posSeq s lam)[k]'hk' = (List.ofFn γ.1)[k]'hidx_len := by
      have h0 := congrArg (fun l ↦ l.getD k 0) h
      rwa [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hidx_len] at h0
    rw [hpos_k, List.getElem_ofFn] at hget
    dsimp only [idxList] at hk₂ ⊢; rw [List.getElem_ofFn]; omega
  · intro h
    rw [posSeq_def, h, idxList, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j ↦ Nat.sub_add_cancel (γ.2.2 j))

private def subCount {m : ℕ} (rem : List ℕ) (γ : Fin m → ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ i + 1 < γ j ∧ dVec rem γ j = 1).card

private lemma subCount_anti {m : ℕ} (rem : List ℕ) (γ : Fin m → ℕ) :
    Antitone (subCount rem γ) := fun _ _ hij ↦
  Finset.card_le_card fun _ hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ⟨by omega, hj.2⟩

private lemma subCount_eq_zero_of_ge {m : ℕ} (hm : 1 ≤ m) (rem : List ℕ) (γ : PosTuple m)
    {i : ℕ} (hi : γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ≤ i + 1) :
    subCount rem γ.1 i = 0 := by
  rw [subCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ ⟨hlt, _⟩
  have hle := γ.2.1.monotone (show j ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ by
    simp [Fin.le_def]; omega)
  omega

private lemma sum_range_subCount {m : ℕ} (hm : 1 ≤ m) (rem : List ℕ) (γ : PosTuple m) {N : ℕ}
    (hN : γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ≤ N + 1) :
    ∑ i ∈ Finset.range N, subCount rem γ.1 i = dDotGamma rem γ.1 := by
  simp only [subCount, Finset.card_filter, dDotGamma_def]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_le : γ.1 j - 1 ≤ N := by
    have hle := γ.2.1.monotone (show j ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ by
      simp [Fin.le_def]; omega)
    omega
  have hj1 := γ.2.2 j
  by_cases hd : dVec rem γ.1 j = 1
  · have hfilt : (Finset.range N).filter (fun i ↦ i + 1 < γ.1 j ∧ dVec rem γ.1 j = 1) =
        Finset.range (γ.1 j - 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, hd, and_true]; omega
    rw [← Finset.card_filter, hfilt, Finset.card_range, hd, one_mul]
  · have hd0 : dVec rem γ.1 j = 0 := by rw [dVec_def] at hd ⊢; split_ifs at hd ⊢ <;> omega
    simp [hd0]

private lemma subCount_step {m : ℕ} (rem : List ℕ) (γ : PosTuple m) (i : ℕ) :
    subCount rem γ.1 i = subCount rem γ.1 (i + 1) +
      if ∃ j : Fin m, γ.1 j = i + 2 ∧ dVec rem γ.1 j = 1 then 1 else 0 := by
  have hsplit : (Finset.univ.filter fun j : Fin m ↦ i + 1 < γ.1 j ∧ dVec rem γ.1 j = 1) =
      (Finset.univ.filter fun j : Fin m ↦ i + 2 < γ.1 j ∧ dVec rem γ.1 j = 1) ∪
        (Finset.univ.filter fun j : Fin m ↦ γ.1 j = i + 2 ∧ dVec rem γ.1 j = 1) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin m ↦ i + 2 < γ.1 j ∧ dVec rem γ.1 j = 1)
      (Finset.univ.filter fun j : Fin m ↦ γ.1 j = i + 2 ∧ dVec rem γ.1 j = 1) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
  rw [subCount, hsplit, Finset.card_union_of_disjoint hdisj, ← subCount]; congr 1
  split_ifs with hex
  · rcases hex with ⟨j₀, hj₀, hd₀⟩
    have hsing : (Finset.univ.filter fun j : Fin m ↦ γ.1 j = i + 2 ∧ dVec rem γ.1 j = 1) =
        {j₀} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ γ.2.1.injective (h.1.trans hj₀.symm), fun h ↦ h ▸ ⟨hj₀, hd₀⟩⟩
    rw [hsing, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ hj ↦ hex ⟨j, hj⟩

private lemma green_iff_dVec_eq_one {m : ℕ} {D : RemainderDiagram} {rem : List ℕ}
    (hcompat : D.IsCompatible rem) (γ : PosTuple m) (hrows : D.colouredRowsList = idxList γ.1)
    (j : Fin m) :
    (γ.1 j - 1, D.interior.rowLen (γ.1 j - 1)) ∈ D.green ↔ dVec rem γ.1 j = 1 := by
  have hj_lt : j.1 < D.colouredRowsList.length := by
    rw [hrows, idxList, List.length_ofFn]; exact j.2
  have hget : D.colouredRowsList[j.1]'hj_lt = γ.1 j - 1 := by
    simp only [hrows, idxList, List.getElem_ofFn]
  have hcol : (γ.1 j - 1, D.interior.rowLen (γ.1 j - 1)) ∈ D.coloured := by
    rw [← RemainderDiagram.mem_colouredRows, ← RemainderDiagram.mem_colouredRowsList, ← hget]
    exact List.getElem_mem hj_lt
  have hy_iff := ((RemainderDiagram.isCompatible_def D rem).mp hcompat).2 j.1 hj_lt
  dsimp only at hy_iff; rw [hget] at hy_iff
  have hd_zero : dVec rem γ.1 j = 0 ↔
      0 < j.1 ∧ rem.getD (j.1 - 1) 0 ≥ rem.getD j.1 0 ∧
        D.colouredRowsList.getD (j.1 - 1) 0 + 1 = γ.1 j - 1 := by
    rw [dVec_def]
    by_cases hj0 : 0 < j.1
    · have hj1_lt : j.1 - 1 < m := by omega
      have hprev : D.colouredRowsList.getD (j.1 - 1) 0 = γ.1 ⟨j.1 - 1, hj1_lt⟩ - 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [hrows, idxList, List.length_ofFn]; exact hj1_lt)]
        simp [hrows, idxList]
      have hgprev := γ.2.2 ⟨j.1 - 1, hj1_lt⟩; have hgj := γ.2.2 j
      simp only [hj0, true_and, hprev]
      split_ifs with hcond
      · simp only [true_iff]; exact ⟨hcond.1, by have := hcond.2; omega⟩
      · simp only [false_iff]; rintro ⟨h1, h2⟩; exact hcond ⟨h1, by omega⟩
    · simp [hj0]
  have hdisj := Finset.disjoint_left.mp D.green_yellow_disjoint
  rw [RemainderDiagram.mem_coloured] at hcol
  refine ⟨fun hg ↦ ?_, fun hd1 ↦ hcol.resolve_right (by rw [hy_iff, ← hd_zero]; omega)⟩
  have hnd0 : dVec rem γ.1 j ≠ 0 := mt (hy_iff.mpr ∘ hd_zero.mp) (hdisj hg)
  rw [dVec_def] at hnd0 ⊢; split_ifs at hnd0 ⊢ <;> omega

private lemma subCount_le_interior_rowLen {m : ℕ} (hm : 1 ≤ m) {D : RemainderDiagram}
    {rem : List ℕ} (hcompat : D.IsCompatible rem) (γ : PosTuple m)
    (hrows : D.colouredRowsList = idxList γ.1) (i : ℕ) :
    subCount rem γ.1 i ≤ D.interior.rowLen i ∧
      D.interior.rowLen (i + 1) - subCount rem γ.1 (i + 1) ≤
        D.interior.rowLen i - subCount rem γ.1 i := by
  have hstep_all : ∀ k, (if ∃ j : Fin m, γ.1 j = k + 2 ∧ dVec rem γ.1 j = 1 then 1 else 0) +
      D.interior.rowLen (k + 1) ≤ D.interior.rowLen k := fun k ↦ by
    split_ifs with hex
    · rcases hex with ⟨j, hj, hd⟩
      have hg := (green_iff_dVec_eq_one hcompat γ hrows j).mpr hd
      have hadd :=
        (YoungDiagram.isAddable_iff_rowLen.mp (D.green_mem_addables _ hg)).2 k (by omega)
      rw [show γ.1 j - 1 = k + 1 by omega] at hadd; omega
    · simp only [zero_add]; exact D.interior.rowLen_anti k (k + 1) (Nat.le_succ k)
  have hbound : ∀ k, subCount rem γ.1 k ≤ D.interior.rowLen k := fun k ↦ by
    set P := γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    by_cases hkP : P ≤ k + 1
    · rw [subCount_eq_zero_of_ge hm rem γ hkP]; exact Nat.zero_le _
    · obtain ⟨d, hd_eq⟩ : ∃ d, P - k = d := ⟨P - k, rfl⟩
      induction d generalizing k with
      | zero => omega
      | succ d ih =>
        by_cases hk1 : P ≤ k + 2
        · have := subCount_eq_zero_of_ge hm rem γ hk1; have := subCount_step rem γ k
          have := hstep_all k; omega
        · have := ih (k + 1) (by omega) (by omega); have := subCount_step rem γ k
          have := hstep_all k; omega
  have hb1 := hbound i; have hb2 := hbound (i + 1)
  have hst := subCount_step rem γ i; have hle := hstep_all i
  exact ⟨hb1, by omega⟩

private noncomputable def quotientInterior {m : ℕ} (hm : 1 ≤ m) (rem : List ℕ) (γ : PosTuple m)
    (D : RemainderDiagram) (hcomp : D.IsCompatible rem)
    (hrows : D.colouredRowsList = idxList γ.1) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (D.interior.colLen 0) ↦ D.interior.rowLen i.1 - subCount rem γ.1 i.1)
    (fun _ _ hij ↦ (antitone_nat_of_succ_le
      (f := fun k ↦ D.interior.rowLen k - subCount rem γ.1 k)
      (fun k ↦ (subCount_le_interior_rowLen hm hcomp γ hrows k).2)) hij)

private lemma rowLen_quotientInterior {m : ℕ} (hm : 1 ≤ m) (rem : List ℕ) (γ : PosTuple m)
    (D : RemainderDiagram) (hcomp : D.IsCompatible rem)
    (hrows : D.colouredRowsList = idxList γ.1) (i : ℕ) :
    (quotientInterior hm rem γ D hcomp hrows).rowLen i =
      D.interior.rowLen i - subCount rem γ.1 i := by
  dsimp only [quotientInterior]
  by_cases hi : i < D.interior.colLen 0
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have h1 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le
      (fun i : Fin (D.interior.colLen 0) ↦ D.interior.rowLen i.1 - subCount rem γ.1 i.1)
      (fun _ _ hij ↦ (antitone_nat_of_succ_le
        (f := fun k ↦ D.interior.rowLen k - subCount rem γ.1 k)
        (fun k ↦ (subCount_le_interior_rowLen hm hcomp γ hrows k).2)) hij)
      (Nat.not_lt.mp hi)
    have h2 := YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi)
    omega

private lemma cStat_eq_of_isCompatible {m : ℕ} (hm : 1 ≤ m) {D : RemainderDiagram}
    {rem : List ℕ} (hcomp : D.IsCompatible rem) (γ : PosTuple m)
    (hrows : D.colouredRowsList = idxList γ.1) :
    D.cStat = D.interior.rowLen 0 - subCount rem γ.1 0 := by
  rw [RemainderDiagram.cStat_def, RemainderDiagram.rowLen_fullDiagram]
  have hg_eq : D.green = ((Finset.univ : Finset (Fin m)).filter
      fun j ↦ dVec rem γ.1 j = 1).image fun j ↦ (γ.1 j - 1, D.interior.rowLen (γ.1 j - 1)) := by
    ext ⟨r₀, c₀⟩; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hg ↦ ?_, fun ⟨j, hd, heq⟩ ↦ ?_⟩
    · have hcr : r₀ ∈ D.colouredRows := RemainderDiagram.mem_colouredRows.mpr (by
        rw [← RemainderDiagram.snd_eq_rowLen_of_mem_coloured
          (RemainderDiagram.mem_coloured.mpr (.inl hg))]
        exact RemainderDiagram.mem_coloured.mpr (.inl hg))
      have hmem : r₀ ∈ idxList γ.1 := hrows ▸ RemainderDiagram.mem_colouredRowsList.mpr hcr
      rw [idxList, List.mem_ofFn] at hmem; rcases hmem with ⟨j, rfl⟩
      have hsnd := (D.green_mem_addables _ hg).snd_eq_rowLen; dsimp only at hsnd
      exact ⟨j, (green_iff_dVec_eq_one hcomp γ hrows j).mp (hsnd ▸ hg), Prod.ext rfl hsnd.symm⟩
    · have := Prod.ext_iff.mp heq; rcases this with ⟨rfl, rfl⟩
      exact (green_iff_dVec_eq_one hcomp γ hrows j).mpr hd
  have hg_card : D.green.card = subCount rem γ.1 0 + if 0 ∈ D.colouredRows then 1 else 0 := by
    rw [hg_eq, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ γ.2.1.injective (by
        have h1 := congrArg Prod.fst h; dsimp only at h1
        have := γ.2.2 j₁; have := γ.2.2 j₂; omega))]
    have h0_iff : 0 ∈ D.colouredRows ↔ ∃ j : Fin m, γ.1 j = 1 ∧ dVec rem γ.1 j = 1 := by
      rw [← RemainderDiagram.mem_colouredRowsList, hrows, idxList, List.mem_ofFn]
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj, _⟩ ↦ ⟨j, by omega⟩⟩
      let j₀ : Fin m := ⟨0, hm⟩
      have hj0 : j = j₀ := by
        by_contra hne
        have hlt := γ.2.1 ((Fin.lt_def (a := j₀) (b := j)).mpr
          (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)))
        have := γ.2.2 j₀; omega
      have hj1 : γ.1 j = 1 := by have := γ.2.2 j; omega
      exact ⟨j, hj1, by rw [hj0, dVec_def]; simp [j₀]⟩
    have hsplit0 : (Finset.univ.filter fun j : Fin m ↦ dVec rem γ.1 j = 1) =
        (Finset.univ.filter fun j : Fin m ↦ 1 < γ.1 j ∧ dVec rem γ.1 j = 1) ∪
          (Finset.univ.filter fun j : Fin m ↦ γ.1 j = 1 ∧ dVec rem γ.1 j = 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have := γ.2.2 j; omega
    have hdisj0 : Disjoint (Finset.univ.filter fun j : Fin m ↦ 1 < γ.1 j ∧ dVec rem γ.1 j = 1)
        (Finset.univ.filter fun j : Fin m ↦ γ.1 j = 1 ∧ dVec rem γ.1 j = 1) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
    rw [hsplit0, Finset.card_union_of_disjoint hdisj0, ← subCount]; congr 1
    by_cases h0 : 0 ∈ D.colouredRows
    · rw [ite_eq_left h0]; rcases h0_iff.mp h0 with ⟨j₀, hj₀, hd₀⟩
      have hsing : (Finset.univ.filter fun j : Fin m ↦ γ.1 j = 1 ∧ dVec rem γ.1 j = 1) = {j₀} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ γ.2.1.injective (h.1.trans hj₀.symm), fun h ↦ h ▸ ⟨hj₀, hd₀⟩⟩
      rw [hsing, Finset.card_singleton]
    · rw [ite_eq_right h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ hj ↦ h0 (h0_iff.mpr ⟨j, hj⟩)
  have hle0 := (subCount_le_interior_rowLen hm hcomp γ hrows 0).1
  rw [hg_card]; omega

private lemma fullDiagram_colLen_eq_of_isCompatible {m : ℕ} (hm : 1 ≤ m) {D : RemainderDiagram}
    {rem : List ℕ} (hcomp : D.IsCompatible rem) (γ : PosTuple m)
    (hrows : D.colouredRowsList = idxList γ.1) :
    D.fullDiagram.colLen 0 =
      max (γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
        ((quotientInterior hm rem γ D hcomp hrows).colLen 0) := by
  set P := γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen,
    RemainderDiagram.mem_fullDiagram_iff_mem_interior_or_coloured]
  by_cases hiP : i < P
  · simp only [lt_max_of_lt_left hiP, iff_true]
    have hPlt : P - 1 < D.fullDiagram.colLen 0 := by
      refine RemainderDiagram.lt_colLen_fullDiagram_of_mem_colouredRows ?_
      rw [← RemainderDiagram.mem_colouredRowsList, hrows, idxList, List.mem_ofFn]
      exact ⟨⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, rfl⟩
    exact RemainderDiagram.mem_fullDiagram_iff_mem_interior_or_coloured.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  · have hgeP : P ≤ i := Nat.not_lt.mp hiP
    have hnot_col : (i, 0) ∉ D.coloured := fun hc ↦ by
      have hcr : i ∈ D.colouredRows := RemainderDiagram.mem_colouredRows.mpr (by
        rwa [← RemainderDiagram.snd_eq_rowLen_of_mem_coloured hc])
      rw [← RemainderDiagram.mem_colouredRowsList, hrows, idxList, List.mem_ofFn] at hcr
      rcases hcr with ⟨j, hj⟩
      have hle := γ.2.1.monotone (show j ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ by
        simp [Fin.le_def]; omega)
      have := γ.2.2 j; dsimp only [P] at hgeP; omega
    have hsub0 : subCount rem γ.1 i = 0 := subCount_eq_zero_of_ge hm rem γ (by omega)
    rw [or_iff_left hnot_col, YoungDiagram.mem_iff_lt_rowLen,
      show D.interior.rowLen i = (quotientInterior hm rem γ D hcomp hrows).rowLen i by
        rw [rowLen_quotientInterior, hsub0, Nat.sub_zero],
      ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
    omega

private def quotientRowLen {m : ℕ} (rem : List ℕ) (γ : PosTuple m) (M : YoungDiagram) (i : ℕ) :
    ℕ :=
  subCount rem γ.1 i + M.rowLen i

private lemma quotientRowLen_anti {m : ℕ} (rem : List ℕ) (γ : PosTuple m) (M : YoungDiagram) :
    Antitone (quotientRowLen rem γ M) :=
  fun _ _ hij ↦ Nat.add_le_add ((subCount_anti rem γ.1) hij) (M.rowLen_anti _ _ hij)

private def buildDiagramOfQuotient {m : ℕ} (hm : 1 ≤ m) (rem : List ℕ) (γ : PosTuple m)
    (M : YoungDiagram) : RemainderDiagram :=
  let N := max (γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) (M.colLen 0)
  let ν := YoungDiagram.ofRowLensFin (fun i : Fin N ↦ quotientRowLen rem γ M i.1)
    (fun _ _ hij ↦ quotientRowLen_anti rem γ M hij)
  have hν : ∀ i, ν.rowLen i = quotientRowLen rem γ M i := fun i ↦ by
    dsimp only [ν]
    by_cases hi : i < N
    · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · have h1 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le
        (fun i : Fin N ↦ quotientRowLen rem γ M i.1)
        (fun _ _ hij ↦ quotientRowLen_anti rem γ M hij) (Nat.not_lt.mp hi)
      have h2 := M.rowLen_eq_zero_of_colLen_le (le_trans (le_max_right _ _) (Nat.not_lt.mp hi))
      dsimp only [quotientRowLen] at h1 ⊢
      rw [h1, subCount_eq_zero_of_ge hm rem γ
        (Nat.le_succ_of_le (le_trans (le_max_left _ _) (Nat.not_lt.mp hi))), h2, add_zero]
  { interior := ν
    green := ((Finset.univ : Finset (Fin m)).filter fun j ↦ dVec rem γ.1 j = 1).image
      fun j ↦ (γ.1 j - 1, ν.rowLen (γ.1 j - 1))
    yellow := ((Finset.univ : Finset (Fin m)).filter fun j ↦ dVec rem γ.1 j = 0).image
      fun j ↦ (γ.1 j - 1, ν.rowLen (γ.1 j - 1))
    green_mem_addables := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj; rw [YoungDiagram.isAddable_iff_rowLen]
      refine ⟨rfl, fun r' hr' ↦ ?_⟩
      rw [hν, hν]; dsimp only [quotientRowLen]
      rw [show γ.1 j - 1 = r' + 1 by omega, subCount_step rem γ r',
        ite_eq_left ⟨j, by have := γ.2.2 j; omega, hj.2⟩]
      have := M.rowLen_anti r' (r' + 1) (Nat.le_succ r'); omega
    yellow_notMem := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
      rw [YoungDiagram.mem_iff_lt_rowLen]; exact lt_irrefl _
    yellow_snd_eq_rowLen := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩; rfl
    yellow_fst_pos := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter, dVec_def] at hj; have hj2 := hj.2
      split_ifs at hj2 with hcond
      have := γ.2.2 ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩; dsimp only; omega
    yellow_prev_coloured := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter, dVec_def] at hj; have hj2 := hj.2
      split_ifs at hj2 with hcond
      let j' : Fin m := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
      have hprev : γ.1 j - 1 - 1 = γ.1 j' - 1 := by
        have := γ.2.2 j'; have := hcond.2.2; dsimp only [j']; omega
      dsimp only; rw [hprev]
      by_cases hd' : dVec rem γ.1 j' = 1
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd'⟩, rfl⟩)
      · have hd0 : dVec rem γ.1 j' = 0 := by
          rw [dVec_def] at hd' ⊢; split_ifs at hd' ⊢ <;> omega
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩, rfl⟩)
    green_yellow_disjoint := by
      rw [Finset.disjoint_left]; intro c hg hy
      rcases Finset.mem_image.mp hg with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j₂, hj₂, heq⟩
      rw [Finset.mem_filter] at hj₁ hj₂
      have hfst := congrArg Prod.fst heq; dsimp only at hfst
      have hj12 : j₁ = j₂ := γ.2.1.injective (by
        have := γ.2.2 j₁; have := γ.2.2 j₂; omega)
      subst hj12; omega }

private lemma buildDiagramOfQuotient_spec {m : ℕ} (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (γ : PosTuple m) (M : YoungDiagram) :
    let D := buildDiagramOfQuotient hm rem γ M
    (∀ i, D.interior.rowLen i = subCount rem γ.1 i + M.rowLen i) ∧
      D.colouredRowsList = idxList γ.1 ∧ D.IsCompatible rem ∧
      D.interior.card = dDotGamma rem γ.1 + M.card := by
  intro D
  have hrow : ∀ i, D.interior.rowLen i = subCount rem γ.1 i + M.rowLen i := fun i ↦ by
    dsimp only [D, buildDiagramOfQuotient]
    by_cases hi : i < max (γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) (M.colLen 0)
    · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · have h1 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le
        (fun i : Fin (max (γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) (M.colLen 0)) ↦
          quotientRowLen rem γ M i.1)
        (fun _ _ hij ↦ quotientRowLen_anti rem γ M hij) (Nat.not_lt.mp hi)
      have h2 := M.rowLen_eq_zero_of_colLen_le (by omega : M.colLen 0 ≤ i)
      rw [h1, subCount_eq_zero_of_ge hm rem γ (by omega), h2, add_zero]
  have hcr : D.colouredRows = (idxList γ.1).toFinset := by
    ext i; rw [RemainderDiagram.mem_colouredRows, RemainderDiagram.mem_coloured,
      List.mem_toFinset, idxList, List.mem_ofFn]
    dsimp only [D, buildDiagramOfQuotient]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · rintro (⟨j, _, hcell⟩ | ⟨j, _, hcell⟩) <;> exact ⟨j, congrArg Prod.fst hcell⟩
    · by_cases hd1 : dVec rem γ.1 j = 1
      · exact .inl ⟨j, hd1, by subst hj; rfl⟩
      · have hd0 : dVec rem γ.1 j = 0 := by rw [dVec_def] at hd1 ⊢; split_ifs at hd1 ⊢ <;> omega
        exact .inr ⟨j, hd0, by subst hj; rfl⟩
  have hrows : D.colouredRowsList = idxList γ.1 := by
    rw [RemainderDiagram.colouredRowsList_def, hcr]
    exact (List.toFinset_sort (· ≤ ·) ((idxList_pairwise_lt γ).imp fun h ↦ h.ne)).mpr
      ((idxList_pairwise_lt γ).imp fun h ↦ h.le)
  have hcomp : D.IsCompatible rem := by
    rw [RemainderDiagram.isCompatible_def]
    refine ⟨by rw [← RemainderDiagram.length_colouredRowsList, hrows, idxList, List.length_ofFn,
      hlen], fun k hk ↦ ?_⟩
    have hk_m : k < m := by rwa [hrows, idxList, List.length_ofFn] at hk
    let j : Fin m := ⟨k, hk_m⟩
    have hget : D.colouredRowsList[k]'hk = γ.1 j - 1 := by simp [hrows, idxList, j]
    dsimp only; rw [hget]
    have hy_iff : (γ.1 j - 1, D.interior.rowLen (γ.1 j - 1)) ∈ D.yellow ↔
        dVec rem γ.1 j = 0 := by
      dsimp only [D, buildDiagramOfQuotient]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j', hd0, hcell⟩ ↦ ?_, fun hd0 ↦ ⟨j, hd0, rfl⟩⟩
      have hfst := congrArg Prod.fst hcell; dsimp only at hfst
      have hjj' : j' = j := γ.2.1.injective (by have := γ.2.2 j'; have := γ.2.2 j; omega)
      rwa [hjj'] at hd0
    rw [hy_iff, dVec_def]
    by_cases hk0 : 0 < k
    · have hk1_lt : k - 1 < m := by omega
      have hprev : D.colouredRowsList.getD (k - 1) 0 = γ.1 ⟨k - 1, hk1_lt⟩ - 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [hrows, idxList, List.length_ofFn]; exact hk1_lt)]
        simp [hrows, idxList]
      have hgprev := γ.2.2 ⟨k - 1, hk1_lt⟩; have hgj := γ.2.2 j
      simp only [j, hk0, true_and, hprev]
      split_ifs with hcond
      · simp only [true_iff]; exact ⟨hcond.1, by have := hcond.2; omega⟩
      · simp only [false_iff]; rintro ⟨h1, h2⟩; exact hcond ⟨h1, by omega⟩
    · simp [j, hk0]
  have hcol_le : D.interior.colLen 0 ≤
      max (γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) (M.colLen 0) := by
    dsimp only [D, buildDiagramOfQuotient]
    exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hcard : D.interior.card = dDotGamma rem γ.1 + M.card := by
    rw [YoungDiagram.card_eq_sum_range_rowLen D.interior hcol_le]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, sum_range_subCount hm rem γ (by omega),
      ← YoungDiagram.card_eq_sum_range_rowLen M (le_max_right _ _)]
  exact ⟨hrow, hrows, hcomp, hcard⟩

private lemma card_filter_posSeq_eq {s n m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (γ : PosTuple m) (r c : ℕ) :
    let P := γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    let base := rem.sum + s * dDotGamma rem γ.1
    ((Finset.univ : Finset (Nat.Partition n)).filter
      fun lam ↦ remSeq s lam = rem ∧ posSeq s lam = List.ofFn γ.1 ∧
        partDivCount s lam = r ∧ sCellCount s lam = c).card =
      if base ≤ n then
        ∑ k ∈ (Finset.Iic (n - base)).filter (fun k ↦ max (P - m) (k - m) = r),
          partCount s [] (n - base) k c
      else 0 := by
  intro P base
  have hpos : ∀ x ∈ rem, 0 < x := fun x hx ↦ (hrem x hx).1
  have hlt_s : ∀ x ∈ rem, x < s := fun x hx ↦ (hrem x hx).2
  by_cases hbase : base ≤ n
  · rw [ite_eq_left hbase]; set n' := n - base
    have hsum_target : ((Finset.univ : Finset (Nat.Partition n')).filter
        fun ν ↦ remSeq s ν = [] ∧ max (P - m) (partDivCount s ν - m) = r ∧
          sCellCount s ν = c).card =
        ∑ k ∈ (Finset.Iic n').filter (fun k ↦ max (P - m) (k - m) = r),
          partCount s [] n' k c := by
      have hbi : ((Finset.univ : Finset (Nat.Partition n')).filter
          fun ν ↦ remSeq s ν = [] ∧ max (P - m) (partDivCount s ν - m) = r ∧
            sCellCount s ν = c) =
          ((Finset.Iic n').filter (fun k ↦ max (P - m) (k - m) = r)).biUnion
            (fun k ↦ (Finset.univ : Finset (Nat.Partition n')).filter
              fun ν ↦ remSeq s ν = [] ∧ partDivCount s ν = k ∧ sCellCount s ν = c) := by
        ext ν; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Iic]
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨partDivCount s ν, ⟨?_, h2⟩, h1, rfl, h3⟩,
          fun ⟨k, ⟨_, h2⟩, h1, hk, h3⟩ ↦ ⟨h1, hk ▸ h2, h3⟩⟩
        calc partDivCount s ν ≤ ν.parts.card := partDivCount_le_card_parts s ν
          _ = (ν.parts.map fun _ ↦ 1).sum := by simp
          _ ≤ (ν.parts.map id).sum :=
              Multiset.sum_map_le_sum_map (fun _ ↦ 1) id fun x hx ↦ ν.parts_pos hx
          _ = n' := by simpa using ν.parts_sum
      rw [hbi, Finset.card_biUnion]
      · simp_rw [← partCount_def]
      · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro ν h1 h2; simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.2.1.symm.trans h2.2.2.1)
    rw [← hsum_target]
    let mkM : ∀ (lam : Nat.Partition n),
        lam ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun lam ↦ remSeq s lam = rem ∧ posSeq s lam = List.ofFn γ.1 ∧
            partDivCount s lam = r ∧ sCellCount s lam = c) → YoungDiagram := fun lam hlam ↦
      let hmem := (Finset.mem_filter.mp hlam).2
      quotientInterior hm rem γ (RemainderDiagram.ofPartition s lam)
        (hmem.1 ▸ RemainderDiagram.isCompatible_ofPartition s lam)
        ((RemainderDiagram.colouredRowsList_ofPartition s lam).trans
          ((posSeq_eq_ofFn_iff_rowIdxSeq γ).mp hmem.2.1))
    have hmkM_row : ∀ lam hlam i, (mkM lam hlam).rowLen i =
        (RemainderDiagram.ofPartition s lam).interior.rowLen i - subCount rem γ.1 i :=
      fun lam hlam i ↦ rowLen_quotientInterior hm rem γ _ _ _ i
    have hmkM_card : ∀ lam hlam, s * (mkM lam hlam).card = n' := by
      intro lam hlam
      rcases (Finset.mem_filter.mp hlam).2 with ⟨hrem_eq, hpos_eq, _, _⟩
      set D := RemainderDiagram.ofPartition s lam
      have hcomp : D.IsCompatible rem := hrem_eq ▸ RemainderDiagram.isCompatible_ofPartition s lam
      have hrows : D.colouredRowsList = idxList γ.1 :=
        (RemainderDiagram.colouredRowsList_ofPartition s lam).trans
          ((posSeq_eq_ofFn_iff_rowIdxSeq γ).mp hpos_eq)
      have hM_col : (mkM lam hlam).colLen 0 ≤ max P (D.interior.colLen 0) :=
        (YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (le_max_right _ _)
      have hD_card : D.interior.card = dDotGamma rem γ.1 + (mkM lam hlam).card := by
        rw [YoungDiagram.card_eq_sum_range_rowLen D.interior (le_max_right P _),
          YoungDiagram.card_eq_sum_range_rowLen (mkM lam hlam) hM_col,
          ← sum_range_subCount hm rem γ (N := max P (D.interior.colLen 0)) (by dsimp [P]; omega),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrow_i := hmkM_row lam hlam i
        have hle := (subCount_le_interior_rowLen hm hcomp γ hrows i).1
        rw [hrow_i, add_comm, Nat.sub_add_cancel hle]
      have hsz := RemainderDiagram.mul_interior_card_ofPartition_add_sum_remSeq s lam
      change s * D.interior.card + (remSeq s lam).sum = n at hsz
      rw [hrem_eq, hD_card, mul_add] at hsz; dsimp only [n', base]; omega
    refine Finset.card_bij
      (fun lam hlam ↦ (sBlowUpYD s (mkM lam hlam)).toPartition
        (by rw [card_sBlowUpYD, hmkM_card lam hlam]))
      (fun lam hlam ↦ ?_) (fun lam₁ h₁ lam₂ h₂ heq ↦ ?_) (fun ν hν ↦ ?_)
    · rcases (Finset.mem_filter.mp hlam).2 with ⟨hrem_eq, hpos_eq, hr_eq, hc_eq⟩
      set D := RemainderDiagram.ofPartition s lam
      have hcomp : D.IsCompatible rem := hrem_eq ▸ RemainderDiagram.isCompatible_ofPartition s lam
      have hrows : D.colouredRowsList = idxList γ.1 :=
        (RemainderDiagram.colouredRowsList_ofPartition s lam).trans
          ((posSeq_eq_ofFn_iff_rowIdxSeq γ).mp hpos_eq)
      obtain ⟨hsred, hrem_ν⟩ :=
        sReduceYD_toPartition_sBlowUp hs (mkM lam hlam) (hmkM_card lam hlam)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem_ν, ?_, ?_⟩
      · rw [partDivCount_eq_colLen_zero_sReduceYD _ hrem_ν, hsred]
        have hr_add := D.rStat_add_coloured_card
        rw [(RemainderDiagram.rStat_ofPartition s lam).trans hr_eq, hcomp.card_eq, hlen,
          fullDiagram_colLen_eq_of_isCompatible hm hcomp γ hrows] at hr_add
        change r + m = max P ((mkM lam hlam).colLen 0) at hr_add; omega
      · rw [sCellCount_eq_rowLen_zero_sReduceYD hs _ hrem_ν, hsred, hmkM_row lam hlam 0,
          ← cStat_eq_of_isCompatible hm hcomp γ hrows, RemainderDiagram.cStat_ofPartition, hc_eq]
    · have hM_eq : mkM lam₁ h₁ = mkM lam₂ h₂ := by
        have hof := congrArg YoungDiagram.ofPartition heq
        simp only [YoungDiagram.ofPartition_toPartition] at hof
        refine YoungDiagram.rowLen_injective (funext fun k ↦ Nat.mul_left_cancel hs ?_)
        simpa only [rowLen_sBlowUpYD] using congrArg (fun Y ↦ Y.rowLen k) hof
      rcases (Finset.mem_filter.mp h₁).2 with ⟨hrem₁, hpos₁, _, _⟩
      rcases (Finset.mem_filter.mp h₂).2 with ⟨hrem₂, hpos₂, _, _⟩
      have hcomp₁ : (RemainderDiagram.ofPartition s lam₁).IsCompatible rem :=
        hrem₁ ▸ RemainderDiagram.isCompatible_ofPartition s lam₁
      have hcomp₂ : (RemainderDiagram.ofPartition s lam₂).IsCompatible rem :=
        hrem₂ ▸ RemainderDiagram.isCompatible_ofPartition s lam₂
      have hrows₁ : (RemainderDiagram.ofPartition s lam₁).colouredRowsList = idxList γ.1 :=
        (RemainderDiagram.colouredRowsList_ofPartition s lam₁).trans
          ((posSeq_eq_ofFn_iff_rowIdxSeq γ).mp hpos₁)
      have hrows₂ : (RemainderDiagram.ofPartition s lam₂).colouredRowsList = idxList γ.1 :=
        (RemainderDiagram.colouredRowsList_ofPartition s lam₂).trans
          ((posSeq_eq_ofFn_iff_rowIdxSeq γ).mp hpos₂)
      have hD_eq : RemainderDiagram.ofPartition s lam₁ = RemainderDiagram.ofPartition s lam₂ := by
        refine RemainderDiagram.eq_of_isCompatible hcomp₁ hcomp₂ ?_ ?_
        · refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_)
          have hk := congrArg (fun Y ↦ Y.rowLen k) hM_eq
          rw [hmkM_row lam₁ h₁ k, hmkM_row lam₂ h₂ k] at hk
          have := (subCount_le_interior_rowLen hm hcomp₁ γ hrows₁ k).1
          have := (subCount_le_interior_rowLen hm hcomp₂ γ hrows₂ k).1; omega
        · rw [RemainderDiagram.colouredRows_ofPartition, RemainderDiagram.colouredRows_ofPartition,
            (posSeq_eq_ofFn_iff_rowIdxSeq γ).mp hpos₁,
            (posSeq_eq_ofFn_iff_rowIdxSeq γ).mp hpos₂]
      let e₁ := RemainderDiagram.compatibleRemainderDiagramEquiv hs rem hpos hlt_s ⟨lam₁, hrem₁⟩
      let e₂ := RemainderDiagram.compatibleRemainderDiagramEquiv hs rem hpos hlt_s ⟨lam₂, hrem₂⟩
      have he₁₂ : e₁ = e₂ := Subtype.ext (by
        dsimp only [e₁, e₂]
        rw [RemainderDiagram.compatibleRemainderDiagramEquiv_apply,
          RemainderDiagram.compatibleRemainderDiagramEquiv_apply]
        exact hD_eq)
      exact congrArg Subtype.val
        ((RemainderDiagram.compatibleRemainderDiagramEquiv hs rem hpos hlt_s).injective he₁₂)
    · rcases (Finset.mem_filter.mp hν).2 with ⟨hrem_ν, hr_ν, hc_ν⟩
      set M := sReduceYD s ν
      set D := buildDiagramOfQuotient hm rem γ M
      obtain ⟨hD_int_row, hD_rows, hD_comp, hD_int_card⟩ :=
        buildDiagramOfQuotient_spec hm hlen γ M
      have hD_card : s * D.interior.card + rem.sum = n := by
        have hM_mul : s * M.card = n' := mul_sReduceSize_of_remSeq_eq_nil ν hrem_ν
        rw [hD_int_card, mul_add, hM_mul]; dsimp only [n', base]; omega
      let pair : {D : RemainderDiagram // D.IsCompatible rem ∧ s * D.interior.card + rem.sum = n} :=
        ⟨D, hD_comp, hD_card⟩
      let lam_sub := (RemainderDiagram.compatibleRemainderDiagramEquiv hs rem hpos hlt_s).symm pair
      have hof_D : RemainderDiagram.ofPartition s lam_sub.1 = D := by
        have h1 := congrArg Subtype.val
          ((RemainderDiagram.compatibleRemainderDiagramEquiv hs rem hpos hlt_s).apply_symm_apply
            pair)
        rwa [RemainderDiagram.compatibleRemainderDiagramEquiv_apply] at h1
      have hpos_lam : posSeq s lam_sub.1 = List.ofFn γ.1 :=
        (posSeq_eq_ofFn_iff_rowIdxSeq γ).mpr
          ((RemainderDiagram.colouredRowsList_ofPartition s lam_sub.1).symm.trans (hof_D ▸ hD_rows))
      have hlam_mem : lam_sub.1 ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun lam ↦ remSeq s lam = rem ∧ posSeq s lam = List.ofFn γ.1 ∧
            partDivCount s lam = r ∧ sCellCount s lam = c) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lam_sub.2, hpos_lam, ?_, ?_⟩
        · rw [← RemainderDiagram.rStat_ofPartition, hof_D]
          have hr_add := D.rStat_add_coloured_card
          rw [hD_comp.card_eq, hlen,
            fullDiagram_colLen_eq_of_isCompatible hm hD_comp γ hD_rows] at hr_add
          have hMeq : quotientInterior hm rem γ D hD_comp hD_rows = M := by
            refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_)
            rw [rowLen_quotientInterior, hD_int_row, Nat.add_sub_cancel_left]
          rw [hMeq, ← partDivCount_eq_colLen_zero_sReduceYD ν hrem_ν] at hr_add; omega
        · rw [← RemainderDiagram.cStat_ofPartition, hof_D,
            cStat_eq_of_isCompatible hm hD_comp γ hD_rows, hD_int_row, Nat.add_sub_cancel_left,
            ← sCellCount_eq_rowLen_zero_sReduceYD hs ν hrem_ν, hc_ν]
      refine ⟨lam_sub.1, hlam_mem, YoungDiagram.ofPartition_injective ?_⟩
      rw [YoungDiagram.ofPartition_toPartition, ← (sBlowUpYD_sReduce_eq_iff s ν).mpr hrem_ν]
      exact congrArg (sBlowUpYD s) (YoungDiagram.rowLen_injective (funext fun k ↦ by
        rw [hmkM_row lam_sub.1 hlam_mem k, hof_D, hD_int_row, Nat.add_sub_cancel_left]))
  · rw [ite_eq_right hbase, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro lam - ⟨hrem_eq, hpos_eq, _, _⟩; apply hbase
    set D := RemainderDiagram.ofPartition s lam
    have hcomp : D.IsCompatible rem := hrem_eq ▸ RemainderDiagram.isCompatible_ofPartition s lam
    have hrows : D.colouredRowsList = idxList γ.1 :=
      (RemainderDiagram.colouredRowsList_ofPartition s lam).trans
        ((posSeq_eq_ofFn_iff_rowIdxSeq γ).mp hpos_eq)
    have hdle : dDotGamma rem γ.1 ≤ D.interior.card := by
      rw [← sum_range_subCount hm rem γ (N := max P (D.interior.colLen 0)) (by omega),
        YoungDiagram.card_eq_sum_range_rowLen D.interior (le_max_right P _)]
      exact Finset.sum_le_sum fun i _ ↦ (subCount_le_interior_rowLen hm hcomp γ hrows i).1
    have hsz := RemainderDiagram.mul_interior_card_ofPartition_add_sum_remSeq s lam
    change s * D.interior.card + (remSeq s lam).sum = n at hsz
    have hmul := Nat.mul_le_mul_left s hdle; rw [hrem_eq] at hsz; dsimp only [base]; omega

private lemma partCount_eq_sum_increasingTuplesUpTo {s n m : ℕ} (rem : List ℕ)
    (hlen : rem.length = m) (r c : ℕ) :
    partCount s rem n r c =
      ∑ γ ∈ increasingTuplesUpTo m (r + m),
        ((Finset.univ : Finset (Nat.Partition n)).filter
          fun lam ↦ remSeq s lam = rem ∧ posSeq s lam = List.ofFn γ ∧
            partDivCount s lam = r ∧ sCellCount s lam = c).card := by
  rw [partCount_def]
  have hbi : ((Finset.univ : Finset (Nat.Partition n)).filter
      fun lam ↦ remSeq s lam = rem ∧ partDivCount s lam = r ∧ sCellCount s lam = c) =
      (increasingTuplesUpTo m (r + m)).biUnion (fun γ ↦
        (Finset.univ : Finset (Nat.Partition n)).filter
          fun lam ↦ remSeq s lam = rem ∧ posSeq s lam = List.ofFn γ ∧
            partDivCount s lam = r ∧ sCellCount s lam = c) := by
    ext lam; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hrem_eq, hr_eq, hc_eq⟩ ↦ ?_, fun ⟨_, _, hrem_eq, _, hr_eq, hc_eq⟩ ↦
      ⟨hrem_eq, hr_eq, hc_eq⟩⟩
    have hplen : (posSeq s lam).length = m := by rw [length_posSeq, hrem_eq, hlen]
    let γ : Fin m → ℕ := fun j ↦ (posSeq s lam)[j.1]'(by rw [hplen]; exact j.2)
    have hofFn : posSeq s lam = List.ofFn γ :=
      List.ext_getElem (by simp [hplen]) fun k _ _ ↦ by simp [γ]
    refine ⟨γ, mem_increasingTuplesUpTo_iff.mpr ⟨?_, ?_⟩, hrem_eq, hofFn, hr_eq, hc_eq⟩
    · intro j₁ j₂ hlt
      exact List.pairwise_iff_getElem.mp (pairwise_lt_posSeq s lam) j₁.1 j₂.1
        (by rw [hplen]; exact j₁.2) (by rw [hplen]; exact j₂.2) hlt
    · intro j
      rcases mem_posSeq.mp (List.getElem_mem _) with ⟨h1, h2, _⟩
      have hcard := partDivCount_add_length_remSeq s lam
      rw [hr_eq, hrem_eq, hlen] at hcard; exact ⟨h1, h2.trans hcard.symm.le⟩
  rw [hbi, Finset.card_biUnion]
  intro γ₁ _ γ₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
  intro lam h1 h2; simp only [Finset.mem_filter] at h1 h2
  exact hne (funext fun j ↦ by
    simpa using congrArg (fun l ↦ l.getD j.1 0) (h1.2.2.1.symm.trans h2.2.2.1))

end QuotientDecomp

/-- `Lemma \ref{gen}` (`formalSum` form): multivariate generating series of partitions with
remainder sequence `rem` (`0 < s`, `1 ≤ m`). -/
theorem partSeries_eq_formalSum {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (A : Type*) [CommSemiring A] :
    let q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0
    let Q : MvPowerSeries (Fin 3) A := q ^ s
    partSeries s rem A =
      q ^ rem.sum * formalSum fun γ : PosTuple m ↦
        Q ^ dDotGamma rem γ.1 *
          bracketSeries s m (γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) A := by
  intro q Q; refine ext_coeffRC fun r c ↦ ?_; dsimp only [q, Q]; rw [coeffRC_X_zero_pow_mul]
  rw [coeffRC_formalSum_eq_sum r c _ (subIncFinset m (r + m)), sum_subIncFinset, Finset.mul_sum]
  · ext n
    rw [coeff_coeffRC, coeff_partSeries, fin3Exp_apply_zero, fin3Exp_apply_one,
      fin3Exp_apply_two, partCount_eq_sum_increasingTuplesUpTo rem hlen r c, Nat.cast_sum, map_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hγ' := mem_increasingTuplesUpTo_iff.mp hγ
    rw [dite_eq_left ⟨hγ'.1, fun j ↦ (hγ'.2 j).1⟩]
    let γp : PosTuple m := ⟨γ, hγ'.1, fun j ↦ (hγ'.2 j).1⟩
    change ((_ : Finset (Nat.Partition n)).card : A) =
      PowerSeries.coeff n (PowerSeries.X ^ rem.sum *
        coeffRC r c (((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) ^ dDotGamma rem γp.1 *
          bracketSeries s m (γp.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) A))
    rw [card_filter_posSeq_eq hs hm hlen hrem γp r c]
    set P := γp.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    set base := rem.sum + s * dDotGamma rem γp.1
    rw [← pow_mul, coeffRC_X_zero_pow_mul, ← mul_assoc, ← pow_add, coeffRC_bracketSeries]
    by_cases hbase : base ≤ n
    · rw [ite_eq_left hbase, Nat.cast_sum]; set n' := n - base
      have hshift : ∀ f : PowerSeries A, PowerSeries.coeff n (PowerSeries.X ^ base * f) =
          PowerSeries.coeff n' f := fun f ↦ by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (base, n')]
        · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul]
        · rintro ⟨p₁, p₂⟩ hp hne; rw [PowerSeries.coeff_X_pow]
          split_ifs with hp₁
          · exfalso; apply hne; have := Finset.mem_antidiagonal.mp hp
            ext1; · exact hp₁
            · dsimp only [n']; omega
          · simp
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp [n']; omega)) hnot
      rw [hshift, map_add, map_sum]
      have hk0 : (if max (P - m) (0 - m) = r then (partCount s [] n' 0 c : A) else 0) =
          PowerSeries.coeff n' (if r = P - m ∧ c = 0 then (1 : PowerSeries A) else 0) := by
        rw [Nat.zero_sub, Nat.max_eq_left (Nat.zero_le _)]
        by_cases hrP : P - m = r
        · by_cases hc0 : c = 0
          · simp only [hrP, hc0, and_self, ↓reduceIte, partCount_nil hs n' 0 0,
              PowerSeries.coeff_one]
            by_cases hn0 : n' = 0 <;> simp [hn0]
          · simp [hrP, hc0, partCount_nil hs n' 0 c]
        · have hne : ¬ (r = P - m ∧ c = 0) := fun h ↦ hrP h.1.symm
          simp [hrP, hne]
      have hsplit_k : ∑ k ∈ (Finset.Iic n').filter (fun k ↦ max (P - m) (k - m) = r),
          (partCount s [] n' k c : A) =
          (if max (P - m) (0 - m) = r then (partCount s [] n' 0 c : A) else 0) +
            ∑ k ∈ Finset.Icc 1 (r + m),
              if max (P - m) (k - m) = r then (partCount s [] n' k c : A) else 0 := by
        have h0_split : (Finset.Iic n').filter (fun k ↦ max (P - m) (k - m) = r) =
            (if max (P - m) (0 - m) = r then {0} else ∅) ∪
              ((Finset.Icc 1 n').filter (fun k ↦ max (P - m) (k - m) = r)) := by
          ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
          rcases k with _ | k'
          · rw [Nat.zero_sub, Nat.max_eq_left (Nat.zero_le _)]
            by_cases h : P - m = r <;> simp [h]
          · rw [Nat.zero_sub, Nat.max_eq_left (Nat.zero_le _)]
            by_cases h : P - m = r
            · simp only [h, ↓reduceIte, Finset.mem_singleton, Nat.succ_ne_zero, false_or]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.succ_pos k', h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
            · simp only [h, ↓reduceIte, Finset.notMem_empty, false_or]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.succ_pos k', h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        have hdisj : Disjoint (if max (P - m) (0 - m) = r then ({0} : Finset ℕ) else ∅)
            ((Finset.Icc 1 n').filter (fun k ↦ max (P - m) (k - m) = r)) := by
          split_ifs <;> simp [Finset.mem_Icc]
        have h0_val : ∑ k ∈ (if max (P - m) (0 - m) = r then ({0} : Finset ℕ) else ∅),
            (partCount s [] n' k c : A) =
            if max (P - m) (0 - m) = r then (partCount s [] n' 0 c : A) else 0 := by
          by_cases h : max (P - m) (0 - m) = r
          · rw [ite_eq_left h, Finset.sum_singleton, ite_eq_left h]
          · rw [ite_eq_right h, Finset.sum_empty, ite_eq_right h]
        rw [h0_split, Finset.sum_union hdisj, h0_val, Finset.sum_filter]; congr 1
        by_cases hle_rm : n' ≤ r + m
        · refine Finset.sum_subset (fun k hk ↦ by
            rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩; exact Finset.mem_Icc.mpr ⟨h1, by omega⟩)
            fun k hk hnk ↦ ?_
          rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
          have hgt : n' < k := by by_contra! hkn; exact hnk (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
          split_ifs with hmax
          · have hz : partCount s [] n' k c = 0 := by
              rw [partCount_nil hs n' k c, ite_eq_right (by omega)]
              refine ite_eq_right fun ⟨_, _, hdiv⟩ ↦ ?_
              have := Nat.div_le_self n' s; omega
            simp [hz]
          · rfl
        · symm; refine Finset.sum_subset (fun k hk ↦ by
            rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩; exact Finset.mem_Icc.mpr ⟨h1, by omega⟩)
            fun k hk hnk ↦ ite_eq_right fun hmax ↦ hnk ?_
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩
      rw [hsplit_k, hk0]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      split_ifs with hmax
      · have heps := congrArg (PowerSeries.coeff n') (coeffRC_emptyPartSeries hs k c A)
        rw [coeff_coeffRC, coeff_emptyPartSeries, fin3Exp_apply_zero, fin3Exp_apply_one,
          fin3Exp_apply_two, ite_eq_right (by omega), coeffRC_zeroTerm] at heps
        rw [coeffRC_cqSeries]; simpa using heps
      · simp
    · rw [ite_eq_right hbase, Nat.cast_zero,
        coeff_X_pow_mul_eq_zero_of_lt (Nat.lt_of_not_le hbase)]
  · intro γ hγ; rw [mem_subIncFinset_iff] at hγ
    rw [← pow_mul, coeffRC_X_zero_pow_mul]
    have hgt : r + m < γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := by
      by_contra! hle
      exact hγ fun j ↦ (γ.2.1.monotone (show j ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ by
        simp [Fin.le_def]; omega)).trans hle
    rw [coeffRC_bracketSeries_eq_zero_of_lt hgt, mul_zero]

private lemma dDotGamma_eq_sum_sub_of_pairwise_lt {m : ℕ} {rem : List ℕ} (hlen : rem.length = m)
    (hinc : rem.Pairwise (· < ·)) {γ : Fin m → ℕ} (h1 : ∀ j, 1 ≤ γ j) :
    dDotGamma rem γ = (∑ j, γ j) - m := by
  have hd1 : ∀ j : Fin m, dVec rem γ j = 1 := fun j ↦ by
    rw [dVec_def]; refine ite_eq_right fun ⟨hj0, hge, _⟩ ↦ ?_
    have hj_lt : j.1 < rem.length := hlen ▸ j.2
    have hlt := List.pairwise_iff_getElem.mp hinc (j.1 - 1) j.1 (by omega) hj_lt (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj_lt] at hge; omega
  rw [dDotGamma_def]; simp_rw [hd1, one_mul]
  have hadd : ∑ j : Fin m, (γ j - 1) + m = ∑ j : Fin m, γ j := by
    calc ∑ j : Fin m, (γ j - 1) + m = ∑ j : Fin m, (γ j - 1) + ∑ _j : Fin m, 1 := by simp
      _ = ∑ j : Fin m, (γ j - 1 + 1) := Finset.sum_add_distrib.symm
      _ = ∑ j : Fin m, γ j := Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (h1 j)
  omega

/-- `Lemma \ref{inc}` (`formalSum` form): generating series for strictly increasing remainder
sequences (`0 < s`, `1 ≤ m`, `rem.Pairwise (· < ·)`). -/
theorem partSeries_eq_of_pairwise_lt {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hinc : rem.Pairwise (· < ·)) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s)
    (A : Type*) [CommSemiring A] :
    let q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0
    let Q : MvPowerSeries (Fin 3) A := q ^ s
    partSeries s rem A =
      q ^ rem.sum * formalSum fun γ : PosTuple m ↦
        Q ^ ((∑ j, γ.1 j) - m) *
          bracketSeries s m (γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) A := by
  intro q Q; rw [partSeries_eq_formalSum hs hm hlen hrem A]; congr 2; funext γ
  rw [dDotGamma_eq_sum_sub_of_pairwise_lt hlen hinc γ.2.2]

/-! ### Simplified General Generating Function (`Theorem \ref{theogen}`) -/

/-- The weak major index `wmaj rem` never exceeds `rem.length.choose 2`. -/
theorem wmaj_le_choose_two (rem : List ℕ) : wmaj rem ≤ rem.length.choose 2 := by
  rw [wmaj_def]
  rcases rem with _ | ⟨a, l⟩
  · simp
  · simp only [List.length_cons, Nat.add_sub_cancel]
    calc ∑ j ∈ Finset.range l.length,
          (if (a :: l).getD j 0 ≥ (a :: l).getD (j + 1) 0 then j + 1 else 0)
        ≤ ∑ j ∈ Finset.range l.length, (j + 1) :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
      _ = (l.length + 1).choose 2 := by
        induction l.length with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]; ring

private lemma coeffRC_theogen_term_eq_zero_of_lt {s m r c : ℕ} {A : Type*} [CommSemiring A]
    (d : ℕ) {i : ℕ} (hgt : r + m < i) :
    coeffRC r c (((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) ^ d *
      qBinom (MvPowerSeries.X 0 ^ s) (i - 1) (m - 1) * bracketSeries s m i A) = 0 := by
  have hrew : ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) ^ d *
      qBinom (MvPowerSeries.X 0 ^ s) (i - 1) (m - 1) * bracketSeries s m i A =
      liftQ (((PowerSeries.X : PowerSeries A) ^ s) ^ d *
        qBinom ((PowerSeries.X : PowerSeries A) ^ s) (i - 1) (m - 1)) *
        bracketSeries s m i A := by rw [map_mul, liftQ_qBinom_pow, map_pow, map_pow, liftQ_X]
  rw [hrew, coeffRC_liftQ_mul, coeffRC_bracketSeries_eq_zero_of_lt hgt, mul_zero]

/-- `Theorem \ref{theogen}` (denominator-cleared `formalSum` form): multiplying `partSeries` by
$Q^{\mathrm{wmaj}(\boldsymbol{\rho})}$ collapses the position sum to $q$-binomials. -/
theorem pow_wmaj_mul_partSeries_eq {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (A : Type*) [CommSemiring A] :
    let q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0
    let Q : MvPowerSeries (Fin 3) A := q ^ s
    Q ^ wmaj rem * partSeries s rem A =
      q ^ rem.sum * formalSum fun i : {i : ℕ // m ≤ i} ↦
        Q ^ (m.choose 2 + (i.1 - m)) * qBinom Q (i.1 - 1) (m - 1) * bracketSeries s m i.1 A := by
  intro q Q; rw [partSeries_eq_formalSum hs hm hlen hrem A]; dsimp only [q, Q]
  rw [← mul_assoc, mul_comm ((MvPowerSeries.X 0 ^ s) ^ wmaj rem), mul_assoc]
  congr 1; refine ext_coeffRC fun r c ↦ ?_; rw [← pow_mul, coeffRC_X_zero_pow_mul]
  rw [coeffRC_formalSum_eq_sum r c _ (subIncFinset m (r + m)),
    coeffRC_formalSum_eq_sum r c _ (subIccFinset m (r + m)),
    sum_subIncFinset, sum_subIccFinset, Finset.mul_sum]
  · have hbi : increasingTuplesUpTo m (r + m) =
        (Finset.Icc m (r + m)).biUnion (strictIncTuples m) := by
      ext γ; simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_strictIncTuples_iff,
        mem_increasingTuplesUpTo_iff]
      refine ⟨fun ⟨hsm, hb⟩ ↦ ?_, fun ⟨i, ⟨_, hi2⟩, hsm, hb, _⟩ ↦
        ⟨hsm, fun j ↦ ⟨(hb j).1, (hb j).2.trans hi2⟩⟩⟩
      set i₀ := γ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      have hi₀_ge : m ≤ i₀ := by
        have h0 := (hb ⟨0, hm⟩).1
        have hgap : ∀ k (hk : k < m), γ ⟨0, hm⟩ + k ≤ γ ⟨k, hk⟩ := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hk' : k < m := Nat.lt_of_succ_lt hk
            have hst : γ ⟨k, hk'⟩ < γ ⟨k + 1, hk⟩ := hsm (by simp)
            have := ih hk'; omega
        have := hgap (m - 1) (Nat.sub_lt hm Nat.zero_lt_one)
        dsimp only [i₀]; omega
      exact ⟨i₀, ⟨hi₀_ge, (hb _).2⟩, hsm,
        fun j ↦ ⟨(hb j).1, hsm.monotone (show j ≤ ⟨m - 1, _⟩ by simp [Fin.le_def]; omega)⟩,
        fun _ ↦ rfl⟩
    have hdisj : (Finset.Icc m (r + m) : Set ℕ).PairwiseDisjoint (strictIncTuples m) := by
      intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro γ h1 h2
      exact hne (((mem_strictIncTuples_iff.mp h1).2.2 hm).symm.trans
        ((mem_strictIncTuples_iff.mp h2).2.2 hm))
    rw [hbi, Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : m ≤ i := (Finset.mem_Icc.mp hi).1
    rw [dite_eq_left him]
    have hinner : ∑ γ ∈ strictIncTuples m i,
        PowerSeries.X ^ (s * wmaj rem) *
          (if h : StrictMono γ ∧ ∀ j, 1 ≤ γ j then
            coeffRC r c (((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) ^ dDotGamma rem γ *
              bracketSeries s m (γ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) A)
          else 0) =
        (((PowerSeries.X : PowerSeries A) ^ s) ^ wmaj rem *
          ∑ γ ∈ strictIncTuples m i, ((PowerSeries.X : PowerSeries A) ^ s) ^ dDotGamma rem γ) *
          coeffRC r c (bracketSeries s m i A) := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hγ' := mem_strictIncTuples_iff.mp hγ
      rw [dite_eq_left ⟨hγ'.1, fun j ↦ (hγ'.2.1 j).1⟩, hγ'.2.2 hm, ← pow_mul (MvPowerSeries.X 0),
        coeffRC_X_zero_pow_mul, pow_mul, pow_mul, mul_assoc]
    rw [hinner, pow_wmaj_mul_sum_dDotGamma_eq_qBinom _ hm hlen him]
    have hrew : ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) ^ (m.choose 2 + (i - m)) *
        qBinom (MvPowerSeries.X 0 ^ s) (i - 1) (m - 1) * bracketSeries s m i A =
        liftQ (((PowerSeries.X : PowerSeries A) ^ s) ^ (m.choose 2 + (i - m)) *
          qBinom ((PowerSeries.X : PowerSeries A) ^ s) (i - 1) (m - 1)) *
          bracketSeries s m i A := by rw [map_mul, liftQ_qBinom_pow, map_pow, map_pow, liftQ_X]
    rw [hrew, coeffRC_liftQ_mul]
  · intro i hi; rw [mem_subIccFinset_iff] at hi
    exact coeffRC_theogen_term_eq_zero_of_lt _ (by omega)
  · intro γ hγ; rw [mem_subIncFinset_iff] at hγ
    rw [← pow_mul, coeffRC_X_zero_pow_mul]
    have hgt : r + m < γ.1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := by
      by_contra! hle
      exact hγ fun j ↦ (γ.2.1.monotone (show j ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ by
        simp [Fin.le_def]; omega)).trans hle
    rw [coeffRC_bracketSeries_eq_zero_of_lt hgt, mul_zero]

/-- `Theorem \ref{theogen}` (uncleared form using `wmaj rem ≤ m.choose 2`):
`partSeries s rem A = q ^ rem.sum * Q ^ (m.choose 2 - wmaj rem) * ∑_{i ≥ m} ...`. -/
theorem partSeries_eq_theogen {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (A : Type*) [CommSemiring A] :
    let q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0
    let Q : MvPowerSeries (Fin 3) A := q ^ s
    partSeries s rem A =
      q ^ rem.sum * Q ^ (m.choose 2 - wmaj rem) *
        formalSum fun i : {i : ℕ // m ≤ i} ↦
          Q ^ (i.1 - m) * qBinom Q (i.1 - 1) (m - 1) * bracketSeries s m i.1 A := by
  intro q Q
  have hwmaj : wmaj rem ≤ m.choose 2 := hlen ▸ wmaj_le_choose_two rem
  apply X_pow_mul_injective (0 : Fin 3) (s * wmaj rem)
  dsimp only [q, Q]
  rw [pow_mul (MvPowerSeries.X 0) s (wmaj rem), pow_wmaj_mul_partSeries_eq hs hm hlen hrem A]
  have hp : ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) ^ wmaj rem *
      (MvPowerSeries.X 0 ^ s) ^ (m.choose 2 - wmaj rem) =
      (MvPowerSeries.X 0 ^ s) ^ m.choose 2 := by rw [← pow_add, Nat.add_sub_of_le hwmaj]
  rw [show ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) ^ wmaj rem *
      (MvPowerSeries.X 0 ^ rem.sum * (MvPowerSeries.X 0 ^ s) ^ (m.choose 2 - wmaj rem) *
        formalSum fun i : {i : ℕ // m ≤ i} ↦
          (MvPowerSeries.X 0 ^ s) ^ (i.1 - m) * qBinom (MvPowerSeries.X 0 ^ s) (i.1 - 1) (m - 1) *
            bracketSeries s m i.1 A) =
      MvPowerSeries.X 0 ^ rem.sum *
        (((MvPowerSeries.X 0 ^ s) ^ wmaj rem * (MvPowerSeries.X 0 ^ s) ^ (m.choose 2 - wmaj rem)) *
          formalSum fun i : {i : ℕ // m ≤ i} ↦
            (MvPowerSeries.X 0 ^ s) ^ (i.1 - m) *
              qBinom (MvPowerSeries.X 0 ^ s) (i.1 - 1) (m - 1) * bracketSeries s m i.1 A) by ring,
    hp]
  congr 1; refine ext_coeffRC fun r c ↦ ?_
  rw [← pow_mul, coeffRC_X_zero_pow_mul, coeffRC_formalSum_eq_sum r c _ (subIccFinset m (r + m)),
    coeffRC_formalSum_eq_sum r c _ (subIccFinset m (r + m)), sum_subIccFinset, sum_subIccFinset,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : m ≤ i := (Finset.mem_Icc.mp hi).1
    rw [dite_eq_left him, dite_eq_left him]
    have hrew1 : ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) ^ (m.choose 2 + (i - m)) *
        qBinom (MvPowerSeries.X 0 ^ s) (i - 1) (m - 1) * bracketSeries s m i A =
        MvPowerSeries.X 0 ^ (s * m.choose 2) *
          ((MvPowerSeries.X 0 ^ s) ^ (i - m) * qBinom (MvPowerSeries.X 0 ^ s) (i - 1) (m - 1) *
            bracketSeries s m i A) := by rw [pow_add, pow_mul]; ring
    rw [hrew1, coeffRC_X_zero_pow_mul]
  · intro i hi; rw [mem_subIccFinset_iff] at hi
    exact coeffRC_theogen_term_eq_zero_of_lt _ (by omega)
  · intro i hi; rw [mem_subIccFinset_iff] at hi
    exact coeffRC_theogen_term_eq_zero_of_lt _ (by omega)

end Papers.arxiv_2407_16043
