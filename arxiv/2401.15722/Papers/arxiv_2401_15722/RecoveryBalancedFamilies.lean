module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Daniella Bar-Lev, Alberto
   Ravagnani, Eitan Yaakobi, "A Combinatorial Perspective on Random Access Efficiency for DNA
   Storage", arXiv:2401.15722, https://arxiv.org/abs/2401.15722, DOI:
   https://doi.org/10.1109/tit.2025.3623202. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2401_15722.AverageExpectation
public import Papers.arxiv_2401_15722.GeneralFormulas

import Mathlib.Data.Finset.Interval
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring

/-!
# Sufficient Conditions for Recovery Balance and MDS Codes

Formalization of Lemma `\ref{lem:recba}` and Proposition `\ref{prop:fimds}` from Section
`\ref{sec:rec_bal}` (`\subsection{Two sufficient conditions for codes to be recovery balanced}`,
`L1134–1188`) of Gruica, Bar-Lev, Ravagnani, and Yaakobi (`arXiv:2401.15722`):

- Sufficient conditions for recovery balance from column-constant `\widetilde{\alpha}` and
  `\widetilde{\beta}` sequences (`\ref{lem:recba}`), systematic minimax coverage depth, monomial
  rescaling invariance, and induced projective equivalences.
- MDS recovery counts, recovery balance, and `TMax G = finrank F C` (`\ref{prop:fimds}`).

## Main declarations

- Lemma `\ref{lem:recba}`: `isRecoveryBalanced_of_alphaTilde_const`,
  `isRecoveryBalanced_of_betaTilde_const`, `TMax_eq_of_isRecoveryBalanced_isSystematicOn`,
  `isRecoveryBalanced_of_monomial_rescale`, `projEquivOfLinearEquiv`,
  `projEquivOfLinearEquiv_rep`.
- Proposition `\ref{prop:fimds}`: `col_ne_zero_of_isMDS`, `alphaTilde_of_isMDS`,
  `alphaTilde_zero_of_isMDS`, `isRecoveryBalanced_of_isMDS`, `TMax_eq_of_isMDS_isSystematic_re`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15722

section SufficientConditions

private lemma col_eq_zero_of_alphaTilde_one_eq_card {F κ ι : Type*} [Field F] [Fintype ι]
    {G : Matrix κ ι F} {i j : ι} (hi : G.col i = 0)
    (hj : alphaTilde G j 1 = Fintype.card ι) : G.col j = 0 := by
  classical
  rw [alphaTilde_eq_card_finset] at hj
  let P := (Finset.univ : Finset ι).powersetCard 1
  let Q := P.filter fun S : Finset ι ↦ G.col j ∈ spanCols G (S : Set ι)
  have hQeq : Q = P := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ P)
    (by rw [hj]; simp [P, Finset.card_powersetCard])
  have hiQ : ({i} : Finset ι) ∈ Q :=
    hQeq ▸ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩
  have hmem := (Finset.mem_filter.mp hiQ).2
  rw [Finset.coe_singleton, spanCols_singleton, hi, Submodule.span_zero_singleton,
    Submodule.mem_bot] at hmem
  exact hmem

private lemma alphaTilde_one_eq_card_of_col_eq_zero {F κ ι : Type*} [Field F] [Fintype ι]
    {G : Matrix κ ι F} {i : ι} (hi : G.col i = 0) :
    alphaTilde G i 1 = Fintype.card ι := by
  classical
  rw [alphaTilde_eq_card_finset, Finset.filter_eq_self.mpr]
  · simp [Finset.card_powersetCard]
  · intro S _; rw [hi]; exact (spanCols G (S : Set ι)).zero_mem

private lemma col_eq_zero_iff_of_alphaTilde_one_eq {F κ ι : Type*} [Field F] [Finite ι]
    {G : Matrix κ ι F} {i j : ι} (h : alphaTilde G i 1 = alphaTilde G j 1) :
    G.col i = 0 ↔ G.col j = 0 := by
  cases nonempty_fintype ι
  exact ⟨fun hi ↦ col_eq_zero_of_alphaTilde_one_eq_card hi
      (h.symm.trans (alphaTilde_one_eq_card_of_col_eq_zero hi)),
    fun hj ↦ col_eq_zero_of_alphaTilde_one_eq_card hj
      (h.trans (alphaTilde_one_eq_card_of_col_eq_zero hj))⟩

/-- Lemma `\ref{lem:recba}` (i): if the recovery-set counts `alphaTilde G i s` are independent of
the coordinate `i` for all `1 ≤ s < Nat.card ι`, then `C` is recovery balanced. -/
theorem isRecoveryBalanced_of_alphaTilde_const {F κ ι : Type*} [Field F] [Fintype κ]
    [Finite ι] [Nonempty ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G)
    (hconst : ∀ i i' : ι, ∀ s ∈ Finset.Ico 1 (Nat.card ι),
      alphaTilde G i s = alphaTilde G i' s) :
    IsRecoveryBalanced C := by
  rw [isRecoveryBalanced_iff_of_isGeneratorMatrix hG]
  intro i j
  rcases Nat.eq_or_lt_of_le (Nat.card_pos (α := ι)) with h1 | h2
  · have : Subsingleton ι := Finite.card_le_one_iff_subsingleton.mp h1.symm.le
    rw [Subsingleton.elim i j]
  · have hzero : G.col i = 0 ↔ G.col j = 0 := col_eq_zero_iff_of_alphaTilde_one_eq
      (hconst i j 1 (Finset.mem_Ico.mpr ⟨le_rfl, h2⟩))
    by_cases hci : G.col i = 0
    · rw [expTauTilde_def, expTauTilde_def, hci, hzero.mp hci]
    · have hcj : G.col j ≠ 0 := mt hzero.mpr hci
      rw [expTauTilde_eq_harmonic_sub_sum_of_col_ne_zero G hci,
        expTauTilde_eq_harmonic_sub_sum_of_col_ne_zero G hcj]
      congr 1
      exact Finset.sum_congr rfl fun s hs ↦ by rw [hconst i j s hs]

private lemma betaTilde_eq_zero_of_card_lt {F κ ι : Type*} [Semiring F] [Finite ι]
    (G : Matrix κ ι F) (j : ι) {s l : ℕ}
    (hs : Nat.card (minimalRecoverySets G (G.col j)) < s) :
    betaTilde G j s l = 0 := by
  rw [betaTilde_def, betaVec_def, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨S, hSsub, hScard, _⟩ ↦ ?_⟩
  have hle : S.ncard ≤ (minimalRecoverySets G (G.col j)).ncard :=
    Set.ncard_le_ncard hSsub (Set.toFinite _)
  rw [Nat.card_coe_set_eq] at hs
  omega

/-- Lemma `\ref{lem:recba}` (ii): if the minimal-recovery-set union counts `betaTilde G i s l`
are independent of the coordinate `i` for all `s ≥ 1` and `1 ≤ l ≤ Nat.card ι`, then `C` is
recovery balanced. -/
theorem isRecoveryBalanced_of_betaTilde_const {F κ ι : Type*} [Field F] [Fintype κ]
    [Finite ι] [Nonempty ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G)
    (hconst : ∀ i i' : ι, ∀ s l : ℕ, 1 ≤ s → 1 ≤ l → l ≤ Nat.card ι →
      betaTilde G i s l = betaTilde G i' s l) :
    IsRecoveryBalanced C := by
  rw [isRecoveryBalanced_iff_of_isGeneratorMatrix hG]
  intro i j
  rw [expTauTilde_eq_sum_betaTilde G i, expTauTilde_eq_sum_betaTilde G j]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  congr 1
  let Li := Nat.card (minimalRecoverySets G (G.col i))
  let Lj := Nat.card (minimalRecoverySets G (G.col j))
  let M := max Li Lj
  have hext : ∀ k : ι, Nat.card (minimalRecoverySets G (G.col k)) ≤ M →
      ∑ s ∈ Finset.Icc 1 (Nat.card (minimalRecoverySets G (G.col k))),
          (-1 : ℝ) ^ (s + 1) * (betaTilde G k s l : ℝ) =
        ∑ s ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (s + 1) * (betaTilde G k s l : ℝ) := fun k hk ↦
    Finset.sum_subset (Finset.Icc_subset_Icc_right hk) fun s hsM hsk ↦ by
      rw [Finset.mem_Icc] at hsM hsk
      rw [betaTilde_eq_zero_of_card_lt G k (by omega), Nat.cast_zero, mul_zero]
  rw [hext i (le_max_left Li Lj), hext j (le_max_right Li Lj)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  rw [hconst i j s l hs.1 hl.1 hl.2]

/-- General systematic depth formula for recovery-balanced codes: if `C` is recovery balanced and
`G : Matrix κ ι F` is a generator matrix systematic on `e : κ ↪ ι`, then
`TMax G = Fintype.card κ`. -/
theorem TMax_eq_of_isRecoveryBalanced_isSystematicOn {F κ ι : Type*} [Field F] [Fintype κ]
    [Finite ι] [Nonempty ι] {C : TauCeti.LinearCode F ι} (hbal : IsRecoveryBalanced C)
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) {e : κ ↪ ι}
    (hsys : IsSystematicOn G e) :
    TMax G = (Fintype.card κ : ℝ) := by
  by_cases hne : Nonempty κ
  · exact TMax_eq_of_const (expTau_eq_of_isRecoveryBalanced_isSystematicOn hbal hG hsys)
  · have _ : IsEmpty κ := not_nonempty_iff.mp hne
    rw [TMax_def, Set.range_eq_empty (expTau G), Real.sSup_empty, Fintype.card_eq_zero,
      Nat.cast_zero]

/-- Transport of `IsRecoveryBalanced` across a monomial coordinate rescaling `eP : ι ≃ ι'` and
`c : ι → Fˣ`. -/
theorem isRecoveryBalanced_of_monomial_rescale {F ι ι' : Type*} [Field F]
    [Finite ι] [Nonempty ι] [Finite ι'] [Nonempty ι']
    {C : TauCeti.LinearCode F ι} {C' : TauCeti.LinearCode F ι'}
    (eP : ι ≃ ι') (c : ι → Fˣ)
    (hmem : ∀ w : ι → F, w ∈ C ↔ (fun q ↦ (c (eP.symm q) : F)⁻¹ * w (eP.symm q)) ∈ C')
    (hbal : IsRecoveryBalanced C') :
    IsRecoveryBalanced C := by
  let G := canonicalGeneratorMatrix C'
  have hG : C'.IsGeneratorMatrix G := canonicalGeneratorMatrix_isGeneratorMatrix C'
  let G' : Matrix (Fin (Module.finrank F C')) ι F := Matrix.of fun r p ↦ (c p : F) * G r (eP p)
  have hG' : C.IsGeneratorMatrix G' := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
    constructor
    · intro w hw
      obtain ⟨a, ha⟩ := (TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp hG).1 _ ((hmem w).mp hw)
      refine ⟨a, funext fun p ↦ ?_⟩
      have hap := congrFun ha (eP p)
      simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Equiv.symm_apply_apply] at hap
      simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, G', Matrix.of_apply]
      calc ∑ r, a r * ((c p : F) * G r (eP p))
          = (c p : F) * ∑ r, a r * G r (eP p) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (c p : F) * ((c p : F)⁻¹ * w p) := by rw [hap]
        _ = w p := by rw [← mul_assoc, mul_inv_cancel₀ (c p).ne_zero, one_mul]
    · intro a
      rw [hmem]
      have heq :
          (fun q ↦ (c (eP.symm q) : F)⁻¹ * (Matrix.vecMul a G') (eP.symm q)) =
            Matrix.vecMul a G := by
        ext q
        simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Finset.mul_sum, G',
          Matrix.of_apply, Equiv.apply_symm_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        calc (c (eP.symm q) : F)⁻¹ * (a r * ((c (eP.symm q) : F) * G r q))
            = ((c (eP.symm q) : F)⁻¹ * (c (eP.symm q) : F)) * (a r * G r q) := by ring
          _ = a r * G r q := by rw [inv_mul_cancel₀ (c (eP.symm q)).ne_zero, one_mul]
      rw [heq]
      exact (TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp hG).2 a
  rw [isRecoveryBalanced_iff_of_isGeneratorMatrix hG']
  let G'' := G.submatrix id eP
  have hcol : ∀ p : ι, G'.col p = (c p : F) • G''.col p := fun p ↦ by ext r; simp [G', G'']
  have hspan : ∀ S : Set ι, spanCols G' S = spanCols G'' S := fun S ↦ by
    rw [spanCols_def, spanCols_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨p, hp, rfl⟩
      rw [hcol p]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
    · rintro _ ⟨p, hp, rfl⟩
      have hinv : G''.col p = (c p : F)⁻¹ • G'.col p := by
        rw [hcol p, smul_smul, inv_mul_cancel₀ (c p).ne_zero, one_smul]
      rw [hinv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  have hexp : ∀ p : ι, expTauTilde G' p = expTauTilde G'' p := fun p ↦ by
    have hsp_eq : (F ∙ G'.col p) = (F ∙ G''.col p) := by
      rw [hcol p]; exact Submodule.span_singleton_group_smul_eq F (c p) (G''.col p)
    have hrec_eq : recoveryTimeSubspace G' (F ∙ G'.col p) =
        recoveryTimeSubspace G'' (F ∙ G''.col p) := by
      ext ω; simp only [recoveryTimeSubspace_def, hsp_eq, hspan]
    rw [expTauTilde_def, expTauTilde_def, expRecoveryTime_def, expRecoveryTime_def,
      expRecoveryTimeSubspace_def, expRecoveryTimeSubspace_def, hrec_eq]
  intro p q
  rw [hexp p, hexp q, expTauTilde_submatrix_equiv, expTauTilde_submatrix_equiv]
  exact (isRecoveryBalanced_iff_of_isGeneratorMatrix hG).mp hbal (eP p) (eP q)

/-- Bijection between projectivizations induced by a linear equivalence `e : V ≃ₗ[F] W`. -/
noncomputable def projEquivOfLinearEquiv {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) :
    Projectivization F V ≃ Projectivization F W where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
  right_inv q := by
    induction q using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]

/-- Representative scaling relation between `e p.rep` and `(projEquivOfLinearEquiv e p).rep`. -/
theorem projEquivOfLinearEquiv_rep {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (p : Projectivization F V) :
    ∃ u : Fˣ, (u : F) • e p.rep = (projEquivOfLinearEquiv e p).rep := by
  have hmk : projEquivOfLinearEquiv e p =
      Projectivization.mk F (e p.rep) ((map_ne_zero_iff e e.injective).mpr p.rep_ne_zero) := by
    conv_lhs => rw [← p.mk_rep]
    rfl
  rw [hmk]
  exact Projectivization.exists_smul_eq_mk_rep F (e p.rep) _

end SufficientConditions

section MDSCodes

private lemma col_ne_zero_of_isMDS_aux {F κ ι : Type*} [Field F] [DecidableEq F] [Fintype κ]
    [Fintype ι] {C : TauCeti.LinearCode F ι} (hMDS : TauCeti.IsMDS C)
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (i : ι) : G.col i ≠ 0 := by
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hkpos : 1 ≤ Module.finrank F C := Module.finrank_pos_iff.mpr hnt
  have hkn : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  obtain ⟨U, hiU, hUcard⟩ :=
    Finset.exists_superset_card_eq (s := ({i} : Finset ι)) (Finset.card_singleton i ▸ hkpos)
      (by simpa using hkn)
  have hUli : LinearIndepOn F G.col (U : Set ι) :=
    ((TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hMDS.ne_bot hG hli).mp hMDS) (U : Set ι) (by simpa [Set.ncard_coe_finset] using hUcard)
  exact (linearIndepOn_singleton_iff F).mp
    (hUli.mono (by simpa only [Finset.coe_singleton] using Finset.coe_subset.mpr hiU))

private lemma alphaTilde_of_isMDS_aux {F κ ι : Type*} [Field F] [DecidableEq F] [Fintype κ]
    [Fintype ι] {C : TauCeti.LinearCode F ι} (hMDS : TauCeti.IsMDS C)
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (i : ι) {s : ℕ} (hs : 1 ≤ s) :
    alphaTilde G i s =
      if s < Module.finrank F C then (Fintype.card ι - 1).choose (s - 1)
      else (Fintype.card ι).choose s := by
  classical
  let k := Module.finrank F C
  have hkn : k ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hdim_κ : Fintype.card κ = k :=
    TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  have hcol_li_le : ∀ T : Finset ι, T.card ≤ k → LinearIndepOn F G.col (T : Set ι) := fun T hT ↦ by
    obtain ⟨U, hTU, hUcard⟩ := Finset.exists_superset_card_eq hT (by simpa using hkn)
    have hiff := TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hMDS.ne_bot hG hli
    exact (hiff.mp hMDS (U : Set ι)
      (by simpa only [Set.ncard_coe_finset] using hUcard)).mono (Finset.coe_subset.mpr hTU)
  rw [alphaTilde_eq_card_finset]
  by_cases hsk : s < k
  · simp only [k] at hsk; simp only [hsk, ↓reduceIte]
    have hmem_iff : ∀ S ∈ Finset.univ.powersetCard s,
        (G.col i ∈ spanCols G (S : Set ι)) ↔ i ∈ S := fun S hS ↦ by
      refine ⟨fun hmem ↦ by_contra fun hiS ↦ ?_, fun hiS ↦ col_mem_spanCols G hiS⟩
      have hTcard : (insert i S).card ≤ k := by
        rw [Finset.card_insert_of_notMem hiS, (Finset.mem_powersetCard.mp hS).2]; omega
      have hTli := hcol_li_le (insert i S) hTcard
      rw [Finset.coe_insert] at hTli
      have hin : (⟨i, Set.mem_insert i (S : Set ι)⟩ : ↑(insert i (S : Set ι))) ∉
          {x : ↑(insert i (S : Set ι)) | x.1 ∈ (S : Set ι)} := by simpa using hiS
      have hnotMem := hTli.notMem_span_image hin
      have hsub : ((fun x : ↑(insert i (S : Set ι)) ↦ G.col x.1) ''
          {x : ↑(insert i (S : Set ι)) | x.1 ∈ (S : Set ι)}) = (G.col '' (S : Set ι)) := by
        ext v; constructor
        · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, Set.mem_insert_of_mem i ha⟩, ha, rfl⟩
      rw [hsub] at hnotMem; rw [spanCols_def] at hmem; exact hnotMem hmem
    refine (Finset.card_bij (t := (Finset.univ.erase i).powersetCard (s - 1))
        (fun S _ ↦ S.erase i) ?_ ?_ ?_).trans ?_
    · intro S hS; rw [Finset.mem_filter] at hS
      have hiS := (hmem_iff S hS.1).mp hS.2
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _, Finset.notMem_erase i S⟩,
        by rw [Finset.card_erase_of_mem hiS, hS.1.2]⟩
    · intro A hA B hB hAB; rw [Finset.mem_filter] at hA hB
      rw [← Finset.insert_erase ((hmem_iff A hA.1).mp hA.2),
        ← Finset.insert_erase ((hmem_iff B hB.1).mp hB.2), hAB]
    · intro T hT; rw [Finset.mem_powersetCard, Finset.subset_erase] at hT
      have hcard : insert i T ∈ Finset.univ.powersetCard s := Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hT.1.2, hT.2]; omega⟩
      exact ⟨insert i T, Finset.mem_filter.mpr
        ⟨hcard, (hmem_iff _ hcard).mpr (Finset.mem_insert_self i T)⟩, Finset.erase_insert hT.1.2⟩
    · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ]
  · simp only [k] at hsk; simp only [hsk, ↓reduceIte]
    have hks : k ≤ s := Nat.le_of_not_lt hsk
    have hfilt :
        (Finset.univ.powersetCard s).filter
            (fun S : Finset ι ↦ G.col i ∈ spanCols G (S : Set ι)) =
          Finset.univ.powersetCard s := by
      rw [Finset.filter_eq_self]
      intro S hS
      obtain ⟨T, hTS, hTcard⟩ :=
        Finset.exists_subset_card_eq ((Finset.mem_powersetCard.mp hS).2 ▸ hks)
      have hspan_top : spanCols G (T : Set ι) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [spanCols_def, Set.image_eq_range, finrank_span_eq_card (hcol_li_le T hTcard.le),
          Module.finrank_fintype_fun_eq_card, hdim_κ]
        simp [hTcard]
      exact spanCols_mono G (Finset.coe_subset.mpr hTS) (hspan_top ▸ Submodule.mem_top)
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ]

/-- Every generator matrix of an MDS code has no zero columns. -/
theorem col_ne_zero_of_isMDS {F κ : Type*} [Field F] [DecidableEq F] [Fintype κ] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C)
    {G : Matrix κ (Fin n) F} (hG : C.IsGeneratorMatrix G) (i : Fin n) : G.col i ≠ 0 := by
  intro h0
  have hmem0 : G.col i ∈ spanCols G (∅ : Set (Fin n)) := by
    rw [h0]
    exact Submodule.zero_mem _
  rw [col_mem_spanCols_iff_of_isGeneratorMatrix hG (canonicalGeneratorMatrix_isGeneratorMatrix C),
    spanCols_def, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hmem0
  exact col_ne_zero_of_isMDS_aux hMDS (canonicalGeneratorMatrix_isGeneratorMatrix C)
    (canonicalGeneratorMatrix_linearIndependent C) i hmem0

/-- Proposition `\ref{prop:fimds}`: for every generator matrix `G` of an MDS code `C` of length
`n` and `1 ≤ s`, `alphaTilde G i s` equals `(n - 1).choose (s - 1)` when `s < finrank F C` and
`n.choose s` when `finrank F C ≤ s`. -/
theorem alphaTilde_of_isMDS {F κ : Type*} [Field F] [DecidableEq F] [Fintype κ] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C)
    {G : Matrix κ (Fin n) F} (hG : C.IsGeneratorMatrix G)
    (i : Fin n) {s : ℕ} (hs : 1 ≤ s) :
    alphaTilde G i s =
      if s < Module.finrank F C then (n - 1).choose (s - 1) else n.choose s := by
  rw [alphaTilde_eq_of_isGeneratorMatrix hG (canonicalGeneratorMatrix_isGeneratorMatrix C)]
  simpa using alphaTilde_of_isMDS_aux hMDS (canonicalGeneratorMatrix_isGeneratorMatrix C)
    (canonicalGeneratorMatrix_linearIndependent C) i hs

/-- At `s = 0`, `alphaTilde G i 0 = 0` for any generator matrix `G` of an MDS code. -/
theorem alphaTilde_zero_of_isMDS {F κ : Type*} [Field F] [DecidableEq F] [Fintype κ] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C)
    {G : Matrix κ (Fin n) F} (hG : C.IsGeneratorMatrix G)
    (i : Fin n) : alphaTilde G i 0 = 0 := by
  rw [alphaTilde_def]
  exact alphaSubspace_zero_of_ne_bot G
    (Submodule.span_singleton_eq_bot.not.mpr (col_ne_zero_of_isMDS hMDS hG i))

/-- Proposition `\ref{prop:fimds}`: every MDS linear code is recovery balanced. -/
theorem isRecoveryBalanced_of_isMDS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    [Nonempty ι] {C : TauCeti.LinearCode F ι} (hMDS : TauCeti.IsMDS C) :
    IsRecoveryBalanced C := by
  refine isRecoveryBalanced_of_alphaTilde_const (canonicalGeneratorMatrix_isGeneratorMatrix C) ?_
  intro i i' s hs
  have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
  rw [alphaTilde_of_isMDS_aux hMDS (canonicalGeneratorMatrix_isGeneratorMatrix C)
      (canonicalGeneratorMatrix_linearIndependent C) i hs1,
    alphaTilde_of_isMDS_aux hMDS (canonicalGeneratorMatrix_isGeneratorMatrix C)
      (canonicalGeneratorMatrix_linearIndependent C) i' hs1]

/-- Proposition `\ref{prop:fimds}`: for any systematic generator matrix `G` of an MDS code `C`,
`TMax G = Module.finrank F C`. -/
theorem TMax_eq_of_isMDS_isSystematic_re {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    [NeZero n] {C : TauCeti.LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C)
    {G : Matrix (Fin k) (Fin n) F} (hG : C.IsGeneratorMatrix G) (hsys : IsSystematic G) :
    TMax G = (Module.finrank F C : ℝ) := by
  have hbal := isRecoveryBalanced_of_isMDS hMDS
  have hdim : k = Module.finrank F C := by
    have hc := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG
      (linearIndependent_row_of_isSystematicOn hsys.isSystematicOn)
    rwa [Fintype.card_fin] at hc
  rw [TMax_eq_of_isRecoveryBalanced_isSystematic hbal hG hsys, hdim]

end MDSCodes

end Papers.arxiv_2401_15722
