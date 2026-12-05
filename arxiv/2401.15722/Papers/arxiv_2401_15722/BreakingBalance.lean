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

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2401_15722.Defs
public import Papers.arxiv_2401_15722.SubspaceBasisCounts

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobiusExt
import PaperLib.Order.MobiusInversion.SubsetInclusion
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2401_15722.AverageExpectation
import Papers.arxiv_2401_15722.GeneralFormulas
import Papers.arxiv_2401_15722.ProjectiveHyperplanes

/-!
# Breaking the Balance of Recovery-Balanced Codes

Formalization of Section  (`L1414–1979`) of Gruica, Bar-Lev, Ravagnani, and
Yaakobi (*A Combinatorial Perspective on Random Access Efficiency for DNA Storage*,
`arXiv:2401.15722`):

## Main declarations

- `splitEmbedding`, `splitEmbedding_def`, `splitEmbedding_symm_inl`, `splitEmbedding_symm_inr`,
  `extendSystematicMatrix`, `extendSystematicMatrix_def` (`\ref{not:extmds}`).
- `expTau_extendIdentity_of_isMDS`, `TMax_extendIdentity_of_isMDS`,
  `TMax_extendSystematicMatrix_of_isMDS`: closed formulas for perturbed MDS codes
  (`\ref{prop:extmds}`).
- `simplexPerturbV1`, `simplexPerturbV1_def`, `simplexPerturbV2`, `simplexPerturbV2_def`,
  `simplexPerturbUnrep`, `simplexPerturbUnrep_def`, `expTau_extendIdentity_simplexCode_eq`,
  `TMax_extendIdentity_simplexCode_eq`, `TMax_extendIdentity_simplexCode_closed`,
  `TMax_extendSystematicMatrix_simplexCode_eq`: repaired formulas for perturbed `q`-ary simplex
  codes (`\ref{thm:extsim}`, restoring `1 / ((N - 1).choose s : ℝ)`).
- `simplexTwoThreeGen`, `simplexTwoThreeGen_def`, `simplexTwoThreeGen_apply`,
  `isSystematic_simplexTwoThreeGen`, `isGeneratorMatrix_simplexTwoThreeGen`,
  `TMax_extendSystematicMatrix_simplexTwoThreeGen`, `simplexPerturbUnrep_two_two_two_five`,
  `TMax_extendSystematicMatrix_simplexTwoThreeGen_ne_unrep`: `[3, 2]_2` counterexample at `x = 2`
  verifying `TMax = 23 / 12` against the un-normalized printed formula `-175 / 12 < 0`.

## Source correspondence

- `main.tex` (`arXiv:2401.15722`):
  -  (L1427–1429): `extendIdentity`, `extendSystematicMatrix`.
  -  (L1439–1503): `expTau_extendIdentity_of_isMDS`,
    `TMax_extendIdentity_of_isMDS`, `TMax_extendSystematicMatrix_of_isMDS`.
  -  (L1844–1979): `simplexPerturbV1`, `simplexPerturbV2`,
    `expTau_extendIdentity_simplexCode_eq`, `TMax_extendIdentity_simplexCode_eq`,
    `TMax_extendIdentity_simplexCode_closed`, `TMax_extendSystematicMatrix_simplexCode_eq`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem  (missing
`1 / binom(N-1, s)` denominator inside the `s`-sum, witnessed by `simplexTwoThreeGen` at
`q = 2, k = 2, x = 2`).
-/

public section

namespace Papers.arxiv_2401_15722

section SystematicExtensionHelpers

/-- Splitting equivalence `β ≃ α ⊕ { b : β // b ∉ Set.range e }` induced by `e : α ↪ β`. -/
noncomputable def splitEmbedding {α β : Type*} (e : α ↪ β) :
    β ≃ α ⊕ { b : β // b ∉ Set.range e } where
  toFun b := @dite (α ⊕ { b : β // b ∉ Set.range e }) (b ∈ Set.range e)
    (Classical.propDecidable _) (fun hb ↦ Sum.inl hb.choose) (fun hb ↦ Sum.inr ⟨b, hb⟩)
  invFun := Sum.elim e Subtype.val
  left_inv b := by
    dsimp only
    split_ifs with hb
    · exact hb.choose_spec
    · rfl
  right_inv x := by
    rcases x with a | ⟨b, hb⟩ <;> dsimp only [Sum.elim]
    · split_ifs with ha
      · exact congrArg Sum.inl (e.injective ha.choose_spec)
      · exact False.elim (ha ⟨a, rfl⟩)
    · simp [hb]

/-- Definitional pointwise evaluation of `splitEmbedding`. -/
theorem splitEmbedding_def {α β : Type*} (e : α ↪ β) (b : β) :
    splitEmbedding e b =
      @dite (α ⊕ { b : β // b ∉ Set.range e }) (b ∈ Set.range e)
        (Classical.propDecidable _) (fun hb ↦ Sum.inl hb.choose) (fun hb ↦ Sum.inr ⟨b, hb⟩) := by
  rw [splitEmbedding]; rfl

/-- Applying `(splitEmbedding e).symm` to `Sum.inl a` yields `e a`. -/
@[simp]
theorem splitEmbedding_symm_inl {α β : Type*} (e : α ↪ β) (a : α) :
    (splitEmbedding e).symm (.inl a) = e a := by
  rw [splitEmbedding]; rfl

/-- Applying `(splitEmbedding e).symm` to `Sum.inr b` yields `b.1`. -/
@[simp]
theorem splitEmbedding_symm_inr {α β : Type*} (e : α ↪ β)
    (b : { b : β // b ∉ Set.range e }) :
    (splitEmbedding e).symm (.inr b) = b.1 := by
  rw [splitEmbedding]; rfl

/-- Appending `x - 1` extra identity matrices to a systematic `k × n` matrix `G` (`k ≤ n`)
via `Fin n ≃ Fin k ⊕ Fin (n - k)`. -/
noncomputable def extendSystematicMatrix {F : Type*} [Zero F] [One F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hkn : k ≤ n) (x : ℕ) :
    Matrix (Fin k) ((Fin x × Fin k) ⊕ Fin (n - k)) F :=
  extendIdentity (G.submatrix id (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn)))) x

/-- Definitional expansion of `extendSystematicMatrix`. -/
theorem extendSystematicMatrix_def {F : Type*} [Zero F] [One F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hkn : k ≤ n) (x : ℕ) :
    extendSystematicMatrix G hkn x =
      extendIdentity
        (G.submatrix id (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn)))) x := by
  rw [extendSystematicMatrix]

end SystematicExtensionHelpers

section PerturbedMDS

private noncomputable def projColMDS {k x : ℕ} {τ : Type*} :
    (Fin x × Fin k) ⊕ τ → Fin k ⊕ τ :=
  Sum.elim (fun p ↦ Sum.inl p.2) Sum.inr

private lemma extendIdentity_col_eq_projColMDS {F : Type*} [Zero F] [One F] {k x : ℕ} {τ : Type*}
    {G : Matrix (Fin k) (Fin k ⊕ τ) F} (hsys : IsSystematicOn G Function.Embedding.inl)
    (c : (Fin x × Fin k) ⊕ τ) :
    (extendIdentity G x).col c = G.col (projColMDS c) := by
  rcases c with ⟨a, j⟩ | t
  · rw [extendIdentity_col_inl, projColMDS, Sum.elim_inl]
    exact (col_eq_stdBasisVec_of_isSystematicOn hsys j).symm
  · rw [extendIdentity_col_inr, projColMDS, Sum.elim_inr]

private lemma mds_col_linearIndepOn_le {F τ : Type*} [Field F] [DecidableEq F] [Fintype τ]
    {k : ℕ} {C : TauCeti.LinearCode F (Fin k ⊕ τ)} (hMDS : TauCeti.IsMDS C)
    {G : Matrix (Fin k) (Fin k ⊕ τ) F} (hG : C.IsGeneratorMatrix G)
    (hsys : IsSystematicOn G Function.Embedding.inl)
    {T : Finset (Fin k ⊕ τ)} (hT : T.card ≤ k) :
    LinearIndepOn F G.col (T : Set (Fin k ⊕ τ)) := by
  have hli := linearIndependent_row_of_isSystematicOn hsys
  have hdim : Module.finrank F C = k := by
    simpa using (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      hG hli).symm
  obtain ⟨U, hTU, hUcard⟩ := Finset.exists_superset_card_eq hT (by simp : k ≤ Fintype.card _)
  have hiff := TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    hMDS.ne_bot hG hli
  rw [hdim] at hiff
  exact (hiff.mp hMDS (U : Set (Fin k ⊕ τ))
    (by simpa only [Set.ncard_coe_finset] using hUcard)).mono (Finset.coe_subset.mpr hTU)

private lemma card_image_col_eq_card_image_proj {F τ : Type*} [Field F] [DecidableEq F]
    [DecidableEq τ] [Fintype τ] {k x : ℕ} (hk2 : 2 ≤ k) {C : TauCeti.LinearCode F (Fin k ⊕ τ)}
    (hMDS : TauCeti.IsMDS C) {G : Matrix (Fin k) (Fin k ⊕ τ) F} (hG : C.IsGeneratorMatrix G)
    (hsys : IsSystematicOn G Function.Embedding.inl) (S : Finset ((Fin x × Fin k) ⊕ τ)) :
    (S.image (extendIdentity G x).col).card = (S.image projColMDS).card := by
  have hinj : Function.Injective G.col := by
    classical
    intro u v huv
    by_contra hne
    have hli := mds_col_linearIndepOn_le hMDS hG hsys (T := {u, v})
      (by rw [Finset.card_pair hne]; exact hk2)
    exact hne (hli.injOn (by simp) (by simp) huv)
  have heq : S.image (extendIdentity G x).col = (S.image projColMDS).image G.col := by
    ext v; simp only [Finset.mem_image]; constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨projColMDS c, ⟨c, hc, rfl⟩, (extendIdentity_col_eq_projColMDS hsys c).symm⟩
    · rintro ⟨u, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, extendIdentity_col_eq_projColMDS hsys c⟩
  rw [heq, Finset.card_image_of_injective _ hinj]

private lemma mem_spanCols_extendIdentity_of_isMDS_iff {F τ : Type*} [Field F] [DecidableEq F]
    [Fintype τ] {k x : ℕ} (hk : 1 ≤ k) {C : TauCeti.LinearCode F (Fin k ⊕ τ)}
    (hMDS : TauCeti.IsMDS C) {G : Matrix (Fin k) (Fin k ⊕ τ) F} (hG : C.IsGeneratorMatrix G)
    (hsys : IsSystematicOn G Function.Embedding.inl) (i : Fin k)
    (S : Finset ((Fin x × Fin k) ⊕ τ)) :
    stdBasisVec (Fin k) F i ∈ spanCols (extendIdentity G x) (S : Set ((Fin x × Fin k) ⊕ τ)) ↔
      (∃ a : Fin x, .inl (a, i) ∈ S) ∨ k ≤ (S.image (extendIdentity G x).col).card := by
  classical
  have hspan_eq : spanCols (extendIdentity G x) (S : Set ((Fin x × Fin k) ⊕ τ)) =
      spanCols G (S.image projColMDS : Set (Fin k ⊕ τ)) := by
    rw [spanCols_def, spanCols_def]; congr 1; ext v
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]; constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨projColMDS c, ⟨c, hc, rfl⟩, (extendIdentity_col_eq_projColMDS hsys c).symm⟩
    · rintro ⟨u, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, extendIdentity_col_eq_projColMDS hsys c⟩
  constructor
  · intro hmem
    by_cases hhit : ∃ a : Fin x, .inl (a, i) ∈ S
    · exact Or.inl hhit
    · right; rcases eq_or_lt_of_le hk with rfl | hk2
      · by_contra hlt
        have hlt' : (S.image (extendIdentity G x).col).card = 0 := by omega
        have hS0 : S = ∅ := Finset.image_eq_empty.mp (Finset.card_eq_zero.mp hlt')
        rw [hS0, Finset.coe_empty, spanCols_empty, Submodule.mem_bot] at hmem
        exact stdBasisVec_ne_zero (Fin 1) F i hmem
      · by_contra hlt
        rw [not_le, card_image_col_eq_card_image_proj hk2 hMDS hG hsys] at hlt
        have hi_not : Sum.inl i ∉ S.image projColMDS := by
          intro hmem_img; obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hmem_img
          rcases c with ⟨a, j⟩ | t
          · rw [projColMDS, Sum.elim_inl, Sum.inl.injEq] at hce
            exact hhit ⟨a, hce ▸ hc⟩
          · simp [projColMDS] at hce
        have hTli := mds_col_linearIndepOn_le hMDS hG hsys
          (T := insert (Sum.inl i) (S.image projColMDS))
          (by rw [Finset.card_insert_of_notMem hi_not]; omega)
        rw [Finset.coe_insert] at hTli
        have hnotMem := hTli.notMem_span_image
          (show (⟨Sum.inl i, Set.mem_insert _ _⟩ :
              ↑(insert (Sum.inl i) (S.image projColMDS : Set (Fin k ⊕ τ)))) ∉
            {u | u.1 ∈ (S.image projColMDS : Set (Fin k ⊕ τ))} by simpa using hi_not)
        have hsub : ((fun u : ↑(insert (Sum.inl i) (S.image projColMDS : Set (Fin k ⊕ τ))) ↦
              G.col u.1) '' {u | u.1 ∈ (S.image projColMDS : Set (Fin k ⊕ τ))}) =
            G.col '' (S.image projColMDS : Set (Fin k ⊕ τ)) := by
          ext v; constructor
          · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, Set.mem_insert_of_mem _ ha⟩, ha, rfl⟩
        rw [hsub] at hnotMem; rw [hspan_eq, spanCols_def] at hmem
        exact hnotMem ((col_eq_stdBasisVec_of_isSystematicOn hsys i) ▸ hmem)
  · rintro (⟨a, ha⟩ | hcard)
    · simpa [extendIdentity_col_inl] using col_mem_spanCols (extendIdentity G x) ha
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp
          (by omega : 0 < (S.image (extendIdentity G x).col).card)
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
        have hne : (extendIdentity G x).col c ≠ 0 := by
          rw [extendIdentity_col_eq_projColMDS hsys c]
          exact (linearIndepOn_singleton_iff F).mp
            (by simpa using mds_col_linearIndepOn_le hMDS hG hsys (T := {projColMDS c}) (by simp))
        have htop : spanCols (extendIdentity G x) (S : Set ((Fin x × Fin 1) ⊕ τ)) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hle := Submodule.finrank_le
            (spanCols (extendIdentity G x) (S : Set ((Fin x × Fin 1) ⊕ τ)))
          have hpos := Submodule.finrank_mono
            ((Submodule.span_singleton_le_iff_mem _ _).mpr
              (col_mem_spanCols (extendIdentity G x) hc))
          simp only [Module.finrank_fin_fun, finrank_span_singleton hne] at hle hpos ⊢
          omega
        exact htop ▸ Submodule.mem_top
      · rw [card_image_col_eq_card_image_proj hk2 hMDS hG hsys] at hcard
        obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
        have htop : spanCols G (T : Set (Fin k ⊕ τ)) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [spanCols_def, Set.image_eq_range,
            finrank_span_eq_card (mds_col_linearIndepOn_le hMDS hG hsys hTcard.le),
            Module.finrank_fin_fun]
          simp [hTcard]
        rw [hspan_eq]
        exact spanCols_mono G (Finset.coe_subset.mpr hTS) (htop ▸ Submodule.mem_top)

private lemma count_surj_finx_avoid {x k m a : ℕ} (i : Fin k) (C : Finset (Fin k))
    (hCi : i ∉ C) (hCa : C.card = a) :
    ((((Finset.univ.filter fun p : Fin x × Fin k ↦ p.2 ≠ i).powersetCard (m + a)).filter
        fun A ↦ A.image Prod.snd = C).card : ℝ) =
      ∑ t ∈ Finset.range (a + 1),
        (-1 : ℝ) ^ t * (a.choose t : ℝ) * (((a - t) * x).choose (m + a) : ℝ) := by
  classical
  let 𝒜 : Finset (Fin x × Fin k) := Finset.univ.filter fun p ↦ p.2 ≠ i
  let Φ : Finset (Fin k) → ℝ := fun D ↦
    (((𝒜.powersetCard (m + a)).filter fun A ↦ A.image Prod.snd = D).card : ℝ)
  have hcum : ∀ X ∈ C.powerset, ∑ Y ∈ X.powerset, Φ Y = ((X.card * x).choose (m + a) : ℝ) := by
    intro X hX
    have hXC := Finset.mem_powerset.mp hX
    let S := (𝒜.powersetCard (m + a)).filter fun A ↦ A.image Prod.snd ⊆ X
    have hS_eq : S = (Finset.univ ×ˢ X : Finset (Fin x × Fin k)).powersetCard (m + a) := by
      ext A; simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, 𝒜]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨fun p hp ↦ h3 ⟨p, hp, rfl⟩, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨fun p hp hpi ↦ hCi (hXC (hpi ▸ h1 hp)), h2⟩,
          fun _ ⟨p, hp, hpe⟩ ↦ hpe ▸ h1 hp⟩⟩
    have hmaps : Set.MapsTo (fun A : Finset (Fin x × Fin k) ↦ A.image Prod.snd)
        (S : Set (Finset (Fin x × Fin k))) (X.powerset : Set (Finset (Fin k))) :=
      fun _ hA ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp hA).2
    have hsum : ∑ Y ∈ X.powerset,
        ((𝒜.powersetCard (m + a)).filter fun A ↦ A.image Prod.snd = Y).card =
        (X.card * x).choose (m + a) := by
      rw [← show S.card = (X.card * x).choose (m + a) by
        rw [hS_eq, Finset.card_powersetCard, Finset.card_product, Finset.card_univ,
          Fintype.card_fin, mul_comm], Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun Y hY ↦ congrArg Finset.card (Finset.ext fun A ↦ ?_)
      dsimp only [S]; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2 ▸ Finset.mem_powerset.mp hY⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    dsimp only [Φ]; exact_mod_cast hsum
  have hinv := Finset.sum_powerset_mobius_inversion (R := ℝ) Φ C
  have hswap : ∑ X ∈ C.powerset, (-1 : ℝ) ^ (C.card + X.card) • ∑ Y ∈ X.powerset, Φ Y =
      ∑ X ∈ C.powerset, (-1 : ℝ) ^ (C.card + X.card) * ((X.card * x).choose (m + a) : ℝ) :=
    Finset.sum_congr rfl fun X hX ↦ by rw [smul_eq_mul, hcum X hX]
  rw [hswap] at hinv
  change Φ C = _; rw [← hinv]
  have hbij :
      ∑ X ∈ C.powerset, (-1 : ℝ) ^ (C.card + X.card) * ((X.card * x).choose (m + a) : ℝ) =
        ∑ Z ∈ C.powerset, (-1 : ℝ) ^ Z.card * (((C.card - Z.card) * x).choose (m + a) : ℝ) := by
    refine Finset.sum_bij (fun X _ ↦ C \ X) (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun X₁ h₁ X₂ h₂ h ↦ by
        rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h₁), h,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h₂)])
      (fun Z hZ ↦ ⟨C \ Z, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hZ)⟩) fun X hX ↦ ?_
    have hXC := Finset.mem_powerset.mp hX
    have hXc : X.card ≤ C.card := Finset.card_le_card hXC
    have hZc : (C \ X).card = C.card - X.card := Finset.card_sdiff_of_subset hXC
    have hs : (-1 : ℝ) ^ (C.card + X.card) = (-1 : ℝ) ^ (C \ X).card := by
      rw [hZc, show C.card + X.card = (C.card - X.card) + 2 * X.card by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hs, hZc, Nat.sub_sub_self hXc]
  rw [hbij, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (a + 1)) (g := Finset.card)
    (fun Z hZ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hCa ▸ Finset.card_le_card (Finset.mem_powerset.mp hZ))))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hfilt : C.powerset.filter (fun Z ↦ Z.card = t) = C.powersetCard t := by
    ext Z; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [hfilt]
  have hconst : ∀ Z ∈ C.powersetCard t,
      (-1 : ℝ) ^ Z.card * (((C.card - Z.card) * x).choose (m + a) : ℝ) =
        (-1 : ℝ) ^ t * (((a - t) * x).choose (m + a) : ℝ) := fun Z hZ ↦ by
    rw [(Finset.mem_powersetCard.mp hZ).2, hCa]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hCa, nsmul_eq_mul]
  ring

private lemma card_powersetCard_hit_i {k x s : ℕ} {τ : Type*} [DecidableEq τ] [Fintype τ]
    (i : Fin k) :
    let ι := (Fin x × Fin k) ⊕ τ
    ((((Finset.univ : Finset ι).powersetCard s).filter
        fun S ↦ ∃ a : Fin x, .inl (a, i) ∈ S).card : ℝ) =
      ((x * k + Fintype.card τ).choose s : ℝ) -
        ((x * k + Fintype.card τ - x).choose s : ℝ) := by
  classical
  intro ι
  let iSet : Finset ι := Finset.univ.image (fun a : Fin x ↦ .inl (a, i))
  have hiSet : iSet.card = x := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).1),
      Finset.card_univ, Fintype.card_fin]
  have huniv : (Finset.univ : Finset ι).card = x * k + Fintype.card τ := by simp [ι, mul_comm]
  have hcompl : ((Finset.univ : Finset ι) \ iSet).card = x * k + Fintype.card τ - x := by
    rw [Finset.card_sdiff, Finset.inter_univ, huniv, hiSet]
  have hsp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι).powersetCard s)
    (p := fun S : Finset ι ↦ ∃ a : Fin x, .inl (a, i) ∈ S)
  have hnot : ((Finset.univ : Finset ι).powersetCard s).filter
      (fun S : Finset ι ↦ ¬ ∃ a : Fin x, .inl (a, i) ∈ S) =
      ((Finset.univ : Finset ι) \ iSet).powersetCard s := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_sdiff, Finset.disjoint_right, Finset.mem_image, Finset.mem_univ,
      forall_exists_index, forall_apply_eq_imp_iff, not_exists, iSet]
    exact ⟨fun ⟨hc, hno⟩ ↦ ⟨hno, hc⟩, fun ⟨hno, hc⟩ ↦ ⟨hc, hno⟩⟩
  rw [hnot, Finset.card_powersetCard, Finset.card_powersetCard, huniv, hcompl] at hsp
  have hcast :
      ((((Finset.univ : Finset ι).powersetCard s).filter
          fun S : Finset ι ↦ ∃ a : Fin x, .inl (a, i) ∈ S).card : ℝ) +
        ((x * k + Fintype.card τ - x).choose s : ℝ) =
        ((x * k + Fintype.card τ).choose s : ℝ) := by
    exact_mod_cast hsp
  linarith

private lemma alpha_extendIdentity_of_isMDS_lt {F τ : Type*} [Field F] [DecidableEq F]
    [Fintype τ] {k x s : ℕ} (hk : 1 ≤ k) {C : TauCeti.LinearCode F (Fin k ⊕ τ)}
    (hMDS : TauCeti.IsMDS C) {G : Matrix (Fin k) (Fin k ⊕ τ) F} (hG : C.IsGeneratorMatrix G)
    (hsys : IsSystematicOn G Function.Embedding.inl) (i : Fin k) (hsk : s < k) :
    (alpha (extendIdentity G x) i s : ℝ) =
      ((x * k + Fintype.card τ).choose s : ℝ) -
        ((x * k + Fintype.card τ - x).choose s : ℝ) := by
  classical
  rw [alpha_eq_card_finset, ← card_powersetCard_hit_i (k := k) (x := x) (τ := τ) (s := s) i]
  congr 2; ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]; constructor
  · rintro ⟨hSc, hmem⟩
    refine ⟨hSc, ((mem_spanCols_extendIdentity_of_isMDS_iff hk hMDS hG hsys i S).mp
      hmem).resolve_right fun hge ↦ ?_⟩
    have hle := Finset.card_image_le (f := (extendIdentity G x).col) (s := S)
    omega
  · rintro ⟨hSc, hhit⟩
    exact ⟨hSc, (mem_spanCols_extendIdentity_of_isMDS_iff hk hMDS hG hsys i S).mpr (Or.inl hhit)⟩

private lemma alpha_extendIdentity_of_isMDS_ge {F τ : Type*} [Field F] [DecidableEq F]
    [Fintype τ] {k x s : ℕ} (hk : 1 ≤ k) {C : TauCeti.LinearCode F (Fin k ⊕ τ)}
    (hMDS : TauCeti.IsMDS C) {G : Matrix (Fin k) (Fin k ⊕ τ) F} (hG : C.IsGeneratorMatrix G)
    (hsys : IsSystematicOn G Function.Embedding.inl) (i : Fin k) (hks : k ≤ s) :
    (alpha (extendIdentity G x) i s : ℝ) =
      ((x * k + Fintype.card τ).choose s : ℝ) - ((x * k + Fintype.card τ - x).choose s : ℝ) +
        ∑ a ∈ Finset.range k, ((k - 1).choose a : ℝ) *
          ∑ m ∈ Finset.range (s - k + 1), ((Fintype.card τ).choose (s - a - m) : ℝ) *
            ∑ t ∈ Finset.range (a + 1), (-1 : ℝ) ^ t * (a.choose t : ℝ) *
              (((a - t) * x).choose (m + a) : ℝ) := by
  classical
  let ι := (Fin x × Fin k) ⊕ τ
  let P_hit := ((Finset.univ : Finset ι).powersetCard s).filter
    fun S : Finset ι ↦ ∃ a : Fin x, .inl (a, i) ∈ S
  let P_miss := ((Finset.univ : Finset ι).powersetCard s).filter
    fun S : Finset ι ↦ (∀ a : Fin x, .inl (a, i) ∉ S) ∧ k ≤ (S.image (extendIdentity G x).col).card
  have hpart : ((Finset.univ : Finset ι).powersetCard s).filter
      (fun S : Finset ι ↦ stdBasisVec (Fin k) F i ∈ spanCols (extendIdentity G x) (S : Set ι)) =
      P_hit ∪ P_miss := by
    ext S; simp only [P_hit, P_miss, Finset.mem_filter, Finset.mem_union, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    rw [mem_spanCols_extendIdentity_of_isMDS_iff hk hMDS hG hsys i S]; tauto
  have hdisj : Disjoint P_hit P_miss := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    let ⟨a, ha⟩ := (Finset.mem_filter.mp h1).2; (Finset.mem_filter.mp h2).2.1 a ha
  let 𝒜 : Finset (Fin x × Fin k) := Finset.univ.filter fun p ↦ p.2 ≠ i
  let merge : Finset (Fin x × Fin k) × Finset τ → Finset ι := fun p ↦
    p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr, Sum.inr_injective⟩
  let split : Finset ι → Finset (Fin x × Fin k) × Finset τ := fun S ↦
    (Finset.univ.filter fun p ↦ .inl p ∈ S, Finset.univ.filter fun t ↦ .inr t ∈ S)
  have hmerge_card : ∀ A B, (merge (A, B)).card = A.card + B.card := fun A B ↦ by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun c hA hB ↦ by
      rcases Finset.mem_map.mp hA with ⟨p, _, rfl⟩
      rcases Finset.mem_map.mp hB with ⟨t, _, ht⟩
      simp at ht), Finset.card_map, Finset.card_map]
  have hsm : ∀ A B, split (merge (A, B)) = (A, B) := fun A B ↦ by ext x <;> simp [split, merge]
  have hms : ∀ S, merge (split S) = S := fun S ↦ by
    ext c; rcases c with p | t <;> simp [merge, split]
  have hcol_cond : ∀ (A : Finset (Fin x × Fin k)) (B : Finset τ), A ⊆ 𝒜 → A.card + B.card = s →
      (k ≤ ((merge (A, B)).image (extendIdentity G x).col).card ↔
        A.card - (A.image Prod.snd).card ≤ s - k) := by
    intro A B hA hAB
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hA0 : A = ∅ := Finset.subset_empty.mp
        ((by ext p; simp [𝒜, Fin.eq_zero p.2, Fin.eq_zero i] : 𝒜 = ∅) ▸ hA)
      subst hA0
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by simp at hAB; omega : 0 < B.card)
      have hne : ((merge (∅, B)).image (extendIdentity G x).col).Nonempty :=
        ⟨(extendIdentity G x).col (.inr t), Finset.mem_image_of_mem _ (by simp [merge, ht])⟩
      exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ Finset.card_pos.mpr hne⟩
    · have himg : (merge (A, B)).image projColMDS =
          (A.image Prod.snd).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext u; simp only [Finset.mem_image, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, merge, projColMDS]; constructor
        · rintro ⟨c, hc1 | hc2, rfl⟩
          · rcases hc1 with ⟨p, hp, rfl⟩; exact Or.inl ⟨p.2, ⟨p, hp, rfl⟩, rfl⟩
          · rcases hc2 with ⟨t, ht, rfl⟩; exact Or.inr ⟨t, ht, rfl⟩
        · rintro (⟨j, ⟨p, hp, rfl⟩, rfl⟩ | ⟨t, ht, rfl⟩)
          · exact ⟨.inl p, Or.inl ⟨p, hp, rfl⟩, rfl⟩
          · exact ⟨.inr t, Or.inr ⟨t, ht, rfl⟩, rfl⟩
      have hdisj_p : Disjoint ((A.image Prod.snd).map ⟨Sum.inl, Sum.inl_injective⟩)
          (B.map ⟨Sum.inr, Sum.inr_injective⟩) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases Finset.mem_map.mp h1 with ⟨j, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨t, _, ht⟩; simp at ht
      have hcard_col : ((merge (A, B)).image (extendIdentity G x).col).card =
          (A.image Prod.snd).card + B.card := by
        rw [card_image_col_eq_card_image_proj hk2 hMDS hG hsys, himg,
          Finset.card_union_of_disjoint hdisj_p, Finset.card_map, Finset.card_map]
      have hleA : (A.image Prod.snd).card ≤ A.card := Finset.card_image_le
      rw [hcard_col]; omega
  let 𝒮 := (𝒜.powerset ×ˢ (Finset.univ : Finset τ).powerset).filter
    fun p ↦ p.1.card + p.2.card = s ∧ p.1.card - (p.1.image Prod.snd).card ≤ s - k
  have hbij : P_miss.card = 𝒮.card := by
    refine Finset.card_bij (fun S _ ↦ split S) (fun S hS ↦ ?_)
      (fun S₁ _ S₂ _ h ↦ by rw [← hms S₁, h, hms S₂]) (fun p hp ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      have hAsub : (split S).1 ⊆ 𝒜 := fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hqi ↦ hS.2.1 q.1 (by simpa [← hqi] using (Finset.mem_filter.mp hq).2)⟩
      have hAB : (split S).1.card + (split S).2.card = s := by
        rw [← hmerge_card, hms, hS.1.2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hAsub,
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, hAB,
        (hcol_cond _ _ hAsub hAB).mp (by simpa [hms] using hS.2.2)⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      refine ⟨merge p, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [hmerge_card, hp.2.1]⟩, ?_,
        (hcol_cond p.1 p.2 hp.1.1 hp.2.1).mpr hp.2.2⟩, hsm p.1 p.2⟩
      intro a ha
      simp only [merge, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at ha
      rcases ha with ⟨q, hq, hqe⟩ | ⟨t, _, hte⟩
      · exact (Finset.mem_filter.mp (hp.1.1 hq)).2 (by rw [Sum.inl.injEq] at hqe; rw [hqe])
      · simp at hte
  have hmaps_Cm : Set.MapsTo
      (fun p : Finset (Fin x × Fin k) × Finset τ ↦
        (p.1.image Prod.snd, p.1.card - (p.1.image Prod.snd).card))
      (𝒮 : Set (Finset (Fin x × Fin k) × Finset τ))
      (((Finset.univ.erase i).powerset ×ˢ Finset.range (s - k + 1) :
        Finset (Finset (Fin k) × ℕ)) : Set (Finset (Fin k) × ℕ)) := fun p hp ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_range]
    refine ⟨fun j hj ↦ ?_, Nat.lt_succ_of_le hp.2.2⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (hp.1.1 hq)).2, Finset.mem_univ _⟩
  have hfib_Cm : ∀ (C : Finset (Fin k)) (m : ℕ), C ∈ (Finset.univ.erase i).powerset →
      m ∈ Finset.range (s - k + 1) →
      ((𝒮.filter fun p ↦ (p.1.image Prod.snd, p.1.card - (p.1.image Prod.snd).card) =
          (C, m)).card : ℝ) =
        ((Fintype.card τ).choose (s - C.card - m) : ℝ) *
          ∑ t ∈ Finset.range (C.card + 1), (-1 : ℝ) ^ t * (C.card.choose t : ℝ) *
            (((C.card - t) * x).choose (m + C.card) : ℝ) := by
    intro C m hC hm
    rw [Finset.mem_powerset] at hC; rw [Finset.mem_range] at hm
    have hCi : i ∉ C := fun hi ↦ (Finset.mem_erase.mp (hC hi)).1 rfl
    have hCk : C.card ≤ k - 1 := by
      have hle := Finset.card_le_card hC
      rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
    have hfilt : (𝒮.filter fun p ↦ (p.1.image Prod.snd,
          p.1.card - (p.1.image Prod.snd).card) = (C, m)) =
        ((𝒜.powersetCard (m + C.card)).filter fun A ↦ A.image Prod.snd = C) ×ˢ
          ((Finset.univ : Finset τ).powersetCard (s - C.card - m)) := by
      ext ⟨A, B⟩; simp only [𝒮, Prod.mk.injEq, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powerset, Finset.mem_powersetCard, Finset.subset_univ, true_and]; constructor
      · rintro ⟨⟨⟨hAsub, _⟩, hAB, hcol⟩, hCeq, hmeq⟩
        have hleA := Finset.card_image_le (f := Prod.snd) (s := A)
        have himg_card : (A.image Prod.snd).card = C.card := by rw [hCeq]
        refine ⟨⟨⟨hAsub, by omega⟩, hCeq⟩, by omega⟩
      · rintro ⟨⟨⟨hAsub, hAcard⟩, hCeq⟩, hBcard⟩
        have hleA := Finset.card_image_le (f := Prod.snd) (s := A)
        have himg_card : (A.image Prod.snd).card = C.card := by rw [hCeq]
        refine ⟨⟨⟨hAsub, trivial⟩, by omega, by omega⟩, hCeq, by omega⟩
    rw [hfilt, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Nat.cast_mul,
      mul_comm _ ((Fintype.card τ).choose _ : ℝ), count_surj_finx_avoid i C hCi rfl]
  have h𝒮_eq : (𝒮.card : ℝ) = ∑ a ∈ Finset.range k, ((k - 1).choose a : ℝ) *
      ∑ m ∈ Finset.range (s - k + 1), ((Fintype.card τ).choose (s - a - m) : ℝ) *
        ∑ t ∈ Finset.range (a + 1), (-1 : ℝ) ^ t * (a.choose t : ℝ) *
          (((a - t) * x).choose (m + a) : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (t := (Finset.univ.erase i).powerset ×ˢ Finset.range (s - k + 1)) hmaps_Cm,
      Nat.cast_sum, Finset.sum_product]
    have hcon :
        ∑ C ∈ (Finset.univ.erase i).powerset, ∑ m ∈ Finset.range (s - k + 1),
            ((𝒮.filter fun p ↦ (p.1.image Prod.snd,
              p.1.card - (p.1.image Prod.snd).card) = (C, m)).card : ℝ) =
          ∑ C ∈ (Finset.univ.erase i).powerset, ∑ m ∈ Finset.range (s - k + 1),
            ((Fintype.card τ).choose (s - C.card - m) : ℝ) *
              ∑ t ∈ Finset.range (C.card + 1), (-1 : ℝ) ^ t * (C.card.choose t : ℝ) *
                (((C.card - t) * x).choose (m + C.card) : ℝ) :=
      Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun m hm ↦ hfib_Cm C m hC hm
    rw [hcon, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range k) (g := Finset.card)
      (fun C hC ↦ Finset.mem_range.mpr (by
        have hle := Finset.card_le_card (Finset.mem_powerset.mp hC)
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
        omega))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hfiltC : (Finset.univ.erase i).powerset.filter (fun C ↦ C.card = a) =
        (Finset.univ.erase i).powersetCard a := by
      ext C; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    rw [hfiltC, Finset.sum_congr rfl (fun C hC ↦ by rw [(Finset.mem_powersetCard.mp hC).2]),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [alpha_eq_card_finset, hpart, Finset.card_union_of_disjoint hdisj, Nat.cast_add,
    card_powersetCard_hit_i i, hbij, h𝒮_eq]

/-- Theorem `\ref{prop:extmds}` (coordinate form): expected recovery time
`expTau (extendIdentity G x) i` for a systematic MDS generator matrix `G = (I_k | R)` extended
with `x - 1` identity blocks. -/
theorem expTau_extendIdentity_of_isMDS {F τ : Type*} [Field F] [DecidableEq F] [Fintype τ]
    {k x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x) {C : TauCeti.LinearCode F (Fin k ⊕ τ)}
    (hMDS : TauCeti.IsMDS C) {G : Matrix (Fin k) (Fin k ⊕ τ) F}
    (hG : C.IsGeneratorMatrix G) (hsys : IsSystematicOn G Function.Embedding.inl)
    (i : Fin k) :
    (have _ : Nonempty ((Fin x × Fin k) ⊕ τ) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
    let N := x * k + Fintype.card τ
    expTau (extendIdentity G x) i =
      1 + ∑ s ∈ Finset.Ico 1 N, ((N - x).choose s : ℝ) / ((N - 1).choose s : ℝ) -
        ∑ s ∈ Finset.Ico k N, ∑ a ∈ Finset.range k,
          ((k - 1).choose a : ℝ) / ((N - 1).choose s : ℝ) *
            ∑ m ∈ Finset.range (s - k + 1), ((Fintype.card τ).choose (s - a - m) : ℝ) *
              ∑ t ∈ Finset.range (a + 1), (-1 : ℝ) ^ t * (a.choose t : ℝ) *
                (((a - t) * x).choose (m + a) : ℝ)) := by
  dsimp only
  have _ : Nonempty ((Fin x × Fin k) ⊕ τ) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
  let N := x * k + Fintype.card τ
  have hN_pos : 1 ≤ N := by have := Nat.mul_pos hx hk; omega
  have hmem : stdBasisVec (Fin k) F i ∈ spanCols (extendIdentity G x) Set.univ := by
    rw [← extendIdentity_col_inl G x ⟨0, hx⟩ i]
    exact col_mem_spanCols (extendIdentity G x) (Set.mem_univ _)
  rw [expTau_eq_harmonic_sub_sum (extendIdentity G x) hmem, show Nat.card ((Fin x × Fin k) ⊕ τ) = N
    by simp [N, mul_comm]]
  have hterm : ∀ s ∈ Finset.Ico 1 N,
      (alpha (extendIdentity G x) i s : ℝ) / ((N - 1).choose s : ℝ) =
        ((N.choose s : ℝ) - ((N - x).choose s : ℝ)) / ((N - 1).choose s : ℝ) +
          if k ≤ s then
            ∑ a ∈ Finset.range k, ((k - 1).choose a : ℝ) / ((N - 1).choose s : ℝ) *
              ∑ m ∈ Finset.range (s - k + 1), ((Fintype.card τ).choose (s - a - m) : ℝ) *
                ∑ t ∈ Finset.range (a + 1), (-1 : ℝ) ^ t * (a.choose t : ℝ) *
                  (((a - t) * x).choose (m + a) : ℝ)
          else 0 := fun s _ ↦ by
    by_cases hsk : s < k
    · simp only [not_le.mpr hsk, ↓reduceIte, add_zero]
      rw [alpha_extendIdentity_of_isMDS_lt hk hMDS hG hsys i hsk]
    · have hks : k ≤ s := Nat.le_of_not_lt hsk
      simp only [hks, ↓reduceIte]
      rw [alpha_extendIdentity_of_isMDS_ge hk hMDS hG hsys i hks, add_div, Finset.sum_div]
      exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by ring)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hharm : ∑ s ∈ Finset.Ico 1 N, (N.choose s : ℝ) / ((N - 1).choose s : ℝ) =
      (N : ℝ) * (harmonic N : ℝ) - 1 := by
    rw [Finset.sum_Ico_eq_sub _ hN_pos, sum_choose_div_choose_eq_mul_harmonic N]; simp
  have hfirst : ∑ s ∈ Finset.Ico 1 N,
      ((N.choose s : ℝ) - ((N - x).choose s : ℝ)) / ((N - 1).choose s : ℝ) =
      (N : ℝ) * (harmonic N : ℝ) - 1 -
        ∑ s ∈ Finset.Ico 1 N, ((N - x).choose s : ℝ) / ((N - 1).choose s : ℝ) := by
    rw [← hharm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hsecond :
      (∑ s ∈ Finset.Ico 1 N, if k ≤ s then
          ∑ a ∈ Finset.range k, ((k - 1).choose a : ℝ) / ((N - 1).choose s : ℝ) *
            ∑ m ∈ Finset.range (s - k + 1), ((Fintype.card τ).choose (s - a - m) : ℝ) *
              ∑ t ∈ Finset.range (a + 1), (-1 : ℝ) ^ t * (a.choose t : ℝ) *
                (((a - t) * x).choose (m + a) : ℝ) else 0) =
        ∑ s ∈ Finset.Ico k N,
          ∑ a ∈ Finset.range k, ((k - 1).choose a : ℝ) / ((N - 1).choose s : ℝ) *
            ∑ m ∈ Finset.range (s - k + 1), ((Fintype.card τ).choose (s - a - m) : ℝ) *
              ∑ t ∈ Finset.range (a + 1), (-1 : ℝ) ^ t * (a.choose t : ℝ) *
                (((a - t) * x).choose (m + a) : ℝ) := by
    rw [← Finset.sum_filter]; congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hfirst, hsecond]; ring

/-- Theorem `\ref{prop:extmds}`: minimax random-access depth `TMax (extendIdentity G x)` for a
systematic MDS generator matrix `G = (I_k | R)` extended with `x - 1` extra identity blocks. -/
theorem TMax_extendIdentity_of_isMDS {F τ : Type*} [Field F] [DecidableEq F] [Fintype τ]
    {k x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x) {C : TauCeti.LinearCode F (Fin k ⊕ τ)}
    (hMDS : TauCeti.IsMDS C) {G : Matrix (Fin k) (Fin k ⊕ τ) F}
    (hG : C.IsGeneratorMatrix G) (hsys : IsSystematicOn G Function.Embedding.inl) :
    (have _ : Nonempty ((Fin x × Fin k) ⊕ τ) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
    let N := x * k + Fintype.card τ
    TMax (extendIdentity G x) =
      1 + ∑ s ∈ Finset.Ico 1 N, ((N - x).choose s : ℝ) / ((N - 1).choose s : ℝ) -
        ∑ s ∈ Finset.Ico k N, ∑ a ∈ Finset.range k,
          ((k - 1).choose a : ℝ) / ((N - 1).choose s : ℝ) *
            ∑ m ∈ Finset.range (s - k + 1), ((Fintype.card τ).choose (s - a - m) : ℝ) *
              ∑ t ∈ Finset.range (a + 1), (-1 : ℝ) ^ t * (a.choose t : ℝ) *
                (((a - t) * x).choose (m + a) : ℝ)) := by
  dsimp only
  have _ : Nonempty ((Fin x × Fin k) ⊕ τ) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact TMax_eq_of_const fun i ↦ expTau_extendIdentity_of_isMDS hk hx hMDS hG hsys i

/-- Theorem `\ref{prop:extmds}` (`IsSystematic` form): minimax random-access depth for a
systematic `k × n` MDS generator matrix `G` extended with `x - 1` extra identity blocks. -/
theorem TMax_extendSystematicMatrix_of_isMDS {F : Type*} [Field F] [DecidableEq F]
    {k n x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x) {C : TauCeti.LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C) {G : Matrix (Fin k) (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hsys : IsSystematic G) :
    (have _ : Nonempty ((Fin x × Fin k) ⊕ Fin (n - k)) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
    let N := x * k + (n - k)
    TMax (extendSystematicMatrix G hsys.le x) =
      1 + ∑ s ∈ Finset.Ico 1 N, ((N - x).choose s : ℝ) / ((N - 1).choose s : ℝ) -
        ∑ s ∈ Finset.Ico k N, ∑ a ∈ Finset.range k,
          ((k - 1).choose a : ℝ) / ((N - 1).choose s : ℝ) *
            ∑ m ∈ Finset.range (s - k + 1), ((n - k).choose (s - a - m) : ℝ) *
              ∑ t ∈ Finset.range (a + 1), (-1 : ℝ) ^ t * (a.choose t : ℝ) *
                (((a - t) * x).choose (m + a) : ℝ)) := by
  dsimp only
  have _ : Nonempty ((Fin x × Fin k) ⊕ Fin (n - k)) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hsys.le))
  have hC_re : TauCeti.IsMDS (TauCeti.reindex C e) := (TauCeti.isMDS_reindex_iff C e).mpr hMDS
  have hG_re : (TauCeti.reindex C e).IsGeneratorMatrix (G.submatrix id e) := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_submatrix_equiv,
      (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG, TauCeti.reindex_def]
  have hsys_re : IsSystematicOn (G.submatrix id e) Function.Embedding.inl := by
    rw [isSystematicOn_def]; intro i j
    have hej : e (.inl j) = Fin.castLE hsys.le j := by ext; simp [e]
    change G i (e (.inl j)) = _; rw [hej]
    exact (isSystematicOn_def G _).mp hsys.isSystematicOn i j
  rw [extendSystematicMatrix_def]
  have hres := TMax_extendIdentity_of_isMDS hk hx hC_re hG_re hsys_re
  dsimp only at hres
  simpa only [Fintype.card_fin] using hres

end PerturbedMDS

section PerturbedSimplex

/-- Auxiliary alternating Gaussian sum `v_i^1(z)` for subspaces containing `e_i`
(`\ref{thm:extsim}`). -/
def simplexPerturbV1 (q k z : ℕ) : ℤ :=
  ∑ h ∈ Finset.Icc z k,
    (-1 : ℤ) ^ (h - z) * (q : ℤ) ^ ((h - z).choose 2) *
      zqBinom (q : ℤ) (k - z) ((h : ℤ) - z)

/-- Definitional expansion of `simplexPerturbV1`. -/
theorem simplexPerturbV1_def (q k z : ℕ) :
    simplexPerturbV1 q k z =
      ∑ h ∈ Finset.Icc z k,
        (-1 : ℤ) ^ (h - z) * (q : ℤ) ^ ((h - z).choose 2) *
          zqBinom (q : ℤ) (k - z) ((h : ℤ) - z) := by
  rw [simplexPerturbV1]

/-- Auxiliary alternating Gaussian sum `v_i^2(z)` for subspaces not containing `e_i`
(`\ref{thm:extsim}`). -/
def simplexPerturbV2 (q k z : ℕ) : ℤ :=
  ∑ h ∈ Finset.Icc (z + 1) k,
    (-1 : ℤ) ^ (h - z) * (q : ℤ) ^ ((h - z).choose 2) *
      zqBinom (q : ℤ) (k - z - 1) ((h : ℤ) - z - 1)

/-- Definitional expansion of `simplexPerturbV2`. -/
theorem simplexPerturbV2_def (q k z : ℕ) :
    simplexPerturbV2 q k z =
      ∑ h ∈ Finset.Icc (z + 1) k,
        (-1 : ℤ) ^ (h - z) * (q : ℤ) ^ ((h - z).choose 2) *
          zqBinom (q : ℤ) (k - z - 1) ((h : ℤ) - z - 1) := by
  rw [simplexPerturbV2]

/-- Un-normalized printed expression from Theorem `\ref{thm:extsim}` (omitting the
`1 / ((N - 1).choose s : ℝ)` denominator inside the `s`-sum). -/
noncomputable def simplexPerturbUnrep (q k x N : ℕ) : ℝ :=
  (N : ℝ) * (harmonic N : ℝ) -
    ∑ s ∈ Finset.Ico 1 N, ∑ z ∈ Finset.range (k + 1), ∑ ω ∈ Finset.range (k + 1),
      (((((q ^ z - 1) / (q - 1) + (x - 1) * ω).choose s : ℤ) *
        (((k.choose ω : ℤ) * ∑ r ∈ Finset.Icc ω k,
            (-1 : ℤ) ^ (r - ω) * ((k - ω).choose (r - ω) : ℤ) *
              zqBinom (q : ℤ) (k - r) ((z : ℤ) - r)) * simplexPerturbV2 q k z +
          (zChoose (k - 1) ((ω : ℤ) - 1) * ∑ r ∈ Finset.Icc ω k,
              ((k - ω).choose (r - ω) : ℤ) *
                zqBinom (q : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) +
            ((k - 1).choose ω : ℤ) * ∑ r ∈ Finset.Icc (ω + 1) k,
              ((k - ω - 1).choose (r - ω - 1) : ℤ) *
                zqBinom (q : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) +
            ((k - 1).choose ω : ℤ) * ∑ r ∈ Finset.Icc ω (k - 1),
              ((k - 1 - ω).choose (r - ω) : ℤ) *
                zqBinom (q : ℤ) (k - r - 1) ((z : ℤ) - r - 1) * (-1 : ℤ) ^ (r - ω)) *
            (simplexPerturbV1 q k z - simplexPerturbV2 q k z)) : ℤ) : ℝ)

/-- Definitional expansion of `simplexPerturbUnrep`. -/
theorem simplexPerturbUnrep_def (q k x N : ℕ) :
    simplexPerturbUnrep q k x N =
      (N : ℝ) * (harmonic N : ℝ) -
        ∑ s ∈ Finset.Ico 1 N, ∑ z ∈ Finset.range (k + 1), ∑ ω ∈ Finset.range (k + 1),
          (((((q ^ z - 1) / (q - 1) + (x - 1) * ω).choose s : ℤ) *
            (((k.choose ω : ℤ) * ∑ r ∈ Finset.Icc ω k,
                (-1 : ℤ) ^ (r - ω) * ((k - ω).choose (r - ω) : ℤ) *
                  zqBinom (q : ℤ) (k - r) ((z : ℤ) - r)) * simplexPerturbV2 q k z +
              (zChoose (k - 1) ((ω : ℤ) - 1) * ∑ r ∈ Finset.Icc ω k,
                  ((k - ω).choose (r - ω) : ℤ) *
                    zqBinom (q : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) +
                ((k - 1).choose ω : ℤ) * ∑ r ∈ Finset.Icc (ω + 1) k,
                  ((k - ω - 1).choose (r - ω - 1) : ℤ) *
                    zqBinom (q : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) +
                ((k - 1).choose ω : ℤ) * ∑ r ∈ Finset.Icc ω (k - 1),
                  ((k - 1 - ω).choose (r - ω) : ℤ) *
                    zqBinom (q : ℤ) (k - r - 1) ((z : ℤ) - r - 1) * (-1 : ℤ) ^ (r - ω)) *
                (simplexPerturbV1 q k z - simplexPerturbV2 q k z)) : ℤ) : ℝ) := by
  rw [simplexPerturbUnrep]

private lemma card_projectivization_fin (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Nat.card (Projectivization F (Fin k → F)) =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
  have heq : { r : Projectivization F (Fin k → F) // r.rep ∈ (⊤ : Submodule F (Fin k → F)) } ≃
      Projectivization F (Fin k → F) :=
    ⟨Subtype.val, fun r ↦ ⟨r, Submodule.mem_top⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_congr heq, card_proj_mem_submodule (⊤ : Submodule F (Fin k → F)),
    finrank_top, Module.finrank_fin_fun]

private lemma exists_linearEquiv_simplex_col {F : Type*} [Field F] {k : ℕ}
    {G : Matrix (Fin k) (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.simplexCode F (Fin k → F)).IsGeneratorMatrix G)
    {e : Fin k ↪ Projectivization F (Fin k → F)} (hsys : IsSystematicOn G e) :
    ∃ T : (Fin k → F) ≃ₗ[F] (Fin k → F),
      (∀ p : Projectivization F (Fin k → F), G.col p = T p.rep) ∧
        (∀ j : Fin k, T (e j).rep = stdBasisVec (Fin k) F j) := by
  have hrow : ∀ a : Fin k, ∃ φ : Module.Dual F (Fin k → F),
      TauCeti.projectiveEvalLinearMap F (Fin k → F) φ = G.row a := fun a ↦
    (TauCeti.mem_simplexCode F (Fin k → F)).mp
      (((TauCeti.LinearCode.isGeneratorMatrix_def _ G).mp hG) ▸ Matrix.row_mem_generatedBy G a)
  choose φ hφ using hrow
  let L : (Fin k → F) →ₗ[F] (Fin k → F) :=
    ⟨⟨fun v a ↦ φ a v, fun u v ↦ funext fun a ↦ map_add (φ a) u v⟩,
      fun r u ↦ funext fun a ↦ map_smul (φ a) r u⟩
  have hLcol : ∀ p : Projectivization F (Fin k → F), G.col p = L p.rep := fun p ↦ by
    ext a
    have ha := congrFun (hφ a) p
    rw [TauCeti.projectiveEvalLinearMap_apply] at ha
    exact ha.symm
  have hLe : ∀ j : Fin k, L (e j).rep = stdBasisVec (Fin k) F j := fun j ↦ by
    rw [← hLcol (e j), col_eq_stdBasisVec_of_isSystematicOn hsys j]
  have hsurj : Function.Surjective L := fun v ↦ ⟨∑ j : Fin k, v j • (e j).rep, by
    rw [map_sum]; ext i
    simp_rw [map_smul, hLe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_def]
    simp⟩
  exact ⟨LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩,
    hLcol, hLe⟩

private lemma card_col_mem_extendIdentity_simplex {F : Type*} [Field F] [Fintype F]
    {k x : ℕ} (hx : 1 ≤ x) {G : Matrix (Fin k) (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.simplexCode F (Fin k → F)).IsGeneratorMatrix G)
    {e : Fin k ↪ Projectivization F (Fin k → F)} (hsys : IsSystematicOn G e)
    (U : Submodule F (Fin k → F)) :
    Nat.card { c : (Fin x × Fin k) ⊕ { p // p ∉ Set.range e } //
        (extendIdentity (G.submatrix id (splitEmbedding e).symm) x).col c ∈ U } =
      (Fintype.card F ^ Module.finrank F U - 1) / (Fintype.card F - 1) +
        (x - 1) * (stdBasisIndexSet U).card := by
  classical
  let τ := { p : Projectivization F (Fin k → F) // p ∉ Set.range e }
  let G₀ : Matrix (Fin k) (Fin k ⊕ τ) F := G.submatrix id (splitEmbedding e).symm
  have _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have _ : Fintype ((Fin x × Fin k) ⊕ τ) := Fintype.ofFinite _
  obtain ⟨T, hTp, hTe⟩ := exists_linearEquiv_simplex_col hG hsys
  let U' : Submodule F (Fin k → F) := U.comap T.toLinearMap
  have hdimU' : Module.finrank F U' = Module.finrank F U := by
    have hU'_eq : U' = U.map T.symm.toLinearMap := by
      ext v; simp only [U', Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun h ↦ ⟨T v, h, T.symm_apply_apply v⟩,
        fun ⟨w, hw, hwe⟩ ↦ by simpa [← hwe] using hw⟩
    rw [hU'_eq, LinearEquiv.finrank_map_eq]
  let a₀ : Fin x := ⟨0, hx⟩
  let A : Finset ((Fin x × Fin k) ⊕ τ) :=
    Finset.univ.filter fun c ↦ (extendIdentity G₀ x).col c ∈ U
  let isMain : ((Fin x × Fin k) ⊕ τ) → Prop
    | .inl (a, _) => a = a₀
    | .inr _ => True
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) isMain
  have hmain : (A.filter isMain).card =
      (Fintype.card F ^ Module.finrank F U - 1) / (Fintype.card F - 1) := by
    let P_U := (Finset.univ : Finset (Projectivization F (Fin k → F))).filter fun p ↦ p.rep ∈ U'
    have hP : P_U.card = (Fintype.card F ^ Module.finrank F U - 1) / (Fintype.card F - 1) := by
      rw [← Fintype.card_coe P_U, ← Nat.card_eq_fintype_card, Nat.card_congr
        (⟨fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩,
          fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩ : P_U ≃ { p // p.rep ∈ U' }),
        card_proj_mem_submodule U', hdimU']
    rw [← hP]
    refine Finset.card_bij (fun c _ ↦ Sum.elim (fun p ↦ e p.2) Subtype.val c)
      (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ hceq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases c with ⟨a, j⟩ | t
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show T (e j).rep ∈ U by rw [hTe j, ← extendIdentity_col_inl G₀ x a j]; exact hc.1⟩
      · have hcol : (extendIdentity G₀ x).col (.inr t) = T t.1.rep := by
          rw [extendIdentity_col_inr]
          change G.col ((splitEmbedding e).symm (.inr t)) = T t.1.rep
          rw [splitEmbedding_symm_inr, hTp t.1]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show T t.1.rep ∈ U by rw [← hcol]; exact hc.1⟩
    · simp only [Finset.mem_filter] at hc₁ hc₂
      rcases c₁ with ⟨a₁, j₁⟩ | t₁ <;> rcases c₂ with ⟨a₂, j₂⟩ | t₂
      · have ha₁ : a₁ = a₀ := hc₁.2; have ha₂ : a₂ = a₀ := hc₂.2
        subst ha₁; subst ha₂; dsimp only [Sum.elim] at hceq; rw [e.injective hceq]
      · exact False.elim (t₂.2 ⟨j₁, hceq⟩)
      · exact False.elim (t₁.2 ⟨j₂, hceq.symm⟩)
      · exact congrArg Sum.inr (Subtype.ext hceq)
    · rw [Finset.mem_filter] at hp
      by_cases hpr : p ∈ Set.range e
      · obtain ⟨j, hj⟩ := hpr
        refine ⟨.inl (a₀, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, rfl⟩, hj⟩
        rw [extendIdentity_col_inl, ← hTe j, hj]; exact hp.2
      · refine ⟨.inr ⟨p, hpr⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, trivial⟩, rfl⟩
        rw [extendIdentity_col_inr]
        change G.col ((splitEmbedding e).symm (.inr ⟨p, hpr⟩)) ∈ U
        rw [splitEmbedding_symm_inr, hTp p]; exact hp.2
  have hextra : (A.filter fun c ↦ ¬ isMain c).card = (x - 1) * (stdBasisIndexSet U).card := by
    have hbij : ((Finset.univ.erase a₀) ×ˢ stdBasisIndexSet U).card =
        (A.filter fun c ↦ ¬ isMain c).card := by
      refine Finset.card_bij (fun p _ ↦ .inl p) (fun ⟨a, j⟩ hp ↦ ?_) (fun _ _ _ _ h ↦ Sum.inl.inj h)
        (fun c hc ↦ ?_)
      · rw [Finset.mem_product, Finset.mem_erase, mem_stdBasisIndexSet_iff] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [extendIdentity_col_inl]; exact hp.2⟩, hp.1.1⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rcases c with ⟨a, j⟩ | t
        · exact ⟨(a, j), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hc.2, Finset.mem_univ _⟩,
            mem_stdBasisIndexSet_iff.mpr (by simpa [extendIdentity_col_inl] using hc.1)⟩, rfl⟩
        · exact False.elim (hc.2 trivial)
    rw [← hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ a₀),
      Finset.card_univ, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change A.card = _
  rw [← hsplit, hmain, hextra]

private lemma alpha_extendIdentity_simplexCode_eq {F : Type*} [Field F] [Fintype F]
    {k x : ℕ} (hx : 1 ≤ x) {G : Matrix (Fin k) (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.simplexCode F (Fin k → F)).IsGeneratorMatrix G)
    {e : Fin k ↪ Projectivization F (Fin k → F)} (hsys : IsSystematicOn G e)
    (i : Fin k) (s : ℕ) :
    let q := Fintype.card F
    let G₀ : Matrix (Fin k) (Fin k ⊕ { p // p ∉ Set.range e }) F :=
      G.submatrix id (splitEmbedding e).symm
    (alpha (extendIdentity G₀ x) i s : ℤ) =
      ∑ z ∈ Finset.range (k + 1), ∑ ω ∈ Finset.range (k + 1),
        (((q ^ z - 1) / (q - 1) + (x - 1) * ω).choose s : ℤ) *
          ((etaCount F k z ω : ℤ) * simplexPerturbV2 q k z +
            (etaCoordCount F z ω i : ℤ) *
              (simplexPerturbV1 q k z - simplexPerturbV2 q k z)) := by
  classical
  intro q G₀
  let V := Fin k → F
  let ι := (Fin x × Fin k) ⊕ { p : Projectivization F (Fin k → F) // p ∉ Set.range e }
  let Gx := extendIdentity G₀ x
  have _ : Fintype ι := Fintype.ofFinite ι
  let f : Submodule F V → ℤ := fun W ↦
    (((Finset.univ : Finset (Finset ι)).filter
      fun S : Finset ι ↦ S.card = s ∧ spanCols Gx (S : Set ι) = W).card : ℤ)
  let g : Submodule F V → ℤ := fun U ↦
    (((Finset.univ : Finset (Finset ι)).filter
      fun S : Finset ι ↦ S.card = s ∧ spanCols Gx (S : Set ι) ≤ U).card : ℤ)
  have hfg : ∀ U : Submodule F V,
      g U = ∑ᶠ W : Submodule F V, (Set.Iic U).indicator f W := fun U ↦ by
    dsimp only [g, f]; rw [finsum_Iic_submodule_eq]
    exact_mod_cast card_filter_and_eq_sum_eq (fun S : Finset ι ↦ S.card = s)
      (fun S : Finset ι ↦ spanCols Gx (S : Set ι)) (· ≤ U)
  have hg_val : ∀ U : Submodule F V,
      g U = (((q ^ Module.finrank F U - 1) / (q - 1) +
        (x - 1) * (stdBasisIndexSet U).card).choose s : ℤ) := fun U ↦ by
    let A : Finset ι := Finset.univ.filter fun c ↦ Gx.col c ∈ U
    have hfilt : ((Finset.univ : Finset (Finset ι)).filter fun S : Finset ι ↦
          S.card = s ∧ spanCols Gx (S : Set ι) ≤ U) = A.powersetCard s := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_iff, A, spanCols_def, Submodule.span_le]
      exact ⟨fun ⟨hc, hle⟩ ↦ ⟨fun c hcS ↦ hle ⟨c, hcS, rfl⟩, hc⟩,
        fun ⟨hsub, hc⟩ ↦ ⟨hc, fun _ ⟨c, hcS, h⟩ ↦ h ▸ hsub hcS⟩⟩
    have hA : A.card =
        (q ^ Module.finrank F U - 1) / (q - 1) + (x - 1) * (stdBasisIndexSet U).card := by
      have hc := card_col_mem_extendIdentity_simplex hx hG hsys U
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    dsimp only [g]; rw [hfilt, Finset.card_powersetCard, hA]
  have hinv := (Submodule.moebius_lower_inversion_iff f g).mp hfg
  have halpha_sum :
      (alpha Gx i s : ℤ) =
        ∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
          (fun W ↦ stdBasisVec (Fin k) F i ∈ W), f W := by
    rw [alpha_eq_card_finset Gx i s]
    have heq : ((Finset.univ.powersetCard s).filter
          fun S : Finset ι ↦ stdBasisVec (Fin k) F i ∈ spanCols Gx (S : Set ι)) =
        (Finset.univ : Finset (Finset ι)).filter
          fun S : Finset ι ↦ S.card = s ∧ stdBasisVec (Fin k) F i ∈ spanCols Gx (S : Set ι) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and,
        Finset.subset_univ]
    rw [heq]; dsimp only [f]
    exact_mod_cast card_filter_and_eq_sum_eq (fun S : Finset ι ↦ S.card = s)
      (fun S : Finset ι ↦ spanCols Gx (S : Set ι)) (fun W ↦ stdBasisVec (Fin k) F i ∈ W)
  have hswap :
      ∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
          (fun W ↦ stdBasisVec (Fin k) F i ∈ W), f W =
        ∑ U : Submodule F V,
          g U * ∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
            (fun W ↦ U ≤ W ∧ stdBasisVec (Fin k) F i ∈ W),
            Submodule.mobiusCoeff F U W := by
    have hsub : ∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
          (fun W ↦ stdBasisVec (Fin k) F i ∈ W), f W =
        ∑ W : Submodule F V, ∑ U : Submodule F V,
          if stdBasisVec (Fin k) F i ∈ W ∧ U ≤ W then
            Submodule.mobiusCoeff F U W * g U else 0 := by
      simp only [Finset.sum_filter]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      split_ifs with hW
      · rw [hinv W, finsum_Iic_submodule_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        by_cases hU : U ≤ W <;> simp [hW, hU]
      · simp [hW]
    rw [hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    by_cases h1 : stdBasisVec (Fin k) F i ∈ W <;> by_cases h2 : U ≤ W <;>
      simp [h1, h2, mul_comm]
  have hinner : ∀ U : Submodule F V,
      (∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
          (fun W ↦ U ≤ W ∧ stdBasisVec (Fin k) F i ∈ W),
          Submodule.mobiusCoeff F U W) =
        if stdBasisVec (Fin k) F i ∈ U then
          simplexPerturbV1 q k (Module.finrank F U)
        else
          simplexPerturbV2 q k (Module.finrank F U) := fun U ↦ by
    let z := Module.finrank F U
    let 𝒮 : Finset (Submodule F V) :=
      Finset.univ.filter fun W ↦ U ≤ W ∧ stdBasisVec (Fin k) F i ∈ W
    have hdim_le : ∀ W : Submodule F V, Module.finrank F W ≤ k := fun W ↦ by
      simpa [V, Module.finrank_fin_fun] using Submodule.finrank_le W
    have hcon_fn : ∀ h : ℕ,
        (∑ W ∈ 𝒮.filter (fun W : Submodule F V ↦ Module.finrank F W = h),
            Submodule.mobiusCoeff F U W) =
          ((𝒮.filter fun W : Submodule F V ↦ Module.finrank F W = h).card : ℤ) *
            ((-1 : ℤ) ^ (h - z) * (q : ℤ) ^ ((h - z).choose 2)) := fun h ↦ by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      rw [Finset.mem_filter, Finset.mem_filter] at hW
      rw [Submodule.mobiusCoeff_of_le hW.1.2.1, hW.2]
    have hcnt_fn : ∀ h : ℕ,
        ((𝒮.filter fun W : Submodule F V ↦ Module.finrank F W = h).card : ℤ) =
        supContainCount h U i := fun h ↦ by
      rw [supContainCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 2; ext W; simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    by_cases hiU : stdBasisVec (Fin k) F i ∈ U
    · simp only [hiU, ↓reduceIte, simplexPerturbV1_def]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc z k)
        (g := fun W : Submodule F V ↦ Module.finrank F W)
        (fun W hW ↦ Finset.mem_Icc.mpr ⟨Submodule.finrank_mono
          (Finset.mem_filter.mp hW).2.1, hdim_le W⟩)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hcon_fn h, hcnt_fn h, supContainCount_eq]; simp only [hiU, ↓reduceIte]; ring
    · simp only [hiU, ↓reduceIte, simplexPerturbV2_def]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc (z + 1) k)
        (g := fun W : Submodule F V ↦ Module.finrank F W) (fun W hW ↦ by
          have hW' := (Finset.mem_filter.mp hW).2
          have hlt : z < Module.finrank F W := lt_of_le_of_ne (Submodule.finrank_mono hW'.1)
            fun heq ↦ hiU ((Submodule.eq_of_le_of_finrank_eq hW'.1 heq) ▸ hW'.2)
          exact Finset.mem_Icc.mpr ⟨hlt, hdim_le W⟩)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hcon_fn h, hcnt_fn h, supContainCount_eq]; simp only [hiU, ↓reduceIte]; ring
  rw [halpha_sum, hswap]; simp_rw [hinner]
  let φ : Submodule F V → ℕ × ℕ := fun U ↦ (Module.finrank F U, (stdBasisIndexSet U).card)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1) ×ˢ Finset.range (k + 1))
    (g := φ) (fun U _ ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by simpa [V, Module.finrank_fin_fun] using Submodule.finrank_le U)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)))⟩),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
  let ℱ := (Finset.univ : Finset (Submodule F V)).filter fun U ↦ φ U = (z, ω)
  have hcon :
      (∑ U ∈ ℱ, g U * if stdBasisVec (Fin k) F i ∈ U then
          simplexPerturbV1 q k (Module.finrank F U)
        else simplexPerturbV2 q k (Module.finrank F U)) =
        (((q ^ z - 1) / (q - 1) + (x - 1) * ω).choose s : ℤ) *
          ∑ U ∈ ℱ, (simplexPerturbV2 q k z +
            if stdBasisVec (Fin k) F i ∈ U then
              simplexPerturbV1 q k z - simplexPerturbV2 q k z else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hφU := Prod.ext_iff.mp (Finset.mem_filter.mp hU).2
    dsimp only [φ] at hφU
    rw [hg_val U, hφU.1, hφU.2]; split_ifs <;> ring
  have hℱ : (ℱ.card : ℤ) = etaCount F k z ω := by
    rw [etaCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg (Nat.cast : ℕ → ℤ)
      (congrArg Finset.card (Finset.ext fun U ↦ by simp [ℱ, φ, Prod.ext_iff]; tauto))
  have hℱi : ((ℱ.filter fun U ↦ stdBasisVec (Fin k) F i ∈ U).card : ℤ) =
      etaCoordCount F z ω i := by
    rw [etaCoordCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2; ext U; simp only [ℱ, φ, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    tauto
  rw [hcon, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hℱ,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hℱi]

private lemma card_tau_add_k {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (e : Fin k ↪ Projectivization F (Fin k → F)) :
    Nat.card { p : Projectivization F (Fin k → F) // p ∉ Set.range e } + k =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) ∧
      k ≤ (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
  classical
  have _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have _ : Fintype { p : Projectivization F (Fin k → F) // p ∉ Set.range e } :=
    Fintype.ofFinite _
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Projectivization F (Fin k → F)))) (fun p ↦ p ∈ Set.range e)
  have hr : (Finset.univ.filter fun p : Projectivization F (Fin k → F) ↦ p ∈ Set.range e).card =
      k := by
    have himg : Finset.univ.image e =
        Finset.univ.filter fun p : Projectivization F (Fin k → F) ↦ p ∈ Set.range e := by
      ext p; simp [eq_comm]
    rw [← himg, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have hn : (Finset.univ.filter fun p : Projectivization F (Fin k → F) ↦ p ∉ Set.range e).card =
      Nat.card { p : Projectivization F (Fin k → F) // p ∉ Set.range e } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hall : (Finset.univ : Finset (Projectivization F (Fin k → F))).card =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_projectivization_fin]
  rw [hr, hn, hall] at hpart
  exact ⟨by omega, by omega⟩

/-- Repaired Theorem `\ref{thm:extsim}` (coordinate form): expected recovery time
`expTau (extendIdentity G₀ x) i` for a systematic `q`-ary simplex generator matrix extended with
`x - 1` identity blocks, including the `1 / ((N - 1).choose s : ℝ)` normalization omitted in the
printed statement. -/
theorem expTau_extendIdentity_simplexCode_eq {F : Type*} [Field F] [Fintype F]
    {k x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x)
    {G : Matrix (Fin k) (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.simplexCode F (Fin k → F)).IsGeneratorMatrix G)
    {e : Fin k ↪ Projectivization F (Fin k → F)} (hsys : IsSystematicOn G e) (i : Fin k) :
    (let q := Fintype.card F
    let τ := { p : Projectivization F (Fin k → F) // p ∉ Set.range e }
    let G₀ : Matrix (Fin k) (Fin k ⊕ τ) F := G.submatrix id (splitEmbedding e).symm
    let N := x * k + (q ^ k - 1) / (q - 1) - k
    have _ : Nonempty ((Fin x × Fin k) ⊕ τ) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
    expTau (extendIdentity G₀ x) i =
      (N : ℝ) * (harmonic N : ℝ) -
        ∑ s ∈ Finset.Ico 1 N,
          (∑ z ∈ Finset.range (k + 1), ∑ ω ∈ Finset.range (k + 1),
            ((((q ^ z - 1) / (q - 1) + (x - 1) * ω).choose s : ℤ) *
              ((etaCount F k z ω : ℤ) * simplexPerturbV2 q k z +
                (etaCoordCount F z ω i : ℤ) *
                  (simplexPerturbV1 q k z - simplexPerturbV2 q k z)) : ℤ) : ℝ) /
            ((N - 1).choose s : ℝ)) := by
  dsimp only
  have _ : Nonempty ((Fin x × Fin k) ⊕ { p // p ∉ Set.range e }) :=
    ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
  obtain ⟨htau, hk_le⟩ := card_tau_add_k e
  have hN_card :
      Nat.card ((Fin x × Fin k) ⊕ { p : Projectivization F (Fin k → F) // p ∉ Set.range e }) =
        x * k + (Fintype.card F ^ k - 1) / (Fintype.card F - 1) - k := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  have hmem : stdBasisVec (Fin k) F i ∈
      spanCols (extendIdentity (G.submatrix id (splitEmbedding e).symm) x) Set.univ := by
    rw [← extendIdentity_col_inl _ x ⟨0, hx⟩ i]
    exact col_mem_spanCols _ (Set.mem_univ _)
  rw [expTau_eq_harmonic_sub_sum _ hmem, hN_card]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have ha := congrArg (Int.cast : ℤ → ℝ) (alpha_extendIdentity_simplexCode_eq hx hG hsys i s)
  push_cast at ha ⊢; rw [ha]

/-- Repaired Theorem `\ref{thm:extsim}`: minimax random-access depth `TMax (extendIdentity G₀ x)`
for a systematic `q`-ary simplex generator matrix extended with `x - 1` identity blocks. -/
theorem TMax_extendIdentity_simplexCode_eq {F : Type*} [Field F] [Fintype F]
    {k x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x)
    {G : Matrix (Fin k) (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.simplexCode F (Fin k → F)).IsGeneratorMatrix G)
    {e : Fin k ↪ Projectivization F (Fin k → F)} (hsys : IsSystematicOn G e) :
    (let q := Fintype.card F
    let τ := { p : Projectivization F (Fin k → F) // p ∉ Set.range e }
    let G₀ : Matrix (Fin k) (Fin k ⊕ τ) F := G.submatrix id (splitEmbedding e).symm
    let N := x * k + (q ^ k - 1) / (q - 1) - k
    have _ : Nonempty ((Fin x × Fin k) ⊕ τ) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
    TMax (extendIdentity G₀ x) =
      (N : ℝ) * (harmonic N : ℝ) -
        ∑ s ∈ Finset.Ico 1 N,
          (∑ z ∈ Finset.range (k + 1), ∑ ω ∈ Finset.range (k + 1),
            ((((q ^ z - 1) / (q - 1) + (x - 1) * ω).choose s : ℤ) *
              ((etaCount F k z ω : ℤ) * simplexPerturbV2 q k z +
                (etaCoordCount F z ω ⟨0, hk⟩ : ℤ) *
                  (simplexPerturbV1 q k z - simplexPerturbV2 q k z)) : ℤ) : ℝ) /
            ((N - 1).choose s : ℝ)) := by
  dsimp only
  have _ : Nonempty ((Fin x × Fin k) ⊕ { p // p ∉ Set.range e }) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine TMax_eq_of_const fun i ↦ ?_
  have h := expTau_extendIdentity_simplexCode_eq hk hx hG hsys i
  dsimp only at h; rw [h]; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (fun num : ℝ ↦ num / _)
    (Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_)
  rw [etaCoordCount_const z ω i ⟨0, hk⟩]

/-- Repaired Theorem `\ref{thm:extsim}` (explicit closed form): expands `etaCount` and
`etaCoordCount` via `etaCount_eq` and `etaCoordCount_eq` into the explicit Gaussian-binomial
sums of `\ref{thm:extsim}`. -/
theorem TMax_extendIdentity_simplexCode_closed {F : Type*} [Field F] [Fintype F]
    {k x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x)
    {G : Matrix (Fin k) (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.simplexCode F (Fin k → F)).IsGeneratorMatrix G)
    {e : Fin k ↪ Projectivization F (Fin k → F)} (hsys : IsSystematicOn G e) :
    (let q := Fintype.card F
    let τ := { p : Projectivization F (Fin k → F) // p ∉ Set.range e }
    let G₀ : Matrix (Fin k) (Fin k ⊕ τ) F := G.submatrix id (splitEmbedding e).symm
    let N := x * k + (q ^ k - 1) / (q - 1) - k
    have _ : Nonempty ((Fin x × Fin k) ⊕ τ) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
    TMax (extendIdentity G₀ x) =
      (N : ℝ) * (harmonic N : ℝ) -
        ∑ s ∈ Finset.Ico 1 N,
          (∑ z ∈ Finset.range (k + 1), ∑ ω ∈ Finset.range (k + 1),
            ((((q ^ z - 1) / (q - 1) + (x - 1) * ω).choose s : ℤ) *
              (((k.choose ω : ℤ) * ∑ r ∈ Finset.Icc ω k,
                  (-1 : ℤ) ^ (r - ω) * ((k - ω).choose (r - ω) : ℤ) *
                    zqBinom (q : ℤ) (k - r) ((z : ℤ) - r)) * simplexPerturbV2 q k z +
                (zChoose (k - 1) ((ω : ℤ) - 1) * ∑ r ∈ Finset.Icc ω k,
                    ((k - ω).choose (r - ω) : ℤ) *
                      zqBinom (q : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) +
                  ((k - 1).choose ω : ℤ) * ∑ r ∈ Finset.Icc (ω + 1) k,
                    ((k - ω - 1).choose (r - ω - 1) : ℤ) *
                      zqBinom (q : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) +
                  ((k - 1).choose ω : ℤ) * ∑ r ∈ Finset.Icc ω (k - 1),
                    ((k - 1 - ω).choose (r - ω) : ℤ) *
                      zqBinom (q : ℤ) (k - r - 1) ((z : ℤ) - r - 1) * (-1 : ℤ) ^ (r - ω)) *
                  (simplexPerturbV1 q k z - simplexPerturbV2 q k z)) : ℤ) : ℝ) /
            ((N - 1).choose s : ℝ)) := by
  dsimp only
  have h := TMax_extendIdentity_simplexCode_eq hk hx hG hsys
  dsimp only at h; rw [h]; simp_rw [etaCount_eq, etaCoordCount_eq]

/-- Repaired Theorem `\ref{thm:extsim}` (`IsSystematic` form): minimax random-access depth for a
systematic `k × n` simplex generator matrix `G` extended with `x - 1` extra identity blocks. -/
theorem TMax_extendSystematicMatrix_simplexCode_eq {F : Type*} [Field F] [Fintype F]
    {k n x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x)
    (e : Fin n ≃ Projectivization F (Fin k → F)) {G : Matrix (Fin k) (Fin n) F}
    (hG : (TauCeti.reindex (TauCeti.simplexCode F (Fin k → F)) e).IsGeneratorMatrix G)
    (hsys : IsSystematic G) :
    (let q := Fintype.card F
    let N := x * k + (n - k)
    have _ : Nonempty ((Fin x × Fin k) ⊕ Fin (n - k)) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
    TMax (extendSystematicMatrix G hsys.le x) =
      (N : ℝ) * (harmonic N : ℝ) -
        ∑ s ∈ Finset.Ico 1 N,
          (∑ z ∈ Finset.range (k + 1), ∑ ω ∈ Finset.range (k + 1),
            ((((q ^ z - 1) / (q - 1) + (x - 1) * ω).choose s : ℤ) *
              ((etaCount F k z ω : ℤ) * simplexPerturbV2 q k z +
                (etaCoordCount F z ω ⟨0, hk⟩ : ℤ) *
                  (simplexPerturbV1 q k z - simplexPerturbV2 q k z)) : ℤ) : ℝ) /
            ((N - 1).choose s : ℝ)) := by
  dsimp only
  have _ : Nonempty ((Fin x × Fin k) ⊕ Fin (n - k)) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
  let e_emb : Fin k ↪ Projectivization F (Fin k → F) :=
    ⟨fun j ↦ e (Fin.castLE hsys.le j), fun a b h ↦ by simpa [Fin.ext_iff] using e.injective h⟩
  let τ := { p : Projectivization F (Fin k → F) // p ∉ Set.range e_emb }
  let G_proj := G.submatrix id e.symm
  let G₀ := G_proj.submatrix id (splitEmbedding e_emb).symm
  have hG_proj : (TauCeti.simplexCode F (Fin k → F)).IsGeneratorMatrix G_proj := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_submatrix_equiv,
      (TauCeti.LinearCode.isGeneratorMatrix_def _ G).mp hG, ← TauCeti.reindex_def,
      TauCeti.reindex_reindex, Equiv.symm_trans_self, TauCeti.reindex_refl]
  have hsys_proj : IsSystematicOn G_proj e_emb := by
    rw [isSystematicOn_def]; intro i j
    change G i (e.symm (e (Fin.castLE hsys.le j))) = _
    rw [e.symm_apply_apply]; exact (isSystematicOn_def G _).mp hsys.isSystematicOn i j
  let e_fin : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hsys.le))
  have hge : ∀ t : τ, k ≤ (e.symm t.1).1 := fun t ↦ by
    by_contra hlt; apply t.2
    refine ⟨⟨(e.symm t.1).1, Nat.lt_of_not_le hlt⟩, ?_⟩
    have hfin : Fin.castLE hsys.le ⟨(e.symm t.1).1, Nat.lt_of_not_le hlt⟩ = e.symm t.1 := by
      ext; rfl
    change e (Fin.castLE hsys.le ⟨(e.symm t.1).1, Nat.lt_of_not_le hlt⟩) = t.1
    rw [hfin, e.apply_symm_apply]
  let e_tau : Fin (n - k) ≃ τ :=
    { toFun := fun r ↦ ⟨e (e_fin (.inr r)), by
        rintro ⟨j, hj⟩
        have h1 := congrArg Fin.val (e.injective hj)
        rw [Fin.val_castLE] at h1
        have hj' := j.2
        have hr' : (e_fin (.inr r)).1 = k + r.1 := by simp [e_fin]
        omega⟩
      invFun := fun t ↦ ⟨(e.symm t.1).1 - k, by have := (e.symm t.1).isLt; have := hge t; omega⟩
      left_inv := fun r ↦ by ext; simp [e_fin]
      right_inv := fun t ↦ by
        ext1
        have heq : e_fin (.inr ⟨(e.symm t.1).1 - k, by
            have := (e.symm t.1).isLt; have := hge t; omega⟩) = e.symm t.1 := by
          ext; simp [e_fin, Nat.add_sub_of_le (hge t)]
        dsimp only; rw [heq, e.apply_symm_apply] }
  let E : (Fin x × Fin k) ⊕ Fin (n - k) ≃ (Fin x × Fin k) ⊕ τ :=
    Equiv.sumCongr (Equiv.refl (Fin x × Fin k)) e_tau
  have hmat : extendSystematicMatrix G hsys.le x = (extendIdentity G₀ x).submatrix id E := by
    ext r c; rw [extendSystematicMatrix_def, extendIdentity_def, Matrix.submatrix_apply, id_eq,
      extendIdentity_def]
    rcases c with ⟨a, j⟩ | t
    · simp [E]
    · simp only [E, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, Matrix.submatrix_apply,
        id_eq, G₀, G_proj]
      rw [splitEmbedding_symm_inr]; congr 1
      change e_fin (.inr t) = e.symm (e (e_fin (.inr t)))
      rw [e.symm_apply_apply]
  have _ : Nonempty ((Fin x × Fin k) ⊕ τ) := ⟨.inl (⟨0, hx⟩, ⟨0, hk⟩)⟩
  have hspan : ∀ i : Fin k, stdBasisVec (Fin k) F i ∈ spanCols (extendIdentity G₀ x) Set.univ :=
    fun i ↦ by
      rw [← extendIdentity_col_inl G₀ x ⟨0, hx⟩ i]
      exact col_mem_spanCols _ (Set.mem_univ _)
  have _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have hn : n = (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
    have he := Fintype.card_congr e
    rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_projectivization_fin] at he
  have hN : x * k + (n - k) = x * k + (Fintype.card F ^ k - 1) / (Fintype.card F - 1) - k := by
    have := hsys.le; omega
  rw [hmat, TMax_submatrix_equiv (extendIdentity G₀ x) E hspan]
  have hres := TMax_extendIdentity_simplexCode_eq hk hx hG_proj hsys_proj
  dsimp only at hres; rwa [← hN] at hres

end PerturbedSimplex

section SimplexErratumCounterexample

/-- Concrete `[3, 2]_2` binary simplex code systematic generator matrix `[[1, 0, 1], [0, 1, 1]]`.
-/
def simplexTwoThreeGen : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 = j.1 ∨ j = 2 then 1 else 0

/-- Definitional expansion of `simplexTwoThreeGen`. -/
theorem simplexTwoThreeGen_def :
    simplexTwoThreeGen = Matrix.of fun i j ↦ if i.1 = j.1 ∨ j = 2 then 1 else 0 := by
  rw [simplexTwoThreeGen]

/-- Pointwise evaluation of `simplexTwoThreeGen`. -/
@[simp]
theorem simplexTwoThreeGen_apply (i : Fin 2) (j : Fin 3) :
    simplexTwoThreeGen i j = if i.1 = j.1 ∨ j = 2 then 1 else 0 := by
  rw [simplexTwoThreeGen_def, Matrix.of_apply]

/-- `simplexTwoThreeGen` is systematic on its first two coordinates. -/
theorem isSystematic_simplexTwoThreeGen : IsSystematic simplexTwoThreeGen := by
  rw [isSystematic_def]
  refine ⟨by omega, (isSystematicOn_def _ _).mpr fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff]

private lemma zmod2_proj_mk_rep (v : Fin 2 → ZMod 2) (hv : v ≠ 0) :
    (Projectivization.mk (ZMod 2) v hv).rep = v := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v hv
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hu1 : (u : ZMod 2) = 1 := by
    rcases hz (u : ZMod 2) with h0 | h1
    · exact False.elim (u.ne_zero h0)
    · exact h1
  rw [← hu, Units.smul_def, hu1, one_smul]

private noncomputable def projEquivFinThreeZModTwo :
    Fin 3 ≃ Projectivization (ZMod 2) (Fin 2 → ZMod 2) where
  toFun
    | 0 => Projectivization.mk (ZMod 2) (stdBasisVec (Fin 2) (ZMod 2) 0) (stdBasisVec_ne_zero _ _ _)
    | 1 => Projectivization.mk (ZMod 2) (stdBasisVec (Fin 2) (ZMod 2) 1) (stdBasisVec_ne_zero _ _ _)
    | 2 => Projectivization.mk (ZMod 2) (fun _ ↦ (1 : ZMod 2)) (fun h ↦ by simpa using congrFun h 0)
  invFun p := if p.rep 0 = 1 then (if p.rep 1 = 0 then 0 else 2) else 1
  left_inv i := by
    fin_cases i <;> dsimp only <;> rw [zmod2_proj_mk_rep] <;> simp
  right_inv p := by
    have hmk : ∀ (v : Fin 2 → ZMod 2) (hv : v ≠ 0), p.rep = v →
        Projectivization.mk (ZMod 2) v hv = p := fun v hv h ↦
      ((Projectivization.mk_eq_mk_iff (ZMod 2) v p.rep hv p.rep_ne_zero).mpr
        ⟨1, by simp [h]⟩).trans p.mk_rep
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz (p.rep 0) with h0 | h0 <;> rcases hz (p.rep 1) with h1 | h1
    · exfalso; apply p.rep_ne_zero; ext i; fin_cases i <;> assumption
    · dsimp only; simp only [h0, zero_ne_one, ↓reduceIte]
      exact hmk _ _ (by ext i; fin_cases i <;> simp [h0, h1])
    · dsimp only; simp only [h0, ↓reduceIte, h1]
      exact hmk _ _ (by ext i; fin_cases i <;> simp [h0, h1])
    · dsimp only; simp only [h0, ↓reduceIte, h1, one_ne_zero]
      exact hmk _ _ (by ext i; fin_cases i <;> assumption)

/-- `simplexTwoThreeGen` is a generator matrix of the `[3, 2]_2` projective simplex code under
`projEquivFinThreeZModTwo`. -/
theorem isGeneratorMatrix_simplexTwoThreeGen :
    ∃ e : Fin 3 ≃ Projectivization (ZMod 2) (Fin 2 → ZMod 2),
      (TauCeti.reindex (TauCeti.simplexCode (ZMod 2) (Fin 2 → ZMod 2)) e).IsGeneratorMatrix
        simplexTwoThreeGen := by
  refine ⟨projEquivFinThreeZModTwo, TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mpr ⟨?_, ?_⟩⟩
  · intro w hw
    rw [TauCeti.mem_reindex] at hw; obtain ⟨x, hx, hxw⟩ := hw
    obtain ⟨φ, rfl⟩ := (TauCeti.mem_simplexCode (ZMod 2) (Fin 2 → ZMod 2)).mp hx
    refine ⟨fun i ↦ φ (stdBasisVec (Fin 2) (ZMod 2) i), funext fun j ↦ ?_⟩
    rw [← hxw j, TauCeti.projectiveEvalLinearMap_apply, Matrix.vecMul_eq_sum]
    fin_cases j
    · simp [projEquivFinThreeZModTwo, zmod2_proj_mk_rep, simplexTwoThreeGen_apply]
    · simp [projEquivFinThreeZModTwo, zmod2_proj_mk_rep, simplexTwoThreeGen_apply]
    · have hsum_v : (fun _ : Fin 2 ↦ (1 : ZMod 2)) =
          stdBasisVec (Fin 2) (ZMod 2) 0 + stdBasisVec (Fin 2) (ZMod 2) 1 := by
        ext i; fin_cases i <;> simp [stdBasisVec_def]
      simp [projEquivFinThreeZModTwo, zmod2_proj_mk_rep, hsum_v, map_add, Fin.sum_univ_two,
        simplexTwoThreeGen_apply]
  · intro a
    rw [TauCeti.mem_reindex]
    let φ : Module.Dual (ZMod 2) (Fin 2 → ZMod 2) :=
      ⟨⟨fun v ↦ a 0 * v 0 + a 1 * v 1, fun u v ↦ by simp only [Pi.add_apply]; ring⟩,
        fun r u ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩
    refine ⟨TauCeti.projectiveEvalLinearMap (ZMod 2) (Fin 2 → ZMod 2) φ,
      (TauCeti.mem_simplexCode (ZMod 2) (Fin 2 → ZMod 2)).mpr ⟨φ, rfl⟩, fun j ↦ ?_⟩
    rw [TauCeti.projectiveEvalLinearMap_apply, Matrix.vecMul_eq_sum]
    fin_cases j <;> simp [projEquivFinThreeZModTwo, zmod2_proj_mk_rep, φ, stdBasisVec_def,
      Fin.sum_univ_two, simplexTwoThreeGen_apply]

/-- Extending `simplexTwoThreeGen` with `x = 2` yields minimax depth `23 / 12` (matching
`exIntroMatrix (ZMod 2)`). -/
theorem TMax_extendSystematicMatrix_simplexTwoThreeGen :
    TMax (extendSystematicMatrix simplexTwoThreeGen (by omega) 2) = 23 / 12 := by
  let eq5 : (Fin 2 × Fin 2) ⊕ Fin (3 - 2) ≃ Fin 5 :=
    { toFun := Sum.elim (fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩) (fun _ ↦ 4)
      invFun := fun m ↦ if hm : m.1 < 4 then .inl (⟨m.1 / 2, by omega⟩, ⟨m.1 % 2, by omega⟩)
        else .inr 0
      left_inv := fun c ↦ by rcases c with ⟨a, j⟩ | t <;> [fin_cases a <;> fin_cases j; fin_cases t]
        <;> rfl
      right_inv := fun m ↦ by fin_cases m <;> rfl }
  have hmat : extendSystematicMatrix simplexTwoThreeGen (by omega) 2 =
      (exIntroMatrix (ZMod 2)).submatrix id eq5 := by
    ext r c; rw [extendSystematicMatrix_def, extendIdentity_def, Matrix.submatrix_apply, id_eq]
    rcases c with ⟨a, j⟩ | t
    · fin_cases r <;> fin_cases a <;> fin_cases j <;>
        simp [eq5, stdBasisVec_def, exIntroMatrix_apply]
    · fin_cases r <;> fin_cases t <;>
        simp [eq5, exIntroMatrix_apply, simplexTwoThreeGen_apply, finSumFinEquiv]
  have hspan : ∀ i : Fin 2, stdBasisVec (Fin 2) (ZMod 2) i ∈
      spanCols (exIntroMatrix (ZMod 2)) Set.univ := fun i ↦ by
    fin_cases i
    · exact (stdBasisVec_zero_mem_spanCols_exIntroMatrix_iff (ZMod 2) Set.univ).mpr
        (Or.inl (Set.mem_univ 0))
    · exact (stdBasisVec_one_mem_spanCols_exIntroMatrix_iff (ZMod 2) Set.univ).mpr
        (Or.inl (Set.mem_univ 1))
  rw [hmat, TMax_submatrix_equiv (exIntroMatrix (ZMod 2)) eq5 hspan, TMax_exIntroMatrix (ZMod 2)]

/-- At `q = 2, k = 2, x = 2, N = 5`, the un-normalized printed formula `simplexPerturbUnrep`
evaluates to `-175 / 12 < 0`. -/
theorem simplexPerturbUnrep_two_two_two_five :
    simplexPerturbUnrep 2 2 2 5 = -175 / 12 ∧ simplexPerturbUnrep 2 2 2 5 < 0 := by
  have h5 : (harmonic 5 : ℝ) = 137 / 60 := by simp only [harmonic_succ, harmonic_zero]; norm_num
  rw [simplexPerturbUnrep_def, h5]
  simp_rw [← Int.cast_sum]
  have hsub : ∀ n : ℤ, n = 26 →
      ((5 : ℕ) : ℝ) * (137 / 60 : ℝ) - (n : ℝ) = -175 / 12 ∧
        ((5 : ℕ) : ℝ) * (137 / 60 : ℝ) - (n : ℝ) < 0 := by
    rintro n rfl; norm_num
  refine hsub _ ?_
  simp only [simplexPerturbV1_def, simplexPerturbV2_def, zqBinom_def, zChoose_def]
  decide

/-- Counterexample showing the printed formula `simplexPerturbUnrep` of Theorem `\ref{thm:extsim}`
without the `1 / binom(N-1, s)` denominator disagrees with `TMax`. -/
theorem TMax_extendSystematicMatrix_simplexTwoThreeGen_ne_unrep :
    TMax (extendSystematicMatrix simplexTwoThreeGen (by omega) 2) ≠
      simplexPerturbUnrep 2 2 2 5 := by
  rw [TMax_extendSystematicMatrix_simplexTwoThreeGen, simplexPerturbUnrep_two_two_two_five.1]
  norm_num

end SimplexErratumCounterexample

end Papers.arxiv_2401_15722
