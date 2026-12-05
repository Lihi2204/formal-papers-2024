module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pietruszczak, "Different Theories
   of Parts", arXiv:2412.06663, https://arxiv.org/abs/2412.06663, DOI:
   https://doi.org/10.24425/pfns.2023.146786. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.PartialOrder.Mereology.Supplementation
public import Papers.arxiv_2412_06663.SumsAndSuprema

/-!
# Existentially Neutral Theories of Parts

This module formalizes Sections 4.1–4.5 (`sec4`: "Existentially neutral theories of parts") of
Andrzej Pietruszczak, *"Different Theories of Parts"* (`arXiv:2412.06663`), analyzing
supplementation and extensionality principles for a primitive proper parthood relation
`P : U → U → Prop` without postulating unconditional existence of mereological sums. (The
concrete separating models and Section 4 source discrepancies are formalized in
`NeutralSeparation`.)

All definitions and theorems use shared `Mereology` primitives (`PaperLib.Order.Mereology.Basic`
and `Supplementation`) and Mathlib's `IsStrictOrder`.

## Main declarations

- Weak Supplementation (`WSP`, Section 4.1):
  `Papers.arxiv_2412_06663.no_unique_part_of_wsp`,
  `Papers.arxiv_2412_06663.strictOrder_of_wsp_and_trans`,
  `Papers.arxiv_2412_06663.wsp_characterizations`,
  `Papers.arxiv_2412_06663.sumSupAgree_of_wsp`,
  `Papers.arxiv_2412_06663.wsp_iff_sumSupAgree`.
- Strong Supplementation (`SSP`, Section 4.2):
  `Papers.arxiv_2412_06663.ssp_monotone_covering`,
  `Papers.arxiv_2412_06663.crosses_supplementation_of_ssp`,
  `Papers.arxiv_2412_06663.sspOv_iff_sspExt`,
  `Papers.arxiv_2412_06663.ssp_iff_sspOv_and_sspExt`,
  `Papers.arxiv_2412_06663.ingrediens_iff_forall_overlaps_and_exterior`,
  `Papers.arxiv_2412_06663.nonempty_and_isSup_of_isSum_of_ssp`,
  `Papers.arxiv_2412_06663.lesniewskiSumExt_iff_lesniewskiSumOv`,
  `Papers.arxiv_2412_06663.isSum_iff_lesniewskiSumExt_of_ssp`,
  `Papers.arxiv_2412_06663.ssp_iff_forall_lesniewskiSum_imp_isSum`.
- Proper Parts Principle (`PPP`) and extensionality (Sections 4.3–4.4):
  `Papers.arxiv_2412_06663.ppp_of_ssp`,
  `Papers.arxiv_2412_06663.partExtensionality_of_ppp`,
  `Papers.arxiv_2412_06663.uniqueSum_iff_overlapExt_and_exteriorExt`.
- Featured existentially neutral theories (Section 4.5):
  `Papers.arxiv_2412_06663.IsNeutralTheoryOne`, `IsNeutralTheoryTwo`, `IsNeutralTheoryThree`,
  `Papers.arxiv_2412_06663.neutralTheoryOne_equivalents`,
  `Papers.arxiv_2412_06663.neutralTheoryThree_equivalents`,
  `Papers.arxiv_2412_06663.neutralTheory_hierarchy`.

## Source correspondence

- `main.tex` (`arXiv:2412.06663`, Section 4 `sec4`):
  - Section 4.1 (`\eqref{WSP}`, `\eqref{eq:nie-ma-jednej}`, `\eqref{Sum-Sup-id}` `\diamond`):
    `no_unique_part_of_wsp`, `strictOrder_of_wsp_and_trans`, `wsp_characterizations`,
    `sumSupAgree_of_wsp`, `wsp_iff_sumSupAgree` (with `Mereology.SatisfiesWSP.irrefl`,
    `Mereology.SatisfiesWSP.hasExterior`, `Mereology.SatisfiesWSP.noZero`).
  - Section 4.2 (`4.2`, `\eqref{SSP}`, `\eqref{ast}`, `\eqref{SSPov}`, `\eqref{SSPext}`,
    `\eqref{2ast}`, `\eqref{DolarExt}`, `\eqref{DolarOv}`): `ssp_monotone_covering`,
    `crosses_supplementation_of_ssp`, `sspOv_iff_sspExt`, `ssp_iff_sspOv_and_sspExt`,
    `ingrediens_iff_forall_overlaps_and_exterior`, `nonempty_and_isSup_of_isSum_of_ssp`,
    `lesniewskiSumExt_iff_lesniewskiSumOv`, `isSum_iff_lesniewskiSumExt_of_ssp`,
    `ssp_iff_forall_lesniewskiSum_imp_isSum` (with `Mereology.SatisfiesSSP.satisfiesWSP`,
    `Mereology.SatisfiesSSP.hasUniqueSum`, `Mereology.satisfiesSSP_iff_sumSubSup`,
    `Mereology.IsPartSum.lesniewskiSumOv`, `Mereology.SatisfiesSSP.isPartSum_iff_lesniewskiSumOv`).
  - Sections 4.3–4.4 (`\eqref{PPP}`, `\eqref{ext-Ov}`, `\eqref{ext-Ext}`): `ppp_of_ssp`,
    `partExtensionality_of_ppp`, `uniqueSum_iff_overlapExt_and_exteriorExt`.
  - Section 4.5 (`4.5`): `IsNeutralTheoryOne`, `IsNeutralTheoryTwo`, `IsNeutralTheoryThree`,
    `neutralTheoryOne_equivalents`, `neutralTheoryThree_equivalents`, `neutralTheory_hierarchy`.

## Formalization Notes

See `Papers/arxiv_2412_06663/NeutralSeparation.lean` for Section 4 counterexamples (`main.tex:350`
and `main.tex:428`).
-/

public section

namespace Papers.arxiv_2412_06663

open PaperLib.Mereology

section WeakSupplementation

variable {U : Type*}

/-! ### Section 4.1: The Weak Supplementation Principle (`\eqref{WSP}`) -/

/-- Under Weak Supplementation (`\eqref{WSP}`), no object has a unique proper part
(`\eqref{eq:nie-ma-jednej}`). -/
theorem no_unique_part_of_wsp {P : U → U → Prop} (hwsp : SatisfiesWSP P) :
    ∀ x y, P y x → ∃ z, P z x ∧ z ≠ y := by
  rw [satisfiesWSP_def] at hwsp
  intro x y hyx
  rcases hwsp x y hyx with ⟨z, hzx, hzext⟩
  exact ⟨z, hzx, fun hzy ↦ exterior_irrefl P y (hzy ▸ hzext)⟩

/-- Weak Supplementation (`\eqref{WSP}`) together with transitivity (`\eqref{p-PP}`) makes `P` an
asymmetric strict partial order (`IsStrictOrder U P`, `main.tex:350`). -/
theorem strictOrder_of_wsp_and_trans {P : U → U → Prop} (hwsp : SatisfiesWSP P)
    (htr : IsTrans U P) : IsStrictOrder U P ∧ Std.Asymm P :=
  let hspo : IsStrictOrder U P := @IsStrictOrder.mk U P hwsp.irrefl htr
  let _ := hspo
  ⟨hspo, inferInstance⟩

/-- Weak Supplementation (`\eqref{WSP}`) is equivalent to `Std.Irrefl P ∧ HasUniqueSingletonSum P`
(`\eqref{pz-PP}` and `\eqref{sf-Sum}`), and is entailed by `Std.Irrefl P` together with
`HasUniqueSum P` (`\eqref{fun-Sum}`, `main.tex:354–358`). -/
theorem wsp_characterizations (P : U → U → Prop) :
    (SatisfiesWSP P ↔ Std.Irrefl P ∧ HasUniqueSingletonSum P) ∧
      (Std.Irrefl P → HasUniqueSum P → SatisfiesWSP P) := by
  have hiff : SatisfiesWSP P ↔ Std.Irrefl P ∧ HasUniqueSingletonSum P := by
    constructor
    · intro hwsp
      have hirr := hwsp.irrefl
      rw [satisfiesWSP_def] at hwsp
      refine ⟨hirr, (hasUniqueSingletonSum_def P).2 fun x y hx ↦ ?_⟩
      rw [isPartSum_def] at hx
      rcases (ingrediens_def P y x).1 (hx.1 y rfl) with rfl | hyx
      · rfl
      · rcases hwsp x y hyx with ⟨z, hzx, hzext⟩
        rcases hx.2 z (ingrediens_of_part hzx) with ⟨s, hs, hsz⟩
        rw [Set.mem_singleton_iff] at hs
        rw [hs] at hsz
        exact ((not_overlaps_iff_exterior P z y).2 hzext (overlaps_symm hsz)).elim
    · rintro ⟨hirr, hsing⟩
      rw [hasUniqueSingletonSum_def] at hsing
      rw [satisfiesWSP_def]
      intro x y hyx
      by_contra hno
      push Not at hno
      have hsum : IsPartSum P x {y} := by
        rw [isPartSum_def]
        refine ⟨fun s hs ↦ ?_, fun u hux ↦ ⟨y, rfl, ?_⟩⟩
        · rw [Set.mem_singleton_iff] at hs; subst hs; exact ingrediens_of_part hyx
        · rcases (ingrediens_def P u x).1 hux with rfl | hux_part
          · exact overlaps_of_part hyx
          · exact overlaps_symm ((not_exterior_iff_overlaps P u y).1 (hno u hux_part))
      have hxy : x = y := hsing x y hsum
      subst hxy
      exact hirr.irrefl x hyx
  exact ⟨hiff, fun hirr hus ↦ hiff.2 ⟨hirr, hus.hasUniqueSingletonSum⟩⟩

/-- Under transitivity of `P`, Weak Supplementation (`\eqref{WSP}`) entails agreement of
mereological sums and suprema (`\eqref{Sum-Sup-id}`, `\diamond`). -/
theorem sumSupAgree_of_wsp {P : U → U → Prop} (hwsp : SatisfiesWSP P) (htr : IsTrans U P) :
    SumSupAgree P := by
  have _ := htr
  rw [satisfiesWSP_def] at hwsp
  rw [sumSupAgree_def]
  intro S x y hx hy
  rw [isPartSum_def] at hx
  rw [isSup_def] at hy
  rcases (ingrediens_def P y x).1 (hy.2 x hx.1) with rfl | hyx
  · rfl
  · rcases hwsp x y hyx with ⟨z, hzx, hzext⟩
    rcases hx.2 z (ingrediens_of_part hzx) with ⟨s, hsS, hsz⟩
    exact ((not_overlaps_iff_exterior P z y).2 hzext
      (overlaps_mono_right (overlaps_symm hsz) (hy.1 s hsS))).elim

/-- For a strict partial order `P`, Weak Supplementation (`\eqref{WSP}`) is equivalent to
agreement of mereological sums and suprema (`\eqref{Sum-Sup-id}`, `\diamond`, `main.tex:362`). -/
theorem wsp_iff_sumSupAgree {P : U → U → Prop} (hspo : IsStrictOrder U P) :
    SatisfiesWSP P ↔ SumSupAgree P := by
  refine ⟨fun hwsp ↦ sumSupAgree_of_wsp hwsp hspo.toIsTrans, fun hssa ↦ ?_⟩
  rw [sumSupAgree_def] at hssa
  have hsing : HasUniqueSingletonSum P :=
    (hasUniqueSingletonSum_def P).2 fun x y hx ↦ hssa {y} x y hx (isSup_singleton P y)
  exact (wsp_characterizations P).1.2 ⟨hspo.toIrrefl, hsing⟩

end WeakSupplementation

section StrongSupplementation

variable {U : Type*}

/-! ### Section 4.2: The Strong Supplementation Principle (`\eqref{SSP}`) -/

/-- Monotone covering principle (`\eqref{ast}`, `\ast`, `main.tex:380`): under transitivity and
Strong Supplementation (`\eqref{SSP}`), if every ingrediens of `x` overlaps some member of
`S ⊆ Z` and every member of `Z` is an ingrediens of `y`, then `x` is an ingrediens of `y`. -/
theorem ssp_monotone_covering {P : U → U → Prop} (htr : IsTrans U P)
    (hssp : SatisfiesSSP P) {x y : U} {S Z : Set U}
    (hcov : ∀ u, ingrediens P u x → ∃ s ∈ S, overlaps P s u)
    (hSZ : S ⊆ Z) (hy : ∀ z ∈ Z, ingrediens P z y) :
    ingrediens P x y := by
  have _ := htr
  rw [satisfiesSSP_def] at hssp
  by_contra hnxy
  rcases hssp x y hnxy with ⟨w, hwx, hwext⟩
  rcases hcov w hwx with ⟨s, hsS, hsw⟩
  exact (not_overlaps_iff_exterior P w y).2 hwext
    (overlaps_mono_right (overlaps_symm hsw) (hy s (hSZ hsS)))

/-- Under Strong Supplementation (`\eqref{SSP}`), whenever two objects cross, each has a proper
part exterior to the other (`main.tex:387`). -/
theorem crosses_supplementation_of_ssp {P : U → U → Prop} (hssp : SatisfiesSSP P) :
    ∀ x y, crosses P x y → ∃ z, P z x ∧ exterior P z y := by
  rw [satisfiesSSP_def] at hssp
  intro x y hcr
  rcases (crosses_iff_overlaps_and_not_ingrediens P x y).1 hcr with ⟨hov, hnxy, _⟩
  rcases hssp x y hnxy with ⟨z, hzx, hzext⟩
  rcases (ingrediens_def P z x).1 hzx with rfl | hzx_part
  · exact ((not_overlaps_iff_exterior P z y).2 hzext hov).elim
  · exact ⟨z, hzx_part, hzext⟩

/-- Equivalence between the overlapping (`\eqref{SSPov}`) and exteriority (`\eqref{SSPext}`)
formulations of Strong Supplementation (`main.tex:396`). -/
theorem sspOv_iff_sspExt (P : U → U → Prop) :
    SatisfiesSSPOv P ↔ SatisfiesSSPExt P := by
  simp only [satisfiesSSPOv_def, satisfiesSSPExt_def]
  constructor
  · intro h x y hext
    refine h x y fun u hux ↦ ?_
    by_contra huy
    rw [not_overlaps_iff_exterior] at huy
    exact (not_overlaps_iff_exterior P u x).2 (hext u huy) hux
  · intro h x y hov
    refine h x y fun u huy ↦ ?_
    rw [← not_overlaps_iff_exterior] at huy ⊢
    exact fun hux ↦ huy (hov u hux)

/-- Under transitivity of `P`, Strong Supplementation (`\eqref{SSP}`) is equivalent to both
`\eqref{SSPov}` and `\eqref{SSPext}` (`main.tex:391`). -/
theorem ssp_iff_sspOv_and_sspExt {P : U → U → Prop} (htr : IsTrans U P) :
    (SatisfiesSSP P ↔ SatisfiesSSPOv P) ∧ (SatisfiesSSP P ↔ SatisfiesSSPExt P) := by
  have _ := htr
  have h1 : SatisfiesSSP P ↔ SatisfiesSSPOv P := by
    rw [satisfiesSSP_def, satisfiesSSPOv_def]
    constructor
    · intro hssp x y hov
      by_contra hnxy
      rcases hssp x y hnxy with ⟨z, hzx, hzext⟩
      exact (not_overlaps_iff_exterior P z y).2 hzext (hov z (overlaps_of_ingrediens hzx))
    · intro hsspov x y hnxy
      have hnot : ¬ ∀ u, overlaps P u x → overlaps P u y := fun h ↦ hnxy (hsspov x y h)
      push Not at hnot
      rcases hnot with ⟨z, hzx, hzext⟩
      rw [overlaps_part_def] at hzx
      rcases hzx with ⟨w, hwz, hwx⟩
      rw [not_overlaps_iff_exterior] at hzext
      exact ⟨w, hwx, exterior_symm (exterior_anti_right (exterior_symm hzext) hwz)⟩
  exact ⟨h1, h1.trans (sspOv_iff_sspExt P)⟩

/-- Under transitivity and Strong Supplementation (`\eqref{SSP}`), `ingrediens P x y` is
definable in terms of either overlapping or exteriority (`main.tex:398–399`). -/
theorem ingrediens_iff_forall_overlaps_and_exterior {P : U → U → Prop} (htr : IsTrans U P)
    (hssp : SatisfiesSSP P) (x y : U) :
    (ingrediens P x y ↔ ∀ u, overlaps P u x → overlaps P u y) ∧
      (ingrediens P x y ↔ ∀ u, exterior P u y → exterior P u x) := by
  have _ := htr
  have hov := (satisfiesSSPOv_def P).1 ((ssp_iff_sspOv_and_sspExt htr).1.1 hssp) x y
  have hext := (satisfiesSSPExt_def P).1 ((ssp_iff_sspOv_and_sspExt htr).2.1 hssp) x y
  exact ⟨⟨fun hxy u hux ↦ overlaps_mono_right hux hxy, hov⟩,
    ⟨fun hxy u huy ↦ exterior_anti_right huy hxy, hext⟩⟩

/-- Principle (`\eqref{2ast}`, `\ast\ast`): under transitivity and Strong Supplementation
(`\eqref{SSP}`), any set admitting a mereological sum `x` is nonempty and has `x` as its
supremum (`main.tex:405`). -/
theorem nonempty_and_isSup_of_isSum_of_ssp {P : U → U → Prop} (htr : IsTrans U P)
    (hssp : SatisfiesSSP P) {S : Set U} {x : U} (hx : IsPartSum P x S) :
    S.Nonempty ∧ IsSup P x S :=
  ⟨hx.nonempty, (sumSubSup_def P).1 ((satisfiesSSP_iff_sumSubSup htr).1 hssp) S x hx⟩

/-- Equivalence between Leśniewski's exteriority (`\eqref{DolarExt}`) and overlapping
(`\eqref{DolarOv}`) characterizations of mereological sums (`main.tex:421`). -/
theorem lesniewskiSumExt_iff_lesniewskiSumOv (P : U → U → Prop) (x : U) (S : Set U) :
    LesniewskiSumExt P x S ↔ LesniewskiSumOv P x S := by
  simp only [lesniewskiSumExt_def, lesniewskiSumOv_def, ← not_overlaps_iff_exterior]
  refine forall_congr' fun u ↦ ?_
  constructor
  · intro hu
    constructor
    · intro hux
      by_contra hno
      push Not at hno
      exact hu.2 hno hux
    · rintro ⟨s, hs, hsu⟩
      by_contra hnux
      exact hu.1 hnux s hs hsu
  · intro hu
    constructor
    · intro hnux s hs hsu
      exact hnux (hu.2 ⟨s, hs, hsu⟩)
    · intro hall
      by_contra hux
      rcases hu.1 hux with ⟨s, hs, hsu⟩
      exact hall s hs hsu

/-- Under transitivity and Strong Supplementation (`\eqref{SSP}`), `IsPartSum P x S` coincides with
Leśniewski's exteriority condition `LesniewskiSumExt P x S` (`\eqref{DolarExt}`), and every sum
unconditionally satisfies `LesniewskiSumExt P x S` under transitivity. -/
theorem isSum_iff_lesniewskiSumExt_of_ssp {P : U → U → Prop} (htr : IsTrans U P) :
    (∀ S x, IsPartSum P x S → LesniewskiSumExt P x S) ∧
      (SatisfiesSSP P → ∀ S x, IsPartSum P x S ↔ LesniewskiSumExt P x S) :=
  ⟨fun _ _ hx ↦ (lesniewskiSumExt_iff_lesniewskiSumOv P _ _).2 (hx.lesniewskiSumOv htr),
    fun hssp S x ↦ (hssp.isPartSum_iff_lesniewskiSumOv htr S x).trans
      (lesniewskiSumExt_iff_lesniewskiSumOv P x S).symm⟩

/-- Under transitivity of `P`, Strong Supplementation (`\eqref{SSP}`) is equivalent to the converse
implications `LesniewskiSumOv P x S → IsPartSum P x S` (`\eqref{DolarOv}` `⇐`) and
`LesniewskiSumExt P x S → IsPartSum P x S` (`\eqref{DolarExt}` `⇐`, `main.tex:421`). -/
theorem ssp_iff_forall_lesniewskiSum_imp_isSum {P : U → U → Prop} (htr : IsTrans U P) :
    (SatisfiesSSP P ↔ ∀ S x, LesniewskiSumOv P x S → IsPartSum P x S) ∧
      (SatisfiesSSP P ↔ ∀ S x, LesniewskiSumExt P x S → IsPartSum P x S) := by
  have hov : SatisfiesSSP P ↔ ∀ S x, LesniewskiSumOv P x S → IsPartSum P x S := by
    constructor
    · intro hssp S x
      exact (hssp.isPartSum_iff_lesniewskiSumOv htr S x).2
    · intro h
      refine (ssp_iff_sspOv_and_sspExt htr).1.2 ((satisfiesSSPOv_def P).2 fun x y hxy ↦ ?_)
      have hlov : LesniewskiSumOv P y {x, y} := by
        rw [lesniewskiSumOv_def]
        intro u
        constructor
        · intro huy
          exact ⟨y, Set.mem_insert_of_mem x rfl, overlaps_symm huy⟩
        · rintro ⟨s, hs, hsu⟩
          rcases hs with rfl | hs_eq
          · exact hxy u (overlaps_symm hsu)
          · rw [Set.mem_singleton_iff] at hs_eq
            subst hs_eq
            exact overlaps_symm hsu
      have hsum : IsPartSum P y {x, y} := h {x, y} y hlov
      rw [isPartSum_def] at hsum
      exact hsum.1 x (Set.mem_insert x {y})
  have hext : SatisfiesSSP P ↔ ∀ S x, LesniewskiSumExt P x S → IsPartSum P x S := by
    rw [hov]
    exact ⟨fun h S x hx ↦ h S x ((lesniewskiSumExt_iff_lesniewskiSumOv P x S).1 hx),
      fun h S x hx ↦ h S x ((lesniewskiSumExt_iff_lesniewskiSumOv P x S).2 hx)⟩
  exact ⟨hov, hext⟩

end StrongSupplementation

section ProperPartsAndExtensionality

variable {U : Type*}

/-! ### Sections 4.3–4.4: Proper Parts Principle (`\eqref{PPP}`) and Extensionality -/

/-- Strong Supplementation (`\eqref{SSP}`) entails the Proper Parts Principle (`\eqref{PPP}`,
`main.tex:432`). -/
theorem ppp_of_ssp {P : U → U → Prop} (hssp : SatisfiesSSP P) : SatisfiesPPP P := by
  rw [satisfiesSSP_def] at hssp
  rw [satisfiesPPP_def]
  intro x y ⟨z, hzx⟩ hsub
  by_contra hnxy
  rcases hssp x y hnxy with ⟨w, hwx, hwext⟩
  rcases (ingrediens_def P w x).1 hwx with rfl | hwx_part
  · exact (not_overlaps_iff_exterior P w y).2 hwext
      ((overlaps_part_def P w y).2 ⟨z, ingrediens_of_part hzx, ingrediens_of_part (hsub z hzx)⟩)
  · exact (not_overlaps_iff_exterior P w y).2 hwext (overlaps_of_part (hsub w hwx_part))

/-- Under strict antisymmetry (`\eqref{antys-Ing}`), the Proper Parts Principle (`\eqref{PPP}`)
entails extensionality with respect to proper parts (`\eqref{ext-PP}`, `main.tex:440`). -/
theorem partExtensionality_of_ppp {P : U → U → Prop} (hant : IsAntisymmStrict P)
    (hppp : SatisfiesPPP P) : HasPartExtensionality P := by
  rw [satisfiesPPP_def] at hppp
  rw [hasPartExtensionality_def]
  intro x y ⟨z, hzx⟩ hiff
  exact ingrediens_antisymm hant
    (hppp x y ⟨z, hzx⟩ fun u h ↦ (hiff u).1 h)
    (hppp y x ⟨z, (hiff z).1 hzx⟩ fun u h ↦ (hiff u).2 h)

/-- Section 4.4 extensionality equivalences (`\eqref{ext-Ov}`, `\eqref{ext-Ext}`, `\eqref{fun-Sum}`,
`main.tex:436–440`): overlap extensionality and exteriority extensionality are equivalent, and
under transitivity of `P` both are equivalent to uniqueness of mereological sums. -/
theorem uniqueSum_iff_overlapExt_and_exteriorExt (P : U → U → Prop) :
    (HasOverlapExtensionality P ↔ HasExteriorExtensionality P) ∧
      (IsTrans U P →
        (HasUniqueSum P ↔ HasOverlapExtensionality P) ∧
          (HasUniqueSum P ↔ HasExteriorExtensionality P)) := by
  have hov_ext : HasOverlapExtensionality P ↔ HasExteriorExtensionality P := by
    simp only [hasOverlapExtensionality_def, hasExteriorExtensionality_def,
      ← not_overlaps_iff_exterior, not_iff_not]
  refine ⟨hov_ext, fun htr ↦ ?_⟩
  have _ := htr
  have hus_ov : HasUniqueSum P ↔ HasOverlapExtensionality P := by
    rw [hasUniqueSum_def, hasOverlapExtensionality_def]
    constructor
    · intro hus x y hov
      let S : Set U := {u : U | ingrediens P u x ∧ ingrediens P u y}
      have hsum_x : IsPartSum P x S := by
        rw [isPartSum_def]
        refine ⟨fun _ hs ↦ hs.1, fun u hux ↦ ?_⟩
        rcases (overlaps_part_def P u y).1 ((hov u).1 (overlaps_of_ingrediens hux)) with
          ⟨w, hwu, hwy⟩
        exact ⟨w, ⟨ingrediens_trans hwu hux, hwy⟩, overlaps_of_ingrediens hwu⟩
      have hsum_y : IsPartSum P y S := by
        rw [isPartSum_def]
        refine ⟨fun _ hs ↦ hs.2, fun u huy ↦ ?_⟩
        rcases (overlaps_part_def P u x).1 ((hov u).2 (overlaps_of_ingrediens huy)) with
          ⟨w, hwu, hwx⟩
        exact ⟨w, ⟨hwx, ingrediens_trans hwu huy⟩, overlaps_of_ingrediens hwu⟩
      exact hus S x y hsum_x hsum_y
    · intro hext S x y hx hy
      refine hext x y fun u ↦ ?_
      have hxov := hx.lesniewskiSumOv htr
      have hyov := hy.lesniewskiSumOv htr
      rw [lesniewskiSumOv_def] at hxov hyov
      exact (hxov u).trans (hyov u).symm
  exact ⟨hus_ov, hus_ov.trans hov_ext⟩

end ProperPartsAndExtensionality

section FeaturedTheories

variable {U : Type*}

/-! ### Section 4.5: Featured Existentially Neutral Theories -/

/-- First featured existentially neutral theory of Section 4.5 (`main.tex:444`): `P` is a strict
partial order (`IsStrictOrder U P`) satisfying uniqueness of mereological sums (`\eqref{fun-Sum}`).
-/
def IsNeutralTheoryOne (P : U → U → Prop) : Prop :=
  IsStrictOrder U P ∧ HasUniqueSum P

theorem isNeutralTheoryOne_def (P : U → U → Prop) :
    IsNeutralTheoryOne P ↔ IsStrictOrder U P ∧ HasUniqueSum P :=
  Iff.rfl

/-- Second featured existentially neutral theory of Section 4.5 (`main.tex:445`): `P` is a strict
partial order satisfying uniqueness of mereological sums (`\eqref{fun-Sum}`) and the Proper Parts
Principle (`\eqref{PPP}`). -/
def IsNeutralTheoryTwo (P : U → U → Prop) : Prop :=
  IsStrictOrder U P ∧ HasUniqueSum P ∧ SatisfiesPPP P

theorem isNeutralTheoryTwo_def (P : U → U → Prop) :
    IsNeutralTheoryTwo P ↔ IsStrictOrder U P ∧ HasUniqueSum P ∧ SatisfiesPPP P :=
  Iff.rfl

/-- Third featured existentially neutral theory of Section 4.5 (`main.tex:446`): `P` is a strict
partial order satisfying Strong Supplementation (`\eqref{SSP}`). -/
def IsNeutralTheoryThree (P : U → U → Prop) : Prop :=
  IsStrictOrder U P ∧ SatisfiesSSP P

theorem isNeutralTheoryThree_def (P : U → U → Prop) :
    IsNeutralTheoryThree P ↔ IsStrictOrder U P ∧ SatisfiesSSP P :=
  Iff.rfl

/-- Equivalent characterizations of `IsNeutralTheoryOne` via `\eqref{ext-Ov}` and
`\eqref{ext-Ext}` (`main.tex:444`). -/
theorem neutralTheoryOne_equivalents (P : U → U → Prop) :
    (IsNeutralTheoryOne P ↔ IsStrictOrder U P ∧ HasOverlapExtensionality P) ∧
      (IsNeutralTheoryOne P ↔ IsStrictOrder U P ∧ HasExteriorExtensionality P) := by
  rw [isNeutralTheoryOne_def]
  have h := (uniqueSum_iff_overlapExt_and_exteriorExt P).2
  exact ⟨⟨fun ⟨hspo, hus⟩ ↦ ⟨hspo, (h hspo.toIsTrans).1.1 hus⟩,
      fun ⟨hspo, hext⟩ ↦ ⟨hspo, (h hspo.toIsTrans).1.2 hext⟩⟩,
    ⟨fun ⟨hspo, hus⟩ ↦ ⟨hspo, (h hspo.toIsTrans).2.1 hus⟩,
      fun ⟨hspo, hext⟩ ↦ ⟨hspo, (h hspo.toIsTrans).2.2 hext⟩⟩⟩

/-- Equivalent characterizations of `IsNeutralTheoryThree` via `SumSubSup`, `\eqref{SSPov}`, and
`\eqref{SSPext}` (`main.tex:446`). -/
theorem neutralTheoryThree_equivalents (P : U → U → Prop) :
    (IsNeutralTheoryThree P ↔ IsStrictOrder U P ∧ SumSubSup P) ∧
      (IsNeutralTheoryThree P ↔ IsStrictOrder U P ∧ SatisfiesSSPOv P) ∧
      (IsNeutralTheoryThree P ↔ IsStrictOrder U P ∧ SatisfiesSSPExt P) := by
  rw [isNeutralTheoryThree_def]
  refine ⟨⟨fun ⟨hspo, hssp⟩ ↦ ⟨hspo, (satisfiesSSP_iff_sumSubSup hspo.toIsTrans).1 hssp⟩,
      fun ⟨hspo, hsub⟩ ↦ ⟨hspo, (satisfiesSSP_iff_sumSubSup hspo.toIsTrans).2 hsub⟩⟩,
    ⟨fun ⟨hspo, hssp⟩ ↦ ⟨hspo, (ssp_iff_sspOv_and_sspExt hspo.toIsTrans).1.1 hssp⟩,
      fun ⟨hspo, hov⟩ ↦ ⟨hspo, (ssp_iff_sspOv_and_sspExt hspo.toIsTrans).1.2 hov⟩⟩,
    ⟨fun ⟨hspo, hssp⟩ ↦ ⟨hspo, (ssp_iff_sspOv_and_sspExt hspo.toIsTrans).2.1 hssp⟩,
      fun ⟨hspo, hext⟩ ↦ ⟨hspo, (ssp_iff_sspOv_and_sspExt hspo.toIsTrans).2.2 hext⟩⟩⟩

/-- Complete deductive chain of Section 4 from `IsNeutralTheoryThree` down to `NoZero`:
`IsNeutralTheoryThree P → IsNeutralTheoryTwo P → IsNeutralTheoryOne P → SatisfiesWSP P →
HasExterior P → NoZero P`. -/
theorem neutralTheory_hierarchy (P : U → U → Prop) :
    (IsNeutralTheoryThree P → IsNeutralTheoryTwo P) ∧
      (IsNeutralTheoryTwo P → IsNeutralTheoryOne P) ∧
      (IsNeutralTheoryOne P → SatisfiesWSP P) ∧
      (SatisfiesWSP P → HasExterior P) ∧
      (HasExterior P → NoZero P) := by
  refine ⟨fun h3 ↦ ?_, fun h2 ↦ ?_, fun h1 ↦ ?_, SatisfiesWSP.hasExterior, HasExterior.noZero⟩
  · rw [isNeutralTheoryThree_def] at h3
    rw [isNeutralTheoryTwo_def]
    have _ := h3.1
    exact ⟨h3.1, h3.2.hasUniqueSum isAntisymmStrict_of_isStrictOrder h3.1.toIsTrans,
      ppp_of_ssp h3.2⟩
  · rw [isNeutralTheoryTwo_def] at h2
    rw [isNeutralTheoryOne_def]
    exact ⟨h2.1, h2.2.1⟩
  · rw [isNeutralTheoryOne_def] at h1
    exact (wsp_characterizations P).2 h1.1.toIrrefl h1.2

end FeaturedTheories

end Papers.arxiv_2412_06663
