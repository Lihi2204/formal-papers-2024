module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mbekezeli Nxumalo, "On maximal nowhere
   dense sublocales", arXiv:2403.05508, https://arxiv.org/abs/2403.05508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05508.SublocaleCalculus

/-!
# Relative Sublocale Operations and Nowhere Dense Sublocales

Relative sublocale calculus via `sublocaleIsoIic : Sublocale S ≃o Set.Iic S`, relative open,
closed, clopen, closure, interior, regular-closed, and Booleanization operations on a sublocale
`S : Sublocale L`, and nowhere dense and `S`-nowhere dense sublocales under standard Lean axioms
for Mbekezeli Nxumalo, *On maximal nowhere dense sublocales* (`arXiv:2403.05508v1`).

## Main declarations

- `Papers.«arxiv-2403.05508».sublocaleIsoIic`, `Papers.«arxiv-2403.05508».IsOpenSublocaleIn`,
  `Papers.«arxiv-2403.05508».IsClosedSublocaleIn`, `Papers.«arxiv-2403.05508».IsClopenSublocaleIn`,
  `Papers.«arxiv-2403.05508».closureIn`, `Papers.«arxiv-2403.05508».IsDenseIn`,
  `Papers.«arxiv-2403.05508».interiorIn`, `Papers.«arxiv-2403.05508».IsRegularClosedIn`,
  `Papers.«arxiv-2403.05508».booleanizationIn`: order isomorphism `Sublocale S ≃o Set.Iic S` and
  relative topological operations on a sublocale `S`.
- `Papers.«arxiv-2403.05508».IsNowhereDenseSublocale`, `Papers.«arxiv-2403.05508».IsNowhereDenseIn`,
  `Papers.«arxiv-2403.05508».nowhereDenseJoin`: nowhere dense and `S`-nowhere dense sublocales,
  their closure, interior, and Booleanization characterizations, and $\mathrm{Nd}(L)$.

## Source correspondence

- Section 1.2 (`\label{subsect12}`), Lemma 2.4 (`\label{mndcmndlemma}`, lines 210–215),
  Observation 2.11 (`\label{obsndsubspace}`, lines 334–340), and Observation 3.2
  (`\label{regularclosed}`, lines 406–414) of `main.tex`
  (`arXiv:2403.05508v1`).

## Formalization notes

In Lemma 2.4 (`\label{mndcmndlemma}`, lines 210–212), the reverse implication from nowhere density
in $\overline{K}$ to nowhere density in $K$ uses the containment $N \subseteq K$ (`hNK : N ≤ K` in
`isNowhereDenseIn_closure_right_iff`), while the forward implication `IsNowhereDenseIn.to_closure`
holds unconditionally.
-/

public section

namespace Papers.arxiv_2403_05508

/-! ### Relative sublocale operations on `S : Sublocale L` -/

section RelativeSublocales

variable {L : Type*} [Order.Frame L]

/-- Canonical order isomorphism `Sublocale S ≃o Set.Iic S` identifying sublocales of `S` with
sublocales of `L` contained in `S`. -/
def sublocaleIsoIic (S : Sublocale L) : Sublocale S ≃o Set.Iic S where
  toFun T :=
    ⟨{ carrier := Subtype.val '' (T : Set S)
       sInf_mem' := fun u hu ↦ by
         let u' : Set S := {s : S | (s : L) ∈ u}
         have hu'T : u' ⊆ (T : Set S) := fun s hs ↦ by
           obtain ⟨t, ht, hts⟩ := hu hs
           exact Subtype.ext hts ▸ ht
         have himg : Subtype.val '' u' = u := Set.Subset.antisymm
           (by rintro _ ⟨s, hs, rfl⟩; exact hs)
           (fun x hx ↦ let ⟨t, _, htx⟩ := hu hx; ⟨t, by change (t : L) ∈ u; rwa [htx], htx⟩)
         rw [← himg, ← Sublocale.coe_sInf]
         exact ⟨sInf u', T.sInf_mem hu'T, rfl⟩
       himp_mem' := fun a _ ⟨t, ht, htb⟩ ↦ by
         refine ⟨S.restrict a ⇨ t, T.himp_mem ht, ?_⟩
         rw [Sublocale.coe_himp, Sublocale.restrict_coe_himp_eq, htb] },
     by rintro _ ⟨t, _, rfl⟩; exact t.2⟩
  invFun A :=
    { carrier := Subtype.val ⁻¹' (A.1 : Set L)
      sInf_mem' := fun v hv ↦ by
        rw [Set.mem_preimage, SetLike.mem_coe, Sublocale.coe_sInf]
        exact A.1.sInf_mem (Set.image_subset_iff.mpr hv)
      himp_mem' := fun a b hb ↦ by
        rw [Set.mem_preimage, SetLike.mem_coe, Sublocale.coe_himp]
        exact A.1.himp_mem hb }
  left_inv T := Sublocale.ext fun s ↦ by
    simp only [Sublocale.mem_mk, Set.mem_preimage, Set.mem_image, Subtype.coe_inj, exists_eq_right,
      SetLike.mem_coe]
  right_inv A := Subtype.ext <| Sublocale.ext fun x ↦ by
    simp only [Sublocale.mem_mk, Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨by rintro ⟨_, hs, rfl⟩; exact hs, fun hx ↦ ⟨⟨x, A.2 hx⟩, hx, rfl⟩⟩
  map_rel_iff' := Set.image_subset_image_iff Subtype.coe_injective

/-- Underlying carrier formula for `sublocaleIsoIic`. -/
@[simp] theorem coe_sublocaleIsoIic_apply (S : Sublocale L) (T : Sublocale S) :
    (((sublocaleIsoIic S T).1 : Sublocale L) : Set L) = Subtype.val '' (T : Set S) := by rfl
/-- Membership in `(sublocaleIsoIic S T).1`. -/
theorem mem_sublocaleIsoIic_apply {S : Sublocale L} {T : Sublocale S} {x : L} :
    x ∈ (sublocaleIsoIic S T).1 ↔ ∃ s ∈ T, (s : L) = x := by rfl
/-- Membership in `(sublocaleIsoIic S).symm A`. -/
@[simp] theorem mem_sublocaleIsoIic_symm_apply {S : Sublocale L} {A : Set.Iic S} {s : S} :
    s ∈ (sublocaleIsoIic S).symm A ↔ (s : L) ∈ A.1 := by rfl
/-- `sublocaleIsoIic S` maps `⊥` to `⊥`. -/
theorem sublocaleIsoIic_bot (S : Sublocale L) : (sublocaleIsoIic S ⊥).1 = ⊥ :=
  congrArg Subtype.val (sublocaleIsoIic S).map_bot
/-- `sublocaleIsoIic S` maps `⊤` to `S`. -/
theorem sublocaleIsoIic_top (S : Sublocale L) : (sublocaleIsoIic S ⊤).1 = S :=
  congrArg Subtype.val (sublocaleIsoIic S).map_top

/-- `sublocaleIsoIic S` preserves binary meets. -/
theorem sublocaleIsoIic_inf (S : Sublocale L) (T₁ T₂ : Sublocale S) :
    (sublocaleIsoIic S (T₁ ⊓ T₂)).1 = (sublocaleIsoIic S T₁).1 ⊓ (sublocaleIsoIic S T₂).1 := by
  ext x
  simp only [Sublocale.mem_inf, mem_sublocaleIsoIic_apply]
  exact ⟨by rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨s, h1, rfl⟩, ⟨s, h2, rfl⟩⟩,
    by rintro ⟨⟨s₁, h1, rfl⟩, ⟨s₂, h2, hs⟩⟩; cases Subtype.ext hs; exact ⟨s₁, ⟨h1, h2⟩, rfl⟩⟩

/-- `sublocaleIsoIic S` sends `sSup 𝒯` to `⨆ T ∈ 𝒯, (sublocaleIsoIic S T).1`. -/
theorem sublocaleIsoIic_sSup (S : Sublocale L) (𝒯 : Set (Sublocale S)) :
    (sublocaleIsoIic S (sSup 𝒯)).1 = ⨆ T ∈ 𝒯, (sublocaleIsoIic S T).1 := by
  refine le_antisymm ?_ (iSup₂_le fun T hT ↦ (sublocaleIsoIic S).monotone (le_sSup hT))
  let B : Set.Iic S := ⟨⨆ T ∈ 𝒯, (sublocaleIsoIic S T).1,
    Set.mem_Iic.mpr (iSup₂_le fun T _ ↦ (sublocaleIsoIic S T).2)⟩
  exact Subtype.coe_le_coe.mpr <| ((sublocaleIsoIic S).le_symm_apply (x := sSup 𝒯) (y := B)).mp <|
    sSup_le fun T hT ↦ (sublocaleIsoIic S).le_symm_apply.mpr <|
      Subtype.coe_le_coe.mp (le_iSup₂ (f := fun U _ ↦ (sublocaleIsoIic S U).1) T hT)

/-- A sublocale `A` is `S`-open (`IsOpenSublocaleIn A S`) if `A = S ⊓ Sublocale.openSublocale a`
for some `a : L`. -/
def IsOpenSublocaleIn (A S : Sublocale L) : Prop := ∃ a : L, A = S ⊓ Sublocale.openSublocale a

/-- Unfolding equation for `IsOpenSublocaleIn`. -/
theorem isOpenSublocaleIn_def (A S : Sublocale L) :
    IsOpenSublocaleIn A S = ∃ a : L, A = S ⊓ Sublocale.openSublocale a := by rfl

/-- Characterization of `IsOpenSublocaleIn A S`. -/
theorem isOpenSublocaleIn_iff {A S : Sublocale L} :
    IsOpenSublocaleIn A S ↔ ∃ a : L, A = S ⊓ Sublocale.openSublocale a := by rfl

/-- Every `S`-open sublocale is contained in `S`. -/
theorem IsOpenSublocaleIn.le {A S : Sublocale L} (h : IsOpenSublocaleIn A S) : A ≤ S := by
  rcases h with ⟨a, rfl⟩; exact inf_le_left

/-- `S` is open in itself. -/
@[simp]
theorem isOpenSublocaleIn_self (S : Sublocale L) : IsOpenSublocaleIn S S :=
  ⟨⊤, by rw [openSublocale_top, inf_top_eq]⟩

/-- `⊥` is open in every sublocale `S`. -/
@[simp]
theorem isOpenSublocaleIn_bot (S : Sublocale L) : IsOpenSublocaleIn ⊥ S :=
  ⟨⊥, by rw [openSublocale_bot, inf_bot_eq]⟩

/-- Image of `Sublocale.openSublocale (S.restrict a)` under `sublocaleIsoIic S`. -/
theorem sublocaleIsoIic_openSublocale_restrict (S : Sublocale L) (a : L) :
    (sublocaleIsoIic S (Sublocale.openSublocale (S.restrict a))).1 =
      S ⊓ Sublocale.openSublocale a := by
  ext x
  simp only [mem_sublocaleIsoIic_apply, Sublocale.mem_openSublocale_iff, Sublocale.mem_inf]
  refine ⟨?_, fun ⟨hxS, hax⟩ ↦ ⟨⟨x, hxS⟩, ?_, rfl⟩⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.2, ?_⟩
    have hval := congrArg Subtype.val hs
    rwa [Sublocale.coe_himp, Sublocale.restrict_coe_himp_eq] at hval
  · ext
    rw [Sublocale.coe_himp, Sublocale.restrict_coe_himp_eq]
    exact hax

/-- `IsOpenSublocale` in `Sublocale S` corresponds to `IsOpenSublocaleIn` under `sublocaleIsoIic S`.
-/
theorem isOpenSublocaleIn_sublocaleIsoIic_iff {S : Sublocale L} {T : Sublocale S} :
    IsOpenSublocaleIn (sublocaleIsoIic S T).1 S ↔ IsOpenSublocale T where
  mp := by
    rintro ⟨a, ha⟩
    rw [isOpenSublocale_iff]
    refine ⟨S.restrict a, (sublocaleIsoIic S).injective <| Subtype.ext ?_⟩
    rw [ha, sublocaleIsoIic_openSublocale_restrict]
  mpr hT := by
    rw [isOpenSublocale_iff] at hT
    rcases hT with ⟨s, rfl⟩
    refine ⟨s.1, ?_⟩
    rw [← sublocaleIsoIic_openSublocale_restrict, S.restrict_of_mem s.2]

/-- Transitivity of openness: if `A` is open in `S` and `S` is open in `L`, then `A` is open in `L`.
-/
theorem IsOpenSublocaleIn.isOpenSublocale {A S : Sublocale L} (hAS : IsOpenSublocaleIn A S)
    (hS : IsOpenSublocale S) : IsOpenSublocale A := by
  rcases hAS with ⟨a, rfl⟩; exact hS.inf (isOpenSublocale_openSublocale a)

/-- A sublocale `A` is `S`-closed (`IsClosedSublocaleIn A S`) if
`A = S ⊓ Sublocale.closedSublocale a` for some `a : L`. -/
def IsClosedSublocaleIn (A S : Sublocale L) : Prop :=
  ∃ a : L, A = S ⊓ Sublocale.closedSublocale a

/-- Unfolding equation for `IsClosedSublocaleIn`. -/
theorem isClosedSublocaleIn_def (A S : Sublocale L) :
    IsClosedSublocaleIn A S = ∃ a : L, A = S ⊓ Sublocale.closedSublocale a := by rfl

/-- Characterization of `IsClosedSublocaleIn A S`. -/
theorem isClosedSublocaleIn_iff {A S : Sublocale L} :
    IsClosedSublocaleIn A S ↔ ∃ a : L, A = S ⊓ Sublocale.closedSublocale a := by rfl

/-- Every `S`-closed sublocale is contained in `S`. -/
theorem IsClosedSublocaleIn.le {A S : Sublocale L} (h : IsClosedSublocaleIn A S) : A ≤ S := by
  rcases h with ⟨a, rfl⟩; exact inf_le_left

/-- `A` is `S`-closed if and only if `A = S ⊓ A.closure`. -/
theorem isClosedSublocaleIn_iff_eq_inf_closure {A S : Sublocale L} :
    IsClosedSublocaleIn A S ↔ A = S ⊓ A.closure where
  mp := by
    rintro ⟨a, hA⟩
    have hcl : A.closure ≤ Sublocale.closedSublocale a :=
      Sublocale.closure_le_closedSublocale_iff.mpr (hA ▸ inf_le_right)
    exact le_antisymm (le_inf (hA ▸ inf_le_left) A.le_closure)
      ((inf_le_inf_left S hcl).trans_eq hA.symm)
  mpr hA := ⟨sInf (A : Set L), hA.trans (by rw [Sublocale.closure_eq_closedSublocale_sInf])⟩

/-- Transitivity of closedness: if `A` is closed in `S` and `S` is closed in `L`, then `A` is
closed in `L`. -/
theorem IsClosedSublocaleIn.isClosedSublocale {A S : Sublocale L} (hAS : IsClosedSublocaleIn A S)
    (hS : IsClosedSublocale S) : IsClosedSublocale A := by
  rcases hAS with ⟨a, rfl⟩
  rw [isClosedSublocale_iff] at hS ⊢
  rcases hS with ⟨b, rfl⟩
  exact ⟨b ⊔ a, (closedSublocale_sup b a).symm⟩

/-- Image of `Sublocale.closedSublocale (S.restrict a)` under `sublocaleIsoIic S`. -/
theorem sublocaleIsoIic_closedSublocale_restrict (S : Sublocale L) (a : L) :
    (sublocaleIsoIic S (Sublocale.closedSublocale (S.restrict a))).1 =
      S ⊓ Sublocale.closedSublocale a := by
  ext x
  simp only [mem_sublocaleIsoIic_apply, Sublocale.mem_closedSublocale_iff, Sublocale.mem_inf]
  exact ⟨by rintro ⟨s, hs, rfl⟩; exact ⟨s.2, (S.giRestrict.gc a s).mp hs⟩,
    fun ⟨hxS, hax⟩ ↦ ⟨⟨x, hxS⟩, (S.giRestrict.gc a ⟨x, hxS⟩).mpr hax, rfl⟩⟩

/-- `IsClosedSublocale` in `Sublocale S` corresponds to `IsClosedSublocaleIn` under
`sublocaleIsoIic S`. -/
theorem isClosedSublocaleIn_sublocaleIsoIic_iff {S : Sublocale L} {T : Sublocale S} :
    IsClosedSublocaleIn (sublocaleIsoIic S T).1 S ↔ IsClosedSublocale T where
  mp := by
    rintro ⟨a, ha⟩
    rw [isClosedSublocale_iff]
    refine ⟨S.restrict a, (sublocaleIsoIic S).injective <| Subtype.ext ?_⟩
    rw [ha, sublocaleIsoIic_closedSublocale_restrict]
  mpr hT := by
    rw [isClosedSublocale_iff] at hT
    rcases hT with ⟨s, rfl⟩
    refine ⟨s.1, ?_⟩
    rw [← sublocaleIsoIic_closedSublocale_restrict, S.restrict_of_mem s.2]

/-- If `A` is `S`-closed, then `S \ A` is `S`-open and disjoint from `A`. -/
theorem IsClosedSublocaleIn.isOpenSublocaleIn_sdiff {A S : Sublocale L}
    (hA : IsClosedSublocaleIn A S) : IsOpenSublocaleIn (S \ A) S := by
  obtain ⟨c, rfl⟩ := hA
  refine ⟨c, ?_⟩
  rw [sdiff_inf, sdiff_self, bot_sup_eq,
    (isComplementedSublocale_closedSublocale c).sdiff_eq_inf_hnot, supplement_closedSublocale]

/-- If `A` is `S`-closed, then `A ⊓ (S \ A) = ⊥`. -/
theorem IsClosedSublocaleIn.inf_sdiff_eq_bot {A S : Sublocale L} (hA : IsClosedSublocaleIn A S) :
    A ⊓ (S \ A) = ⊥ := by
  obtain ⟨c, rfl⟩ := hA
  rw [sdiff_inf, sdiff_self, bot_sup_eq,
    (isComplementedSublocale_closedSublocale c).sdiff_eq_inf_hnot, supplement_closedSublocale]
  refine le_bot_iff.mp ?_
  calc (S ⊓ Sublocale.closedSublocale c) ⊓ (S ⊓ Sublocale.openSublocale c)
    _ ≤ Sublocale.closedSublocale c ⊓ Sublocale.openSublocale c :=
      inf_le_inf inf_le_right inf_le_right
    _ = ⊥ := Sublocale.closedSublocale_inf_openSublocale c

/-- A sublocale `A` is `S`-clopen if it is both `S`-closed and `S`-open. -/
def IsClopenSublocaleIn (A S : Sublocale L) : Prop :=
  IsClosedSublocaleIn A S ∧ IsOpenSublocaleIn A S
/-- Unfolding equation for `IsClopenSublocaleIn`. -/
theorem isClopenSublocaleIn_def (A S : Sublocale L) :
    IsClopenSublocaleIn A S = (IsClosedSublocaleIn A S ∧ IsOpenSublocaleIn A S) := by rfl
/-- Characterization of `IsClopenSublocaleIn A S`. -/
@[simp] theorem isClopenSublocaleIn_iff {A S : Sublocale L} :
    IsClopenSublocaleIn A S ↔ IsClosedSublocaleIn A S ∧ IsOpenSublocaleIn A S := by rfl
/-- If `A` is `S`-clopen, then `A ⊔ (S \ A) = S` and `A ⊓ (S \ A) = ⊥`. -/
theorem IsClopenSublocaleIn.sup_sdiff_and_inf_sdiff {A S : Sublocale L}
    (hA : IsClopenSublocaleIn A S) : A ⊔ (S \ A) = S ∧ A ⊓ (S \ A) = ⊥ :=
  ⟨sup_sdiff_cancel_right hA.1.le, hA.1.inf_sdiff_eq_bot⟩

/-- Relative closure $\mathrm{cl}_S(A) = S \cap \overline{A}$ of `A` in `S`. -/
def closureIn (S A : Sublocale L) : Sublocale L := S ⊓ A.closure
/-- Unfolding equation for `closureIn`. -/
theorem closureIn_def (S A : Sublocale L) : closureIn S A = S ⊓ A.closure := by rfl
/-- Pointwise simp formula for `closureIn`. -/
@[simp] theorem closureIn_apply (S A : Sublocale L) : closureIn S A = S ⊓ A.closure := by rfl
/-- `closureIn S A` is `S`-closed. -/
theorem isClosedSublocaleIn_closureIn (S A : Sublocale L) :
    IsClosedSublocaleIn (closureIn S A) S :=
  ⟨sInf (A : Set L), by rw [closureIn_def, Sublocale.closure_eq_closedSublocale_sInf]⟩
/-- When `S` is closed and `A ≤ S`, `closureIn S A` equals `A.closure`. -/
theorem closureIn_eq_closure_of_isClosedSublocale {S A : Sublocale L} (hS : IsClosedSublocale S)
    (hAS : A ≤ S) : closureIn S A = A.closure :=
  inf_eq_right.mpr ((Sublocale.closure_mono hAS).trans_eq (isClosedSublocale_iff_closure_eq.mp hS))

/-- `sublocaleIsoIic S` intertwines internal closure in `Sublocale S` with `closureIn S`. -/
theorem sublocaleIsoIic_closure (S : Sublocale L) (T : Sublocale S) :
    (sublocaleIsoIic S T.closure).1 = closureIn S (sublocaleIsoIic S T).1 := by
  let A := (sublocaleIsoIic S T).1
  have hsInf : (sInf (T : Set S) : S).1 = sInf (A : Set L) := Sublocale.coe_sInf (T : Set S)
  have hres : S.restrict (sInf (T : Set S) : S).1 = sInf (T : Set S) :=
    S.restrict_of_mem (sInf (T : Set S)).2
  rw [Sublocale.closure_eq_closedSublocale_sInf T, ← hres, sublocaleIsoIic_closedSublocale_restrict,
    hsInf, ← Sublocale.closure_eq_closedSublocale_sInf A, ← closureIn_def]

/-- Explicit closure `(openSublocale a ⊓ closedSublocale x).closure = closedSublocale (a ⇨ x)`. -/
theorem closure_openSublocale_inf_closedSublocale (a x : L) :
    (Sublocale.openSublocale a ⊓ Sublocale.closedSublocale x).closure =
      Sublocale.closedSublocale (a ⇨ x) := by
  rw [Sublocale.closure_eq_closedSublocale_sInf]
  congr 1
  refine le_antisymm (sInf_le ?_) (le_sInf fun z hz ↦ ?_)
  · rw [SetLike.mem_coe, Sublocale.mem_inf, Sublocale.mem_openSublocale_iff,
      Sublocale.mem_closedSublocale_iff, himp_himp, inf_idem]
    exact ⟨rfl, le_himp⟩
  · rw [SetLike.mem_coe, Sublocale.mem_inf, Sublocale.mem_openSublocale_iff,
      Sublocale.mem_closedSublocale_iff] at hz
    exact (himp_le_himp_left hz.2).trans_eq hz.1

/-- Relative density `IsDenseIn A S`: `A ≤ S` and `closureIn S A = S`. -/
def IsDenseIn (A S : Sublocale L) : Prop := A ≤ S ∧ closureIn S A = S
/-- Unfolding equation for `IsDenseIn`. -/
theorem isDenseIn_def (A S : Sublocale L) : IsDenseIn A S = (A ≤ S ∧ closureIn S A = S) := by rfl
/-- Characterization of `IsDenseIn A S`. -/
@[simp] theorem isDenseIn_iff {A S : Sublocale L} :
    IsDenseIn A S ↔ A ≤ S ∧ closureIn S A = S := by rfl

/-- Relative interior $\mathrm{int}_S(A)$ in `S`, defined as the join of all `S`-open sublocales
contained in `A`. -/
def interiorIn (S A : Sublocale L) : Sublocale L :=
  sSup {U : Sublocale L | IsOpenSublocaleIn U S ∧ U ≤ A}
/-- Unfolding equation for `interiorIn`. -/
theorem interiorIn_def (S A : Sublocale L) :
    interiorIn S A = sSup {U : Sublocale L | IsOpenSublocaleIn U S ∧ U ≤ A} := by rfl

/-- Explicit coframe formula `interiorIn S A = S ⊓ ￢(S \ A).closure`. -/
theorem interiorIn_eq_inf_hnot_closure_sdiff (S A : Sublocale L) :
    interiorIn S A = S ⊓ ￢(S \ A).closure := by
  refine le_antisymm (sSup_le fun U ⟨⟨u, hu⟩, hUA⟩ ↦ ?_) ?_
  · have hSu : S ≤ A ⊔ Sublocale.closedSublocale u := by
      calc S
        _ = S ⊓ (Sublocale.openSublocale u ⊔ Sublocale.closedSublocale u) := by
          rw [sup_comm, Sublocale.closedSublocale_sup_openSublocale, inf_top_eq]
        _ = S ⊓ Sublocale.openSublocale u ⊔ S ⊓ Sublocale.closedSublocale u :=
          inf_sup_left S _ _
        _ ≤ A ⊔ Sublocale.closedSublocale u := sup_le_sup (hu ▸ hUA) inf_le_right
    have hcl : (S \ A).closure ≤ Sublocale.closedSublocale u :=
      Sublocale.closure_le_closedSublocale_iff.mpr (sdiff_le_iff.mpr hSu)
    have hopen : Sublocale.openSublocale u ≤ ￢(S \ A).closure :=
      (supplement_closedSublocale u) ▸ hnot_anti hcl
    exact hu ▸ inf_le_inf_left S hopen
  · refine le_sSup ⟨⟨(S \ A).toNucleus ⊥, by rw [hnot_closure_eq_openSublocale_toNucleus_bot]⟩, ?_⟩
    calc S ⊓ ￢(S \ A).closure
      _ ≤ (A ⊔ (S \ A).closure) ⊓ ￢(S \ A).closure :=
        inf_le_inf_right _ (le_sup_sdiff.trans (sup_le_sup_left (S \ A).le_closure A))
      _ = A ⊓ ￢(S \ A).closure ⊔ (S \ A).closure ⊓ ￢(S \ A).closure :=
        inf_sup_right A _ _
      _ = A ⊓ ￢(S \ A).closure := by
        rw [(isComplementedSublocale_closure (S \ A)).inf_hnot_eq_bot, sup_bot_eq]
      _ ≤ A := inf_le_left

/-- `interiorIn S A` is `S`-open. -/
theorem isOpenSublocaleIn_interiorIn (S A : Sublocale L) :
    IsOpenSublocaleIn (interiorIn S A) S :=
  ⟨(S \ A).toNucleus ⊥,
    by rw [interiorIn_eq_inf_hnot_closure_sdiff, hnot_closure_eq_openSublocale_toNucleus_bot]⟩
/-- `interiorIn S A` is contained in `A`. -/
theorem interiorIn_le (S A : Sublocale L) : interiorIn S A ≤ A := sSup_le fun _ hU ↦ hU.2
/-- `interiorIn S A` is contained in `S`. -/
theorem interiorIn_le_left (S A : Sublocale L) : interiorIn S A ≤ S :=
  (isOpenSublocaleIn_interiorIn S A).le
/-- Universal property of `interiorIn S A` for `S`-open sublocales. -/
theorem le_interiorIn_iff {U S A : Sublocale L} (hU : IsOpenSublocaleIn U S) :
    U ≤ interiorIn S A ↔ U ≤ A :=
  ⟨fun h ↦ h.trans (interiorIn_le S A), fun h ↦ le_sSup ⟨hU, h⟩⟩
/-- When `C` is complemented in `Sublocale L`, `interiorIn S (S ⊓ C) = S ⊓ ￢(S ⊓ ￢C).closure`. -/
theorem interiorIn_inf_of_isComplementedSublocale {S C : Sublocale L}
    (hC : IsComplementedSublocale C) : interiorIn S (S ⊓ C) = S ⊓ ￢(S ⊓ ￢C).closure := by
  rw [interiorIn_eq_inf_hnot_closure_sdiff, sdiff_inf, sdiff_self, bot_sup_eq,
    hC.sdiff_eq_inf_hnot]
/-- Explicit formula `interiorIn S (closureIn S F) = S ⊓ ￢(S ⊓ ￢F.closure).closure`. -/
theorem interiorIn_closureIn (S F : Sublocale L) :
    interiorIn S (closureIn S F) = S ⊓ ￢(S ⊓ ￢F.closure).closure :=
  interiorIn_inf_of_isComplementedSublocale (isComplementedSublocale_closure F)

/-- `sublocaleIsoIic S` intertwines `sublocaleInterior` in `Sublocale S` with `interiorIn S`. -/
theorem sublocaleIsoIic_sublocaleInterior (S : Sublocale L) (T : Sublocale S) :
    (sublocaleIsoIic S (sublocaleInterior T)).1 = interiorIn S (sublocaleIsoIic S T).1 := by
  refine le_antisymm ?_ ?_
  · rw [sublocaleInterior_def, sublocaleIsoIic_sSup]
    refine iSup₂_le fun U ⟨hU, hUT⟩ ↦ le_sSup
      ⟨isOpenSublocaleIn_sublocaleIsoIic_iff.mpr hU, (sublocaleIsoIic S).monotone hUT⟩
  · obtain ⟨hopen, hle⟩ : IsOpenSublocaleIn (interiorIn S (sublocaleIsoIic S T).1) S ∧
        interiorIn S (sublocaleIsoIic S T).1 ≤ (sublocaleIsoIic S T).1 :=
      ⟨isOpenSublocaleIn_interiorIn S _, interiorIn_le S _⟩
    let W : Set.Iic S := ⟨interiorIn S (sublocaleIsoIic S T).1, hopen.le⟩
    have hW_open : IsOpenSublocale ((sublocaleIsoIic S).symm W) := by
      rw [← isOpenSublocaleIn_sublocaleIsoIic_iff, (sublocaleIsoIic S).apply_symm_apply]
      exact hopen
    have hW_le : (sublocaleIsoIic S).symm W ≤ T :=
      (sublocaleIsoIic S).symm_apply_le.mpr (Subtype.coe_le_coe.mp hle)
    exact Subtype.coe_le_coe.mpr <| ((sublocaleIsoIic S).apply_symm_apply W).symm.trans_le <|
      (sublocaleIsoIic S).monotone ((le_sublocaleInterior_iff hW_open).mpr hW_le)

/-- A sublocale `A` is `S`-regular-closed (`IsRegularClosedIn A S`) if `A = closureIn S U` for some
`S`-open sublocale `U`. -/
def IsRegularClosedIn (A S : Sublocale L) : Prop :=
  ∃ U : Sublocale L, IsOpenSublocaleIn U S ∧ A = closureIn S U
/-- Unfolding equation for `IsRegularClosedIn`. -/
theorem isRegularClosedIn_def (A S : Sublocale L) :
    IsRegularClosedIn A S = ∃ U : Sublocale L, IsOpenSublocaleIn U S ∧ A = closureIn S U := by rfl
/-- Characterization of `IsRegularClosedIn A S`. -/
theorem isRegularClosedIn_iff {A S : Sublocale L} :
    IsRegularClosedIn A S ↔ ∃ U : Sublocale L, IsOpenSublocaleIn U S ∧ A = closureIn S U := by rfl
/-- Explicit generator characterization of `IsRegularClosedIn A S`. -/
theorem isRegularClosedIn_iff_exists {A S : Sublocale L} :
    IsRegularClosedIn A S ↔ ∃ a : L, A = S ⊓ (S ⊓ Sublocale.openSublocale a).closure where
  mp := by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
  mpr := by rintro ⟨a, rfl⟩; exact ⟨S ⊓ Sublocale.openSublocale a, ⟨a, rfl⟩, rfl⟩
/-- Every `S`-regular-closed sublocale is `S`-closed. -/
theorem IsRegularClosedIn.isClosedSublocaleIn {A S : Sublocale L} (h : IsRegularClosedIn A S) :
    IsClosedSublocaleIn A S := by
  rcases h with ⟨U, _, rfl⟩; exact isClosedSublocaleIn_closureIn S U
/-- Every `S`-regular-closed sublocale is contained in `S`. -/
theorem IsRegularClosedIn.le {A S : Sublocale L} (h : IsRegularClosedIn A S) : A ≤ S :=
  h.isClosedSublocaleIn.le
/-- Every sublocale `S` is regular-closed in itself. -/
@[simp] theorem isRegularClosedIn_self (S : Sublocale L) : IsRegularClosedIn S S :=
  ⟨S, isOpenSublocaleIn_self S, (inf_eq_left.mpr S.le_closure).symm⟩
/-- `⊥` is regular-closed in every sublocale `S`. -/
@[simp] theorem isRegularClosedIn_bot (S : Sublocale L) : IsRegularClosedIn ⊥ S :=
  ⟨⊥, isOpenSublocaleIn_bot S, by
    rw [closureIn_def, isClosedSublocale_iff_closure_eq.mp isClosedSublocale_bot, inf_bot_eq]⟩

/-- Characterization of regular-closed sublocales of `Sublocale.closedSublocale x`: they are
precisely `Sublocale.closedSublocale (a ⇨ x)` for `a : L`. -/
theorem isRegularClosedIn_closedSublocale_iff {A : Sublocale L} {x : L} :
    IsRegularClosedIn A (Sublocale.closedSublocale x) ↔
      ∃ a : L, A = Sublocale.closedSublocale (a ⇨ x) := by
  rw [isRegularClosedIn_iff_exists]
  refine exists_congr fun a ↦ ?_
  rw [inf_comm (Sublocale.closedSublocale x) (Sublocale.openSublocale a),
    closure_openSublocale_inf_closedSublocale,
    inf_eq_right.mpr (Sublocale.closedSublocale_le_closedSublocale_iff.mpr le_himp)]

/-- The internal Booleanization $\mathfrak{B}(S) = \mathfrak{b}(0_S)$ of a sublocale `S`, embedded
in `Sublocale L` as `Sublocale.codenseSublocale (S.toNucleus ⊥)`. -/
def booleanizationIn (S : Sublocale L) : Sublocale L :=
  Sublocale.codenseSublocale (S.toNucleus ⊥)
/-- Unfolding equation for `booleanizationIn`. -/
theorem booleanizationIn_def (S : Sublocale L) :
    booleanizationIn S = Sublocale.codenseSublocale (S.toNucleus ⊥) := by rfl
/-- `booleanizationIn S` is contained in `S`. -/
theorem booleanizationIn_le (S : Sublocale L) : booleanizationIn S ≤ S := by
  intro x hx
  rw [booleanizationIn_def, Sublocale.mem_codenseSublocale_iff] at hx
  have hbot : S.toNucleus ⊥ ∈ S := Sublocale.coe_bot_carrier S ▸ (⊥ : S).2
  exact hx ▸ S.himp_mem hbot
/-- `booleanizationIn ⊤` coincides with `Sublocale.booleanization`. -/
@[simp] theorem booleanizationIn_top :
    booleanizationIn (⊤ : Sublocale L) = Sublocale.booleanization := by
  rw [booleanizationIn_def, Sublocale.isDense_toNucleus_iff.mpr (Sublocale.mem_top ⊥),
    Sublocale.booleanization_eq_codenseSublocale_bot]
/-- `booleanizationIn S.closure` coincides with `booleanizationIn S`. -/
@[simp] theorem booleanizationIn_closure (S : Sublocale L) :
    booleanizationIn S.closure = booleanizationIn S := by
  rw [booleanizationIn_def, booleanizationIn_def,
    Sublocale.closure_eq_closedSublocale_toNucleus_bot, Sublocale.toNucleus_closedSublocale,
    Nucleus.closedNucleus_apply, sup_bot_eq]
/-- For a dense sublocale `S`, `booleanizationIn S` coincides with `Sublocale.booleanization`. -/
theorem booleanizationIn_eq_of_isDense {S : Sublocale L} (hS : S.IsDense) :
    booleanizationIn S = Sublocale.booleanization := by
  rw [booleanizationIn_def, Sublocale.isDense_toNucleus_iff.mpr hS,
    Sublocale.booleanization_eq_codenseSublocale_bot]

/-- `sublocaleIsoIic S` maps `(Sublocale.booleanization : Sublocale S)` to `booleanizationIn S`. -/
theorem sublocaleIsoIic_booleanization (S : Sublocale L) :
    sublocaleIsoIic S Sublocale.booleanization = ⟨booleanizationIn S, booleanizationIn_le S⟩ := by
  ext x
  simp only [mem_sublocaleIsoIic_apply, Sublocale.mem_booleanization_iff, booleanizationIn_def,
    Sublocale.mem_codenseSublocale_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨s, hs, rfl⟩
    have hval := congrArg Subtype.val hs
    rwa [Sublocale.coe_compl_carrier, Sublocale.coe_compl_carrier] at hval
  · have hxS : x ∈ S := booleanizationIn_le S (Sublocale.mem_codenseSublocale_iff.mpr hx)
    refine ⟨⟨x, hxS⟩, Subtype.ext ?_, rfl⟩
    rwa [Sublocale.coe_compl_carrier, Sublocale.coe_compl_carrier]

end RelativeSublocales

/-! ### Nowhere dense sublocales, `S`-nowhere dense sublocales, and $\mathrm{Nd}(L)$ -/

section NowhereDenseSublocales

variable {L : Type*} [Order.Frame L]

private lemma compl_himp_self (a : L) : aᶜ ⇨ a = aᶜᶜ :=
  le_antisymm
    (le_compl_iff_disjoint_right.mpr <| disjoint_iff.mpr <| le_bot_iff.mp <|
      (le_inf himp_inf_le inf_le_right).trans_eq inf_compl_eq_bot)
    (himp_bot aᶜ ▸ himp_le_himp_left bot_le)

/-- A sublocale `N : Sublocale L` is nowhere dense if it misses `Sublocale.booleanization`. -/
def IsNowhereDenseSublocale (N : Sublocale L) : Prop := N ⊓ Sublocale.booleanization = ⊥
/-- Unfolding equation for `IsNowhereDenseSublocale`. -/
theorem isNowhereDenseSublocale_def (N : Sublocale L) :
    IsNowhereDenseSublocale N = (N ⊓ Sublocale.booleanization = ⊥) := by rfl
/-- Characterization of `IsNowhereDenseSublocale N`. -/
theorem isNowhereDenseSublocale_iff {N : Sublocale L} :
    IsNowhereDenseSublocale N ↔ N ⊓ Sublocale.booleanization = ⊥ := by rfl
/-- The void sublocale `⊥` is nowhere dense. -/
@[simp] theorem isNowhereDenseSublocale_bot : IsNowhereDenseSublocale (⊥ : Sublocale L) :=
  bot_inf_eq _
/-- Downward closure of nowhere dense sublocales. -/
theorem IsNowhereDenseSublocale.mono {M N : Sublocale L} (hN : IsNowhereDenseSublocale N)
    (hMN : M ≤ N) : IsNowhereDenseSublocale M :=
  le_bot_iff.mp ((inf_le_inf_right Sublocale.booleanization hMN).trans_eq hN)

/-- `N` is nowhere dense if and only if `N.toNucleus ⊥` is a dense element of `L`. -/
theorem isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot {N : Sublocale L} :
    IsNowhereDenseSublocale N ↔ IsDenseElement (N.toNucleus ⊥) where
  mp hN := by
    let a := N.toNucleus ⊥
    have haN : a ∈ N := by
      change N.toNucleus ⊥ ∈ N; rw [← Sublocale.coe_bot_carrier]; exact (⊥ : N).2
    have hcc : aᶜᶜ ∈ N := by rw [← compl_himp_self]; exact N.himp_mem haN
    have hmem : aᶜᶜ ∈ N ⊓ Sublocale.booleanization :=
      Sublocale.mem_inf.mpr ⟨hcc, Sublocale.mem_booleanization_iff.mpr (compl_compl_compl (aᶜ))⟩
    rw [hN, Sublocale.mem_bot_iff] at hmem
    exact isDenseElement_iff_compl_compl_eq_top.mpr hmem
  mpr ha := by
    ext x
    simp only [Sublocale.mem_inf, Sublocale.mem_booleanization_iff, Sublocale.mem_bot_iff]
    refine ⟨fun ⟨hxN, hreg⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨N.top_mem, by simp⟩⟩
    have hle : N.toNucleus ⊥ ≤ x := Sublocale.toNucleus_bot_eq_sInf N ▸ sInf_le hxN
    exact hreg.symm.trans (isDenseElement_iff_compl_compl_eq_top.mp (ha.mono hle))

/-- `N.closure` is nowhere dense if and only if `N` is nowhere dense. -/
@[simp] theorem isNowhereDenseSublocale_closure_iff {N : Sublocale L} :
    IsNowhereDenseSublocale N.closure ↔ IsNowhereDenseSublocale N := by
  rw [isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot,
    isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot,
    Sublocale.closure_eq_closedSublocale_toNucleus_bot, Sublocale.toNucleus_closedSublocale,
    Nucleus.closedNucleus_apply, sup_bot_eq]

/-- `Sublocale.closedSublocale a` is nowhere dense if and only if `IsDenseElement a`. -/
@[simp] theorem isNowhereDenseSublocale_closedSublocale_iff {a : L} :
    IsNowhereDenseSublocale (Sublocale.closedSublocale a) ↔ IsDenseElement a := by
  rw [isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot, Sublocale.toNucleus_closedSublocale,
    Nucleus.closedNucleus_apply, sup_bot_eq]

/-- `N` is nowhere dense if and only if `sublocaleInterior N.closure = ⊥`. -/
theorem isNowhereDenseSublocale_iff_sublocaleInterior_closure_eq_bot {N : Sublocale L} :
    IsNowhereDenseSublocale N ↔ sublocaleInterior N.closure = ⊥ := by
  rw [isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot,
    Sublocale.closure_eq_closedSublocale_toNucleus_bot, sublocaleInterior_closedSublocale,
    isDenseElement_iff]
  refine ⟨fun h ↦ by rw [h, openSublocale_bot], fun h ↦ le_bot_iff.mp ?_⟩
  exact Sublocale.openSublocale_le_openSublocale_iff.mp (h.trans openSublocale_bot.symm).le

/-- `Sublocale.openSublocale a` is nowhere dense if and only if `a = ⊥`. -/
@[simp] theorem isNowhereDenseSublocale_openSublocale_iff {a : L} :
    IsNowhereDenseSublocale (Sublocale.openSublocale a) ↔ a = ⊥ := by
  rw [isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot, Sublocale.toNucleus_openSublocale,
    Nucleus.openNucleus_apply, himp_bot, isDenseElement_iff]
  exact ⟨fun h ↦ le_bot_iff.mp (le_compl_compl.trans_eq h),
    fun h ↦ by rw [h, compl_bot, compl_top]⟩

/-- Binary joins of nowhere dense sublocales are nowhere dense. -/
theorem IsNowhereDenseSublocale.sup {M N : Sublocale L} (hM : IsNowhereDenseSublocale M)
    (hN : IsNowhereDenseSublocale N) : IsNowhereDenseSublocale (M ⊔ N) := by
  rw [← isNowhereDenseSublocale_closure_iff, closure_sup,
    Sublocale.closure_eq_closedSublocale_toNucleus_bot M,
    Sublocale.closure_eq_closedSublocale_toNucleus_bot N, ← Sublocale.closedSublocale_inf_eq_sup,
    isNowhereDenseSublocale_closedSublocale_iff]
  exact (isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot.mp hM).inf
    (isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot.mp hN)

/-- `N` is nowhere dense if and only if the supplement `￢N.closure` is dense. -/
theorem isNowhereDenseSublocale_hnot_closure_iff {N : Sublocale L} :
    IsNowhereDenseSublocale N ↔ (￢N.closure).IsDense := by
  rw [hnot_closure_eq_openSublocale_toNucleus_bot, ← isDenseElement_iff_openSublocale_isDense,
    isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot]

/-- `⊤ : Sublocale L` is nowhere dense if and only if `(⊤ : Sublocale L) = ⊥`. -/
@[simp] theorem isNowhereDenseSublocale_top_iff :
    IsNowhereDenseSublocale (⊤ : Sublocale L) ↔ (⊤ : Sublocale L) = ⊥ := by
  rw [isNowhereDenseSublocale_iff, top_inf_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ le_bot_iff.mp (le_top.trans_eq h)⟩
  have hbot : (⊥ : L) = ⊤ :=
    Sublocale.mem_bot_iff.mp (h ▸ Sublocale.isDense_booleanization (L := L))
  ext x; simp [eq_top_iff.mpr (hbot ▸ bot_le : (⊤ : L) ≤ x)]

/-- `N` is `K`-nowhere dense (`IsNowhereDenseIn N K`) if `N ≤ K` and `N ⊓ booleanizationIn K = ⊥`.
-/
def IsNowhereDenseIn (N K : Sublocale L) : Prop := N ≤ K ∧ N ⊓ booleanizationIn K = ⊥
/-- Unfolding equation for `IsNowhereDenseIn`. -/
theorem isNowhereDenseIn_def (N K : Sublocale L) :
    IsNowhereDenseIn N K = (N ≤ K ∧ N ⊓ booleanizationIn K = ⊥) := by rfl
/-- Characterization of `IsNowhereDenseIn N K`. -/
theorem isNowhereDenseIn_iff {N K : Sublocale L} :
    IsNowhereDenseIn N K ↔ N ≤ K ∧ N ⊓ booleanizationIn K = ⊥ := by rfl
/-- Every `K`-nowhere dense sublocale is contained in `K`. -/
theorem IsNowhereDenseIn.le {N K : Sublocale L} (h : IsNowhereDenseIn N K) : N ≤ K := h.1
/-- `IsNowhereDenseIn N ⊤` coincides with `IsNowhereDenseSublocale N`. -/
@[simp] theorem isNowhereDenseIn_top_iff {N : Sublocale L} :
    IsNowhereDenseIn N (⊤ : Sublocale L) ↔ IsNowhereDenseSublocale N := by
  rw [isNowhereDenseIn_iff, booleanizationIn_top, isNowhereDenseSublocale_iff,
    and_iff_right le_top]
/-- `⊥` is `K`-nowhere dense for every `K : Sublocale L`. -/
@[simp] theorem isNowhereDenseIn_bot (K : Sublocale L) : IsNowhereDenseIn ⊥ K :=
  ⟨bot_le, bot_inf_eq _⟩
/-- Downward closure of `K`-nowhere dense sublocales. -/
theorem IsNowhereDenseIn.mono_left {M N K : Sublocale L} (hN : IsNowhereDenseIn N K)
    (hMN : M ≤ N) : IsNowhereDenseIn M K :=
  ⟨hMN.trans hN.1, le_bot_iff.mp ((inf_le_inf_right _ hMN).trans_eq hN.2)⟩

/-- `IsNowhereDenseSublocale` in `Sublocale K` corresponds to `IsNowhereDenseIn · K`. -/
theorem isNowhereDenseIn_sublocaleIsoIic_iff {K : Sublocale L} {T : Sublocale K} :
    IsNowhereDenseIn (sublocaleIsoIic K T).1 K ↔ IsNowhereDenseSublocale T := by
  have hTK : (sublocaleIsoIic K T).1 ≤ K := (sublocaleIsoIic K T).2
  rw [isNowhereDenseIn_iff, isNowhereDenseSublocale_iff, and_iff_right hTK]
  have hbool : (sublocaleIsoIic K Sublocale.booleanization).1 = booleanizationIn K :=
    congrArg Subtype.val (sublocaleIsoIic_booleanization K)
  rw [← hbool, ← sublocaleIsoIic_inf, ← sublocaleIsoIic_bot K]
  exact ⟨fun h ↦ (sublocaleIsoIic K).injective (Subtype.ext h), fun h ↦ by rw [h]⟩

/-- A sublocale `K` is nowhere dense in itself if and only if `K = ⊥`. -/
@[simp] theorem isNowhereDenseIn_self_iff {K : Sublocale L} :
    IsNowhereDenseIn K K ↔ K = ⊥ := by
  have htop := isNowhereDenseIn_sublocaleIsoIic_iff (K := K) (T := ⊤)
  rw [sublocaleIsoIic_top, isNowhereDenseSublocale_top_iff] at htop
  exact htop.trans ⟨fun h ↦ by rw [← sublocaleIsoIic_top K, h, sublocaleIsoIic_bot],
    fun h ↦ (sublocaleIsoIic K).injective
      (Subtype.ext (by rw [sublocaleIsoIic_top, sublocaleIsoIic_bot, h]))⟩

/-- For `N ≤ K`, `IsNowhereDenseIn N K.closure ↔ IsNowhereDenseIn N K`. -/
theorem isNowhereDenseIn_closure_right_iff {N K : Sublocale L} (hNK : N ≤ K) :
    IsNowhereDenseIn N K.closure ↔ IsNowhereDenseIn N K := by
  rw [isNowhereDenseIn_iff, isNowhereDenseIn_iff, booleanizationIn_closure,
    and_iff_right (hNK.trans K.le_closure), and_iff_right hNK]

/-- If `N` is nowhere dense in `K`, then `N` is nowhere dense in `K.closure`. -/
theorem IsNowhereDenseIn.to_closure {N K : Sublocale L} (h : IsNowhereDenseIn N K) :
    IsNowhereDenseIn N K.closure :=
  (isNowhereDenseIn_closure_right_iff h.1).mpr h

/-- Interior-closure criterion `IsNowhereDenseIn N K ↔ N ≤ K ∧ interiorIn K (closureIn K N) = ⊥`. -/
theorem isNowhereDenseIn_iff_interiorIn_closureIn_eq_bot {N K : Sublocale L} :
    IsNowhereDenseIn N K ↔ N ≤ K ∧ interiorIn K (closureIn K N) = ⊥ := by
  by_cases hNK : N ≤ K
  · let T := (sublocaleIsoIic K).symm ⟨N, hNK⟩
    have hT : (sublocaleIsoIic K T).1 = N :=
      congrArg Subtype.val ((sublocaleIsoIic K).apply_symm_apply ⟨N, hNK⟩)
    rw [← hT, isNowhereDenseIn_sublocaleIsoIic_iff,
      isNowhereDenseSublocale_iff_sublocaleInterior_closure_eq_bot, ← sublocaleIsoIic_closure,
      ← sublocaleIsoIic_sublocaleInterior, and_iff_right (hT ▸ hNK)]
    exact ⟨fun h ↦ by rw [h, sublocaleIsoIic_bot],
      fun h ↦ (sublocaleIsoIic K).injective (Subtype.ext (h.trans (sublocaleIsoIic_bot K).symm))⟩
  · exact ⟨fun h ↦ False.elim (hNK h.1), fun h ↦ False.elim (hNK h.1)⟩

/-- Coframe supplement criterion `IsNowhereDenseIn N K ↔ N ≤ K ∧ K ≤ (K ⊓ ￢N.closure).closure`. -/
theorem isNowhereDenseIn_iff_le_closure_inf_hnot_closure {N K : Sublocale L} :
    IsNowhereDenseIn N K ↔ N ≤ K ∧ K ≤ (K ⊓ ￢N.closure).closure := by
  rw [isNowhereDenseIn_iff_interiorIn_closureIn_eq_bot, interiorIn_closureIn,
    ← (isComplementedSublocale_closure (K ⊓ ￢N.closure)).le_iff_inf_hnot_eq_bot]

/-- Element criterion `IsNowhereDenseIn N K ↔ N ≤ K ∧ IsDenseElementIn K (N.toNucleus ⊥)`. -/
theorem isNowhereDenseIn_iff_isDenseElementIn_toNucleus_bot {N K : Sublocale L} :
    IsNowhereDenseIn N K ↔ N ≤ K ∧ IsDenseElementIn K (N.toNucleus ⊥) := by
  by_cases hNK : N ≤ K
  · let T := (sublocaleIsoIic K).symm ⟨N, hNK⟩
    have hT : (sublocaleIsoIic K T).1 = N :=
      congrArg Subtype.val ((sublocaleIsoIic K).apply_symm_apply ⟨N, hNK⟩)
    have hbot : (T.toNucleus ⊥ : K).1 = N.toNucleus ⊥ := by
      rw [Sublocale.toNucleus_bot_eq_sInf T, Sublocale.coe_sInf, ← coe_sublocaleIsoIic_apply, hT,
        ← Sublocale.toNucleus_bot_eq_sInf N]
    have hmem : N.toNucleus ⊥ ∈ K := hbot ▸ (T.toNucleus ⊥).2
    rw [← hT, isNowhereDenseIn_sublocaleIsoIic_iff,
      isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot, hT, and_iff_right hNK,
      isDenseElementIn_iff_isDenseElement_subtype hmem]
    exact (show (⟨N.toNucleus ⊥, hmem⟩ : K) = T.toNucleus ⊥ from Subtype.ext hbot.symm) ▸ Iff.rfl
  · exact ⟨fun h ↦ False.elim (hNK h.1), fun h ↦ False.elim (hNK h.1)⟩

/-- Characterization of `IsNowhereDenseIn N (Sublocale.closedSublocale y)`. -/
theorem isNowhereDenseIn_closedSublocale_iff {N : Sublocale L} {y : L} :
    IsNowhereDenseIn N (Sublocale.closedSublocale y) ↔
      y ≤ N.toNucleus ⊥ ∧ N.toNucleus ⊥ ⇨ y = y := by
  rw [isNowhereDenseIn_iff_isDenseElementIn_toNucleus_bot, isDenseElementIn_closedSublocale_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  intro z hz
  rw [Sublocale.mem_closedSublocale_iff]
  exact h.1.trans (Sublocale.toNucleus_bot_eq_sInf N ▸ sInf_le hz)

/-- In a dense sublocale `K`, `IsNowhereDenseIn N K ↔ N ≤ K ∧ IsNowhereDenseSublocale N`. -/
theorem isNowhereDenseIn_of_isDense_iff {N K : Sublocale L} (hK : K.IsDense) :
    IsNowhereDenseIn N K ↔ N ≤ K ∧ IsNowhereDenseSublocale N := by
  rw [isNowhereDenseIn_iff, booleanizationIn_eq_of_isDense hK, isNowhereDenseSublocale_iff]

/-- Every sublocale `N` that is nowhere dense in some sublocale `K` is nowhere dense in `L`. -/
theorem IsNowhereDenseIn.isNowhereDenseSublocale {N K : Sublocale L}
    (hN : IsNowhereDenseIn N K) : IsNowhereDenseSublocale N := by
  rw [isNowhereDenseSublocale_iff_sublocaleInterior_closure_eq_bot]
  set V := sublocaleInterior N.closure
  have hKV_open : IsOpenSublocaleIn (K ⊓ V) K := by
    obtain ⟨v, hv⟩ := isOpenSublocale_iff.mp (isOpenSublocale_sublocaleInterior N.closure)
    exact ⟨v, congrArg (K ⊓ ·) hv⟩
  have hKV_le : K ⊓ V ≤ closureIn K N := inf_le_inf_left K (sublocaleInterior_le N.closure)
  have hKV_bot : K ⊓ V = ⊥ := le_bot_iff.mp <|
    ((le_interiorIn_iff hKV_open).mpr hKV_le).trans_eq
      ((isNowhereDenseIn_iff_interiorIn_closureIn_eq_bot.mp hN).2)
  have hVN : V ⊓ N = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left V hN.1).trans_eq (inf_comm K V ▸ hKV_bot))
  have hVcl : V ⊓ N.closure = ⊥ :=
    (isOpenSublocale_sublocaleInterior N.closure).inf_closure_eq_bot hVN
  exact (inf_eq_left.mpr (sublocaleInterior_le N.closure)).symm.trans hVcl

variable (L) in
/-- The join $\mathrm{Nd}(L)$ of all nowhere dense sublocales of `L`. -/
def nowhereDenseJoin : Sublocale L :=
  sSup {N : Sublocale L | IsNowhereDenseSublocale N}
variable (L) in
/-- Unfolding equation for `nowhereDenseJoin`. -/
theorem nowhereDenseJoin_def :
    nowhereDenseJoin L = sSup {N : Sublocale L | IsNowhereDenseSublocale N} := by rfl
/-- Every nowhere dense sublocale of `L` is contained in `nowhereDenseJoin L`. -/
theorem le_nowhereDenseJoin {N : Sublocale L} (hN : IsNowhereDenseSublocale N) :
    N ≤ nowhereDenseJoin L := le_sSup hN

/-- `Sublocale.booleanization ⊔ nowhereDenseJoin L = ⊤` holds in every frame `L`. -/
theorem booleanization_sup_nowhereDenseJoin :
    (Sublocale.booleanization : Sublocale L) ⊔ nowhereDenseJoin L = ⊤ := by
  rw [eq_top_iff, ← Sublocale.toNucleus_le_toNucleus]
  have htop : (⊤ : Sublocale L).toNucleus = ⊥ := nucleusIsoSublocale.symm.map_top
  rw [htop]
  set j := ((Sublocale.booleanization : Sublocale L) ⊔ nowhereDenseJoin L).toNucleus
  have hjB : j ≤ Nucleus.doubleNegation := by
    rw [← Sublocale.toNucleus_booleanization, Sublocale.toNucleus_le_toNucleus]
    exact le_sup_left
  intro x
  have hnd : IsNowhereDenseSublocale (Sublocale.closedSublocale (x ⊔ xᶜ)) :=
    isNowhereDenseSublocale_closedSublocale_iff.mpr (isDenseElement_sup_compl x)
  have hjx : j ≤ Nucleus.closedNucleus (x ⊔ xᶜ) := by
    rw [← Sublocale.toNucleus_closedSublocale, Sublocale.toNucleus_le_toNucleus]
    exact (le_nowhereDenseJoin hnd).trans le_sup_right
  calc j x
    _ ≤ xᶜᶜ ⊓ ((x ⊔ xᶜ) ⊔ x) := le_inf (hjB x) (hjx x)
    _ = xᶜᶜ ⊓ (x ⊔ xᶜ) := by congr 1; ac_rfl
    _ = xᶜᶜ ⊓ x ⊔ xᶜᶜ ⊓ xᶜ := inf_sup_left xᶜᶜ x xᶜ
    _ = x := by rw [inf_eq_right.mpr le_compl_compl, compl_inf_eq_bot, sup_bot_eq]

/-- `￢Sublocale.booleanization ≤ nowhereDenseJoin L` holds in every frame `L`. -/
theorem hnot_booleanization_le_nowhereDenseJoin :
    ￢(Sublocale.booleanization : Sublocale L) ≤ nowhereDenseJoin L := by
  rw [← top_sdiff', sdiff_le_iff, booleanization_sup_nowhereDenseJoin]

/-- `nowhereDenseJoin L = ⊥` holds if and only if `L` is a Boolean frame. -/
theorem nowhereDenseJoin_eq_bot_iff_isBooleanFrame :
    nowhereDenseJoin L = ⊥ ↔ IsBooleanFrame L where
  mp h := (isBooleanFrame_iff_forall_isDenseElement_eq_top L).mpr fun a ha ↦ by
    have hle : Sublocale.closedSublocale a ≤ ⊥ :=
      (le_nowhereDenseJoin (isNowhereDenseSublocale_closedSublocale_iff.mpr ha)).trans_eq h
    rw [← closedSublocale_top, Sublocale.closedSublocale_le_closedSublocale_iff, top_le_iff] at hle
    exact hle
  mpr h := le_bot_iff.mp <| sSup_le fun N hN ↦ by
    have hB : (Sublocale.booleanization : Sublocale L) = ⊤ :=
      (isBooleanFrame_iff_booleanization_eq_top L).mp h
    exact (inf_top_eq N).symm.trans_le (hB ▸ hN.le)

/-- When `nowhereDenseJoin L` is itself nowhere dense, it equals `￢Sublocale.booleanization`. -/
theorem nowhereDenseJoin_eq_hnot_booleanization
    (h : IsNowhereDenseSublocale (nowhereDenseJoin L)) :
    nowhereDenseJoin L = ￢(Sublocale.booleanization : Sublocale L) :=
  ((IsCompl.of_eq (inf_comm (nowhereDenseJoin L) Sublocale.booleanization ▸ h)
    booleanization_sup_nowhereDenseJoin).hnot_eq).symm

end NowhereDenseSublocales

end Papers.arxiv_2403_05508
