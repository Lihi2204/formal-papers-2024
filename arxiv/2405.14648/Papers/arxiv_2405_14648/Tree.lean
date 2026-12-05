module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. García-García, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "On ideals of affine semigroups and affine semigroups with maximal
   embedding dimension", arXiv:2405.14648, https://arxiv.org/abs/2405.14648. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14648.Ideals

/-!
# `I(S)`-Semigroups, Their Associated Tree `G(𝒥(S))`, and Enumeration by Genus

This module formalizes Section 2 (`\section{$I(S)$-semigroups and its associated tree}`) of
García-García, Tapia-Ramos, and Vigneron-Tenorio (`arXiv:2405.14648`).

## Main declarations

- `Papers.arxiv_2405_14648.IsISemigroup`: `I(S)`-semigroups `T ≤ S` (`T` affine and `T \ {0}` an
  ideal of `S`), together with `isCSemigroup_of_isISemigroup_iff` (Corollary 7)
  and `isISemigroup_iff_subset_pseudoFrobenius`.
- `Papers.arxiv_2405_14648.finite_imsg_sdiff_zero`,
  `Papers.arxiv_2405_14648.imsg_sdiff_zero_eq_minimalsLe_msg`: finiteness and minimal-generator
  characterization of `imsg_S(T \ {0})` (Lemma 8).
- `Papers.arxiv_2405_14648.maxOrderDiff`,
  `Papers.arxiv_2405_14648.isISemigroup_insert_maxOrderDiff`,
  `Papers.arxiv_2405_14648.sdiffMsgSubmonoid`,
  `Papers.arxiv_2405_14648.isISemigroup_sdiff_singleton_iff`: monomial-order maximum difference
  `𝒪_A(B)` and upward/downward tree transitions (Lemma 9 `\label{uptree}` and Lemma 10
  `\label{downtree}`).
- `Papers.arxiv_2405_14648.isTreeChild`, `Papers.arxiv_2405_14648.isTreeChild_iff_exists_imsg`,
  `Papers.arxiv_2405_14648.exists_unique_treeAncestorChain`: tree structure on `𝒥(S)` rooted at
  `S` and characterization of children (Theorem 11).
- `Papers.arxiv_2405_14648.exists_isISemigroup_genus`: existence of `I(S)`-semigroups of every
  genus `g ≥ g(S)` when `𝒞_S` has at least one extremal ray (Proposition 12).
- `Papers.arxiv_2405_14648.treeChildrenSet`, `Papers.arxiv_2405_14648.treeLevelStep`,
  `Papers.arxiv_2405_14648.allISemigroupsUpToGenus`,
  `Papers.arxiv_2405_14648.mem_allISemigroupsUpToGenus_iff`: level-by-level tree enumeration
  algorithm up to a given genus `g ≥ g(S)` (Algorithm 1).

## Source correspondence

Corresponds to Section 2 of `main.tex`
(`arXiv:2405.14648`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14648

open Function

/-! ### `I(S)`-Semigroups, `𝒞`-Semigroup Criterion, and Pseudo-Frobenius Characterization -/

section ISemigroups

variable {p : ℕ}

private lemma nsmul_left_inj_pi_nat {τ : Fin p → ℕ} (hτ : τ ≠ 0) {a b : ℕ}
    (h : a • τ = b • τ) : a = b := by
  have hex : ∃ j, τ j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hτ (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hmul : a * τ j = b * τ j := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun h j
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hj) hmul

/-- An affine semigroup `T ≤ (Fin p → ℕ)` is an `I(S)`-semigroup if `T` is finitely generated and
`T \ {0}` is an ideal of `S`. -/
def IsISemigroup (S T : AddSubmonoid (Fin p → ℕ)) : Prop :=
  IsAffineSemigroup T ∧ IsSemigroupIdeal S ((T : Set (Fin p → ℕ)) \ {0})

/-- Definitional unfolding of `IsISemigroup`. -/
lemma isISemigroup_def (S T : AddSubmonoid (Fin p → ℕ)) :
    IsISemigroup S T ↔
      IsAffineSemigroup T ∧ IsSemigroupIdeal S ((T : Set (Fin p → ℕ)) \ {0}) :=
  Iff.rfl

/-- Explicit elementwise characterization of `IsISemigroup S T`. -/
theorem isISemigroup_iff (S T : AddSubmonoid (Fin p → ℕ)) :
    IsISemigroup S T ↔
      IsAffineSemigroup T ∧ T ≤ S ∧ ∀ t ∈ T, t ≠ 0 → ∀ s ∈ S, t + s ∈ T := by
  constructor
  · rintro ⟨hT_aff, hsub, hideal⟩
    refine ⟨hT_aff, fun t ht ↦ ?_, fun t ht ht0 s hs ↦ ?_⟩
    · by_cases ht0 : t = 0
      · exact ht0 ▸ S.zero_mem
      · exact hsub ⟨ht, ht0⟩
    · exact (hideal t ⟨ht, ht0⟩ s hs).1
  · rintro ⟨hT_aff, hTS, hadd⟩
    refine ⟨hT_aff, fun t ht ↦ hTS ht.1, fun t ht s hs ↦ ?_⟩
    have hts_ne : t + s ≠ 0 := fun h0 ↦ ht.2 (add_eq_zero.mp h0).1
    exact ⟨hadd t ht.1 ht.2 s hs, hts_ne⟩

/-- Every `I(S)`-semigroup is a submonoid of `S`. -/
theorem isISemigroup_le {S T : AddSubmonoid (Fin p → ℕ)} (hT : IsISemigroup S T) : T ≤ S :=
  ((isISemigroup_iff S T).mp hT).2.1

/-- Every affine semigroup `S` is an `I(S)`-semigroup of itself. -/
theorem isISemigroup_self {S : AddSubmonoid (Fin p → ℕ)} (hS : IsAffineSemigroup S) :
    IsISemigroup S S := by
  rw [isISemigroup_iff]
  exact ⟨hS, le_rfl, fun t ht _ s hs ↦ S.add_mem ht hs⟩

/-- If `P` is an ideal of `S` and `P ∪ {0}` is an affine semigroup, then `P ∪ {0}` is an
`I(S)`-semigroup. -/
theorem isISemigroup_idealSubmonoid {S : AddSubmonoid (Fin p → ℕ)} {P : Set (Fin p → ℕ)}
    (hP : IsSemigroupIdeal S P) (hT : IsAffineSemigroup (idealSubmonoid P hP)) :
    IsISemigroup S (idealSubmonoid P hP) := by
  rw [isISemigroup_iff]
  refine ⟨hT, idealSubmonoid_le hP, fun t ht ht0 s hs ↦ ?_⟩
  rcases ht with rfl | htP
  · exact (ht0 rfl).elim
  · exact Or.inr (hP.2 t htP s hs)

/-- Any `I(S)`-semigroup `T` equals `idealSubmonoid ((T : Set _) \ {0}) hT.2`. -/
theorem idealSubmonoid_sdiff_zero_eq {S T : AddSubmonoid (Fin p → ℕ)} (hT : IsISemigroup S T) :
    idealSubmonoid ((T : Set (Fin p → ℕ)) \ {0}) hT.2 = T := by
  ext x
  simp only [mem_idealSubmonoid_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hxT, _⟩)
    · exact T.zero_mem
    · exact hxT
  · intro hxT
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr ⟨hxT, hx0⟩

/-- `T \ {0}` is non-empty if and only if `T ≠ ⊥`. -/
theorem sdiff_zero_nonempty_iff_ne_bot (T : AddSubmonoid (Fin p → ℕ)) :
    ((T : Set (Fin p → ℕ)) \ {0}).Nonempty ↔ T ≠ ⊥ := by
  constructor
  · rintro ⟨x, hxT, hx0⟩ hbot
    rw [hbot] at hxT
    exact hx0 (AddSubmonoid.mem_bot.mp hxT)
  · intro hne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext x
    simp only [AddSubmonoid.mem_bot]
    constructor
    · intro hxT
      by_contra hx0
      have hx_mem : x ∈ (T : Set (Fin p → ℕ)) \ {0} := ⟨hxT, hx0⟩
      rw [hemp] at hx_mem
      exact hx_mem
    · rintro rfl
      exact T.zero_mem

/-- Every non-trivial `I(S)`-semigroup `T` of a `𝒞`-semigroup `S` has the same integer cone as `S`.
-/
theorem coneOfSet_eq_of_isISemigroup {S T : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) (hT : IsISemigroup S T) (hT_ne : T ≠ ⊥) :
    coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) := by
  have hP_ne : ((T : Set (Fin p → ℕ)) \ {0}).Nonempty :=
    (sdiff_zero_nonempty_iff_ne_bot T).mpr hT_ne
  refine le_antisymm (coneOfSet_mono (isISemigroup_le hT)) ?_
  have hcone_sdiff : coneOfSet ((T : Set (Fin p → ℕ)) \ {0}) = coneOfSet (T : Set (Fin p → ℕ)) := by
    have heq := coneOfSet_idealSubmonoid hT.2
    rw [idealSubmonoid_sdiff_zero_eq hT] at heq
    exact heq.symm
  rw [← hcone_sdiff]
  intro τ hτS
  by_contra hτP
  have hτ_ne : τ ≠ 0 := by
    rintro rfl
    exact hτP (coneOfSet _).zero_mem
  obtain ⟨x, hxP⟩ := hP_ne
  have hinf_S : {k : ℕ | k • τ ∈ S}.Infinite := by
    have hinj : Injective (fun k : ℕ ↦ k • τ) :=
      fun _ _ hab ↦ nsmul_left_inj_pi_nat hτ_ne hab
    have hrange_inf : (Set.range (fun k : ℕ ↦ k • τ)).Infinite :=
      Set.infinite_range_of_injective hinj
    have hdiff_inf : (Set.range (fun k : ℕ ↦ k • τ) \ gapSet S).Infinite :=
      hrange_inf.sdiff hS.2
    refine Set.Infinite.mono ?_ (hdiff_inf.preimage Set.sdiff_subset)
    rintro k ⟨⟨m, hmk⟩, hnot_gap⟩
    have hm_eq : m = k := hinj hmk
    subst hm_eq
    by_contra hmS
    exact hnot_gap ⟨(coneOfSet (S : Set (Fin p → ℕ))).nsmul_mem hτS m, hmS⟩
  have hconeP_fg : (coneOfSet ((T : Set (Fin p → ℕ)) \ {0})).FG := by
    rw [hcone_sdiff]
    exact coneOfSet_fg_of_fg hT.1
  obtain ⟨A, hA⟩ := AddSubmonoid.isAddFG_iff.mp hconeP_fg
  have hex_cl : ∀ u ∈ AddSubmonoid.closure (A : Set (Fin p → ℕ)),
      ∃ coeff : A → ℕ, ∑ a : A, coeff a • a.1 = u := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem g hg =>
      refine ⟨fun f ↦ if f = ⟨g, hg⟩ then 1 else 0, ?_⟩
      simp
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ iha ihb =>
      obtain ⟨ca, hca⟩ := iha
      obtain ⟨cb, hcb⟩ := ihb
      exact ⟨ca + cb, by simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hca, hcb]⟩
  have hex_k : ∀ k ∈ {k : ℕ | k • τ ∈ S},
      ∃ coeff : A → ℕ, ∑ a : A, coeff a • a.1 = x + k • τ := by
    intro k hkS
    have hxk_P : x + k • τ ∈ (T : Set (Fin p → ℕ)) \ {0} := hT.2.2 x hxP (k • τ) hkS
    have hcl_mem : x + k • τ ∈ AddSubmonoid.closure (A : Set (Fin p → ℕ)) := by
      rw [hA]
      exact subset_coneOfSet _ hxk_P
    exact hex_cl _ hcl_mem
  let coeff_k : {k : ℕ // k • τ ∈ S} → (A → ℕ) := fun k ↦ Classical.choose (hex_k k.1 k.2)
  have hcoeff_k : ∀ k : {k : ℕ // k • τ ∈ S}, ∑ a : A, coeff_k k a • a.1 = x + k.1 • τ :=
    fun k ↦ Classical.choose_spec (hex_k k.1 k.2)
  have : Infinite {k : ℕ // k • τ ∈ S} := hinf_S.to_subtype
  have hcoeff_inj : Injective coeff_k := by
    intro k₁ k₂ h12
    have hsum1 := hcoeff_k k₁
    rw [h12, hcoeff_k k₂] at hsum1
    exact Subtype.ext (nsmul_left_inj_pi_nat hτ_ne (add_left_cancel hsum1.symm))
  let eA : (A → ℕ) ≃ (Fin (Fintype.card A) → ℕ) :=
    Equiv.piCongrLeft' (fun _ ↦ ℕ) (Fintype.equivFin A)
  have hnot_anti : ¬ ∀ u ∈ Set.range (eA ∘ coeff_k), ∀ v ∈ Set.range (eA ∘ coeff_k),
      u ≤ v → u = v := by
    intro hanti
    have hfin := finite_antichain_pi_nat (Fintype.card A) _ hanti
    have : Finite (Set.range (eA ∘ coeff_k)) := hfin.to_subtype
    have : Finite {k : ℕ // k • τ ∈ S} :=
      Finite.of_injective (Set.rangeFactorization (eA ∘ coeff_k))
        (fun a b h ↦ (eA.injective.comp hcoeff_inj) (congrArg Subtype.val h))
    exact not_finite {k : ℕ // k • τ ∈ S}
  push Not at hnot_anti
  obtain ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, hle12, hne12⟩ := hnot_anti
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hne12 (by simp [h])
  have hcle : coeff_k k₁ ≤ coeff_k k₂ := fun a ↦ by
    simpa [eA] using hle12 (Fintype.equivFin A a)
  have hk_lt : k₁.1 < k₂.1 := by
    by_contra hk_ge
    push Not at hk_ge
    have hsum_le : x + k₂.1 • τ ≤ x + k₁.1 • τ := fun j ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right (τ j) hk_ge) (x j)
    have hsum_ge : x + k₁.1 • τ ≤ x + k₂.1 • τ := by
      rw [← hcoeff_k k₁, ← hcoeff_k k₂]
      intro j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_le_sum fun a _ ↦ Nat.mul_le_mul_right (a.1 j) (hcle a)
    exact hk_ne (Subtype.ext (nsmul_left_inj_pi_nat hτ_ne
      (add_left_cancel (le_antisymm hsum_ge hsum_le))))
  have hdiff_coneP : (k₂.1 - k₁.1) • τ ∈ coneOfSet ((T : Set (Fin p → ℕ)) \ {0}) := by
    rw [← hA]
    have heq_sum : (k₂.1 - k₁.1) • τ = ∑ a : A, (coeff_k k₂ a - coeff_k k₁ a) • a.1 := by
      ext j
      have h1 := congrFun (hcoeff_k k₁) j
      have h2 := congrFun (hcoeff_k k₂) j
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      have hsum_sub : (∑ a : A, (coeff_k k₂ a - coeff_k k₁ a) * a.1 j) +
          ∑ a : A, coeff_k k₁ a * a.1 j = ∑ a : A, coeff_k k₂ a * a.1 j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Nat.add_mul, Nat.sub_add_cancel (hcle a)]
      rw [Nat.sub_mul]
      omega
    rw [heq_sum]
    exact AddSubmonoid.sum_mem _ fun a _ ↦
      (AddSubmonoid.closure (A : Set (Fin p → ℕ))).nsmul_mem (AddSubmonoid.subset_closure a.2) _
  exact hτP ((nsmul_mem_coneOfSet_iff _ (Nat.sub_pos_of_lt hk_lt) τ).mp hdiff_coneP)

/-- Every non-trivial `I(S)`-semigroup `T` of a `𝒞`-semigroup `S` is itself a `𝒞`-semigroup. -/
theorem isCSemigroup_of_isISemigroup {S T : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) (hT : IsISemigroup S T) (hT_ne : T ≠ ⊥) :
    IsCSemigroup T := by
  have hcone := coneOfSet_eq_of_isISemigroup hS hT hT_ne
  have hP_ne : ((T : Set (Fin p → ℕ)) \ {0}).Nonempty :=
    (sdiff_zero_nonempty_iff_ne_bot T).mpr hT_ne
  have hcone_sdiff : coneOfSet ((T : Set (Fin p → ℕ)) \ {0}) = coneOfSet (S : Set (Fin p → ℕ)) := by
    have heq := coneOfSet_idealSubmonoid hT.2
    rw [idealSubmonoid_sdiff_zero_eq hT, hcone] at heq
    exact heq.symm
  have hmeet := (isAffineSemigroup_and_coneOfSet_eq_iff hS.1 hT.2).mp
    ⟨by rw [idealSubmonoid_sdiff_zero_eq hT]; exact hT.1, hcone_sdiff⟩
  have hCS := (isCSemigroup_idealSubmonoid_iff hS hT.2 hP_ne).mpr ?_
  · rwa [idealSubmonoid_sdiff_zero_eq hT] at hCS
  · classical
    have : Finite (ExtremalRay S) := finite_extremalRay hS.1
    have : Fintype (ExtremalRay S) := Fintype.ofFinite (ExtremalRay S)
    let y_τ : ExtremalRay S → (Fin p → ℕ) := fun τ ↦ Classical.choose (hmeet τ)
    have hy_τ : ∀ τ : ExtremalRay S,
        y_τ τ ∈ (((T : Set (Fin p → ℕ)) \ {0}) \ {0}) ∩ extremalRaySet τ :=
      fun τ ↦ Classical.choose_spec (hmeet τ)
    refine ⟨Finset.univ.image y_τ, ?_, ?_⟩
    · rw [Finset.coe_image]
      rintro _ ⟨τ, -, rfl⟩
      exact (hy_τ τ).1
    · intro τ
      exact ⟨y_τ τ, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ τ)),
        (hy_τ τ).2⟩

/-- For a `𝒞`-semigroup `S` and a non-trivial `I(S)`-semigroup `T`, `S \ T` is finite. -/
theorem finite_sdiff_of_isISemigroup {S T : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) (hT : IsISemigroup S T) (hT_ne : T ≠ ⊥) :
    ((S : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ))).Finite := by
  have hCS_T := isCSemigroup_of_isISemigroup hS hT hT_ne
  have hcone := coneOfSet_eq_of_isISemigroup hS hT hT_ne
  refine hCS_T.2.subset fun x hx ↦ ⟨?_, hx.2⟩
  rw [hcone]
  exact closure_le_coneOfSet _ (AddSubmonoid.subset_closure hx.1)

/-- When `T ≤ S` and `coneOfSet T = coneOfSet S`, `gapSet S ⊆ gapSet T`. -/
theorem gapSet_subset_of_coneOfSet_eq {S T : AddSubmonoid (Fin p → ℕ)}
    (hTS : T ≤ S) (hcone : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ))) :
    gapSet S ⊆ gapSet T := by
  intro x hx
  rw [mem_gapSet_iff] at hx ⊢
  exact ⟨hcone ▸ hx.1, fun hxT ↦ hx.2 (hTS hxT)⟩

/-- For a `𝒞`-semigroup `S` and a non-trivial `I(S)`-semigroup `T`, `genus S ≤ genus T`, with
equality if and only if `T = S`. -/
theorem genus_le_and_eq_iff_of_isISemigroup {S T : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) (hT : IsISemigroup S T) (hT_ne : T ≠ ⊥) :
    genus S ≤ genus T ∧ (genus S = genus T ↔ T = S) := by
  have hCS_T := isCSemigroup_of_isISemigroup hS hT hT_ne
  have hcone := coneOfSet_eq_of_isISemigroup hS hT hT_ne
  have hTS := isISemigroup_le hT
  have hsub := gapSet_subset_of_coneOfSet_eq hTS hcone
  refine ⟨Set.ncard_le_ncard hsub hCS_T.2, ?_⟩
  constructor
  · intro heq
    have hgap_eq : gapSet S = gapSet T := Set.eq_of_subset_of_ncard_le hsub heq.ge hCS_T.2
    refine le_antisymm hTS fun s hsS ↦ ?_
    by_contra hsT
    have hs_gapT : s ∈ gapSet T :=
      ⟨hcone ▸ closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS), hsT⟩
    rw [← hgap_eq] at hs_gapT
    exact hs_gapT.2 hsS
  · rintro rfl
    rfl

/-- Characterization of when a non-trivial `I(S)`-semigroup `T` of a `𝒞`-semigroup `S` is itself a
`𝒞`-semigroup: if and only if there exists a finite subset `Y ⊆ T \ {0}` meeting every extremal
ray of `𝒞_S`. -/
theorem isCSemigroup_of_isISemigroup_iff {S T : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) (hT : IsISemigroup S T) (hT_ne : T ≠ ⊥) :
    IsCSemigroup T ↔
      ∃ Y : Finset (Fin p → ℕ), (Y : Set (Fin p → ℕ)) ⊆ (T : Set (Fin p → ℕ)) \ {0} ∧
        ∀ τ : ExtremalRay S, ((Y : Set (Fin p → ℕ)) ∩ extremalRaySet τ).Nonempty := by
  have hP_ne : ((T : Set (Fin p → ℕ)) \ {0}).Nonempty :=
    (sdiff_zero_nonempty_iff_ne_bot T).mpr hT_ne
  have hiff := isCSemigroup_idealSubmonoid_iff hS hT.2 hP_ne
  rw [idealSubmonoid_sdiff_zero_eq hT] at hiff
  have hsdiff : ((T : Set (Fin p → ℕ)) \ {0}) \ {0} = (T : Set (Fin p → ℕ)) \ {0} := by
    ext x
    simp
  rwa [hsdiff] at hiff

/-- Pseudo-Frobenius characterization of `I(S)`-semigroups: for a `𝒞`-semigroup `S` and a submonoid
`T ≤ S` with `𝒞_T = 𝒞_S`, `T` is an `I(S)`-semigroup if and only if `S ⊆ T ∪ PF(T)`. -/
theorem isISemigroup_iff_subset_pseudoFrobenius {S T : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) (hTS : T ≤ S)
    (hcone : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ))) :
    IsISemigroup S T ↔
      (S : Set (Fin p → ℕ)) ⊆ (T : Set (Fin p → ℕ)) ∪ pseudoFrobeniusSet T := by
  constructor
  · intro hT s hsS
    by_cases hsT : s ∈ T
    · exact Or.inl hsT
    · refine Or.inr ⟨⟨?_, hsT⟩, fun t htT ht0 ↦ ?_⟩
      · rw [hcone]
        exact closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS)
      · rw [add_comm]
        exact ((isISemigroup_iff S T).mp hT).2.2 t htT ht0 s hsS
  · intro hsub
    have hideal : IsSemigroupIdeal S ((T : Set (Fin p → ℕ)) \ {0}) := by
      refine ⟨fun t ht ↦ hTS ht.1, fun t ht s hsS ↦ ?_⟩
      have hts_ne : t + s ≠ 0 := fun h0 ↦ ht.2 (add_eq_zero.mp h0).1
      refine ⟨?_, hts_ne⟩
      rcases hsub hsS with hsT | hsPF
      · exact T.add_mem ht.1 hsT
      · rw [add_comm]
        exact hsPF.2 t ht.1 ht.2
    have hT_eq : idealSubmonoid ((T : Set (Fin p → ℕ)) \ {0}) hideal = T := by
      ext x
      simp only [mem_idealSubmonoid_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨?_, fun hxT ↦ if hx0 : x = 0 then Or.inl hx0 else Or.inr ⟨hxT, hx0⟩⟩
      rintro (rfl | ⟨hxT, _⟩)
      · exact T.zero_mem
      · exact hxT
    have hcone_sdiff :
        coneOfSet ((T : Set (Fin p → ℕ)) \ {0}) = coneOfSet (S : Set (Fin p → ℕ)) := by
      have heq := coneOfSet_idealSubmonoid hideal
      rw [hT_eq, hcone] at heq
      exact heq.symm
    have haff : IsAffineSemigroup (idealSubmonoid ((T : Set (Fin p → ℕ)) \ {0}) hideal) := by
      rw [isAffineSemigroup_idealSubmonoid_iff hideal, hcone_sdiff]
      exact coneOfSet_fg_of_fg hS.1
    rw [hT_eq] at haff
    exact ⟨haff, hideal⟩

end ISemigroups

/-! ### Ideal Minimal Generating Systems of `I(S)`-Semigroups -/

section IdealMinimalGenerators

variable {p : ℕ}

/-- For an affine semigroup `S` and an `I(S)`-semigroup `T`, `imsg_S(T \ {0})` is finite. -/
theorem finite_imsg_sdiff_zero {S T : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hT : IsISemigroup S T) :
    (imsg S ((T : Set (Fin p → ℕ)) \ {0})).Finite :=
  (imsg_unique_spec hS hT.2).2.1

/-- For an affine semigroup `S` and an `I(S)`-semigroup `T`, `imsg_S(T \ {0})` coincides with
`Minimals_{\leq_S}(msg(T))`. -/
theorem imsg_sdiff_zero_eq_minimalsLe_msg {S T : AddSubmonoid (Fin p → ℕ)}
    (_hS : IsAffineSemigroup S) (hT : IsISemigroup S T) :
    let _ : T.FG := hT.1
    imsg S ((T : Set (Fin p → ℕ)) \ {0}) =
      minimalsLe (S : Set (Fin p → ℕ)) (msg T : Set (Fin p → ℕ)) := by
  let _ : T.FG := hT.1
  have hTS := isISemigroup_le hT
  have hmsg_sub : (msg T : Set (Fin p → ℕ)) ⊆ (T : Set (Fin p → ℕ)) \ {0} := fun x hx ↦
    ⟨msg_subset T hx, fun h0 ↦ zero_notMem_msg T (h0 ▸ hx)⟩
  ext x
  simp only [imsg_eq_minimalsLe, mem_minimalsLe_iff, Set.mem_sdiff, SetLike.mem_coe,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hxT, hx0⟩, hmin⟩
    have hx_msg : x ∈ msg T := by
      rw [mem_msg_iff]
      refine ⟨hxT, hx0, fun a haT b hbT hab ↦ ?_⟩
      by_contra hboth
      push Not at hboth
      obtain ⟨ha0, hb0⟩ := hboth
      have hax : a = x := hmin a ⟨haT, ha0⟩ ⟨b, hTS hbT, hab⟩
      have hb_zero : b = 0 := by
        ext j
        have hj := congrFun (hax ▸ hab : x + b = x) j
        simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
        omega
      exact hb0 hb_zero
    exact ⟨hx_msg, fun y hy_msg hyx ↦ hmin y (hmsg_sub hy_msg) hyx⟩
  · rintro ⟨hx_msg, hmin_msg⟩
    refine ⟨⟨msg_subset T hx_msg, fun h0 ↦ zero_notMem_msg T (h0 ▸ hx_msg)⟩, ?_⟩
    rintro y ⟨hyT, hy0⟩ ⟨s, hsS, hyx⟩
    have hex_z : ∀ u ∈ AddSubmonoid.closure (msg T : Set (Fin p → ℕ)),
        u ≠ 0 → ∃ z ∈ msg T, ∃ t ∈ T, z + t = u := by
      intro u hu
      induction hu using AddSubmonoid.closure_induction with
      | mem g hg =>
        intro _
        exact ⟨g, hg, 0, T.zero_mem, add_zero g⟩
      | zero =>
        intro h0
        exact (h0 rfl).elim
      | add a b ha hb iha ihb =>
        intro hab0
        by_cases ha0 : a = 0
        · subst ha0
          simpa using ihb (by simpa using hab0)
        · obtain ⟨z, hz, t, ht, hzt⟩ := iha ha0
          have hbT : b ∈ T := closure_msg_eq T ▸ hb
          exact ⟨z, hz, t + b, T.add_mem ht hbT, by rw [← add_assoc, hzt]⟩
    have hy_cl : y ∈ AddSubmonoid.closure (msg T : Set (Fin p → ℕ)) := by
      rw [closure_msg_eq]
      exact hyT
    obtain ⟨z, hz_msg, t, htT, hzt⟩ := hex_z y hy_cl hy0
    have hzx : z = x := hmin_msg z hz_msg ⟨t + s, S.add_mem (hTS htT) hsS, by
      rw [← add_assoc, hzt, hyx]⟩
    have hts_zero : t + s = 0 := by
      ext j
      have heq : x + (t + s) = x := by
        calc
          x + (t + s) = z + (t + s) := by rw [hzx]
          _ = (z + t) + s := (add_assoc z t s).symm
          _ = y + s := by rw [hzt]
          _ = x := hyx
      have hj := congrFun heq j
      simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
      omega
    have hs_zero : s = 0 := (add_eq_zero.mp hts_zero).2
    simpa [hs_zero] using hyx

end IdealMinimalGenerators

/-! ### Monomial-Order Maximum Difference and Upward/Downward Tree Transitions -/

section TreeTransitions

variable {p : ℕ}

/-- Given two subsets `A, B ⊆ (Fin p → ℕ)` such that `A \ B` is finite and non-empty,
`maxOrderDiff m A B` denotes `𝒪_A(B) = max_preceq(A \ B)` (defaulting to `0` otherwise). -/
noncomputable def maxOrderDiff (m : MonomialOrder (Fin p)) (A B : Set (Fin p → ℕ)) :
    Fin p → ℕ :=
  by
    classical
    exact if h : (A \ B).Finite ∧ (A \ B).Nonempty then
      (monomialOrderEquiv m).symm
        ((h.1.image (monomialOrderEquiv m)).toFinset.max'
          (by simpa using h.2.image (monomialOrderEquiv m)))
    else 0

/-- When `A \ B` is finite and non-empty, `maxOrderDiff m A B` belongs to `A \ B` and is the unique
maximum of `A \ B` under `m`. -/
theorem maxOrderDiff_spec (m : MonomialOrder (Fin p)) {A B : Set (Fin p → ℕ)}
    (hfin : (A \ B).Finite) (hne : (A \ B).Nonempty) :
    maxOrderDiff m A B ∈ A \ B ∧
      ∀ x ∈ A \ B, monomialOrderEquiv m x ≤ monomialOrderEquiv m (maxOrderDiff m A B) := by
  classical
  have hcond : (A \ B).Finite ∧ (A \ B).Nonempty := ⟨hfin, hne⟩
  have hval : maxOrderDiff m A B =
      (monomialOrderEquiv m).symm
        ((hfin.image (monomialOrderEquiv m)).toFinset.max'
          (by simpa using hne.image (monomialOrderEquiv m))) := by
    simp [maxOrderDiff, hcond]
  rw [hval]
  set M := (hfin.image (monomialOrderEquiv m)).toFinset.max'
    (by simpa using hne.image (monomialOrderEquiv m))
  have hM_mem : M ∈ (hfin.image (monomialOrderEquiv m)).toFinset := Finset.max'_mem _ _
  rw [Set.Finite.mem_toFinset, Set.mem_image] at hM_mem
  obtain ⟨g, hg, hgm⟩ := hM_mem
  have hsymm : (monomialOrderEquiv m).symm M = g := by
    rw [← hgm]
    exact (monomialOrderEquiv m).symm_apply_apply g
  rw [hsymm]
  refine ⟨hg, fun x hx ↦ ?_⟩
  rw [hgm]
  exact Finset.le_max' _ _ ((hfin.image (monomialOrderEquiv m)).mem_toFinset.mpr ⟨x, hx, rfl⟩)

/-- `frobeniusElem m S` equals `maxOrderDiff m (coneOfSet (S : Set _)) (S : Set _)`. -/
theorem frobeniusElem_eq_maxOrderDiff (m : MonomialOrder (Fin p)) (S : AddSubmonoid (Fin p → ℕ)) :
    frobeniusElem m S = maxOrderDiff m (coneOfSet (S : Set (Fin p → ℕ))) (S : Set (Fin p → ℕ)) :=
  rfl

private lemma sdiff_nonempty_of_le_ne {S T : AddSubmonoid (Fin p → ℕ)}
    (hTS : T ≤ S) (hTS_ne : T ≠ S) :
    ((S : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ))).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hemp
  exact hTS_ne (le_antisymm hTS fun s hsS ↦ by_contra fun hsT ↦ hemp s ⟨hsS, hsT⟩)

/-- Adjoining `𝒪_S(T)` to a proper non-trivial `I(S)`-semigroup `T` yields the submonoid with
carrier `insert (maxOrderDiff m S T) (T : Set (Fin p → ℕ))`. -/
theorem coe_sup_closure_maxOrderDiff (m : MonomialOrder (Fin p))
    {S T : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (hT : IsISemigroup S T)
    (hT_ne : T ≠ ⊥) (hTS_ne : T ≠ S) :
    ((T ⊔ AddSubmonoid.closure {maxOrderDiff m S T} : AddSubmonoid (Fin p → ℕ)) :
        Set (Fin p → ℕ)) =
      insert (maxOrderDiff m S T) (T : Set (Fin p → ℕ)) := by
  have hTS := isISemigroup_le hT
  have hfin := finite_sdiff_of_isISemigroup hS hT hT_ne
  obtain ⟨⟨hxS, hxT⟩, hxmax⟩ := maxOrderDiff_spec m hfin (sdiff_nonempty_of_le_ne hTS hTS_ne)
  set x := maxOrderDiff m S T
  have hx0 : x ≠ 0 := fun h0 ↦ hxT (h0 ▸ T.zero_mem)
  have hadd_mem : ∀ {s : Fin p → ℕ}, s ∈ S → s ≠ 0 → x + s ∈ T := by
    intro s hsS hs0
    by_contra hnotT
    have hmem : x + s ∈ (S : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ)) :=
      ⟨S.add_mem hxS hsS, hnotT⟩
    have hle := hxmax (x + s) hmem
    have hlt : monomialOrderEquiv m x < monomialOrderEquiv m (x + s) := by
      have h0s := monomialOrderEquiv_zero_lt (m := m) hs0
      have := add_lt_add_right h0s (monomialOrderEquiv m x)
      simpa using this
    exact not_lt_of_ge hle hlt
  let M : AddSubmonoid (Fin p → ℕ) :=
    { carrier := insert x (T : Set (Fin p → ℕ))
      zero_mem' := Or.inr T.zero_mem
      add_mem' := by
        rintro a b (rfl | haT) (rfl | hbT)
        · exact Or.inr (hadd_mem hxS hx0)
        · by_cases hb0 : b = 0
          · subst hb0
            exact Or.inl (add_zero x)
          · exact Or.inr (hadd_mem (hTS hbT) hb0)
        · by_cases ha0 : a = 0
          · subst ha0
            exact Or.inl (zero_add x)
          · rw [add_comm]
            exact Or.inr (hadd_mem (hTS haT) ha0)
        · exact Or.inr (T.add_mem haT hbT) }
  have heqM : T ⊔ AddSubmonoid.closure {x} = M := by
    refine le_antisymm ?_ ?_
    · refine sup_le (fun t htT ↦ Or.inr htT) (AddSubmonoid.closure_le.mpr ?_)
      rintro y rfl
      exact Or.inl rfl
    · rintro y (rfl | hyT)
      · exact AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)
      · exact AddSubmonoid.mem_sup_left hyT
  rw [heqM]
  rfl

/-- Upward tree transition: if `S` is a `𝒞`-semigroup and `T ≠ S` is a non-trivial `I(S)`-semigroup,
then `T ∪ {𝒪_S(T)}` is an `I(S)`-semigroup. -/
theorem isISemigroup_insert_maxOrderDiff (m : MonomialOrder (Fin p))
    {S T : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (hT : IsISemigroup S T)
    (hT_ne : T ≠ ⊥) (hTS_ne : T ≠ S) :
    IsISemigroup S (T ⊔ AddSubmonoid.closure {maxOrderDiff m S T}) := by
  have hTS := isISemigroup_le hT
  have hfin := finite_sdiff_of_isISemigroup hS hT hT_ne
  obtain ⟨⟨hxS, hxT⟩, hxmax⟩ := maxOrderDiff_spec m hfin (sdiff_nonempty_of_le_ne hTS hTS_ne)
  set x := maxOrderDiff m S T
  have hcoe := coe_sup_closure_maxOrderDiff m hS hT hT_ne hTS_ne
  have hfg_single : (AddSubmonoid.closure ({x} : Set (Fin p → ℕ))).FG :=
    AddSubmonoid.isAddFG_iff.mpr ⟨{x}, by simp⟩
  rw [isISemigroup_iff]
  refine ⟨AddSubmonoid.FG.sup hT.1 hfg_single, ?_, ?_⟩
  · intro y hy
    change y ∈ ((T ⊔ AddSubmonoid.closure {x} : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ)) at hy
    rw [hcoe] at hy
    rcases hy with rfl | hyT
    · exact hxS
    · exact hTS hyT
  · intro y hy hy0 s hsS
    change y ∈ ((T ⊔ AddSubmonoid.closure {x} : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ)) at hy
    change y + s ∈ ((T ⊔ AddSubmonoid.closure {x} : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ))
    rw [hcoe] at hy ⊢
    rcases hy with rfl | hyT
    · by_cases hs0 : s = 0
      · subst hs0
        exact Or.inl (add_zero x)
      · refine Or.inr ?_
        by_contra hnotT
        have hmem : x + s ∈ (S : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ)) :=
          ⟨S.add_mem hxS hsS, hnotT⟩
        have hle := hxmax (x + s) hmem
        have hlt : monomialOrderEquiv m x < monomialOrderEquiv m (x + s) := by
          have h0s := monomialOrderEquiv_zero_lt (m := m) hs0
          have := add_lt_add_right h0s (monomialOrderEquiv m x)
          simpa using this
        exact not_lt_of_ge hle hlt
    · exact Or.inr (((isISemigroup_iff S T).mp hT).2.2 y hyT hy0 s hsS)

/-- Removing a minimal generator `x ∈ msg T` from an affine submonoid `T` yields an additive
submonoid `sdiffMsgSubmonoid T hx` with carrier `(T : Set (Fin p → ℕ)) \ {x}`. -/
def sdiffMsgSubmonoid (T : AddSubmonoid (Fin p → ℕ)) [T.FG] {x : Fin p → ℕ}
    (hx : x ∈ msg T) : AddSubmonoid (Fin p → ℕ) where
  carrier := (T : Set (Fin p → ℕ)) \ {x}
  zero_mem' := ⟨T.zero_mem, fun h0 ↦ zero_notMem_msg T (h0 ▸ hx)⟩
  add_mem' {a b} ha hb := by
    refine ⟨T.add_mem ha.1 hb.1, fun hab ↦ ?_⟩
    rcases ((mem_msg_iff T).mp hx).2.2 a ha.1 b hb.1 hab with rfl | rfl
    · exact hb.2 (by simpa using hab)
    · exact ha.2 (by simpa using hab)

/-- Carrier set of `sdiffMsgSubmonoid T hx`. -/
@[simp]
lemma coe_sdiffMsgSubmonoid (T : AddSubmonoid (Fin p → ℕ)) [T.FG] {x : Fin p → ℕ}
    (hx : x ∈ msg T) :
    (sdiffMsgSubmonoid T hx : Set (Fin p → ℕ)) = (T : Set (Fin p → ℕ)) \ {x} :=
  rfl

/-- Membership in `sdiffMsgSubmonoid T hx`. -/
@[simp, grind =]
lemma mem_sdiffMsgSubmonoid_iff (T : AddSubmonoid (Fin p → ℕ)) [T.FG] {x : Fin p → ℕ}
    (hx : x ∈ msg T) {y : Fin p → ℕ} :
    y ∈ sdiffMsgSubmonoid T hx ↔ y ∈ T ∧ y ≠ x :=
  Iff.rfl

/-- Removing any minimal generator `x ∈ msg T` from an affine submonoid `T` preserves finite
generation. -/
theorem isAffineSemigroup_sdiffMsgSubmonoid (T : AddSubmonoid (Fin p → ℕ)) [T.FG]
    {x : Fin p → ℕ} (hx : x ∈ msg T) :
    IsAffineSemigroup (sdiffMsgSubmonoid T hx) := by
  classical
  let G₁ : Finset (Fin p → ℕ) := (msg T).erase x
  let G₂ : Finset (Fin p → ℕ) := ((msg T) ×ˢ (msg T)).image fun q ↦ q.1 + q.2
  let G₃ : Finset (Fin p → ℕ) :=
    ((msg T) ×ˢ ((msg T) ×ˢ (msg T))).image fun q ↦ q.1 + (q.2.1 + q.2.2)
  let G : Finset (Fin p → ℕ) := G₁ ∪ G₂ ∪ G₃
  have hG_sub : (G : Set (Fin p → ℕ)) ⊆ (sdiffMsgSubmonoid T hx : Set (Fin p → ℕ)) := by
    intro y hy
    simp only [G, Finset.coe_union, Set.mem_union, Finset.mem_coe, G₁, G₂, G₃, Finset.mem_erase,
      Finset.mem_image, Finset.mem_product] at hy
    rcases hy with (⟨hyx, hy_msg⟩ | ⟨⟨a, b⟩, ⟨ha_msg, hb_msg⟩, rfl⟩) |
        ⟨⟨a, b, c⟩, ⟨ha_msg, hb_msg, hc_msg⟩, rfl⟩
    · exact ⟨msg_subset T hy_msg, hyx⟩
    · refine ⟨T.add_mem (msg_subset T ha_msg) (msg_subset T hb_msg), fun hab ↦ ?_⟩
      rcases ((mem_msg_iff T).mp hx).2.2 a (msg_subset T ha_msg) b (msg_subset T hb_msg) hab with
        rfl | rfl
      · exact zero_notMem_msg T ha_msg
      · exact zero_notMem_msg T hb_msg
    · have hbcT : b + c ∈ T := T.add_mem (msg_subset T hb_msg) (msg_subset T hc_msg)
      refine ⟨T.add_mem (msg_subset T ha_msg) hbcT, fun habc ↦ ?_⟩
      rcases ((mem_msg_iff T).mp hx).2.2 a (msg_subset T ha_msg) (b + c) hbcT habc with
        rfl | hbc0
      · exact zero_notMem_msg T ha_msg
      · exact zero_notMem_msg T ((add_eq_zero.mp hbc0).1 ▸ hb_msg)
  have hsum_ge2 : ∀ k : ℕ, 2 ≤ k → ∀ f : Fin k → Fin p → ℕ,
      (∀ i, f i ∈ msg T) → ∑ i, f i ∈ AddSubmonoid.closure (G : Set (Fin p → ℕ)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk f hf
      by_cases hk2 : k = 2
      · subst hk2
        rw [Fin.sum_univ_two]
        refine AddSubmonoid.subset_closure (Finset.mem_coe.mpr ?_)
        simp only [G, G₂, Finset.mem_union, Finset.mem_image, Finset.mem_product]
        exact Or.inl (Or.inr ⟨(f 0, f 1), ⟨hf 0, hf 1⟩, rfl⟩)
      · by_cases hk3 : k = 3
        · subst hk3
          rw [Fin.sum_univ_three]
          refine AddSubmonoid.subset_closure (Finset.mem_coe.mpr ?_)
          simp only [G, G₃, Finset.mem_union, Finset.mem_image, Finset.mem_product]
          exact Or.inr ⟨(f 0, f 1, f 2), ⟨hf 0, hf 1, hf 2⟩, (add_assoc _ _ _).symm⟩
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
          have hm2 : 2 ≤ m := by omega
          have hsplit : ∑ i : Fin (m + 2), f i =
              (f 0 + f 1) + ∑ j : Fin m, f j.succ.succ := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp [add_assoc]
          rw [hsplit]
          refine (AddSubmonoid.closure (G : Set (Fin p → ℕ))).add_mem ?_
            (ih m (by omega) hm2 (fun j ↦ f j.succ.succ) (fun j ↦ hf j.succ.succ))
          refine AddSubmonoid.subset_closure (Finset.mem_coe.mpr ?_)
          simp only [G, G₂, Finset.mem_union, Finset.mem_image, Finset.mem_product]
          exact Or.inl (Or.inr ⟨(f 0, f 1), ⟨hf 0, hf 1⟩, rfl⟩)
  refine AddSubmonoid.isAddFG_iff.mpr ⟨G, le_antisymm (AddSubmonoid.closure_le.mpr hG_sub) ?_⟩
  intro t ht
  have ht_cl : t ∈ AddSubmonoid.closure (msg T : Set (Fin p → ℕ)) := by
    rw [closure_msg_eq]
    exact ht.1
  have hex_tuple : ∀ u ∈ AddSubmonoid.closure (msg T : Set (Fin p → ℕ)),
      ∃ (k : ℕ) (f : Fin k → Fin p → ℕ), (∀ i, f i ∈ msg T) ∧ ∑ i, f i = u := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem g hg =>
      exact ⟨1, fun _ ↦ g, fun _ ↦ hg, by simp⟩
    | zero =>
      exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
    | add a b _ _ iha ihb =>
      obtain ⟨k₁, f₁, hf₁, hsum₁⟩ := iha
      obtain ⟨k₂, f₂, hf₂, hsum₂⟩ := ihb
      refine ⟨k₁ + k₂, Fin.append f₁ f₂, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa using hf₁ j
        · simpa using hf₂ j
      · simp [Fin.sum_univ_add, hsum₁, hsum₂]
  obtain ⟨k, f, hf, hsum⟩ := hex_tuple t ht_cl
  rw [← hsum]
  rcases k with _ | _ | m
  · simp
  · rw [Fin.sum_univ_one]
    have hf0_ne : f 0 ≠ x := by
      intro h0
      rw [← hsum, Fin.sum_univ_one] at ht
      exact ht.2 h0
    refine AddSubmonoid.subset_closure (Finset.mem_coe.mpr ?_)
    simp only [G, G₁, Finset.mem_union, Finset.mem_erase]
    exact Or.inl (Or.inl ⟨hf0_ne, hf 0⟩)
  · exact hsum_ge2 (m + 2) (by omega) f hf

/-- Downward tree transition: for an affine semigroup `S`, an `I(S)`-semigroup `T`, and
`x ∈ msg T`, `T \ {x}` is an `I(S)`-semigroup if and only if `x ∈ imsg_S(T \ {0})`. -/
theorem isISemigroup_sdiff_singleton_iff {S T : AddSubmonoid (Fin p → ℕ)}
    (_hS : IsAffineSemigroup S) (hT : IsISemigroup S T) {x : Fin p → ℕ}
    (hx : let _ : T.FG := hT.1; x ∈ msg T) :
    let _ : T.FG := hT.1
    IsISemigroup S (sdiffMsgSubmonoid T hx) ↔ x ∈ imsg S ((T : Set (Fin p → ℕ)) \ {0}) := by
  let _ : T.FG := hT.1
  have hxT : x ∈ T := msg_subset T hx
  have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_msg T (h0 ▸ hx)
  constructor
  · intro hT'
    rw [imsg_eq_minimalsLe, mem_minimalsLe_iff]
    refine ⟨⟨hxT, hx0⟩, ?_⟩
    rintro y ⟨hyT, hy0⟩ ⟨s, hsS, hyx⟩
    by_contra hyx_ne
    have hyT' : y ∈ sdiffMsgSubmonoid T hx := ⟨hyT, hyx_ne⟩
    have hmem := ((isISemigroup_iff S (sdiffMsgSubmonoid T hx)).mp hT').2.2 y hyT' hy0 s hsS
    rw [hyx] at hmem
    exact hmem.2 rfl
  · intro hx_imsg
    rw [imsg_eq_minimalsLe, mem_minimalsLe_iff] at hx_imsg
    rw [isISemigroup_iff]
    refine ⟨isAffineSemigroup_sdiffMsgSubmonoid T hx, ?_, ?_⟩
    · intro y hy
      exact isISemigroup_le hT hy.1
    · intro y hy hy0 s hsS
      refine ⟨((isISemigroup_iff S T).mp hT).2.2 y hy.1 hy0 s hsS, fun hys_eq ↦ ?_⟩
      exact hy.2 (hx_imsg.2 y ⟨hy.1, hy0⟩ ⟨s, hsS, hys_eq⟩)

end TreeTransitions

/-! ### The Tree `G(𝒥(S))` and Existence of `I(S)`-Semigroups of Any Genus `g ≥ g(S)` -/

section TreeStructure

variable {p : ℕ}

/-- In the directed graph `G(𝒥(S))`, `T₁` is a child of `T₂` if both `T₁` and `T₂` are
`I(S)`-semigroups with `T₁ ≠ ⊥`, `T₁ ≠ S`, and `T₂ = T₁ ∪ {𝒪_S(T₁)}`. -/
def isTreeChild (m : MonomialOrder (Fin p)) (S T₁ T₂ : AddSubmonoid (Fin p → ℕ)) : Prop :=
  IsISemigroup S T₁ ∧ IsISemigroup S T₂ ∧ T₁ ≠ ⊥ ∧ T₁ ≠ S ∧
    (T₂ : Set (Fin p → ℕ)) = insert (maxOrderDiff m S T₁) (T₁ : Set (Fin p → ℕ))

/-- Definitional unfolding of `isTreeChild`. -/
lemma isTreeChild_def (m : MonomialOrder (Fin p)) (S T₁ T₂ : AddSubmonoid (Fin p → ℕ)) :
    isTreeChild m S T₁ T₂ ↔
      IsISemigroup S T₁ ∧ IsISemigroup S T₂ ∧ T₁ ≠ ⊥ ∧ T₁ ≠ S ∧
        (T₂ : Set (Fin p → ℕ)) = insert (maxOrderDiff m S T₁) (T₁ : Set (Fin p → ℕ)) :=
  Iff.rfl

/-- The unique parent `T ∪ {𝒪_S(T)}` of a proper non-trivial `I(S)`-semigroup `T`. -/
noncomputable def treeParent (m : MonomialOrder (Fin p))
    (S T : AddSubmonoid (Fin p → ℕ)) : AddSubmonoid (Fin p → ℕ) :=
  T ⊔ AddSubmonoid.closure {maxOrderDiff m S T}

/-- Carrier set of `treeParent m S T` when `T ≠ ⊥` and `T ≠ S`. -/
theorem coe_treeParent (m : MonomialOrder (Fin p))
    {S T : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (hT : IsISemigroup S T)
    (hT_ne : T ≠ ⊥) (hTS_ne : T ≠ S) :
    (treeParent m S T : Set (Fin p → ℕ)) =
      insert (maxOrderDiff m S T) (T : Set (Fin p → ℕ)) :=
  coe_sup_closure_maxOrderDiff m hS hT hT_ne hTS_ne

/-- Every proper non-trivial `I(S)`-semigroup `T` is a tree child of `treeParent m S T`. -/
theorem isTreeChild_treeParent (m : MonomialOrder (Fin p))
    {S T : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (hT : IsISemigroup S T)
    (hT_ne : T ≠ ⊥) (hTS_ne : T ≠ S) :
    isTreeChild m S T (treeParent m S T) :=
  ⟨hT, isISemigroup_insert_maxOrderDiff m hS hT hT_ne hTS_ne, hT_ne, hTS_ne,
    coe_treeParent m hS hT hT_ne hTS_ne⟩

/-- Any parent `P` of `T` in `G(𝒥(S))` equals `treeParent m S T`. -/
theorem eq_treeParent_of_isTreeChild (m : MonomialOrder (Fin p))
    {S T P : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (hchild : isTreeChild m S T P) :
    P = treeParent m S T := by
  obtain ⟨hT, _, hT_ne, hTS_ne, hcoe⟩ := hchild
  exact SetLike.coe_injective (hcoe.trans (coe_treeParent m hS hT hT_ne hTS_ne).symm)

/-- The root `S` has no parent in `G(𝒥(S))`. -/
theorem not_isTreeChild_self (m : MonomialOrder (Fin p)) (S P : AddSubmonoid (Fin p → ℕ)) :
    ¬ isTreeChild m S S P :=
  fun h ↦ h.2.2.2.1 rfl

private lemma parent_ne_bot_of_isTreeChild (m : MonomialOrder (Fin p))
    {S T₁ T₂ : AddSubmonoid (Fin p → ℕ)} (hchild : isTreeChild m S T₁ T₂) : T₂ ≠ ⊥ := by
  intro hbot
  refine hchild.2.2.1 (le_antisymm (fun x hx ↦ ?_) bot_le)
  have hx' : x ∈ (T₂ : Set (Fin p → ℕ)) := hchild.2.2.2.2 ▸ Or.inr hx
  rwa [hbot] at hx'

/-- If `T₁` is a tree child of `T₂`, then `g(T₁) = g(T₂) + 1`. -/
theorem genus_eq_succ_of_isTreeChild (m : MonomialOrder (Fin p))
    {S T₁ T₂ : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (hchild : isTreeChild m S T₁ T₂) :
    genus T₁ = genus T₂ + 1 := by
  have hT₂_ne : T₂ ≠ ⊥ := parent_ne_bot_of_isTreeChild m hchild
  obtain ⟨hT₁, hT₂, hT₁_ne, hT₁S_ne, hcoe⟩ := hchild
  have hCS₂ := isCSemigroup_of_isISemigroup hS hT₂ hT₂_ne
  have hcone₁ := coneOfSet_eq_of_isISemigroup hS hT₁ hT₁_ne
  have hcone₂ := coneOfSet_eq_of_isISemigroup hS hT₂ hT₂_ne
  have hfin : ((S : Set (Fin p → ℕ)) \ (T₁ : Set (Fin p → ℕ))).Finite :=
    finite_sdiff_of_isISemigroup hS hT₁ hT₁_ne
  have hne : ((S : Set (Fin p → ℕ)) \ (T₁ : Set (Fin p → ℕ))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hemp
    exact hT₁S_ne (le_antisymm (isISemigroup_le hT₁) fun s hsS ↦
      by_contra fun hsT₁ ↦ hemp s ⟨hsS, hsT₁⟩)
  obtain ⟨⟨hxS, hx_not_T₁⟩, _⟩ := maxOrderDiff_spec m hfin hne
  have hgap_eq : gapSet T₁ = insert (maxOrderDiff m S T₁) (gapSet T₂) := by
    ext y
    constructor
    · intro hy
      rw [mem_gapSet_iff, hcone₁] at hy
      by_cases hyx : y = maxOrderDiff m S T₁
      · exact Or.inl hyx
      · refine Or.inr ⟨hcone₂ ▸ hy.1, fun hyT₂ ↦ hy.2 ?_⟩
        have hyT₂' : y ∈ (T₂ : Set (Fin p → ℕ)) := hyT₂
        rw [hcoe] at hyT₂'
        rcases hyT₂' with rfl | hyT₁
        · exact (hyx rfl).elim
        · exact hyT₁
    · rintro (rfl | hy2)
      · rw [mem_gapSet_iff, hcone₁]
        exact ⟨closure_le_coneOfSet _ (AddSubmonoid.subset_closure hxS), hx_not_T₁⟩
      · rw [mem_gapSet_iff, hcone₂] at hy2
        rw [mem_gapSet_iff, hcone₁]
        refine ⟨hy2.1, fun hyT₁ ↦ hy2.2 ?_⟩
        change y ∈ (T₂ : Set (Fin p → ℕ))
        rw [hcoe]
        exact Or.inr hyT₁
  have hx_not_gap₂ : maxOrderDiff m S T₁ ∉ gapSet T₂ := by
    rw [mem_gapSet_iff, not_and_or]
    right
    rw [not_not]
    change maxOrderDiff m S T₁ ∈ (T₂ : Set (Fin p → ℕ))
    rw [hcoe]
    exact Or.inl rfl
  rw [genus_def, genus_def, hgap_eq, Set.ncard_insert_of_notMem hx_not_gap₂ hCS₂.2]

/-- Characterization of children in `G(𝒥(S))`: the children of `T ∈ 𝒥(S)` are precisely the
`I(S)`-semigroups `T \ {x}` with `x ∈ imsg_S(T \ {0})` and `x ≻ 𝒪_S(T)`. -/
theorem isTreeChild_iff_exists_imsg (m : MonomialOrder (Fin p))
    {S T B : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (hT : IsISemigroup S T) :
    isTreeChild m S B T ↔
      ∃ x ∈ imsg S ((T : Set (Fin p → ℕ)) \ {0}),
        monomialOrderEquiv m (maxOrderDiff m S T) < monomialOrderEquiv m x ∧
        (B : Set (Fin p → ℕ)) = (T : Set (Fin p → ℕ)) \ {x} := by
  let _ : T.FG := hT.1
  constructor
  · intro hchild
    obtain ⟨hB, _, hB_ne, hBS_ne, hcoe⟩ := hchild
    have hfinB : ((S : Set (Fin p → ℕ)) \ (B : Set (Fin p → ℕ))).Finite :=
      finite_sdiff_of_isISemigroup hS hB hB_ne
    have hneB : ((S : Set (Fin p → ℕ)) \ (B : Set (Fin p → ℕ))).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hBS_ne
      refine le_antisymm (isISemigroup_le hB) fun s hsS ↦ ?_
      by_contra hsB
      have hmem : s ∈ (S : Set (Fin p → ℕ)) \ (B : Set (Fin p → ℕ)) := ⟨hsS, hsB⟩
      rw [hemp] at hmem
      exact hmem
    obtain ⟨⟨hxS, hxB⟩, hxmaxB⟩ := maxOrderDiff_spec m hfinB hneB
    have hxT : maxOrderDiff m S B ∈ T := by
      change maxOrderDiff m S B ∈ (T : Set (Fin p → ℕ))
      rw [hcoe]
      exact Or.inl rfl
    have hx0 : maxOrderDiff m S B ≠ 0 := fun h0 ↦ hxB (h0 ▸ B.zero_mem)
    have hB_eq_sdiff :
        (B : Set (Fin p → ℕ)) = (T : Set (Fin p → ℕ)) \ {maxOrderDiff m S B} := by
      rw [hcoe]
      ext y
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hyB
        exact ⟨Or.inr hyB, fun hyx ↦ hxB (hyx ▸ hyB)⟩
      · rintro ⟨rfl | hyB, hyx⟩
        · exact (hyx rfl).elim
        · exact hyB
    have hx_msg : maxOrderDiff m S B ∈ msg T := by
      rw [mem_msg_iff]
      refine ⟨hxT, hx0, fun a haT b hbT hab ↦ ?_⟩
      by_contra hboth
      push Not at hboth
      obtain ⟨ha0, hb0⟩ := hboth
      have hax : a ≠ maxOrderDiff m S B := by
        intro hax_eq
        have hb0' : b = 0 := by
          ext j
          have hj := congrFun (hax_eq ▸ hab : maxOrderDiff m S B + b = maxOrderDiff m S B) j
          simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
          omega
        exact hb0 hb0'
      have hbx : b ≠ maxOrderDiff m S B := by
        intro hbx_eq
        have ha0' : a = 0 := by
          ext j
          have hj := congrFun (hbx_eq ▸ hab : a + maxOrderDiff m S B = maxOrderDiff m S B) j
          simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
          omega
        exact ha0 ha0'
      have haB : a ∈ B := by
        change a ∈ (B : Set (Fin p → ℕ))
        rw [hB_eq_sdiff]
        exact ⟨haT, hax⟩
      have hbB : b ∈ B := by
        change b ∈ (B : Set (Fin p → ℕ))
        rw [hB_eq_sdiff]
        exact ⟨hbT, hbx⟩
      have habB : a + b ∈ B := B.add_mem haB hbB
      rw [hab] at habB
      exact hxB habB
    have hB_eq : B = sdiffMsgSubmonoid T hx_msg := SetLike.coe_injective hB_eq_sdiff
    have hx_imsg : maxOrderDiff m S B ∈ imsg S ((T : Set (Fin p → ℕ)) \ {0}) :=
      (isISemigroup_sdiff_singleton_iff hS.1 hT hx_msg).mp (hB_eq ▸ hB)
    have hlt : monomialOrderEquiv m (maxOrderDiff m S T) <
        monomialOrderEquiv m (maxOrderDiff m S B) := by
      by_cases hTS : T = S
      · subst hTS
        have hzero : maxOrderDiff m T T = 0 := by
          classical
          simp [maxOrderDiff]
        rw [hzero]
        exact monomialOrderEquiv_zero_lt hx0
      · have hT_ne : T ≠ ⊥ := fun hbot ↦ hx0 (AddSubmonoid.mem_bot.mp (hbot ▸ hxT))
        have hfinT : ((S : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ))).Finite :=
          finite_sdiff_of_isISemigroup hS hT hT_ne
        have hneT : ((S : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ))).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          apply hTS
          refine le_antisymm (isISemigroup_le hT) fun s hsS ↦ ?_
          by_contra hsT
          have hmem : s ∈ (S : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ)) := ⟨hsS, hsT⟩
          rw [hemp] at hmem
          exact hmem
        obtain ⟨⟨hyS, hyT⟩, _⟩ := maxOrderDiff_spec m hfinT hneT
        have hyB : maxOrderDiff m S T ∈ (S : Set (Fin p → ℕ)) \ (B : Set (Fin p → ℕ)) := by
          refine ⟨hyS, fun hyB ↦ hyT ?_⟩
          suffices hmem : maxOrderDiff m S T ∈ insert (maxOrderDiff m S B) (B : Set (Fin p → ℕ)) by
            rwa [← hcoe] at hmem
          exact Or.inr hyB
        have hle := hxmaxB (maxOrderDiff m S T) hyB
        refine lt_of_le_of_ne hle fun heq ↦ hyT ?_
        have heq' : maxOrderDiff m S T = maxOrderDiff m S B := (monomialOrderEquiv m).injective heq
        rwa [heq']
    exact ⟨maxOrderDiff m S B, hx_imsg, hlt, hB_eq_sdiff⟩
  · rintro ⟨x, hx_imsg, hlt, hB_coe⟩
    have hx_msg : x ∈ msg T :=
      (imsg_sdiff_zero_eq_minimalsLe_msg hS.1 hT ▸ hx_imsg).1
    have hB_eq : B = sdiffMsgSubmonoid T hx_msg := SetLike.coe_injective hB_coe
    subst hB_eq
    have hB : IsISemigroup S (sdiffMsgSubmonoid T hx_msg) :=
      (isISemigroup_sdiff_singleton_iff hS.1 hT hx_msg).mpr hx_imsg
    have hxT : x ∈ T := msg_subset T hx_msg
    have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_msg T (h0 ▸ hx_msg)
    have hT_ne : T ≠ ⊥ := fun hbot ↦ hx0 (AddSubmonoid.mem_bot.mp (hbot ▸ hxT))
    have hB_ne : sdiffMsgSubmonoid T hx_msg ≠ ⊥ := by
      intro hbot
      have h2x : (2 : ℕ) • x ∈ sdiffMsgSubmonoid T hx_msg := by
        refine ⟨T.nsmul_mem hxT 2, fun h20 ↦ hx0 ?_⟩
        ext j
        have hj := congrFun h20 j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        omega
      rw [hbot, AddSubmonoid.mem_bot] at h2x
      have hx_coord : ∀ j : Fin p, x j = 0 := fun j ↦ by
        have hj := congrFun h2x j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        omega
      exact hx0 (funext hx_coord)
    have hBS_ne : sdiffMsgSubmonoid T hx_msg ≠ S := by
      intro heq
      have hxS : x ∈ S := isISemigroup_le hT hxT
      rw [← heq] at hxS
      exact hxS.2 rfl
    have hcoe_T : (T : Set (Fin p → ℕ)) =
        insert x (sdiffMsgSubmonoid T hx_msg : Set (Fin p → ℕ)) := by
      ext y
      simp only [coe_sdiffMsgSubmonoid, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hyT
        by_cases hyx : y = x
        · exact Or.inl hyx
        · exact Or.inr ⟨hyT, hyx⟩
      · rintro (rfl | ⟨hyT, _⟩)
        · exact hxT
        · exact hyT
    have hmax_eq : maxOrderDiff m S (sdiffMsgSubmonoid T hx_msg) = x := by
      have hfinB : ((S : Set (Fin p → ℕ)) \
          (sdiffMsgSubmonoid T hx_msg : Set (Fin p → ℕ))).Finite :=
        finite_sdiff_of_isISemigroup hS hB hB_ne
      have hneB : ((S : Set (Fin p → ℕ)) \
          (sdiffMsgSubmonoid T hx_msg : Set (Fin p → ℕ))).Nonempty :=
        ⟨x, isISemigroup_le hT hxT, fun hxB ↦ hxB.2 rfl⟩
      obtain ⟨hmem, hmax_ge⟩ := maxOrderDiff_spec m hfinB hneB
      have hle1 : monomialOrderEquiv m x ≤
          monomialOrderEquiv m (maxOrderDiff m S (sdiffMsgSubmonoid T hx_msg)) :=
        hmax_ge x ⟨isISemigroup_le hT hxT, fun hxB ↦ hxB.2 rfl⟩
      have hle2 : monomialOrderEquiv m (maxOrderDiff m S (sdiffMsgSubmonoid T hx_msg)) ≤
          monomialOrderEquiv m x := by
        by_cases hm_eq : maxOrderDiff m S (sdiffMsgSubmonoid T hx_msg) = x
        · rw [hm_eq]
        · have hm_notT : maxOrderDiff m S (sdiffMsgSubmonoid T hx_msg) ∉ T := fun hmT ↦
            hmem.2 ⟨hmT, hm_eq⟩
          have hfinT : ((S : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ))).Finite :=
            finite_sdiff_of_isISemigroup hS hT hT_ne
          have hneT : ((S : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ))).Nonempty :=
            ⟨_, hmem.1, hm_notT⟩
          exact le_trans ((maxOrderDiff_spec m hfinT hneT).2 _ ⟨hmem.1, hm_notT⟩) hlt.le
      exact (monomialOrderEquiv m).injective (le_antisymm hle2 hle1)
    refine ⟨hB, hT, hB_ne, hBS_ne, ?_⟩
    rw [hmax_eq]
    exact hcoe_T

/-- `G(𝒥(S))` is a tree rooted at `S`: `S` has no parent, and for every non-trivial
`I(S)`-semigroup `T`, there is a unique finite parent chain `T_0 = T, T_1, ..., T_k = S` of
length `k = g(T) - g(S)`. -/
theorem exists_unique_treeAncestorChain (m : MonomialOrder (Fin p))
    {S T : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (hT : IsISemigroup S T)
    (hT_ne : T ≠ ⊥) :
    (∀ P : AddSubmonoid (Fin p → ℕ), ¬ isTreeChild m S S P) ∧
    ∃! c : Fin (genus T - genus S + 1) → AddSubmonoid (Fin p → ℕ),
      c 0 = T ∧
      c (Fin.last (genus T - genus S)) = S ∧
      ∀ i : Fin (genus T - genus S), isTreeChild m S (c i.castSucc) (c i.succ) := by
  refine ⟨not_isTreeChild_self m S, ?_⟩
  suffices h : ∀ (k : ℕ) (U : AddSubmonoid (Fin p → ℕ)) (hU : IsISemigroup S U) (hU_ne : U ≠ ⊥)
      (hk : genus U - genus S = k),
      ∃! c : Fin (k + 1) → AddSubmonoid (Fin p → ℕ),
        c 0 = U ∧ c (Fin.last k) = S ∧ ∀ i : Fin k, isTreeChild m S (c i.castSucc) (c i.succ) by
    exact h (genus T - genus S) T hT hT_ne rfl
  intro k
  induction k with
  | zero =>
    intro U hU hU_ne hk
    have hgle := (genus_le_and_eq_iff_of_isISemigroup hS hU hU_ne).1
    have hgeq : genus S = genus U := by omega
    have hUS : U = S := ((genus_le_and_eq_iff_of_isISemigroup hS hU hU_ne).2).mp hgeq
    subst hUS
    refine ⟨fun _ ↦ U, ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩, fun c' ⟨hc0, _, _⟩ ↦ ?_⟩
    funext i
    rw [Fin.eq_zero i, hc0]
  | succ k ih =>
    intro U hU hU_ne hk
    have hgle := (genus_le_and_eq_iff_of_isISemigroup hS hU hU_ne).1
    have hUS_ne : U ≠ S := by
      rintro rfl
      omega
    let P := treeParent m S U
    have hchild : isTreeChild m S U P := isTreeChild_treeParent m hS hU hU_ne hUS_ne
    have hP : IsISemigroup S P := hchild.2.1
    have hP_ne : P ≠ ⊥ := parent_ne_bot_of_isTreeChild m hchild
    have hgenus_U : genus U = genus P + 1 := genus_eq_succ_of_isTreeChild m hS hchild
    have hP_gle := (genus_le_and_eq_iff_of_isISemigroup hS hP hP_ne).1
    have hkP : genus P - genus S = k := by omega
    obtain ⟨cP, ⟨hcP0, hcPlast, hcPstep⟩, hcPuniq⟩ := ih P hP hP_ne hkP
    refine ⟨Fin.cons U cP, ⟨rfl, ?_, ?_⟩, ?_⟩
    · have hlast : Fin.last (k + 1) = (Fin.last k).succ := by
        ext
        simp
      rw [hlast, Fin.cons_succ]
      exact hcPlast
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [hcP0] using hchild
      · simpa using hcPstep j
    · intro c' ⟨hc'0, hc'last, hc'step⟩
      have hc'1 : c' 1 = P := by
        have hstep0 := hc'step 0
        have h0eq : (0 : Fin (k + 1)).castSucc = 0 := rfl
        have h1eq : (0 : Fin (k + 1)).succ = 1 := rfl
        rw [h0eq, h1eq, hc'0] at hstep0
        exact eq_treeParent_of_isTreeChild m hS hstep0
      let tail : Fin (k + 1) → AddSubmonoid (Fin p → ℕ) := fun j ↦ c' j.succ
      have hlast : Fin.last (k + 1) = (Fin.last k).succ := by
        ext
        simp
      have htail_eq : tail = cP := hcPuniq tail ⟨hc'1, by
        dsimp only [tail]
        rw [← hlast]
        exact hc'last,
        fun j ↦ by simpa [tail] using hc'step j.succ⟩
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hc'0
      · simpa [tail] using congrFun htail_eq j

/-- Existence of `I(S)`-semigroups of any prescribed genus `g ≥ g(S)` when `𝒞_S` has at least one
extremal ray. -/
theorem exists_isISemigroup_genus {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) (hray : Nonempty (ExtremalRay S)) {g : ℕ} (hg : genus S ≤ g) :
    ∃ T : AddSubmonoid (Fin p → ℕ), IsISemigroup S T ∧ IsCSemigroup T ∧ genus T = g := by
  classical
  have : Finite (ExtremalRay S) := finite_extremalRay hS.1
  have : Fintype (ExtremalRay S) := Fintype.ofFinite (ExtremalRay S)
  obtain ⟨τ₀⟩ := hray
  let e₀ := rayMultiplicity S τ₀
  have he₀_ray : e₀ ∈ extremalRaySet τ₀ := rayMultiplicity_mem_extremalRaySet hS.1 τ₀
  have he₀_S : e₀ ∈ S := rayMultiplicity_mem hS.1 τ₀
  have he₀_ne : e₀ ≠ 0 := rayMultiplicity_ne_zero hS.1 τ₀
  let Y : Finset (Fin p → ℕ) :=
    insert ((g + 2) • e₀) ((Finset.univ.erase τ₀).image (rayMultiplicity S))
  have hY_sub_S : (Y : Set (Fin p → ℕ)) ⊆ (S : Set (Fin p → ℕ)) := by
    intro y hy
    simp only [Y, Finset.coe_insert, Finset.coe_image, Finset.coe_erase, Set.mem_insert_iff,
      Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | ⟨τ, _, rfl⟩
    · exact S.nsmul_mem he₀_S (g + 2)
    · exact rayMultiplicity_mem hS.1 τ
  have hY_ne0 : ∀ y ∈ Y, y ≠ 0 := by
    intro y hy
    simp only [Y, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true] at hy
    rcases hy with rfl | ⟨τ, _, rfl⟩
    · intro h0
      exact he₀_ne (nsmul_right_injective (by omega : g + 2 ≠ 0) (by simpa using h0))
    · exact rayMultiplicity_ne_zero hS.1 τ
  let P₀ : Set (Fin p → ℕ) := idealAddSet (Y : Set (Fin p → ℕ)) (S : Set (Fin p → ℕ))
  have hP₀ : IsSemigroupIdeal S P₀ := idealAddSet_isSemigroupIdeal hY_sub_S
  let T₀ : AddSubmonoid (Fin p → ℕ) := idealSubmonoid P₀ hP₀
  have hY_meet : ∀ τ : ExtremalRay S, ((Y : Set (Fin p → ℕ)) ∩ extremalRaySet τ).Nonempty := by
    intro τ
    by_cases hτ : τ = τ₀
    · subst hτ
      obtain ⟨z, hzτ, hze⟩ := he₀_ray
      refine ⟨(g + 2) • e₀, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
      exact ⟨(g + 2) • z, τ.1.nsmul_mem hzτ (g + 2), hze ▸ rfl⟩
    · refine ⟨rayMultiplicity S τ, Finset.mem_coe.mpr ?_, rayMultiplicity_mem_extremalRaySet hS.1 τ⟩
      simp only [Y, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact Or.inr ⟨τ, hτ, rfl⟩
  have hP₀_ne : P₀.Nonempty := ⟨(g + 2) • e₀, (g + 2) • e₀,
    Finset.mem_coe.mpr (Finset.mem_insert_self _ _), 0, S.zero_mem, add_zero _⟩
  have hCS_T₀ : IsCSemigroup T₀ := by
    refine (isCSemigroup_idealSubmonoid_iff hS hP₀ hP₀_ne).mpr ⟨Y, ?_, hY_meet⟩
    intro y hy
    exact ⟨⟨y, hy, 0, S.zero_mem, add_zero y⟩, hY_ne0 y hy⟩
  have hT₀ : IsISemigroup S T₀ := isISemigroup_idealSubmonoid hP₀ hCS_T₀.1
  have hT₀_ne : T₀ ≠ ⊥ := by
    intro hbot
    have hmem : (g + 2) • e₀ ∈ T₀ :=
      Or.inr ⟨(g + 2) • e₀, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), 0, S.zero_mem,
        add_zero _⟩
    rw [hbot, AddSubmonoid.mem_bot] at hmem
    exact hY_ne0 ((g + 2) • e₀) (Finset.mem_insert_self _ _) hmem
  have hcone_T₀ := coneOfSet_eq_of_isISemigroup hS hT₀ hT₀_ne
  let miss : Finset (Fin p → ℕ) := (Finset.range g).image fun r ↦ (r + 2) • e₀
  have hmiss_inj : Set.InjOn (fun r : ℕ ↦ (r + 2) • e₀) (Finset.range g) := by
    intro r₁ _ r₂ _ hr
    have h12 := nsmul_left_inj_pi_nat he₀_ne hr
    omega
  have hmiss_card : miss.card = g := by
    rw [Finset.card_image_of_injOn hmiss_inj, Finset.card_range]
  have hmiss_sub : (miss : Set (Fin p → ℕ)) ⊆ gapSet T₀ := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_image] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    rw [Finset.mem_range] at hr
    rw [mem_gapSet_iff, hcone_T₀]
    refine ⟨closure_le_coneOfSet _ (AddSubmonoid.subset_closure (S.nsmul_mem he₀_S (r + 2))), ?_⟩
    rintro (h0 | ⟨y, hyY, s, hsS, hys⟩)
    · exact he₀_ne (nsmul_right_injective (by omega : r + 2 ≠ 0) (by simpa using h0))
    · have hy_cone : y ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
        closure_le_coneOfSet _ (AddSubmonoid.subset_closure (hY_sub_S hyY))
      have hs_cone : s ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
        closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS)
      have hsum_ray : y + s ∈ extremalRaySet τ₀ := by
        rw [hys]
        obtain ⟨z, hzτ, hze⟩ := he₀_ray
        exact ⟨(r + 2) • z, τ₀.1.nsmul_mem hzτ (r + 2), hze ▸ rfl⟩
      obtain ⟨hy_ray, _⟩ := (mem_extremalRaySet_add_iff τ₀ hy_cone hs_cone).mp hsum_ray
      rw [Finset.mem_coe] at hyY
      simp only [Y, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true] at hyY
      rcases hyY with rfl | ⟨τ, hτ_ne, rfl⟩
      · have hex : ∃ j, e₀ j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact he₀_ne (funext hall)
        obtain ⟨j, hj⟩ := hex
        have hcoord := congrFun hys j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcoord
        have hge : (g + 2) * e₀ j ≤ (r + 2) * e₀ j := by omega
        have hge' := Nat.le_of_mul_le_mul_right hge (Nat.pos_of_ne_zero hj)
        omega
      · have hinter : rayMultiplicity S τ ∈ extremalRaySet τ₀ ∩ extremalRaySet τ :=
          ⟨hy_ray, rayMultiplicity_mem_extremalRaySet hS.1 τ⟩
        rw [extremalRaySet_inter_eq_zero hS.1 (Ne.symm hτ_ne), Set.mem_singleton_iff] at hinter
        exact rayMultiplicity_ne_zero hS.1 τ hinter
  have hg_le_T₀ : g ≤ genus T₀ := by
    rw [genus_def, ← hmiss_card, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hmiss_sub hCS_T₀.2
  let m : MonomialOrder (Fin p) := MonomialOrder.lex
  suffices hstep : ∀ (d : ℕ) (U : AddSubmonoid (Fin p → ℕ)) (hU : IsISemigroup S U) (hU_ne : U ≠ ⊥)
      (hgd : g + d = genus U),
      ∃ T : AddSubmonoid (Fin p → ℕ), IsISemigroup S T ∧ IsCSemigroup T ∧ genus T = g from
    hstep (genus T₀ - g) T₀ hT₀ hT₀_ne (by omega)
  intro d
  induction d with
  | zero =>
    intro U hU hU_ne hgd
    exact ⟨U, hU, isCSemigroup_of_isISemigroup hS hU hU_ne, by omega⟩
  | succ d ih =>
    intro U hU hU_ne hgd
    have hUS_ne : U ≠ S := by
      rintro rfl
      omega
    let P := treeParent m S U
    have hchild : isTreeChild m S U P := isTreeChild_treeParent m hS hU hU_ne hUS_ne
    have hP_ne : P ≠ ⊥ := parent_ne_bot_of_isTreeChild m hchild
    have hgenus_U : genus U = genus P + 1 := genus_eq_succ_of_isTreeChild m hS hchild
    exact ih P hchild.2.1 hP_ne (by omega)

end TreeStructure

/-! ### Level-by-Level Tree Enumeration Algorithm -/

section TreeAlgorithm

variable {p : ℕ}

/-- The set of tree children of `T` in `G(𝒥(S))`, computed via
`{T \ {x} | x ∈ imsg_S(T \ {0}) ∧ x ≻ 𝒪_S(T)}`. -/
noncomputable def treeChildrenSet (m : MonomialOrder (Fin p))
    (S T : AddSubmonoid (Fin p → ℕ)) : Set (AddSubmonoid (Fin p → ℕ)) :=
  {B | ∃ x ∈ imsg S ((T : Set (Fin p → ℕ)) \ {0}),
    monomialOrderEquiv m (maxOrderDiff m S T) < monomialOrderEquiv m x ∧
    (B : Set (Fin p → ℕ)) = (T : Set (Fin p → ℕ)) \ {x}}

/-- For a `𝒞`-semigroup `S` and an `I(S)`-semigroup `T`, membership in `treeChildrenSet m S T` is
equivalent to `isTreeChild m S B T`. -/
theorem mem_treeChildrenSet_iff (m : MonomialOrder (Fin p))
    {S T B : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (hT : IsISemigroup S T) :
    B ∈ treeChildrenSet m S T ↔ isTreeChild m S B T :=
  (isTreeChild_iff_exists_imsg m hS hT).symm

/-- `treeChildrenSet m S T` is finite whenever `S` is an affine semigroup and `T` is an
`I(S)`-semigroup. -/
theorem finite_treeChildrenSet (m : MonomialOrder (Fin p))
    {S T : AddSubmonoid (Fin p → ℕ)} (hS : IsAffineSemigroup S) (hT : IsISemigroup S T) :
    (treeChildrenSet m S T).Finite := by
  have hfin : (imsg S ((T : Set (Fin p → ℕ)) \ {0})).Finite :=
    finite_imsg_sdiff_zero hS hT
  have himg_fin : (((fun x : Fin p → ℕ ↦ (T : Set (Fin p → ℕ)) \ {x}) ''
      imsg S ((T : Set (Fin p → ℕ)) \ {0}))).Finite :=
    hfin.image _
  refine Set.Finite.of_finite_image (himg_fin.subset ?_) (SetLike.coe_injective.injOn)
  rintro _ ⟨B, ⟨x, hx, _, hB⟩, rfl⟩
  exact ⟨x, hx, hB.symm⟩

/-- One breadth-first level transition in `G(𝒥(S))`, sending a set `L` of `I(S)`-semigroups at
depth `k` to the union of their children at depth `k + 1`. -/
noncomputable def treeLevelStep (m : MonomialOrder (Fin p))
    (S : AddSubmonoid (Fin p → ℕ)) (L : Set (AddSubmonoid (Fin p → ℕ))) :
    Set (AddSubmonoid (Fin p → ℕ)) :=
  ⋃ T ∈ L, treeChildrenSet m S T

/-- Membership in `treeLevelStep m S L`. -/
@[simp, grind =]
lemma mem_treeLevelStep_iff (m : MonomialOrder (Fin p))
    (S : AddSubmonoid (Fin p → ℕ)) (L : Set (AddSubmonoid (Fin p → ℕ)))
    (B : AddSubmonoid (Fin p → ℕ)) :
    B ∈ treeLevelStep m S L ↔ ∃ T ∈ L, B ∈ treeChildrenSet m S T := by
  simp [treeLevelStep]

/-- `treeLevelStep m S L` is finite whenever `S` is affine, `L` is finite, and every element of
`L` is an `I(S)`-semigroup. -/
theorem finite_treeLevelStep (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsAffineSemigroup S)
    {L : Set (AddSubmonoid (Fin p → ℕ))} (hL : L.Finite)
    (hL_isem : ∀ T ∈ L, IsISemigroup S T) :
    (treeLevelStep m S L).Finite :=
  hL.biUnion fun T hT ↦ finite_treeChildrenSet m hS (hL_isem T hT)

/-- The `k`-th breadth-first level `(treeLevelStep m S)^[k] {S}` consists of all non-trivial
(or equal to `S`) `I(S)`-semigroups of genus `g(S) + k`. -/
theorem mem_iterate_treeLevelStep_singleton_iff (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (k : ℕ)
    (T : AddSubmonoid (Fin p → ℕ)) :
    T ∈ (treeLevelStep m S)^[k] {S} ↔
      IsISemigroup S T ∧ (T ≠ ⊥ ∨ T = S) ∧ genus T = genus S + k := by
  induction k generalizing T with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Set.mem_singleton_iff, add_zero]
    constructor
    · rintro rfl
      exact ⟨isISemigroup_self hS.1, Or.inr rfl, rfl⟩
    · rintro ⟨hT, hT_ne_or, hg_eq⟩
      rcases hT_ne_or with hT_ne | rfl
      · exact ((genus_le_and_eq_iff_of_isISemigroup hS hT hT_ne).2).mp hg_eq.symm
      · rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', mem_treeLevelStep_iff]
    constructor
    · rintro ⟨P, hP_mem, hT_child⟩
      obtain ⟨hP, _, hgP⟩ := (ih P).mp hP_mem
      have hchild : isTreeChild m S T P := (mem_treeChildrenSet_iff m hS hP).mp hT_child
      have hT : IsISemigroup S T := hchild.1
      have hT_ne : T ≠ ⊥ := hchild.2.2.1
      have hgT : genus T = genus P + 1 := genus_eq_succ_of_isTreeChild m hS hchild
      refine ⟨hT, Or.inl hT_ne, ?_⟩
      omega
    · rintro ⟨hT, hT_ne_or, hgT⟩
      have hTS_ne : T ≠ S := by
        rintro rfl
        omega
      have hT_ne : T ≠ ⊥ := by
        rcases hT_ne_or with h1 | h2
        · exact h1
        · exact (hTS_ne h2).elim
      let P := treeParent m S T
      have hchild : isTreeChild m S T P := isTreeChild_treeParent m hS hT hT_ne hTS_ne
      have hP : IsISemigroup S P := hchild.2.1
      have hP_ne : P ≠ ⊥ := parent_ne_bot_of_isTreeChild m hchild
      have hgP : genus T = genus P + 1 := genus_eq_succ_of_isTreeChild m hS hchild
      have hP_mem : P ∈ (treeLevelStep m S)^[k] {S} :=
        (ih P).mpr ⟨hP, Or.inl hP_ne, by omega⟩
      exact ⟨P, hP_mem, (mem_treeChildrenSet_iff m hS hP).mpr hchild⟩

/-- Each breadth-first level `(treeLevelStep m S)^[k] {S}` is finite for a `𝒞`-semigroup `S`. -/
theorem finite_iterate_treeLevelStep_singleton (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (k : ℕ) :
    ((treeLevelStep m S)^[k] {S}).Finite := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine finite_treeLevelStep m hS.1 ih fun T hT ↦ ?_
    exact ((mem_iterate_treeLevelStep_singleton_iff m hS k T).mp hT).1

/-- Algorithm output: the union of levels `0` through `g - g(S)` of the tree `G(𝒥(S))`,
enumerating all `I(S)`-semigroups of genus up to `g`. -/
noncomputable def allISemigroupsUpToGenus (m : MonomialOrder (Fin p))
    (S : AddSubmonoid (Fin p → ℕ)) (g : ℕ) : Set (AddSubmonoid (Fin p → ℕ)) :=
  ⋃ k ∈ Finset.range (g - genus S + 1), (treeLevelStep m S)^[k] {S}

/-- Correctness of the breadth-first tree enumeration up to genus `g ≥ g(S)`:
`allISemigroupsUpToGenus m S g` consists precisely of all non-trivial (or equal to `S`)
`I(S)`-semigroups of genus at most `g`. -/
theorem mem_allISemigroupsUpToGenus_iff (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) {g : ℕ} (hg : genus S ≤ g)
    (T : AddSubmonoid (Fin p → ℕ)) :
    T ∈ allISemigroupsUpToGenus m S g ↔
      IsISemigroup S T ∧ (T ≠ ⊥ ∨ T = S) ∧ genus T ≤ g := by
  simp only [allISemigroupsUpToGenus, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨k, hk, hTk⟩
    obtain ⟨hT, hT_ne_or, hgT⟩ := (mem_iterate_treeLevelStep_singleton_iff m hS k T).mp hTk
    exact ⟨hT, hT_ne_or, by omega⟩
  · rintro ⟨hT, hT_ne_or, hgT⟩
    have hgS_le : genus S ≤ genus T := by
      rcases hT_ne_or with hT_ne | rfl
      · exact (genus_le_and_eq_iff_of_isISemigroup hS hT hT_ne).1
      · exact le_rfl
    refine ⟨genus T - genus S, by omega, ?_⟩
    exact (mem_iterate_treeLevelStep_singleton_iff m hS (genus T - genus S) T).mpr
      ⟨hT, hT_ne_or, by omega⟩

/-- When `S ≠ ⊥`, `allISemigroupsUpToGenus m S g` consists precisely of all non-trivial
`I(S)`-semigroups of genus at most `g`. -/
theorem mem_allISemigroupsUpToGenus_iff_of_ne_bot (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (hS_ne : S ≠ ⊥)
    {g : ℕ} (hg : genus S ≤ g) (T : AddSubmonoid (Fin p → ℕ)) :
    T ∈ allISemigroupsUpToGenus m S g ↔
      IsISemigroup S T ∧ T ≠ ⊥ ∧ genus T ≤ g := by
  rw [mem_allISemigroupsUpToGenus_iff m hS hg T]
  constructor
  · rintro ⟨hT, hne | rfl, hle⟩
    · exact ⟨hT, hne, hle⟩
    · exact ⟨hT, hS_ne, hle⟩
  · rintro ⟨hT, hne, hle⟩
    exact ⟨hT, Or.inl hne, hle⟩

/-- For any `𝒞`-semigroup `S` and `g : ℕ`, `allISemigroupsUpToGenus m S g` is finite. -/
theorem finite_allISemigroupsUpToGenus (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) (g : ℕ) :
    (allISemigroupsUpToGenus m S g).Finite :=
  Set.Finite.biUnion (Finset.finite_toSet _) fun k _ ↦
    finite_iterate_treeLevelStep_singleton m hS k

end TreeAlgorithm

end Papers.arxiv_2405_14648
