module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Debnath, Sayan Goswami, Sourav Kanti
   Patra, "Dynamical characterization of central sets in adequate partial semigroups",
   arXiv:2406.16918v1, https://arxiv.org/abs/2406.16918. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16918.PartialDynamics
public import Papers.arxiv_2406_16918.Syndeticity

import Mathlib.Order.SuccPred.PNat

/-!
# Dynamical Characterization of Central Sets in Adequate Partial Semigroups

This module completes the formalization of Section 2 (and the semigroup specialization in
Section 1.1) of Debnath, Goswami, and Patra (`arXiv:2406.16918v1`):

1. **Uniform recurrence and minimal left ideals (`tfae_isUniformlyRecurrent`)**: Lemma 2.18
   establishing the equivalence of uniform recurrence of `x`, existence of `p ∈ L` with
   `DS.ultralimitAction p.1 x = x`, and existence of an idempotent `p ∈ L` with
   `DS.ultralimitAction p.1 x = x` for any minimal left ideal `L` of `PartialSemigroup.delta S`.
2. **Proximal uniformly recurrent points (`exists_isUniformlyRecurrent_areProximal`)**:
   Theorem 2.19 showing that every point `x : X` is proximal to at least one uniformly recurrent
   point `y : X`.
3. **Minimal left ideals and minimal idempotents
   (`exists_isMinimalLeftIdeal_forall_ultralimitAction_eq`,
   `exists_isMinimalIdempotentElem_ultralimitAction_eq_iff`)**: Theorem 2.20 and
   Theorem 2.21 characterizing `∃ p : delta S, IsMinimalIdempotentElem p ∧ T_p(x) = y` by
   `AreProximal DS x y ∧ IsUniformlyRecurrent DS y`.
4. **Shift dynamical systems (`shiftDynamicalSystem`, `shiftWithOneDynamicalSystem`)**:
   Lemma 2.22 constructing the symbolic shift dynamical system on `S → Fin 2` and on
   `WithOne S → Fin 2` (using the right-multiplication shift, together with the counterexample
   `exists_isAdequate_leftShift_not_act_mul` to the literal left-multiplication shift).
5. **Main theorem (`isCentral_iff_isDynamicallyCentral`)**: Theorem 2.23 proving that for every
   subset `B : Set S` of an adequate partial semigroup `S`, `PartialSemigroup.IsCentral B ↔
   IsDynamicallyCentral B`, together with its total-semigroup specialization
   (`semigroup_isCentral_iff_isDynamicallyCentral`) and a concrete non-vacuity witness on
   `NonemptyFinset ℕ+`.

## Main declarations

- `Papers.arxiv_2406_16918.tfae_isUniformlyRecurrent`,
  `Papers.arxiv_2406_16918.isUniformlyRecurrent_iff_exists_mem_isMinimalLeftIdeal`,
  `Papers.arxiv_2406_16918.isUniformlyRecurrent_iff_exists_idempotent_mem_isMinimalLeftIdeal`.
- `Papers.arxiv_2406_16918.exists_isUniformlyRecurrent_areProximal`,
  `Papers.arxiv_2406_16918.exists_isMinimalLeftIdeal_forall_ultralimitAction_eq`,
  `Papers.arxiv_2406_16918.exists_isMinimalIdempotentElem_ultralimitAction_eq_iff`.
- `Papers.arxiv_2406_16918.shiftDynamicalSystem`,
  `Papers.arxiv_2406_16918.shiftWithOneDynamicalSystem`,
  `Papers.arxiv_2406_16918.exists_isAdequate_leftShift_not_act_mul`.
- `Papers.arxiv_2406_16918.isCentral_iff_isDynamicallyCentral`,
  `Papers.arxiv_2406_16918.semigroup_isCentral_iff_isDynamicallyCentral`,
  `Papers.arxiv_2406_16918.exists_nontrivial_central_and_dynamicallyCentral_witness`.

## Source correspondence

- `main.tex` (`arXiv:2406.16918v1`):
  - Theorem 1.6 (`main.tex:167-169`):
    `Papers.arxiv_2406_16918.semigroup_isCentral_iff_isDynamicallyCentral`
  - Lemma 2.18 (`main.tex:397-404`):
    `Papers.arxiv_2406_16918.tfae_isUniformlyRecurrent`,
    `Papers.arxiv_2406_16918.isUniformlyRecurrent_iff_exists_mem_isMinimalLeftIdeal`,
    `Papers.arxiv_2406_16918.isUniformlyRecurrent_iff_exists_idempotent_mem_isMinimalLeftIdeal`
  - Theorem 2.19 (`main.tex:414-416`):
    `Papers.arxiv_2406_16918.exists_isUniformlyRecurrent_areProximal`
  - Theorem 2.20 (`main.tex:423-425`):
    `Papers.arxiv_2406_16918.exists_isMinimalLeftIdeal_forall_ultralimitAction_eq`
  - Theorem 2.21 (`main.tex:431-433`):
    `Papers.arxiv_2406_16918.exists_isMinimalIdempotentElem_ultralimitAction_eq_iff`
  - Lemma 2.22 (`main.tex:446-454`):
    `Papers.arxiv_2406_16918.shiftDynamicalSystem`,
    `Papers.arxiv_2406_16918.shiftWithOneDynamicalSystem`,
    `Papers.arxiv_2406_16918.exists_isAdequate_leftShift_not_act_mul`
  - Theorem 2.23 (`main.tex:498-500`, proof `main.tex:502-520`):
    `Papers.arxiv_2406_16918.isCentral_iff_isDynamicallyCentral`
-/

public section

open Filter Set Topology PaperLib

namespace Papers.arxiv_2406_16918

/-! ### 1. Uniformly Recurrent Points and Minimal Left Ideals -/

section UniformRecurrence

variable {S X : Type*} [PartialSemigroup S] [PartialSemigroup.IsAdequate S]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]

private theorem isUniformlyRecurrent_imp_exists_mem_isMinimalLeftIdeal
    (DS : PartialDynamicalSystem S X) {L : Set (PartialSemigroup.delta S)}
    (hL : Semigroup.IsMinimalLeftIdeal (PartialSemigroup.delta S) L) {x : X}
    (hUR : IsUniformlyRecurrent DS x) :
    ∃ p ∈ L, DS.ultralimitAction p.1 x = x := by
  classical
  have _ : Nonempty S := PartialSemigroup.IsAdequate.nonempty S
  obtain ⟨q, hqL⟩ := hL.nonempty
  let retSet : Set X → Set S := fun U ↦ {s : S | DS.act s x ∈ U}
  have ht_exists : ∀ (U : Set X) (_ : U ∈ nhds x) (G : Finset S) (_ : G.Nonempty),
      ∃ t ∈ PartialSemigroup.sigma G, PartialSemigroup.leftPreimage t (retSet U) ∈ q.1 := by
    intro U hU G hG
    have hA : IsASyndetic (retSet U) :=
      isASyndetic_iff_isSyndetic.mpr (isUniformlyRecurrent_iff.mp hUR U hU)
    obtain ⟨H, _, hHsub, K, _, hHKsub⟩ := hA G hG
    have hsigH : PartialSemigroup.sigma H ∈ q.1 := by
      rw [PartialSemigroup.sigma_def]
      exact (Filter.biInter_finset_mem H).mpr fun s _ ↦ q.2 s
    have hsigK : PartialSemigroup.sigma K ∈ q.1 := by
      rw [PartialSemigroup.sigma_def]
      exact (Filter.biInter_finset_mem K).mpr fun s _ ↦ q.2 s
    have hunion : (⋃ t ∈ H, PartialSemigroup.leftPreimage t (retSet U)) ∈ q.1 :=
      Filter.mem_of_superset (Filter.inter_mem hsigH hsigK) hHKsub
    obtain ⟨t, htH, htq⟩ := (Ultrafilter.finite_biUnion_mem_iff H.finite_toSet).mp hunion
    exact ⟨t, hHsub htH, htq⟩
  let tUG : Set X → Finset S → S := fun U G ↦
    if h : U ∈ nhds x ∧ G.Nonempty then Classical.choose (ht_exists U h.1 G h.2)
    else Classical.arbitrary S
  have htUG_spec : ∀ {U : Set X} (hU : U ∈ nhds x) {G : Finset S} (hG : G.Nonempty),
      tUG U G ∈ PartialSemigroup.sigma G ∧
        PartialSemigroup.leftPreimage (tUG U G) (retSet U) ∈ q.1 := by
    intro U hU G hG
    dsimp only [tUG]
    split_ifs with h
    · exact Classical.choose_spec (ht_exists U hU G hG)
    · exact absurd ⟨hU, hG⟩ h
  let CU : Set X → Set S := fun U ↦
    {s : S | ∃ (V : Set X) (_ : V ∈ nhds x) (_ : V ⊆ U) (G : Finset S) (_ : G.Nonempty),
      s = tUG V G}
  let ℱ₁ : Set (Set S) := {B : Set S | ∃ U ∈ nhds x, B = CU U}
  let ℱ₂ : Set (Set S) :=
    {B : Set S | ∃ G : Finset S, G.Nonempty ∧ B = PartialSemigroup.sigma G}
  have hFIP : (ℱ₁ ∪ ℱ₂).HasFiniteIntersectionProp := by
    intro T _ hT
    let T₁ : Finset (Set S) := T.filter (· ∈ ℱ₁)
    let T₂ : Finset (Set S) := T.filter (· ∈ ℱ₂)
    let pickU : Set S → Set X := fun B ↦
      if hB : B ∈ ℱ₁ then Classical.choose hB else Set.univ
    let pickG : Set S → Finset S := fun B ↦
      if hB : B ∈ ℱ₂ then Classical.choose hB else ∅
    let V₀ : Set X := ⋂ B ∈ T₁, pickU B
    have hV₀ : V₀ ∈ nhds x := by
      refine (Filter.biInter_finset_mem T₁).mpr fun B hBT₁ ↦ ?_
      have hB : B ∈ ℱ₁ := (Finset.mem_filter.mp hBT₁).2
      have hpick : pickU B = Classical.choose hB := by dsimp only [pickU]; split_ifs; rfl
      rw [hpick]
      exact (Classical.choose_spec hB).1
    obtain ⟨s₀⟩ := ‹Nonempty S›
    let G₀ : Finset S := if T₂.Nonempty then T₂.biUnion pickG else {s₀}
    have hG₀ne : G₀.Nonempty := by
      dsimp only [G₀]
      split_ifs with hT₂
      · obtain ⟨B, hBT₂⟩ := hT₂
        have hB : B ∈ ℱ₂ := (Finset.mem_filter.mp hBT₂).2
        obtain ⟨hGne, _⟩ := Classical.choose_spec hB
        have hpick : pickG B = Classical.choose hB := by dsimp only [pickG]; split_ifs; rfl
        obtain ⟨g, hg⟩ := hGne
        exact ⟨g, Finset.mem_biUnion.mpr ⟨B, hBT₂, hpick ▸ hg⟩⟩
      · exact Finset.singleton_nonempty s₀
    refine ⟨tUG V₀ G₀, Set.mem_sInter.mpr fun B hBT ↦ ?_⟩
    rcases hT hBT with hB₁ | hB₂
    · have hBT₁ : B ∈ T₁ := Finset.mem_filter.mpr ⟨hBT, hB₁⟩
      obtain ⟨_, hBeq⟩ := Classical.choose_spec hB₁
      have hpick : pickU B = Classical.choose hB₁ := by dsimp only [pickU]; split_ifs; rfl
      have hV₀sub : V₀ ⊆ Classical.choose hB₁ := by
        rw [← hpick]
        exact Set.biInter_subset_of_mem hBT₁
      rw [hBeq]
      exact ⟨V₀, hV₀, hV₀sub, G₀, hG₀ne, rfl⟩
    · have hBT₂ : B ∈ T₂ := Finset.mem_filter.mpr ⟨hBT, hB₂⟩
      obtain ⟨_, hBeq⟩ := Classical.choose_spec hB₂
      have hpick : pickG B = Classical.choose hB₂ := by dsimp only [pickG]; split_ifs; rfl
      have hsub : Classical.choose hB₂ ⊆ G₀ := by
        dsimp only [G₀]
        split_ifs with hne
        · rw [← hpick]
          exact Finset.subset_biUnion_of_mem pickG hBT₂
        · exact absurd ⟨B, hBT₂⟩ hne
      rw [hBeq]
      exact PartialSemigroup.sigma_antitone hsub (htUG_spec hV₀ hG₀ne).1
  obtain ⟨r₀, hr₀⟩ := Ultrafilter.exists_mem_of_hasFiniteIntersectionProp hFIP
  have hr_delta : r₀ ∈ PartialSemigroup.delta S := by
    intro s
    have hmem := hr₀ (PartialSemigroup.sigma {s})
      (Or.inr ⟨{s}, Finset.singleton_nonempty s, rfl⟩)
    rwa [PartialSemigroup.sigma_singleton] at hmem
  let r : PartialSemigroup.delta S := ⟨r₀, hr_delta⟩
  refine ⟨r * q, hL.mul_mem r hqL, ?_⟩
  rw [PartialDynamicalSystem.ultralimitAction_def, Ultrafilter.pLim_eq_iff]
  intro U hU
  have hCU : CU U ∈ r.1 := hr₀ (CU U) (Or.inl ⟨U, hU, rfl⟩)
  rw [PartialSemigroup.mem_mul_delta_iff]
  refine Filter.mem_of_superset hCU ?_
  rintro _ ⟨V, hV, hVU, G, hGne, rfl⟩
  have hretSub : retSet V ⊆ retSet U := fun _ hs ↦ hVU hs
  exact Filter.mem_of_superset (htUG_spec hV hGne).2 (PartialSemigroup.leftPreimage_mono _ hretSub)

omit [PartialSemigroup.IsAdequate S] in
private theorem exists_mem_imp_exists_idempotent_mem_isMinimalLeftIdeal
    (DS : PartialDynamicalSystem S X) {L : Set (PartialSemigroup.delta S)}
    (hL : Semigroup.IsMinimalLeftIdeal (PartialSemigroup.delta S) L) {x : X}
    (hex : ∃ p ∈ L, DS.ultralimitAction p.1 x = x) :
    ∃ p ∈ L, IsIdempotentElem p ∧ DS.ultralimitAction p.1 x = x := by
  obtain ⟨p₀, hp₀L, hp₀x⟩ := hex
  have hL_closed : IsClosed L := by
    let Lp : Set (PartialSemigroup.delta S) :=
      Set.range (fun r : PartialSemigroup.delta S ↦ r * p₀)
    have hLp_ideal : Semigroup.IsLeftIdeal (PartialSemigroup.delta S) Lp := by
      refine ⟨⟨p₀ * p₀, p₀, rfl⟩, fun s _ ⟨r, hr⟩ ↦ ?_⟩
      rw [← hr, ← mul_assoc]
      exact ⟨s * r, rfl⟩
    have hLp_sub : Lp ⊆ L := by
      rintro _ ⟨r, rfl⟩
      exact hL.mul_mem r hp₀L
    have hLp_eq : Lp = L := hL.eq_of_subset hLp_sub hLp_ideal
    rw [← hLp_eq]
    exact (isCompact_range (IsRightTopologicalSemigroup.continuous_mul_right p₀)).isClosed
  let K : Set (PartialSemigroup.delta S) :=
    L ∩ {p : PartialSemigroup.delta S | DS.ultralimitAction p.1 x = x}
  have hK_ne : K.Nonempty := ⟨p₀, hp₀L, hp₀x⟩
  have hK_mul : ∀ p ∈ K, ∀ q ∈ K, p * q ∈ K := by
    intro p ⟨hpL, hpx⟩ q ⟨hqL, hqx⟩
    refine ⟨hL.mul_mem p hqL, ?_⟩
    rw [Set.mem_ofPred_eq, PartialSemigroup.coe_mul_delta,
      ultralimitAction_betaMulDelta DS p.1 q x, hqx, hpx]
  have hK_closed : IsClosed K :=
    hL_closed.inter (isClosed_eq
      ((DS.continuous_ultralimitAction x).comp continuous_subtype_val) continuous_const)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  have _ : Nonempty K := hK_ne.to_subtype
  let _ : Semigroup K :=
    { mul := fun a b ↦ ⟨a.1 * b.1, hK_mul a.1 a.2 b.1 b.2⟩
      mul_assoc := fun a b c ↦ Subtype.ext (mul_assoc a.1 b.1 c.1) }
  let _ : IsRightTopologicalSemigroup K :=
    { continuous_mul_right := fun b ↦
        Topology.IsInducing.subtypeVal.continuous_iff.mpr
          ((IsRightTopologicalSemigroup.continuous_mul_right b.1).comp continuous_subtype_val) }
  obtain ⟨p, hpid⟩ := Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := K)
  exact ⟨p.1, p.2.1, congrArg Subtype.val hpid.eq, p.2.2⟩

private theorem exists_idempotent_mem_imp_isUniformlyRecurrent
    (DS : PartialDynamicalSystem S X) {L : Set (PartialSemigroup.delta S)}
    (hL : Semigroup.IsMinimalLeftIdeal (PartialSemigroup.delta S) L) {x : X}
    (hex : ∃ p ∈ L, IsIdempotentElem p ∧ DS.ultralimitAction p.1 x = x) :
    IsUniformlyRecurrent DS x := by
  obtain ⟨p, hpL, _, hpx⟩ := hex
  rw [isUniformlyRecurrent_iff]
  intro U hU
  let B : Set S := {s : S | DS.act s x ∈ U}
  by_contra hnotSyn
  have hnotA : ¬ IsASyndetic B := fun hA ↦ hnotSyn (isASyndetic_iff_isSyndetic.mp hA)
  obtain ⟨G, r, _, hrG⟩ := exists_delta_not_isASyndetic_witness hnotA
  let J : Set (PartialSemigroup.delta S) :=
    Set.range (fun w : PartialSemigroup.delta S ↦ w * r * p)
  have hJ_ideal : Semigroup.IsLeftIdeal (PartialSemigroup.delta S) J := by
    refine ⟨⟨p * r * p, p, rfl⟩, fun s _ ⟨w, hw⟩ ↦ ?_⟩
    rw [← hw, ← mul_assoc, ← mul_assoc]
    exact ⟨s * w, rfl⟩
  have hJ_sub : J ⊆ L := by
    rintro _ ⟨w, rfl⟩
    exact hL.mul_mem (w * r) hpL
  have hJ_eq : J = L := hL.eq_of_subset hJ_sub hJ_ideal
  obtain ⟨w, hwrp⟩ : p ∈ J := hJ_eq.symm ▸ hpL
  let q : PartialSemigroup.delta S := w * r
  have hqp : q * p = p := hwrp
  have hqx : DS.ultralimitAction q.1 x = x := by
    calc
      DS.ultralimitAction q.1 x
          = DS.ultralimitAction q.1 (DS.ultralimitAction p.1 x) := by rw [hpx]
      _ = DS.ultralimitAction (PartialSemigroup.betaMulDelta q.1 p) x :=
          (ultralimitAction_betaMulDelta DS q.1 p x).symm
      _ = DS.ultralimitAction (q * p).1 x := rfl
      _ = DS.ultralimitAction p.1 x := by rw [hqp]
      _ = x := hpx
  have hBq : B ∈ q.1 := by
    have hlim : PaperLib.Ultrafilter.HasPLimit q.1 (fun s ↦ DS.act s x) x :=
      Ultrafilter.pLim_eq_iff.mp (by rw [← PartialDynamicalSystem.ultralimitAction_def]; exact hqx)
    exact hlim U hU
  change {s : S | PartialSemigroup.leftPreimage s B ∈ r.1} ∈ w.1 at hBq
  have hsig : PartialSemigroup.sigma G ∈ w.1 := by
    rw [PartialSemigroup.sigma_def]
    exact (Filter.biInter_finset_mem G).mpr fun s _ ↦ w.2 s
  obtain ⟨s, hsB, hsG⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hBq hsig)
  exact hrG s hsG hsB

/-- **Equivalence for uniformly recurrent points**: for any dynamical system `DS` over an
adequate partial semigroup `S`, any minimal left ideal `L` of `PartialSemigroup.delta S`, and any
point `x : X`, the following are equivalent:
(a) `x` is uniformly recurrent;
(b) there exists `p ∈ L` with `DS.ultralimitAction p.1 x = x`;
(c) there exists an idempotent `p ∈ L` with `DS.ultralimitAction p.1 x = x`. -/
theorem tfae_isUniformlyRecurrent (DS : PartialDynamicalSystem S X)
    {L : Set (PartialSemigroup.delta S)}
    (hL : Semigroup.IsMinimalLeftIdeal (PartialSemigroup.delta S) L) (x : X) :
    List.TFAE [
      IsUniformlyRecurrent DS x,
      ∃ p ∈ L, DS.ultralimitAction p.1 x = x,
      ∃ p ∈ L, IsIdempotentElem p ∧ DS.ultralimitAction p.1 x = x
    ] := by
  tfae_have 1 → 2 := isUniformlyRecurrent_imp_exists_mem_isMinimalLeftIdeal DS hL
  tfae_have 2 → 3 := exists_mem_imp_exists_idempotent_mem_isMinimalLeftIdeal DS hL
  tfae_have 3 → 1 := exists_idempotent_mem_imp_isUniformlyRecurrent DS hL
  tfae_finish

/-- `x` is uniformly recurrent iff there exists `p ∈ L` with `DS.ultralimitAction p.1 x = x` for a
minimal left ideal `L` of `PartialSemigroup.delta S`. -/
theorem isUniformlyRecurrent_iff_exists_mem_isMinimalLeftIdeal
    (DS : PartialDynamicalSystem S X) {L : Set (PartialSemigroup.delta S)}
    (hL : Semigroup.IsMinimalLeftIdeal (PartialSemigroup.delta S) L) (x : X) :
    IsUniformlyRecurrent DS x ↔ ∃ p ∈ L, DS.ultralimitAction p.1 x = x :=
  (tfae_isUniformlyRecurrent DS hL x).out 1 2

/-- `x` is uniformly recurrent iff there exists an idempotent `p ∈ L` with
`DS.ultralimitAction p.1 x = x` for a minimal left ideal `L` of `PartialSemigroup.delta S`. -/
theorem isUniformlyRecurrent_iff_exists_idempotent_mem_isMinimalLeftIdeal
    (DS : PartialDynamicalSystem S X) {L : Set (PartialSemigroup.delta S)}
    (hL : Semigroup.IsMinimalLeftIdeal (PartialSemigroup.delta S) L) (x : X) :
    IsUniformlyRecurrent DS x ↔ ∃ p ∈ L, IsIdempotentElem p ∧ DS.ultralimitAction p.1 x = x :=
  (tfae_isUniformlyRecurrent DS hL x).out 1 3

/-! ### 2. Proximality and Minimal Idempotents -/

/-- Every point `x : X` in a dynamical system over an adequate partial semigroup `S` is proximal
to at least one uniformly recurrent point `y : X`. -/
theorem exists_isUniformlyRecurrent_areProximal
    (DS : PartialDynamicalSystem S X) (x : X) :
    ∃ y : X, IsUniformlyRecurrent DS y ∧ AreProximal DS x y := by
  obtain ⟨L, hL⟩ :=
    Semigroup.exists_isMinimalLeftIdeal_of_isRightTopologicalSemigroup
      (S := PartialSemigroup.delta S)
  obtain ⟨p, hpL, hpid⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hL
  let y : X := DS.ultralimitAction p.1 x
  have hpy : DS.ultralimitAction p.1 y = y := by
    calc
      DS.ultralimitAction p.1 y
          = DS.ultralimitAction p.1 (DS.ultralimitAction p.1 x) := rfl
      _ = DS.ultralimitAction (PartialSemigroup.betaMulDelta p.1 p) x :=
          (ultralimitAction_betaMulDelta DS p.1 p x).symm
      _ = DS.ultralimitAction (p * p).1 x := rfl
      _ = DS.ultralimitAction p.1 x := by rw [hpid.eq]
      _ = y := rfl
  refine ⟨y, ?_, ?_⟩
  · exact (isUniformlyRecurrent_iff_exists_idempotent_mem_isMinimalLeftIdeal DS hL y).mpr
      ⟨p, hpL, hpid, hpy⟩
  · exact (areProximal_iff_exists_delta_ultralimitAction_eq DS).mpr ⟨p, p.2, hpy.symm⟩

/-- If `x` and `y` are proximal in a dynamical system over an adequate partial semigroup `S`, then
there exists a minimal left ideal `L` of `PartialSemigroup.delta S` such that
`DS.ultralimitAction p.1 x = DS.ultralimitAction p.1 y` for all `p ∈ L`. -/
theorem exists_isMinimalLeftIdeal_forall_ultralimitAction_eq
    (DS : PartialDynamicalSystem S X) {x y : X} (hxy : AreProximal DS x y) :
    ∃ L : Set (PartialSemigroup.delta S),
      Semigroup.IsMinimalLeftIdeal (PartialSemigroup.delta S) L ∧
        ∀ p ∈ L, DS.ultralimitAction p.1 x = DS.ultralimitAction p.1 y := by
  let I : Set (PartialSemigroup.delta S) :=
    {p : PartialSemigroup.delta S | DS.ultralimitAction p.1 x = DS.ultralimitAction p.1 y}
  have hI_ne : I.Nonempty := by
    obtain ⟨p₀, hp₀, heq⟩ := (areProximal_iff_exists_delta_ultralimitAction_eq DS).mp hxy
    exact ⟨⟨p₀, hp₀⟩, heq⟩
  have hI_ideal : Semigroup.IsLeftIdeal (PartialSemigroup.delta S) I := by
    refine ⟨hI_ne, fun q p hp ↦ ?_⟩
    rw [Set.mem_ofPred_eq, PartialSemigroup.coe_mul_delta,
      ultralimitAction_betaMulDelta DS q.1 p x, ultralimitAction_betaMulDelta DS q.1 p y, hp]
  obtain ⟨L, hLI, hLmin⟩ := Semigroup.exists_isMinimalLeftIdeal_subset hI_ideal
  exact ⟨L, hLmin, fun p hpL ↦ hLI hpL⟩

/-- **Minimal idempotent characterization of proximality and uniform recurrence**: there exists a
minimal idempotent `p : PartialSemigroup.delta S` such that `DS.ultralimitAction p.1 x = y` if and
only if `x` and `y` are proximal and `y` is uniformly recurrent. -/
theorem exists_isMinimalIdempotentElem_ultralimitAction_eq_iff
    (DS : PartialDynamicalSystem S X) (x y : X) :
    (∃ p : PartialSemigroup.delta S,
      Semigroup.IsMinimalIdempotentElem p ∧ DS.ultralimitAction p.1 x = y) ↔
      AreProximal DS x y ∧ IsUniformlyRecurrent DS y := by
  constructor
  · rintro ⟨p, hpmin, hpxy⟩
    have hpMem : p ∈ Semigroup.minimalIdempotents (PartialSemigroup.delta S) :=
      Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdempotents.mp hpmin
    rw [Semigroup.mem_minimalIdempotents_iff, Semigroup.mem_minimalIdeal_iff] at hpMem
    obtain ⟨⟨L, hLmin, hpL⟩, hpid⟩ := hpMem
    have hpy : DS.ultralimitAction p.1 y = y := by
      calc
        DS.ultralimitAction p.1 y
            = DS.ultralimitAction p.1 (DS.ultralimitAction p.1 x) := by rw [hpxy]
        _ = DS.ultralimitAction (PartialSemigroup.betaMulDelta p.1 p) x :=
            (ultralimitAction_betaMulDelta DS p.1 p x).symm
        _ = DS.ultralimitAction (p * p).1 x := rfl
        _ = DS.ultralimitAction p.1 x := by rw [hpid.eq]
        _ = y := hpxy
    refine ⟨?_, ?_⟩
    · exact (areProximal_iff_exists_delta_ultralimitAction_eq DS).mpr
        ⟨p, p.2, hpxy.trans hpy.symm⟩
    · exact (isUniformlyRecurrent_iff_exists_idempotent_mem_isMinimalLeftIdeal DS hLmin y).mpr
        ⟨p, hpL, hpid, hpy⟩
  · rintro ⟨hxy, hUR⟩
    obtain ⟨L, hLmin, hLeq⟩ := exists_isMinimalLeftIdeal_forall_ultralimitAction_eq DS hxy
    obtain ⟨p, hpL, hpid, hpy⟩ :=
      (isUniformlyRecurrent_iff_exists_idempotent_mem_isMinimalLeftIdeal DS hLmin y).mp hUR
    have hpK : p ∈ Semigroup.minimalIdeal (PartialSemigroup.delta S) :=
      Semigroup.mem_minimalIdeal_iff.mpr ⟨L, hLmin, hpL⟩
    have hpmin : Semigroup.IsMinimalIdempotentElem p :=
      Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdempotents.mpr
        (Semigroup.mem_minimalIdempotents_iff.mpr ⟨hpK, hpid⟩)
    exact ⟨p, hpmin, (hLeq p hpL).trans hpy⟩

end UniformRecurrence

/-! ### 3. Symbolic Shift Dynamical Systems -/

section ShiftSystems

/-- The symbolic shift dynamical system on `S → Fin 2` for a partial semigroup `S`, acting via
`T_s(x)(u) = x(u · s)` if `s ∈ phi u` and `0` otherwise. -/
@[expose] noncomputable def shiftDynamicalSystem (S : Type*) [PartialSemigroup S] :
    PartialDynamicalSystem S (S → Fin 2) where
  act s x u := by
    classical
    exact if h : s ∈ PartialSemigroup.phi u then x (PartialSemigroup.pmulOfMemPhi h) else 0
  continuous_act s := by
    classical
    refine continuous_pi fun u ↦ ?_
    by_cases hu : s ∈ PartialSemigroup.phi u
    · have hfun : (fun x : S → Fin 2 ↦
          if h : s ∈ PartialSemigroup.phi u then x (PartialSemigroup.pmulOfMemPhi h) else 0) =
          fun x : S → Fin 2 ↦ x (PartialSemigroup.pmulOfMemPhi hu) := by
        funext x
        split_ifs
        rfl
      rw [hfun]
      exact continuous_apply _
    · have hfun : (fun x : S → Fin 2 ↦
          if h : s ∈ PartialSemigroup.phi u then x (PartialSemigroup.pmulOfMemPhi h) else 0) =
          fun _ : S → Fin 2 ↦ 0 := by
        funext x
        split_ifs
        rfl
      rw [hfun]
      exact continuous_const
  act_mul {s t} ht x := by
    classical
    funext u
    dsimp only
    by_cases h1 : s ∈ PartialSemigroup.phi u
    · by_cases h3 : PartialSemigroup.pmulOfMemPhi ht ∈ PartialSemigroup.phi u
      · have h2 : t ∈ PartialSemigroup.phi (PartialSemigroup.pmulOfMemPhi h1) :=
          (PartialSemigroup.mem_phi_pmulOfMemPhi_iff h1).mpr ⟨ht, h3⟩
        split_ifs
        exact congrArg x (PartialSemigroup.pmulOfMemPhi_assoc h1 ht h3)
      · have h2_not : t ∉ PartialSemigroup.phi (PartialSemigroup.pmulOfMemPhi h1) := by
          intro h2
          obtain ⟨_, h3'⟩ := (PartialSemigroup.mem_phi_pmulOfMemPhi_iff h1).mp h2
          exact h3 h3'
        split_ifs
        rfl
    · have h3_not : PartialSemigroup.pmulOfMemPhi ht ∉ PartialSemigroup.phi u := by
        intro h3
        have hassoc := PartialSemigroup.pmul_assoc u s t
        rw [PartialSemigroup.pmul_eq_some_pmulOfMemPhi ht, Option.bind_some,
          PartialSemigroup.pmul_eq_some_pmulOfMemPhi h3] at hassoc
        rcases Option.bind_eq_some_iff.mp hassoc with ⟨us, hus, _⟩
        exact h1 (PartialSemigroup.mem_phi_iff_exists.mpr ⟨us, hus⟩)
      split_ifs
      rfl

/-- Evaluation of `shiftDynamicalSystem`. -/
@[simp]
theorem shiftDynamicalSystem_act_apply {S : Type*} [PartialSemigroup S] (s : S)
    (x : S → Fin 2) (u : S) :
    (shiftDynamicalSystem S).act s x u =
      by
        classical
        exact if h : s ∈ PartialSemigroup.phi u then
          x (PartialSemigroup.pmulOfMemPhi h)
        else 0 := rfl

/-- The unitized symbolic shift dynamical system on `WithOne S → Fin 2` for a partial semigroup
`S`, acting via `T_s(x)(g) = x(g · (s : WithOne S))` if `(s : WithOne S) ∈ phi g` and `0`
otherwise. -/
@[expose] noncomputable def shiftWithOneDynamicalSystem (S : Type*) [PartialSemigroup S] :
    PartialDynamicalSystem S (WithOne S → Fin 2) where
  act s x g := by
    classical
    exact if h : (s : WithOne S) ∈ PartialSemigroup.phi g then
      x (PartialSemigroup.pmulOfMemPhi h)
    else 0
  continuous_act s := by
    classical
    refine continuous_pi fun g ↦ ?_
    by_cases hg : (s : WithOne S) ∈ PartialSemigroup.phi g
    · have hfun : (fun x : WithOne S → Fin 2 ↦
          if h : (s : WithOne S) ∈ PartialSemigroup.phi g then
            x (PartialSemigroup.pmulOfMemPhi h)
          else 0) =
          fun x : WithOne S → Fin 2 ↦ x (PartialSemigroup.pmulOfMemPhi hg) := by
        funext x
        split_ifs
        rfl
      rw [hfun]
      exact continuous_apply _
    · have hfun : (fun x : WithOne S → Fin 2 ↦
          if h : (s : WithOne S) ∈ PartialSemigroup.phi g then
            x (PartialSemigroup.pmulOfMemPhi h)
          else 0) =
          fun _ : WithOne S → Fin 2 ↦ 0 := by
        funext x
        split_ifs
        rfl
      rw [hfun]
      exact continuous_const
  act_mul {s t} ht x := by
    classical
    funext g
    dsimp only
    have hst_coe : (t : WithOne S) ∈ PartialSemigroup.phi (s : WithOne S) :=
      PartialSemigroup.coe_mem_phi_coe_iff.mpr ht
    have hst_eq : ((PartialSemigroup.pmulOfMemPhi ht : S) : WithOne S) =
        PartialSemigroup.pmulOfMemPhi hst_coe :=
      (PartialSemigroup.pmulOfMemPhi_coe_coe hst_coe).symm
    by_cases h1 : (s : WithOne S) ∈ PartialSemigroup.phi g
    · by_cases h3 : ((PartialSemigroup.pmulOfMemPhi ht : S) : WithOne S) ∈ PartialSemigroup.phi g
      · have h3' : PartialSemigroup.pmulOfMemPhi hst_coe ∈ PartialSemigroup.phi g := by
          rwa [← hst_eq]
        have h2 : (t : WithOne S) ∈ PartialSemigroup.phi (PartialSemigroup.pmulOfMemPhi h1) :=
          (PartialSemigroup.mem_phi_pmulOfMemPhi_iff h1).mpr ⟨hst_coe, h3'⟩
        split_ifs
        have hassoc := PartialSemigroup.pmulOfMemPhi_assoc h1 hst_coe h3'
        have harg : PartialSemigroup.pmulOfMemPhi h3' = PartialSemigroup.pmulOfMemPhi h3 := by
          apply (PartialSemigroup.pmulOfMemPhi_eq_iff h3').mpr
          rw [← hst_eq]
          exact PartialSemigroup.pmul_eq_some_pmulOfMemPhi h3
        exact congrArg x (hassoc.trans harg)
      · have h2_not :
            (t : WithOne S) ∉ PartialSemigroup.phi (PartialSemigroup.pmulOfMemPhi h1) := by
          intro h2
          obtain ⟨_, h3'⟩ := (PartialSemigroup.mem_phi_pmulOfMemPhi_iff h1).mp h2
          rw [← hst_eq] at h3'
          exact h3 h3'
        split_ifs
        rfl
    · have h3_not :
          ((PartialSemigroup.pmulOfMemPhi ht : S) : WithOne S) ∉ PartialSemigroup.phi g := by
        intro h3
        have h3' : PartialSemigroup.pmulOfMemPhi hst_coe ∈ PartialSemigroup.phi g := by
          rwa [← hst_eq]
        have hassoc := PartialSemigroup.pmul_assoc g (s : WithOne S) (t : WithOne S)
        rw [PartialSemigroup.pmul_eq_some_pmulOfMemPhi hst_coe, Option.bind_some,
          PartialSemigroup.pmul_eq_some_pmulOfMemPhi h3'] at hassoc
        rcases Option.bind_eq_some_iff.mp hassoc with ⟨gs, hgs, _⟩
        exact h1 (PartialSemigroup.mem_phi_iff_exists.mpr ⟨gs, hgs⟩)
      split_ifs
      rfl

/-- Evaluation of `shiftWithOneDynamicalSystem`. -/
@[simp]
theorem shiftWithOneDynamicalSystem_act_apply {S : Type*} [PartialSemigroup S] (s : S)
    (x : WithOne S → Fin 2) (g : WithOne S) :
    (shiftWithOneDynamicalSystem S).act s x g =
      by
        classical
        exact if h : (s : WithOne S) ∈ PartialSemigroup.phi g then
          x (PartialSemigroup.pmulOfMemPhi h)
        else 0 := rfl

/-- **Counterexample to the literal left-shift formulation of Lemma 2.22** (`main.tex:446-454`):
on the adequate partial semigroup `PartialSemigroup.NonemptyFinset ℕ+` (Example 1.7(2)), the
literal left-multiplication shift `T_s(x)(t) = x(s · t)` for `t ∈ phi s` (`0` otherwise) fails
the dynamical system action law `T_s (T_t x) = T_{s · t} x` for `t ∈ phi s` (specifically for
`s = {1}`, `t = {2}`, evaluated at `u = {3}` on the indicator of `{1, 2, 3}`). -/
theorem exists_isAdequate_leftShift_not_act_mul :
    ∃ (S : Type) (_ : PartialSemigroup S) (_ : PartialSemigroup.IsAdequate S)
      (s t : S) (ht : t ∈ PartialSemigroup.phi s) (x : S → Fin 2)
      (leftAct : S → (S → Fin 2) → (S → Fin 2)),
      (∀ (a : S) (y : S → Fin 2) (b : S),
        (∀ h : b ∈ PartialSemigroup.phi a, leftAct a y b = y (PartialSemigroup.pmulOfMemPhi h)) ∧
        (b ∉ PartialSemigroup.phi a → leftAct a y b = 0)) ∧
      leftAct s (leftAct t x) ≠ leftAct (PartialSemigroup.pmulOfMemPhi ht) x := by
  classical
  let S := PartialSemigroup.NonemptyFinset ℕ+
  let s : S := ⟨{1}, Finset.singleton_nonempty 1⟩
  let t : S := ⟨{2}, Finset.singleton_nonempty 2⟩
  let u : S := ⟨{3}, Finset.singleton_nonempty 3⟩
  have ht : t ∈ PartialSemigroup.phi s := by
    rw [PartialSemigroup.NonemptyFinset.mem_phi_iff,
      PartialSemigroup.NonemptyFinset.max'_singleton,
      PartialSemigroup.NonemptyFinset.min'_singleton]
    decide
  let x : S → Fin 2 := fun F ↦ if F.finset = {1, 2, 3} then 1 else 0
  let leftAct : S → (S → Fin 2) → (S → Fin 2) := fun a y b ↦
    if h : b ∈ PartialSemigroup.phi a then y (PartialSemigroup.pmulOfMemPhi h) else 0
  have hspec : ∀ (a : S) (y : S → Fin 2) (b : S),
      (∀ h : b ∈ PartialSemigroup.phi a, leftAct a y b = y (PartialSemigroup.pmulOfMemPhi h)) ∧
      (b ∉ PartialSemigroup.phi a → leftAct a y b = 0) := by
    intro a y b
    constructor
    · intro h
      dsimp only [leftAct]
      split_ifs
      rfl
    · intro h
      dsimp only [leftAct]
      split_ifs
      rfl
  refine ⟨S, inferInstance, inferInstance, s, t, ht, x, leftAct, hspec, fun heq ↦ ?_⟩
  have heq_u := congrFun heq u
  have hus : u ∈ PartialSemigroup.phi s := by
    rw [PartialSemigroup.NonemptyFinset.mem_phi_iff,
      PartialSemigroup.NonemptyFinset.max'_singleton,
      PartialSemigroup.NonemptyFinset.min'_singleton]
    decide
  have hsu_not : PartialSemigroup.pmulOfMemPhi hus ∉ PartialSemigroup.phi t := by
    rw [PartialSemigroup.NonemptyFinset.mem_phi_iff,
      PartialSemigroup.NonemptyFinset.max'_singleton]
    have hmem1 : (1 : ℕ+) ∈ (PartialSemigroup.pmulOfMemPhi hus).finset := by
      rw [PartialSemigroup.NonemptyFinset.mem_pmulOfMemPhi_finset]
      exact Or.inl (Finset.mem_singleton_self 1)
    exact not_lt_of_ge (le_trans (PartialSemigroup.NonemptyFinset.min'_le _ hmem1) (by decide))
  have hust : u ∈ PartialSemigroup.phi (PartialSemigroup.pmulOfMemPhi ht) := by
    rw [PartialSemigroup.NonemptyFinset.mem_phi_iff,
      PartialSemigroup.NonemptyFinset.min'_singleton]
    have hmax : (PartialSemigroup.pmulOfMemPhi ht).max' ≤ (2 : ℕ+) := by
      rw [PartialSemigroup.NonemptyFinset.max']
      refine Finset.max'_le _ _ _ fun a ha ↦ ?_
      rw [PartialSemigroup.NonemptyFinset.mem_pmulOfMemPhi_finset] at ha
      rcases ha with ha | ha <;> simp only [s, t, Finset.mem_singleton] at ha <;> subst ha <;>
        decide
    exact lt_of_le_of_lt hmax (by decide)
  have hstu_finset : (PartialSemigroup.pmulOfMemPhi hust).finset = {1, 2, 3} := by
    rw [PartialSemigroup.NonemptyFinset.pmulOfMemPhi_finset,
      PartialSemigroup.NonemptyFinset.pmulOfMemPhi_finset]
    ext a
    simp [s, t, u]
  have hlhs : leftAct s (leftAct t x) u = 0 := by
    rw [(hspec s (leftAct t x) u).1 hus, (hspec t x (PartialSemigroup.pmulOfMemPhi hus)).2 hsu_not]
  have hrhs : leftAct (PartialSemigroup.pmulOfMemPhi ht) x u = 1 := by
    rw [(hspec (PartialSemigroup.pmulOfMemPhi ht) x u).1 hust]
    dsimp only [x]
    split_ifs
    rfl
  rw [hlhs, hrhs] at heq_u
  exact absurd heq_u (by decide)

end ShiftSystems

/-! ### 4. Main Theorem: Dynamical Characterization of Central Sets -/

section MainTheorem

universe u

/-- **Dynamical characterization of central sets in adequate partial semigroups**: for any
adequate partial semigroup `S` and any subset `B : Set S`, `B` is central
(`PartialSemigroup.IsCentral B`) if and only if `B` is dynamically central
(`IsDynamicallyCentral B`). -/
theorem isCentral_iff_isDynamicallyCentral {S : Type u} [PartialSemigroup S]
    [PartialSemigroup.IsAdequate S] {B : Set S} :
    PartialSemigroup.IsCentral B ↔ IsDynamicallyCentral B := by
  classical
  constructor
  · rintro ⟨p, hpmin, hpB⟩
    let DS := shiftWithOneDynamicalSystem S
    let x : WithOne S → Fin 2 := fun g ↦
      WithOne.recOneCoe 0 (fun s ↦ if s ∈ B then 1 else 0) g
    let y : WithOne S → Fin 2 := DS.ultralimitAction p.1 x
    have hpair : AreProximal DS x y ∧ IsUniformlyRecurrent DS y :=
      (exists_isMinimalIdempotentElem_ultralimitAction_eq_iff DS x y).mp ⟨p, hpmin, rfl⟩
    let U : Set (WithOne S → Fin 2) := (fun z : WithOne S → Fin 2 ↦ z 1) ⁻¹' {y 1}
    have hUo : IsOpen U := (isOpen_discrete {y 1}).preimage (continuous_apply 1)
    have hU : U ∈ nhds y := hUo.mem_nhds rfl
    have hret : {s : S | DS.act s x ∈ U} ∈ p.1 :=
      (Ultrafilter.pLim_eq_iff.mp (DS.ultralimitAction_def p.1 x).symm) U hU
    obtain ⟨s₀, hs₀U, hs₀B⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hret hpB)
    have hone : (s₀ : WithOne S) ∈ PartialSemigroup.phi (1 : WithOne S) := by simp
    have hy1 : y 1 = 1 := by
      have hs₀1 : DS.act s₀ x 1 = y 1 := hs₀U
      rw [← hs₀1, shiftWithOneDynamicalSystem_act_apply]
      split_ifs
      rw [PartialSemigroup.pmulOfMemPhi_one_left]
      change (if s₀ ∈ B then (1 : Fin 2) else 0) = 1
      simp [hs₀B]
    refine isDynamicallyCentral_iff.mpr ⟨WithOne S → Fin 2, inferInstance, inferInstance,
      inferInstance, DS, x, y, U, hU, hpair.2, hpair.1, ?_⟩
    ext s
    simp only [U, Set.mem_preimage, Set.mem_singleton_iff, hy1]
    have h1s : (s : WithOne S) ∈ PartialSemigroup.phi (1 : WithOne S) := by simp
    change s ∈ B ↔ (shiftWithOneDynamicalSystem S).act s x 1 = 1
    rw [shiftWithOneDynamicalSystem_act_apply]
    split_ifs
    rw [PartialSemigroup.pmulOfMemPhi_one_left]
    change s ∈ B ↔ (if s ∈ B then (1 : Fin 2) else 0) = 1
    by_cases hsB : s ∈ B <;> simp [hsB]
  · intro hDC
    obtain ⟨X, _, _, _, DS, x, y, U, hU, hUR, hprox, rfl⟩ := isDynamicallyCentral_iff.mp hDC
    obtain ⟨p, hpmin, hpxy⟩ :=
      (exists_isMinimalIdempotentElem_ultralimitAction_eq_iff DS x y).mpr ⟨hprox, hUR⟩
    refine ⟨p, hpmin, ?_⟩
    have hlim : PaperLib.Ultrafilter.HasPLimit p.1 (fun s ↦ DS.act s x) y :=
      Ultrafilter.pLim_eq_iff.mp (by rw [← PartialDynamicalSystem.ultralimitAction_def]; exact hpxy)
    exact hlim U hU

section SemigroupSpecialization

open scoped PaperLib.BetaSemigroup

/-- **Bergelson–Hindman / Shi–Yang semigroup specialization**: in any nonempty semigroup `S`,
`B : Set S` belongs to a minimal idempotent of `Ultrafilter S` if and only if `B` is dynamically
central. -/
theorem semigroup_isCentral_iff_isDynamicallyCentral {S : Type u} [Semigroup S] [Nonempty S]
    {B : Set S} :
    (∃ p : Ultrafilter S, Semigroup.IsMinimalIdempotentElem p ∧ B ∈ p) ↔
      @IsDynamicallyCentral S (PartialSemigroup.instOfSemigroup S) B := by
  let _ := PartialSemigroup.instOfSemigroup S
  exact PartialSemigroup.isCentral_iff_exists_isMinimalIdempotentElem.symm.trans
    isCentral_iff_isDynamicallyCentral

end SemigroupSpecialization

/-- **Intended-domain non-vacuity witness**: on the adequate partial semigroup
`PartialSemigroup.NonemptyFinset ℕ+` of nonempty finite subsets of `ℕ+`, the proper nonempty
subset `B = {F | 1 ∉ F.finset}` is simultaneously central, dynamically central, syndetic, and
`ǎ`-syndetic. -/
theorem exists_nontrivial_central_and_dynamicallyCentral_witness :
    ∃ (S : Type) (_ : PartialSemigroup S) (_ : PartialSemigroup.IsAdequate S) (B : Set S),
      B.Nonempty ∧ B ≠ Set.univ ∧
        PartialSemigroup.IsCentral B ∧ IsDynamicallyCentral B ∧
        PartialSemigroup.IsSyndetic B ∧ IsASyndetic B := by
  let B : Set (PartialSemigroup.NonemptyFinset ℕ+) :=
    {F : PartialSemigroup.NonemptyFinset ℕ+ | (1 : ℕ+) ∉ F.finset}
  have hB_ne : B.Nonempty := by
    refine ⟨⟨{2}, Finset.singleton_nonempty 2⟩, ?_⟩
    simp [B]
  have hB_not_univ : B ≠ Set.univ := by
    intro huniv
    have hmem :
        (⟨{1}, Finset.singleton_nonempty 1⟩ : PartialSemigroup.NonemptyFinset ℕ+) ∈ B := by
      rw [huniv]; trivial
    simp [B] at hmem
  have hB_all_delta :
      ∀ p : PartialSemigroup.delta (PartialSemigroup.NonemptyFinset ℕ+), B ∈ p.1 := by
    intro p
    let e₁ : PartialSemigroup.NonemptyFinset ℕ+ := ⟨{1}, Finset.singleton_nonempty 1⟩
    have hphi : PartialSemigroup.phi e₁ ∈ p.1 := p.2 e₁
    refine Filter.mem_of_superset hphi fun G hG ↦ ?_
    rw [PartialSemigroup.NonemptyFinset.mem_phi_iff,
      PartialSemigroup.NonemptyFinset.max'_singleton] at hG
    intro h1G
    exact absurd hG (not_lt_of_ge (G.min'_le h1G))
  have hB_central : PartialSemigroup.IsCentral B := by
    obtain ⟨p, hpmin⟩ :=
      Semigroup.exists_mem_minimalIdempotents
        (S := PartialSemigroup.delta (PartialSemigroup.NonemptyFinset ℕ+))
    exact ⟨p, Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdempotents.mpr hpmin,
      hB_all_delta p⟩
  have hB_syn : PartialSemigroup.IsSyndetic B := by
    intro L hL
    obtain ⟨p, hpL⟩ := hL.nonempty
    exact ⟨p, hpL, hB_all_delta p⟩
  exact ⟨PartialSemigroup.NonemptyFinset ℕ+, inferInstance, inferInstance, B, hB_ne, hB_not_univ,
    hB_central, isCentral_iff_isDynamicallyCentral.mp hB_central,
    hB_syn, isASyndetic_iff_isSyndetic.mpr hB_syn⟩

end MainTheorem

end Papers.arxiv_2406_16918

end
