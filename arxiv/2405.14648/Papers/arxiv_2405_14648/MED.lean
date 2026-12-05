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

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Abel

/-!
# Ideals of Semigroups and Affine MED-Semigroups

This module formalizes Section 4 (`\section{Ideals of semigroups and affine MED-semigroups}`) of
García-García, Tapia-Ramos, and Vigneron-Tenorio (`arXiv:2405.14648`).

## Main declarations

- `Papers.arxiv_2405_14648.aperySet`: the Apéry set
  `\mathrm{Ap}(S, m) = \{s \in S \mid s - m \notin S\}`.
- `Papers.arxiv_2405_14648.finite_iInter_aperySet`: finiteness of
  `\bigcap_{\tau} \mathrm{Ap}(S, p_\tau)` for ray elements
  `p_\tau \in (\tau \cap S) \setminus \{0\}`.
- `Papers.arxiv_2405_14648.IsMEDSemigroup`: maximal embedding dimension affine semigroups
  (Definition 17).
- `Papers.arxiv_2405_14648.isMEDSemigroup_iff_nonRay_add_sub_mem`: minimal-generator
  characterization of MED-semigroups (Proposition 18).
- `Papers.arxiv_2405_14648.isMEDSemigroup_idealSubmonoid_range`,
  `Papers.arxiv_2405_14648.gapSet_idealSubmonoid_range`: `(M + S) \cup \{0\}` is a
  MED-semigroup and its gap set decomposes disjointly (Lemma 19).
- `Papers.arxiv_2405_14648.isCSemigroup_idealSubmonoid_range_iff`,
  `Papers.arxiv_2405_14648.coe_idealSubmonoid_range_eq_sdiff`: `\mathcal{C}`-semigroup
  equivalence and set difference formula for `(M + S) \cup \{0\}` (Proposition 20).
- `Papers.arxiv_2405_14648.gammaBoxSet`,
  `Papers.arxiv_2405_14648.closure_iUnion_add_gammaBoxSet_eq`: finite box `\Gamma` and
  generating set `\bigcup_\tau (m_\tau + \Gamma)` for `(M + S) \cup \{0\}` (Lemma 21).
- `Papers.arxiv_2405_14648.isMEDSemigroup_iff_rayIdeal_eq_sdiff`: characterization of
  MED-semigroups via `(E + S) \cup \{0\} = S \setminus A` (Theorem 22).
- `Papers.arxiv_2405_14648.decompBaseSet`, `Papers.arxiv_2405_14648.decompRaySet`,
  `Papers.arxiv_2405_14648.eq_decompBaseSet_union_iUnion`: ideal decomposition
  `S = S_0 \cup \bigcup_\tau (\mathrm{mult}_\tau(S) + S_\tau)` (Lemma 23).
- `Papers.arxiv_2405_14648.exists_isIncomparable_eq_decompBaseSet_union`: representation
  `S = S_0 \cup (X + S)` for an `S`-incomparable set `X` (Corollary 24).
- `Papers.arxiv_2405_14648.isMEDSemigroup_of_raySub_mem_cone_and_submonoid`: second family of
  MED-semigroups from semigroup ray-shift sets `S_\tau` (Proposition 25).

## Source correspondence

Corresponds to Section 4 of `main.tex`
(`arXiv:2405.14648`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14648

open Function

/-! ### Apéry Sets and Finiteness of Ray Intersections -/

section AperySets

variable {p : ℕ}

/-- The Apéry set `\mathrm{Ap}(S, m) = \{s \in S \mid s - m \notin S\}` of an additive submonoid
`S ≤ (Fin p → ℕ)` with respect to `m : Fin p → ℕ`. -/
def aperySet (S : AddSubmonoid (Fin p → ℕ)) (m : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {s ∈ (S : Set (Fin p → ℕ)) | ¬ ∃ u ∈ (S : Set (Fin p → ℕ)), u + m = s}

/-- Definitional unfolding of `aperySet`. -/
lemma aperySet_def (S : AddSubmonoid (Fin p → ℕ)) (m : Fin p → ℕ) :
    aperySet S m = {s ∈ (S : Set (Fin p → ℕ)) | ¬ ∃ u ∈ (S : Set (Fin p → ℕ)), u + m = s} :=
  rfl

/-- Membership in `aperySet S m`. -/
@[simp, grind =]
lemma mem_aperySet_iff {S : AddSubmonoid (Fin p → ℕ)} {m s : Fin p → ℕ} :
    s ∈ aperySet S m ↔ s ∈ S ∧ ¬ ∃ u ∈ S, u + m = s :=
  Iff.rfl

/-- Every element of `aperySet S m` belongs to `S`. -/
theorem aperySet_subset (S : AddSubmonoid (Fin p → ℕ)) (m : Fin p → ℕ) :
    aperySet S m ⊆ (S : Set (Fin p → ℕ)) :=
  fun _ hs ↦ hs.1

/-- Zero belongs to `aperySet S m` whenever `m ≠ 0`. -/
theorem zero_mem_aperySet (S : AddSubmonoid (Fin p → ℕ)) {m : Fin p → ℕ} (hm : m ≠ 0) :
    (0 : Fin p → ℕ) ∈ aperySet S m := by
  refine ⟨S.zero_mem, ?_⟩
  rintro ⟨u, -, hu⟩
  exact hm (add_eq_zero.mp hu).2

/-- `aperySet S m` is closed downward under `≤_S`: if `a + b ∈ aperySet S m` with `a, b ∈ S`,
then `a ∈ aperySet S m` and `b ∈ aperySet S m`. -/
theorem mem_aperySet_left_of_add {S : AddSubmonoid (Fin p → ℕ)} {m a b : Fin p → ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a + b ∈ aperySet S m) :
    a ∈ aperySet S m := by
  refine ⟨ha, ?_⟩
  rintro ⟨u, huS, rfl⟩
  exact hab.2 ⟨u + b, S.add_mem huS hb, by abel⟩

/-- Right downward closure of `aperySet S m` under addition in `S`. -/
theorem mem_aperySet_right_of_add {S : AddSubmonoid (Fin p → ℕ)} {m a b : Fin p → ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a + b ∈ aperySet S m) :
    b ∈ aperySet S m :=
  mem_aperySet_left_of_add hb ha (add_comm a b ▸ hab)

/-- A non-trivial finitely generated submonoid `S ≤ (Fin p → ℕ)` has at least one extremal ray. -/
theorem nonempty_extremalRay_of_ne_bot {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hS_ne : S ≠ ⊥) : Nonempty (ExtremalRay S) := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hcone := coneOfSet_eq_coneOfSet_extremalRays hS
  rw [Set.iUnion_of_empty] at hcone
  apply hS_ne
  rw [eq_bot_iff]
  intro x hx
  have hx_cone : x ∈ coneOfSet (∅ : Set (Fin p → ℕ)) := by
    rw [← hcone]
    exact subset_coneOfSet _ hx
  rw [mem_coneOfSet_iff, coneHullOfSet_def, Set.image_empty] at hx_cone
  change toRatVec p x ∈ Submodule.span {q : ℚ // 0 ≤ q} (∅ : Set (Fin p → ℚ)) at hx_cone
  rw [Submodule.span_empty, Submodule.mem_bot] at hx_cone
  exact AddSubmonoid.mem_bot.mpr (toRatVec_injective p (hx_cone.trans (map_zero _).symm))

/-- When `ExtremalRay S` is nonempty, `⋂ τ, aperySet S (m_ray τ)` equals
`S \ (Set.range m_ray + S)`. -/
theorem iInter_aperySet_eq_sdiff_idealAddSet (S : AddSubmonoid (Fin p → ℕ))
    [Nonempty (ExtremalRay S)] (m_ray : ExtremalRay S → (Fin p → ℕ)) :
    (⋂ τ : ExtremalRay S, aperySet S (m_ray τ)) =
      (S : Set (Fin p → ℕ)) \ idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ)) := by
  ext s
  simp only [Set.mem_iInter, mem_aperySet_iff, Set.mem_sdiff, SetLike.mem_coe,
    mem_idealAddSet_iff, Set.mem_range]
  constructor
  · intro h
    obtain ⟨τ₀⟩ := ‹Nonempty (ExtremalRay S)›
    refine ⟨(h τ₀).1, ?_⟩
    rintro ⟨_, ⟨τ, rfl⟩, u, huS, hsum⟩
    exact (h τ).2 ⟨u, huS, add_comm u (m_ray τ) ▸ hsum⟩
  · rintro ⟨hsS, hnot⟩ τ
    refine ⟨hsS, ?_⟩
    rintro ⟨u, huS, hsum⟩
    exact hnot ⟨m_ray τ, ⟨τ, rfl⟩, u, huS, add_comm (m_ray τ) u ▸ hsum⟩

private lemma exists_finset_coeff_of_mem_closure_med {F : Finset (Fin p → ℕ)} {y : Fin p → ℕ}
    (hy : y ∈ AddSubmonoid.closure (F : Set (Fin p → ℕ))) :
    ∃ c : F → ℕ, ∑ f : F, c f • f.1 = y := by
  classical
  induction hy using AddSubmonoid.closure_induction with
  | mem g hg =>
    refine ⟨fun f ↦ if f = ⟨g, hg⟩ then 1 else 0, ?_⟩
    simp
  | zero =>
    exact ⟨0, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨ca, hca⟩ := iha
    obtain ⟨cb, hcb⟩ := ihb
    refine ⟨ca + cb, ?_⟩
    simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hca, hcb]

/-- For a non-trivial affine semigroup `S` and any choice of non-zero elements `p_ray τ ∈ τ ∩ S`,
the intersection `⋂ τ : ExtremalRay S, aperySet S (p_ray τ)` is finite. -/
theorem finite_iInter_aperySet {S : AddSubmonoid (Fin p → ℕ)} (hS : IsAffineSemigroup S)
    (hS_ne : S ≠ ⊥) (p_ray : ExtremalRay S → (Fin p → ℕ))
    (hp : ∀ τ : ExtremalRay S, p_ray τ ∈ extremalRaySet τ ∩ S ∧ p_ray τ ≠ 0) :
    (⋂ τ : ExtremalRay S, aperySet S (p_ray τ)).Finite := by
  classical
  have : Nonempty (ExtremalRay S) := nonempty_extremalRay_of_ne_bot hS hS_ne
  rw [iInter_aperySet_eq_sdiff_idealAddSet]
  let P : Set (Fin p → ℕ) := idealAddSet (Set.range p_ray) (S : Set (Fin p → ℕ))
  have hP : IsSemigroupIdeal S P :=
    idealAddSet_isSemigroupIdeal (Set.range_subset_iff.mpr fun τ ↦ (hp τ).1.2)
  have hcone_eq : coneOfSet P = coneOfSet (S : Set (Fin p → ℕ)) := by
    refine ((isAffineSemigroup_and_coneOfSet_eq_iff hS hP).mpr fun τ ↦ ?_).2
    refine ⟨p_ray τ, ⟨?_, Set.mem_singleton_iff.not.mpr (hp τ).2⟩, (hp τ).1.1⟩
    exact ⟨p_ray τ, ⟨τ, rfl⟩, 0, S.zero_mem, add_zero _⟩
  obtain ⟨G, hG⟩ := AddSubmonoid.isAddFG_iff.mp hS
  have hex_k : ∀ g : G, ∃ k : ℕ, 0 < k ∧ (g.1 ≠ 0 → k • g.1 ∈ P) := by
    intro g
    by_cases hg0 : g.1 = 0
    · exact ⟨1, Nat.one_pos, fun h ↦ (h hg0).elim⟩
    · have hg_cone : g.1 ∈ coneOfSet P := by
        rw [hcone_eq, ← hG]
        exact closure_le_coneOfSet _
          (AddSubmonoid.subset_closure (AddSubmonoid.subset_closure (Finset.mem_coe.mpr g.2)))
      obtain ⟨k, hkpos, hkcl⟩ := (mem_coneOfSet_iff_exists_nsmul_mem_closure P g.1).mp hg_cone
      have hcl_le : AddSubmonoid.closure P ≤ idealSubmonoid P hP :=
        AddSubmonoid.closure_le.mpr (Set.subset_insert 0 P)
      have hkg_ne : k • g.1 ≠ 0 :=
        fun h0 ↦ hg0 (nsmul_right_injective hkpos.ne' (by simpa using h0))
      refine ⟨k, hkpos, fun _ ↦ ?_⟩
      have hk_T : k • g.1 = 0 ∨ k • g.1 ∈ P := (mem_idealSubmonoid_iff hP).mp (hcl_le hkcl)
      rcases hk_T with h0 | hmem
      · exact (hkg_ne h0).elim
      · exact hmem
  let k_g : G → ℕ := fun g ↦ Classical.choose (hex_k g)
  have hk_g : ∀ g : G, 0 < k_g g ∧ (g.1 ≠ 0 → k_g g • g.1 ∈ P) :=
    fun g ↦ Classical.choose_spec (hex_k g)
  let box : Finset (G → ℕ) := Fintype.piFinset fun g : G ↦ Finset.range (k_g g)
  refine (Finset.finite_toSet (box.image fun c : G → ℕ ↦ ∑ g : G, c g • g.1)).subset ?_
  rintro s ⟨hsS, hsP⟩
  rw [← hG] at hsS
  obtain ⟨c, hcs⟩ := exists_finset_coeff_of_mem_closure_med hsS
  let c' : G → ℕ := fun g ↦ if g.1 = 0 then 0 else c g
  have hc's : ∑ g : G, c' g • g.1 = s := by
    rw [← hcs]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    dsimp only [c']
    split_ifs with hg0
    · simp [hg0]
    · rfl
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨c', (Fintype.mem_piFinset).mpr fun g ↦ Finset.mem_range.mpr ?_, hc's⟩
  by_contra hge
  push Not at hge
  have hg_ne0 : g.1 ≠ 0 := by
    intro hg0
    have hc'0 : c' g = 0 := by simp [c', hg0]
    have hkpos := (hk_g g).1
    omega
  have hrem_S : ((c' g - k_g g) • g.1 + ∑ g' ∈ Finset.univ.erase g, c' g' • g'.1) ∈ S := by
    rw [← hG]
    refine (AddSubmonoid.closure _).add_mem
      ((AddSubmonoid.closure _).nsmul_mem
        (AddSubmonoid.subset_closure (Finset.mem_coe.mpr g.2)) _) ?_
    exact AddSubmonoid.sum_mem _ fun g' _ ↦
      (AddSubmonoid.closure _).nsmul_mem
        (AddSubmonoid.subset_closure (Finset.mem_coe.mpr g'.2)) _
  have hs_split :
      k_g g • g.1 + ((c' g - k_g g) • g.1 + ∑ g' ∈ Finset.univ.erase g, c' g' • g'.1) = s := by
    rw [← add_assoc, ← add_nsmul, Nat.add_sub_of_le hge,
      Finset.add_sum_erase Finset.univ (fun g' : G ↦ c' g' • g'.1) (Finset.mem_univ g)]
    exact hc's
  exact hsP (hs_split ▸ hP.2 (k_g g • g.1) ((hk_g g).2 hg_ne0) _ hrem_S)

/-- Every non-ray minimal generator `x ∈ msg S \ Set.range (rayMultiplicity S)` belongs to
`⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)`. -/
theorem msg_nonRay_subset_iInter_aperySet {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) :
    have : S.FG := hS
    (msg S : Set (Fin p → ℕ)) \ Set.range (rayMultiplicity S) ⊆
      ⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ) := by
  intro _ x hx
  obtain ⟨hx_msg, hx_nray⟩ := hx
  rw [Set.mem_iInter]
  intro τ
  rw [Finset.mem_coe, mem_msg_iff] at hx_msg
  obtain ⟨hxS, _, hirr⟩ := hx_msg
  refine ⟨hxS, ?_⟩
  rintro ⟨u, huS, hsum⟩
  rcases hirr u huS (rayMultiplicity S τ) (rayMultiplicity_mem hS τ) hsum with rfl | h0
  · exact hx_nray ⟨τ, by simpa using hsum⟩
  · exact rayMultiplicity_ne_zero hS τ h0

end AperySets

/-! ### Maximal Embedding Dimension Affine Semigroups -/

section MEDDefinition

variable {p : ℕ}

/-- An affine semigroup `S ≤ (Fin p → ℕ)` is a maximal embedding dimension affine semigroup
(`MED`-semigroup) if `⋂_τ \mathrm{Ap}(S, \mathrm{mult}_\tau(S)) = A ∪ \{0\}`, where
`A = \mathrm{msg}(S) \setminus \{\mathrm{mult}_1(S), \ldots, \mathrm{mult}_t(S)\}`. -/
def IsMEDSemigroup (S : AddSubmonoid (Fin p → ℕ)) : Prop :=
  ∃ _ : S.FG,
    (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) =
      insert 0 ((msg S : Set (Fin p → ℕ)) \ Set.range (rayMultiplicity S))

/-- Definitional unfolding of `IsMEDSemigroup`. -/
lemma isMEDSemigroup_def (S : AddSubmonoid (Fin p → ℕ)) :
    IsMEDSemigroup S ↔
      ∃ _ : S.FG,
        (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) =
          insert 0 ((msg S : Set (Fin p → ℕ)) \ Set.range (rayMultiplicity S)) :=
  Iff.rfl

/-- Unfolding of `IsMEDSemigroup` when `[S.FG]` is in scope. -/
lemma isMEDSemigroup_iff_of_fg {S : AddSubmonoid (Fin p → ℕ)} [S.FG] :
    IsMEDSemigroup S ↔
      (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) =
        insert 0 ((msg S : Set (Fin p → ℕ)) \ Set.range (rayMultiplicity S)) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Minimal-generator characterization of MED-semigroups: a non-trivial affine semigroup `S` is a
MED-semigroup if and only if for every `x, y ∈ msg(S) \ Set.range (rayMultiplicity S)`, there
exist an extremal ray `τ` and `s ∈ S` such that `s + rayMultiplicity S τ = x + y`. -/
theorem isMEDSemigroup_iff_nonRay_add_sub_mem {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hS_ne : S ≠ ⊥) :
    have : S.FG := hS
    IsMEDSemigroup S ↔
      ∀ x ∈ (msg S : Set (Fin p → ℕ)) \ Set.range (rayMultiplicity S),
        ∀ y ∈ (msg S : Set (Fin p → ℕ)) \ Set.range (rayMultiplicity S),
          ∃ τ : ExtremalRay S, ∃ s ∈ S, s + rayMultiplicity S τ = x + y := by
  have : S.FG := hS
  have : Nonempty (ExtremalRay S) := nonempty_extremalRay_of_ne_bot hS hS_ne
  rw [isMEDSemigroup_iff_of_fg]
  constructor
  · intro hmed x hx y hy
    by_contra hnot
    push Not at hnot
    have hxS : x ∈ S := msg_subset S hx.1
    have hyS : y ∈ S := msg_subset S hy.1
    have hxy_inter : x + y ∈ ⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ) := by
      rw [Set.mem_iInter]
      intro τ
      exact ⟨S.add_mem hxS hyS, fun ⟨s, hsS, hsum⟩ ↦ hnot τ s hsS hsum⟩
    rw [hmed, Set.mem_insert_iff] at hxy_inter
    rcases hxy_inter with h0 | hA
    · exact zero_notMem_msg S ((add_eq_zero.mp h0).1 ▸ hx.1)
    · have hA_msg : x + y ∈ (msg S : Set (Fin p → ℕ)) := hA.1
      rw [Finset.mem_coe, mem_msg_iff] at hA_msg
      rcases hA_msg.2.2 x hxS y hyS rfl with rfl | rfl
      · exact zero_notMem_msg S hx.1
      · exact zero_notMem_msg S hy.1
  · intro hpair
    refine Set.Subset.antisymm ?_ ?_
    · have hcl : ∀ z ∈ AddSubmonoid.closure (msg S : Set (Fin p → ℕ)),
          z ∈ (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) →
          z ∈ insert 0 ((msg S : Set (Fin p → ℕ)) \ Set.range (rayMultiplicity S)) := by
        intro z hz
        induction hz using AddSubmonoid.closure_induction with
        | mem g hg =>
          intro hg_inter
          right
          refine ⟨hg, ?_⟩
          rintro ⟨τ, hτ⟩
          rw [Set.mem_iInter] at hg_inter
          exact (hg_inter τ).2 ⟨0, S.zero_mem, by simpa using hτ⟩
        | zero =>
          intro _
          exact Set.mem_insert 0 _
        | add a b ha hb iha ihb =>
          intro hab_inter
          have haS : a ∈ S := closure_msg_eq S ▸ ha
          have hbS : b ∈ S := closure_msg_eq S ▸ hb
          have ha_inter : a ∈ ⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ) := by
            rw [Set.mem_iInter] at hab_inter ⊢
            intro τ
            exact mem_aperySet_left_of_add haS hbS (hab_inter τ)
          have hb_inter : b ∈ ⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ) := by
            rw [Set.mem_iInter] at hab_inter ⊢
            intro τ
            exact mem_aperySet_right_of_add haS hbS (hab_inter τ)
          rcases iha ha_inter with rfl | haA
          · simpa using ihb hb_inter
          · rcases ihb hb_inter with rfl | hbA
            · simpa using Or.inr haA
            · obtain ⟨τ, s, hsS, hsum⟩ := hpair a haA b hbA
              rw [Set.mem_iInter] at hab_inter
              exact ((hab_inter τ).2 ⟨s, hsS, hsum⟩).elim
      intro z hz
      obtain ⟨τ₀⟩ := ‹Nonempty (ExtremalRay S)›
      have hzS : z ∈ S := ((Set.mem_iInter.mp hz) τ₀).1
      rw [← closure_msg_eq S] at hzS
      exact hcl z hzS hz
    · rintro x (rfl | hxA)
      · rw [Set.mem_iInter]
        intro τ
        exact zero_mem_aperySet S (rayMultiplicity_ne_zero hS τ)
      · exact msg_nonRay_subset_iInter_aperySet hS hxA

end MEDDefinition

/-! ### Ideals Generated by Ray Elements and Construction of MED-Semigroups -/

section RayIdeals

variable {p : ℕ}

private noncomputable def extremalRayCastAux {C₁ C₂ : AddSubmonoid (Fin p → ℕ)} (h : C₁ = C₂)
    (τ : {F : SaturatedAddSubmonoid C₂ // AffineAddMonoid.dim F = 1}) :
    {F : SaturatedAddSubmonoid C₁ // AffineAddMonoid.dim F = 1} :=
  h ▸ τ

private lemma extremalRaySet_castAux {C₁ C₂ : AddSubmonoid (Fin p → ℕ)} (h : C₁ = C₂)
    (τ : {F : SaturatedAddSubmonoid C₂ // AffineAddMonoid.dim F = 1}) :
    Subtype.val '' ((extremalRayCastAux h τ).1 : Set C₁) = Subtype.val '' (τ.1 : Set C₂) := by
  subst h
  rfl

private noncomputable def extremalRayCast {S T : AddSubmonoid (Fin p → ℕ)}
    (hcone : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)))
    (τ : ExtremalRay S) : ExtremalRay T :=
  extremalRayCastAux hcone τ

private lemma extremalRaySet_cast {S T : AddSubmonoid (Fin p → ℕ)}
    (hcone : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)))
    (τ : ExtremalRay S) :
    extremalRaySet (extremalRayCast hcone τ) = extremalRaySet τ :=
  extremalRaySet_castAux hcone τ

private lemma rayMultiplicity_idealSubmonoid_range {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (m_ray : ExtremalRay S → (Fin p → ℕ))
    (hm : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ S ∧ m_ray τ ≠ 0)
    (hP : IsSemigroupIdeal S (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))))
    (hT : IsAffineSemigroup
      (idealSubmonoid (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) hP))
    (hcone : coneOfSet
      ((idealSubmonoid (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) hP :
        AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)))
    (τ : ExtremalRay S) :
    rayMultiplicity
      (idealSubmonoid (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) hP)
      (extremalRayCast hcone τ) = m_ray τ := by
  let T := idealSubmonoid (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) hP
  have hm_ray_T : m_ray τ ∈ extremalRaySet (extremalRayCast hcone τ) := by
    rw [extremalRaySet_cast hcone τ]
    exact (hm τ).1.1
  have hm_mem_T : m_ray τ ∈ T :=
    Or.inr ⟨m_ray τ, ⟨τ, rfl⟩, 0, S.zero_mem, add_zero _⟩
  have hle : rayMultiplicity T (extremalRayCast hcone τ) ≤ m_ray τ :=
    rayMultiplicity_le_of_mem hT (extremalRayCast hcone τ) hm_ray_T hm_mem_T (hm τ).2
  have hx_mem_T : rayMultiplicity T (extremalRayCast hcone τ) ∈ T :=
    rayMultiplicity_mem hT (extremalRayCast hcone τ)
  have hx_ne : rayMultiplicity T (extremalRayCast hcone τ) ≠ 0 :=
    rayMultiplicity_ne_zero hT (extremalRayCast hcone τ)
  have hx_P : rayMultiplicity T (extremalRayCast hcone τ) ∈
      idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ)) := by
    rcases hx_mem_T with h0 | hmem
    · exact (hx_ne h0).elim
    · exact hmem
  obtain ⟨_, ⟨τ', rfl⟩, s, hsS, hsum⟩ := hx_P
  have hx_ray_S : rayMultiplicity T (extremalRayCast hcone τ) ∈ extremalRaySet τ := by
    rw [← extremalRaySet_cast hcone τ]
    exact rayMultiplicity_mem_extremalRaySet hT (extremalRayCast hcone τ)
  have hm'_cone : m_ray τ' ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
    extremalRaySet_subset_cone τ' (hm τ').1.1
  have hs_cone : s ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
    closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS)
  have hm'_ray_τ : m_ray τ' ∈ extremalRaySet τ :=
    ((mem_extremalRaySet_add_iff τ hm'_cone hs_cone).mp (hsum ▸ hx_ray_S)).1
  have hτ_eq : τ' = τ := by
    by_contra hne
    have hinter := extremalRaySet_inter_eq_zero hS hne
    have hm'_inter : m_ray τ' ∈ extremalRaySet τ' ∩ extremalRaySet τ := ⟨(hm τ').1.1, hm'_ray_τ⟩
    rw [hinter, Set.mem_singleton_iff] at hm'_inter
    exact (hm τ').2 hm'_inter
  subst τ'
  ext j
  change rayMultiplicity T (extremalRayCast hcone τ) j = m_ray τ j
  have hle_j : rayMultiplicity T (extremalRayCast hcone τ) j ≤ m_ray τ j := hle j
  have hge_j : m_ray τ j ≤ rayMultiplicity T (extremalRayCast hcone τ) j := by
    have hj := congrFun hsum j
    simp only [Pi.add_apply] at hj
    omega
  omega

/-- For any non-trivial affine semigroup `S` and ray elements `m_ray τ ∈ (τ ∩ S) \ {0}`, the
submonoid `T = (Set.range m_ray + S) ∪ {0}` is a MED-semigroup. -/
theorem isMEDSemigroup_idealSubmonoid_range {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hS_ne : S ≠ ⊥) (m_ray : ExtremalRay S → (Fin p → ℕ))
    (hm : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ S ∧ m_ray τ ≠ 0) :
    have hP : IsSemigroupIdeal S (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) :=
      idealAddSet_isSemigroupIdeal (Set.range_subset_iff.mpr fun τ ↦ (hm τ).1.2)
    IsMEDSemigroup
      (idealSubmonoid (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) hP) := by
  intro hP
  have : Nonempty (ExtremalRay S) := nonempty_extremalRay_of_ne_bot hS hS_ne
  let P := idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))
  let T := idealSubmonoid P hP
  obtain ⟨hT, hcone_P⟩ := (isAffineSemigroup_and_coneOfSet_eq_iff hS hP).mpr fun τ ↦
    ⟨m_ray τ, ⟨⟨m_ray τ, ⟨τ, rfl⟩, 0, S.zero_mem, add_zero _⟩,
      Set.mem_singleton_iff.not.mpr (hm τ).2⟩, (hm τ).1.1⟩
  have hcone_T : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) :=
    (coneOfSet_idealSubmonoid hP).trans hcone_P
  have : T.FG := hT
  rw [isMEDSemigroup_iff_of_fg]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x hx_inter
    by_cases hx0 : x = 0
    · subst hx0
      exact Set.mem_insert 0 _
    · right
      rw [Set.mem_iInter] at hx_inter
      obtain ⟨τ₀⟩ := ‹Nonempty (ExtremalRay S)›
      have hxT : x ∈ T := (hx_inter (extremalRayCast hcone_T τ₀)).1
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_coe, mem_msg_iff]
        refine ⟨hxT, hx0, fun y hyT z hzT hyz ↦ ?_⟩
        by_contra hboth
        push Not at hboth
        obtain ⟨hy0, hz0⟩ := hboth
        have hyP : y ∈ P := by
          rcases hyT with rfl | hyP
          · exact (hy0 rfl).elim
          · exact hyP
        have hzP : z ∈ P := by
          rcases hzT with rfl | hzP
          · exact (hz0 rfl).elim
          · exact hzP
        obtain ⟨_, ⟨τ, rfl⟩, s, hsS, hys⟩ := hyP
        obtain ⟨_, ⟨τ₂, rfl⟩, s', hs'S, hzs⟩ := hzP
        have hszT : s + z ∈ T :=
          Or.inr ⟨m_ray τ₂, ⟨τ₂, rfl⟩, s + s', S.add_mem hsS hs'S, by rw [← hzs]; abel⟩
        have hsum : (s + z) + rayMultiplicity T (extremalRayCast hcone_T τ) = x := by
          rw [rayMultiplicity_idealSubmonoid_range hS m_ray hm hP hT hcone_T τ, ← hyz, ← hys]
          abel
        exact (hx_inter (extremalRayCast hcone_T τ)).2 ⟨s + z, hszT, hsum⟩
      · rintro ⟨τ', hτ'⟩
        have hsum : (0 : Fin p → ℕ) + rayMultiplicity T τ' = x := (zero_add _).trans hτ'
        exact (hx_inter τ').2 ⟨0, T.zero_mem, hsum⟩
  · rintro x (rfl | hxA)
    · rw [Set.mem_iInter]
      intro τ'
      exact zero_mem_aperySet T (rayMultiplicity_ne_zero hT τ')
    · exact msg_nonRay_subset_iInter_aperySet hT hxA

/-- Gap set decomposition for `T = (Set.range m_ray + S) ∪ {0}`:
`\mathcal{H}(T) = \mathcal{H}(S) \sqcup (\bigcap_\tau \mathrm{Ap}(S, m_\tau) \setminus \{0\})`. -/
theorem gapSet_idealSubmonoid_range {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hS_ne : S ≠ ⊥) (m_ray : ExtremalRay S → (Fin p → ℕ))
    (hm : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ S ∧ m_ray τ ≠ 0) :
    have hP : IsSemigroupIdeal S (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) :=
      idealAddSet_isSemigroupIdeal (Set.range_subset_iff.mpr fun τ ↦ (hm τ).1.2)
    gapSet (idealSubmonoid (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) hP) =
      gapSet S ∪ ((⋂ τ : ExtremalRay S, aperySet S (m_ray τ)) \ {0}) ∧
    Disjoint (gapSet S) ((⋂ τ : ExtremalRay S, aperySet S (m_ray τ)) \ {0}) := by
  intro hP
  have : Nonempty (ExtremalRay S) := nonempty_extremalRay_of_ne_bot hS hS_ne
  let P := idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))
  let T := idealSubmonoid P hP
  obtain ⟨_, hcone_P⟩ := (isAffineSemigroup_and_coneOfSet_eq_iff hS hP).mpr fun τ ↦
    ⟨m_ray τ, ⟨⟨m_ray τ, ⟨τ, rfl⟩, 0, S.zero_mem, add_zero _⟩,
      Set.mem_singleton_iff.not.mpr (hm τ).2⟩, (hm τ).1.1⟩
  have hcone_T : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) :=
    (coneOfSet_idealSubmonoid hP).trans hcone_P
  rw [iInter_aperySet_eq_sdiff_idealAddSet]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [gapSet_def, coe_idealSubmonoid, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_union, Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨hx_cone, hxT⟩
      push Not at hxT
      have hx_coneS : x ∈ coneOfSet (S : Set (Fin p → ℕ)) := hcone_T ▸ hx_cone
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨⟨hxS, hxT.2⟩, hxT.1⟩
      · exact Or.inl ⟨hx_coneS, hxS⟩
    · rintro (⟨hx_coneS, hxS⟩ | ⟨⟨hxS, hxP⟩, hx0⟩)
      · refine ⟨hcone_T.symm ▸ hx_coneS, ?_⟩
        rintro (rfl | hxP)
        · exact hxS S.zero_mem
        · exact hxS (hP.1 hxP)
      · have hx_coneS : x ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
          closure_le_coneOfSet _ (AddSubmonoid.subset_closure hxS)
        refine ⟨hcone_T.symm ▸ hx_coneS, ?_⟩
        rintro (rfl | hxP')
        · exact hx0 rfl
        · exact hxP hxP'
  · rw [Set.disjoint_left]
    intro x hx_gap hx_ap
    exact hx_gap.2 hx_ap.1.1

/-- For a non-trivial affine semigroup `S` and ray elements `m_ray τ ∈ (τ ∩ S) \ {0}`, `S` is a
`\mathcal{C}`-semigroup if and only if `T = (Set.range m_ray + S) ∪ {0}` is a
`\mathcal{C}`-semigroup. -/
theorem isCSemigroup_idealSubmonoid_range_iff {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hS_ne : S ≠ ⊥) (m_ray : ExtremalRay S → (Fin p → ℕ))
    (hm : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ S ∧ m_ray τ ≠ 0) :
    have hP : IsSemigroupIdeal S (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) :=
      idealAddSet_isSemigroupIdeal (Set.range_subset_iff.mpr fun τ ↦ (hm τ).1.2)
    IsCSemigroup S ↔
      IsCSemigroup (idealSubmonoid (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) hP) := by
  intro hP
  let P := idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))
  let T := idealSubmonoid P hP
  obtain ⟨hT, _⟩ := (isAffineSemigroup_and_coneOfSet_eq_iff hS hP).mpr fun τ ↦
    ⟨m_ray τ, ⟨⟨m_ray τ, ⟨τ, rfl⟩, 0, S.zero_mem, add_zero _⟩,
      Set.mem_singleton_iff.not.mpr (hm τ).2⟩, (hm τ).1.1⟩
  have hgap := (gapSet_idealSubmonoid_range hS hS_ne m_ray hm).1
  have hfin_ap : ((⋂ τ : ExtremalRay S, aperySet S (m_ray τ)) \ {0}).Finite :=
    (finite_iInter_aperySet hS hS_ne m_ray hm).sdiff
  constructor
  · intro hCS
    refine ⟨hT, ?_⟩
    change (gapSet T).Finite
    rw [hgap]
    exact hCS.2.union hfin_ap
  · intro hCT
    refine ⟨hS, ?_⟩
    change (gapSet S).Finite
    have hgapT : (gapSet T).Finite := hCT.2
    rw [hgap] at hgapT
    exact hgapT.subset Set.subset_union_left

/-- Carrier identity for `T = (Set.range m_ray + S) ∪ {0}`:
`T = (S \ ⋂_τ \mathrm{Ap}(S, m_\tau)) ∪ {0}`. -/
theorem coe_idealSubmonoid_range_eq_sdiff (S : AddSubmonoid (Fin p → ℕ))
    [Nonempty (ExtremalRay S)] (m_ray : ExtremalRay S → (Fin p → ℕ))
    (hm : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ S ∧ m_ray τ ≠ 0) :
    have hP : IsSemigroupIdeal S (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) :=
      idealAddSet_isSemigroupIdeal (Set.range_subset_iff.mpr fun τ ↦ (hm τ).1.2)
    (idealSubmonoid (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) hP :
      Set (Fin p → ℕ)) =
      insert 0 ((S : Set (Fin p → ℕ)) \ ⋂ τ : ExtremalRay S, aperySet S (m_ray τ)) := by
  intro hP
  rw [coe_idealSubmonoid, iInter_aperySet_eq_sdiff_idealAddSet]
  congr 1
  ext x
  simp only [Set.mem_sdiff, SetLike.mem_coe]
  constructor
  · intro hxP
    exact ⟨hP.1 hxP, fun h ↦ h.2 hxP⟩
  · rintro ⟨hxS, hnot⟩
    by_contra hxP
    exact hnot ⟨hxS, hxP⟩

/-- For each generator `n ∈ msg S`, the minimum positive integer `q` such that `q • n` belongs to
the submonoid generated by `Set.range m_ray`. -/
noncomputable def rayOrderBound (S : AddSubmonoid (Fin p → ℕ))
    (m_ray : ExtremalRay S → (Fin p → ℕ)) (n : Fin p → ℕ) : ℕ :=
  sInf {q : ℕ | 0 < q ∧ q • n ∈ AddSubmonoid.closure (Set.range m_ray)}

/-- Definitional unfolding of `rayOrderBound`. -/
lemma rayOrderBound_def (S : AddSubmonoid (Fin p → ℕ))
    (m_ray : ExtremalRay S → (Fin p → ℕ)) (n : Fin p → ℕ) :
    rayOrderBound S m_ray n =
      sInf {q : ℕ | 0 < q ∧ q • n ∈ AddSubmonoid.closure (Set.range m_ray)} :=
  rfl

/-- The finite box
`\Gamma = \{\sum_{n \in \mathrm{msg}(S)} \lambda_n n \mid \lambda_n \in [0, q_n - 1]\}`
used to generate `(M + S) \cup \{0\}`. -/
noncomputable def gammaBoxSet (S : AddSubmonoid (Fin p → ℕ)) [S.FG]
    (m_ray : ExtremalRay S → (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {γ | ∃ c : msg S → ℕ, (∀ n : msg S, c n < rayOrderBound S m_ray n.1) ∧
    ∑ n : msg S, c n • n.1 = γ}

/-- Definitional unfolding of `gammaBoxSet`. -/
lemma gammaBoxSet_def (S : AddSubmonoid (Fin p → ℕ)) [S.FG]
    (m_ray : ExtremalRay S → (Fin p → ℕ)) :
    gammaBoxSet S m_ray =
      {γ | ∃ c : msg S → ℕ, (∀ n : msg S, c n < rayOrderBound S m_ray n.1) ∧
        ∑ n : msg S, c n • n.1 = γ} :=
  rfl

/-- Membership in `gammaBoxSet S m_ray`. -/
@[simp, grind =]
lemma mem_gammaBoxSet_iff {S : AddSubmonoid (Fin p → ℕ)} [S.FG]
    {m_ray : ExtremalRay S → (Fin p → ℕ)} {γ : Fin p → ℕ} :
    γ ∈ gammaBoxSet S m_ray ↔
      ∃ c : msg S → ℕ, (∀ n : msg S, c n < rayOrderBound S m_ray n.1) ∧
        ∑ n : msg S, c n • n.1 = γ :=
  Iff.rfl

private lemma rayOrderBound_spec {S : AddSubmonoid (Fin p → ℕ)} (hS : IsAffineSemigroup S)
    (m_ray : ExtremalRay S → (Fin p → ℕ))
    (hm : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ S ∧ m_ray τ ≠ 0)
    (n : Fin p → ℕ) (hn : n ∈ S) :
    0 < rayOrderBound S m_ray n ∧
      rayOrderBound S m_ray n • n ∈ AddSubmonoid.closure (Set.range m_ray) := by
  have hcone_ray : coneOfSet (S : Set (Fin p → ℕ)) ≤ coneOfSet (Set.range m_ray) := by
    rw [coneOfSet_eq_coneOfSet_extremalRays hS]
    have hsub : (⋃ τ : ExtremalRay S, extremalRaySet τ) ⊆
        (coneOfSet (Set.range m_ray) : Set (Fin p → ℕ)) := by
      rintro _ ⟨_, ⟨τ, rfl⟩, hxτ⟩
      obtain ⟨e, heτ, _, he_span⟩ := exists_primitive_generator_extremalRay hS τ
      obtain ⟨k, hk_eq⟩ := he_span (m_ray τ) (hm τ).1.1
      have hkpos : 0 < k := by
        by_contra h0
        rw [Nat.not_lt, Nat.le_zero] at h0
        subst h0
        exact (hm τ).2 (by simpa using hk_eq)
      have he_cone : e ∈ coneOfSet (Set.range m_ray) :=
        (nsmul_mem_coneOfSet_iff (Set.range m_ray) hkpos e).mp
          (hk_eq ▸ subset_coneOfSet _ ⟨τ, rfl⟩)
      obtain ⟨m, rfl⟩ := he_span _ hxτ
      exact (coneOfSet (Set.range m_ray)).nsmul_mem he_cone m
    have hmono := coneOfSet_mono hsub
    rwa [coneOfSet_coneOfSet] at hmono
  have hn_cone : n ∈ coneOfSet (Set.range m_ray) :=
    hcone_ray (closure_le_coneOfSet _ (AddSubmonoid.subset_closure hn))
  have hne : {q : ℕ | 0 < q ∧ q • n ∈ AddSubmonoid.closure (Set.range m_ray)}.Nonempty :=
    (mem_coneOfSet_iff_exists_nsmul_mem_closure (Set.range m_ray) n).mp hn_cone
  exact Nat.sInf_mem hne

/-- The set `\bigcup_\tau \{m_\tau + \gamma \mid \gamma \in \Gamma\}` generates the ideal
submonoid `T = (Set.range m_ray + S) \cup \{0\}`. -/
theorem closure_iUnion_add_gammaBoxSet_eq {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (m_ray : ExtremalRay S → (Fin p → ℕ))
    (hm : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ S ∧ m_ray τ ≠ 0) :
    have : S.FG := hS
    have hP : IsSemigroupIdeal S (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) :=
      idealAddSet_isSemigroupIdeal (Set.range_subset_iff.mpr fun τ ↦ (hm τ).1.2)
    AddSubmonoid.closure
        (⋃ τ : ExtremalRay S, {m_ray τ + γ | γ ∈ gammaBoxSet S m_ray}) =
      idealSubmonoid (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) hP := by
  intro _ hP
  let G := ⋃ τ : ExtremalRay S, {m_ray τ + γ | γ ∈ gammaBoxSet S m_ray}
  refine le_antisymm ?_ ?_
  · rw [AddSubmonoid.closure_le]
    rintro _ ⟨_, ⟨τ, rfl⟩, γ, ⟨c, _, rfl⟩, rfl⟩
    have hγS : (∑ n : msg S, c n • n.1) ∈ S :=
      AddSubmonoid.sum_mem _ fun n _ ↦ S.nsmul_mem (msg_subset S n.2) _
    exact Or.inr ⟨m_ray τ, ⟨τ, rfl⟩, ∑ n : msg S, c n • n.1, hγS, rfl⟩
  · have hzero_box : (0 : Fin p → ℕ) ∈ gammaBoxSet S m_ray := by
      refine ⟨0, fun n ↦ (rayOrderBound_spec hS m_ray hm n.1 (msg_subset S n.2)).1, by simp⟩
    have hray_sub : Set.range m_ray ⊆ G := by
      rintro _ ⟨τ, rfl⟩
      exact Set.mem_iUnion.mpr ⟨τ, 0, hzero_box, add_zero _⟩
    have hray_cl : AddSubmonoid.closure (Set.range m_ray) ≤ AddSubmonoid.closure G :=
      AddSubmonoid.closure_mono hray_sub
    rintro x (rfl | hxP)
    · exact (AddSubmonoid.closure G).zero_mem
    · obtain ⟨_, ⟨τ₀, rfl⟩, s, hsS, rfl⟩ := hxP
      rw [← closure_msg_eq S] at hsS
      obtain ⟨c, hcs⟩ := exists_finset_coeff_of_mem_closure_med hsS
      let q : msg S → ℕ := fun n ↦ rayOrderBound S m_ray n.1
      have hq_spec : ∀ n : msg S, 0 < q n ∧ q n • n.1 ∈ AddSubmonoid.closure (Set.range m_ray) :=
        fun n ↦ rayOrderBound_spec hS m_ray hm n.1 (msg_subset S n.2)
      let w : Fin p → ℕ := ∑ n : msg S, (c n / q n) • (q n • n.1)
      let γ : Fin p → ℕ := ∑ n : msg S, (c n % q n) • n.1
      have hs_split : w + γ = s := by
        rw [← hcs]
        dsimp only [w, γ]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← mul_nsmul', ← add_nsmul, mul_comm (c n / q n) (q n), Nat.div_add_mod]
      have hγ_box : γ ∈ gammaBoxSet S m_ray :=
        ⟨fun n ↦ c n % q n, fun n ↦ Nat.mod_lt (c n) (hq_spec n).1, rfl⟩
      have hw_cl : w ∈ AddSubmonoid.closure G :=
        hray_cl (AddSubmonoid.sum_mem _ fun n _ ↦
          (AddSubmonoid.closure _).nsmul_mem (hq_spec n).2 _)
      have hmγ_cl : m_ray τ₀ + γ ∈ AddSubmonoid.closure G :=
        AddSubmonoid.subset_closure (Set.mem_iUnion.mpr ⟨τ₀, γ, hγ_box, rfl⟩)
      have hx_eq : (m_ray τ₀ + γ) + w = m_ray τ₀ + s := by
        rw [← hs_split]
        abel
      rw [← hx_eq]
      exact (AddSubmonoid.closure G).add_mem hmγ_cl hw_cl

/-- An affine semigroup `S` with minimal generating set `E ⊔ A`
(`E = Set.range (rayMultiplicity S)`) is a MED-semigroup if and only if
`(E + S) \cup \{0\} = S \setminus A`. -/
theorem isMEDSemigroup_iff_rayIdeal_eq_sdiff {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hS_ne : S ≠ ⊥) :
    have : S.FG := hS
    have hP : IsSemigroupIdeal S
        (idealAddSet (Set.range (rayMultiplicity S)) (S : Set (Fin p → ℕ))) :=
      idealAddSet_isSemigroupIdeal (Set.range_subset_iff.mpr (rayMultiplicity_mem hS))
    IsMEDSemigroup S ↔
      (idealSubmonoid (idealAddSet (Set.range (rayMultiplicity S)) (S : Set (Fin p → ℕ))) hP :
        Set (Fin p → ℕ)) =
      (S : Set (Fin p → ℕ)) \ ((msg S : Set (Fin p → ℕ)) \ Set.range (rayMultiplicity S)) := by
  intro _ hP
  have : Nonempty (ExtremalRay S) := nonempty_extremalRay_of_ne_bot hS hS_ne
  have hm : ∀ τ : ExtremalRay S,
      rayMultiplicity S τ ∈ extremalRaySet τ ∩ S ∧ rayMultiplicity S τ ≠ 0 :=
    fun τ ↦ ⟨⟨rayMultiplicity_mem_extremalRaySet hS τ, rayMultiplicity_mem hS τ⟩,
      rayMultiplicity_ne_zero hS τ⟩
  rw [coe_idealSubmonoid_range_eq_sdiff S (rayMultiplicity S) hm, isMEDSemigroup_iff_of_fg]
  constructor
  · intro hmed
    rw [hmed]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_sdiff, SetLike.mem_coe]
    constructor
    · rintro (rfl | ⟨hxS, hnot⟩)
      · exact ⟨S.zero_mem, fun h ↦ zero_notMem_msg S h.1⟩
      · refine ⟨hxS, fun hxA ↦ hnot (Or.inr hxA)⟩
    · rintro ⟨hxS, hx_notA⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨hxS, fun h ↦ h.elim hx0 hx_notA⟩
  · intro heq
    ext x
    have hx_iff : x ∈ insert (0 : Fin p → ℕ)
          ((S : Set (Fin p → ℕ)) \ ⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) ↔
        x ∈ (S : Set (Fin p → ℕ)) \ ((msg S : Set (Fin p → ℕ)) \ Set.range (rayMultiplicity S)) :=
      Set.ext_iff.mp heq x
    simp only [Set.mem_insert_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_iInter] at hx_iff ⊢
    by_cases hx0 : x = 0
    · subst hx0
      simp [zero_mem_aperySet S (rayMultiplicity_ne_zero hS _)]
    · by_cases hxS : x ∈ S
      · constructor
        · intro hall
          right
          by_contra hxA
          have hlhs : x = 0 ∨
              x ∈ S ∧ ¬ ∀ τ : ExtremalRay S, x ∈ aperySet S (rayMultiplicity S τ) :=
            hx_iff.mpr ⟨hxS, hxA⟩
          rcases hlhs with h0 | ⟨_, hnot⟩
          · exact hx0 h0
          · exact hnot hall
        · rintro (h0 | hxA)
          · exact (hx0 h0).elim
          · by_contra hnot
            have hrhs : x ∈ S ∧ ¬ (x ∈ msg S ∧ x ∉ Set.range (rayMultiplicity S)) :=
              hx_iff.mp (Or.inr ⟨hxS, hnot⟩)
            exact hrhs.2 hxA
      · obtain ⟨τ₀⟩ := ‹Nonempty (ExtremalRay S)›
        constructor
        · intro hall
          exact (hxS (hall τ₀).1).elim
        · rintro (h0 | hxA)
          · exact (hx0 h0).elim
          · exact (hxS (msg_subset S hxA.1)).elim

end RayIdeals

/-! ### Ideal Decomposition and Second Family of MED-Semigroups -/

section IdealDecomposition

variable {p : ℕ}

/-- The base remainder set
`S_0 = \bigcap_{\tau} \{s \in S \mid s - \mathrm{mult}_\tau(S) \notin \mathcal{C}_S\}`
in the ideal decomposition of `S`. -/
noncomputable def decompBaseSet (S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  ⋂ τ : ExtremalRay S,
    {s ∈ (S : Set (Fin p → ℕ)) |
      ¬ ∃ c ∈ coneOfSet (S : Set (Fin p → ℕ)), c + rayMultiplicity S τ = s}

/-- Definitional unfolding of `decompBaseSet`. -/
lemma decompBaseSet_def (S : AddSubmonoid (Fin p → ℕ)) :
    decompBaseSet S =
      ⋂ τ : ExtremalRay S,
        {s ∈ (S : Set (Fin p → ℕ)) |
          ¬ ∃ c ∈ coneOfSet (S : Set (Fin p → ℕ)), c + rayMultiplicity S τ = s} :=
  rfl

/-- The ray-shift set `S_\tau = \{x \in \mathcal{C}_S \mid x + \mathrm{mult}_\tau(S) \in S\}`
associated to an extremal ray `τ` of `\mathcal{C}_S`. -/
noncomputable def decompRaySet (S : AddSubmonoid (Fin p → ℕ)) (τ : ExtremalRay S) :
    Set (Fin p → ℕ) :=
  {x ∈ (coneOfSet (S : Set (Fin p → ℕ)) : Set (Fin p → ℕ)) | x + rayMultiplicity S τ ∈ S}

/-- Definitional unfolding of `decompRaySet`. -/
lemma decompRaySet_def (S : AddSubmonoid (Fin p → ℕ)) (τ : ExtremalRay S) :
    decompRaySet S τ =
      {x ∈ (coneOfSet (S : Set (Fin p → ℕ)) : Set (Fin p → ℕ)) | x + rayMultiplicity S τ ∈ S} :=
  rfl

/-- Membership in `decompRaySet S τ`. -/
@[simp, grind =]
lemma mem_decompRaySet_iff {S : AddSubmonoid (Fin p → ℕ)} {τ : ExtremalRay S} {x : Fin p → ℕ} :
    x ∈ decompRaySet S τ ↔
      x ∈ coneOfSet (S : Set (Fin p → ℕ)) ∧ x + rayMultiplicity S τ ∈ S :=
  Iff.rfl

/-- `decompBaseSet S` is contained in `⋂ τ, aperySet S (rayMultiplicity S τ)` and is therefore
finite for any non-trivial affine semigroup `S`. -/
theorem finite_decompBaseSet {S : AddSubmonoid (Fin p → ℕ)} (hS : IsAffineSemigroup S)
    (hS_ne : S ≠ ⊥) : (decompBaseSet S).Finite := by
  refine (finite_iInter_aperySet hS hS_ne (rayMultiplicity S) fun τ ↦
    ⟨⟨rayMultiplicity_mem_extremalRaySet hS τ, rayMultiplicity_mem hS τ⟩,
      rayMultiplicity_ne_zero hS τ⟩).subset ?_
  intro s hs
  rw [decompBaseSet_def, Set.mem_iInter] at hs
  rw [Set.mem_iInter]
  intro τ
  obtain ⟨hsS, hnot⟩ := hs τ
  exact ⟨hsS, fun ⟨u, huS, hsum⟩ ↦
    hnot ⟨u, closure_le_coneOfSet _ (AddSubmonoid.subset_closure huS), hsum⟩⟩

/-- Each shifted set `\mathrm{mult}_\tau(S) + S_\tau` is an ideal of `S`, and their union over
all extremal rays `τ` is an ideal of `S`. -/
theorem isSemigroupIdeal_iUnion_decompRaySet (S : AddSubmonoid (Fin p → ℕ)) :
    IsSemigroupIdeal S
      (⋃ τ : ExtremalRay S, {rayMultiplicity S τ + x | x ∈ decompRaySet S τ}) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨τ, rfl⟩, x, ⟨_, hxS⟩, rfl⟩
    rwa [add_comm]
  · rintro _ ⟨_, ⟨τ, rfl⟩, x, ⟨hx_cone, hxS⟩, rfl⟩ s hsS
    refine Set.mem_iUnion.mpr ⟨τ, x + s, ⟨?_, ?_⟩, (add_assoc _ _ _).symm⟩
    · exact (coneOfSet (S : Set (Fin p → ℕ))).add_mem hx_cone
        (closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS))
    · rw [add_right_comm]
      exact S.add_mem hxS hsS

/-- Ideal decomposition of a non-trivial affine semigroup `S`:
`S = S_0 \cup \bigcup_\tau (\mathrm{mult}_\tau(S) + S_\tau)`. -/
theorem eq_decompBaseSet_union_iUnion {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hS_ne : S ≠ ⊥) :
    (S : Set (Fin p → ℕ)) =
      decompBaseSet S ∪
        ⋃ τ : ExtremalRay S, {rayMultiplicity S τ + x | x ∈ decompRaySet S τ} := by
  have : Nonempty (ExtremalRay S) := nonempty_extremalRay_of_ne_bot hS hS_ne
  ext s
  simp only [decompBaseSet_def, decompRaySet_def, Set.mem_union, Set.mem_iInter,
    Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · intro hsS
    by_cases hex : ∃ τ : ExtremalRay S, ∃ c ∈ coneOfSet (S : Set (Fin p → ℕ)),
        c + rayMultiplicity S τ = s
    · right
      obtain ⟨τ, c, hc_cone, hcs⟩ := hex
      refine ⟨τ, c, ⟨hc_cone, hcs.symm ▸ hsS⟩, ?_⟩
      rw [add_comm, hcs]
    · left
      push Not at hex
      intro τ
      exact ⟨hsS, fun ⟨c, hc_cone, hcs⟩ ↦ hex τ c hc_cone hcs⟩
  · rintro (h0 | ⟨τ, x, ⟨_, hxS⟩, rfl⟩)
    · obtain ⟨τ₀⟩ := ‹Nonempty (ExtremalRay S)›
      exact (h0 τ₀).1
    · rwa [add_comm]

/-- Every non-trivial affine semigroup `S` has the form `S_0 \cup (X + S)` for an `S`-incomparable
subset `X ⊆ S`. -/
theorem exists_isIncomparable_eq_decompBaseSet_union {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hS_ne : S ≠ ⊥) :
    ∃ X : Set (Fin p → ℕ), IsIncomparable (S : Set (Fin p → ℕ)) X ∧
      (S : Set (Fin p → ℕ)) = decompBaseSet S ∪ idealAddSet X (S : Set (Fin p → ℕ)) := by
  let P := ⋃ τ : ExtremalRay S, {rayMultiplicity S τ + x | x ∈ decompRaySet S τ}
  have hP : IsSemigroupIdeal S P := isSemigroupIdeal_iUnion_decompRaySet S
  refine ⟨imsg S P, minimalsLe_isIncomparable hP.1, ?_⟩
  rw [imsg_eq_minimalsLe, idealAddSet_minimalsLe_eq hS hP]
  exact eq_decompBaseSet_union_iUnion hS hS_ne

/-- If `S` is an affine semigroup and there exists an extremal ray `τ₀` such that every non-ray
minimal generator `x ∈ msg(S) \ Set.range (rayMultiplicity S)` satisfies
`x - rayMultiplicity S τ₀ ∈ \mathcal{C}_S` and `S_{τ₀} = decompRaySet S τ₀` is a submonoid,
then `S` is a MED-semigroup. -/
theorem isMEDSemigroup_of_raySub_mem_cone_and_submonoid {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (τ₀ : ExtremalRay S) :
    have : S.FG := hS
    (∀ x ∈ (msg S : Set (Fin p → ℕ)) \ Set.range (rayMultiplicity S),
      x ∈ {rayMultiplicity S τ₀ + c | c ∈ coneOfSet (S : Set (Fin p → ℕ))}) →
    (∃ H : AddSubmonoid (Fin p → ℕ), (H : Set (Fin p → ℕ)) = decompRaySet S τ₀) →
    IsMEDSemigroup S := by
  intro _ hcone_sub hH
  have hS_ne : S ≠ ⊥ := by
    intro hbot
    have hmem : rayMultiplicity S τ₀ ∈ (⊥ : AddSubmonoid (Fin p → ℕ)) :=
      hbot ▸ rayMultiplicity_mem hS τ₀
    exact rayMultiplicity_ne_zero hS τ₀ (AddSubmonoid.mem_bot.mp hmem)
  have hiff : IsMEDSemigroup S ↔ _ := isMEDSemigroup_iff_nonRay_add_sub_mem hS hS_ne
  rw [hiff]
  obtain ⟨H, hH_eq⟩ := hH
  intro x hx y hy
  obtain ⟨cx, hcx_cone, hcx_eq⟩ := hcone_sub x hx
  obtain ⟨cy, hcy_cone, hcy_eq⟩ := hcone_sub y hy
  have hcx_ray : cx ∈ decompRaySet S τ₀ :=
    ⟨hcx_cone, by rw [add_comm, hcx_eq]; exact msg_subset S hx.1⟩
  have hcy_ray : cy ∈ decompRaySet S τ₀ :=
    ⟨hcy_cone, by rw [add_comm, hcy_eq]; exact msg_subset S hy.1⟩
  have hcxH : cx ∈ H := by
    rw [← SetLike.mem_coe, hH_eq]
    exact hcx_ray
  have hcyH : cy ∈ H := by
    rw [← SetLike.mem_coe, hH_eq]
    exact hcy_ray
  have hcxy_ray : cx + cy ∈ decompRaySet S τ₀ := by
    rw [← hH_eq, SetLike.mem_coe]
    exact H.add_mem hcxH hcyH
  refine ⟨τ₀, (cx + cy) + rayMultiplicity S τ₀, hcxy_ray.2, ?_⟩
  rw [← hcx_eq, ← hcy_eq]
  abel

end IdealDecomposition

end Papers.arxiv_2405_14648
