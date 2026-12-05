module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Kontinen, Max Sandström, Jonni
   Virtema, "A Remark on the Expressivity of Asynchronous TeamLTL and HyperLTL",
   arXiv:2406.04833, https://arxiv.org/abs/2406.04833. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04833.Defs
import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Flatness, Downward Closure, and Normal Forms for Asynchronous `TeamLTL`

This module proves Proposition 1 (`main.tex:980-985`) together with both normal-form theorems
from Kontinen, Sandström, and Virtema (`[KontinenSV23]`, cited in `main.tex:992-1012`)
unconditionally under standard Lean axioms:

- **Proposition 1**: `TeamLTL` has both flatness and downward closure, whereas `TeamLTL(⋎)`
  has downward closure and fails flatness (whenever `AP` is nonempty).
- **Boolean-disjunctive normal form (`⋎`-DNF)**: every `TeamLTL(⋎)` formula is equivalent to
  a finite nonempty Boolean disjunction `⋎_{i ∈ I} α_i` of `LTL` formulae (`main.tex:992-998`).
- **Quasi-flat normal form**: every `left-dc-TeamLTL(~)` formula is equivalent to a finite
  nonempty Boolean disjunction `⋎_{i ∈ I} (α_i ∧ ⋀_{j ∈ J_i} ∃ β_{i,j})` where `α_i, β_{i,j}`
  are `LTL` formulae (`main.tex:1000-1011`).

## Main results

- `TeamLTLFormula.sat_iff_forall_ltlSat`: flatness of `TeamLTL` in terms of `ltlSat`.
- `TeamLTLFormula.proposition_one_flatness_downwardClosure`: Proposition 1 (`main.tex:980-985`).
- `TeamLTLFormula.exists_boolOrDNF_of_isTeamLTLBoolOr`: `⋎`-DNF for `TeamLTL(⋎)`.
- `TeamLTLFormula.exists_quasiFlatNF_of_isLeftDC`: quasi-flat normal form for
  `left-dc-TeamLTL(~)`.
-/

public section

namespace Papers.arxiv_2406_04833

universe u

variable {AP : Type u}

/-! ## Maximal Strictly-Preceding Time-Evaluation Functions -/

/-- The canonical maximal time-evaluation function strictly preceding `f` on
`T' = untilLeftTeam T f`: maps `t` to `{ s | s < m }` when `f(t)` has greatest element `m`,
and to `Set.univ` when `f(t)` is unbounded above. -/
noncomputable def maximalBefore (T : Team AP) (f : T → NonemptyNatSet) :
    untilLeftTeam T f → NonemptyNatSet := fun t ↦ by
  classical
  have htT : t.val ∈ T := untilLeftTeam_subset T f t.property
  exact
    if h : ∃ m : ℕ, IsGreatest (f ⟨t.val, htT⟩).val m then
      ⟨{ s : ℕ | s < h.choose }, ⟨0, by
        have hnot0 : ¬ IsGreatest (f ⟨t.val, htT⟩).val 0 :=
          (mem_untilLeftTeam_iff.mp t.property).2
        have hpos : h.choose ≠ 0 := fun h0 ↦ hnot0 (h0 ▸ h.choose_spec)
        exact Nat.pos_of_ne_zero hpos⟩⟩
    else
      ⟨Set.univ, ⟨0, trivial⟩⟩

/-- `maximalBefore T f` satisfies `StrictBefore _ (maximalBefore T f) f`. -/
theorem strictBefore_maximalBefore (T : Team AP) (f : T → NonemptyNatSet) :
    StrictBefore (untilLeftTeam_subset T f) (maximalBefore T f) f := by
  rw [strictBefore_iff]
  intro t
  classical
  have htT : t.val ∈ T := untilLeftTeam_subset T f t.property
  have hzero : 0 ∈ (maximalBefore T f t).val := by
    simp only [maximalBefore]
    split_ifs with h
    · have hnot0 : ¬ IsGreatest (f ⟨t.val, htT⟩).val 0 :=
        (mem_untilLeftTeam_iff.mp t.property).2
      have hpos : h.choose ≠ 0 := fun h0 ↦ hnot0 (h0 ▸ h.choose_spec)
      exact Nat.pos_of_ne_zero hpos
    · trivial
  have hinf0 : sInf (maximalBefore T f t).val = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le hzero)
  refine ⟨by rw [hinf0]; exact Nat.zero_le _, ?_⟩
  intro m hm
  have hex : ∃ m' : ℕ, IsGreatest (f ⟨t.val, htT⟩).val m' := ⟨m, hm⟩
  have hmeq : hex.choose = m := hex.choose_spec.unique hm
  rw [exists_isGreatest_lt_iff (maximalBefore T f t).property m]
  intro x hx
  simp only [maximalBefore, hex, ↓reduceDIte] at hx
  exact hmeq ▸ hx

/-- Every time-evaluation function `g'` with `g' < f` is pointwise contained in
`maximalBefore T f`. -/
theorem subset_maximalBefore_of_strictBefore {T : Team AP} {f : T → NonemptyNatSet}
    {g' : untilLeftTeam T f → NonemptyNatSet}
    (hg' : StrictBefore (untilLeftTeam_subset T f) g' f) (t : untilLeftTeam T f) :
    (g' t).val ⊆ (maximalBefore T f t).val := by
  classical
  intro x hx
  simp only [maximalBefore]
  split_ifs with h
  · obtain ⟨m', hm', hlt⟩ := ((strictBefore_iff _ _ _).mp hg' t).2 h.choose h.choose_spec
    exact lt_of_le_of_lt (hm'.2 hx) hlt
  · trivial

/-- Membership characterization for `teamShift (untilLeftTeam T f) (maximalBefore T f)`. -/
theorem mem_teamShift_maximalBefore_iff {T : Team AP} {f : T → NonemptyNatSet} {u : Trace AP} :
    u ∈ teamShift (untilLeftTeam T f) (maximalBefore T f) ↔
      ∃ (t : T) (s : ℕ) (r : ℕ), s ∈ (f t).val ∧ r < s ∧ u = t.val.drop r := by
  classical
  rw [mem_teamShift_iff]
  constructor
  · rintro ⟨t, r, hr, rfl⟩
    have htT : t.val ∈ T := untilLeftTeam_subset T f t.property
    simp only [maximalBefore] at hr
    split_ifs at hr with h
    · exact ⟨⟨t.val, htT⟩, h.choose, r, h.choose_spec.1, hr, rfl⟩
    · have hunb : ∃ s ∈ (f ⟨t.val, htT⟩).val, r < s := by
        by_contra hall
        push Not at hall
        have hlt : ∀ s ∈ (f ⟨t.val, htT⟩).val, s < r + 1 :=
          fun s hs ↦ Nat.lt_succ_of_le (hall s hs)
        obtain ⟨m', hm', _⟩ :=
          (exists_isGreatest_lt_iff (f ⟨t.val, htT⟩).property (r + 1)).mpr hlt
        exact h ⟨m', hm'⟩
      obtain ⟨s, hs, hrs⟩ := hunb
      exact ⟨⟨t.val, htT⟩, s, r, hs, hrs, rfl⟩
  · rintro ⟨t, s, r, hs, hrs, rfl⟩
    have hmem : t.val ∈ untilLeftTeam T f := by
      rw [mem_untilLeftTeam_iff]
      refine ⟨t.property, ?_⟩
      rw [not_isGreatest_zero_iff (f t).property]
      exact ⟨s, hs, Nat.lt_of_le_of_lt (Nat.zero_le r) hrs⟩
    refine ⟨⟨t.val, hmem⟩, r, ?_, rfl⟩
    simp only [maximalBefore]
    split_ifs with h
    · exact lt_of_lt_of_le hrs (h.choose_spec.2 hs)
    · trivial

/-- For any downward-closed formula `φ`, the `untilOp` universal condition over all `f' < f`
is equivalent to either `T' = ∅` or satisfaction at the single maximal function
`maximalBefore T f`. -/
theorem untilLeft_iff_maximalBefore {T : Team AP} {f : T → NonemptyNatSet}
    {φ : TeamLTLFormula AP} (hdc : φ.IsDownwardClosed) :
    (untilLeftTeam T f = ∅ ∨
        ∀ f' : untilLeftTeam T f → NonemptyNatSet,
          StrictBefore (untilLeftTeam_subset T f) f' f →
            φ.sat (teamShift (untilLeftTeam T f) f')) ↔
      untilLeftTeam T f = ∅ ∨
        φ.sat (teamShift (untilLeftTeam T f) (maximalBefore T f)) := by
  constructor
  · rintro (hemp | hall)
    · exact Or.inl hemp
    · exact Or.inr (hall (maximalBefore T f) (strictBefore_maximalBefore T f))
  · rintro (hemp | hmax)
    · exact Or.inl hemp
    · right
      intro f' hf'
      exact (TeamLTLFormula.isDownwardClosed_iff φ).mp hdc
        (teamShift_mono Set.Subset.rfl (subset_maximalBefore_of_strictBefore hf')) hmax

/-! ## Proposition 1: Flatness and Downward Closure -/

namespace TeamLTLFormula

/-- Downward closure of `TeamLTL(⋎)` (second part of Proposition 1, `main.tex:980-985`). -/
theorem isDownwardClosed_of_isTeamLTLBoolOr {φ : TeamLTLFormula AP} (h : φ.IsTeamLTLBoolOr) :
    φ.IsDownwardClosed := by
  rw [isDownwardClosed_iff]
  induction φ with
  | atom p =>
      intro S T hST hT
      rw [sat_atom_iff] at hT ⊢
      exact fun t ht ↦ hT t (hST ht)
  | negAtom p =>
      intro S T hST hT
      rw [sat_negAtom_iff] at hT ⊢
      exact fun t ht ↦ hT t (hST ht)
  | and φ ψ ihφ ihψ =>
      rw [isTeamLTLBoolOr_and_iff] at h
      intro S T hST hT
      rw [sat_and_iff] at hT ⊢
      exact ⟨ihφ h.1 hST hT.1, ihψ h.2 hST hT.2⟩
  | or φ ψ ihφ ihψ =>
      rw [isTeamLTLBoolOr_or_iff] at h
      intro S T hST hT
      rw [sat_or_iff] at hT ⊢
      obtain ⟨T₁, T₂, hEq, h₁, h₂⟩ := hT
      refine ⟨S ∩ T₁, S ∩ T₂, ?_, ihφ h.1 Set.inter_subset_right h₁,
        ihψ h.2 Set.inter_subset_right h₂⟩
      rw [← Set.inter_union_distrib_left, hEq, Set.inter_eq_left.mpr hST]
  | next φ ih =>
      rw [isTeamLTLBoolOr_next_iff] at h
      intro S T hST hT
      rw [sat_next_iff] at hT ⊢
      exact ih h (Set.image_mono hST) hT
  | globally φ ih =>
      rw [isTeamLTLBoolOr_globally_iff] at h
      intro S T hST hT
      rw [sat_globally_iff] at hT ⊢
      intro fS
      classical
      let fT : T → NonemptyNatSet := fun t ↦
        if ht : t.val ∈ S then fS ⟨t.val, ht⟩ else ⟨{0}, ⟨0, Set.mem_singleton 0⟩⟩
      have hsub : teamShift S fS ⊆ teamShift T fT := by
        apply teamShift_mono hST
        intro t
        simp only [fT, t.property, ↓reduceDIte, Set.Subset.rfl]
      exact ih h hsub (hT fT)
  | untilOp φ ψ ihφ ihψ =>
      rw [isTeamLTLBoolOr_untilOp_iff] at h
      intro S T hST hT
      rw [sat_untilOp_iff] at hT ⊢
      obtain ⟨fT, hψ, hφ⟩ := hT
      let fS : S → NonemptyNatSet := fun t ↦ fT ⟨t.val, hST t.property⟩
      have hsub : teamShift S fS ⊆ teamShift T fT :=
        teamShift_mono hST (fun _ ↦ Set.Subset.rfl)
      refine ⟨fS, ihψ h.2 hsub hψ, ?_⟩
      by_cases hS' : untilLeftTeam S fS = ∅
      · exact Or.inl hS'
      · right
        have hS'sub : untilLeftTeam S fS ⊆ untilLeftTeam T fT := by
          intro t ht
          rw [mem_untilLeftTeam_iff] at ht ⊢
          exact ⟨hST ht.1, ht.2⟩
        have hT'ne : untilLeftTeam T fT ≠ ∅ := by
          intro hT'
          apply hS'
          exact Set.subset_empty_iff.mp (hT' ▸ hS'sub)
        have hφall : ∀ f' : untilLeftTeam T fT → NonemptyNatSet,
            StrictBefore (untilLeftTeam_subset T fT) f' fT →
              φ.sat (teamShift (untilLeftTeam T fT) f') :=
          hφ.resolve_left hT'ne
        intro f'S hf'S
        classical
        let f'T : untilLeftTeam T fT → NonemptyNatSet := fun t ↦
          if ht : t.val ∈ untilLeftTeam S fS then f'S ⟨t.val, ht⟩
          else ⟨{0}, ⟨0, Set.mem_singleton 0⟩⟩
        have hf'T : StrictBefore (untilLeftTeam_subset T fT) f'T fT := by
          rw [strictBefore_iff]
          intro t
          by_cases ht : t.val ∈ untilLeftTeam S fS
          · simpa only [f'T, ht, ↓reduceDIte] using (strictBefore_iff _ _ _).mp hf'S ⟨t.val, ht⟩
          · simp only [f'T, ht, ↓reduceDIte]
            refine ⟨by simp, fun m hm ↦ ⟨0, ⟨Set.mem_singleton 0, fun y hy ↦ by
              rw [Set.mem_singleton_iff.mp hy]⟩, ?_⟩⟩
            have hnot0 : ¬ IsGreatest (fT ⟨t.val, untilLeftTeam_subset T fT t.property⟩).val 0 :=
              (mem_untilLeftTeam_iff.mp t.property).2
            exact Nat.pos_of_ne_zero (fun hm0 ↦ hnot0 (hm0 ▸ hm))
        have hshiftSub :
            teamShift (untilLeftTeam S fS) f'S ⊆ teamShift (untilLeftTeam T fT) f'T := by
          apply teamShift_mono hS'sub
          intro t
          simp only [f'T, t.property, ↓reduceDIte, Set.Subset.rfl]
        exact ihφ h.1 hshiftSub (hφall f'T hf'T)
  | boolOr φ ψ ihφ ihψ =>
      rw [isTeamLTLBoolOr_boolOr_iff] at h
      intro S T hST hT
      rw [sat_boolOr_iff] at hT ⊢
      rcases hT with h₁ | h₂
      · exact Or.inl (ihφ h.1 hST h₁)
      · exact Or.inr (ihψ h.2 hST h₂)
  | boolNeg φ => exact False.elim (not_isTeamLTLBoolOr_boolNeg φ h)

/-- Downward closure of `TeamLTL`. -/
theorem isDownwardClosed_of_isLTL {φ : TeamLTLFormula AP} (h : φ.IsLTL) :
    φ.IsDownwardClosed :=
  isDownwardClosed_of_isTeamLTLBoolOr h.isTeamLTLBoolOr

/-- Helper: under the lax `untilOp` semantics with an `LTL` left-hand formula `γ`, the
strict-before condition on `f : T → NonemptyNatSet` holds iff `γ` holds at every `r < s`
for every `t ∈ T` and `s ∈ f(t)`. -/
theorem untilLeft_ltl_iff {T : Team AP} {f : T → NonemptyNatSet} {γ : TeamLTLFormula AP}
    (hγ : γ.IsLTL) (hflat : ∀ S, γ.sat S ↔ ∀ u ∈ S, γ.ltlSat u) :
    (untilLeftTeam T f = ∅ ∨
        ∀ f' : untilLeftTeam T f → NonemptyNatSet,
          StrictBefore (untilLeftTeam_subset T f) f' f →
            γ.sat (teamShift (untilLeftTeam T f) f')) ↔
      ∀ (t : T) (s : ℕ), s ∈ (f t).val → ∀ r < s, γ.ltlSat (t.val.drop r) := by
  rw [untilLeft_iff_maximalBefore (isDownwardClosed_of_isLTL hγ)]
  constructor
  · rintro (hemp | hmax) t s hs r hrs
    · have hmem : t.val ∈ untilLeftTeam T f := by
        rw [mem_untilLeftTeam_iff]
        refine ⟨t.property, ?_⟩
        rw [not_isGreatest_zero_iff (f t).property]
        exact ⟨s, hs, Nat.lt_of_le_of_lt (Nat.zero_le r) hrs⟩
      rw [hemp] at hmem
      exact False.elim hmem
    · rw [hflat] at hmax
      apply hmax (t.val.drop r)
      rw [mem_teamShift_maximalBefore_iff]
      exact ⟨t, s, r, hs, hrs, rfl⟩
  · intro hall
    right
    rw [hflat]
    intro u hu
    rw [mem_teamShift_maximalBefore_iff] at hu
    obtain ⟨t, s, r, hs, hrs, rfl⟩ := hu
    exact hall t s hs r hrs

/-- Flatness characterization of `TeamLTL`: for every `LTL` formula `φ` and team `T`,
`T ⊨^l φ` iff every trace `t ∈ T` satisfies `t ⊨ φ` in classical single-trace `LTL`. -/
theorem sat_iff_forall_ltlSat {φ : TeamLTLFormula AP} (h : φ.IsLTL) (T : Team AP) :
    φ.sat T ↔ ∀ t ∈ T, φ.ltlSat t := by
  induction φ generalizing T with
  | atom p =>
      simp only [sat_atom_iff, ltlSat_atom_iff]
  | negAtom p =>
      simp only [sat_negAtom_iff, ltlSat_negAtom_iff]
  | and φ ψ ihφ ihψ =>
      rw [isLTL_and_iff] at h
      rw [sat_and_iff, ihφ h.1 T, ihψ h.2 T]
      constructor
      · rintro ⟨h₁, h₂⟩ t ht
        exact (ltlSat_and_iff t φ ψ).mpr ⟨h₁ t ht, h₂ t ht⟩
      · intro hall
        exact ⟨fun t ht ↦ ((ltlSat_and_iff t φ ψ).mp (hall t ht)).1,
          fun t ht ↦ ((ltlSat_and_iff t φ ψ).mp (hall t ht)).2⟩
  | or φ ψ ihφ ihψ =>
      rw [isLTL_or_iff] at h
      rw [sat_or_iff]
      constructor
      · rintro ⟨T₁, T₂, hEq, h₁, h₂⟩ t ht
        rw [ltlSat_or_iff]
        rw [← hEq] at ht
        rcases ht with ht₁ | ht₂
        · exact Or.inl ((ihφ h.1 T₁).mp h₁ t ht₁)
        · exact Or.inr ((ihψ h.2 T₂).mp h₂ t ht₂)
      · intro hall
        refine ⟨{ t ∈ T | φ.ltlSat t }, { t ∈ T | ψ.ltlSat t }, ?_, ?_, ?_⟩
        · ext t
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
          · intro ht
            rcases (ltlSat_or_iff t φ ψ).mp (hall t ht) with hφ | hψ
            · exact Or.inl ⟨ht, hφ⟩
            · exact Or.inr ⟨ht, hψ⟩
        · rw [ihφ h.1]
          exact fun _ ht ↦ ht.2
        · rw [ihψ h.2]
          exact fun _ ht ↦ ht.2
  | next φ ih =>
      rw [isLTL_next_iff] at h
      rw [sat_next_iff, ih h]
      constructor
      · intro h' t ht
        rw [ltlSat_next_iff]
        exact h' (t.drop 1) ⟨t, ht, rfl⟩
      · rintro h' _ ⟨t, ht, rfl⟩
        exact (ltlSat_next_iff t φ).mp (h' t ht)
  | globally φ ih =>
      rw [isLTL_globally_iff] at h
      rw [sat_globally_iff]
      constructor
      · intro hall t ht
        rw [ltlSat_globally_iff]
        intro i
        let f : T → NonemptyNatSet := fun _ ↦ ⟨Set.univ, ⟨0, trivial⟩⟩
        have hsat := (ih h (teamShift T f)).mp (hall f)
        exact hsat (t.drop i) ((mem_teamShift_iff).mpr ⟨⟨t, ht⟩, i, trivial, rfl⟩)
      · intro hall f
        rw [ih h]
        intro u hu
        obtain ⟨t, s, _, rfl⟩ := mem_teamShift_iff.mp hu
        exact (ltlSat_globally_iff t.val φ).mp (hall t.val t.property) s
  | untilOp φ ψ ihφ ihψ =>
      rw [isLTL_untilOp_iff] at h
      rw [sat_untilOp_iff]
      constructor
      · rintro ⟨f, hψ, hφ⟩ t ht
        rw [ltlSat_untilOp_iff]
        rw [ihψ h.2] at hψ
        rw [untilLeft_ltl_iff h.1 (ihφ h.1)] at hφ
        obtain ⟨s, hs⟩ := (f ⟨t, ht⟩).property
        refine ⟨s, hψ (t.drop s) (mem_teamShift_iff.mpr ⟨⟨t, ht⟩, s, hs, rfl⟩), ?_⟩
        intro r hrs
        exact hφ ⟨t, ht⟩ s hs r hrs
      · intro hall
        classical
        have hall' : ∀ t : T, ∃ i : ℕ, ψ.ltlSat (t.val.drop i) ∧
            ∀ j < i, φ.ltlSat (t.val.drop j) :=
          fun t ↦ (ltlSat_untilOp_iff t.val φ ψ).mp (hall t.val t.property)
        let f : T → NonemptyNatSet := fun t ↦
          ⟨{(hall' t).choose}, ⟨(hall' t).choose, Set.mem_singleton _⟩⟩
        refine ⟨f, ?_, ?_⟩
        · rw [ihψ h.2]
          intro u hu
          obtain ⟨t, s, hs, rfl⟩ := mem_teamShift_iff.mp hu
          have hsEq : s = (hall' t).choose := Set.mem_singleton_iff.mp hs
          rw [hsEq]
          exact (hall' t).choose_spec.1
        · rw [untilLeft_ltl_iff h.1 (ihφ h.1)]
          intro t s hs r hrs
          have hsEq : s = (hall' t).choose := Set.mem_singleton_iff.mp hs
          rw [hsEq] at hrs
          exact (hall' t).choose_spec.2 r hrs
  | boolOr φ ψ => exact False.elim (not_isLTL_boolOr φ ψ h)
  | boolNeg φ => exact False.elim (not_isLTL_boolNeg φ h)

/-- Flatness of `TeamLTL` (first part of Proposition 1, `main.tex:980-985`). -/
theorem isFlat_of_isLTL {φ : TeamLTLFormula AP} (h : φ.IsLTL) : φ.IsFlat := by
  rw [isFlat_iff]
  intro T
  rw [sat_iff_forall_ltlSat h T]
  constructor
  · intro hall t ht
    rw [sat_iff_forall_ltlSat h {t}]
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact hall t ht
  · intro hall t ht
    have ht' := (sat_iff_forall_ltlSat h {t}).mp (hall t ht)
    exact ht' t (Set.mem_singleton t)

/-- Existential shorthand `∃ β = ~ β^d` holds on `T` iff some trace `t ∈ T` satisfies `β`. -/
theorem sat_existsTrace_iff_exists_ltlSat {β : TeamLTLFormula AP} (h : β.IsLTL) (T : Team AP) :
    (existsTrace β).sat T ↔ ∃ t ∈ T, β.ltlSat t := by
  rw [sat_existsTrace_iff, sat_iff_forall_ltlSat h.dual T]
  push Not
  exact exists_congr fun t ↦ and_congr_right fun _ ↦
    by rw [ltlSat_dual h t, Classical.not_not]

/-- `TeamLTL(⋎)` fails flatness whenever `AP` is nonempty: `p ⋎ ¬p` holds on every singleton
subteam of `{t₁, t₂}` where `p ∈ t₁ 0` and `p ∉ t₂ 0`, yet fails on `{t₁, t₂}`. -/
theorem not_all_isFlat_teamLTLBoolOr [Nonempty AP] :
    ∃ φ : TeamLTLFormula AP, φ.IsTeamLTLBoolOr ∧ ¬ φ.IsFlat := by
  obtain ⟨p⟩ := ‹Nonempty AP›
  refine ⟨boolOr (atom p) (negAtom p),
    (isTeamLTLBoolOr_boolOr_iff).mpr ⟨isTeamLTLBoolOr_atom p, isTeamLTLBoolOr_negAtom p⟩, ?_⟩
  intro hflat
  let t₁ : Trace AP := Cslib.ωSequence.const {p}
  let t₂ : Trace AP := Cslib.ωSequence.const ∅
  let T : Team AP := {t₁, t₂}
  have hsingle : ∀ t ∈ T, (boolOr (atom p) (negAtom p)).sat {t} := by
    intro t ht
    rw [sat_boolOr_iff]
    rcases ht with rfl | rfl
    · left
      rw [sat_atom_iff]
      intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      exact Set.mem_singleton p
    · right
      rw [sat_negAtom_iff]
      intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      exact Set.notMem_empty p
  have hT := ((isFlat_iff _).mp hflat T).mpr hsingle
  rw [sat_boolOr_iff, sat_atom_iff, sat_negAtom_iff] at hT
  rcases hT with hpos | hneg
  · exact Set.notMem_empty p (hpos t₂ (Or.inr rfl))
  · exact hneg t₁ (Or.inl rfl) (Set.mem_singleton p)

/-- Proposition 1 (`main.tex:980-985`): `TeamLTL` has both flatness and downward closure,
while `TeamLTL(⋎)` has downward closure and (for nonempty `AP`) does not have flatness. -/
theorem proposition_one_flatness_downwardClosure [Nonempty AP] :
    (∀ φ : TeamLTLFormula AP, φ.IsLTL → φ.IsFlat ∧ φ.IsDownwardClosed) ∧
      (∀ φ : TeamLTLFormula AP, φ.IsTeamLTLBoolOr → φ.IsDownwardClosed) ∧
      (∃ φ : TeamLTLFormula AP, φ.IsTeamLTLBoolOr ∧ ¬ φ.IsFlat) :=
  ⟨fun _ h ↦ ⟨isFlat_of_isLTL h, isDownwardClosed_of_isLTL h⟩,
    fun _ h ↦ isDownwardClosed_of_isTeamLTLBoolOr h,
    not_all_isFlat_teamLTLBoolOr⟩

/-! ## Nonempty Iterated Boolean Disjunction and Quasi-Flat Clauses -/

/-- Finite nonempty Boolean disjunction `⋎_{φ ∈ l} φ` over a nonempty list `l`. -/
def bigBoolOr : (l : List (TeamLTLFormula AP)) → l ≠ [] → TeamLTLFormula AP
  | [φ], _ => φ
  | φ :: ψ :: l, _ => boolOr φ (bigBoolOr (ψ :: l) (List.cons_ne_nil _ _))

/-- Semantics of `bigBoolOr`: holds on `T` iff some disjunct in `l` holds on `T`. -/
theorem sat_bigBoolOr_iff (T : Team AP) :
    ∀ (l : List (TeamLTLFormula AP)) (hl : l ≠ []),
      (bigBoolOr l hl).sat T ↔ ∃ φ ∈ l, φ.sat T
  | [], hl => False.elim (hl rfl)
  | [φ], _ => by simp [bigBoolOr]
  | φ :: ψ :: l, _ => by
      simp only [bigBoolOr, sat_boolOr_iff, sat_bigBoolOr_iff T (ψ :: l) (List.cons_ne_nil _ _)]
      constructor
      · rintro (hφ | ⟨χ, hχ, hsat⟩)
        · exact ⟨φ, List.mem_cons_self, hφ⟩
        · exact ⟨χ, List.mem_cons_of_mem φ hχ, hsat⟩
      · rintro ⟨χ, hχ, hsat⟩
        rcases List.mem_cons.mp hχ with rfl | hmem
        · exact Or.inl hsat
        · exact Or.inr ⟨χ, hmem, hsat⟩

/-- `bigBoolOr` preserves `IsTeamLTLBoolOr`. -/
theorem isTeamLTLBoolOr_bigBoolOr :
    ∀ (l : List (TeamLTLFormula AP)) (hl : l ≠ []),
      (∀ φ ∈ l, φ.IsTeamLTLBoolOr) → (bigBoolOr l hl).IsTeamLTLBoolOr
  | [], hl, _ => False.elim (hl rfl)
  | [φ], _, hall => hall φ List.mem_cons_self
  | φ :: ψ :: l, _, hall =>
      isTeamLTLBoolOr_boolOr_iff.mpr
        ⟨hall φ List.mem_cons_self,
          isTeamLTLBoolOr_bigBoolOr (ψ :: l) (List.cons_ne_nil _ _)
            (fun χ hχ ↦ hall χ (List.mem_cons_of_mem φ hχ))⟩

/-- `bigBoolOr` preserves `IsLeftDC`. -/
theorem isLeftDC_bigBoolOr :
    ∀ (l : List (TeamLTLFormula AP)) (hl : l ≠ []),
      (∀ φ ∈ l, φ.IsLeftDC) → (bigBoolOr l hl).IsLeftDC
  | [], hl, _ => False.elim (hl rfl)
  | [φ], _, hall => hall φ List.mem_cons_self
  | φ :: ψ :: l, _, hall =>
      isLeftDC_boolOr_iff.mpr
        ⟨hall φ List.mem_cons_self,
          isLeftDC_bigBoolOr (ψ :: l) (List.cons_ne_nil _ _)
            (fun χ hχ ↦ hall χ (List.mem_cons_of_mem φ hχ))⟩

/-- A single quasi-flat conjunction `α ∧ ⋀_{β ∈ bs} ∃ β` (`main.tex:1004-1005`). -/
def quasiFlatClause (α : TeamLTLFormula AP) (bs : List (TeamLTLFormula AP)) :
    TeamLTLFormula AP :=
  bs.foldl (fun acc β ↦ and acc (existsTrace β)) α

/-- `quasiFlatClause` belongs to `left-dc-TeamLTL(~)` when `α` and all `β ∈ bs` are `LTL`. -/
theorem isLeftDC_quasiFlatClause {α : TeamLTLFormula AP} {bs : List (TeamLTLFormula AP)}
    (hα : α.IsLTL) (hbs : ∀ β ∈ bs, β.IsLTL) :
    (quasiFlatClause α bs).IsLeftDC := by
  have hfold : ∀ (acc : TeamLTLFormula AP) (l : List (TeamLTLFormula AP)),
      acc.IsLeftDC → (∀ β ∈ l, β.IsLTL) →
        (l.foldl (fun a β ↦ and a (existsTrace β)) acc).IsLeftDC := by
    intro acc l
    induction l generalizing acc with
    | nil => intro hacc _; exact hacc
    | cons β l ih =>
        intro hacc hl
        exact ih (and acc (existsTrace β))
          (isLeftDC_and_iff.mpr ⟨hacc, (hl β List.mem_cons_self).existsTrace_isLeftDC⟩)
          (fun γ hγ ↦ hl γ (List.mem_cons_of_mem β hγ))
  exact hfold α bs hα.isTeamLTLBoolOr.isLeftDC hbs

/-- Satisfaction of a `quasiFlatClause`: `T ⊨ α ∧ ⋀_{β ∈ bs} ∃ β` iff every trace in `T`
satisfies `α` and every `β ∈ bs` is satisfied by some trace in `T`. -/
theorem sat_quasiFlatClause_iff (T : Team AP) {α : TeamLTLFormula AP}
    {bs : List (TeamLTLFormula AP)} (hα : α.IsLTL) (hbs : ∀ β ∈ bs, β.IsLTL) :
    (quasiFlatClause α bs).sat T ↔
      (∀ t ∈ T, α.ltlSat t) ∧ ∀ β ∈ bs, ∃ t ∈ T, β.ltlSat t := by
  have hfold : ∀ (acc : TeamLTLFormula AP) (l : List (TeamLTLFormula AP)),
      (∀ β ∈ l, β.IsLTL) →
        ((l.foldl (fun a β ↦ and a (existsTrace β)) acc).sat T ↔
          acc.sat T ∧ ∀ β ∈ l, ∃ t ∈ T, β.ltlSat t) := by
    intro acc l
    induction l generalizing acc with
    | nil =>
        intro _
        simp
    | cons β l ih =>
        intro hl
        have hβ : β.IsLTL := hl β List.mem_cons_self
        have hl' : ∀ γ ∈ l, γ.IsLTL := fun γ hγ ↦ hl γ (List.mem_cons_of_mem β hγ)
        rw [List.foldl_cons, ih (and acc (existsTrace β)) hl', sat_and_iff,
          sat_existsTrace_iff_exists_ltlSat hβ T]
        constructor
        · rintro ⟨⟨hacc, hex⟩, hall⟩
          refine ⟨hacc, fun γ hγ ↦ ?_⟩
          rcases List.mem_cons.mp hγ with rfl | hmem
          · exact hex
          · exact hall γ hmem
        · rintro ⟨hacc, hall⟩
          exact ⟨⟨hacc, hall β List.mem_cons_self⟩,
            fun γ hγ ↦ hall γ (List.mem_cons_of_mem β hγ)⟩
  rw [quasiFlatClause, hfold α bs hbs, sat_iff_forall_ltlSat hα T]

/-! ## `⋎`-Disjunctive Normal Form for `TeamLTL(⋎)` (`[KontinenSV23, Theorem 10]`) -/

/-- Helper: nonempty list product combining two nonempty lists with a binary constructor. -/
private def listProdWith {α : Type u} (op : α → α → α) (l₁ l₂ : List α) : List α :=
  l₁.flatMap fun a ↦ l₂.map fun b ↦ op a b

private theorem listProdWith_ne_nil {α : Type u} (op : α → α → α) {l₁ l₂ : List α}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : listProdWith op l₁ l₂ ≠ [] := by
  cases l₁ with
  | nil => exact False.elim (h₁ rfl)
  | cons a t₁ =>
      cases l₂ with
      | nil => exact False.elim (h₂ rfl)
      | cons b t₂ => simp [listProdWith]

private theorem mem_listProdWith_iff {α : Type u} (op : α → α → α) {l₁ l₂ : List α} {x : α} :
    x ∈ listProdWith op l₁ l₂ ↔ ∃ a ∈ l₁, ∃ b ∈ l₂, x = op a b := by
  simp only [listProdWith, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- `⋎`-Disjunctive Normal Form (`main.tex:992-998`, `[KontinenSV23, Theorem 10]`): every
`TeamLTL(⋎)` formula is equivalent to a finite nonempty Boolean disjunction of `LTL` formulae. -/
theorem exists_boolOrDNF_of_isTeamLTLBoolOr {φ : TeamLTLFormula AP} (h : φ.IsTeamLTLBoolOr) :
    ∃ (l : List (TeamLTLFormula AP)), l ≠ [] ∧ (∀ α ∈ l, α.IsLTL) ∧
      ∀ T : Team AP, φ.sat T ↔ ∃ α ∈ l, ∀ t ∈ T, α.ltlSat t := by
  induction φ with
  | atom p =>
      exact ⟨[atom p], List.cons_ne_nil _ _, by simp, fun T ↦ by simp [sat_atom_iff]⟩
  | negAtom p =>
      exact ⟨[negAtom p], List.cons_ne_nil _ _, by simp, fun T ↦ by simp [sat_negAtom_iff]⟩
  | boolOr φ ψ ihφ ihψ =>
      rw [isTeamLTLBoolOr_boolOr_iff] at h
      obtain ⟨l₁, hne₁, hltl₁, hsat₁⟩ := ihφ h.1
      obtain ⟨l₂, _, hltl₂, hsat₂⟩ := ihψ h.2
      refine ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hne₁ l₂, ?_, ?_⟩
      · intro α hα
        rcases List.mem_append.mp hα with h₁ | h₂
        · exact hltl₁ α h₁
        · exact hltl₂ α h₂
      · intro T
        rw [sat_boolOr_iff, hsat₁ T, hsat₂ T]
        simp only [List.mem_append]
        constructor
        · rintro (⟨α, hα, hs⟩ | ⟨α, hα, hs⟩)
          · exact ⟨α, Or.inl hα, hs⟩
          · exact ⟨α, Or.inr hα, hs⟩
        · rintro ⟨α, hα | hα, hs⟩
          · exact Or.inl ⟨α, hα, hs⟩
          · exact Or.inr ⟨α, hα, hs⟩
  | and φ ψ ihφ ihψ =>
      rw [isTeamLTLBoolOr_and_iff] at h
      obtain ⟨l₁, hne₁, hltl₁, hsat₁⟩ := ihφ h.1
      obtain ⟨l₂, hne₂, hltl₂, hsat₂⟩ := ihψ h.2
      refine ⟨listProdWith and l₁ l₂, listProdWith_ne_nil and hne₁ hne₂, ?_, ?_⟩
      · intro γ hγ
        obtain ⟨α, hα, β, hβ, rfl⟩ := (mem_listProdWith_iff and).mp hγ
        exact isLTL_and_iff.mpr ⟨hltl₁ α hα, hltl₂ β hβ⟩
      · intro T
        rw [sat_and_iff, hsat₁ T, hsat₂ T]
        constructor
        · rintro ⟨⟨α, hα, hTα⟩, ⟨β, hβ, hTβ⟩⟩
          exact ⟨and α β, (mem_listProdWith_iff and).mpr ⟨α, hα, β, hβ, rfl⟩,
            fun t ht ↦ (ltlSat_and_iff t α β).mpr ⟨hTα t ht, hTβ t ht⟩⟩
        · rintro ⟨γ, hγ, hTγ⟩
          obtain ⟨α, hα, β, hβ, rfl⟩ := (mem_listProdWith_iff and).mp hγ
          exact ⟨⟨α, hα, fun t ht ↦ ((ltlSat_and_iff t α β).mp (hTγ t ht)).1⟩,
            ⟨β, hβ, fun t ht ↦ ((ltlSat_and_iff t α β).mp (hTγ t ht)).2⟩⟩
  | or φ ψ ihφ ihψ =>
      rw [isTeamLTLBoolOr_or_iff] at h
      obtain ⟨l₁, hne₁, hltl₁, hsat₁⟩ := ihφ h.1
      obtain ⟨l₂, hne₂, hltl₂, hsat₂⟩ := ihψ h.2
      refine ⟨listProdWith or l₁ l₂, listProdWith_ne_nil or hne₁ hne₂, ?_, ?_⟩
      · intro γ hγ
        obtain ⟨α, hα, β, hβ, rfl⟩ := (mem_listProdWith_iff or).mp hγ
        exact isLTL_or_iff.mpr ⟨hltl₁ α hα, hltl₂ β hβ⟩
      · intro T
        rw [sat_or_iff]
        constructor
        · rintro ⟨T₁, T₂, hEq, hT₁, hT₂⟩
          obtain ⟨α, hα, hsatα⟩ := (hsat₁ T₁).mp hT₁
          obtain ⟨β, hβ, hsatβ⟩ := (hsat₂ T₂).mp hT₂
          refine ⟨or α β, (mem_listProdWith_iff or).mpr ⟨α, hα, β, hβ, rfl⟩, fun t ht ↦ ?_⟩
          rw [ltlSat_or_iff]
          rw [← hEq] at ht
          rcases ht with ht₁ | ht₂
          · exact Or.inl (hsatα t ht₁)
          · exact Or.inr (hsatβ t ht₂)
        · rintro ⟨γ, hγ, hTγ⟩
          obtain ⟨α, hα, β, hβ, rfl⟩ := (mem_listProdWith_iff or).mp hγ
          have hor : (or α β).sat T :=
            (sat_iff_forall_ltlSat (isLTL_or_iff.mpr ⟨hltl₁ α hα, hltl₂ β hβ⟩) T).mpr hTγ
          obtain ⟨T₁, T₂, hEq, h₁, h₂⟩ := (sat_or_iff T α β).mp hor
          refine ⟨T₁, T₂, hEq, ?_, ?_⟩
          · exact (hsat₁ T₁).mpr ⟨α, hα, (sat_iff_forall_ltlSat (hltl₁ α hα) T₁).mp h₁⟩
          · exact (hsat₂ T₂).mpr ⟨β, hβ, (sat_iff_forall_ltlSat (hltl₂ β hβ) T₂).mp h₂⟩
  | next φ ih =>
      rw [isTeamLTLBoolOr_next_iff] at h
      obtain ⟨l, hne, hltl, hsat⟩ := ih h
      refine ⟨l.map next, (mt List.map_eq_nil_iff.mp hne), ?_, ?_⟩
      · intro γ hγ
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hγ
        exact isLTL_next_iff.mpr (hltl α hα)
      · intro T
        rw [sat_next_iff, hsat]
        constructor
        · rintro ⟨α, hα, hTα⟩
          exact ⟨next α, List.mem_map.mpr ⟨α, hα, rfl⟩,
            fun t ht ↦ (ltlSat_next_iff t α).mpr (hTα (t.drop 1) ⟨t, ht, rfl⟩)⟩
        · rintro ⟨γ, hγ, hTγ⟩
          obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hγ
          refine ⟨α, hα, ?_⟩
          rintro _ ⟨t, ht, rfl⟩
          exact (ltlSat_next_iff t α).mp (hTγ t ht)
  | globally φ ih =>
      rw [isTeamLTLBoolOr_globally_iff] at h
      obtain ⟨l, hne, hltl, hsat⟩ := ih h
      refine ⟨l.map globally, (mt List.map_eq_nil_iff.mp hne), ?_, ?_⟩
      · intro γ hγ
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hγ
        exact isLTL_globally_iff.mpr (hltl α hα)
      · intro T
        rw [sat_globally_iff]
        constructor
        · intro hall
          let fAll : T → NonemptyNatSet := fun _ ↦ ⟨Set.univ, ⟨0, trivial⟩⟩
          obtain ⟨α, hα, hTα⟩ := (hsat (teamShift T fAll)).mp (hall fAll)
          refine ⟨globally α, List.mem_map.mpr ⟨α, hα, rfl⟩, fun t ht ↦ ?_⟩
          rw [ltlSat_globally_iff]
          intro i
          exact hTα (t.drop i) (mem_teamShift_iff.mpr ⟨⟨t, ht⟩, i, trivial, rfl⟩)
        · rintro ⟨γ, hγ, hTγ⟩ f
          obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hγ
          rw [hsat]
          refine ⟨α, hα, fun u hu ↦ ?_⟩
          obtain ⟨t, s, _, rfl⟩ := mem_teamShift_iff.mp hu
          exact (ltlSat_globally_iff t.val α).mp (hTγ t.val t.property) s
  | untilOp φ ψ ihφ ihψ =>
      rw [isTeamLTLBoolOr_untilOp_iff] at h
      obtain ⟨l₁, hne₁, hltl₁, hsat₁⟩ := ihφ h.1
      obtain ⟨l₂, hne₂, hltl₂, hsat₂⟩ := ihψ h.2
      refine ⟨listProdWith untilOp l₁ l₂, listProdWith_ne_nil untilOp hne₁ hne₂, ?_, ?_⟩
      · intro γ hγ
        obtain ⟨α, hα, β, hβ, rfl⟩ := (mem_listProdWith_iff untilOp).mp hγ
        exact isLTL_untilOp_iff.mpr ⟨hltl₁ α hα, hltl₂ β hβ⟩
      · intro T
        rw [sat_untilOp_iff]
        constructor
        · rintro ⟨f, hψ, hφ⟩
          obtain ⟨β, hβ, hTβ⟩ := (hsat₂ (teamShift T f)).mp hψ
          rw [untilLeft_iff_maximalBefore (isDownwardClosed_of_isTeamLTLBoolOr h.1)] at hφ
          rcases hφ with hemp | hmax
          · obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil l₁ hne₁
            refine ⟨untilOp α β, (mem_listProdWith_iff untilOp).mpr ⟨α, hα, β, hβ, rfl⟩,
              fun t ht ↦ ?_⟩
            rw [ltlSat_untilOp_iff]
            obtain ⟨s, hs⟩ := (f ⟨t, ht⟩).property
            refine ⟨s, hTβ (t.drop s) (mem_teamShift_iff.mpr ⟨⟨t, ht⟩, s, hs, rfl⟩), fun r hrs ↦ ?_⟩
            have hmem : t ∈ untilLeftTeam T f := by
              rw [mem_untilLeftTeam_iff]
              refine ⟨ht, (not_isGreatest_zero_iff (f ⟨t, ht⟩).property).mpr
                ⟨s, hs, Nat.lt_of_le_of_lt (Nat.zero_le r) hrs⟩⟩
            rw [hemp] at hmem
            exact False.elim hmem
          · obtain ⟨α, hα, hTα⟩ :=
              (hsat₁ (teamShift (untilLeftTeam T f) (maximalBefore T f))).mp hmax
            refine ⟨untilOp α β, (mem_listProdWith_iff untilOp).mpr ⟨α, hα, β, hβ, rfl⟩,
              fun t ht ↦ ?_⟩
            rw [ltlSat_untilOp_iff]
            obtain ⟨s, hs⟩ := (f ⟨t, ht⟩).property
            refine ⟨s, hTβ (t.drop s) (mem_teamShift_iff.mpr ⟨⟨t, ht⟩, s, hs, rfl⟩), fun r hrs ↦ ?_⟩
            apply hTα (t.drop r)
            rw [mem_teamShift_maximalBefore_iff]
            exact ⟨⟨t, ht⟩, s, r, hs, hrs, rfl⟩
        · rintro ⟨γ, hγ, hTγ⟩
          obtain ⟨α, hα, β, hβ, rfl⟩ := (mem_listProdWith_iff untilOp).mp hγ
          have hu : (untilOp α β).sat T :=
            (sat_iff_forall_ltlSat (isLTL_untilOp_iff.mpr ⟨hltl₁ α hα, hltl₂ β hβ⟩) T).mpr hTγ
          obtain ⟨f, hψf, hφf⟩ := (sat_untilOp_iff T α β).mp hu
          refine ⟨f, (hsat₂ (teamShift T f)).mpr
            ⟨β, hβ, (sat_iff_forall_ltlSat (hltl₂ β hβ) _).mp hψf⟩, ?_⟩
          rcases hφf with hemp | hall
          · exact Or.inl hemp
          · right
            intro f' hf'
            exact (hsat₁ _).mpr ⟨α, hα,
              (sat_iff_forall_ltlSat (hltl₁ α hα) _).mp (hall f' hf')⟩
  | boolNeg φ => exact False.elim (not_isTeamLTLBoolOr_boolNeg φ h)

/-! ## Quasi-Flat Normal Form for `left-dc-TeamLTL(~)` (`[KontinenSV23]`) -/

/-- Semantic evaluation of a single quasi-flat clause `(α, bs)` on a team `T`. -/
private def satQFClause (T : Team AP) (c : TeamLTLFormula AP × List (TeamLTLFormula AP)) : Prop :=
  (∀ t ∈ T, c.1.ltlSat t) ∧ ∀ β ∈ c.2, ∃ t ∈ T, β.ltlSat t

/-- Predicate ensuring all components of a quasi-flat clause are `LTL` formulae. -/
private def isLTLQFClause (c : TeamLTLFormula AP × List (TeamLTLFormula AP)) : Prop :=
  c.1.IsLTL ∧ ∀ β ∈ c.2, β.IsLTL

/-- Conjunction of two quasi-flat normal forms (as nonempty lists of clauses). -/
private def andQFNF (l₁ l₂ : List (TeamLTLFormula AP × List (TeamLTLFormula AP))) :
    List (TeamLTLFormula AP × List (TeamLTLFormula AP)) :=
  listProdWith (fun c₁ c₂ ↦ (and c₁.1 c₂.1, c₁.2 ++ c₂.2)) l₁ l₂

private theorem andQFNF_ne_nil {l₁ l₂ : List (TeamLTLFormula AP × List (TeamLTLFormula AP))}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : andQFNF l₁ l₂ ≠ [] :=
  listProdWith_ne_nil _ h₁ h₂

private theorem isLTL_andQFNF {l₁ l₂ : List (TeamLTLFormula AP × List (TeamLTLFormula AP))}
    (h₁ : ∀ c ∈ l₁, isLTLQFClause c) (h₂ : ∀ c ∈ l₂, isLTLQFClause c) :
    ∀ c ∈ andQFNF l₁ l₂, isLTLQFClause c := by
  intro c hc
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := (mem_listProdWith_iff _).mp hc
  refine ⟨isLTL_and_iff.mpr ⟨(h₁ c₁ hc₁).1, (h₂ c₂ hc₂).1⟩, fun β hβ ↦ ?_⟩
  rcases List.mem_append.mp hβ with hβ₁ | hβ₂
  · exact (h₁ c₁ hc₁).2 β hβ₁
  · exact (h₂ c₂ hc₂).2 β hβ₂

private theorem sat_andQFNF_iff (T : Team AP)
    (l₁ l₂ : List (TeamLTLFormula AP × List (TeamLTLFormula AP))) :
    (∃ c ∈ andQFNF l₁ l₂, satQFClause T c) ↔
      (∃ c₁ ∈ l₁, satQFClause T c₁) ∧ (∃ c₂ ∈ l₂, satQFClause T c₂) := by
  constructor
  · rintro ⟨c, hc, hsat⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := (mem_listProdWith_iff _).mp hc
    refine ⟨⟨c₁, hc₁, fun t ht ↦ ((ltlSat_and_iff t c₁.1 c₂.1).mp (hsat.1 t ht)).1,
        fun β hβ ↦ hsat.2 β (List.mem_append_left _ hβ)⟩,
      ⟨c₂, hc₂, fun t ht ↦ ((ltlSat_and_iff t c₁.1 c₂.1).mp (hsat.1 t ht)).2,
        fun β hβ ↦ hsat.2 β (List.mem_append_right _ hβ)⟩⟩
  · rintro ⟨⟨c₁, hc₁, hs₁⟩, ⟨c₂, hc₂, hs₂⟩⟩
    refine ⟨(and c₁.1 c₂.1, c₁.2 ++ c₂.2),
      (mem_listProdWith_iff _).mpr ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
      fun t ht ↦ (ltlSat_and_iff t c₁.1 c₂.1).mpr ⟨hs₁.1 t ht, hs₂.1 t ht⟩, fun β hβ ↦ ?_⟩
    rcases List.mem_append.mp hβ with hβ₁ | hβ₂
    · exact hs₁.2 β hβ₁
    · exact hs₂.2 β hβ₂

/-- Negation of a single quasi-flat clause `(α, bs)` as a nonempty QFNF list. -/
private def negQFClause (c : TeamLTLFormula AP × List (TeamLTLFormula AP)) :
    List (TeamLTLFormula AP × List (TeamLTLFormula AP)) :=
  (or c.1 c.1.dual, [c.1.dual]) :: c.2.map fun β ↦ (β.dual, [])

private theorem negQFClause_ne_nil (c : TeamLTLFormula AP × List (TeamLTLFormula AP)) :
    negQFClause c ≠ [] :=
  List.cons_ne_nil _ _

private theorem isLTL_negQFClause {c : TeamLTLFormula AP × List (TeamLTLFormula AP)}
    (hc : isLTLQFClause c) : ∀ d ∈ negQFClause c, isLTLQFClause d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hmem
  · refine ⟨isLTL_or_iff.mpr ⟨hc.1, hc.1.dual⟩, fun β hβ ↦ ?_⟩
    rw [List.mem_singleton.mp hβ]
    exact hc.1.dual
  · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hmem
    exact ⟨(hc.2 β hβ).dual, fun _ h ↦ False.elim (List.not_mem_nil h)⟩

private theorem sat_negQFClause_iff (T : Team AP)
    {c : TeamLTLFormula AP × List (TeamLTLFormula AP)} (hc : isLTLQFClause c) :
    (∃ d ∈ negQFClause c, satQFClause T d) ↔ ¬ satQFClause T c := by
  simp only [negQFClause, List.mem_cons, List.mem_map, satQFClause]
  constructor
  · rintro ⟨d, rfl | ⟨β, hβ, rfl⟩, hd⟩ hsat
    · obtain ⟨t, ht, htdual⟩ := hd.2 c.1.dual List.mem_cons_self
      exact ((ltlSat_dual hc.1 t).mp htdual) (hsat.1 t ht)
    · obtain ⟨t, ht, htβ⟩ := hsat.2 β hβ
      exact ((ltlSat_dual (hc.2 β hβ) t).mp (hd.1 t ht)) htβ
  · intro hnot
    by_cases hα : ∀ t ∈ T, c.1.ltlSat t
    · have hexβ : ∃ β ∈ c.2, ∀ t ∈ T, ¬ β.ltlSat t := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hα, hall⟩
      obtain ⟨β, hβ, hnone⟩ := hexβ
      refine ⟨(β.dual, []), Or.inr ⟨β, hβ, rfl⟩,
        fun t ht ↦ (ltlSat_dual (hc.2 β hβ) t).mpr (hnone t ht),
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    · push Not at hα
      obtain ⟨t, ht, htnot⟩ := hα
      refine ⟨(or c.1 c.1.dual, [c.1.dual]), Or.inl rfl, fun u _ ↦ ?_, fun γ hγ ↦ ?_⟩
      · rw [ltlSat_or_iff, ltlSat_dual hc.1 u]
        exact Classical.em _
      · rw [List.mem_singleton.mp hγ]
        exact ⟨t, ht, (ltlSat_dual hc.1 t).mpr htnot⟩

/-- Negation of a nonempty QFNF list, computed by distributing conjunction over `negQFClause`. -/
private def negQFNF :
    (l : List (TeamLTLFormula AP × List (TeamLTLFormula AP))) → l ≠ [] →
      List (TeamLTLFormula AP × List (TeamLTLFormula AP))
  | [c], _ => negQFClause c
  | c₁ :: c₂ :: l, _ => andQFNF (negQFClause c₁) (negQFNF (c₂ :: l) (List.cons_ne_nil _ _))

private theorem negQFNF_ne_nil :
    ∀ (l : List (TeamLTLFormula AP × List (TeamLTLFormula AP))) (hl : l ≠ []),
      negQFNF l hl ≠ []
  | [], hl => False.elim (hl rfl)
  | [c], _ => negQFClause_ne_nil c
  | c₁ :: c₂ :: l, _ =>
      andQFNF_ne_nil (negQFClause_ne_nil c₁) (negQFNF_ne_nil (c₂ :: l) (List.cons_ne_nil _ _))

private theorem isLTL_negQFNF :
    ∀ (l : List (TeamLTLFormula AP × List (TeamLTLFormula AP))) (hl : l ≠ []),
      (∀ c ∈ l, isLTLQFClause c) → ∀ d ∈ negQFNF l hl, isLTLQFClause d
  | [], hl, _ => False.elim (hl rfl)
  | [c], _, hall => isLTL_negQFClause (hall c List.mem_cons_self)
  | c₁ :: c₂ :: l, _, hall =>
      isLTL_andQFNF (isLTL_negQFClause (hall c₁ List.mem_cons_self))
        (isLTL_negQFNF (c₂ :: l) (List.cons_ne_nil _ _)
          (fun c hc ↦ hall c (List.mem_cons_of_mem c₁ hc)))

private theorem sat_negQFNF_iff (T : Team AP) :
    ∀ (l : List (TeamLTLFormula AP × List (TeamLTLFormula AP))) (hl : l ≠ []),
      (∀ c ∈ l, isLTLQFClause c) →
        ((∃ d ∈ negQFNF l hl, satQFClause T d) ↔ ¬ ∃ c ∈ l, satQFClause T c)
  | [], hl, _ => False.elim (hl rfl)
  | [c], _, hall => by
      simp only [negQFNF, List.mem_singleton, exists_eq_left]
      exact sat_negQFClause_iff T (hall c List.mem_cons_self)
  | c₁ :: c₂ :: l, _, hall => by
      simp only [negQFNF]
      rw [sat_andQFNF_iff, sat_negQFClause_iff T (hall c₁ List.mem_cons_self),
        sat_negQFNF_iff T (c₂ :: l) (List.cons_ne_nil _ _)
          (fun c hc ↦ hall c (List.mem_cons_of_mem c₁ hc))]
      constructor
      · rintro ⟨h₁, h₂⟩ ⟨c, hc, hsat⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact h₁ hsat
        · exact h₂ ⟨c, hmem, hsat⟩
      · intro hnot
        exact ⟨fun h₁ ↦ hnot ⟨c₁, List.mem_cons_self, h₁⟩,
          fun ⟨c, hc, hsat⟩ ↦ hnot ⟨c, List.mem_cons_of_mem c₁ hc, hsat⟩⟩

/-- Quasi-Flat Normal Form (`main.tex:1000-1011`, `[KontinenSV23]`): every formula in
`left-dc-TeamLTL(~)` is equivalent to a finite nonempty Boolean disjunction of quasi-flat
clauses `α_i ∧ ⋀_{j ∈ J_i} ∃ β_{i,j}` with `α_i, β_{i,j} ∈ LTL`. -/
theorem exists_quasiFlatNF_of_isLeftDC {φ : TeamLTLFormula AP} (h : φ.IsLeftDC) :
    ∃ clauses : List (TeamLTLFormula AP × List (TeamLTLFormula AP)),
      clauses ≠ [] ∧
      (∀ c ∈ clauses, c.1.IsLTL ∧ ∀ β ∈ c.2, β.IsLTL) ∧
      ∀ T : Team AP,
        φ.sat T ↔ ∃ c ∈ clauses, (∀ t ∈ T, c.1.ltlSat t) ∧ ∀ β ∈ c.2, ∃ t ∈ T, β.ltlSat t := by
  induction φ with
  | atom p =>
      exact ⟨[(atom p, [])], List.cons_ne_nil _ _, by simp, fun T ↦ by simp [sat_atom_iff]⟩
  | negAtom p =>
      exact ⟨[(negAtom p, [])], List.cons_ne_nil _ _, by simp, fun T ↦ by simp [sat_negAtom_iff]⟩
  | boolOr φ ψ ihφ ihψ =>
      rw [isLeftDC_boolOr_iff] at h
      obtain ⟨l₁, hne₁, hltl₁, hsat₁⟩ := ihφ h.1
      obtain ⟨l₂, _, hltl₂, hsat₂⟩ := ihψ h.2
      refine ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hne₁ l₂, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc₁ | hc₂
        · exact hltl₁ c hc₁
        · exact hltl₂ c hc₂
      · intro T
        rw [sat_boolOr_iff, hsat₁ T, hsat₂ T]
        simp only [List.mem_append]
        constructor
        · rintro (⟨c, hc, hs⟩ | ⟨c, hc, hs⟩)
          · exact ⟨c, Or.inl hc, hs⟩
          · exact ⟨c, Or.inr hc, hs⟩
        · rintro ⟨c, hc | hc, hs⟩
          · exact Or.inl ⟨c, hc, hs⟩
          · exact Or.inr ⟨c, hc, hs⟩
  | and φ ψ ihφ ihψ =>
      rw [isLeftDC_and_iff] at h
      obtain ⟨l₁, hne₁, hltl₁, hsat₁⟩ := ihφ h.1
      obtain ⟨l₂, hne₂, hltl₂, hsat₂⟩ := ihψ h.2
      refine ⟨andQFNF l₁ l₂, andQFNF_ne_nil hne₁ hne₂, isLTL_andQFNF hltl₁ hltl₂, fun T ↦ ?_⟩
      rw [sat_and_iff, hsat₁ T, hsat₂ T]
      exact (sat_andQFNF_iff T l₁ l₂).symm
  | boolNeg φ ih =>
      rw [isLeftDC_boolNeg_iff] at h
      obtain ⟨l, hne, hltl, hsat⟩ := ih h
      refine ⟨negQFNF l hne, negQFNF_ne_nil l hne, isLTL_negQFNF l hne hltl, fun T ↦ ?_⟩
      rw [sat_boolNeg_iff, hsat T]
      exact (sat_negQFNF_iff T l hne hltl).symm
  | or φ ψ ihφ ihψ =>
      rw [isLeftDC_or_iff] at h
      obtain ⟨l₁, hne₁, hltl₁, hsat₁⟩ := ihφ h.1
      obtain ⟨l₂, hne₂, hltl₂, hsat₂⟩ := ihψ h.2
      let combine :
          (TeamLTLFormula AP × List (TeamLTLFormula AP)) →
          (TeamLTLFormula AP × List (TeamLTLFormula AP)) →
          (TeamLTLFormula AP × List (TeamLTLFormula AP)) :=
        fun c₁ c₂ ↦
          (or c₁.1 c₂.1, c₁.2.map (and c₁.1) ++ c₂.2.map (and c₂.1))
      refine ⟨listProdWith combine l₁ l₂, listProdWith_ne_nil combine hne₁ hne₂, ?_, ?_⟩
      · intro c hc
        obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := (mem_listProdWith_iff combine).mp hc
        refine ⟨isLTL_or_iff.mpr ⟨(hltl₁ c₁ hc₁).1, (hltl₂ c₂ hc₂).1⟩, fun β hβ ↦ ?_⟩
        rcases List.mem_append.mp hβ with hβ₁ | hβ₂
        · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ₁
          exact isLTL_and_iff.mpr ⟨(hltl₁ c₁ hc₁).1, (hltl₁ c₁ hc₁).2 γ hγ⟩
        · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ₂
          exact isLTL_and_iff.mpr ⟨(hltl₂ c₂ hc₂).1, (hltl₂ c₂ hc₂).2 γ hγ⟩
      · intro T
        rw [sat_or_iff]
        constructor
        · rintro ⟨T₁, T₂, hEq, hT₁, hT₂⟩
          obtain ⟨c₁, hc₁, hs₁⟩ := (hsat₁ T₁).mp hT₁
          obtain ⟨c₂, hc₂, hs₂⟩ := (hsat₂ T₂).mp hT₂
          refine ⟨combine c₁ c₂,
            (mem_listProdWith_iff combine).mpr ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_, ?_⟩
          · intro t ht
            rw [ltlSat_or_iff]
            rw [← hEq] at ht
            rcases ht with ht₁ | ht₂
            · exact Or.inl (hs₁.1 t ht₁)
            · exact Or.inr (hs₂.1 t ht₂)
          · intro β hβ
            rcases List.mem_append.mp hβ with hβ₁ | hβ₂
            · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ₁
              obtain ⟨t, ht, htγ⟩ := hs₁.2 γ hγ
              exact ⟨t, hEq ▸ Or.inl ht, (ltlSat_and_iff t c₁.1 γ).mpr ⟨hs₁.1 t ht, htγ⟩⟩
            · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ₂
              obtain ⟨t, ht, htγ⟩ := hs₂.2 γ hγ
              exact ⟨t, hEq ▸ Or.inr ht, (ltlSat_and_iff t c₂.1 γ).mpr ⟨hs₂.1 t ht, htγ⟩⟩
        · rintro ⟨c, hc, hα, hex⟩
          obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := (mem_listProdWith_iff combine).mp hc
          refine ⟨{ t ∈ T | c₁.1.ltlSat t }, { t ∈ T | c₂.1.ltlSat t }, ?_, ?_, ?_⟩
          · ext t
            simp only [Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
            · intro ht
              rcases (ltlSat_or_iff t c₁.1 c₂.1).mp (hα t ht) with h₁ | h₂
              · exact Or.inl ⟨ht, h₁⟩
              · exact Or.inr ⟨ht, h₂⟩
          · rw [hsat₁]
            refine ⟨c₁, hc₁, fun _ ht ↦ ht.2, fun γ hγ ↦ ?_⟩
            obtain ⟨t, ht, htand⟩ :=
              hex (and c₁.1 γ) (List.mem_append_left _ (List.mem_map.mpr ⟨γ, hγ, rfl⟩))
            obtain ⟨ht₁, htγ⟩ := (ltlSat_and_iff t c₁.1 γ).mp htand
            exact ⟨t, ⟨ht, ht₁⟩, htγ⟩
          · rw [hsat₂]
            refine ⟨c₂, hc₂, fun _ ht ↦ ht.2, fun γ hγ ↦ ?_⟩
            obtain ⟨t, ht, htand⟩ :=
              hex (and c₂.1 γ) (List.mem_append_right _ (List.mem_map.mpr ⟨γ, hγ, rfl⟩))
            obtain ⟨ht₂, htγ⟩ := (ltlSat_and_iff t c₂.1 γ).mp htand
            exact ⟨t, ⟨ht, ht₂⟩, htγ⟩
  | next φ ih =>
      rw [isLeftDC_next_iff] at h
      obtain ⟨l, hne, hltl, hsat⟩ := ih h
      let liftNext :
          (TeamLTLFormula AP × List (TeamLTLFormula AP)) →
          (TeamLTLFormula AP × List (TeamLTLFormula AP)) :=
        fun c ↦ (next c.1, c.2.map next)
      refine ⟨l.map liftNext, (mt List.map_eq_nil_iff.mp hne), ?_, ?_⟩
      · intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        refine ⟨isLTL_next_iff.mpr (hltl c₀ hc₀).1, fun β hβ ↦ ?_⟩
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ
        exact isLTL_next_iff.mpr ((hltl c₀ hc₀).2 γ hγ)
      · intro T
        rw [sat_next_iff, hsat]
        constructor
        · rintro ⟨c₀, hc₀, hα, hex⟩
          refine ⟨liftNext c₀, List.mem_map.mpr ⟨c₀, hc₀, rfl⟩,
            fun t ht ↦ (ltlSat_next_iff t c₀.1).mpr (hα (t.drop 1) ⟨t, ht, rfl⟩), fun β hβ ↦ ?_⟩
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ
          obtain ⟨_, ⟨t, ht, rfl⟩, hγt⟩ := hex γ hγ
          exact ⟨t, ht, (ltlSat_next_iff t γ).mpr hγt⟩
        · rintro ⟨c, hc, hα, hex⟩
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          refine ⟨c₀, hc₀, ?_, fun γ hγ ↦ ?_⟩
          · rintro _ ⟨t, ht, rfl⟩
            exact (ltlSat_next_iff t c₀.1).mp (hα t ht)
          · obtain ⟨t, ht, htγ⟩ := hex (next γ) (List.mem_map.mpr ⟨γ, hγ, rfl⟩)
            exact ⟨t.drop 1, ⟨t, ht, rfl⟩, (ltlSat_next_iff t γ).mp htγ⟩
  | globally ψ _ =>
      rw [isLeftDC_globally_iff] at h
      have hbo : (globally ψ).IsTeamLTLBoolOr := isTeamLTLBoolOr_globally_iff.mpr h
      obtain ⟨l, hne, hltl, hsat⟩ := exists_boolOrDNF_of_isTeamLTLBoolOr hbo
      refine ⟨l.map (fun α ↦ (α, [])), (mt List.map_eq_nil_iff.mp hne), ?_, ?_⟩
      · intro c hc
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hc
        exact ⟨hltl α hα, fun _ hmem ↦ False.elim (List.not_mem_nil hmem)⟩
      · intro T
        rw [hsat T]
        constructor
        · rintro ⟨α, hα, hTα⟩
          exact ⟨(α, []), List.mem_map.mpr ⟨α, hα, rfl⟩, hTα,
            fun _ hmem ↦ False.elim (List.not_mem_nil hmem)⟩
        · rintro ⟨c, hc, hTα, _⟩
          obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hc
          exact ⟨α, hα, hTα⟩
  | untilOp ψ θ _ ihθ =>
      rw [isLeftDC_untilOp_iff] at h
      obtain ⟨l₁, hne₁, hltl₁, hsat₁⟩ := exists_boolOrDNF_of_isTeamLTLBoolOr h.1
      obtain ⟨l₂, hne₂, hltl₂, hsat₂⟩ := ihθ h.2
      let combine :
          TeamLTLFormula AP →
          (TeamLTLFormula AP × List (TeamLTLFormula AP)) →
          (TeamLTLFormula AP × List (TeamLTLFormula AP)) :=
        fun γ c ↦ (untilOp γ c.1, c.2.map fun β ↦ untilOp γ (and c.1 β))
      let res := l₁.flatMap fun γ ↦ l₂.map fun c ↦ combine γ c
      have hres_ne : res ≠ [] := by
        cases l₁ with
        | nil => exact False.elim (hne₁ rfl)
        | cons γ t₁ =>
            cases l₂ with
            | nil => exact False.elim (hne₂ rfl)
            | cons c t₂ => simp [res]
      refine ⟨res, hres_ne, ?_, ?_⟩
      · intro d hd
        simp only [res, List.mem_flatMap, List.mem_map] at hd
        obtain ⟨γ, hγ, c, hc, rfl⟩ := hd
        refine ⟨isLTL_untilOp_iff.mpr ⟨hltl₁ γ hγ, (hltl₂ c hc).1⟩, fun δ hδ ↦ ?_⟩
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hδ
        exact isLTL_untilOp_iff.mpr
          ⟨hltl₁ γ hγ, isLTL_and_iff.mpr ⟨(hltl₂ c hc).1, (hltl₂ c hc).2 β hβ⟩⟩
      · intro T
        rw [sat_untilOp_iff]
        constructor
        · rintro ⟨f, hθ, hψ⟩
          obtain ⟨c, hc, hα, hex⟩ := (hsat₂ (teamShift T f)).mp hθ
          rw [untilLeft_iff_maximalBefore (isDownwardClosed_of_isTeamLTLBoolOr h.1)] at hψ
          have hγex : ∃ γ ∈ l₁, ∀ (t : T) (s : ℕ), s ∈ (f t).val →
              ∀ r < s, γ.ltlSat (t.val.drop r) := by
            rcases hψ with hemp | hmax
            · obtain ⟨γ, hγ⟩ := List.exists_mem_of_ne_nil l₁ hne₁
              refine ⟨γ, hγ, fun t s hs r hrs ↦ ?_⟩
              have hmem : t.val ∈ untilLeftTeam T f := by
                rw [mem_untilLeftTeam_iff]
                refine ⟨t.property, (not_isGreatest_zero_iff (f t).property).mpr
                  ⟨s, hs, Nat.lt_of_le_of_lt (Nat.zero_le r) hrs⟩⟩
              rw [hemp] at hmem
              exact False.elim hmem
            · obtain ⟨γ, hγ, hTγ⟩ :=
                (hsat₁ (teamShift (untilLeftTeam T f) (maximalBefore T f))).mp hmax
              refine ⟨γ, hγ, fun t s hs r hrs ↦ ?_⟩
              apply hTγ (t.val.drop r)
              rw [mem_teamShift_maximalBefore_iff]
              exact ⟨t, s, r, hs, hrs, rfl⟩
          obtain ⟨γ, hγ, hγall⟩ := hγex
          refine ⟨combine γ c, ?_, ?_, ?_⟩
          · simp only [res, List.mem_flatMap, List.mem_map]
            exact ⟨γ, hγ, c, hc, rfl⟩
          · intro t ht
            rw [ltlSat_untilOp_iff]
            obtain ⟨s, hs⟩ := (f ⟨t, ht⟩).property
            exact ⟨s, hα (t.drop s) (mem_teamShift_iff.mpr ⟨⟨t, ht⟩, s, hs, rfl⟩),
              fun r hrs ↦ hγall ⟨t, ht⟩ s hs r hrs⟩
          · intro δ hδ
            obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hδ
            obtain ⟨u, hu, huβ⟩ := hex β hβ
            obtain ⟨t, s, hs, rfl⟩ := mem_teamShift_iff.mp hu
            refine ⟨t.val, t.property, (ltlSat_untilOp_iff _ _ _).mpr ?_⟩
            exact ⟨s, (ltlSat_and_iff _ _ _).mpr
                ⟨hα (t.val.drop s) (mem_teamShift_iff.mpr ⟨t, s, hs, rfl⟩), huβ⟩,
              fun r hrs ↦ hγall t s hs r hrs⟩
        · rintro ⟨d, hd, hα, hex⟩
          simp only [res, List.mem_flatMap, List.mem_map] at hd
          obtain ⟨γ, hγ, c, hc, rfl⟩ := hd
          let Sfun : T → Set ℕ := fun t ↦
            { s : ℕ | c.1.ltlSat (t.val.drop s) ∧ ∀ r < s, γ.ltlSat (t.val.drop r) }
          let f : T → NonemptyNatSet := fun t ↦
            ⟨Sfun t, by
              obtain ⟨s, hsα, hsγ⟩ := (ltlSat_untilOp_iff t.val γ c.1).mp (hα t.val t.property)
              exact ⟨s, hsα, hsγ⟩⟩
          refine ⟨f, ?_, ?_⟩
          · rw [hsat₂]
            refine ⟨c, hc, ?_, ?_⟩
            · intro u hu
              obtain ⟨t, s, hs, rfl⟩ := mem_teamShift_iff.mp hu
              exact hs.1
            · intro β hβ
              obtain ⟨t, ht, htu⟩ :=
                hex (untilOp γ (and c.1 β)) (List.mem_map.mpr ⟨β, hβ, rfl⟩)
              obtain ⟨s, hsAnd, hsγ⟩ := (ltlSat_untilOp_iff t γ (and c.1 β)).mp htu
              obtain ⟨hsα, hsβ⟩ := (ltlSat_and_iff (t.drop s) c.1 β).mp hsAnd
              exact ⟨t.drop s, mem_teamShift_iff.mpr ⟨⟨t, ht⟩, s, ⟨hsα, hsγ⟩, rfl⟩, hsβ⟩
          · right
            intro f' hf'
            rw [hsat₁]
            refine ⟨γ, hγ, fun u hu ↦ ?_⟩
            have hsub := teamShift_mono Set.Subset.rfl (subset_maximalBefore_of_strictBefore hf')
            obtain ⟨t, s, r, hs, hrs, rfl⟩ := mem_teamShift_maximalBefore_iff.mp (hsub hu)
            exact hs.2 r hrs

/-- Formula-level corollary of `exists_quasiFlatNF_of_isLeftDC`: every `left-dc-TeamLTL(~)`
formula is equivalent to a `bigBoolOr` of `quasiFlatClause`s over `LTL` formulae. -/
theorem exists_quasiFlatFormula_of_isLeftDC {φ : TeamLTLFormula AP} (h : φ.IsLeftDC) :
    ∃ (clauses : List (TeamLTLFormula AP × List (TeamLTLFormula AP))) (hcl : clauses ≠ []),
      (∀ c ∈ clauses, c.1.IsLTL ∧ ∀ β ∈ c.2, β.IsLTL) ∧
      ∀ T : Team AP,
        φ.sat T ↔
          (bigBoolOr (clauses.map fun c ↦ quasiFlatClause c.1 c.2)
            ((mt List.map_eq_nil_iff.mp hcl))).sat T := by
  obtain ⟨clauses, hcl, hltl, hsat⟩ := exists_quasiFlatNF_of_isLeftDC h
  refine ⟨clauses, hcl, hltl, fun T ↦ ?_⟩
  rw [hsat T, sat_bigBoolOr_iff]
  constructor
  · rintro ⟨c, hc, hT⟩
    refine ⟨quasiFlatClause c.1 c.2, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
    exact (sat_quasiFlatClause_iff T (hltl c hc).1 (hltl c hc).2).mpr hT
  · rintro ⟨ψ, hψ, hT⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ
    exact ⟨c, hc, (sat_quasiFlatClause_iff T (hltl c hc).1 (hltl c hc).2).mp hT⟩

end TeamLTLFormula

end Papers.arxiv_2406_04833
