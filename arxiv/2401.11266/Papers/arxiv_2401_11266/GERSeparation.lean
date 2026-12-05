module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower bounds for set-blocked
   clauses proofs", arXiv:2401.11266, https://arxiv.org/abs/2401.11266. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11266.RATSeparation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation of `GER⁻` from `SBC⁻` Using Guarded Blocked Pairs

This module formalizes Section 4.2 (`main.tex:1097-1412`), Claim `thm:beta'-satisfies-XU-SBCs`,
Theorem 3 (`thm:GER-from-SBC`, `main.tex:394-398`), and unconditional non-degenerate
joint-hypothesis witnesses for Emre Yolcu, "Lower bounds for set-blocked clauses proofs"
(`arXiv:2401.11266`).

## Main definitions

* `guardGER_V`, `guardGER_W`, `guardGER`: the transformations `V_m(Γ)`, `W_m(Γ)`, `ℐ_m(Γ)`
  (`eq:blocked-pair-with-unsatisfiable-projection-transformation`, `main.tex:1110-1124`).
* `guardGERParam`, `guardGERAuto`: `m(Γ) = ⌈log₂(size_{SBC⁻}(Γ))⌉` and `𝒦(Γ) = ℐ_{m(Γ)}(Γ)`
  (`main.tex:1391-1393`).
* `betaPrime`: the partial assignment `β'` (`main.tex:1276-1277`).

## Main results

* `guarding_blocked_pair_easy_for_ger`: Lemma `thm:guarding-blocked-pair-easy-for-GER`
  (`main.tex:1132-1135`).
* `beta'_satisfies_xu_sbcs`: Claim `thm:beta'-satisfies-XU-SBCs` (`main.tex:1279-1285`).
* `guarding_blocked_pair_hard_for_sbc`: Lemma `thm:guarding-blocked-pair-hard-for-SBC`
  (`main.tex:1198-1203`).
* `separation_ger_from_sbc` & `ger_separated_from_sbc`: Theorem `thm:separation-GER-from-SBC`
  (`main.tex:1390-1396`) and Theorem 3 (`thm:GER-from-SBC`, `main.tex:394-398`).
* `nonvacuity_bphp4`, `nonvacuity_sbc_and_matching`: unconditional non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2401_11266

open Cslib.Logic.PL Finset

section GERFromSBC

/-- Base index strictly above all variables in `Γ ∪ Λ`. -/
noncomputable def guardGERBase (Γ : ClauseSet ℕ) : ℕ :=
  (varsFormula (Γ ∪ minERExtensionClauses Γ)).sup id + 1

/-- Fresh auxiliary variable `y_j` (`main.tex:1105-1108`). -/
noncomputable def freshY (Γ : ClauseSet ℕ) (j : ℕ) : ℕ :=
  guardGERBase Γ + 2 * j

/-- Fresh auxiliary variable `z_j` (`main.tex:1105-1108`). -/
noncomputable def freshZ (Γ : ClauseSet ℕ) (j : ℕ) : ℕ :=
  guardGERBase Γ + 2 * j + 1

/-- The set `U = {y_0, ..., y_{m-1}, z_0, ..., z_{m-1}}` of `2m` fresh auxiliary variables
(`main.tex:1105-1108`, `main.tex:1219`). -/
noncomputable def guardGERAuxVars (m : ℕ) (Γ : ClauseSet ℕ) : Finset ℕ :=
  (Finset.range m).image (freshY Γ) ∪ (Finset.range m).image (freshZ Γ)

/-- The formula `V_m(Γ)` (`eq:blocked-pair-with-unsatisfiable-projection-transformation`,
`main.tex:1112-1114`). -/
noncomputable def guardGER_V (m : ℕ) (Γ : ClauseSet ℕ) : ClauseSet ℕ :=
  (extVars Γ).biUnion fun x =>
    (Finset.range m).biUnion fun j =>
      {{(x, true), (freshY Γ j, true), (freshZ Γ j, false)},
       {(x, false), (freshY Γ j, true), (freshZ Γ j, false)}}

/-- The formula `W_m(Γ)` (`eq:blocked-pair-with-unsatisfiable-projection-transformation`,
`main.tex:1115-1120`). -/
noncomputable def guardGER_W (m : ℕ) (Γ : ClauseSet ℕ) : ClauseSet ℕ :=
  (Finset.range m).biUnion fun j =>
    {{(freshY Γ j, false), (freshZ Γ j, true)}} ∪
      clauseDisjLit (freshY Γ j, true) Γ ∪
      clauseDisjLit (freshZ Γ j, false) Γ

/-- The transformation `ℐ_m(Γ) := Γ ∪ V_m(Γ) ∪ W_m(Γ)` (`main.tex:1121-1123`). -/
noncomputable def guardGER (m : ℕ) (Γ : ClauseSet ℕ) : ClauseSet ℕ :=
  Γ ∪ guardGER_V m Γ ∪ guardGER_W m Γ

/-- The parameter `m(Γ) := ⌈log₂(size_{SBC⁻}(Γ))⌉` (`main.tex:1392`). -/
noncomputable def guardGERParam (Γ : ClauseSet ℕ) : ℕ :=
  Nat.clog 2 (sizeSBCNoNew Γ).toNat

/-- The parameter-free transformation `𝒦(Γ) := ℐ_{m(Γ)}(Γ)` (`main.tex:1393`). -/
noncomputable def guardGERAuto (Γ : ClauseSet ℕ) : ClauseSet ℕ :=
  guardGER (guardGERParam Γ) Γ

private lemma lt_guardGERBase_of_mem {Γ : ClauseSet ℕ} {v : ℕ}
    (hv : v ∈ varsFormula (Γ ∪ minERExtensionClauses Γ)) : v < guardGERBase Γ :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)

private lemma lt_guardGERBase_of_mem_Γ {Γ : ClauseSet ℕ} {v : ℕ} (hv : v ∈ varsFormula Γ) :
    v < guardGERBase Γ :=
  lt_guardGERBase_of_mem (by rw [varsFormula_union]; exact mem_union_left _ hv)

private lemma lt_guardGERBase_of_mem_extVars {Γ : ClauseSet ℕ} {x : ℕ} (hx : x ∈ extVars Γ) :
    x < guardGERBase Γ := by
  by_cases hsat : FormulaSat Γ
  · rw [extVars_eq_empty_of_sat hsat] at hx; simp at hx
  · have hclean := (minCleanER_spec hsat).1
    refine lt_guardGERBase_of_mem ?_
    rw [hclean.vars_eq, ← extVars_eq]
    exact mem_union_right _ hx

private lemma freshY_ge (Γ : ClauseSet ℕ) (j : ℕ) : guardGERBase Γ ≤ freshY Γ j := by
  unfold freshY; omega

private lemma freshZ_ge (Γ : ClauseSet ℕ) (j : ℕ) : guardGERBase Γ ≤ freshZ Γ j := by
  unfold freshZ; omega

private lemma freshY_ne_freshZ (Γ : ClauseSet ℕ) (j₁ j₂ : ℕ) :
    freshY Γ j₁ ≠ freshZ Γ j₂ := by
  unfold freshY freshZ; omega

private lemma freshY_inj {Γ : ClauseSet ℕ} {j₁ j₂ : ℕ} (h : freshY Γ j₁ = freshY Γ j₂) :
    j₁ = j₂ := by
  unfold freshY at h; omega

private lemma disjoint_vars_auxVars (m : ℕ) (Γ : ClauseSet ℕ) :
    Disjoint (varsFormula (Γ ∪ minERExtensionClauses Γ)) (guardGERAuxVars m Γ) := by
  rw [Finset.disjoint_left]
  intro v hv hvU
  have hlt := lt_guardGERBase_of_mem hv
  simp only [guardGERAuxVars, mem_union, mem_image, mem_range] at hvU
  rcases hvU with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
  · have := freshY_ge Γ j; omega
  · have := freshZ_ge Γ j; omega

private lemma disjoint_varsΓ_XU (m : ℕ) (Γ : ClauseSet ℕ) :
    Disjoint (varsFormula Γ) (extVars Γ ∪ guardGERAuxVars m Γ) := by
  rw [Finset.disjoint_union_right]
  refine ⟨disjoint_varsFormula_extVars Γ, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv hvU
  exact Finset.disjoint_left.mp (disjoint_vars_auxVars m Γ)
    (by rw [varsFormula_union]; exact mem_union_left _ hv) hvU

private lemma mem_guardGER_V {m : ℕ} {Γ : ClauseSet ℕ} {C : Finset (Literal ℕ)} :
    C ∈ guardGER_V m Γ ↔
      ∃ x ∈ extVars Γ, ∃ j < m, ∃ b : Bool,
        {(x, b), (freshY Γ j, true), (freshZ Γ j, false)} = C := by
  simp only [guardGER_V, mem_biUnion, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨x, hx, j, hj, rfl | rfl⟩
    · exact ⟨x, hx, j, hj, true, rfl⟩
    · exact ⟨x, hx, j, hj, false, rfl⟩
  · rintro ⟨x, hx, j, hj, b, rfl⟩
    cases b
    · exact ⟨x, hx, j, hj, Or.inr rfl⟩
    · exact ⟨x, hx, j, hj, Or.inl rfl⟩

private lemma mem_guardGER_W {m : ℕ} {Γ : ClauseSet ℕ} {C : Finset (Literal ℕ)} :
    C ∈ guardGER_W m Γ ↔
      ∃ j < m,
        C = {(freshY Γ j, false), (freshZ Γ j, true)} ∨
        (∃ D ∈ Γ, insert (freshY Γ j, true) D = C) ∨
        (∃ D ∈ Γ, insert (freshZ Γ j, false) D = C) := by
  simp only [guardGER_W, mem_biUnion, mem_range, mem_union, mem_singleton, mem_clauseDisjLit]
  constructor
  · rintro ⟨j, hj, (rfl | h) | h⟩
    · exact ⟨j, hj, Or.inl rfl⟩
    · exact ⟨j, hj, Or.inr (Or.inl h)⟩
    · exact ⟨j, hj, Or.inr (Or.inr h)⟩
  · rintro ⟨j, hj, rfl | h | h⟩
    · exact ⟨j, hj, Or.inl (Or.inl rfl)⟩
    · exact ⟨j, hj, Or.inl (Or.inr h)⟩
    · exact ⟨j, hj, Or.inr h⟩

lemma formulaSat_guardGER_iff (m : ℕ) (Γ : ClauseSet ℕ) :
    FormulaSat (guardGER m Γ) ↔ FormulaSat Γ := by
  constructor
  · intro hsat
    obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
    exact formulaSat_iff.mpr ⟨σ, fun C hC => hσ C (subset_union_left (subset_union_left hC))⟩
  · intro hsat
    obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
    let σ' : ℕ → Bool := fun v => if guardGERBase Γ ≤ v then true else σ v
    refine formulaSat_iff.mpr ⟨σ', fun C hC => ?_⟩
    have hsat_Γ : ∀ D ∈ Γ, ∃ l ∈ D, σ' l.1 = l.2 := by
      intro D hD
      obtain ⟨l, hl, hlsat⟩ := hσ D hD
      have hlt :=
        lt_guardGERBase_of_mem_Γ (mem_varsFormula.mpr ⟨D, hD, mem_varsClause.mpr ⟨l.2, hl⟩⟩)
      refine ⟨l, hl, ?_⟩
      simpa [σ', Nat.not_le.mpr hlt] using hlsat
    rcases mem_union.mp hC with h1 | hW
    · rcases mem_union.mp h1 with hCΓ | hV
      · exact hsat_Γ C hCΓ
      · obtain ⟨x, -, j, -, b, rfl⟩ := mem_guardGER_V.mp hV
        exact ⟨(freshY Γ j, true), by simp, by simp [σ', freshY_ge Γ j]⟩
    · obtain ⟨j, -, rfl | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩⟩ := mem_guardGER_W.mp hW
      · exact ⟨(freshZ Γ j, true), by simp, by simp [σ', freshZ_ge Γ j]⟩
      · exact ⟨(freshY Γ j, true), mem_insert_self _ _, by simp [σ', freshY_ge Γ j]⟩
      · obtain ⟨l, hl, hlsat⟩ := hsat_Γ D hD
        exact ⟨l, mem_insert_of_mem hl, hlsat⟩

lemma varsFormula_guardGER {m : ℕ} (hm : 1 ≤ m) {Γ : ClauseSet ℕ} :
    varsFormula (guardGER m Γ) = varsFormula Γ ∪ extVars Γ ∪ guardGERAuxVars m Γ := by
  ext v
  simp only [guardGER, varsFormula_union, mem_union]
  constructor
  · rintro ((hvΓ | hvV) | hvW)
    · exact Or.inl (Or.inl hvΓ)
    · obtain ⟨C, hCV, hvC⟩ := mem_varsFormula.mp hvV
      obtain ⟨x, hx, j, hj, b, rfl⟩ := mem_guardGER_V.mp hCV
      obtain ⟨b', hb'⟩ := mem_varsClause.mp hvC
      simp only [mem_insert, mem_singleton] at hb'
      rcases hb' with h | h | h
      · have hvx : v = x := congrArg Prod.fst h
        exact Or.inl (Or.inr (hvx ▸ hx))
      · exact Or.inr (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj,
          (congrArg Prod.fst h).symm⟩))
      · exact Or.inr (mem_union_right _ (mem_image.mpr ⟨j, mem_range.mpr hj,
          (congrArg Prod.fst h).symm⟩))
    · obtain ⟨C, hCW, hvC⟩ := mem_varsFormula.mp hvW
      obtain ⟨j, hj, rfl | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩⟩ := mem_guardGER_W.mp hCW
      · obtain ⟨b', hb'⟩ := mem_varsClause.mp hvC
        simp only [mem_insert, mem_singleton] at hb'
        rcases hb' with h | h
        · exact Or.inr (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj,
            (congrArg Prod.fst h).symm⟩))
        · exact Or.inr (mem_union_right _ (mem_image.mpr ⟨j, mem_range.mpr hj,
            (congrArg Prod.fst h).symm⟩))
      · obtain ⟨b', hb'⟩ := mem_varsClause.mp hvC
        rcases mem_insert.mp hb' with h | h
        · exact Or.inr (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj,
            (congrArg Prod.fst h).symm⟩))
        · exact Or.inl (Or.inl (mem_varsFormula.mpr ⟨D, hD, mem_varsClause.mpr ⟨b', h⟩⟩))
      · obtain ⟨b', hb'⟩ := mem_varsClause.mp hvC
        rcases mem_insert.mp hb' with h | h
        · exact Or.inr (mem_union_right _ (mem_image.mpr ⟨j, mem_range.mpr hj,
            (congrArg Prod.fst h).symm⟩))
        · exact Or.inl (Or.inl (mem_varsFormula.mpr ⟨D, hD, mem_varsClause.mpr ⟨b', h⟩⟩))
  · rintro ((hvΓ | hvX) | hvU)
    · exact Or.inl (Or.inl hvΓ)
    · refine Or.inl (Or.inr (mem_varsFormula.mpr
        ⟨{(v, true), (freshY Γ 0, true), (freshZ Γ 0, false)},
          mem_guardGER_V.mpr ⟨v, hvX, 0, hm, true, rfl⟩,
          mem_varsClause.mpr ⟨true, by simp⟩⟩))
    · simp only [guardGERAuxVars, mem_union, mem_image, mem_range] at hvU
      rcases hvU with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inr (mem_varsFormula.mpr ⟨{(freshY Γ j, false), (freshZ Γ j, true)},
          mem_guardGER_W.mpr ⟨j, hj, Or.inl rfl⟩, mem_varsClause.mpr ⟨false, by simp⟩⟩)
      · exact Or.inr (mem_varsFormula.mpr ⟨{(freshY Γ j, false), (freshZ Γ j, true)},
          mem_guardGER_W.mpr ⟨j, hj, Or.inl rfl⟩, mem_varsClause.mpr ⟨true, by simp⟩⟩)

lemma isNontautFormula_guardGER {m : ℕ} {Γ : ClauseSet ℕ} (hΓ : IsNontautFormula Γ) :
    IsNontautFormula (guardGER m Γ) := by
  rw [isNontautFormula_iff]
  intro C hC
  rcases mem_union.mp hC with h1 | hW
  · rcases mem_union.mp h1 with hCΓ | hV
    · exact isNontautFormula_iff.mp hΓ C hCΓ
    · obtain ⟨x, hx, j, -, b, rfl⟩ := mem_guardGER_V.mp hV
      have hlt := lt_guardGERBase_of_mem_extVars hx
      have hy := freshY_ge Γ j
      have hz := freshZ_ge Γ j
      have hyz := freshY_ne_freshZ Γ j j
      rw [isNontaut_iff]
      intro l hl hln
      simp only [mem_insert, mem_singleton] at hl hln
      rcases hl with rfl | rfl | rfl <;> rcases hln with h | h | h
      · cases b <;> simp [Std.Sat.Literal.negate] at h
      · have := congrArg Prod.fst h; simp only [Std.Sat.Literal.negate] at this; omega
      · have := congrArg Prod.fst h; simp only [Std.Sat.Literal.negate] at this; omega
      · have := congrArg Prod.fst h; simp only [Std.Sat.Literal.negate] at this; omega
      · simp [Std.Sat.Literal.negate] at h
      · have := congrArg Prod.fst h; simp only [Std.Sat.Literal.negate] at this; exact hyz this
      · have := congrArg Prod.fst h; simp only [Std.Sat.Literal.negate] at this; omega
      · have := congrArg Prod.fst h; simp only [Std.Sat.Literal.negate] at this; exact hyz this.symm
      · simp [Std.Sat.Literal.negate] at h
  · obtain ⟨j, -, rfl | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩⟩ := mem_guardGER_W.mp hW
    · exact isNontaut_insert_fresh (isNontaut_singleton _) fun h => by
        obtain ⟨b, hb⟩ := mem_varsClause.mp h
        exact freshY_ne_freshZ Γ j j (congrArg Prod.fst (mem_singleton.mp hb))
    · exact isNontaut_insert_fresh (isNontautFormula_iff.mp hΓ D hD) fun hyD => by
        have := lt_guardGERBase_of_mem_Γ (mem_varsFormula.mpr ⟨D, hD, hyD⟩)
        have := freshY_ge Γ j; omega
    · exact isNontaut_insert_fresh (isNontautFormula_iff.mp hΓ D hD) fun hzD => by
        have := lt_guardGERBase_of_mem_Γ (mem_varsFormula.mpr ⟨D, hD, hzD⟩)
        have := freshZ_ge Γ j; omega

/-- **Lemma `thm:guarding-blocked-pair-easy-for-GER`** (`main.tex:1132-1135`):
For every formula `Γ` and every `m ≥ 1`, `size_{GER⁻}(ℐ_m(Γ)) ≤ size_ER(Γ)`. -/
theorem guarding_blocked_pair_easy_for_ger {Γ : ClauseSet ℕ} {m : ℕ} (hm : 1 ≤ m) :
    sizeGERNoNew (guardGER m Γ) ≤ sizeER Γ := by
  by_cases hsat : FormulaSat Γ
  · rw [sizeER_eq_top_of_sat hsat]
    exact le_top
  · obtain ⟨hclean, hres, hres_vars, hsize⟩ := minCleanER_spec hsat
    rw [← hsize]
    set Λ := minERExtensionClauses Γ
    set Γ' := Γ ∪ guardGER_W m Γ
    have hΓ'_sub : Γ' ⊆ guardGER m Γ := by
      intro C hC
      simp only [guardGER, Γ', mem_union] at hC ⊢
      tauto
    have hΓ'_vars : ∀ v ∈ varsFormula Γ', v ∉ extVars Γ := by
      intro v hv hvX
      rw [varsFormula_union] at hv
      rcases mem_union.mp hv with hvΓ | hvW
      · exact Finset.disjoint_left.mp (disjoint_varsFormula_extVars Γ) hvΓ hvX
      · obtain ⟨C, hCW, hvC⟩ := mem_varsFormula.mp hvW
        obtain ⟨j, -, rfl | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩⟩ := mem_guardGER_W.mp hCW
        · obtain ⟨b, hb⟩ := mem_varsClause.mp hvC
          have hlt := lt_guardGERBase_of_mem_extVars hvX
          simp only [mem_insert, mem_singleton] at hb
          rcases hb with h | h
          · have := congrArg Prod.fst h; have := freshY_ge Γ j; omega
          · have := congrArg Prod.fst h; have := freshZ_ge Γ j; omega
        · obtain ⟨b, hb⟩ := mem_varsClause.mp hvC
          rcases mem_insert.mp hb with h | h
          · have := congrArg Prod.fst h; have := freshY_ge Γ j
            have := lt_guardGERBase_of_mem_extVars hvX; omega
          · exact Finset.disjoint_left.mp (disjoint_varsFormula_extVars Γ)
              (mem_varsFormula.mpr ⟨D, hD, mem_varsClause.mpr ⟨b, h⟩⟩) hvX
        · obtain ⟨b, hb⟩ := mem_varsClause.mp hvC
          rcases mem_insert.mp hb with h | h
          · have := congrArg Prod.fst h; have := freshZ_ge Γ j
            have := lt_guardGERBase_of_mem_extVars hvX; omega
          · exact Finset.disjoint_left.mp (disjoint_varsFormula_extVars Γ)
              (mem_varsFormula.mpr ⟨D, hD, mem_varsClause.mpr ⟨b, h⟩⟩) hvX
    have hbuild_bc : ∀ {steps : List (ℕ × Literal ℕ × Literal ℕ)} {Λ₀ : ClauseSet ℕ},
        IsCleanExtensionSeq Γ steps Λ₀ →
        (steps.map Prod.fst).toFinset ⊆ extVars Γ →
        ∃ cs : List (Finset (Literal ℕ)),
          cs.Nodup ∧ cs.toFinset = Λ₀ ∧
          ∀ (i : ℕ) (hi : i < cs.length), IsBlockedClause cs[i] (Γ' ∪ (cs.take i).toFinset) := by
      intro steps Λ₀ hcl hsubX
      induction hcl with
      | nil => exact ⟨[], List.nodup_nil, by simp, fun i hi => by simp at hi⟩
      | @cons Λ₀ steps x p q hprev hfresh hp hq hpq ih =>
        have hsub_prev : (steps.map Prod.fst).toFinset ⊆ extVars Γ := fun v hv =>
          hsubX (by simp [List.mem_toFinset.mp hv])
        have hx_in_X : x ∈ extVars Γ := hsubX (by simp)
        obtain ⟨cs, hnd, hset, hbc⟩ := ih hsub_prev
        have hxp : x ≠ p.1 := fun h => hfresh (h ▸ hp)
        have hxq : x ≠ q.1 := fun h => hfresh (h ▸ hq)
        have hpq' : p ≠ q := fun h => hpq (congrArg Prod.fst h)
        have hpqn : p ≠ q.negate := fun h => hpq (by
          simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
        have hnt_ext := isNontautFormula_extensionClauses hxp hxq hpqn
        let C1 : Finset (Literal ℕ) := {(x, false), p}
        let C2 : Finset (Literal ℕ) := {(x, false), q}
        let C3 : Finset (Literal ℕ) := {(x, true), p.negate, q.negate}
        have hx_not_Λ₀ : x ∉ varsFormula Λ₀ := fun h =>
          hfresh (by rw [varsFormula_union]; exact mem_union_right _ h)
        have hx_not_Γ' : x ∉ varsFormula Γ' := fun h => hΓ'_vars x h hx_in_X
        have h12 : C1 ≠ C2 := by
          intro h
          have : p ∈ C2 := h ▸ by simp [C1]
          simp only [C2, mem_insert, mem_singleton] at this
          rcases this with h1 | h1
          · exact hxp (congrArg Prod.fst h1).symm
          · exact hpq' h1
        have h13 : C1 ≠ C3 := by
          intro h
          have : (x, false) ∈ C3 := h ▸ by simp [C1]
          simp only [C3, mem_insert, mem_singleton] at this
          rcases this with h1 | h1 | h1
          · simp at h1
          · exact hxp (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h1)
          · exact hxq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h1)
        have h23 : C2 ≠ C3 := by
          intro h
          have : (x, false) ∈ C3 := h ▸ by simp [C2]
          simp only [C3, mem_insert, mem_singleton] at this
          rcases this with h1 | h1 | h1
          · simp at h1
          · exact hxp (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h1)
          · exact hxq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h1)
        have hnot_in_cs : ∀ C ∈ ([C1, C2, C3] : List (Finset (Literal ℕ))), C ∉ cs := by
          intro C hC hCcs
          have hCΛ₀ : C ∈ Λ₀ := hset ▸ List.mem_toFinset.mpr hCcs
          have hxC : x ∈ varsClause C := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl | rfl
            · exact mem_varsClause.mpr ⟨false, by simp [C1]⟩
            · exact mem_varsClause.mpr ⟨false, by simp [C2]⟩
            · exact mem_varsClause.mpr ⟨true, by simp [C3]⟩
          exact hx_not_Λ₀ (mem_varsFormula.mpr ⟨C, hCΛ₀, hxC⟩)
        refine ⟨cs ++ [C1, C2, C3], ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd, by simp [h12, h13, h23], fun a ha b hb hab =>
            hnot_in_cs b hb (hab ▸ ha)⟩
        · ext D
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            mem_union, mem_insert, mem_singleton, mem_extensionClauses, hset, C1, C2, C3]
        · intro i hi
          by_cases hlt : i < cs.length
          · rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
            exact hbc i hlt
          · have hi_cases : i = cs.length ∨ i = cs.length + 1 ∨ i = cs.length + 2 := by
              simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
            rcases hi_cases with rfl | rfl | rfl
            · have hget : (cs ++ [C1, C2, C3])[cs.length]'hi = C1 := by simp
              have htake : (cs ++ [C1, C2, C3]).take cs.length = cs := by simp
              rw [hget, htake]
              refine isBlockedClause_iff.mpr ⟨(x, false), isBC_iff.mpr
                ⟨isNontautFormula_iff.mp hnt_ext C1 (mem_extensionClauses.mpr (Or.inl rfl)),
                 by simp [C1], fun D hD hxt => ?_⟩⟩
              rcases mem_union.mp hD with hDΓ' | hDcs
              · exact absurd (mem_varsFormula.mpr ⟨D, hDΓ', mem_varsClause.mpr ⟨true, hxt⟩⟩)
                  hx_not_Γ'
              · exact absurd (mem_varsFormula.mpr ⟨D, hset ▸ hDcs, mem_varsClause.mpr ⟨true, hxt⟩⟩)
                  hx_not_Λ₀
            · have hget : (cs ++ [C1, C2, C3])[cs.length + 1]'hi = C2 := by
                rw [List.getElem_append_right (by omega)]; simp
              have htake : (cs ++ [C1, C2, C3]).take (cs.length + 1) = cs ++ [C1] := by
                rw [List.take_append]
                simp
              rw [hget, htake]
              refine isBlockedClause_iff.mpr ⟨(x, false), isBC_iff.mpr
                ⟨isNontautFormula_iff.mp hnt_ext C2
                  (mem_extensionClauses.mpr (Or.inr (Or.inl rfl))),
                 by simp [C2], fun D hD hxt => ?_⟩⟩
              rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                insert_empty_eq] at hD
              rcases mem_union.mp hD with hDΓ' | hDrest
              · exact absurd (mem_varsFormula.mpr ⟨D, hDΓ', mem_varsClause.mpr ⟨true, hxt⟩⟩)
                  hx_not_Γ'
              · rcases mem_union.mp hDrest with hDcs | hDC1
                · exact absurd (mem_varsFormula.mpr ⟨D, hset ▸ hDcs,
                    mem_varsClause.mpr ⟨true, hxt⟩⟩) hx_not_Λ₀
                · have hDeq : D = C1 := mem_singleton.mp hDC1
                  subst hDeq
                  simp only [C1, mem_insert, mem_singleton] at hxt
                  rcases hxt with h | h
                  · simp [Std.Sat.Literal.negate] at h
                  · exact absurd (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h) hxp
            · have hget : (cs ++ [C1, C2, C3])[cs.length + 2]'hi = C3 := by
                rw [List.getElem_append_right (by omega)]; simp
              have htake : (cs ++ [C1, C2, C3]).take (cs.length + 2) = cs ++ [C1, C2] := by
                rw [List.take_append]
                simp
              rw [hget, htake]
              refine isBlockedClause_iff.mpr ⟨(x, true), isBC_iff.mpr
                ⟨isNontautFormula_iff.mp hnt_ext C3
                  (mem_extensionClauses.mpr (Or.inr (Or.inr rfl))),
                 by simp [C3], fun D hD hxf => ?_⟩⟩
              have hC3er : C3.erase (x, true) = {p.negate, q.negate} :=
                Finset.erase_insert fun hmem => by
                  simp only [mem_insert, mem_singleton] at hmem
                  rcases hmem with h | h
                  · exact hxp (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
                  · exact hxq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
              rw [hC3er]
              rw [List.toFinset_append, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil,
                insert_empty_eq] at hD
              rcases mem_union.mp hD with hDΓ' | hDrest
              · exact absurd (mem_varsFormula.mpr ⟨D, hDΓ', mem_varsClause.mpr ⟨false, hxf⟩⟩)
                  hx_not_Γ'
              · rcases mem_union.mp hDrest with hDcs | hDC12
                · exact absurd (mem_varsFormula.mpr ⟨D, hset ▸ hDcs,
                    mem_varsClause.mpr ⟨false, hxf⟩⟩) hx_not_Λ₀
                · simp only [mem_insert, mem_singleton] at hDC12
                  rcases hDC12 with rfl | rfl
                  · have hC1er : C1.erase (x, false) = {p} := Finset.erase_insert
                      (by intro h; exact hxp (congrArg Prod.fst (mem_singleton.mp h)))
                    rw [show Std.Sat.Literal.negate (x, true) = (x, false) from rfl, hC1er]
                    exact isTautology_iff.mpr ⟨p, mem_union_right _ (mem_singleton_self p),
                      mem_union_left _ (mem_insert_self _ _)⟩
                  · have hC2er : C2.erase (x, false) = {q} := Finset.erase_insert
                      (by intro h; exact hxq (congrArg Prod.fst (mem_singleton.mp h)))
                    rw [show Std.Sat.Literal.negate (x, true) = (x, false) from rfl, hC2er]
                    exact isTautology_iff.mpr ⟨q, mem_union_right _ (mem_singleton_self q),
                      mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))⟩
    obtain ⟨extCs, hextNd, hextSet, hextBC⟩ := hbuild_bc hclean (by rw [extVars_eq])
    let vList := (guardGER_V m Γ).toList
    have hvList_nd : vList.Nodup := Finset.nodup_toList _
    have hvList_set : vList.toFinset = guardGER_V m Γ := by ext C; simp [vList]
    have hdisj_V_Λ : Disjoint (guardGER_V m Γ) Λ := by
      rw [Finset.disjoint_left]
      intro C hCV hCΛ
      obtain ⟨x, _, j, _, b, rfl⟩ := mem_guardGER_V.mp hCV
      have hlt := lt_guardGERBase_of_mem (v := freshY Γ j)
        (mem_varsFormula.mpr ⟨_, mem_union_right _ hCΛ,
          mem_varsClause.mpr ⟨true, by simp⟩⟩)
      have := freshY_ge Γ j; omega
    have hdisj_V_Γ' : Disjoint (guardGER_V m Γ) Γ' := by
      rw [Finset.disjoint_left]
      intro C hCV hCΓ'
      obtain ⟨x, hx, j, _, b, rfl⟩ := mem_guardGER_V.mp hCV
      exact hΓ'_vars x (mem_varsFormula.mpr ⟨_, hCΓ', mem_varsClause.mpr ⟨b, by simp⟩⟩) hx
    have hsdiff_eq : guardGER m Γ \ Γ' = guardGER_V m Γ := by
      ext C
      simp only [guardGER, Γ', mem_sdiff, mem_union]
      constructor
      · rintro ⟨(hΓ | hV) | hW, hnot⟩
        · exact absurd (Or.inl hΓ) hnot
        · exact hV
        · exact absurd (Or.inr hW) hnot
      · intro hV
        exact ⟨Or.inl (Or.inr hV), fun h => Finset.disjoint_left.mp hdisj_V_Γ' hV (mem_union.mpr h)⟩
    have hblocked_ext : IsBlockedExtension (guardGER m Γ) Λ := by
      rw [isBlockedExtension_iff]
      refine ⟨Γ', hΓ'_sub, extCs ++ vList, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hextNd, hvList_nd, fun a ha b hb hab => ?_⟩
        subst hab
        exact Finset.disjoint_right.mp hdisj_V_Λ (hextSet ▸ List.mem_toFinset.mpr ha)
          (hvList_set ▸ List.mem_toFinset.mpr hb)
      · rw [List.toFinset_append, hextSet, hvList_set, hsdiff_eq]
      · intro i hi
        by_cases hlt : i < extCs.length
        · rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
          exact hextBC i hlt
        · have hVmem : (extCs ++ vList)[i] ∈ guardGER_V m Γ := by
            rw [List.getElem_append_right (by omega)]
            exact hvList_set ▸ List.mem_toFinset.mpr (List.getElem_mem (by
              simp only [List.length_append] at hi; omega))
          obtain ⟨x, hx, j, hj, b, hCeq⟩ := mem_guardGER_V.mp hVmem
          rw [← hCeq]
          have hlt_x := lt_guardGERBase_of_mem_extVars hx
          have hy := freshY_ge Γ j
          have hz := freshZ_ge Γ j
          have hyz := freshY_ne_freshZ Γ j j
          have hntC : IsNontaut ({(x, b), (freshY Γ j, true), (freshZ Γ j, false)} :
              Finset (Literal ℕ)) := by
            rw [isNontaut_iff]
            intro l hl hln
            simp only [mem_insert, mem_singleton] at hl hln
            rcases hl with rfl | rfl | rfl <;> rcases hln with h | h | h
            · cases b <;> simp [Std.Sat.Literal.negate] at h
            · have := congrArg Prod.fst h; simp only [Std.Sat.Literal.negate] at this; omega
            · have := congrArg Prod.fst h; simp only [Std.Sat.Literal.negate] at this; omega
            · have := congrArg Prod.fst h; simp only [Std.Sat.Literal.negate] at this; omega
            · simp [Std.Sat.Literal.negate] at h
            · have := congrArg Prod.fst h
              simp only [Std.Sat.Literal.negate] at this; exact hyz this
            · have := congrArg Prod.fst h; simp only [Std.Sat.Literal.negate] at this; omega
            · have := congrArg Prod.fst h
              simp only [Std.Sat.Literal.negate] at this; exact hyz this.symm
            · simp [Std.Sat.Literal.negate] at h
          refine isBlockedClause_iff.mpr ⟨(freshY Γ j, true), isBC_iff.mpr
            ⟨hntC, by simp, fun D hD hyf => ?_⟩⟩
          change (freshY Γ j, false) ∈ D at hyf
          have hDin : D ∈ Γ ∪ guardGER_W m Γ ∪ Λ ∪ guardGER_V m Γ := by
            rcases mem_union.mp hD with h1 | h1
            · exact mem_union_left _ (mem_union_left _ h1)
            · rcases List.mem_append.mp (List.mem_of_mem_take (List.mem_toFinset.mp h1)) with
                  h2 | h2
              · exact mem_union_left _ (mem_union_right _ (hextSet ▸ List.mem_toFinset.mpr h2))
              · exact mem_union_right _ (hvList_set ▸ List.mem_toFinset.mpr h2)
          have hDeq : D = {(freshY Γ j, false), (freshZ Γ j, true)} := by
            rcases mem_union.mp hDin with h1 | hV
            · rcases mem_union.mp h1 with h2 | hΛ
              · rcases mem_union.mp h2 with hDΓ | hDW
                · have := lt_guardGERBase_of_mem_Γ (mem_varsFormula.mpr
                    ⟨D, hDΓ, mem_varsClause.mpr ⟨false, hyf⟩⟩)
                  omega
                · obtain ⟨j', -, rfl | ⟨E, hE, rfl⟩ | ⟨E, hE, rfl⟩⟩ := mem_guardGER_W.mp hDW
                  · simp only [mem_insert, mem_singleton] at hyf
                    rcases hyf with h | h
                    · have := freshY_inj (congrArg Prod.fst h); subst this; rfl
                    · exact absurd (congrArg Prod.fst h) (freshY_ne_freshZ Γ j j')
                  · rcases mem_insert.mp hyf with h | h
                    · simp at h
                    · have := lt_guardGERBase_of_mem_Γ (mem_varsFormula.mpr
                        ⟨E, hE, mem_varsClause.mpr ⟨false, h⟩⟩)
                      omega
                  · rcases mem_insert.mp hyf with h | h
                    · exact absurd (congrArg Prod.fst h) (freshY_ne_freshZ Γ j j')
                    · have := lt_guardGERBase_of_mem_Γ (mem_varsFormula.mpr
                        ⟨E, hE, mem_varsClause.mpr ⟨false, h⟩⟩)
                      omega
              · have := lt_guardGERBase_of_mem (mem_varsFormula.mpr
                  ⟨D, mem_union_right _ hΛ, mem_varsClause.mpr ⟨false, hyf⟩⟩)
                omega
            · obtain ⟨x', hx', j', -, b', rfl⟩ := mem_guardGER_V.mp hV
              simp only [mem_insert, mem_singleton] at hyf
              rcases hyf with h | h | h
              · have := lt_guardGERBase_of_mem_extVars hx'
                have := congrArg Prod.fst h; dsimp at this; omega
              · simp at h
              · exact absurd (congrArg Prod.fst h) (freshY_ne_freshZ Γ j j')
          subst hDeq
          refine isTautology_iff.mpr ⟨(freshZ Γ j, true), ?_, ?_⟩
          · refine mem_union_right _ (mem_erase.mpr ⟨?_, by simp⟩)
            intro h; exact freshY_ne_freshZ Γ j j (congrArg Prod.fst h).symm
          · refine mem_union_left _ (mem_erase.mpr ⟨?_, by simp [Std.Sat.Literal.negate]⟩)
            intro h; exact freshY_ne_freshZ Γ j j
              (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst h).symm)
    let Δ := guardGER_V m Γ ∪ guardGER_W m Γ
    have hunion_eq : (Γ ∪ Λ) ∪ Δ = guardGER m Γ ∪ Λ := by
      ext C; simp only [guardGER, Δ, mem_union]; tauto
    obtain ⟨pf', hres_lift, hpf'_len, hpf'_vars⟩ := hres.add_axioms (Δ := Δ)
    rw [hunion_eq] at hres_lift
    have hΛ_vars : varsFormula Λ ⊆ varsFormula (guardGER m Γ) := by
      rw [varsFormula_guardGER hm]
      intro v hv
      have h1 : v ∈ varsFormula (Γ ∪ Λ) := by rw [varsFormula_union]; exact mem_union_right _ hv
      rw [hclean.vars_eq, ← extVars_eq] at h1
      exact mem_union_left _ h1
    have hfold_vars :
        (minERResProof Γ).foldr (fun Ψ acc => varsFormula Ψ ∪ acc) ∅ ⊆ varsFormula (Γ ∪ Λ) := by
      have hsub_all : ∀ (xs : List (ClauseSet ℕ)),
          (∀ Ψ ∈ xs, varsFormula Ψ ⊆ varsFormula (Γ ∪ Λ)) →
          xs.foldr (fun Ψ acc => varsFormula Ψ ∪ acc) ∅ ⊆ varsFormula (Γ ∪ Λ) := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons A rest ih =>
          simp only [List.foldr_cons]
          exact union_subset (hxs A List.mem_cons_self)
            (ih fun Ψ hΨ => hxs Ψ (List.mem_cons_of_mem A hΨ))
      exact hsub_all _ fun Ψ hΨ => proofNoNewVars_iff.mp hres_vars Ψ hΨ
    have hpf_vars : ProofNoNewVars (guardGER m Γ) pf' := by
      rw [proofNoNewVars_iff]
      intro Φ hΦ v hv
      have hv' := hpf'_vars Φ hΦ hv
      rcases mem_union.mp hv' with hvΔ | hvRes
      · refine varsFormula_mono ?_ hvΔ
        intro C hC
        simp only [guardGER, Δ, mem_union] at hC ⊢
        tauto
      · have h1 := hfold_vars hvRes
        rw [hclean.vars_eq, ← extVars_eq] at h1
        rw [varsFormula_guardGER hm]
        exact mem_union_left _ h1
    have hGER : IsGERNoNewVarProof (guardGER m Γ) Λ pf' :=
      isGERNoNewVarProof_iff.mpr
        ⟨isGERProof_iff.mpr ⟨hblocked_ext, hres_lift⟩, hΛ_vars, hpf_vars⟩
    simpa [hpf'_len] using sizeGERNoNew_le_of_proof hGER

/-- Partial assignment `β'` extending a chosen vector `s : Fin m → Bool` (`main.tex:1276-1277`):
sets `β'(y_j) = β'(z_j) = s j` for every `j < m`, and leaves all other variables unassigned. -/
noncomputable def betaPrime (Γ : ClauseSet ℕ) (m : ℕ) (s : Fin m → Bool) : PartialAssign ℕ :=
  fun v =>
    if v ∈ guardGERAuxVars m Γ then
      let j := (v - guardGERBase Γ) / 2
      if hj : j < m then some (s ⟨j, hj⟩) else none
    else none

private lemma betaPrime_freshY {Γ : ClauseSet ℕ} {m : ℕ} (s : Fin m → Bool) (j : Fin m) :
    betaPrime Γ m s (freshY Γ j.val) = some (s j) := by
  have hmem : freshY Γ j.val ∈ guardGERAuxVars m Γ :=
    mem_union_left _ (mem_image.mpr ⟨j.val, mem_range.mpr j.isLt, rfl⟩)
  have hdiv : (freshY Γ j.val - guardGERBase Γ) / 2 = j.val := by
    unfold freshY; omega
  simp only [betaPrime, hmem, ↓reduceIte, ↓reduceDIte, hdiv, j.isLt]

private lemma betaPrime_freshZ {Γ : ClauseSet ℕ} {m : ℕ} (s : Fin m → Bool) (j : Fin m) :
    betaPrime Γ m s (freshZ Γ j.val) = some (s j) := by
  have hmem : freshZ Γ j.val ∈ guardGERAuxVars m Γ :=
    mem_union_right _ (mem_image.mpr ⟨j.val, mem_range.mpr j.isLt, rfl⟩)
  have hdiv : (freshZ Γ j.val - guardGERBase Γ) / 2 = j.val := by
    unfold freshZ; omega
  simp only [betaPrime, hmem, ↓reduceIte, ↓reduceDIte, hdiv, j.isLt]

private lemma betaPrime_of_not_mem {Γ : ClauseSet ℕ} {m : ℕ} (s : Fin m → Bool) {v : ℕ}
    (hv : v ∉ guardGERAuxVars m Γ) : betaPrime Γ m s v = none := by
  simp only [betaPrime, hv, ↓reduceIte]

/-- **Claim `thm:beta'-satisfies-XU-SBCs`** (`main.tex:1279-1285`):
Given an unsatisfiable nontautological formula `Γ`, `m ≥ 1`, and a set `S` of fewer than `2^m`
clauses, there exists `s : Fin m → Bool` (defining `β' = betaPrime Γ m s`) such that for every
clause `C ∈ S` that is set-blocked for some `L ⊆ C` with respect to `ℐ_m(Γ)`, if some variable
from `X ∪ U` occurs in `L`, then `β'` satisfies `C`. -/
theorem beta'_satisfies_xu_sbcs {Γ : ClauseSet ℕ} (hΓ : IsNontautFormula Γ)
    (hunsat : ¬ FormulaSat Γ) {m : ℕ} {S : ClauseSet ℕ} (hScard : S.card < 2 ^ m) :
    ∃ s : Fin m → Bool,
      ∀ C ∈ S, ∀ L, IsSBC C L (guardGER m Γ) →
        ¬ Disjoint (varsClause L) (extVars Γ ∪ guardGERAuxVars m Γ) →
        SatisfiesClause (betaPrime Γ m s) C := by
  let pickVec (C : Finset (Literal ℕ)) : Fin m → Bool :=
    fun j => decide ((freshY Γ j.val, false) ∈ C)
  let Δ : Finset (Fin m → Bool) := S.image pickVec
  have hΔlt : Δ.card < (univ : Finset (Fin m → Bool)).card := by
    have h1 : Δ.card ≤ S.card := Finset.card_image_le
    have h2 : (univ : Finset (Fin m → Bool)).card = 2 ^ m := by
      rw [Finset.card_univ, Fintype.card_pi]; simp
    omega
  obtain ⟨s, -, hs_not_Δ⟩ := Finset.exists_mem_notMem_of_card_lt_card hΔlt
  refine ⟨s, fun C hC L hSBC hnotDisj => ?_⟩
  have hnt_I : IsNontautFormula (guardGER m Γ) := isNontautFormula_guardGER hΓ
  obtain ⟨hCnt, -, hLC, -⟩ := isSBC_iff.mp hSBC
  have hno_yf : ∀ j : Fin m, (freshY Γ j.val, false) ∉ L := by
    intro j hyf
    have hsub : Γ ⊆ proj (freshY Γ j.val, true) (guardGER m Γ) := by
      intro D hD
      have hnotD : (freshY Γ j.val, true) ∉ D := fun h => by
        have := lt_guardGERBase_of_mem_Γ (mem_varsFormula.mpr ⟨D, hD, mem_varsClause.mpr ⟨true, h⟩⟩)
        have := freshY_ge Γ j.val; omega
      exact mem_proj.mpr ⟨insert (freshY Γ j.val, true) D,
        mem_union_right _ (mem_guardGER_W.mpr ⟨j.val, j.isLt, Or.inr (Or.inl ⟨D, hD, rfl⟩)⟩),
        mem_insert_self _ _, Finset.erase_insert hnotD⟩
    exact hSBC.not_mem_of_unsat_proj hnt_I
      (fun hsat => hunsat (let ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
        formulaSat_iff.mpr ⟨σ, fun D hD => hσ D (hsub hD)⟩)) hyf
  have hno_zt : ∀ j : Fin m, (freshZ Γ j.val, true) ∉ L := by
    intro j hzt
    have hsub : Γ ⊆ proj (freshZ Γ j.val, false) (guardGER m Γ) := by
      intro D hD
      have hnotD : (freshZ Γ j.val, false) ∉ D := fun h => by
        have := lt_guardGERBase_of_mem_Γ
          (mem_varsFormula.mpr ⟨D, hD, mem_varsClause.mpr ⟨false, h⟩⟩)
        have := freshZ_ge Γ j.val; omega
      exact mem_proj.mpr ⟨insert (freshZ Γ j.val, false) D,
        mem_union_right _ (mem_guardGER_W.mpr ⟨j.val, j.isLt, Or.inr (Or.inr ⟨D, hD, rfl⟩)⟩),
        mem_insert_self _ _, Finset.erase_insert hnotD⟩
    exact hSBC.not_mem_of_unsat_proj hnt_I
      (fun hsat => hunsat (let ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
        formulaSat_iff.mpr ⟨σ, fun D hD => hσ D (hsub hD)⟩)) hzt
  by_cases hLU : Disjoint (varsClause L) (guardGERAuxVars m Γ)
  · have hLX : ¬ Disjoint (varsClause L) (extVars Γ) := fun hd =>
      hnotDisj (Finset.disjoint_union_right.mpr ⟨hd, hLU⟩)
    rw [Finset.not_disjoint_iff] at hLX
    obtain ⟨x, hxL, hxX⟩ := hLX
    obtain ⟨b, hxbL⟩ := mem_varsClause.mp hxL
    have hfor_j : ∀ j : Fin m,
        (freshY Γ j.val, false) ∈ C ∨ (freshZ Γ j.val, true) ∈ C := by
      intro j
      have hproj_mem : ({(freshY Γ j.val, true), (freshZ Γ j.val, false)} : Finset (Literal ℕ)) ∈
          proj (Std.Sat.Literal.negate (x, b)) (guardGER m Γ) := by
        have hVmem : ({(x, !b), (freshY Γ j.val, true), (freshZ Γ j.val, false)} :
            Finset (Literal ℕ)) ∈ guardGER m Γ :=
          mem_union_left _ (mem_union_right _
            (mem_guardGER_V.mpr ⟨x, hxX, j.val, j.isLt, !b, rfl⟩))
        have hnot_x : (x, !b) ∉ ({(freshY Γ j.val, true), (freshZ Γ j.val, false)} :
            Finset (Literal ℕ)) := by
          intro hmem
          have hlt := lt_guardGERBase_of_mem_extVars hxX
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h
          · have := congrArg Prod.fst h; have := freshY_ge Γ j.val; omega
          · have := congrArg Prod.fst h; have := freshZ_ge Γ j.val; omega
        exact mem_proj.mpr ⟨_, hVmem, by simp [Std.Sat.Literal.negate],
          by simpa [Std.Sat.Literal.negate] using Finset.erase_insert hnot_x⟩
      have hsat_p := hSBC.satisfiesFormula_proj hnt_I hxbL
      obtain ⟨l, hl, hlsat⟩ := satisfiesClause_iff.mp (satisfiesFormula_iff.mp hsat_p _ hproj_mem)
      simp only [mem_insert, mem_singleton] at hl
      have hlnotL : l ∉ L := fun hlL => by
        have hvU : l.1 ∈ guardGERAuxVars m Γ := by
          rcases hl with rfl | rfl
          · exact mem_union_left _ (mem_image.mpr ⟨j.val, mem_range.mpr j.isLt, rfl⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨j.val, mem_range.mpr j.isLt, rfl⟩)
        exact Finset.disjoint_left.mp hLU (mem_varsClause.mpr ⟨l.2, hlL⟩) hvU
      have hln_in_C : l.negate ∈ C := by
        rw [satisfiesLit_sbcAssign_iff hCnt hLC] at hlsat
        rcases hlsat with h | h
        · exact absurd h hlnotL
        · exact (mem_sdiff.mp h).1
      rcases hl with rfl | rfl
      · exact Or.inl hln_in_C
      · exact Or.inr hln_in_C
    have hne_s : pickVec C ≠ s := fun heq =>
      hs_not_Δ (mem_image.mpr ⟨C, hC, heq⟩)
    have hex_j : ∃ j : Fin m, pickVec C j ≠ s j := by
      by_contra hall
      push Not at hall
      exact hne_s (funext hall)
    obtain ⟨j, hjne⟩ := hex_j
    cases hsj : s j
    · have hpick : pickVec C j = true := by
        cases h : pickVec C j
        · exact absurd (h.trans hsj.symm) hjne
        · rfl
      have hyfC : (freshY Γ j.val, false) ∈ C := of_decide_eq_true hpick
      exact satisfiesClause_iff.mpr ⟨(freshY Γ j.val, false), hyfC,
        satisfiesLit_iff.mpr (by rw [betaPrime_freshY, hsj])⟩
    · have hpick : pickVec C j = false := by
        cases h : pickVec C j
        · rfl
        · exact absurd (h.trans hsj.symm) hjne
      have hnot_yf : (freshY Γ j.val, false) ∉ C := by
        intro h; have : pickVec C j = true := decide_eq_true h; rw [this] at hpick; cases hpick
      have hztC : (freshZ Γ j.val, true) ∈ C := (hfor_j j).resolve_left hnot_yf
      exact satisfiesClause_iff.mpr ⟨(freshZ Γ j.val, true), hztC,
        satisfiesLit_iff.mpr (by rw [betaPrime_freshZ, hsj])⟩
  · rw [Finset.not_disjoint_iff] at hLU
    obtain ⟨u, huL, huU⟩ := hLU
    simp only [guardGERAuxVars, mem_union, mem_image, mem_range] at huU
    rcases huU with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · let jf : Fin m := ⟨j, hj⟩
      obtain ⟨b, hbL⟩ := mem_varsClause.mp huL
      cases b
      · exact absurd hbL (hno_yf jf)
      · have hproj_mem : ({(freshZ Γ j, true)} : Finset (Literal ℕ)) ∈
            proj (freshY Γ j, false) (guardGER m Γ) := by
          refine mem_proj.mpr ⟨{(freshY Γ j, false), (freshZ Γ j, true)},
            mem_union_right _ (mem_guardGER_W.mpr ⟨j, hj, Or.inl rfl⟩), by simp, ?_⟩
          exact Finset.erase_insert (by
            intro h; exact freshY_ne_freshZ Γ j j (congrArg Prod.fst (mem_singleton.mp h)))
        have hsat_p := hSBC.satisfiesFormula_proj hnt_I hbL
        obtain ⟨l, hl, hlsat⟩ :=
          satisfiesClause_iff.mp (satisfiesFormula_iff.mp hsat_p _ hproj_mem)
        have hleq : l = (freshZ Γ j, true) := mem_singleton.mp hl
        subst hleq
        rw [satisfiesLit_sbcAssign_iff hCnt hLC] at hlsat
        have hzfC : (freshZ Γ j, false) ∈ C := by
          rcases hlsat with h | h
          · exact absurd h (hno_zt jf)
          · exact (mem_sdiff.mp h).1
        cases hsj : s jf
        · exact satisfiesClause_iff.mpr ⟨(freshZ Γ j, false), hzfC,
            satisfiesLit_iff.mpr (by rw [betaPrime_freshZ s jf, hsj])⟩
        · exact satisfiesClause_iff.mpr ⟨(freshY Γ j, true), hLC hbL,
            satisfiesLit_iff.mpr (by rw [betaPrime_freshY s jf, hsj])⟩
    · let jf : Fin m := ⟨j, hj⟩
      obtain ⟨b, hbL⟩ := mem_varsClause.mp huL
      cases b
      · have hproj_mem : ({(freshY Γ j, false)} : Finset (Literal ℕ)) ∈
            proj (freshZ Γ j, true) (guardGER m Γ) := by
          refine mem_proj.mpr ⟨{(freshY Γ j, false), (freshZ Γ j, true)},
            mem_union_right _ (mem_guardGER_W.mpr ⟨j, hj, Or.inl rfl⟩), by simp, ?_⟩
          ext l
          simp only [mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl⟩
            · rfl
            · exact absurd rfl hne
          · rintro rfl
            exact ⟨fun h => freshY_ne_freshZ Γ j j (congrArg Prod.fst h), Or.inl rfl⟩
        have hsat_p := hSBC.satisfiesFormula_proj hnt_I hbL
        obtain ⟨l, hl, hlsat⟩ :=
          satisfiesClause_iff.mp (satisfiesFormula_iff.mp hsat_p _ hproj_mem)
        have hleq : l = (freshY Γ j, false) := mem_singleton.mp hl
        subst hleq
        rw [satisfiesLit_sbcAssign_iff hCnt hLC] at hlsat
        have hytC : (freshY Γ j, true) ∈ C := by
          rcases hlsat with h | h
          · exact absurd h (hno_yf jf)
          · exact (mem_sdiff.mp h).1
        cases hsj : s jf
        · exact satisfiesClause_iff.mpr ⟨(freshZ Γ j, false), hLC hbL,
            satisfiesLit_iff.mpr (by rw [betaPrime_freshZ s jf, hsj])⟩
        · exact satisfiesClause_iff.mpr ⟨(freshY Γ j, true), hytC,
            satisfiesLit_iff.mpr (by rw [betaPrime_freshY s jf, hsj])⟩
      · exact absurd hbL (hno_zt jf)

/-- **Lemma `thm:guarding-blocked-pair-hard-for-SBC`** (`main.tex:1198-1203`):
For every nontautological formula `Γ` and every `m ≥ 1`,
`min(2^m, size_{SBC⁻}(Γ)) ≤ size_{SBC⁻}(ℐ_m(Γ))`. -/
theorem guarding_blocked_pair_hard_for_sbc {Γ : ClauseSet ℕ} (hΓ : IsNontautFormula Γ)
    {m : ℕ} (hm : 1 ≤ m) :
    min ((2 ^ m : ℕ) : ℕ∞) (sizeSBCNoNew Γ) ≤ sizeSBCNoNew (guardGER m Γ) := by
  by_cases hsat : FormulaSat Γ
  · rw [sizeSBCNoNew_eq_top_of_sat (isNontautFormula_guardGER hΓ)
      ((formulaSat_guardGER_iff m Γ).mpr hsat)]
    exact le_top
  · refine le_sizeSBCNoNew_of_forall fun pf hpf => ?_
    obtain ⟨sbcCs, pfRes, hsbc, hsbc_vars, hres, -, hlen⟩ := wlog_sbc_preprocesses hpf
    by_cases hbig : 2 ^ m ≤ sbcCs.toFinset.card
    · have h1 : 2 ^ m ≤ pf.length := by
        have hcard_le : sbcCs.toFinset.card ≤ sbcCs.length := List.toFinset_card_le sbcCs
        omega
      exact (min_le_left _ _).trans (ENat.natCast_le_natCast.mpr h1)
    · push Not at hbig
      obtain ⟨s, hs_kill⟩ := beta'_satisfies_xu_sbcs hΓ hsat hbig
      let B := extVars Γ ∪ guardGERAuxVars m Γ
      let α : PartialAssign ℕ := fun v =>
        if v ∈ extVars Γ then some true
        else if v ∈ guardGERAuxVars m Γ then betaPrime Γ m s v
        else none
      have hα_ext : ∀ v ∈ guardGERAuxVars m Γ, α v = betaPrime Γ m s v := by
        intro v hvU
        have hnotX : v ∉ extVars Γ := fun hvX => by
          have hlt := lt_guardGERBase_of_mem_extVars hvX
          simp only [guardGERAuxVars, mem_union, mem_image, mem_range] at hvU
          rcases hvU with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
          · have := freshY_ge Γ j; omega
          · have := freshZ_ge Γ j; omega
        simp only [α, hnotX, hvU, ↓reduceIte]
      have hsupp : ∀ v, (α v).isSome ↔ v ∈ B := by
        intro v
        by_cases hvX : v ∈ extVars Γ
        · simp [α, B, hvX]
        · by_cases hvU : v ∈ guardGERAuxVars m Γ
          · simp only [α, B, hvX, hvU, ↓reduceIte, mem_union, or_true, iff_true]
            simp only [guardGERAuxVars, mem_union, mem_image, mem_range] at hvU
            rcases hvU with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
            · rw [betaPrime_freshY s ⟨j, hj⟩]; rfl
            · rw [betaPrime_freshZ s ⟨j, hj⟩]; rfl
          · simp [α, B, hvX, hvU]
      have hsat_of_betaPrime : ∀ C, SatisfiesClause (betaPrime Γ m s) C → SatisfiesClause α C := by
        intro C hsatC
        obtain ⟨l, hlC, hlsat⟩ := satisfiesClause_iff.mp hsatC
        rw [satisfiesLit_iff] at hlsat
        have hvU : l.1 ∈ guardGERAuxVars m Γ := by
          by_contra hnot
          rw [betaPrime_of_not_mem s hnot] at hlsat
          cases hlsat
        exact satisfiesClause_iff.mpr
          ⟨l, hlC, satisfiesLit_iff.mpr (by rw [hα_ext l.1 hvU]; exact hlsat)⟩
      have hrestrict_I : restrictFormula α (guardGER m Γ) = Γ := by
        ext C
        rw [mem_restrictFormula]
        constructor
        · rintro ⟨D, hDI, hunsatD, rfl⟩
          rcases mem_union.mp hDI with h1 | hDW
          · rcases mem_union.mp h1 with hDΓ | hDV
            · have hDeq : restrictClause α D = D :=
                restrictClause_eq_self fun v hv => by
                  have hnotB : v ∉ B := Finset.disjoint_left.mp (disjoint_varsΓ_XU m Γ)
                    (mem_varsFormula.mpr ⟨D, hDΓ, hv⟩)
                  exact Option.not_isSome_iff_eq_none.mp fun hs => hnotB ((hsupp v).mp hs)
              rwa [hDeq]
            · obtain ⟨x, -, j, hj, b, rfl⟩ := mem_guardGER_V.mp hDV
              exfalso
              refine hunsatD (hsat_of_betaPrime _ ?_)
              cases hsj : s ⟨j, hj⟩
              · exact satisfiesClause_iff.mpr ⟨(freshZ Γ j, false), by simp,
                  satisfiesLit_iff.mpr (by rw [betaPrime_freshZ s ⟨j, hj⟩, hsj])⟩
              · exact satisfiesClause_iff.mpr ⟨(freshY Γ j, true), by simp,
                  satisfiesLit_iff.mpr (by rw [betaPrime_freshY s ⟨j, hj⟩, hsj])⟩
          · obtain ⟨j, hj, rfl | ⟨D₀, hD₀Γ, rfl⟩ | ⟨D₀, hD₀Γ, rfl⟩⟩ := mem_guardGER_W.mp hDW
            · exfalso
              refine hunsatD (hsat_of_betaPrime _ ?_)
              cases hsj : s ⟨j, hj⟩
              · exact satisfiesClause_iff.mpr ⟨(freshY Γ j, false), by simp,
                  satisfiesLit_iff.mpr (by rw [betaPrime_freshY s ⟨j, hj⟩, hsj])⟩
              · exact satisfiesClause_iff.mpr ⟨(freshZ Γ j, true), by simp,
                  satisfiesLit_iff.mpr (by rw [betaPrime_freshZ s ⟨j, hj⟩, hsj])⟩
            · cases hsj : s ⟨j, hj⟩
              · have hD₀eq : restrictClause α (insert (freshY Γ j, true) D₀) = D₀ := by
                  ext l
                  rw [mem_restrictClause]
                  constructor
                  · rintro ⟨hl, hne⟩
                    rcases mem_insert.mp hl with rfl | hlD₀
                    · rw [hα_ext _ (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩)),
                        betaPrime_freshY s ⟨j, hj⟩, hsj] at hne
                      simp at hne
                    · exact hlD₀
                  · intro hlD₀
                    have hnotB : l.1 ∉ B := Finset.disjoint_left.mp (disjoint_varsΓ_XU m Γ)
                      (mem_varsFormula.mpr ⟨D₀, hD₀Γ, mem_varsClause.mpr ⟨l.2, hlD₀⟩⟩)
                    have hnone : α l.1 = none :=
                      Option.not_isSome_iff_eq_none.mp fun hs => hnotB ((hsupp l.1).mp hs)
                    exact ⟨mem_insert_of_mem hlD₀, by simp [hnone]⟩
                rwa [hD₀eq]
              · exact absurd (hsat_of_betaPrime _ (satisfiesClause_iff.mpr
                  ⟨(freshY Γ j, true), mem_insert_self _ _,
                    satisfiesLit_iff.mpr (by rw [betaPrime_freshY s ⟨j, hj⟩, hsj])⟩)) hunsatD
            · cases hsj : s ⟨j, hj⟩
              · exact absurd (hsat_of_betaPrime _ (satisfiesClause_iff.mpr
                  ⟨(freshZ Γ j, false), mem_insert_self _ _,
                    satisfiesLit_iff.mpr (by rw [betaPrime_freshZ s ⟨j, hj⟩, hsj])⟩)) hunsatD
              · have hD₀eq : restrictClause α (insert (freshZ Γ j, false) D₀) = D₀ := by
                  ext l
                  rw [mem_restrictClause]
                  constructor
                  · rintro ⟨hl, hne⟩
                    rcases mem_insert.mp hl with rfl | hlD₀
                    · rw [hα_ext _ (mem_union_right _ (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩)),
                        betaPrime_freshZ s ⟨j, hj⟩, hsj] at hne
                      simp at hne
                    · exact hlD₀
                  · intro hlD₀
                    have hnotB : l.1 ∉ B := Finset.disjoint_left.mp (disjoint_varsΓ_XU m Γ)
                      (mem_varsFormula.mpr ⟨D₀, hD₀Γ, mem_varsClause.mpr ⟨l.2, hlD₀⟩⟩)
                    have hnone : α l.1 = none :=
                      Option.not_isSome_iff_eq_none.mp fun hs => hnotB ((hsupp l.1).mp hs)
                    exact ⟨mem_insert_of_mem hlD₀, by simp [hnone]⟩
                rwa [hD₀eq]
        · intro hCΓ
          have hunsatC : ¬ SatisfiesClause α C := fun hsatC => by
            obtain ⟨l, hlC, hlsat⟩ := satisfiesClause_iff.mp hsatC
            have hnotB : l.1 ∉ B := Finset.disjoint_left.mp (disjoint_varsΓ_XU m Γ)
              (mem_varsFormula.mpr ⟨C, hCΓ, mem_varsClause.mpr ⟨l.2, hlC⟩⟩)
            have hnone : α l.1 = none :=
              Option.not_isSome_iff_eq_none.mp fun hs => hnotB ((hsupp l.1).mp hs)
            rw [satisfiesLit_iff, hnone] at hlsat
            cases hlsat
          have hCeq : restrictClause α C = C :=
            restrictClause_eq_self fun v hv => by
              have hnotB : v ∉ B := Finset.disjoint_left.mp (disjoint_varsΓ_XU m Γ)
                (mem_varsFormula.mpr ⟨C, hCΓ, hv⟩)
              exact Option.not_isSome_iff_eq_none.mp fun hs => hnotB ((hsupp v).mp hs)
          exact ⟨C, subset_union_left (subset_union_left hCΓ), hunsatC, hCeq⟩
      have hL_good : ∀ (i : ℕ) (hi : i < sbcCs.length), ¬ SatisfiesClause α sbcCs[i] →
          ∃ L, IsSBC sbcCs[i] L (guardGER m Γ ∪ (sbcCs.take i).toFinset) ∧
            Disjoint (varsClause L) B := by
        intro i hi hunsat_i
        obtain ⟨L, hSBC⟩ := isSBCClause_iff.mp (isClauseDerivation_iff.mp hsbc i hi)
        refine ⟨L, hSBC, ?_⟩
        by_contra hnotDisj
        have hsat_b := hs_kill sbcCs[i] (List.mem_toFinset.mpr (List.getElem_mem hi)) L
          (hSBC.anti subset_union_left) hnotDisj
        exact hunsat_i (hsat_of_betaPrime _ hsat_b)
      let sbcCs' := (sbcCs.filter fun C => decide (¬ SatisfiesClause α C)).map (restrictClause α)
      have hsbc' : IsClauseDerivation (fun Φ C => IsSBCClause C Φ) Γ sbcCs' :=
        restrict_sbc_derivation (subset_union_left.trans subset_union_left)
          (disjoint_varsΓ_XU m Γ) hsupp hL_good
      have hsbc'_set : sbcCs'.toFinset = restrictFormula α sbcCs.toFinset := by
        ext D
        simp only [sbcCs', List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
          mem_restrictFormula]
        constructor
        · rintro ⟨C, ⟨hC, hunsat⟩, rfl⟩; exact ⟨C, hC, hunsat, rfl⟩
        · rintro ⟨C, hC, hunsat, rfl⟩; exact ⟨C, ⟨hC, hunsat⟩, rfl⟩
      obtain ⟨pfRes', hpfRes', hlenRes', -⟩ := hres.restrict α
      rw [restrictFormula_union, hrestrict_I, ← hsbc'_set] at hpfRes'
      obtain ⟨pfRes'', hpfRes'', hlenRes'', hvarsRes''⟩ := hpfRes'.restrict_to_vars
      obtain ⟨resCs, hresEq, hresLen, hresDer, hresBot⟩ :=
        (isResProof_iff.mp hpfRes'').exists_trace
      have hsbc'_vars : ∀ C' ∈ sbcCs', varsClause C' ⊆ varsFormula Γ := by
        intro C' hC' v hv
        obtain ⟨C, hCfilt, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨hCmem, hdec⟩ := List.mem_filter.mp hCfilt
        have hCunsat : ¬ SatisfiesClause α C := of_decide_eq_true hdec
        have hv_in : v ∈ varsFormula (guardGER m Γ) :=
          hsbc_vars C hCmem (varsClause_mono (restrictClause_subset α C) hv)
        rw [varsFormula_guardGER hm, union_assoc] at hv_in
        rcases mem_union.mp hv_in with h | hvB
        · exact h
        · exfalso
          obtain ⟨b, hvb⟩ := mem_varsClause.mp hv
          obtain ⟨hvbC, hne⟩ := mem_restrictClause.mp hvb
          obtain ⟨b', hαv⟩ := Option.isSome_iff_exists.mp ((hsupp v).mpr hvB)
          cases b <;> cases b'
          · exact hCunsat (satisfiesClause_iff.mpr
              ⟨(v, false), hvbC, satisfiesLit_iff.mpr hαv⟩)
          · simp [hαv] at hne
          · simp [hαv] at hne
          · exact hCunsat (satisfiesClause_iff.mpr
              ⟨(v, true), hvbC, satisfiesLit_iff.mpr hαv⟩)
      let pf' := traceOfClauses Γ (sbcCs' ++ resCs)
      have hSBC_all : IsSBCProof Γ pf' := by
        have hd1 : IsClauseDerivation IsSBCStep Γ sbcCs' :=
          hsbc'.mono_step fun _ _ h => isSBCStep_iff.mpr (Or.inr h)
        have hd2 : IsClauseDerivation IsSBCStep (Γ ∪ sbcCs'.toFinset) resCs :=
          hresDer.mono_step fun _ _ h => isSBCStep_iff.mpr (Or.inl h)
        have hbot' : (∅ : Finset (Literal ℕ)) ∈ Γ ∪ (sbcCs' ++ resCs).toFinset := by
          simpa [List.toFinset_append, union_assoc] using hresBot
        exact isSBCProof_iff.mpr (isClauseProof_traceOfClauses (hd1.append hd2) hbot')
      have hNoNew : ProofNoNewVars Γ pf' := by
        rw [proofNoNewVars_iff]
        intro Φ hΦ v hv
        obtain ⟨i, -, rfl⟩ := mem_traceOfClauses_iff.mp hΦ
        obtain ⟨C, hC, hvC⟩ := mem_varsFormula.mp hv
        rcases mem_union.mp hC with hCΓ | hCtake
        · exact mem_varsFormula.mpr ⟨C, hCΓ, hvC⟩
        · rcases List.mem_append.mp (List.mem_of_mem_take (List.mem_toFinset.mp hCtake)) with
              hCsbc | hCres
          · exact hsbc'_vars C hCsbc hvC
          · have hΦlast : (Γ ∪ sbcCs'.toFinset) ∪ resCs.toFinset ∈ pfRes'' := by
              rw [hresEq]
              exact mem_traceOfClauses_iff.mpr ⟨resCs.length, le_rfl, by simp⟩
            have hv_in : v ∈ varsFormula (Γ ∪ sbcCs'.toFinset) :=
              proofNoNewVars_iff.mp hvarsRes'' _ hΦlast
                (mem_varsFormula.mpr
                  ⟨C, mem_union_right _ (List.mem_toFinset.mpr hCres), hvC⟩)
            rw [varsFormula_union] at hv_in
            rcases mem_union.mp hv_in with h | h
            · exact h
            · obtain ⟨D, hD, hvD⟩ := mem_varsFormula.mp h
              exact hsbc'_vars D (List.mem_toFinset.mp hD) hvD
      have hlen' : pf'.length ≤ pf.length := by
        have hsbc'_len : sbcCs'.length ≤ sbcCs.length := by
          rw [List.length_map]
          exact List.length_filter_le _ _
        rw [traceOfClauses_length, List.length_append]
        omega
      exact (min_le_right _ _).trans
        ((sizeSBCNoNew_le_of_proof (isSBCNoNewVarProof_iff.mpr ⟨hSBC_all, hNoNew⟩)).trans
          (ENat.natCast_le_natCast.mpr hlen'))

/-- **Theorem `thm:separation-GER-from-SBC`** (`main.tex:1390-1396`):
For every `n ≥ 2`, `𝒦(BPHP_n) = ℐ_{m(BPHP_n)}(BPHP_n)` is an unsatisfiable formula of polynomial
size (`≤ 48 * n^4` variables and `≤ 300 * n^6` clauses) that admits `GER⁻` proofs of size
`≤ 40 * n^4` while requiring `SBC⁻` proofs of size at least `2^(n / 128)`. -/
theorem separation_ger_from_sbc {n : ℕ} (hn : 2 ≤ n) :
    ¬ FormulaSat (guardGERAuto (bphp n)) ∧
    (varsFormula (guardGERAuto (bphp n))).card ≤ 48 * n ^ 4 ∧
    (guardGERAuto (bphp n)).card ≤ 300 * n ^ 6 ∧
    sizeGERNoNew (guardGERAuto (bphp n)) ≤ ((40 * n ^ 4 : ℕ) : ℕ∞) ∧
    ((2 ^ (n / 128) : ℕ) : ℕ∞) ≤ sizeSBCNoNew (guardGERAuto (bphp n)) := by
  obtain ⟨hunsat, hvars, hcards, hsbc_lb⟩ := sbc_lower_bound_bphp hn
  have hER := sizeER_bphp_le hn
  have hXcard : (extVars (bphp n)).card ≤ 40 * n ^ 4 := card_extVars_le_sizeER hER
  set m := guardGERParam (bphp n)
  have hsbc_ub : sizeSBCNoNew (bphp n) ≤ ((2 ^ ((varsFormula (bphp n)).card + 1) : ℕ) : ℕ∞) :=
    sizeSBCNoNew_le_two_pow_vars hunsat
  have hsbc_ne_top : sizeSBCNoNew (bphp n) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hsbc_ub
  have hsbc_coe : ((sizeSBCNoNew (bphp n)).toNat : ℕ∞) = sizeSBCNoNew (bphp n) :=
    ENat.natCast_toNat hsbc_ne_top
  have hsbc_ge2 : 2 ≤ (sizeSBCNoNew (bphp n)).toNat := by
    have h2 : ((2 : ℕ) : ℕ∞) ≤ sizeSBCNoNew (bphp n) := by
      refine le_sizeSBCNoNew_of_forall fun pf hpf => ?_
      rw [ENat.natCast_le_natCast]
      obtain ⟨hne, hhead, hlast, -⟩ :=
        isClauseProof_iff.mp (isSBCProof_iff.mp (isSBCNoNewVarProof_iff.mp hpf).1)
      by_contra hlt2
      have hlen1 : pf.length = 1 := by
        have := List.length_pos_of_ne_nil hne; omega
      obtain ⟨A, rfl⟩ := List.length_eq_one_iff.mp hlen1
      have hAeq : A = bphp n := by simpa using hhead
      have hbot : (∅ : Finset (Literal ℕ)) ∈ bphp n := by
        simpa [hAeq] using hlast
      rw [bphp_eq_bphpPow_log hn] at hbot
      have hlog : 1 ≤ Nat.log 2 n :=
        Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
      exact empty_notMem_bphpPow hlog hbot
    exact ENat.natCast_le_natCast.mp (h2.trans (le_of_eq hsbc_coe.symm))
  have hm1 : 1 ≤ m := by
    have h1 : 1 = Nat.clog 2 2 := by
      have := Nat.clog_pow (b := 2) 1 (by norm_num)
      simpa using this.symm
    rw [h1]
    exact Nat.clog_mono_right 2 hsbc_ge2
  have hm_le : m ≤ 3 * n ^ 2 := by
    have htoNat_le : (sizeSBCNoNew (bphp n)).toNat ≤ 2 ^ ((varsFormula (bphp n)).card + 1) :=
      ENat.natCast_le_natCast.mp (hsbc_coe.trans_le hsbc_ub)
    have h1 : m ≤ (varsFormula (bphp n)).card + 1 := by
      calc m = Nat.clog 2 (sizeSBCNoNew (bphp n)).toNat := rfl
        _ ≤ Nat.clog 2 (2 ^ ((varsFormula (bphp n)).card + 1)) := Nat.clog_mono_right 2 htoNat_le
        _ = (varsFormula (bphp n)).card + 1 := Nat.clog_pow 2 _ (by norm_num)
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
    omega
  have hsbc_le_pow : sizeSBCNoNew (bphp n) ≤ ((2 ^ m : ℕ) : ℕ∞) := by
    rw [← hsbc_coe]
    exact ENat.natCast_le_natCast.mpr (Nat.le_pow_clog (by norm_num) _)
  refine ⟨by rw [guardGERAuto, formulaSat_guardGER_iff]; exact hunsat, ?_, ?_, ?_, ?_⟩
  · rw [guardGERAuto, varsFormula_guardGER hm1]
    have h1 := Finset.card_union_le (varsFormula (bphp n) ∪ extVars (bphp n))
      (guardGERAuxVars m (bphp n))
    have h2 := Finset.card_union_le (varsFormula (bphp n)) (extVars (bphp n))
    have h3 : (guardGERAuxVars m (bphp n)).card ≤ 2 * m := by
      unfold guardGERAuxVars
      have hu := Finset.card_union_le ((Finset.range m).image (freshY (bphp n)))
        ((Finset.range m).image (freshZ (bphp n)))
      have ha : ((Finset.range m).image (freshY (bphp n))).card ≤ m :=
        Finset.card_image_le.trans (by simp)
      have hb : ((Finset.range m).image (freshZ (bphp n))).card ≤ m :=
        Finset.card_image_le.trans (by simp)
      omega
    have hn24 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · change (bphp n ∪ guardGER_V m (bphp n) ∪ guardGER_W m (bphp n)).card ≤ 300 * n ^ 6
    have h1 := Finset.card_union_le (bphp n ∪ guardGER_V m (bphp n)) (guardGER_W m (bphp n))
    have h2 := Finset.card_union_le (bphp n) (guardGER_V m (bphp n))
    have hVinner : ∀ x : ℕ, ∀ J : Finset ℕ,
        (J.biUnion fun j =>
          ({{(x, true), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)},
            {(x, false), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)}} :
            ClauseSet ℕ)).card ≤ 2 * J.card := by
      intro x J
      induction J using Finset.induction with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hj]
        have hu := Finset.card_union_le
          ({{(x, true), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)},
            {(x, false), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)}} : ClauseSet ℕ)
          (s.biUnion fun k =>
            {{(x, true), (freshY (bphp n) k, true), (freshZ (bphp n) k, false)},
             {(x, false), (freshY (bphp n) k, true), (freshZ (bphp n) k, false)}})
        have hc : ({{(x, true), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)},
            {(x, false), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)}} :
            ClauseSet ℕ).card ≤ 2 := Finset.card_le_two
        omega
    have hVouter : ∀ X : Finset ℕ,
        (X.biUnion fun x => (Finset.range m).biUnion fun j =>
          ({{(x, true), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)},
            {(x, false), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)}} :
            ClauseSet ℕ)).card ≤ 2 * X.card * m := by
      intro X
      induction X using Finset.induction with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hx]
        have hu := Finset.card_union_le
          ((Finset.range m).biUnion fun j =>
            ({{(x, true), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)},
              {(x, false), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)}} : ClauseSet ℕ))
          (s.biUnion fun y => (Finset.range m).biUnion fun j =>
            {{(y, true), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)},
             {(y, false), (freshY (bphp n) j, true), (freshZ (bphp n) j, false)}})
        have hi := (hVinner x (Finset.range m)).trans (by rw [Finset.card_range])
        have hmul_eq : 2 * (s.card + 1) * m = 2 * s.card * m + 2 * m := by ring
        omega
    have hVcard : (guardGER_V m (bphp n)).card ≤ 2 * (extVars (bphp n)).card * m :=
      hVouter (extVars (bphp n))
    have hWouter : ∀ J : Finset ℕ,
        (J.biUnion fun j =>
          {{(freshY (bphp n) j, false), (freshZ (bphp n) j, true)}} ∪
            clauseDisjLit (freshY (bphp n) j, true) (bphp n) ∪
            clauseDisjLit (freshZ (bphp n) j, false) (bphp n)).card ≤
        J.card * (1 + 2 * (bphp n).card) := by
      intro J
      induction J using Finset.induction with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hj]
        have hu0 := Finset.card_union_le
          ({{(freshY (bphp n) j, false), (freshZ (bphp n) j, true)}} ∪
            clauseDisjLit (freshY (bphp n) j, true) (bphp n) ∪
            clauseDisjLit (freshZ (bphp n) j, false) (bphp n))
          (s.biUnion fun k =>
            {{(freshY (bphp n) k, false), (freshZ (bphp n) k, true)}} ∪
              clauseDisjLit (freshY (bphp n) k, true) (bphp n) ∪
              clauseDisjLit (freshZ (bphp n) k, false) (bphp n))
        have hu1 := Finset.card_union_le
          ({{(freshY (bphp n) j, false), (freshZ (bphp n) j, true)}} ∪
            clauseDisjLit (freshY (bphp n) j, true) (bphp n))
          (clauseDisjLit (freshZ (bphp n) j, false) (bphp n))
        have hu2 := Finset.card_union_le
          ({{(freshY (bphp n) j, false), (freshZ (bphp n) j, true)}} : ClauseSet ℕ)
          (clauseDisjLit (freshY (bphp n) j, true) (bphp n))
        have h1s : ({{(freshY (bphp n) j, false), (freshZ (bphp n) j, true)}} :
            ClauseSet ℕ).card = 1 := card_singleton _
        have ha := card_clauseDisjLit_le (freshY (bphp n) j, true) (bphp n)
        have hb := card_clauseDisjLit_le (freshZ (bphp n) j, false) (bphp n)
        rw [Nat.add_mul, one_mul]
        omega
    have hWcard : (guardGER_W m (bphp n)).card ≤ m * (1 + 2 * (bphp n).card) := by
      simpa [guardGER_W, Finset.card_range] using hWouter (Finset.range m)
    have hVbound : 2 * (extVars (bphp n)).card * m ≤ 2 * (40 * n ^ 4) * (3 * n ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hXcard) hm_le
    have hWbound : m * (1 + 2 * (bphp n).card) ≤ (3 * n ^ 2) * (1 + 2 * (4 * n ^ 3)) :=
      Nat.mul_le_mul hm_le (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hcards) 1)
    have hVeq : 2 * (40 * n ^ 4) * (3 * n ^ 2) = 240 * n ^ 6 := by ring
    have hWeq : (3 * n ^ 2) * (1 + 2 * (4 * n ^ 3)) = 3 * n ^ 2 + 24 * n ^ 5 := by ring
    have hn26 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have hn36 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have hn56 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · exact (guarding_blocked_pair_easy_for_ger hm1).trans hER
  · have hmin : min ((2 ^ m : ℕ) : ℕ∞) (sizeSBCNoNew (bphp n)) = sizeSBCNoNew (bphp n) :=
      min_eq_right hsbc_le_pow
    exact hsbc_lb.trans (hmin ▸ guarding_blocked_pair_hard_for_sbc (isNontautFormula_bphp n) hm1)

/-- **Theorem 3 (`thm:GER-from-SBC`, `main.tex:394-398`)**:
There exists a sequence of unsatisfiable formulas `{Δ_n}_{n ≥ 1}` of polynomial size that admit
polynomial-size `GER⁻` proofs (`≤ 40 * (max 2 n)^4`) while requiring exponential-size `SBC⁻`
proofs (`≥ 2^(n / 128)`). -/
theorem ger_separated_from_sbc :
    ∃ Δ : ℕ → ClauseSet ℕ, ∀ n ≥ 1,
      ¬ FormulaSat (Δ n) ∧
      (varsFormula (Δ n)).card ≤ 48 * (max 2 n) ^ 4 ∧
      (Δ n).card ≤ 300 * (max 2 n) ^ 6 ∧
      sizeGERNoNew (Δ n) ≤ ((40 * (max 2 n) ^ 4 : ℕ) : ℕ∞) ∧
      ((2 ^ (n / 128) : ℕ) : ℕ∞) ≤ sizeSBCNoNew (Δ n) := by
  refine ⟨fun n => guardGERAuto (bphp (max 2 n)), fun n _ => ?_⟩
  obtain ⟨hu, hv, hc, hg, hs⟩ := separation_ger_from_sbc (le_max_left 2 n)
  refine ⟨hu, hv, hc, hg, ?_⟩
  have hdiv : n / 128 ≤ max 2 n / 128 := Nat.div_le_div_right (le_max_right 2 n)
  exact (ENat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by norm_num) hdiv)).trans hs

end GERFromSBC

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate witness that the hypotheses of the main `BPHP`, `RAT⁻`, and
`GER⁻` theorems are jointly inhabited on concrete nontrivial formulas (`BPHP_4`, with 10 variables
and multiple distinct clauses). -/
theorem nonvacuity_bphp4 :
    IsNontautFormula (bphpPow 2) ∧
    ¬ FormulaSat (bphpPow 2) ∧
    (varsFormula (bphpPow 2)).card = 10 ∧
    (∃ pf, IsSBCNoNewVarProof (bphpPow 2) pf) ∧
    (∃ Λ pf, IsERProof (bphpPow 2) Λ pf) := by
  have hunsat : ¬ FormulaSat (bphpPow 2) := not_formulaSat_bphpPow (by omega)
  obtain ⟨pf, hpf, -⟩ := exists_isResProof_le_two_pow (varsFormula (bphpPow 2)).card le_rfl hunsat
  obtain ⟨pf', hpf', -, hvars'⟩ := hpf.restrict_to_vars
  refine ⟨isNontautFormula_bphpPow 2, hunsat,
    by rw [card_varsFormula_bphpPow (by omega)]; norm_num,
    ⟨pf', isSBCNoNewVarProof_iff.mpr
      ⟨isSBCProof_iff.mpr ((isResProof_iff.mp hpf').mono_step fun _ _ h =>
        isSBCStep_iff.mpr (Or.inl h)), hvars'⟩⟩,
    ⟨∅, pf,
      isERProof_iff.mpr ⟨isExtension_iff.mpr ⟨[], .nil _⟩, by simpa using hpf⟩⟩⟩

/-- Unconditional non-degenerate witness that `IsBC` and `IsSBC` hold for a nontrivial clause
over a nonempty formula with multiple variables (`BPHP_4` with a blocked extension clause). -/
theorem nonvacuity_sbc_and_matching :
    (∃ C L, IsSBC C L (bphpPow 2) ∧ C.card = 2) ∧
    (∃ ρ : PartialMatching 2, ρ.size = 2) := by
  refine ⟨⟨{(10, false), (0, true)}, {(10, false)}, ?_, by decide⟩, ?_⟩
  · refine isSBC_iff.mpr ⟨by
      rw [isNontaut_iff]
      intro l hl hln
      simp only [mem_insert, mem_singleton] at hl hln
      rcases hl with rfl | rfl <;> rcases hln with h | h <;> simp [Std.Sat.Literal.negate] at h,
      ⟨(10, false), mem_singleton_self _⟩, by simp, fun D hD hDnL _ => ?_⟩
    obtain ⟨l, hl⟩ := hDnL
    obtain ⟨hlD, hlN⟩ := mem_inter.mp hl
    have hleq : l = (10, true) := by
      have := mem_negLitSet.mp hlN
      have h1 := mem_singleton.mp this
      have := congrArg Std.Sat.Literal.negate h1
      simpa [Std.Sat.Literal.negate, negate_negate] using this
    subst hleq
    have h10 : 10 ∈ varsFormula (bphpPow 2) :=
      mem_varsFormula.mpr ⟨D, hD, mem_varsClause.mpr ⟨true, hlD⟩⟩
    rw [varsFormula_bphpPow (by omega), mem_range] at h10
    omega
  · let h0 : Fin 2 → Bool := fun _ => false
    let h1 : Fin 2 → Bool := fun _ => true
    let p0 : Fin (2 ^ 2 + 1) := ⟨0, by decide⟩
    let p1 : Fin (2 ^ 2 + 1) := ⟨1, by decide⟩
    have hp01 : p0 ≠ p1 := by decide
    have hh01 : h0 ≠ h1 := fun h => by
      have := congrFun h ⟨0, by decide⟩
      simp [h0, h1] at this
    let ρ : PartialMatching 2 := {
      matchMap := fun x =>
        if x = p0 then some h0
        else if x = p1 then some h1
        else none
      inj := fun x y h hx hy => by
        by_cases hx0 : x = p0
        · subst hx0
          simp only [↓reduceIte, Option.some.injEq] at hx
          by_cases hy0 : y = p0
          · exact hy0.symm
          · by_cases hy1 : y = p1
            · subst hy1
              simp only [hp01.symm, ↓reduceIte, Option.some.injEq] at hy
              exact absurd (hx.trans hy.symm) hh01
            · simp only [hy0, hy1, ↓reduceIte] at hy; cases hy
        · by_cases hx1 : x = p1
          · subst hx1
            simp only [hp01.symm, ↓reduceIte, Option.some.injEq] at hx
            by_cases hy0 : y = p0
            · subst hy0
              simp only [↓reduceIte, Option.some.injEq] at hy
              exact absurd (hy.trans hx.symm) hh01
            · by_cases hy1 : y = p1
              · exact hy1.symm
              · simp only [hy0, hy1, ↓reduceIte] at hy; cases hy
          · simp only [hx0, hx1, ↓reduceIte] at hx; cases hx
    }
    refine ⟨ρ, ?_⟩
    have hdom : ρ.dom = {p0, p1} := by
      ext x
      rw [PartialMatching.mem_dom, mem_insert, mem_singleton]
      by_cases hx0 : x = p0
      · subst hx0; simp [ρ]
      · by_cases hx1 : x = p1
        · subst hx1; simp [ρ, hp01.symm]
        · simp [ρ, hx0, hx1]
    rw [← ρ.card_dom, hdom, Finset.card_pair hp01]

end NonVacuityWitnesses

end Papers.arxiv_2401_11266
