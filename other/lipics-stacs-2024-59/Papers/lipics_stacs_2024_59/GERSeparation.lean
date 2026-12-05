module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower Bounds for Set-Blocked
   Clauses Proofs", lipics-stacs-2024-59, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.59.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_stacs_2024_59.RATSeparation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation of `GER⁻` from `SBC⁻` Using Guarded Extension Variables (Section 4.2)

Formalizes Section 4.2 of Emre Yolcu, "Lower Bounds for Set-Blocked Clauses Proofs" (STACS 2024),
constructing the guarded extension transformations `ℐ_m(Γ)` and `𝒦(Γ)` and proving the exponential
separation of `GER⁻` from `SBC⁻`.

## Main definitions

* `baseFreshVar`, `guardY`, `guardZ`, `guardUVars`: fresh guard variables `{y_j, z_j}` disjoint
  from `var(Γ) ∪ X`.
* `guardV`, `guardW`, `guardI`: `V_m(Γ)`, `W_m(Γ)`, and `ℐ_m(Γ)` (Equation 2).
* `betaPrimeAssign`: partial assignment `β'` on `U_m(Γ)` setting `y_j` and `z_j` both to `β j`.
* `guardM`, `guardK`: `m(Γ) = max 1 ⌈log₂(size_{SBC⁻}(Γ))⌉` and `𝒦(Γ) = ℐ_{m(Γ)}(Γ)`.
* `sepFamilyGER`: explicit polynomial-size CNF family separating `GER⁻` exponentially from `SBC⁻`.

## Main results

* `sizeGERMinus_guardI_le_sizeER` (Lemma 25): `sizeGERMinus (guardI m Γ) ≤ sizeER Γ`.
* `claim27_betaPrime_sat` (Claim 27): existence of `β'` killing all `X ∪ U`-blocked clauses in
  sets of size `< 2 ^ m`.
* `min_le_sizeSBCMinus_guardI` (Lemma 26):
  `min (2 ^ m) (sizeSBCMinus Γ) ≤ sizeSBCMinus (guardI m Γ)`.
* `theorem28_gerMinus_sbcMinus_bphp` (Theorem 28) & `theorem3_gerMinus_exp_sep_sbcMinus`
  (Theorem 3): exponential separation of `GER⁻` from `SBC⁻`.
-/

public section

namespace Papers.lipics_stacs_2024_59

open Cslib.Logic.PL

/-! ### Guarded extension variables and `ℐ_m(Γ)` (Equation 2) -/

/-- Fresh variable base above all variables of `Γ` and `minERExtVars Γ`. -/
@[expose] noncomputable def baseFreshVar (Γ : ClauseSet ℕ) : ℕ :=
  (formulaVars Γ ∪ minERExtVars Γ).sup id + 1

/-- Fresh guard variable `y_j` (`0 ≤ j < m`) for `ℐ_m(Γ)`. -/
@[expose] noncomputable def guardY (Γ : ClauseSet ℕ) (j : ℕ) : ℕ :=
  baseFreshVar Γ + 2 * j

/-- Fresh guard variable `z_j` (`0 ≤ j < m`) for `ℐ_m(Γ)`. -/
@[expose] noncomputable def guardZ (Γ : ClauseSet ℕ) (j : ℕ) : ℕ :=
  baseFreshVar Γ + 2 * j + 1

private theorem lt_baseFreshVar_of_mem {Γ : ClauseSet ℕ} {v : ℕ}
    (hv : v ∈ formulaVars Γ ∪ minERExtVars Γ) : v < baseFreshVar Γ := by
  have hle : v ≤ (formulaVars Γ ∪ minERExtVars Γ).sup id := Finset.le_sup (f := id) hv
  simp only [baseFreshVar]; omega

private theorem guardY_ne_guardZ (Γ : ClauseSet ℕ) (j₁ j₂ : ℕ) :
    guardY Γ j₁ ≠ guardZ Γ j₂ := by
  simp only [guardY, guardZ]; omega

private theorem guardY_inj {Γ : ClauseSet ℕ} {j₁ j₂ : ℕ} (h : guardY Γ j₁ = guardY Γ j₂) :
    j₁ = j₂ := by
  simp only [guardY] at h; omega

private theorem guardZ_inj {Γ : ClauseSet ℕ} {j₁ j₂ : ℕ} (h : guardZ Γ j₁ = guardZ Γ j₂) :
    j₁ = j₂ := by
  simp only [guardZ] at h; omega

/-- `V_m(Γ)` from Equation (2): `⋃_{x ∈ X} ⋃_{j < m} {x ∨ y_j ∨ z̄_j, x̄ ∨ y_j ∨ z̄_j}`. -/
@[expose] noncomputable def guardV (m : ℕ) (Γ : ClauseSet ℕ) : ClauseSet ℕ :=
  (minERExtVars Γ).biUnion fun x =>
    (Finset.range m).biUnion fun j =>
      {{(x, true), (guardY Γ j, true), (guardZ Γ j, false)},
       {(x, false), (guardY Γ j, true), (guardZ Γ j, false)}}

/-- `W_m(Γ)` from Equation (2): `⋃_{j < m} [{ȳ_j ∨ z_j} ∪ (y_j ∨ Γ) ∪ (z̄_j ∨ Γ)]`. -/
@[expose] noncomputable def guardW (m : ℕ) (Γ : ClauseSet ℕ) : ClauseSet ℕ :=
  (Finset.range m).biUnion fun j =>
    insert {(guardY Γ j, false), (guardZ Γ j, true)}
      (clauseDisjFormula {(guardY Γ j, true)} Γ ∪
       clauseDisjFormula {(guardZ Γ j, false)} Γ)

/-- `ℐ_m(Γ) := Γ ∪ V_m(Γ) ∪ W_m(Γ)` from Equation (2). -/
@[expose] noncomputable def guardI (m : ℕ) (Γ : ClauseSet ℕ) : ClauseSet ℕ :=
  Γ ∪ guardV m Γ ∪ guardW m Γ

/-- Set `U_m(Γ) = {y_0, …, y_{m-1}, z_0, …, z_{m-1}}` of guard variables for `ℐ_m(Γ)`. -/
@[expose] noncomputable def guardUVars (m : ℕ) (Γ : ClauseSet ℕ) : Finset ℕ :=
  (Finset.range m).image (guardY Γ) ∪ (Finset.range m).image (guardZ Γ)

theorem subset_guardI (m : ℕ) (Γ : ClauseSet ℕ) : Γ ⊆ guardI m Γ :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem isFormula_guardV (m : ℕ) (Γ : ClauseSet ℕ) : IsFormula (guardV m Γ) := by
  intro C hC
  rcases Finset.mem_biUnion.1 hC with ⟨x, hx, hCx⟩
  rcases Finset.mem_biUnion.1 hCx with ⟨j, _, hCj⟩
  have hlt : x < baseFreshVar Γ := lt_baseFreshVar_of_mem (Finset.mem_union_right _ hx)
  have hxy : x ≠ guardY Γ j := by simp only [guardY]; omega
  have hxz : x ≠ guardZ Γ j := by simp only [guardZ]; omega
  have hyz : guardY Γ j ≠ guardZ Γ j := guardY_ne_guardZ Γ j j
  simp only [Finset.mem_insert, Finset.mem_singleton] at hCj
  rcases hCj with rfl | rfl <;>
  · rintro ⟨l, hl, hnl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hnl
    rcases hl with rfl | rfl | rfl <;> rcases hnl with h | h | h <;>
      simp [Std.Sat.Literal.negate, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm] at h

theorem isFormula_guardW (m : ℕ) {Γ : ClauseSet ℕ} : IsFormula (guardW m Γ) := by
  intro C hC
  rcases Finset.mem_biUnion.1 hC with ⟨j, _, hCj⟩
  rcases Finset.mem_insert.1 hCj with rfl | hdisj
  · have hyz : guardY Γ j ≠ guardZ Γ j := guardY_ne_guardZ Γ j j
    rintro ⟨l, hl, hnl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hnl
    rcases hl with rfl | rfl <;> rcases hnl with h | h <;>
      simp [Std.Sat.Literal.negate, hyz, hyz.symm] at h
  · rcases Finset.mem_union.1 hdisj with h1 | h2
    · exact isFormula_clauseDisjFormula _ _ C h1
    · exact isFormula_clauseDisjFormula _ _ C h2

theorem isFormula_guardI (m : ℕ) {Γ : ClauseSet ℕ} (hΓ : IsFormula Γ) :
    IsFormula (guardI m Γ) := by
  intro C hC
  rcases Finset.mem_union.1 hC with h1 | hW
  · rcases Finset.mem_union.1 h1 with hΓc | hV
    · exact hΓ C hΓc
    · exact isFormula_guardV m Γ C hV
  · exact isFormula_guardW m C hW

theorem satisfiable_guardI_iff (m : ℕ) (Γ : ClauseSet ℕ) :
    Satisfiable (guardI m Γ) ↔ Satisfiable Γ := by
  constructor
  · exact satisfiable_mono (subset_guardI m Γ)
  · rintro ⟨σ, hσ⟩
    let σ' : ℕ → Bool := fun v => if baseFreshVar Γ ≤ v then true else σ v
    have hsatΓ : Γ.Sat σ' := by
      intro C hC
      rcases hσ C hC with ⟨l, hl, hval⟩
      have hlt : l.1 < baseFreshVar Γ :=
        lt_baseFreshVar_of_mem (Finset.mem_union_left _ (mem_formulaVars.2 ⟨C, hC, l.2, hl⟩))
      exact ⟨l, hl, by simp [σ', Nat.not_le.2 hlt, hval]⟩
    refine ⟨σ', fun C hC => ?_⟩
    rcases Finset.mem_union.1 hC with h1 | hW
    · rcases Finset.mem_union.1 h1 with hΓc | hV
      · exact hsatΓ C hΓc
      · rcases Finset.mem_biUnion.1 hV with ⟨x, _, hCx⟩
        rcases Finset.mem_biUnion.1 hCx with ⟨j, _, hCj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hCj
        rcases hCj with rfl | rfl <;>
        · refine ⟨(guardY Γ j, true),
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
          simp [σ', guardY]
    · rcases Finset.mem_biUnion.1 hW with ⟨j, _, hCj⟩
      rcases Finset.mem_insert.1 hCj with rfl | hdisj
      · refine ⟨(guardZ Γ j, true),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        have hle : baseFreshVar Γ ≤ guardZ Γ j := by simp only [guardZ]; omega
        simp [σ', hle]
      · rcases Finset.mem_union.1 hdisj with h1 | h2 <;>
        · rcases mem_clauseDisjFormula.1 (by assumption) with ⟨D, hD, _, rfl⟩
          rcases hsatΓ D hD with ⟨l, hl, hval⟩
          exact ⟨l, Finset.mem_union_right _ hl, hval⟩

private theorem guardW_clause_mem {m : ℕ} {Γ : ClauseSet ℕ} (hΓ : IsFormula Γ)
    {j : ℕ} (hj : j < m) {C : Finset (Literal ℕ)} (hC : C ∈ Γ) :
    insert (guardY Γ j, true) C ∈ guardW m Γ ∧
    insert (guardZ Γ j, false) C ∈ guardW m Γ := by
  have hy_not : guardY Γ j ∉ formulaVars Γ := fun hm => by
    have := lt_baseFreshVar_of_mem (Finset.mem_union_left _ hm)
    simp only [guardY] at this; omega
  have hz_not : guardZ Γ j ∉ formulaVars Γ := fun hm => by
    have := lt_baseFreshVar_of_mem (Finset.mem_union_left _ hm)
    simp only [guardZ] at this; omega
  have mk : ∀ {v : ℕ} {b : Bool}, v ∉ formulaVars Γ → IsClause ({(v, b)} ∪ C) := by
    intro v b hv htaut
    rcases (isTautological_union_of_isClause (isClause_singleton (v, b)) (hΓ C hC)).1 htaut with
      ⟨l, hl, hnl⟩
    rw [Finset.mem_singleton] at hl; subst hl
    exact hv (mem_formulaVars.2 ⟨C, hC, !b, hnl⟩)
  constructor
  · have heq : insert (guardY Γ j, true) C = {(guardY Γ j, true)} ∪ C := by ext l; simp
    rw [heq]
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (mem_clauseDisjFormula.2 ⟨C, hC, mk hy_not, rfl⟩))⟩
  · have heq : insert (guardZ Γ j, false) C = {(guardZ Γ j, false)} ∪ C := by ext l; simp
    rw [heq]
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (mem_clauseDisjFormula.2 ⟨C, hC, mk hz_not, rfl⟩))⟩

theorem formulaVars_guardI {m : ℕ} (hm : 1 ≤ m) {Γ : ClauseSet ℕ} :
    formulaVars (guardI m Γ) = formulaVars Γ ∪ minERExtVars Γ ∪ guardUVars m Γ := by
  ext v
  simp only [Finset.mem_union, guardUVars, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hv
    rcases mem_formulaVars.1 hv with ⟨C, hC, b, hb⟩
    rcases Finset.mem_union.1 hC with h1 | hW
    · rcases Finset.mem_union.1 h1 with hΓc | hV
      · exact Or.inl (Or.inl (mem_formulaVars.2 ⟨C, hΓc, b, hb⟩))
      · rcases Finset.mem_biUnion.1 hV with ⟨x, hx, hCx⟩
        rcases Finset.mem_biUnion.1 hCx with ⟨j, hj, hCj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hCj
        rcases hCj with rfl | rfl <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with h | h | h
          · have hvx : v = x := congrArg Prod.fst h
            exact Or.inl (Or.inr (hvx ▸ hx))
          · exact Or.inr (Or.inl ⟨j, Finset.mem_range.1 hj, (congrArg Prod.fst h).symm⟩)
          · exact Or.inr (Or.inr ⟨j, Finset.mem_range.1 hj, (congrArg Prod.fst h).symm⟩)
    · rcases Finset.mem_biUnion.1 hW with ⟨j, hj, hCj⟩
      rcases Finset.mem_insert.1 hCj with rfl | hdisj
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with h | h
        · exact Or.inr (Or.inl ⟨j, Finset.mem_range.1 hj, (congrArg Prod.fst h).symm⟩)
        · exact Or.inr (Or.inr ⟨j, Finset.mem_range.1 hj, (congrArg Prod.fst h).symm⟩)
      · rcases Finset.mem_union.1 hdisj with h1 | h2
        · rcases mem_clauseDisjFormula.1 h1 with ⟨D, hD, _, rfl⟩
          rcases Finset.mem_union.1 hb with hl1 | hl2
          · rw [Finset.mem_singleton] at hl1
            exact Or.inr (Or.inl ⟨j, Finset.mem_range.1 hj, (congrArg Prod.fst hl1).symm⟩)
          · exact Or.inl (Or.inl (mem_formulaVars.2 ⟨D, hD, b, hl2⟩))
        · rcases mem_clauseDisjFormula.1 h2 with ⟨D, hD, _, rfl⟩
          rcases Finset.mem_union.1 hb with hl1 | hl2
          · rw [Finset.mem_singleton] at hl1
            exact Or.inr (Or.inr ⟨j, Finset.mem_range.1 hj, (congrArg Prod.fst hl1).symm⟩)
          · exact Or.inl (Or.inl (mem_formulaVars.2 ⟨D, hD, b, hl2⟩))
  · rintro ((hvΓ | hvX) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩))
    · exact formulaVars_mono (subset_guardI m Γ) hvΓ
    · refine mem_formulaVars.2 ⟨{(v, true), (guardY Γ 0, true), (guardZ Γ 0, false)},
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨v, hvX, Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (by omega),
            Finset.mem_insert_self _ _⟩⟩)),
        true, Finset.mem_insert_self _ _⟩
    · refine mem_formulaVars.2 ⟨{(guardY Γ j, false), (guardZ Γ j, true)},
        Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨j, Finset.mem_range.2 hj, Finset.mem_insert_self _ _⟩),
        false, Finset.mem_insert_self _ _⟩
    · refine mem_formulaVars.2 ⟨{(guardY Γ j, false), (guardZ Γ j, true)},
        Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨j, Finset.mem_range.2 hj, Finset.mem_insert_self _ _⟩),
        true, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

theorem card_guardI_le (m : ℕ) (Γ : ClauseSet ℕ) :
    (guardI m Γ).card ≤
      Γ.card + 2 * (minERSteps Γ).length * m + m * (1 + 2 * Γ.card) := by
  have hV : (guardV m Γ).card ≤ 2 * (minERSteps Γ).length * m := by
    have h1 : (guardV m Γ).card ≤ (minERExtVars Γ).card * (m * 2) := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ x ∈ minERExtVars Γ, ((Finset.range m).biUnion fun j =>
              ({{(x, true), (guardY Γ j, true), (guardZ Γ j, false)},
                {(x, false), (guardY Γ j, true), (guardZ Γ j, false)}} : ClauseSet ℕ)).card
          ≤ ∑ _x ∈ minERExtVars Γ, (m * 2) := by
            refine Finset.sum_le_sum fun x _ => Finset.card_biUnion_le.trans ?_
            calc ∑ j ∈ Finset.range m,
                    ({{(x, true), (guardY Γ j, true), (guardZ Γ j, false)},
                      {(x, false), (guardY Γ j, true), (guardZ Γ j, false)}} : ClauseSet ℕ).card
                ≤ ∑ _j ∈ Finset.range m, 2 := Finset.sum_le_sum fun _ _ =>
                  (Finset.card_insert_le _ _).trans (by simp)
              _ = m * 2 := by simp
        _ = (minERExtVars Γ).card * (m * 2) := by simp
    have hX : (minERExtVars Γ).card ≤ (minERSteps Γ).length :=
      (List.toFinset_card_le _).trans (by rw [length_extVars])
    nlinarith
  have hW : (guardW m Γ).card ≤ m * (1 + 2 * Γ.card) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ j ∈ Finset.range m, (insert {(guardY Γ j, false), (guardZ Γ j, true)}
            (clauseDisjFormula {(guardY Γ j, true)} Γ ∪
             clauseDisjFormula {(guardZ Γ j, false)} Γ)).card
        ≤ ∑ _j ∈ Finset.range m, (1 + 2 * Γ.card) := by
          refine Finset.sum_le_sum fun j _ => (Finset.card_insert_le _ _).trans ?_
          have h1 : (clauseDisjFormula {(guardY Γ j, true)} Γ).card ≤ Γ.card :=
            Finset.card_image_le.trans (Finset.card_filter_le _ _)
          have h2 : (clauseDisjFormula {(guardZ Γ j, false)} Γ).card ≤ Γ.card :=
            Finset.card_image_le.trans (Finset.card_filter_le _ _)
          have hu := Finset.card_union_le (clauseDisjFormula {(guardY Γ j, true)} Γ)
            (clauseDisjFormula {(guardZ Γ j, false)} Γ)
          omega
      _ = m * (1 + 2 * Γ.card) := by simp
  have hU1 := Finset.card_union_le (Γ ∪ guardV m Γ) (guardW m Γ)
  have hU2 := Finset.card_union_le Γ (guardV m Γ)
  change (Γ ∪ guardV m Γ ∪ guardW m Γ).card ≤ _
  omega

/-! ### Lemma 25: `GER⁻` upper bound on `ℐ_m(Γ)` -/

/-- Lemma 25: For every formula `Γ` and every `m ≥ 1`, `sizeGERMinus (guardI m Γ) ≤ sizeER Γ`. -/
theorem sizeGERMinus_guardI_le_sizeER {m : ℕ} (hm : 1 ≤ m) {Γ : ClauseSet ℕ} (hΓ : IsFormula Γ) :
    sizeGERMinus (guardI m Γ) ≤ sizeER Γ := by
  by_cases hsat : Satisfiable Γ
  · rw [sizeER_eq_top_of_sat hsat]; exact le_top
  · obtain ⟨hnorm, hsz⟩ := minER_spec hΓ hsat
    set steps := minERSteps Γ
    set added := minERAdded Γ
    let extList := extTriplesList steps
    let vList : List (Finset (Literal ℕ)) := (guardV m Γ).toList
    let Γ' : ClauseSet ℕ := Γ ∪ guardW m Γ
    obtain ⟨_, hfin_ext, hvars_ext⟩ := extTriplesList_props hnorm.1
    have hΓ'_sub : Γ' ⊆ guardI m Γ := by
      intro C hC
      rcases Finset.mem_union.1 hC with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · exact Finset.mem_union_right _ h2
    have hV_disj : Disjoint (guardV m Γ) Γ' := by
      rw [Finset.disjoint_left]
      intro C hCV hC'
      rcases Finset.mem_biUnion.1 hCV with ⟨x, hx, hCx⟩
      rcases Finset.mem_biUnion.1 hCx with ⟨j, _, hCj⟩
      have hx_in : x ∈ litSetVars C := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hCj
        rcases hCj with rfl | rfl
        · exact mem_litSetVars.2 ⟨true, Finset.mem_insert_self _ _⟩
        · exact mem_litSetVars.2 ⟨false, Finset.mem_insert_self _ _⟩
      have hx_not_Γ : x ∉ formulaVars Γ := minERExtVars_disjoint hΓ hsat hx
      have hx_lt : x < baseFreshVar Γ := lt_baseFreshVar_of_mem (Finset.mem_union_right _ hx)
      rcases Finset.mem_union.1 hC' with hCΓ | hCW
      · exact hx_not_Γ (Finset.mem_biUnion.2 ⟨C, hCΓ, hx_in⟩)
      · rcases mem_litSetVars.1 hx_in with ⟨b, hb⟩
        rcases Finset.mem_biUnion.1 hCW with ⟨j', _, hCj'⟩
        rcases Finset.mem_insert.1 hCj' with rfl | hdisj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with h | h
          · have := congrArg Prod.fst h; simp only [guardY] at this; omega
          · have := congrArg Prod.fst h; simp only [guardZ] at this; omega
        · rcases Finset.mem_union.1 hdisj with h1 | h2
          · rcases mem_clauseDisjFormula.1 h1 with ⟨D, hD, _, rfl⟩
            rcases Finset.mem_union.1 hb with hl1 | hl2
            · rw [Finset.mem_singleton] at hl1
              have := congrArg Prod.fst hl1; simp only [guardY] at this; omega
            · exact hx_not_Γ (mem_formulaVars.2 ⟨D, hD, b, hl2⟩)
          · rcases mem_clauseDisjFormula.1 h2 with ⟨D, hD, _, rfl⟩
            rcases Finset.mem_union.1 hb with hl1 | hl2
            · rw [Finset.mem_singleton] at hl1
              have := congrArg Prod.fst hl1; simp only [guardZ] at this; omega
            · exact hx_not_Γ (mem_formulaVars.2 ⟨D, hD, b, hl2⟩)
    have hsdiff_eq : guardI m Γ \ Γ' = guardV m Γ := by
      ext C
      simp only [guardI, Γ', Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(hΓc | hV) | hW, hnot⟩
        · exact absurd (Or.inl hΓc) hnot
        · exact hV
        · exact absurd (Or.inr hW) hnot
      · intro hV
        refine ⟨Or.inl (Or.inr hV),
          fun h => Finset.disjoint_left.1 hV_disj hV (Finset.mem_union.2 h)⟩
    have horder_fin : (extList ++ vList).toFinset = extFormula steps ∪ (guardI m Γ \ Γ') := by
      rw [List.toFinset_append, hfin_ext, hsdiff_eq]
      simp [vList]
    have hW_no_X : ∀ x ∈ minERExtVars Γ, x ∉ formulaVars (guardW m Γ) := by
      intro x hx hv
      rcases mem_formulaVars.1 hv with ⟨D, hDW, b, hb⟩
      have hx_not_Γ : x ∉ formulaVars Γ := minERExtVars_disjoint hΓ hsat hx
      have hx_lt : x < baseFreshVar Γ := lt_baseFreshVar_of_mem (Finset.mem_union_right _ hx)
      rcases Finset.mem_biUnion.1 hDW with ⟨j, _, hDj⟩
      rcases Finset.mem_insert.1 hDj with rfl | hdisj
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with h | h
        · have := congrArg Prod.fst h; simp only [guardY] at this; omega
        · have := congrArg Prod.fst h; simp only [guardZ] at this; omega
      · rcases Finset.mem_union.1 hdisj with h1 | h2
        · rcases mem_clauseDisjFormula.1 h1 with ⟨E, hE, _, rfl⟩
          rcases Finset.mem_union.1 hb with hl1 | hl2
          · rw [Finset.mem_singleton] at hl1
            have := congrArg Prod.fst hl1; simp only [guardY] at this; omega
          · exact hx_not_Γ (mem_formulaVars.2 ⟨E, hE, b, hl2⟩)
        · rcases mem_clauseDisjFormula.1 h2 with ⟨E, hE, _, rfl⟩
          rcases Finset.mem_union.1 hb with hl1 | hl2
          · rw [Finset.mem_singleton] at hl1
            have := congrArg Prod.fst hl1; simp only [guardZ] at this; omega
          · exact hx_not_Γ (mem_formulaVars.2 ⟨E, hE, b, hl2⟩)
    have hseq_Γ' : IsExtSeq Γ' steps := by
      have hgen : ∀ (Δ : ClauseSet ℕ) (st : List (ℕ × Literal ℕ × Literal ℕ)),
          IsExtSeq Δ st → (∀ x ∈ extVars st, x ∉ formulaVars (guardW m Γ)) →
          IsExtSeq (Δ ∪ guardW m Γ) st := by
        intro Δ st
        induction st generalizing Δ with
        | nil => intro _ _; trivial
        | cons s rest ih =>
          rcases s with ⟨x, p, q⟩
          intro h hno
          have hxW : x ∉ formulaVars (guardW m Γ) := hno x List.mem_cons_self
          refine ⟨by rw [formulaVars_union]; simp [h.1, hxW], h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hsub := ih (Δ ∪ extTriple x p q) h.2.2.2.2
            (fun y hy => hno y (List.mem_cons_of_mem _ hy))
          have heq : Δ ∪ guardW m Γ ∪ extTriple x p q = Δ ∪ extTriple x p q ∪ guardW m Γ := by
            ext C; simp only [Finset.mem_union]; tauto
          rwa [heq]
      exact hgen Γ steps hnorm.1.1 (fun x hx => hW_no_X x (List.mem_toFinset.2 hx))
    have hbc_ext : ∀ (i : ℕ) (hi : i < extList.length),
        IsBC (addClauses Γ' (extList.take i)) (extList[i]'hi) := by
      suffices h : ∀ (Δ : ClauseSet ℕ) (st : List (ℕ × Literal ℕ × Literal ℕ)),
          IsExtSeq Δ st → ∀ (i : ℕ) (hi : i < (extTriplesList st).length),
          IsBC (addClauses Δ ((extTriplesList st).take i)) ((extTriplesList st)[i]'hi) from
        h Γ' steps hseq_Γ'
      intro Δ st
      induction st generalizing Δ with
      | nil => intro _ i hi; simp [extTriplesList_nil] at hi
      | cons s rest ih =>
        rcases s with ⟨x, p, q⟩
        intro hseq i hi
        rcases hseq with ⟨hxΔ, hxp, hxq, hpq, hrest⟩
        match i with
        | 0 =>
          refine ⟨(x, false), isClause_ext1 hxp, Finset.mem_insert_self _ _, ?_⟩
          intro D hD hxt
          exact absurd (mem_formulaVars.2 ⟨D, hD, true, hxt⟩) hxΔ
        | 1 =>
          refine ⟨(x, false), isClause_ext1 hxq, Finset.mem_insert_self _ _, ?_⟩
          intro D hD hxt
          simp only [extTriplesList_cons, extTripleClauses_eq, List.cons_append,
            List.nil_append, List.take_succ_cons, List.take_zero, addClauses_cons,
            addClauses_nil, Finset.mem_insert] at hD
          rcases hD with rfl | hDΔ
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
            rcases hxt with h1 | h2
            · simp [Std.Sat.Literal.negate] at h1
            · exact absurd (congrArg Prod.fst h2) hxp
          · exact absurd (mem_formulaVars.2 ⟨D, hDΔ, true, hxt⟩) hxΔ
        | 2 =>
          refine ⟨(x, true), isClause_ext3 hxp hxq hpq, Finset.mem_insert_self _ _, ?_⟩
          intro D hD hxf
          simp only [extTriplesList_cons, extTripleClauses_eq, List.cons_append,
            List.nil_append, List.take_succ_cons, List.take_zero, addClauses_cons,
            addClauses_nil, Finset.mem_insert] at hD
          rcases hD with rfl | rfl | hDΔ
          · refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2
                ⟨fun heq => hxq (congrArg Prod.fst heq).symm,
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩),
              Finset.mem_union_left _ (Finset.mem_erase.2
                ⟨fun heq => hxq (by simpa [Std.Sat.Literal.negate] using
                  (congrArg Prod.fst heq).symm),
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_singleton_self _))⟩)⟩
          · refine ⟨p, Finset.mem_union_right _ (Finset.mem_erase.2
                ⟨fun heq => hxp (congrArg Prod.fst heq).symm,
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩),
              Finset.mem_union_left _ (Finset.mem_erase.2
                ⟨fun heq => hxp (by simpa [Std.Sat.Literal.negate] using
                  (congrArg Prod.fst heq).symm),
                  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)⟩
          · exact absurd (mem_formulaVars.2 ⟨D, hDΔ, false, hxf⟩) hxΔ
        | j + 3 =>
          have hj : j < (extTriplesList rest).length := by
            simp only [extTriplesList_cons, extTripleClauses_eq, List.cons_append,
              List.nil_append, List.length_cons] at hi ⊢
            omega
          have hstep := ih (Δ ∪ extTriple x p q) hrest j hj
          have hadd_eq : addClauses Δ ((extTriplesList ((x, p, q) :: rest)).take (j + 3)) =
              addClauses (Δ ∪ extTriple x p q) ((extTriplesList rest).take j) := by
            simp only [extTriplesList_cons, extTripleClauses_eq, List.cons_append,
              List.nil_append, List.take_succ_cons, addClauses_cons]
            congr 1
            ext C
            simp only [mem_extTriple, Finset.mem_union, Finset.mem_insert]
            tauto
          have hget : (extTriplesList ((x, p, q) :: rest))[j + 3]'hi =
              (extTriplesList rest)[j]'hj := by
            simp [extTriplesList_cons, extTripleClauses_eq]
          rw [hadd_eq, hget]
          exact hstep
    have hbc_order : ∀ i (hi : i < (extList ++ vList).length),
        IsBC (addClauses Γ' ((extList ++ vList).take i)) ((extList ++ vList)[i]'hi) := by
      intro i hi
      by_cases hlt : i < extList.length
      · rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
        exact hbc_ext i hlt
      · have hge : extList.length ≤ i := Nat.not_lt.1 hlt
        have hj : i - extList.length < vList.length := by
          rw [List.length_append] at hi; omega
        rw [List.getElem_append_right hge]
        let C := vList[i - extList.length]'hj
        have hCV : C ∈ guardV m Γ := Finset.mem_toList.1 (List.getElem_mem hj)
        rcases Finset.mem_biUnion.1 hCV with ⟨x, _, hCx⟩
        rcases Finset.mem_biUnion.1 hCx with ⟨j, _, hCj⟩
        have hCc : IsClause C := isFormula_guardV m Γ C hCV
        have hyC : (guardY Γ j, true) ∈ C := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hCj
          rcases hCj with hCeq | hCeq <;>
            rw [hCeq] <;> exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hzfC : (guardZ Γ j, false) ∈ C := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hCj
          rcases hCj with hCeq | hCeq <;>
            rw [hCeq] <;>
              exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        refine ⟨(guardY Γ j, true), hCc, hyC, ?_⟩
        intro D hD hyf
        rw [addClauses_eq_union] at hD
        have hD_in : D ∈ Γ' ∪ extFormula steps ∪ guardV m Γ := by
          rcases Finset.mem_union.1 hD with hD' | hDt
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hD')
          · have hmem := List.mem_of_mem_take (List.mem_toFinset.1 hDt)
            rcases List.mem_append.1 hmem with he | hv
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (hfin_ext ▸ List.mem_toFinset.2 he))
            · exact Finset.mem_union_right _ (Finset.mem_toList.1 hv)
        have hlt_y : ∀ v ∈ formulaVars Γ ∪ minERExtVars Γ, v < guardY Γ j := fun v hv => by
          have := lt_baseFreshVar_of_mem hv; simp only [guardY]; omega
        have hyf' : (guardY Γ j, false) ∈ D := by
          simpa [Std.Sat.Literal.negate] using hyf
        rcases Finset.mem_union.1 hD_in with hD1 | hDV
        · rcases Finset.mem_union.1 hD1 with hDΓ' | hDext
          · rcases Finset.mem_union.1 hDΓ' with hDΓ | hDW
            · exact absurd (hlt_y _ (Finset.mem_union_left _
                (mem_formulaVars.2 ⟨D, hDΓ, false, hyf'⟩))) (lt_irrefl _)
            · rcases Finset.mem_biUnion.1 hDW with ⟨j', _, hDj'⟩
              rcases Finset.mem_insert.1 hDj' with rfl | hdisj
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hyf'
                rcases hyf' with h1 | h2
                · have hjeq : j = j' := guardY_inj (congrArg Prod.fst h1)
                  subst hjeq
                  refine ⟨(guardZ Γ j, false),
                    Finset.mem_union_left _ (Finset.mem_erase.2
                      ⟨fun h => guardY_ne_guardZ Γ j j (congrArg Prod.fst h).symm, hzfC⟩),
                    Finset.mem_union_right _ (Finset.mem_erase.2
                      ⟨fun h => guardY_ne_guardZ Γ j j
                          (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst h).symm),
                        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)⟩
                · exact absurd (congrArg Prod.fst h2) (guardY_ne_guardZ Γ j j')
              · rcases Finset.mem_union.1 hdisj with h1 | h2
                · rcases mem_clauseDisjFormula.1 h1 with ⟨E, hE, _, rfl⟩
                  rcases Finset.mem_union.1 hyf' with hl1 | hl2
                  · simp at hl1
                  · exact absurd (hlt_y _ (Finset.mem_union_left _
                      (mem_formulaVars.2 ⟨E, hE, false, hl2⟩))) (lt_irrefl _)
                · rcases mem_clauseDisjFormula.1 h2 with ⟨E, hE, _, rfl⟩
                  rcases Finset.mem_union.1 hyf' with hl1 | hl2
                  · rw [Finset.mem_singleton] at hl1
                    exact absurd (congrArg Prod.fst hl1) (guardY_ne_guardZ Γ j j')
                  · exact absurd (hlt_y _ (Finset.mem_union_left _
                      (mem_formulaVars.2 ⟨E, hE, false, hl2⟩))) (lt_irrefl _)
          · have hDm : D ∈ extList := List.mem_toFinset.1 (hfin_ext.symm ▸ hDext)
            have hv := hvars_ext D hDm (mem_litSetVars.2 ⟨false, hyf'⟩)
            exact absurd (hlt_y _ hv) (lt_irrefl _)
        · rcases Finset.mem_biUnion.1 hDV with ⟨x', hx', hDx'⟩
          rcases Finset.mem_biUnion.1 hDx' with ⟨j', _, hDj'⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hDj'
          rcases hDj' with rfl | rfl <;>
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hyf'
            rcases hyf' with h1 | h2 | h3
            · have := hlt_y x' (Finset.mem_union_right _ hx')
              have heq : guardY Γ j = x' := congrArg Prod.fst h1
              omega
            · simp at h2
            · exact absurd (congrArg Prod.fst h3) (guardY_ne_guardZ Γ j j')
    have hbe : IsBlockedExt (guardI m Γ) (extFormula steps) :=
      ⟨Γ', hΓ'_sub, extList ++ vList, horder_fin, hbc_order⟩
    have hvars_sub : formulaVars Γ ∪ minERExtVars Γ ⊆ formulaVars (guardI m Γ) := by
      rw [formulaVars_guardI hm]; exact Finset.subset_union_left
    have hfv_ext : formulaVars (extFormula steps) ⊆ formulaVars (guardI m Γ) := by
      intro v hv
      rcases mem_formulaVars.1 hv with ⟨C, hC, b, hb⟩
      have hCm : C ∈ extList := List.mem_toFinset.1 (hfin_ext.symm ▸ hC)
      exact hvars_sub (hvars_ext C hCm (mem_litSetVars.2 ⟨b, hb⟩))
    have hres_ger : IsClauseProof (NoNewVars (guardI m Γ) IsResStep)
        (guardI m Γ ∪ extFormula steps) added := by
      have hrm : IsResProof (guardI m Γ ∪ extFormula steps) added :=
        isResProof_mono (Finset.union_subset_union_left (subset_guardI m Γ)) hnorm.2.1
      have hva : ∀ C ∈ added, litSetVars C ⊆ formulaVars (guardI m Γ) :=
        fun C hC => (hnorm.2.2 C hC).trans hvars_sub
      suffices h : ∀ (Φ : ClauseSet ℕ) (rs : List (Finset (Literal ℕ))),
          (∀ C ∈ rs, litSetVars C ⊆ formulaVars (guardI m Γ)) → IsResProof Φ rs →
          IsClauseProof (NoNewVars (guardI m Γ) IsResStep) Φ rs from
        h (guardI m Γ ∪ extFormula steps) added hva hrm
      intro Φ rs
      induction rs generalizing Φ with
      | nil => intro _ hr; exact hr
      | cons C rest ih =>
        intro hv hr
        exact ⟨⟨hr.1, hv C List.mem_cons_self⟩,
          ih (insert C Φ) (fun D hD => hv D (List.mem_cons_of_mem C hD)) hr.2⟩
    have hger : IsGERMinusProof (guardI m Γ) (extFormula steps) added :=
      ⟨hbe, hfv_ext, hres_ger⟩
    rw [← hsz]
    exact sizeGERMinus_le_of_proof hger

/-! ### Claim 27 & Lemma 26: `SBC⁻` lower bound on `ℐ_m(Γ)` -/

/-- Partial assignment `β'` on `U_m(Γ)` setting `y_j` and `z_j` both to `β j` for each `j < m`. -/
@[expose] noncomputable def betaPrimeAssign (m : ℕ) (Γ : ClauseSet ℕ) (β : Fin m → Bool) :
    PartialAssign ℕ := fun v => by
  classical
  exact if h : ∃ j : Fin m, v = guardY Γ j.val ∨ v = guardZ Γ j.val then
    some (β h.choose)
  else
    none

private theorem betaPrimeAssign_guardY {m : ℕ} {Γ : ClauseSet ℕ} (β : Fin m → Bool) (j : Fin m) :
    betaPrimeAssign m Γ β (guardY Γ j.val) = some (β j) := by
  have hex : ∃ i : Fin m, guardY Γ j.val = guardY Γ i.val ∨ guardY Γ j.val = guardZ Γ i.val :=
    ⟨j, Or.inl rfl⟩
  simp only [betaPrimeAssign]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  rcases hex.choose_spec with h1 | h2
  · exact congrArg β (Fin.ext (guardY_inj h1).symm)
  · exact absurd h2 (guardY_ne_guardZ Γ _ _)

private theorem betaPrimeAssign_guardZ {m : ℕ} {Γ : ClauseSet ℕ} (β : Fin m → Bool) (j : Fin m) :
    betaPrimeAssign m Γ β (guardZ Γ j.val) = some (β j) := by
  have hex : ∃ i : Fin m, guardZ Γ j.val = guardY Γ i.val ∨ guardZ Γ j.val = guardZ Γ i.val :=
    ⟨j, Or.inr rfl⟩
  simp only [betaPrimeAssign]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  rcases hex.choose_spec with h1 | h2
  · exact absurd h1.symm (guardY_ne_guardZ Γ _ _)
  · exact congrArg β (Fin.ext (guardZ_inj h2).symm)

private theorem betaPrimeAssign_none_of_not_U {m : ℕ} {Γ : ClauseSet ℕ} (β : Fin m → Bool)
    {v : ℕ} (hv : v ∉ guardUVars m Γ) : betaPrimeAssign m Γ β v = none := by
  have hno : ¬ ∃ j : Fin m, v = guardY Γ j.val ∨ v = guardZ Γ j.val := by
    rintro ⟨j, rfl | rfl⟩
    · exact hv (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨j.val, Finset.mem_range.2 j.isLt, rfl⟩))
    · exact hv (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j.val, Finset.mem_range.2 j.isLt, rfl⟩))
  simp [betaPrimeAssign, hno]

/-- Claim 27: Given an unsatisfiable formula `Γ` and a set `S` of fewer than `2 ^ m` clauses
set-blocked with respect to `ℐ_m(Γ)`, there exists `β : Fin m → Bool` such that `β'` satisfies
every clause `C ∈ S` whose blocking literal set `L` intersects `X ∪ U_m(Γ)`. -/
theorem claim27_betaPrime_sat {m : ℕ} {Γ : ClauseSet ℕ} (hΓ : IsFormula Γ)
    (hunsat : ¬ Satisfiable Γ) {S : Finset (Finset (Literal ℕ))} (hcard : S.card < 2 ^ m) :
    ∃ β : Fin m → Bool, ∀ C ∈ S, ∀ L, IsSBCFor (guardI m Γ) L C →
      (∃ v ∈ litSetVars L, v ∈ minERExtVars Γ ∪ guardUVars m Γ) →
      (betaPrimeAssign m Γ β).satClause C := by
  have hI : IsFormula (guardI m Γ) := isFormula_guardI m hΓ
  have hU_case : ∀ {C L : Finset (Literal ℕ)}, IsSBCFor (guardI m Γ) L C →
      (∃ v ∈ litSetVars L, v ∈ guardUVars m Γ) →
      ∃ j : Fin m, (guardY Γ j.val, true) ∈ C ∧ (guardZ Γ j.val, false) ∈ C := by
    intro C L hL ⟨v, hvL, hvU⟩
    have hno_yf : ∀ j < m, (guardY Γ j, false) ∉ L := by
      intro j hj
      refine not_mem_of_unsat_proj_of_isSBCFor hI hL fun hsat => hunsat (satisfiable_mono ?_ hsat)
      intro G hG
      have hmem : insert (guardY Γ j, true) G ∈ guardI m Γ :=
        Finset.mem_union_right _ (guardW_clause_mem hΓ hj hG).1
      have hnot : (guardY Γ j, true) ∉ G := fun hm => by
        have := lt_baseFreshVar_of_mem
          (Finset.mem_union_left _ (mem_formulaVars.2 ⟨G, hG, true, hm⟩))
        simp only [guardY] at this; omega
      exact mem_proj.2 ⟨insert (guardY Γ j, true) G, hmem, Finset.mem_insert_self _ _,
        (Finset.erase_insert hnot).symm⟩
    have hno_zt : ∀ j < m, (guardZ Γ j, true) ∉ L := by
      intro j hj
      refine not_mem_of_unsat_proj_of_isSBCFor hI hL fun hsat => hunsat (satisfiable_mono ?_ hsat)
      intro G hG
      have hmem : insert (guardZ Γ j, false) G ∈ guardI m Γ :=
        Finset.mem_union_right _ (guardW_clause_mem hΓ hj hG).2
      have hnot : (guardZ Γ j, false) ∉ G := fun hm => by
        have := lt_baseFreshVar_of_mem
          (Finset.mem_union_left _ (mem_formulaVars.2 ⟨G, hG, false, hm⟩))
        simp only [guardZ] at this; omega
      exact mem_proj.2 ⟨insert (guardZ Γ j, false) G, hmem, Finset.mem_insert_self _ _,
        (Finset.erase_insert hnot).symm⟩
    have hCL_clause : IsClause (L ∪ negateLitSet (C \ L)) := by
      intro htaut
      rcases (isTautological_union_of_isClause (isClause_subset hL.1 hL.2.2.1)
        (isClause_negateLitSet (isClause_subset hL.1 Finset.sdiff_subset))).1 htaut with
        ⟨q, hqL, hnq⟩
      rw [mem_negateLitSet, negate_negate, Finset.mem_sdiff] at hnq
      exact hnq.2 hqL
    rcases mem_litSetVars.1 hvL with ⟨b, hbL⟩
    rcases Finset.mem_union.1 hvU with hY | hZ
    · rcases Finset.mem_image.1 hY with ⟨j, hj, rfl⟩
      have hjm : j < m := Finset.mem_range.1 hj
      cases b
      · exact absurd hbL (hno_yf j hjm)
      · have hsatp := sat_proj_of_isSBCFor hI hL hbL
        have hmem_pair : {(guardY Γ j, false), (guardZ Γ j, true)} ∈ guardI m Γ :=
          Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_insert_self _ _⟩)
        have hproj_z : ({(guardZ Γ j, true)} : Finset (Literal ℕ)) ∈
            proj (Std.Sat.Literal.negate (guardY Γ j, true)) (guardI m Γ) := by
          refine mem_proj.2 ⟨{(guardY Γ j, false), (guardZ Γ j, true)}, hmem_pair,
            Finset.mem_insert_self _ _, ?_⟩
          ext l; simp only [Std.Sat.Literal.negate, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro rfl
            exact ⟨fun h => guardY_ne_guardZ Γ j j (congrArg Prod.fst h).symm, Or.inr rfl⟩
          · rintro ⟨hne, rfl | rfl⟩
            · exact absurd rfl hne
            · rfl
        have hsz := (PartialAssign.satClause_ofLitSet hCL_clause).1 (hsatp _ hproj_z)
        rcases hsz with ⟨l, hl1, hl2⟩
        rw [Finset.mem_singleton] at hl1; subst hl1
        rcases Finset.mem_union.1 hl2 with hztL | hztC
        · exact absurd hztL (hno_zt j hjm)
        · rw [mem_negateLitSet, Finset.mem_sdiff] at hztC
          exact ⟨⟨j, hjm⟩, hL.2.2.1 hbL, hztC.1⟩
    · rcases Finset.mem_image.1 hZ with ⟨j, hj, rfl⟩
      have hjm : j < m := Finset.mem_range.1 hj
      cases b
      · have hsatp := sat_proj_of_isSBCFor hI hL hbL
        have hmem_pair : {(guardY Γ j, false), (guardZ Γ j, true)} ∈ guardI m Γ :=
          Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_insert_self _ _⟩)
        have hproj_y : ({(guardY Γ j, false)} : Finset (Literal ℕ)) ∈
            proj (Std.Sat.Literal.negate (guardZ Γ j, false)) (guardI m Γ) := by
          refine mem_proj.2 ⟨{(guardY Γ j, false), (guardZ Γ j, true)}, hmem_pair,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
          ext l; simp only [Std.Sat.Literal.negate, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro rfl
            exact ⟨fun h => guardY_ne_guardZ Γ j j (congrArg Prod.fst h), Or.inl rfl⟩
          · rintro ⟨hne, rfl | rfl⟩
            · rfl
            · exact absurd rfl hne
        have hsy := (PartialAssign.satClause_ofLitSet hCL_clause).1 (hsatp _ hproj_y)
        rcases hsy with ⟨l, hl1, hl2⟩
        rw [Finset.mem_singleton] at hl1; subst hl1
        rcases Finset.mem_union.1 hl2 with hyfL | hyfC
        · exact absurd hyfL (hno_yf j hjm)
        · rw [mem_negateLitSet, Finset.mem_sdiff] at hyfC
          exact ⟨⟨j, hjm⟩, hyfC.1, hL.2.2.1 hbL⟩
      · exact absurd hbL (hno_zt j hjm)
  let isGood : Finset (Literal ℕ) → Prop := fun C =>
    ∃ b : Fin m → Bool, ∀ j : Fin m,
      if b j then (guardY Γ j.val, false) ∈ C else (guardZ Γ j.val, true) ∈ C
  have hX_good : ∀ {C L : Finset (Literal ℕ)}, IsSBCFor (guardI m Γ) L C →
      (∃ v ∈ litSetVars L, v ∈ minERExtVars Γ) →
      (¬ ∃ v ∈ litSetVars L, v ∈ guardUVars m Γ) → isGood C := by
    intro C L hL ⟨x, hxL, hxX⟩ hnoU
    rcases mem_litSetVars.1 hxL with ⟨b, hbL⟩
    have hsatp := sat_proj_of_isSBCFor hI hL hbL
    have hCL_clause : IsClause (L ∪ negateLitSet (C \ L)) := by
      intro htaut
      rcases (isTautological_union_of_isClause (isClause_subset hL.1 hL.2.2.1)
        (isClause_negateLitSet (isClause_subset hL.1 Finset.sdiff_subset))).1 htaut with
        ⟨q, hqL, hnq⟩
      rw [mem_negateLitSet, negate_negate, Finset.mem_sdiff] at hnq
      exact hnq.2 hqL
    have hj_choice : ∀ j : Fin m, (guardY Γ j.val, false) ∈ C ∨ (guardZ Γ j.val, true) ∈ C := by
      intro j
      have hmemV : {(x, !b), (guardY Γ j.val, true), (guardZ Γ j.val, false)} ∈ guardI m Γ := by
        refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨x, hxX, Finset.mem_biUnion.2
            ⟨j.val, Finset.mem_range.2 j.isLt, ?_⟩⟩))
        cases b
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hproj_yz : ({(guardY Γ j.val, true), (guardZ Γ j.val, false)} : Finset (Literal ℕ)) ∈
          proj (Std.Sat.Literal.negate (x, b)) (guardI m Γ) := by
        refine mem_proj.2 ⟨{(x, !b), (guardY Γ j.val, true), (guardZ Γ j.val, false)}, hmemV,
          Finset.mem_insert_self _ _, ?_⟩
        have hxlt : x < baseFreshVar Γ := lt_baseFreshVar_of_mem (Finset.mem_union_right _ hxX)
        have hxy : x ≠ guardY Γ j.val := by simp only [guardY]; omega
        have hxz : x ≠ guardZ Γ j.val := by simp only [guardZ]; omega
        ext l
        simp only [Std.Sat.Literal.negate, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨fun h => hxy (congrArg Prod.fst h).symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨fun h => hxz (congrArg Prod.fst h).symm, Or.inr (Or.inr rfl)⟩
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hsat_yz := (PartialAssign.satClause_ofLitSet hCL_clause).1 (hsatp _ hproj_yz)
      rcases hsat_yz with ⟨l, hl1, hl2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl1
      rcases hl1 with rfl | rfl
      · rcases Finset.mem_union.1 hl2 with hLmem | hCmem
        · exact absurd ⟨guardY Γ j.val, mem_litSetVars.2 ⟨true, hLmem⟩,
            Finset.mem_union_left _ (Finset.mem_image.2 ⟨j.val, Finset.mem_range.2 j.isLt, rfl⟩)⟩
            hnoU
        · rw [mem_negateLitSet, Finset.mem_sdiff] at hCmem
          exact Or.inl hCmem.1
      · rcases Finset.mem_union.1 hl2 with hLmem | hCmem
        · exact absurd ⟨guardZ Γ j.val, mem_litSetVars.2 ⟨false, hLmem⟩,
            Finset.mem_union_right _ (Finset.mem_image.2 ⟨j.val, Finset.mem_range.2 j.isLt, rfl⟩)⟩
            hnoU
        · rw [mem_negateLitSet, Finset.mem_sdiff] at hCmem
          exact Or.inr hCmem.1
    refine ⟨fun j => by classical exact decide ((guardY Γ j.val, false) ∈ C), fun j => ?_⟩
    by_cases hy : (guardY Γ j.val, false) ∈ C
    · simp [hy]
    · simp [hy, (hj_choice j).resolve_left hy]
  classical
  let pickB : Finset (Literal ℕ) → (Fin m → Bool) := fun C =>
    if h : isGood C then h.choose else fun _ => false
  have himg_lt : (S.image pickB).card < (Finset.univ : Finset (Fin m → Bool)).card := by
    have h1 : (S.image pickB).card ≤ S.card := Finset.card_image_le
    have h2 : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
      simp
    omega
  obtain ⟨β, _, hβ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
  refine ⟨β, fun C hCS L hL ⟨v, hvL, hvXU⟩ => ?_⟩
  by_cases hU : ∃ u ∈ litSetVars L, u ∈ guardUVars m Γ
  · obtain ⟨j, hyC, hzC⟩ := hU_case hL hU
    cases hβj : β j with
    | true =>
      exact ⟨(guardY Γ j.val, true), hyC,
        by simp [PartialAssign.satLit_iff, betaPrimeAssign_guardY, hβj]⟩
    | false =>
      exact ⟨(guardZ Γ j.val, false), hzC,
        by simp [PartialAssign.satLit_iff, betaPrimeAssign_guardZ, hβj]⟩
  · have hvX : v ∈ minERExtVars Γ := by
      rcases Finset.mem_union.1 hvXU with h1 | h2
      · exact h1
      · exact absurd ⟨v, hvL, h2⟩ hU
    have hgood : isGood C := hX_good hL ⟨v, hvL, hvX⟩ hU
    have hne : pickB C ≠ β := fun heq => hβ_not (Finset.mem_image.2 ⟨C, hCS, heq⟩)
    have hspec : ∀ j : Fin m,
        if pickB C j then (guardY Γ j.val, false) ∈ C else (guardZ Γ j.val, true) ∈ C := by
      simpa [pickB, hgood] using hgood.choose_spec
    have hex_j : ∃ j : Fin m, pickB C j ≠ β j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex_j with ⟨j, hjne⟩
    have hj := hspec j
    cases hp : pickB C j <;> cases hb : β j
    · exact absurd (hp.trans hb.symm) hjne
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hj
      exact ⟨(guardZ Γ j.val, true), hj,
        by simp [PartialAssign.satLit_iff, betaPrimeAssign_guardZ, hb]⟩
    · simp only [hp, ↓reduceIte] at hj
      exact ⟨(guardY Γ j.val, false), hj,
        by simp [PartialAssign.satLit_iff, betaPrimeAssign_guardY, hb]⟩
    · exact absurd (hp.trans hb.symm) hjne

/-- Lemma 26: For every formula `Γ` and every `m ≥ 1`,
`min (2 ^ m) (sizeSBCMinus Γ) ≤ sizeSBCMinus (guardI m Γ)`. -/
theorem min_le_sizeSBCMinus_guardI {m : ℕ} (hm : 1 ≤ m) {Γ : ClauseSet ℕ} (hΓ : IsFormula Γ) :
    min ((2 ^ m : ℕ) : ℕ∞) (sizeSBCMinus Γ) ≤ sizeSBCMinus (guardI m Γ) := by
  classical
  by_cases hsat : Satisfiable Γ
  · rw [sizeSBCMinus_eq_top_of_sat (isFormula_guardI m hΓ) ((satisfiable_guardI_iff m Γ).2 hsat)]
    exact le_top
  · refine le_minProofSize_of_forall fun added hp => ?_
    obtain ⟨sbcSeq, resSeq, hsbc, hres, hlen, hresvars⟩ := sbcMinus_reorder hp
    by_cases hbig : 2 ^ m ≤ sbcSeq.toFinset.card
    · refine (min_le_left _ _).trans ?_
      have hcard_le : sbcSeq.toFinset.card ≤ sbcSeq.length := List.toFinset_card_le _
      exact_mod_cast (show 2 ^ m ≤ proofSize added by simp only [proofSize_eq]; omega)
    · refine (min_le_right _ _).trans ?_
      have hlt : sbcSeq.toFinset.card < 2 ^ m := Nat.lt_of_not_ge hbig
      obtain ⟨β, hβ⟩ := claim27_betaPrime_sat (m := m) hΓ hsat hlt
      let α : PartialAssign ℕ := fun v =>
        if v ∈ minERExtVars Γ then some true else betaPrimeAssign m Γ β v
      have hα_none_Γ : ∀ v ∈ formulaVars Γ, α v = none := by
        intro v hv
        have hnotX : v ∉ minERExtVars Γ := fun hx => minERExtVars_disjoint hΓ hsat hx hv
        have hnotU : v ∉ guardUVars m Γ := by
          intro hvU
          have hltb := lt_baseFreshVar_of_mem (Finset.mem_union_left _ hv)
          rcases Finset.mem_union.1 hvU with hY | hZ
          · rcases Finset.mem_image.1 hY with ⟨j, _, rfl⟩; simp only [guardY] at hltb; omega
          · rcases Finset.mem_image.1 hZ with ⟨j, _, rfl⟩; simp only [guardZ] at hltb; omega
        simp [α, hnotX, betaPrimeAssign_none_of_not_U β hnotU]
      have hα_guardY : ∀ j : Fin m, α (guardY Γ j.val) = some (β j) := by
        intro j
        have hnotX : guardY Γ j.val ∉ minERExtVars Γ := fun hx => by
          have := lt_baseFreshVar_of_mem (Finset.mem_union_right _ hx)
          simp only [guardY] at this; omega
        simp [α, hnotX, betaPrimeAssign_guardY]
      have hα_guardZ : ∀ j : Fin m, α (guardZ Γ j.val) = some (β j) := by
        intro j
        have hnotX : guardZ Γ j.val ∉ minERExtVars Γ := fun hx => by
          have := lt_baseFreshVar_of_mem (Finset.mem_union_right _ hx)
          simp only [guardZ] at this; omega
        simp [α, hnotX, betaPrimeAssign_guardZ]
      have hα_only : ∀ v ∈ formulaVars (guardI m Γ), α v = none → v ∈ formulaVars Γ := by
        intro v hv hnone
        rw [formulaVars_guardI hm] at hv
        rcases Finset.mem_union.1 hv with h1 | hU
        · rcases Finset.mem_union.1 h1 with hΓv | hXv
          · exact hΓv
          · simp [α, hXv] at hnone
        · rcases Finset.mem_union.1 hU with hY | hZ
          · rcases Finset.mem_image.1 hY with ⟨j, hj, rfl⟩
            have := hα_guardY ⟨j, Finset.mem_range.1 hj⟩; simp [this] at hnone
          · rcases Finset.mem_image.1 hZ with ⟨j, hj, rfl⟩
            have := hα_guardZ ⟨j, Finset.mem_range.1 hj⟩; simp [this] at hnone
      have hα_guardI : α.restrictFormula (guardI m Γ) = Γ := by
        ext D
        simp only [PartialAssign.mem_restrictFormula]
        constructor
        · rintro ⟨C, hC, hns, rfl⟩
          rcases Finset.mem_union.1 hC with h1 | hW
          · rcases Finset.mem_union.1 h1 with hCΓ | hCV
            · rwa [PartialAssign.restrictClause_eq_self_of_disjoint
                (fun l hl => hα_none_Γ l.1 (mem_formulaVars.2 ⟨C, hCΓ, l.2, hl⟩))]
            · rcases Finset.mem_biUnion.1 hCV with ⟨x, _, hCx⟩
              rcases Finset.mem_biUnion.1 hCx with ⟨j, hj, hCj⟩
              have hjm : j < m := Finset.mem_range.1 hj
              exfalso
              have hyC : (guardY Γ j, true) ∈ C := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hCj
                rcases hCj with rfl | rfl <;>
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              have hzfC : (guardZ Γ j, false) ∈ C := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hCj
                rcases hCj with rfl | rfl <;>
                  exact Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              cases hb : β ⟨j, hjm⟩
              · exact hns ⟨(guardZ Γ j, false), hzfC,
                  by simp [PartialAssign.satLit_iff, hα_guardZ ⟨j, hjm⟩, hb]⟩
              · exact hns ⟨(guardY Γ j, true), hyC,
                  by simp [PartialAssign.satLit_iff, hα_guardY ⟨j, hjm⟩, hb]⟩
          · rcases Finset.mem_biUnion.1 hW with ⟨j, hj, hCj⟩
            have hjm : j < m := Finset.mem_range.1 hj
            rcases Finset.mem_insert.1 hCj with rfl | hdisj
            · exfalso
              cases hb : β ⟨j, hjm⟩
              · exact hns ⟨(guardY Γ j, false), Finset.mem_insert_self _ _,
                  by simp [PartialAssign.satLit_iff, hα_guardY ⟨j, hjm⟩, hb]⟩
              · exact hns ⟨(guardZ Γ j, true),
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                  by simp [PartialAssign.satLit_iff, hα_guardZ ⟨j, hjm⟩, hb]⟩
            · rcases Finset.mem_union.1 hdisj with h1 | h2
              · rcases mem_clauseDisjFormula.1 h1 with ⟨G, hG, _, rfl⟩
                cases hb : β ⟨j, hjm⟩
                · have heq : α.restrictClause ({(guardY Γ j, true)} ∪ G) = G := by
                    ext l
                    simp only [PartialAssign.mem_restrictClause, Finset.mem_union,
                      Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | hlG, hnf⟩
                      · exact absurd
                          (by simp [PartialAssign.falsifiesLit_iff, hα_guardY ⟨j, hjm⟩, hb]) hnf
                      · exact hlG
                    · intro hlG
                      refine ⟨Or.inr hlG, ?_⟩
                      simp [PartialAssign.falsifiesLit_iff,
                        hα_none_Γ l.1 (mem_formulaVars.2 ⟨G, hG, l.2, hlG⟩)]
                  rwa [heq]
                · exact absurd ⟨(guardY Γ j, true),
                    Finset.mem_union_left _ (Finset.mem_singleton_self _),
                    by simp [PartialAssign.satLit_iff, hα_guardY ⟨j, hjm⟩, hb]⟩ hns
              · rcases mem_clauseDisjFormula.1 h2 with ⟨G, hG, _, rfl⟩
                cases hb : β ⟨j, hjm⟩
                · exact absurd ⟨(guardZ Γ j, false),
                    Finset.mem_union_left _ (Finset.mem_singleton_self _),
                    by simp [PartialAssign.satLit_iff, hα_guardZ ⟨j, hjm⟩, hb]⟩ hns
                · have heq : α.restrictClause ({(guardZ Γ j, false)} ∪ G) = G := by
                    ext l
                    simp only [PartialAssign.mem_restrictClause, Finset.mem_union,
                      Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | hlG, hnf⟩
                      · exact absurd
                          (by simp [PartialAssign.falsifiesLit_iff, hα_guardZ ⟨j, hjm⟩, hb]) hnf
                      · exact hlG
                    · intro hlG
                      refine ⟨Or.inr hlG, ?_⟩
                      simp [PartialAssign.falsifiesLit_iff,
                        hα_none_Γ l.1 (mem_formulaVars.2 ⟨G, hG, l.2, hlG⟩)]
                  rwa [heq]
        · intro hD
          refine ⟨D, subset_guardI m Γ hD,
            PartialAssign.not_satClause_of_disjoint
              (fun l hl => hα_none_Γ l.1 (mem_formulaVars.2 ⟨D, hD, l.2, hl⟩)),
            (PartialAssign.restrictClause_eq_self_of_disjoint
              (fun l hl => hα_none_Γ l.1 (mem_formulaVars.2 ⟨D, hD, l.2, hl⟩))).symm⟩
      have havoid : ∀ i (hi : i < sbcSeq.length), ¬ α.satClause (sbcSeq[i]'hi) →
          ∃ L, IsSBCFor (addClauses (guardI m Γ) (sbcSeq.take i)) L (sbcSeq[i]'hi) ∧
            ∀ l ∈ L, α l.1 = none := by
        intro i hi hns
        rcases isSBCSeq_getElem hsbc i hi with ⟨L, hL⟩
        refine ⟨L, hL, ?_⟩
        intro l hlL
        by_contra hne
        have hl_in_XU : l.1 ∈ minERExtVars Γ ∪ guardUVars m Γ := by
          by_contra hnot
          have hnotX : l.1 ∉ minERExtVars Γ := fun h => hnot (Finset.mem_union_left _ h)
          have hnotU : l.1 ∉ guardUVars m Γ := fun h => hnot (Finset.mem_union_right _ h)
          exact hne (by simp [α, hnotX, betaPrimeAssign_none_of_not_U β hnotU])
        have hL_base : IsSBCFor (guardI m Γ) L (sbcSeq[i]'hi) :=
          isSBCFor_anti_mono (fun D hD => mem_addClauses.2 (Or.inl hD)) hL
        have hsat_bp : (betaPrimeAssign m Γ β).satClause (sbcSeq[i]'hi) :=
          hβ (sbcSeq[i]'hi) (List.mem_toFinset.2 (List.getElem_mem hi)) L hL_base
            ⟨l.1, mem_litSetVars.2 ⟨l.2, hlL⟩, hl_in_XU⟩
        rcases hsat_bp with ⟨q, hqC, hqsat⟩
        have hq_notX : q.1 ∉ minERExtVars Γ := by
          intro hqX
          have hq_notU : q.1 ∉ guardUVars m Γ := by
            intro hqU
            have hltb := lt_baseFreshVar_of_mem (Finset.mem_union_right _ hqX)
            rcases Finset.mem_union.1 hqU with hY | hZ
            · rcases Finset.mem_image.1 hY with ⟨j, _, hj⟩
              rw [← hj] at hltb; simp only [guardY] at hltb; omega
            · rcases Finset.mem_image.1 hZ with ⟨j, _, hj⟩
              rw [← hj] at hltb; simp only [guardZ] at hltb; omega
          rw [PartialAssign.satLit_iff, betaPrimeAssign_none_of_not_U β hq_notU] at hqsat
          simp at hqsat
        exact hns ⟨q, hqC, by simpa [PartialAssign.satLit_iff, α, hq_notX] using hqsat⟩
      obtain ⟨added', hp', hlen'⟩ :=
        sbcMinus_of_restrict_dom_avoid hα_guardI hα_only hsbc hres hresvars havoid
      have hle : proofSize added' ≤ proofSize added := by simp only [proofSize_eq]; omega
      exact (sizeSBCMinus_le_of_proof hp').trans (Nat.cast_le.2 hle)

/-! ### Theorems 28 and 3: Exponential separation of `GER⁻` from `SBC⁻` -/

/-- `m(Γ) := max 1 ⌈log₂(size_{SBC⁻}(Γ))⌉` from Theorem 28. -/
@[expose] noncomputable def guardM (Γ : ClauseSet ℕ) : ℕ :=
  max 1 (Nat.clog 2 (sizeSBCMinus Γ).toNat)

/-- `𝒦(Γ) := ℐ_{m(Γ)}(Γ)` from Theorem 28. -/
@[expose] noncomputable def guardK (Γ : ClauseSet ℕ) : ClauseSet ℕ :=
  guardI (guardM Γ) Γ

theorem one_le_guardM (Γ : ClauseSet ℕ) : 1 ≤ guardM Γ :=
  le_max_left _ _

theorem guardM_le_card_vars {Γ : ClauseSet ℕ} (hunsat : ¬ Satisfiable Γ) :
    guardM Γ ≤ (formulaVars Γ).card + 1 := by
  have hle : sizeSBCMinus Γ ≤ ((2 ^ ((formulaVars Γ).card + 1) : ℕ) : ℕ∞) :=
    sizeSBCMinus_le_two_pow hunsat
  have htoNat : (sizeSBCMinus Γ).toNat ≤ 2 ^ ((formulaVars Γ).card + 1) := by
    have hne := sizeSBCMinus_ne_top hunsat
    have heq : ((sizeSBCMinus Γ).toNat : ℕ∞) = sizeSBCMinus Γ := ENat.natCast_toNat hne
    rw [← heq] at hle
    exact Nat.cast_le.1 hle
  have hclog : Nat.clog 2 (sizeSBCMinus Γ).toNat ≤ (formulaVars Γ).card + 1 := by
    calc Nat.clog 2 (sizeSBCMinus Γ).toNat
        ≤ Nat.clog 2 (2 ^ ((formulaVars Γ).card + 1)) := Nat.clog_mono_right 2 htoNat
      _ = (formulaVars Γ).card + 1 := Nat.clog_pow 2 _ (by omega)
  exact max_le (by omega) hclog

theorem sizeSBCMinus_le_guardK {Γ : ClauseSet ℕ} (hΓ : IsFormula Γ) :
    sizeSBCMinus Γ ≤ sizeSBCMinus (guardK Γ) := by
  by_cases hsat : Satisfiable Γ
  · rw [guardK, sizeSBCMinus_eq_top_of_sat (isFormula_guardI _ hΓ)
      ((satisfiable_guardI_iff _ Γ).2 hsat)]
    exact le_top
  · have hmin := min_le_sizeSBCMinus_guardI (one_le_guardM Γ) hΓ
    have hne := sizeSBCMinus_ne_top hsat
    have hpow : sizeSBCMinus Γ ≤ ((2 ^ guardM Γ : ℕ) : ℕ∞) := by
      rw [← ENat.natCast_toNat hne]
      exact Nat.cast_le.2 ((Nat.le_pow_clog (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
    rw [min_eq_right hpow] at hmin
    exact hmin

/-- Theorem 28: `𝒦(BPHP_{2^k})` admits polynomial-size `GER⁻` proofs and requires exponential-size
`SBC⁻` proofs. -/
theorem theorem28_gerMinus_sbcMinus_bphp {k : ℕ} (hk : 1 ≤ k) :
    IsFormula (guardK (BPHPNat k)) ∧
    ¬ Satisfiable (guardK (BPHPNat k)) ∧
    (guardK (BPHPNat k)).card ≤
      (2 ^ k + 1) ^ 2 * 2 ^ k +
      2 * (256 * (2 ^ k + 2) ^ 4 * (k + 1)) * ((2 ^ k + 1) * k + 1) +
      ((2 ^ k + 1) * k + 1) * (1 + 2 * ((2 ^ k + 1) ^ 2 * 2 ^ k)) ∧
    sizeGERMinus (guardK (BPHPNat k)) ≤ ((256 * (2 ^ k + 2) ^ 4 * (k + 1) : ℕ) : ℕ∞) ∧
    ((2 ^ (2 ^ k / 64) : ℕ) : ℕ∞) ≤ sizeSBCMinus (guardK (BPHPNat k)) := by
  have hF := isFormula_BPHPNat hk
  have hU := not_satisfiable_BPHPNat hk
  have hER := bphpNat_er_upper_bound hk
  have hm_le : guardM (BPHPNat k) ≤ (2 ^ k + 1) * k + 1 :=
    (guardM_le_card_vars hU).trans (Nat.add_le_add_right (card_formulaVars_BPHPNat_le k) 1)
  have hsteps : (minERSteps (BPHPNat k)).length ≤ 256 * (2 ^ k + 2) ^ 4 * (k + 1) := by
    have h1 := (minERSteps_length_le_sizeER hF hU).trans hER
    have h2 : 3 * (minERSteps (BPHPNat k)).length ≤ 256 * (2 ^ k + 2) ^ 4 * (k + 1) :=
      Nat.cast_le.1 h1
    omega
  refine ⟨isFormula_guardI _ hF, fun hs => hU ((satisfiable_guardI_iff _ _).1 hs), ?_,
    (sizeGERMinus_guardI_le_sizeER (one_le_guardM _) hF).trans hER,
    (bphpNat_sbcMinus_lower_bound hk).trans (sizeSBCMinus_le_guardK hF)⟩
  have hc := card_guardI_le (guardM (BPHPNat k)) (BPHPNat k)
  have hB := card_BPHPNat_le k
  have h1 : 2 * (minERSteps (BPHPNat k)).length * guardM (BPHPNat k) ≤
      2 * (256 * (2 ^ k + 2) ^ 4 * (k + 1)) * ((2 ^ k + 1) * k + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsteps) hm_le
  have h2 : guardM (BPHPNat k) * (1 + 2 * (BPHPNat k).card) ≤
      ((2 ^ k + 1) * k + 1) * (1 + 2 * ((2 ^ k + 1) ^ 2 * 2 ^ k)) :=
    Nat.mul_le_mul hm_le (by omega)
  change (guardI (guardM (BPHPNat k)) (BPHPNat k)).card ≤ _
  omega

/-- Explicit polynomial-size family separating `GER⁻` from `SBC⁻` (Theorem 3). -/
@[expose] noncomputable def sepFamilyGER (n : ℕ) : ClauseSet ℕ :=
  guardK (BPHPNat (max 1 (Nat.clog 2 n)))

/-- Theorem 3: `GER⁻` is exponentially separated from `SBC⁻`. -/
theorem theorem3_gerMinus_exp_sep_sbcMinus {n : ℕ} (hn : 1 ≤ n) :
    IsFormula (sepFamilyGER n) ∧
    ¬ Satisfiable (sepFamilyGER n) ∧
    (sepFamilyGER n).card ≤
      (2 * n + 1) ^ 2 * (2 * n) +
      2 * (256 * (2 * n + 2) ^ 4 * (n + 1)) * ((2 * n + 1) * n + 1) +
      ((2 * n + 1) * n + 1) * (1 + 2 * ((2 * n + 1) ^ 2 * (2 * n))) ∧
    sizeGERMinus (sepFamilyGER n) ≤ ((256 * (2 * n + 2) ^ 4 * (n + 1) : ℕ) : ℕ∞) ∧
    ((2 ^ (n / 64) : ℕ) : ℕ∞) ≤ sizeSBCMinus (sepFamilyGER n) := by
  obtain ⟨hk1, hkn, hn_le, h2k_le⟩ := two_pow_k_bounds hn
  set k := max 1 (Nat.clog 2 n)
  obtain ⟨hF, hU, hcard, hGER, hSBC⟩ := theorem28_gerMinus_sbcMinus_bphp hk1
  have hpoly : 256 * (2 ^ k + 2) ^ 4 * (k + 1) ≤ 256 * (2 * n + 2) ^ 4 * (n + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) 4)) (by omega)
  have hcls : (2 ^ k + 1) ^ 2 * 2 ^ k ≤ (2 * n + 1) ^ 2 * (2 * n) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) h2k_le
  have hm : (2 ^ k + 1) * k + 1 ≤ (2 * n + 1) * n + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul (by omega) hkn) 1
  have hexp : 2 ^ (n / 64) ≤ 2 ^ (2 ^ k / 64) :=
    Nat.pow_le_pow_right (by omega) (Nat.div_le_div_right hn_le)
  refine ⟨hF, hU, ?_, hGER.trans (Nat.cast_le.2 hpoly), (Nat.cast_le.2 hexp).trans hSBC⟩
  have h1 : 2 * (256 * (2 ^ k + 2) ^ 4 * (k + 1)) * ((2 ^ k + 1) * k + 1) ≤
      2 * (256 * (2 * n + 2) ^ 4 * (n + 1)) * ((2 * n + 1) * n + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpoly) hm
  have h2 : ((2 ^ k + 1) * k + 1) * (1 + 2 * ((2 ^ k + 1) ^ 2 * 2 ^ k)) ≤
      ((2 * n + 1) * n + 1) * (1 + 2 * ((2 * n + 1) ^ 2 * (2 * n))) :=
    Nat.mul_le_mul hm (by omega)
  change (guardK (BPHPNat k)).card ≤ _
  omega

end Papers.lipics_stacs_2024_59

end
