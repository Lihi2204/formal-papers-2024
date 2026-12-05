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
public import Papers.arxiv_2406_04833.TeamLTLNormalForms
public import Papers.arxiv_2406_04833.HyperLTLBooleanClosure
import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Expressivity Correspondences Between Asynchronous `TeamLTL` and `HyperLTL`

This module formalizes Remark 2 (`rem:hyperified`), Theorem 1 (`thm:teamltl=pbcovuhyltl`),
Corollary 1 (`cor:teamltl(clor)leqUhyltl`), the strict-separation remark (`main.tex:1473-1484`),
and Theorem 2 (`thm:teamltlsim=bcovuhyltl`) of Juha Kontinen, Max Sandström, and Jonni Virtema,
"A Remark on the Expressivity of Asynchronous TeamLTL and HyperLTL" (`arXiv:2406.04833`,
Section 3, `main.tex:1306-1641`).

## Main definitions

- `hyperify`: embeds an `LTL` formula `φ` into quantifier-free `HyperLTL` on variable `π`
  (`φ(π)` in `main.tex:1310-1312`).
- `toLTL`: translates a quantifier-free `HyperLTL` formula back to an NNF `LTL` formula.

## Main results

- `sat_hyperify`: Remark 2 (`rem:hyperified`, `main.tex:1306-1318`).
- `teamLTLBoolOr_equiv_pbc_oneVarForallHyperLTL`: Theorem 1 (`main.tex:1343-1453`),
  `TeamLTL^l(⋎) ≡ PBC(∀HyperLTL)`.
- `teamLTLBoolOr_le_forallStarHyperLTL`: Corollary 1 (`main.tex:1460-1462`),
  `TeamLTL^l(⋎) ≤ ∀*HyperLTL`.
- `oneVarForallHyperLTL_equiv_teamLTL` and `oneVarForallHyperLTL_strictly_lt_pbc`:
  the inline remark (`main.tex:1473-1484`) that `∀HyperLTL ≡ TeamLTL^l` is flat and
  strictly less expressive than `PBC(∀HyperLTL)`.
- `leftDCTeamLTLBoolNeg_equiv_bc_oneVarHyperLTL`,
  `bc_oneVarHyperLTL_equiv_bc_oneVarForallHyperLTL`, and
  `theorem_two_leftDC_equiv_bc_oneVar_and_bc_oneVarForall`: Theorem 2 (`main.tex:1486-1641`),
  `left-dc-TeamLTL^l(~) ≡ BC(QHyperLTL) ≡ BC(∀HyperLTL)`.
- `expressivity_nonvacuity_witness`: concrete non-degenerate witnesses on `AP = Fin 2`, `V = ℕ`.
-/

public section

namespace Papers.arxiv_2406_04833

universe u v

/-! ## Remark 2: Hyperification and Back-Translation Between `LTL` and Quantifier-Free `HyperLTL` -/

/-- Replace every proposition symbol `p` in an `LTL` formula by `p_π` to obtain a
quantifier-free `HyperLTL` formula `φ(π)` (`main.tex:1310-1312`). -/
def hyperify {AP : Type u} {V : Type v} (π : V) : TeamLTLFormula AP → HyperLTLQF AP V
  | .atom p => .atom p π
  | .negAtom p => .neg (.atom p π)
  | .or φ ψ => .or (hyperify π φ) (hyperify π ψ)
  | .and φ ψ => .and (hyperify π φ) (hyperify π ψ)
  | .next φ => .next (hyperify π φ)
  | .globally φ => .globally (hyperify π φ)
  | .untilOp φ ψ => .untilOp (hyperify π φ) (hyperify π ψ)
  | .boolOr φ ψ => .or (hyperify π φ) (hyperify π ψ)
  | .boolNeg φ => .neg (hyperify π φ)

/-- The free variables of `hyperify π φ` are precisely `{π}`. -/
@[simp]
theorem freeVars_hyperify {AP : Type u} {V : Type v} (π : V) (φ : TeamLTLFormula AP) :
    (hyperify π φ).freeVars = {π} := by
  induction φ with
  | atom _ => simp [hyperify]
  | negAtom _ => simp [hyperify]
  | or _ _ ih₁ ih₂ => simp [hyperify, ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [hyperify, ih₁, ih₂]
  | next _ ih => simp [hyperify, ih]
  | globally _ ih =>
      simp only [hyperify, HyperLTLQF.freeVars_globally, ih]
  | untilOp _ _ ih₁ ih₂ => simp [hyperify, ih₁, ih₂]
  | boolOr _ _ ih₁ ih₂ => simp [hyperify, ih₁, ih₂]
  | boolNeg _ ih => simp [hyperify, ih]

/-- `∀π. φ(π)` is a closed one-variable universal `HyperLTL` sentence. -/
theorem isClosed_isOneVarUniversal_forall_hyperify {AP : Type u} {V : Type v} (π : V)
    (φ : TeamLTLFormula AP) :
    (HyperLTL.forallTrace π (.qf (hyperify π φ))).IsClosed ∧
      (HyperLTL.forallTrace π (.qf (hyperify π φ))).IsOneVarUniversal := by
  refine ⟨?_, ?_⟩
  · rw [HyperLTL.isClosed_iff, HyperLTL.freeVars_forallTrace, HyperLTL.freeVars_qf,
      freeVars_hyperify, Set.sdiff_self]
  · rw [HyperLTL.isOneVarUniversal_iff, HyperLTL.isUniversal_forallTrace_iff,
      HyperLTL.isOneVar_iff]
    refine ⟨HyperLTL.isUniversal_qf _, π, fun v hv ↦ ?_⟩
    rw [HyperLTL.allVars_forallTrace, HyperLTL.allVars_qf, freeVars_hyperify] at hv
    rcases Set.mem_insert_iff.mp hv with rfl | hmem
    · rfl
    · exact Set.mem_singleton_iff.mp hmem

/-- `∃π. φ(π)` is a closed one-variable `HyperLTL` sentence. -/
theorem isClosed_isOneVar_exists_hyperify {AP : Type u} {V : Type v} (π : V)
    (φ : TeamLTLFormula AP) :
    (HyperLTL.existsTrace π (.qf (hyperify π φ))).IsClosed ∧
      (HyperLTL.existsTrace π (.qf (hyperify π φ))).IsOneVar := by
  refine ⟨?_, ?_⟩
  · rw [HyperLTL.isClosed_iff, HyperLTL.freeVars_existsTrace, HyperLTL.freeVars_qf,
      freeVars_hyperify, Set.sdiff_self]
  · rw [HyperLTL.isOneVar_iff]
    refine ⟨π, fun v hv ↦ ?_⟩
    rw [HyperLTL.allVars_existsTrace, HyperLTL.allVars_qf, freeVars_hyperify] at hv
    rcases Set.mem_insert_iff.mp hv with rfl | hmem
    · rfl
    · exact Set.mem_singleton_iff.mp hmem

/-- Remark 2 (`rem:hyperified`, `main.tex:1306-1318`): if `ρ(π) = t`, then
`ρ ⊨_T φ(π) ↔ t ⊨ φ` for every `LTL` formula `φ`. -/
theorem sat_hyperify {AP : Type u} {V : Type v} (T : Team AP) (ρ : TraceAssign AP V) (π : V)
    {φ : TeamLTLFormula AP} (hφ : φ.IsLTL) {t : Trace AP} (ht : ρ π = t) :
    (HyperLTL.qf (hyperify π φ)).sat T ρ ↔ φ.ltlSat t := by
  rw [HyperLTL.sat_qf_iff]
  induction φ generalizing ρ t with
  | atom p =>
      rw [hyperify, HyperLTLQF.sat_atom_iff, ht, TeamLTLFormula.ltlSat_atom_iff]
  | negAtom p =>
      rw [hyperify, HyperLTLQF.sat_neg_iff, HyperLTLQF.sat_atom_iff, ht,
        TeamLTLFormula.ltlSat_negAtom_iff]
  | or φ ψ ihφ ihψ =>
      rw [TeamLTLFormula.isLTL_or_iff] at hφ
      rw [hyperify, HyperLTLQF.sat_or_iff, TeamLTLFormula.ltlSat_or_iff]
      exact or_congr (ihφ ρ hφ.1 ht) (ihψ ρ hφ.2 ht)
  | and φ ψ ihφ ihψ =>
      rw [TeamLTLFormula.isLTL_and_iff] at hφ
      rw [hyperify, HyperLTLQF.sat_and_iff, TeamLTLFormula.ltlSat_and_iff]
      exact and_congr (ihφ ρ hφ.1 ht) (ihψ ρ hφ.2 ht)
  | next φ ih =>
      rw [TeamLTLFormula.isLTL_next_iff] at hφ
      rw [hyperify, HyperLTLQF.sat_next_iff, TeamLTLFormula.ltlSat_next_iff]
      exact ih (ρ.drop 1) hφ (by rw [TraceAssign.drop_apply, ht])
  | globally φ ih =>
      rw [TeamLTLFormula.isLTL_globally_iff] at hφ
      rw [hyperify, HyperLTLQF.sat_globally_iff, TeamLTLFormula.ltlSat_globally_iff]
      exact forall_congr' fun i ↦ ih (ρ.drop i) hφ (by rw [TraceAssign.drop_apply, ht])
  | untilOp φ ψ ihφ ihψ =>
      rw [TeamLTLFormula.isLTL_untilOp_iff] at hφ
      rw [hyperify, HyperLTLQF.sat_untilOp_iff, TeamLTLFormula.ltlSat_untilOp_iff]
      refine exists_congr fun i ↦ and_congr
        (ihψ (ρ.drop i) hφ.2 (by rw [TraceAssign.drop_apply, ht]))
        (forall_congr' fun j ↦ imp_congr_right fun _ ↦
          ihφ (ρ.drop j) hφ.1 (by rw [TraceAssign.drop_apply, ht]))
  | boolOr φ ψ => exact False.elim (TeamLTLFormula.not_isLTL_boolOr φ ψ hφ)
  | boolNeg φ => exact False.elim (TeamLTLFormula.not_isLTL_boolNeg φ hφ)

/-- Translate a quantifier-free `HyperLTL` formula into an NNF `LTL` formula by erasing the
trace variable index and pushing negation to the atomic level via `TeamLTLFormula.dual`. -/
def toLTL {AP : Type u} {V : Type v} : HyperLTLQF AP V → TeamLTLFormula AP
  | .atom a _ => .atom a
  | .neg φ => (toLTL φ).dual
  | .or φ ψ => .or (toLTL φ) (toLTL ψ)
  | .next φ => .next (toLTL φ)
  | .untilOp φ ψ => .untilOp (toLTL φ) (toLTL ψ)

/-- `toLTL φ` is always an `LTL` formula. -/
theorem isLTL_toLTL {AP : Type u} {V : Type v} (φ : HyperLTLQF AP V) :
    (toLTL φ).IsLTL := by
  induction φ with
  | atom a _ => exact TeamLTLFormula.isLTL_atom a
  | neg _ ih => exact ih.dual
  | or _ _ ih₁ ih₂ => exact TeamLTLFormula.isLTL_or_iff.mpr ⟨ih₁, ih₂⟩
  | next _ ih => exact TeamLTLFormula.isLTL_next_iff.mpr ih
  | untilOp _ _ ih₁ ih₂ => exact TeamLTLFormula.isLTL_untilOp_iff.mpr ⟨ih₁, ih₂⟩

/-- Converse of Remark 2: if every free variable in `φ : HyperLTLQF AP V` equals `π` and
`ρ(π) = t`, then `ρ ⊨_T φ ↔ t ⊨ toLTL φ`. -/
theorem sat_toLTL {AP : Type u} {V : Type v} (T : Team AP) (ρ : TraceAssign AP V) (π : V)
    {φ : HyperLTLQF AP V} (hvars : ∀ v ∈ φ.freeVars, v = π) {t : Trace AP} (ht : ρ π = t) :
    (HyperLTL.qf φ).sat T ρ ↔ (toLTL φ).ltlSat t := by
  rw [HyperLTL.sat_qf_iff]
  induction φ generalizing ρ t with
  | atom a v =>
      have hvπ : v = π := hvars v (by rw [HyperLTLQF.freeVars_atom]; exact Set.mem_singleton v)
      subst hvπ
      rw [HyperLTLQF.sat_atom_iff, ht, toLTL, TeamLTLFormula.ltlSat_atom_iff]
  | neg φ ih =>
      have hvars' : ∀ v ∈ φ.freeVars, v = π := fun v hv ↦
        hvars v (by rw [HyperLTLQF.freeVars_neg]; exact hv)
      rw [HyperLTLQF.sat_neg_iff, toLTL, TeamLTLFormula.ltlSat_dual (isLTL_toLTL φ) t]
      exact not_congr (ih ρ hvars' ht)
  | or φ ψ ihφ ihψ =>
      have h₁ : ∀ v ∈ φ.freeVars, v = π :=
        fun v hv ↦ hvars v (by rw [HyperLTLQF.freeVars_or]; exact Or.inl hv)
      have h₂ : ∀ v ∈ ψ.freeVars, v = π :=
        fun v hv ↦ hvars v (by rw [HyperLTLQF.freeVars_or]; exact Or.inr hv)
      rw [HyperLTLQF.sat_or_iff, toLTL, TeamLTLFormula.ltlSat_or_iff]
      exact or_congr (ihφ ρ h₁ ht) (ihψ ρ h₂ ht)
  | next φ ih =>
      have hvars' : ∀ v ∈ φ.freeVars, v = π := fun v hv ↦
        hvars v (by rw [HyperLTLQF.freeVars_next]; exact hv)
      rw [HyperLTLQF.sat_next_iff, toLTL, TeamLTLFormula.ltlSat_next_iff]
      exact ih (ρ.drop 1) hvars' (by rw [TraceAssign.drop_apply, ht])
  | untilOp φ ψ ihφ ihψ =>
      have h₁ : ∀ v ∈ φ.freeVars, v = π :=
        fun v hv ↦ hvars v (by rw [HyperLTLQF.freeVars_untilOp]; exact Or.inl hv)
      have h₂ : ∀ v ∈ ψ.freeVars, v = π :=
        fun v hv ↦ hvars v (by rw [HyperLTLQF.freeVars_untilOp]; exact Or.inr hv)
      rw [HyperLTLQF.sat_untilOp_iff, toLTL, TeamLTLFormula.ltlSat_untilOp_iff]
      refine exists_congr fun i ↦ and_congr
        (ihψ (ρ.drop i) h₂ (by rw [TraceAssign.drop_apply, ht]))
        (forall_congr' fun j ↦ imp_congr_right fun _ ↦
          ihφ (ρ.drop j) h₁ (by rw [TraceAssign.drop_apply, ht]))

/-! ## Helper Reductions for One-Variable `HyperLTL` Sentences -/

/-- Helper: if a one-variable formula has an outer quantifier over `π`, then any quantified
immediate subformula `ψ'` is already closed and one-variable. -/
private theorem sub_isClosed_isOneVar_of_quant {AP : Type u} {V : Type v} {π : V}
    {ψ' : HyperLTL AP V} (hone : ∀ v ∈ insert π ψ'.allVars, v = π)
    (hquant : ∀ φ : HyperLTLQF AP V, ψ' ≠ .qf φ) :
    ψ'.IsClosed ∧ ψ'.IsOneVar := by
  have hone' : ∀ v ∈ ψ'.allVars, v = π := fun v hv ↦ hone v (Set.mem_insert_of_mem π hv)
  refine ⟨?_, (HyperLTL.isOneVar_iff _).mpr ⟨π, hone'⟩⟩
  rw [HyperLTL.isClosed_iff]
  cases ψ' with
  | qf φ => exact False.elim (hquant φ rfl)
  | existsTrace π' ψ'' =>
      have hπ' : π' = π := hone' π' (by rw [HyperLTL.allVars_existsTrace]; exact Set.mem_insert _ _)
      subst hπ'
      ext v
      simp only [HyperLTL.freeVars_existsTrace, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hv
      exact hone' v (by
        rw [HyperLTL.allVars_existsTrace]
        exact Set.mem_insert_of_mem π' (ψ''.freeVars_subset_allVars hv))
  | forallTrace π' ψ'' =>
      have hπ' : π' = π := hone' π' (by rw [HyperLTL.allVars_forallTrace]; exact Set.mem_insert _ _)
      subst hπ'
      ext v
      simp only [HyperLTL.freeVars_forallTrace, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hv
      exact hone' v (by
        rw [HyperLTL.allVars_forallTrace]
        exact Set.mem_insert_of_mem π' (ψ''.freeVars_subset_allVars hv))

/-- Helper: extract the uniform variable constraint `∀ v ∈ insert π ψ'.allVars, v = π`
from `IsOneVar` on a `forallTrace π ψ'` formula. -/
private theorem allVars_eq_of_isOneVar_forall {AP : Type u} {V : Type v} {π : V}
    {ψ' : HyperLTL AP V} (hone : (HyperLTL.forallTrace π ψ').IsOneVar) :
    ∀ v ∈ insert π ψ'.allVars, v = π := by
  obtain ⟨π₀, hπ₀⟩ := (HyperLTL.isOneVar_iff _).mp hone
  have hπeq : π = π₀ :=
    hπ₀ π (by rw [HyperLTL.allVars_forallTrace]; exact Set.mem_insert _ _)
  subst hπeq
  exact fun v hv ↦ hπ₀ v (by rw [HyperLTL.allVars_forallTrace]; exact hv)

/-- Helper: extract the uniform variable constraint `∀ v ∈ insert π ψ'.allVars, v = π`
from `IsOneVar` on an `existsTrace π ψ'` formula. -/
private theorem allVars_eq_of_isOneVar_exists {AP : Type u} {V : Type v} {π : V}
    {ψ' : HyperLTL AP V} (hone : (HyperLTL.existsTrace π ψ').IsOneVar) :
    ∀ v ∈ insert π ψ'.allVars, v = π := by
  obtain ⟨π₀, hπ₀⟩ := (HyperLTL.isOneVar_iff _).mp hone
  have hπeq : π = π₀ :=
    hπ₀ π (by rw [HyperLTL.allVars_existsTrace]; exact Set.mem_insert _ _)
  subst hπeq
  exact fun v hv ↦ hπ₀ v (by rw [HyperLTL.allVars_existsTrace]; exact hv)

/-- A redundant outer universal quantifier over a closed universally quantified sentence
does not change sentence satisfaction over any team (including `∅`). -/
private theorem satSentence_forall_forall_of_isClosed {AP : Type u} {V : Type v}
    (π π' : V) {ψ'' : HyperLTL AP V} (hc' : (HyperLTL.forallTrace π' ψ'').IsClosed)
    (T : Team AP) :
    (HyperLTL.forallTrace π (.forallTrace π' ψ'')).satSentence T ↔
      (HyperLTL.forallTrace π' ψ'').satSentence T := by
  rw [HyperLTL.satSentence_iff, HyperLTL.sat_forallTrace_iff]
  constructor
  · intro hT
    by_cases hne : T.Nonempty
    · obtain ⟨t, ht⟩ := hne
      exact (HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mp (hT t ht)
    · rw [HyperLTL.satSentence_iff, HyperLTL.sat_forallTrace_iff]
      intro t ht
      exact False.elim (hne ⟨t, ht⟩)
  · intro hT t _
    exact (HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mpr hT

/-- A redundant outer existential quantifier over a closed existentially quantified sentence
does not change sentence satisfaction over any team (including `∅`). -/
private theorem satSentence_exists_exists_of_isClosed {AP : Type u} {V : Type v}
    (π π' : V) {ψ'' : HyperLTL AP V} (hc' : (HyperLTL.existsTrace π' ψ'').IsClosed)
    (T : Team AP) :
    (HyperLTL.existsTrace π (.existsTrace π' ψ'')).satSentence T ↔
      (HyperLTL.existsTrace π' ψ'').satSentence T := by
  rw [HyperLTL.satSentence_iff, HyperLTL.sat_existsTrace_iff]
  constructor
  · rintro ⟨_, _, hT⟩
    exact (HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mp hT
  · intro hT
    have hT' := (HyperLTL.satSentence_iff T _).mp hT
    obtain ⟨t, ht, _⟩ := (HyperLTL.sat_existsTrace_iff T _ π' ψ'').mp hT'
    exact ⟨t, ht, (HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mpr hT⟩

/-- Every closed `∀HyperLTL` sentence is equivalent over all teams to an `LTL` formula under
lax team semantics. -/
theorem exists_ltl_of_oneVarForall_closed {AP : Type u} {V : Type v} {ψ : HyperLTL AP V}
    (hc : ψ.IsClosed) (hu : ψ.IsOneVarUniversal) :
    ∃ α : TeamLTLFormula AP, α.IsLTL ∧ ∀ T : Team AP, ψ.satSentence T ↔ α.sat T := by
  obtain ⟨huniv, hone⟩ := (HyperLTL.isOneVarUniversal_iff ψ).mp hu
  induction ψ with
  | qf φ => exact False.elim (HyperLTL.not_isClosed_qf φ hc)
  | existsTrace π ψ' => exact False.elim (HyperLTL.not_isUniversal_existsTrace π ψ' huniv)
  | forallTrace π ψ' ih =>
      rw [HyperLTL.isUniversal_forallTrace_iff] at huniv
      have hall := allVars_eq_of_isOneVar_forall hone
      cases ψ' with
      | qf φ =>
          refine ⟨toLTL φ, isLTL_toLTL φ, fun T ↦ ?_⟩
          rw [HyperLTL.satSentence_iff, HyperLTL.sat_forallTrace_iff,
            TeamLTLFormula.sat_iff_forall_ltlSat (isLTL_toLTL φ) T]
          refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
          exact sat_toLTL T ((TraceAssign.empty AP V).update π t) π
            (fun v hv ↦ hall v (Set.mem_insert_of_mem π (by rw [HyperLTL.allVars_qf]; exact hv)))
            (TraceAssign.update_same _ π t)
      | existsTrace π' ψ'' =>
          exact False.elim (HyperLTL.not_isUniversal_existsTrace π' ψ'' huniv)
      | forallTrace π' ψ'' =>
          obtain ⟨hc', hone'⟩ :=
            sub_isClosed_isOneVar_of_quant hall (fun φ h ↦ by cases h)
          obtain ⟨α, hα, heq⟩ :=
            ih hc' ((HyperLTL.isOneVarUniversal_iff _).mpr ⟨huniv, hone'⟩) huniv hone'
          refine ⟨α, hα, fun T ↦ ?_⟩
          rw [satSentence_forall_forall_of_isClosed π π' hc' T, heq T]

/-- Every closed `QHyperLTL` sentence is equivalent over all teams to a `left-dc-TeamLTL(~)`
formula. -/
theorem exists_leftDC_of_oneVar_closed {AP : Type u} {V : Type v} {ψ : HyperLTL AP V}
    (hc : ψ.IsClosed) (hone : ψ.IsOneVar) :
    ∃ φ : TeamLTLFormula AP, φ.IsLeftDC ∧ ∀ T : Team AP, ψ.satSentence T ↔ φ.sat T := by
  induction ψ with
  | qf φ => exact False.elim (HyperLTL.not_isClosed_qf φ hc)
  | forallTrace π ψ' ih =>
      have hall := allVars_eq_of_isOneVar_forall hone
      cases ψ' with
      | qf φ =>
          refine ⟨toLTL φ, (isLTL_toLTL φ).isTeamLTLBoolOr.isLeftDC, fun T ↦ ?_⟩
          rw [HyperLTL.satSentence_iff, HyperLTL.sat_forallTrace_iff,
            TeamLTLFormula.sat_iff_forall_ltlSat (isLTL_toLTL φ) T]
          refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
          exact sat_toLTL T ((TraceAssign.empty AP V).update π t) π
            (fun v hv ↦ hall v (Set.mem_insert_of_mem π (by rw [HyperLTL.allVars_qf]; exact hv)))
            (TraceAssign.update_same _ π t)
      | existsTrace π' ψ'' =>
          obtain ⟨hc', hone'⟩ :=
            sub_isClosed_isOneVar_of_quant hall (fun φ h ↦ by cases h)
          obtain ⟨φ', hφ', heq⟩ := ih hc' hone'
          let p := φ'.someAtom
          let emp := TeamLTLFormula.and (.atom p) (.negAtom p)
          refine ⟨.boolOr emp φ',
            TeamLTLFormula.isLeftDC_boolOr_iff.mpr
              ⟨TeamLTLFormula.isLeftDC_and_iff.mpr
                ⟨TeamLTLFormula.isLeftDC_atom p, TeamLTLFormula.isLeftDC_negAtom p⟩, hφ'⟩,
            fun T ↦ ?_⟩
          rw [TeamLTLFormula.sat_boolOr_iff, ← heq T, HyperLTL.satSentence_iff,
            HyperLTL.sat_forallTrace_iff]
          have hemp : emp.sat T ↔ T = ∅ := by
            rw [TeamLTLFormula.sat_and_iff, TeamLTLFormula.sat_atom_iff,
              TeamLTLFormula.sat_negAtom_iff]
            constructor
            · rintro ⟨hpos, hneg⟩
              ext t
              simp only [Set.mem_empty_iff_false, iff_false]
              intro ht
              exact hneg t ht (hpos t ht)
            · rintro rfl
              exact ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
          rw [hemp]
          constructor
          · intro hT
            by_cases hne : T.Nonempty
            · obtain ⟨t, ht⟩ := hne
              exact Or.inr ((HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mp (hT t ht))
            · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
          · rintro (rfl | hsat) t ht
            · exact False.elim ht
            · exact (HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mpr hsat
      | forallTrace π' ψ'' =>
          obtain ⟨hc', hone'⟩ :=
            sub_isClosed_isOneVar_of_quant hall (fun φ h ↦ by cases h)
          obtain ⟨φ', hφ', heq⟩ := ih hc' hone'
          refine ⟨φ', hφ', fun T ↦ ?_⟩
          rw [satSentence_forall_forall_of_isClosed π π' hc' T, heq T]
  | existsTrace π ψ' ih =>
      have hall := allVars_eq_of_isOneVar_exists hone
      cases ψ' with
      | qf φ =>
          refine ⟨(toLTL φ).existsTrace, (isLTL_toLTL φ).existsTrace_isLeftDC, fun T ↦ ?_⟩
          rw [HyperLTL.satSentence_iff, HyperLTL.sat_existsTrace_iff,
            TeamLTLFormula.sat_existsTrace_iff_exists_ltlSat (isLTL_toLTL φ) T]
          refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
          exact sat_toLTL T ((TraceAssign.empty AP V).update π t) π
            (fun v hv ↦ hall v (Set.mem_insert_of_mem π (by rw [HyperLTL.allVars_qf]; exact hv)))
            (TraceAssign.update_same _ π t)
      | existsTrace π' ψ'' =>
          obtain ⟨hc', hone'⟩ :=
            sub_isClosed_isOneVar_of_quant hall (fun φ h ↦ by cases h)
          obtain ⟨φ', hφ', heq⟩ := ih hc' hone'
          refine ⟨φ', hφ', fun T ↦ ?_⟩
          rw [satSentence_exists_exists_of_isClosed π π' hc' T, heq T]
      | forallTrace π' ψ'' =>
          obtain ⟨hc', hone'⟩ :=
            sub_isClosed_isOneVar_of_quant hall (fun φ h ↦ by cases h)
          obtain ⟨φ', hφ', heq⟩ := ih hc' hone'
          let p := φ'.someAtom
          let nonemp := TeamLTLFormula.boolNeg (.and (.atom p) (.negAtom p))
          refine ⟨.and nonemp φ',
            TeamLTLFormula.isLeftDC_and_iff.mpr
              ⟨TeamLTLFormula.isLeftDC_boolNeg_iff.mpr
                (TeamLTLFormula.isLeftDC_and_iff.mpr
                  ⟨TeamLTLFormula.isLeftDC_atom p, TeamLTLFormula.isLeftDC_negAtom p⟩), hφ'⟩,
            fun T ↦ ?_⟩
          rw [TeamLTLFormula.sat_and_iff, ← heq T, HyperLTL.satSentence_iff,
            HyperLTL.sat_existsTrace_iff]
          have hnonemp : nonemp.sat T ↔ T.Nonempty := by
            rw [TeamLTLFormula.sat_boolNeg_iff, TeamLTLFormula.sat_and_iff,
              TeamLTLFormula.sat_atom_iff, TeamLTLFormula.sat_negAtom_iff]
            constructor
            · intro hnot
              by_contra hemp
              apply hnot
              exact ⟨fun t ht ↦ False.elim (hemp ⟨t, ht⟩), fun t ht ↦ False.elim (hemp ⟨t, ht⟩)⟩
            · rintro ⟨t, ht⟩ ⟨hpos, hneg⟩
              exact hneg t ht (hpos t ht)
          rw [hnonemp]
          constructor
          · rintro ⟨t, ht, hT⟩
            exact ⟨⟨t, ht⟩, (HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mp hT⟩
          · rintro ⟨⟨t, ht⟩, hsat⟩
            exact ⟨t, ht, (HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mpr hsat⟩

/-- Every closed `QHyperLTL` sentence is equivalent over all teams to a `BC(∀HyperLTL)`
sentence. -/
theorem exists_bc_oneVarForall_of_oneVar_closed {AP : Type u} {V : Type v} {ψ : HyperLTL AP V}
    (hc : ψ.IsClosed) (hone : ψ.IsOneVar) :
    ∃ Φ : BoolClosure (HyperLTL AP V),
      Φ.AllAtoms (fun χ ↦ χ.IsClosed ∧ χ.IsOneVarUniversal) ∧
      ∀ T : Team AP, ψ.satSentence T ↔ Φ.eval (fun χ ↦ χ.satSentence T) := by
  induction ψ with
  | qf φ => exact False.elim (HyperLTL.not_isClosed_qf φ hc)
  | forallTrace π ψ' ih =>
      have hall := allVars_eq_of_isOneVar_forall hone
      cases ψ' with
      | qf φ =>
          refine ⟨.atom (.forallTrace π (.qf φ)),
            (BoolClosure.allAtoms_atom _ _).mpr
              ⟨hc, (HyperLTL.isOneVarUniversal_iff _).mpr
                ⟨(HyperLTL.isUniversal_forallTrace_iff π _).mpr (HyperLTL.isUniversal_qf φ),
                  hone⟩⟩,
            fun T ↦ (BoolClosure.eval_atom _ _).symm⟩
      | existsTrace π' ψ'' =>
          obtain ⟨hc', hone'⟩ :=
            sub_isClosed_isOneVar_of_quant hall (fun φ h ↦ by cases h)
          obtain ⟨Φ', hΦ', heq⟩ := ih hc' hone'
          let a := (HyperLTL.existsTrace π' ψ'').someAtom
          let empH : HyperLTL AP V :=
            .forallTrace π (.qf (HyperLTLQF.and (.atom a π) (.neg (.atom a π))))
          have hempH_closed : empH.IsClosed ∧ empH.IsOneVarUniversal := by
            have hfv : (HyperLTLQF.and (.atom a π) (.neg (.atom a π))).freeVars = {π} := by
              simp
            refine ⟨?_, (HyperLTL.isOneVarUniversal_iff _).mpr
              ⟨(HyperLTL.isUniversal_forallTrace_iff π _).mpr (HyperLTL.isUniversal_qf _),
                (HyperLTL.isOneVar_iff _).mpr ⟨π, fun v hv ↦ ?_⟩⟩⟩
            · rw [HyperLTL.isClosed_iff, HyperLTL.freeVars_forallTrace, HyperLTL.freeVars_qf,
                hfv, Set.sdiff_self]
            · rw [HyperLTL.allVars_forallTrace, HyperLTL.allVars_qf, hfv] at hv
              rcases Set.mem_insert_iff.mp hv with rfl | hmem
              · rfl
              · exact Set.mem_singleton_iff.mp hmem
          have hempH_sat : ∀ T : Team AP, empH.satSentence T ↔ T = ∅ := by
            intro T
            rw [HyperLTL.satSentence_iff, HyperLTL.sat_forallTrace_iff]
            constructor
            · intro hT
              ext t
              simp only [Set.mem_empty_iff_false, iff_false]
              intro ht
              have hcon := hT t ht
              rw [HyperLTL.sat_qf_iff, HyperLTLQF.sat_and_iff, HyperLTLQF.sat_neg_iff] at hcon
              exact hcon.2 hcon.1
            · rintro rfl _ h
              exact False.elim h
          refine ⟨.or (.atom empH) Φ',
            (BoolClosure.allAtoms_or_iff _ _ _).mpr
              ⟨(BoolClosure.allAtoms_atom _ _).mpr hempH_closed, hΦ'⟩,
            fun T ↦ ?_⟩
          rw [BoolClosure.eval_or, BoolClosure.eval_atom, hempH_sat T, ← heq T,
            HyperLTL.satSentence_iff, HyperLTL.sat_forallTrace_iff]
          constructor
          · intro hT
            by_cases hne : T.Nonempty
            · obtain ⟨t, ht⟩ := hne
              exact Or.inr ((HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mp (hT t ht))
            · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
          · rintro (rfl | hsat) t ht
            · exact False.elim ht
            · exact (HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mpr hsat
      | forallTrace π' ψ'' =>
          obtain ⟨hc', hone'⟩ :=
            sub_isClosed_isOneVar_of_quant hall (fun φ h ↦ by cases h)
          obtain ⟨Φ', hΦ', heq⟩ := ih hc' hone'
          refine ⟨Φ', hΦ', fun T ↦ ?_⟩
          rw [satSentence_forall_forall_of_isClosed π π' hc' T, heq T]
  | existsTrace π ψ' ih =>
      have hall := allVars_eq_of_isOneVar_exists hone
      cases ψ' with
      | qf φ =>
          let dualψ : HyperLTL AP V := .forallTrace π (.qf (.neg φ))
          have hdual_closed : dualψ.IsClosed ∧ dualψ.IsOneVarUniversal := by
            refine ⟨?_, (HyperLTL.isOneVarUniversal_iff _).mpr
              ⟨(HyperLTL.isUniversal_forallTrace_iff π _).mpr (HyperLTL.isUniversal_qf _),
                (HyperLTL.isOneVar_iff _).mpr ⟨π, fun v hv ↦ ?_⟩⟩⟩
            · rw [HyperLTL.isClosed_iff, HyperLTL.freeVars_forallTrace, HyperLTL.freeVars_qf,
                HyperLTLQF.freeVars_neg]
              have hc' := (HyperLTL.isClosed_iff _).mp hc
              rw [HyperLTL.freeVars_existsTrace, HyperLTL.freeVars_qf] at hc'
              exact hc'
            · rw [HyperLTL.allVars_forallTrace, HyperLTL.allVars_qf,
                HyperLTLQF.freeVars_neg] at hv
              exact hall v (by rw [HyperLTL.allVars_qf]; exact hv)
          refine ⟨.neg (.atom dualψ),
            (BoolClosure.allAtoms_neg_iff _ _).mpr
              ((BoolClosure.allAtoms_atom _ _).mpr hdual_closed),
            fun T ↦ ?_⟩
          rw [BoolClosure.eval_neg, BoolClosure.eval_atom, HyperLTL.satSentence_iff,
            HyperLTL.satSentence_iff]
          have hdual := HyperLTL.sat_dual T (TraceAssign.empty AP V) (.existsTrace π (.qf φ))
          rw [HyperLTL.dual_existsTrace, HyperLTL.dual_qf] at hdual
          rw [hdual, Classical.not_not]
      | existsTrace π' ψ'' =>
          obtain ⟨hc', hone'⟩ :=
            sub_isClosed_isOneVar_of_quant hall (fun φ h ↦ by cases h)
          obtain ⟨Φ', hΦ', heq⟩ := ih hc' hone'
          refine ⟨Φ', hΦ', fun T ↦ ?_⟩
          rw [satSentence_exists_exists_of_isClosed π π' hc' T, heq T]
      | forallTrace π' ψ'' =>
          obtain ⟨hc', hone'⟩ :=
            sub_isClosed_isOneVar_of_quant hall (fun φ h ↦ by cases h)
          obtain ⟨Φ', hΦ', heq⟩ := ih hc' hone'
          let a := (HyperLTL.forallTrace π' ψ'').someAtom
          let empH : HyperLTL AP V :=
            .forallTrace π (.qf (HyperLTLQF.and (.atom a π) (.neg (.atom a π))))
          have hempH_closed : empH.IsClosed ∧ empH.IsOneVarUniversal := by
            have hfv : (HyperLTLQF.and (.atom a π) (.neg (.atom a π))).freeVars = {π} := by
              simp
            refine ⟨?_, (HyperLTL.isOneVarUniversal_iff _).mpr
              ⟨(HyperLTL.isUniversal_forallTrace_iff π _).mpr (HyperLTL.isUniversal_qf _),
                (HyperLTL.isOneVar_iff _).mpr ⟨π, fun v hv ↦ ?_⟩⟩⟩
            · rw [HyperLTL.isClosed_iff, HyperLTL.freeVars_forallTrace, HyperLTL.freeVars_qf,
                hfv, Set.sdiff_self]
            · rw [HyperLTL.allVars_forallTrace, HyperLTL.allVars_qf, hfv] at hv
              rcases Set.mem_insert_iff.mp hv with rfl | hmem
              · rfl
              · exact Set.mem_singleton_iff.mp hmem
          have hempH_sat : ∀ T : Team AP, empH.satSentence T ↔ T = ∅ := by
            intro T
            rw [HyperLTL.satSentence_iff, HyperLTL.sat_forallTrace_iff]
            constructor
            · intro hT
              ext t
              simp only [Set.mem_empty_iff_false, iff_false]
              intro ht
              have hcon := hT t ht
              rw [HyperLTL.sat_qf_iff, HyperLTLQF.sat_and_iff, HyperLTLQF.sat_neg_iff] at hcon
              exact hcon.2 hcon.1
            · rintro rfl _ h
              exact False.elim h
          refine ⟨.and (.neg (.atom empH)) Φ',
            (BoolClosure.allAtoms_and_iff _ _ _).mpr
              ⟨(BoolClosure.allAtoms_neg_iff _ _).mpr
                ((BoolClosure.allAtoms_atom _ _).mpr hempH_closed), hΦ'⟩,
            fun T ↦ ?_⟩
          rw [BoolClosure.eval_and, BoolClosure.eval_neg, BoolClosure.eval_atom, hempH_sat T,
            ← heq T, HyperLTL.satSentence_iff, HyperLTL.sat_existsTrace_iff]
          constructor
          · rintro ⟨t, ht, hT⟩
            exact ⟨Set.nonempty_iff_ne_empty.mp ⟨t, ht⟩,
              (HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mp hT⟩
          · rintro ⟨hne, hsat⟩
            obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.mpr hne
            exact ⟨t, ht, (HyperLTL.sat_iff_satSentence_of_isClosed hc' _).mpr hsat⟩

/-! ## Nonempty List Disjunction Helpers for `PosBoolClosure` and `BoolClosure` -/

/-- Nonempty iterated disjunction in `PosBoolClosure`. -/
private def pbcBigOr {L : Type _} : (l : List (PosBoolClosure L)) → l ≠ [] → PosBoolClosure L
  | [Φ], _ => Φ
  | Φ :: Ψ :: l, _ => .or Φ (pbcBigOr (Ψ :: l) (List.cons_ne_nil _ _))

private theorem pbcBigOr_eval_iff {L : Type _} (sat : L → Prop) :
    ∀ (l : List (PosBoolClosure L)) (hl : l ≠ []),
      (pbcBigOr l hl).eval sat ↔ ∃ Φ ∈ l, Φ.eval sat
  | [], hl => False.elim (hl rfl)
  | [Φ], _ => by simp [pbcBigOr]
  | Φ :: Ψ :: l, _ => by
      simp only [pbcBigOr, PosBoolClosure.eval_or,
        pbcBigOr_eval_iff sat (Ψ :: l) (List.cons_ne_nil _ _)]
      constructor
      · rintro (hΦ | ⟨χ, hχ, hs⟩)
        · exact ⟨Φ, List.mem_cons_self, hΦ⟩
        · exact ⟨χ, List.mem_cons_of_mem Φ hχ, hs⟩
      · rintro ⟨χ, hχ, hs⟩
        rcases List.mem_cons.mp hχ with rfl | hmem
        · exact Or.inl hs
        · exact Or.inr ⟨χ, hmem, hs⟩

private theorem pbcBigOr_allAtoms {L : Type _} {P : L → Prop} :
    ∀ (l : List (PosBoolClosure L)) (hl : l ≠ []),
      (∀ Φ ∈ l, Φ.AllAtoms P) → (pbcBigOr l hl).AllAtoms P
  | [], hl, _ => False.elim (hl rfl)
  | [Φ], _, hall => hall Φ List.mem_cons_self
  | Φ :: Ψ :: l, _, hall =>
      (PosBoolClosure.allAtoms_or_iff P _ _).mpr
        ⟨hall Φ List.mem_cons_self,
          pbcBigOr_allAtoms (Ψ :: l) (List.cons_ne_nil _ _)
            (fun χ hχ ↦ hall χ (List.mem_cons_of_mem Φ hχ))⟩

/-- Nonempty iterated disjunction in `BoolClosure`. -/
private def bcBigOr {L : Type _} : (l : List (BoolClosure L)) → l ≠ [] → BoolClosure L
  | [Φ], _ => Φ
  | Φ :: Ψ :: l, _ => .or Φ (bcBigOr (Ψ :: l) (List.cons_ne_nil _ _))

private theorem bcBigOr_eval_iff {L : Type _} (sat : L → Prop) :
    ∀ (l : List (BoolClosure L)) (hl : l ≠ []),
      (bcBigOr l hl).eval sat ↔ ∃ Φ ∈ l, Φ.eval sat
  | [], hl => False.elim (hl rfl)
  | [Φ], _ => by simp [bcBigOr]
  | Φ :: Ψ :: l, _ => by
      simp only [bcBigOr, BoolClosure.eval_or,
        bcBigOr_eval_iff sat (Ψ :: l) (List.cons_ne_nil _ _)]
      constructor
      · rintro (hΦ | ⟨χ, hχ, hs⟩)
        · exact ⟨Φ, List.mem_cons_self, hΦ⟩
        · exact ⟨χ, List.mem_cons_of_mem Φ hχ, hs⟩
      · rintro ⟨χ, hχ, hs⟩
        rcases List.mem_cons.mp hχ with rfl | hmem
        · exact Or.inl hs
        · exact Or.inr ⟨χ, hmem, hs⟩

private theorem bcBigOr_allAtoms {L : Type _} {P : L → Prop} :
    ∀ (l : List (BoolClosure L)) (hl : l ≠ []),
      (∀ Φ ∈ l, Φ.AllAtoms P) → (bcBigOr l hl).AllAtoms P
  | [], hl, _ => False.elim (hl rfl)
  | [Φ], _, hall => hall Φ List.mem_cons_self
  | Φ :: Ψ :: l, _, hall =>
      (BoolClosure.allAtoms_or_iff P _ _).mpr
        ⟨hall Φ List.mem_cons_self,
          bcBigOr_allAtoms (Ψ :: l) (List.cons_ne_nil _ _)
            (fun χ hχ ↦ hall χ (List.mem_cons_of_mem Φ hχ))⟩

/-! ## Theorem 1, Corollary 1, and Strict-Separation Remark -/

/-- Theorem 1 (`thm:teamltl=pbcovuhyltl`, `main.tex:1343-1453`):
`TeamLTL^l(⋎) ≡ PBC(∀HyperLTL)` over all teams `T` (restricting `PBC(∀HyperLTL)` to closed
sentences). -/
theorem teamLTLBoolOr_equiv_pbc_oneVarForallHyperLTL {AP : Type u} {V : Type v} [Nonempty V] :
    LogicEquiv (Team AP)
      (fun T φ ↦ φ.sat T)
      (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
      TeamLTLFormula.IsTeamLTLBoolOr
      (PosBoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVarUniversal) := by
  rw [logicEquiv_iff, logicLe_iff, logicLe_iff]
  constructor
  · -- Forward direction: TeamLTL^l(⋎) ≤ PBC(∀HyperLTL)
    intro φ hφ
    obtain ⟨π⟩ := ‹Nonempty V›
    obtain ⟨l, hne, hltl, hsat⟩ := TeamLTLFormula.exists_boolOrDNF_of_isTeamLTLBoolOr hφ
    let mapped : List (PosBoolClosure (HyperLTL AP V)) :=
      l.map fun α ↦ .atom (.forallTrace π (.qf (hyperify π α)))
    have hne' : mapped ≠ [] := mt List.map_eq_nil_iff.mp hne
    refine ⟨pbcBigOr mapped hne', pbcBigOr_allAtoms mapped hne' ?_, fun T ↦ ?_⟩
    · intro Φ hΦ
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hΦ
      exact (PosBoolClosure.allAtoms_atom _ _).mpr
        (isClosed_isOneVarUniversal_forall_hyperify π α)
    · rw [hsat T, pbcBigOr_eval_iff]
      constructor
      · rintro ⟨α, hα, hTα⟩
        refine ⟨.atom (.forallTrace π (.qf (hyperify π α))),
          List.mem_map.mpr ⟨α, hα, rfl⟩, ?_⟩
        rw [PosBoolClosure.eval_atom, HyperLTL.satSentence_iff, HyperLTL.sat_forallTrace_iff]
        intro t ht
        exact (sat_hyperify T ((TraceAssign.empty AP V).update π t) π (hltl α hα)
          (TraceAssign.update_same _ π t)).mpr (hTα t ht)
      · rintro ⟨Φ, hΦ, hTΦ⟩
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hΦ
        rw [PosBoolClosure.eval_atom, HyperLTL.satSentence_iff, HyperLTL.sat_forallTrace_iff] at hTΦ
        refine ⟨α, hα, fun t ht ↦ ?_⟩
        exact (sat_hyperify T ((TraceAssign.empty AP V).update π t) π (hltl α hα)
          (TraceAssign.update_same _ π t)).mp (hTΦ t ht)
  · -- Converse direction: PBC(∀HyperLTL) ≤ TeamLTL^l(⋎)
    intro Φ hΦ
    induction Φ with
    | atom ψ =>
        obtain ⟨hc, hu⟩ := (PosBoolClosure.allAtoms_atom _ ψ).mp hΦ
        obtain ⟨α, hα, heq⟩ := exists_ltl_of_oneVarForall_closed hc hu
        refine ⟨α, hα.isTeamLTLBoolOr, fun T ↦ ?_⟩
        rw [PosBoolClosure.eval_atom, heq T]
    | and Φ₁ Φ₂ ih₁ ih₂ =>
        obtain ⟨h₁, h₂⟩ := (PosBoolClosure.allAtoms_and_iff _ Φ₁ Φ₂).mp hΦ
        obtain ⟨φ₁, hφ₁, heq₁⟩ := ih₁ h₁
        obtain ⟨φ₂, hφ₂, heq₂⟩ := ih₂ h₂
        refine ⟨.and φ₁ φ₂, TeamLTLFormula.isTeamLTLBoolOr_and_iff.mpr ⟨hφ₁, hφ₂⟩, fun T ↦ ?_⟩
        rw [PosBoolClosure.eval_and, TeamLTLFormula.sat_and_iff, heq₁ T, heq₂ T]
    | or Φ₁ Φ₂ ih₁ ih₂ =>
        obtain ⟨h₁, h₂⟩ := (PosBoolClosure.allAtoms_or_iff _ Φ₁ Φ₂).mp hΦ
        obtain ⟨φ₁, hφ₁, heq₁⟩ := ih₁ h₁
        obtain ⟨φ₂, hφ₂, heq₂⟩ := ih₂ h₂
        refine ⟨.boolOr φ₁ φ₂,
          TeamLTLFormula.isTeamLTLBoolOr_boolOr_iff.mpr ⟨hφ₁, hφ₂⟩, fun T ↦ ?_⟩
        rw [PosBoolClosure.eval_or, TeamLTLFormula.sat_boolOr_iff, heq₁ T, heq₂ T]

/-- Corollary 1 (`cor:teamltl(clor)leqUhyltl`, `main.tex:1460-1462`):
`TeamLTL^l(⋎) ≤ ∀*HyperLTL` over all teams `T` (restricting `∀*HyperLTL` to closed sentences). -/
theorem teamLTLBoolOr_le_forallStarHyperLTL {AP : Type u} {V : Type v} [Infinite V] :
    LogicLe (Team AP)
      (fun T φ ↦ φ.sat T)
      (fun T ψ ↦ ψ.satSentence T)
      TeamLTLFormula.IsTeamLTLBoolOr
      (fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsUniversal) := by
  have h1 := (logicEquiv_iff _ _ _ _ _).mp
    (teamLTLBoolOr_equiv_pbc_oneVarForallHyperLTL (AP := AP) (V := V)) |>.1
  have h2 : LogicLe (Team AP)
      (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
      (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
      (PosBoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVarUniversal)
      (PosBoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsUniversal) := by
    rw [logicLe_iff]
    intro Φ hΦ
    exact ⟨Φ, hΦ.mono fun ψ ⟨hc, hu⟩ ↦ ⟨hc, ((HyperLTL.isOneVarUniversal_iff ψ).mp hu).1⟩,
      fun _ ↦ Iff.rfl⟩
  have h3 := (logicEquiv_iff _ _ _ _ _).mp
    (HyperLTL.pbc_forallStarHyperLTL_equiv_sentences (AP := AP) (V := V)) |>.1
  exact (h1.trans h2).trans h3

/-- Inline remark (`main.tex:1473-1484`): closed `∀HyperLTL` sentences are expressively
equivalent to `TeamLTL^l` (i.e., `LTL`). -/
theorem oneVarForallHyperLTL_equiv_teamLTL {AP : Type u} {V : Type v} [Nonempty V] :
    LogicEquiv (Team AP)
      (fun T ψ ↦ ψ.satSentence T)
      (fun T φ ↦ φ.sat T)
      (fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVarUniversal)
      TeamLTLFormula.IsLTL := by
  rw [logicEquiv_iff, logicLe_iff, logicLe_iff]
  constructor
  · intro ψ ⟨hc, hu⟩
    exact exists_ltl_of_oneVarForall_closed hc hu
  · intro φ hφ
    obtain ⟨π⟩ := ‹Nonempty V›
    refine ⟨.forallTrace π (.qf (hyperify π φ)),
      isClosed_isOneVarUniversal_forall_hyperify π φ, fun T ↦ ?_⟩
    rw [TeamLTLFormula.sat_iff_forall_ltlSat hφ T, HyperLTL.satSentence_iff,
      HyperLTL.sat_forallTrace_iff]
    refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
    exact (sat_hyperify T ((TraceAssign.empty AP V).update π t) π hφ
      (TraceAssign.update_same _ π t)).symm

/-- Every closed `∀HyperLTL` sentence has the flatness property (`main.tex:1477-1478`). -/
theorem oneVarForallHyperLTL_flat {AP : Type u} {V : Type v} {ψ : HyperLTL AP V}
    (hc : ψ.IsClosed) (hu : ψ.IsOneVarUniversal) (T : Team AP) :
    ψ.satSentence T ↔ ∀ t ∈ T, ψ.satSentence {t} := by
  obtain ⟨α, hα, heq⟩ := exists_ltl_of_oneVarForall_closed hc hu
  rw [heq T]
  have hflat := (TeamLTLFormula.isFlat_iff α).mp (TeamLTLFormula.isFlat_of_isLTL hα) T
  rw [hflat]
  exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ (heq {t}).symm

/-- Inline remark (`main.tex:1473-1480`): `∀HyperLTL` is strictly less expressive than
`PBC(∀HyperLTL)` (for nonempty `AP` and `V`), since `∀HyperLTL` is flat while
`PBC(∀HyperLTL) ≡ TeamLTL^l(⋎)` is not flat. -/
theorem oneVarForallHyperLTL_strictly_lt_pbc {AP : Type u} {V : Type v}
    [Nonempty AP] [Nonempty V] :
    LogicLe (Team AP)
        (fun T ψ ↦ ψ.satSentence T)
        (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
        (fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVarUniversal)
        (PosBoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVarUniversal) ∧
      ¬ LogicLe (Team AP)
        (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
        (fun T ψ ↦ ψ.satSentence T)
        (PosBoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVarUniversal)
        (fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVarUniversal) := by
  constructor
  · rw [logicLe_iff]
    intro ψ hψ
    exact ⟨.atom ψ, (PosBoolClosure.allAtoms_atom _ ψ).mpr hψ,
      fun _ ↦ (PosBoolClosure.eval_atom _ _).symm⟩
  · intro hle
    obtain ⟨φ, hφ, hnotflat⟩ := TeamLTLFormula.not_all_isFlat_teamLTLBoolOr (AP := AP)
    have hcomp := ((logicEquiv_iff _ _ _ _ _).mp
      (teamLTLBoolOr_equiv_pbc_oneVarForallHyperLTL (AP := AP) (V := V))).1.trans hle
    obtain ⟨ψ, ⟨hc, hu⟩, heq⟩ := (logicLe_iff _ _ _ _ _).mp hcomp φ hφ
    apply hnotflat
    rw [TeamLTLFormula.isFlat_iff]
    intro T
    rw [heq T, oneVarForallHyperLTL_flat hc hu T]
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ (heq {t}).symm

/-! ## Theorem 2: `left-dc-TeamLTL^l(~) ≡ BC(QHyperLTL) ≡ BC(∀HyperLTL)` -/

/-- First equivalence of Theorem 2 (`thm:teamltlsim=bcovuhyltl`, `main.tex:1486-1641`):
`left-dc-TeamLTL^l(~) ≡ BC(QHyperLTL)` over all teams `T` (restricting `BC(QHyperLTL)` to
closed sentences). -/
theorem leftDCTeamLTLBoolNeg_equiv_bc_oneVarHyperLTL {AP : Type u} {V : Type v} [Nonempty V] :
    LogicEquiv (Team AP)
      (fun T φ ↦ φ.sat T)
      (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
      TeamLTLFormula.IsLeftDC
      (BoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVar) := by
  rw [logicEquiv_iff, logicLe_iff, logicLe_iff]
  constructor
  · -- Forward direction: left-dc-TeamLTL^l(~) ≤ BC(QHyperLTL)
    intro φ hφ
    obtain ⟨π⟩ := ‹Nonempty V›
    obtain ⟨clauses, hne, hltl, hsat⟩ := TeamLTLFormula.exists_quasiFlatNF_of_isLeftDC hφ
    let encodeClause :
        (TeamLTLFormula AP × List (TeamLTLFormula AP)) → BoolClosure (HyperLTL AP V) :=
      fun c ↦
        c.2.foldl
          (fun acc β ↦ .and acc (.atom (.existsTrace π (.qf (hyperify π β)))))
          (.atom (.forallTrace π (.qf (hyperify π c.1))))
    have hencode_atoms : ∀ c ∈ clauses,
        (encodeClause c).AllAtoms (fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVar) := by
      intro c _
      have hfold : ∀ (acc : BoolClosure (HyperLTL AP V)) (l : List (TeamLTLFormula AP)),
          acc.AllAtoms (fun ψ ↦ ψ.IsClosed ∧ ψ.IsOneVar) →
            (l.foldl (fun a β ↦ .and a (.atom (.existsTrace π (.qf (hyperify π β))))) acc).AllAtoms
              (fun ψ ↦ ψ.IsClosed ∧ ψ.IsOneVar) := by
        intro acc l
        induction l generalizing acc with
        | nil => intro hacc; exact hacc
        | cons β _ ih =>
            intro hacc
            exact ih _ ((BoolClosure.allAtoms_and_iff _ _ _).mpr
              ⟨hacc, (BoolClosure.allAtoms_atom _ _).mpr (isClosed_isOneVar_exists_hyperify π β)⟩)
      have hbase := isClosed_isOneVarUniversal_forall_hyperify π c.1
      exact hfold _ c.2 ((BoolClosure.allAtoms_atom _ _).mpr
        ⟨hbase.1, ((HyperLTL.isOneVarUniversal_iff _).mp hbase.2).2⟩)
    have hencode_eval : ∀ (T : Team AP) (c : TeamLTLFormula AP × List (TeamLTLFormula AP)),
        c.1.IsLTL → (∀ β ∈ c.2, β.IsLTL) →
          ((encodeClause c).eval (fun ψ ↦ ψ.satSentence T) ↔
            (∀ t ∈ T, c.1.ltlSat t) ∧ ∀ β ∈ c.2, ∃ t ∈ T, β.ltlSat t) := by
      intro T c hc₁ hc₂
      have hfold : ∀ (acc : BoolClosure (HyperLTL AP V)) (l : List (TeamLTLFormula AP)),
          (∀ β ∈ l, β.IsLTL) →
            ((l.foldl (fun a β ↦ .and a (.atom (.existsTrace π (.qf (hyperify π β))))) acc).eval
                (fun ψ ↦ ψ.satSentence T) ↔
              acc.eval (fun ψ ↦ ψ.satSentence T) ∧ ∀ β ∈ l, ∃ t ∈ T, β.ltlSat t) := by
        intro acc l
        induction l generalizing acc with
        | nil => intro _; simp
        | cons β l ih =>
            intro hl
            have hβ : β.IsLTL := hl β List.mem_cons_self
            have hl' : ∀ γ ∈ l, γ.IsLTL := fun γ hγ ↦ hl γ (List.mem_cons_of_mem β hγ)
            rw [List.foldl_cons, ih _ hl', BoolClosure.eval_and, BoolClosure.eval_atom,
              HyperLTL.satSentence_iff, HyperLTL.sat_existsTrace_iff]
            have hex : (∃ t ∈ T, (HyperLTL.qf (hyperify π β)).sat T
                ((TraceAssign.empty AP V).update π t)) ↔ ∃ t ∈ T, β.ltlSat t :=
              exists_congr fun t ↦ and_congr_right fun _ ↦
                sat_hyperify T _ π hβ (TraceAssign.update_same _ π t)
            rw [hex]
            constructor
            · rintro ⟨⟨hacc, hβt⟩, hall⟩
              refine ⟨hacc, fun γ hγ ↦ ?_⟩
              rcases List.mem_cons.mp hγ with rfl | hmem
              · exact hβt
              · exact hall γ hmem
            · rintro ⟨hacc, hall⟩
              exact ⟨⟨hacc, hall β List.mem_cons_self⟩,
                fun γ hγ ↦ hall γ (List.mem_cons_of_mem β hγ)⟩
      rw [hfold _ c.2 hc₂, BoolClosure.eval_atom, HyperLTL.satSentence_iff,
        HyperLTL.sat_forallTrace_iff]
      refine and_congr_left fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
      exact sat_hyperify T _ π hc₁ (TraceAssign.update_same _ π t)
    let mapped : List (BoolClosure (HyperLTL AP V)) := clauses.map encodeClause
    have hne' : mapped ≠ [] := mt List.map_eq_nil_iff.mp hne
    refine ⟨bcBigOr mapped hne', bcBigOr_allAtoms mapped hne' ?_, fun T ↦ ?_⟩
    · intro Φ hΦ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hΦ
      exact hencode_atoms c hc
    · rw [hsat T, bcBigOr_eval_iff]
      constructor
      · rintro ⟨c, hc, hTc⟩
        exact ⟨encodeClause c, List.mem_map.mpr ⟨c, hc, rfl⟩,
          (hencode_eval T c (hltl c hc).1 (hltl c hc).2).mpr hTc⟩
      · rintro ⟨Φ, hΦ, hTΦ⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hΦ
        exact ⟨c, hc, (hencode_eval T c (hltl c hc).1 (hltl c hc).2).mp hTΦ⟩
  · -- Converse direction: BC(QHyperLTL) ≤ left-dc-TeamLTL^l(~)
    intro Φ hΦ
    induction Φ with
    | atom ψ =>
        obtain ⟨hc, hone⟩ := (BoolClosure.allAtoms_atom _ ψ).mp hΦ
        obtain ⟨φ, hφ, heq⟩ := exists_leftDC_of_oneVar_closed hc hone
        refine ⟨φ, hφ, fun T ↦ ?_⟩
        rw [BoolClosure.eval_atom, heq T]
    | and Φ₁ Φ₂ ih₁ ih₂ =>
        obtain ⟨h₁, h₂⟩ := (BoolClosure.allAtoms_and_iff _ Φ₁ Φ₂).mp hΦ
        obtain ⟨φ₁, hφ₁, heq₁⟩ := ih₁ h₁
        obtain ⟨φ₂, hφ₂, heq₂⟩ := ih₂ h₂
        refine ⟨.and φ₁ φ₂, TeamLTLFormula.isLeftDC_and_iff.mpr ⟨hφ₁, hφ₂⟩, fun T ↦ ?_⟩
        rw [BoolClosure.eval_and, TeamLTLFormula.sat_and_iff, heq₁ T, heq₂ T]
    | or Φ₁ Φ₂ ih₁ ih₂ =>
        obtain ⟨h₁, h₂⟩ := (BoolClosure.allAtoms_or_iff _ Φ₁ Φ₂).mp hΦ
        obtain ⟨φ₁, hφ₁, heq₁⟩ := ih₁ h₁
        obtain ⟨φ₂, hφ₂, heq₂⟩ := ih₂ h₂
        refine ⟨.boolOr φ₁ φ₂, TeamLTLFormula.isLeftDC_boolOr_iff.mpr ⟨hφ₁, hφ₂⟩, fun T ↦ ?_⟩
        rw [BoolClosure.eval_or, TeamLTLFormula.sat_boolOr_iff, heq₁ T, heq₂ T]
    | neg Φ₁ ih₁ =>
        obtain ⟨φ₁, hφ₁, heq₁⟩ := ih₁ ((BoolClosure.allAtoms_neg_iff _ Φ₁).mp hΦ)
        refine ⟨.boolNeg φ₁, TeamLTLFormula.isLeftDC_boolNeg_iff.mpr hφ₁, fun T ↦ ?_⟩
        rw [BoolClosure.eval_neg, TeamLTLFormula.sat_boolNeg_iff, heq₁ T]

/-- Second equivalence of Theorem 2 (`thm:teamltlsim=bcovuhyltl`, `main.tex:1486-1641`):
`BC(QHyperLTL) ≡ BC(∀HyperLTL)` over all teams `T` (on closed sentences). -/
theorem bc_oneVarHyperLTL_equiv_bc_oneVarForallHyperLTL {AP : Type u} {V : Type v} :
    LogicEquiv (Team AP)
      (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
      (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
      (BoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVar)
      (BoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVarUniversal) := by
  rw [logicEquiv_iff, logicLe_iff, logicLe_iff]
  constructor
  · intro Φ hΦ
    induction Φ with
    | atom ψ =>
        obtain ⟨hc, hone⟩ := (BoolClosure.allAtoms_atom _ ψ).mp hΦ
        obtain ⟨Ψ, hΨ, heq⟩ := exists_bc_oneVarForall_of_oneVar_closed hc hone
        refine ⟨Ψ, hΨ, fun T ↦ ?_⟩
        rw [BoolClosure.eval_atom, heq T]
    | and Φ₁ Φ₂ ih₁ ih₂ =>
        obtain ⟨h₁, h₂⟩ := (BoolClosure.allAtoms_and_iff _ Φ₁ Φ₂).mp hΦ
        obtain ⟨Ψ₁, hΨ₁, heq₁⟩ := ih₁ h₁
        obtain ⟨Ψ₂, hΨ₂, heq₂⟩ := ih₂ h₂
        refine ⟨.and Ψ₁ Ψ₂, (BoolClosure.allAtoms_and_iff _ _ _).mpr ⟨hΨ₁, hΨ₂⟩, fun T ↦ ?_⟩
        rw [BoolClosure.eval_and, BoolClosure.eval_and, heq₁ T, heq₂ T]
    | or Φ₁ Φ₂ ih₁ ih₂ =>
        obtain ⟨h₁, h₂⟩ := (BoolClosure.allAtoms_or_iff _ Φ₁ Φ₂).mp hΦ
        obtain ⟨Ψ₁, hΨ₁, heq₁⟩ := ih₁ h₁
        obtain ⟨Ψ₂, hΨ₂, heq₂⟩ := ih₂ h₂
        refine ⟨.or Ψ₁ Ψ₂, (BoolClosure.allAtoms_or_iff _ _ _).mpr ⟨hΨ₁, hΨ₂⟩, fun T ↦ ?_⟩
        rw [BoolClosure.eval_or, BoolClosure.eval_or, heq₁ T, heq₂ T]
    | neg Φ₁ ih₁ =>
        obtain ⟨Ψ₁, hΨ₁, heq₁⟩ := ih₁ ((BoolClosure.allAtoms_neg_iff _ Φ₁).mp hΦ)
        refine ⟨.neg Ψ₁, (BoolClosure.allAtoms_neg_iff _ _).mpr hΨ₁, fun T ↦ ?_⟩
        rw [BoolClosure.eval_neg, BoolClosure.eval_neg, heq₁ T]
  · intro Φ hΦ
    exact ⟨Φ, hΦ.mono fun ψ ⟨hc, hu⟩ ↦ ⟨hc, ((HyperLTL.isOneVarUniversal_iff ψ).mp hu).2⟩,
      fun _ ↦ Iff.rfl⟩

/-- Combined statement of Theorem 2 (`thm:teamltlsim=bcovuhyltl`, `main.tex:1486-1490`):
`left-dc-TeamLTL^l(~) ≡ BC(QHyperLTL) ≡ BC(∀HyperLTL)` over all teams `T`. -/
theorem theorem_two_leftDC_equiv_bc_oneVar_and_bc_oneVarForall {AP : Type u} {V : Type v}
    [Nonempty V] :
    LogicEquiv (Team AP)
        (fun T φ ↦ φ.sat T)
        (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
        TeamLTLFormula.IsLeftDC
        (BoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVar) ∧
      LogicEquiv (Team AP)
        (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
        (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
        (BoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVar)
        (BoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVarUniversal) ∧
      LogicEquiv (Team AP)
        (fun T φ ↦ φ.sat T)
        (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
        TeamLTLFormula.IsLeftDC
        (BoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsOneVarUniversal) :=
  ⟨leftDCTeamLTLBoolNeg_equiv_bc_oneVarHyperLTL,
    bc_oneVarHyperLTL_equiv_bc_oneVarForallHyperLTL,
    leftDCTeamLTLBoolNeg_equiv_bc_oneVarHyperLTL.trans
      bc_oneVarHyperLTL_equiv_bc_oneVarForallHyperLTL⟩

/-! ## Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on `AP = Fin 2`, `V = ℕ`, and a 2-trace team `T = {t₁, t₂}`
distinguishing temporal and team-Boolean formulae across `IsLTL`, `IsTeamLTLBoolOr`,
`IsLeftDC`, `∀HyperLTL`, and `BC(∀HyperLTL)`. -/
theorem expressivity_nonvacuity_witness :
    ∃ (T : Team (Fin 2)) (φBoolOr φLeftDC : TeamLTLFormula (Fin 2))
      (ψUniv : HyperLTL (Fin 2) ℕ),
      T.Nontrivial ∧
      φBoolOr.IsTeamLTLBoolOr ∧ ¬ φBoolOr.IsLTL ∧
      φLeftDC.IsLeftDC ∧ ¬ φLeftDC.IsTeamLTLBoolOr ∧
      ψUniv.IsClosed ∧ ψUniv.IsOneVarUniversal ∧
      φLeftDC.sat T ∧ ¬ φBoolOr.sat T ∧ ψUniv.satSentence T := by
  let t₁ : Trace (Fin 2) := Cslib.ωSequence.const ({0} : Set (Fin 2))
  let t₂ : Trace (Fin 2) :=
    ⟨fun n ↦ if n = 0 then ({1} : Set (Fin 2)) else ({0} : Set (Fin 2))⟩
  let T : Team (Fin 2) := {t₁, t₂}
  have hne : t₁ ≠ t₂ := by
    intro h
    have h0 : t₁ 0 = t₂ 0 := congrArg (fun t : Trace (Fin 2) ↦ t 0) h
    have hmem : (0 : Fin 2) ∈ t₂ 0 := h0 ▸ Set.mem_singleton (0 : Fin 2)
    have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hmem
    exact absurd (Set.mem_singleton_iff.mp this) (by decide)
  let φBoolOr : TeamLTLFormula (Fin 2) := .boolOr (.atom 0) (.negAtom 0)
  let φLeftDC : TeamLTLFormula (Fin 2) :=
    .and (.next (.globally (.atom 0))) (.boolNeg (.atom 0))
  let ψUniv : HyperLTL (Fin 2) ℕ :=
    .forallTrace 0 (.qf (hyperify 0 (.next (.globally (.atom 0)))))
  refine ⟨T, φBoolOr, φLeftDC, ψUniv, ⟨t₁, Or.inl rfl, t₂, Or.inr rfl, hne⟩,
    TeamLTLFormula.isTeamLTLBoolOr_boolOr_iff.mpr
      ⟨TeamLTLFormula.isTeamLTLBoolOr_atom 0, TeamLTLFormula.isTeamLTLBoolOr_negAtom 0⟩,
    TeamLTLFormula.not_isLTL_boolOr _ _,
    TeamLTLFormula.isLeftDC_and_iff.mpr
      ⟨TeamLTLFormula.isLeftDC_next_iff.mpr
        (TeamLTLFormula.isLeftDC_globally_iff.mpr (TeamLTLFormula.isTeamLTLBoolOr_atom 0)),
       TeamLTLFormula.isLeftDC_boolNeg_iff.mpr (TeamLTLFormula.isLeftDC_atom 0)⟩,
    fun h ↦ TeamLTLFormula.not_isTeamLTLBoolOr_boolNeg _
      ((TeamLTLFormula.isTeamLTLBoolOr_and_iff.mp h).2),
    (isClosed_isOneVarUniversal_forall_hyperify 0 _).1,
    (isClosed_isOneVarUniversal_forall_hyperify 0 _).2,
    ?_, ?_, ?_⟩
  · have hltlNext : (TeamLTLFormula.next (AP := Fin 2) (.globally (.atom 0))).IsLTL :=
      TeamLTLFormula.isLTL_next_iff.mpr
        (TeamLTLFormula.isLTL_globally_iff.mpr (TeamLTLFormula.isLTL_atom 0))
    rw [TeamLTLFormula.sat_and_iff, TeamLTLFormula.sat_iff_forall_ltlSat hltlNext T,
      TeamLTLFormula.sat_boolNeg_iff, TeamLTLFormula.sat_atom_iff]
    refine ⟨fun t ht ↦ ?_, fun hall ↦ ?_⟩
    · rw [TeamLTLFormula.ltlSat_next_iff, TeamLTLFormula.ltlSat_globally_iff]
      intro i
      rw [TeamLTLFormula.ltlSat_atom_iff, Cslib.ωSequence.get_drop, Cslib.ωSequence.get_drop]
      rcases ht with rfl | rfl
      · exact Set.mem_singleton 0
      · change (0 : Fin 2) ∈
          if 1 + (i + 0) = 0 then ({1} : Set (Fin 2)) else ({0} : Set (Fin 2))
        simp
    · have hmem : (0 : Fin 2) ∈ t₂ 0 := hall t₂ (Or.inr rfl)
      have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hmem
      exact absurd (Set.mem_singleton_iff.mp this) (by decide)
  · rw [TeamLTLFormula.sat_boolOr_iff, TeamLTLFormula.sat_atom_iff,
      TeamLTLFormula.sat_negAtom_iff]
    rintro (hpos | hneg)
    · have hmem : (0 : Fin 2) ∈ t₂ 0 := hpos t₂ (Or.inr rfl)
      have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hmem
      exact absurd (Set.mem_singleton_iff.mp this) (by decide)
    · exact hneg t₁ (Or.inl rfl) (Set.mem_singleton 0)
  · have hltlNext : (TeamLTLFormula.next (AP := Fin 2) (.globally (.atom 0))).IsLTL :=
      TeamLTLFormula.isLTL_next_iff.mpr
        (TeamLTLFormula.isLTL_globally_iff.mpr (TeamLTLFormula.isLTL_atom 0))
    rw [HyperLTL.satSentence_iff, HyperLTL.sat_forallTrace_iff]
    intro t ht
    rw [sat_hyperify T _ 0 hltlNext (TraceAssign.update_same _ 0 t),
      TeamLTLFormula.ltlSat_next_iff, TeamLTLFormula.ltlSat_globally_iff]
    intro i
    rw [TeamLTLFormula.ltlSat_atom_iff, Cslib.ωSequence.get_drop, Cslib.ωSequence.get_drop]
    rcases ht with rfl | rfl
    · exact Set.mem_singleton 0
    · change (0 : Fin 2) ∈
        if 1 + (i + 0) = 0 then ({1} : Set (Fin 2)) else ({0} : Set (Fin 2))
      simp

end Papers.arxiv_2406_04833
