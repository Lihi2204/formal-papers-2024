module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Butyrin, Vladimir Gurvich, Anton
   Lutsenko, Mariya Naumova, Maxim Peskin, "A counterexample to conjecture "Catch 22"",
   arXiv:2406.14587, https://arxiv.org/abs/2406.14587. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Optimization.GameTheory.GraphicalGame.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card

/-!
# Bipolar SAT Reduction for NE-Free Deterministic Graphical Games

This module formalizes Section 5 ("NE-free DG $n$-person games and satisfiability") of Butyrin,
Gurvich, Lutsenko, Naumova, and Peskin (`arXiv:2406.14587v2`) under standard Lean axioms:

1. **Tournament 3-cycles**: transitivity and cycle characterizations via directed 3-cycles
   (`not_exists_two_cycle`, `isTrans_iff_no_three_cycle`, `exists_cycle_iff_exists_three_cycle`,
   citing Thomason 1986).
2. **Pairwise preference variables**: directed variables `DirectedPrefVar ι Ω`, skew-symmetric
   assignments `IsAntisymmPrefAssignment`, unconstrained variables `UnorderedPrefVar ι Ω` of count
   $\frac{1}{2} n k (k - 1)$ (`two_mul_card_unorderedPrefVar`, `unorderedPrefAssignmentEquiv`), and
   player preference tournaments `prefTournament`.
3. **Bipolar CNF $C_- \wedge C_+$ and Nash-solvability**: negative 3-CNF `negThreeCNF` ($C_-$)
   characterizing acyclic linear preferences (`negThreeCNF_satisfied_iff_acyclic`,
   `negThreeCNF_satisfied_iff_existsUnique_pref`), positive deviation CNF `posGameCNF` ($C_+$)
   characterizing NE-free preferences (`evalCNF_posGameCNF_prefAssignment_iff`), and the bipolar SAT
   equivalence for strategic game forms (`bipolarGameCNF_satisfiable_iff_not_isNashSolvable`) and
   finite $n$-person DG games (`dgBipolarCNF_satisfiable_iff_not_isNashSolvable`).

## Main declarations

- `Papers.arxiv_2406_14587.isTrans_iff_no_three_cycle`,
  `Papers.arxiv_2406_14587.exists_cycle_iff_exists_three_cycle`
- `Papers.arxiv_2406_14587.DirectedPrefVar`, `Papers.arxiv_2406_14587.UnorderedPrefVar`,
  `Papers.arxiv_2406_14587.IsAntisymmPrefAssignment`,
  `Papers.arxiv_2406_14587.two_mul_card_unorderedPrefVar`,
  `Papers.arxiv_2406_14587.unorderedPrefAssignmentEquiv`,
  `Papers.arxiv_2406_14587.prefAssignment`, `Papers.arxiv_2406_14587.prefTournament`
- `Papers.arxiv_2406_14587.IsBipolarCNF`, `Papers.arxiv_2406_14587.negThreeCNF`,
  `Papers.arxiv_2406_14587.negThreeCNF_satisfied_iff_acyclic`,
  `Papers.arxiv_2406_14587.posGameCNF`, `Papers.arxiv_2406_14587.bipolarGameCNF`,
  `Papers.arxiv_2406_14587.bipolarGameCNF_satisfiable_iff_exists_ne_free_pref`,
  `Papers.arxiv_2406_14587.bipolarGameCNF_satisfiable_iff_not_isNashSolvable`,
  `Papers.arxiv_2406_14587.dgBipolarCNF`,
  `Papers.arxiv_2406_14587.dgBipolarCNF_satisfiable_iff_not_isNashSolvable`

## Source correspondence

- `arXiv:2406.14587v2` (`main.tex`, Section 5, lines 1023–1071).
  Note that $C_i \wedge C_+$ on line 1061 is a minor typographical slip for $C_- \wedge C_+$ as
  written on line 1068.
-/

public section

namespace Papers.arxiv_2406_14587

open Finset Function GameTheory Relation

/-! ### 1. Tournament 3-Cycle Characterization -/

/-- No tournament admits a directed 2-cycle. -/
theorem not_exists_two_cycle {Ω : Type*} {D : Digraph Ω} (hD : D.IsTournament) :
    ¬ ∃ a b : Ω, D.Adj a b ∧ D.Adj b a :=
  fun ⟨_, _, hab, hba⟩ ↦ hD.isOriented.not_adj_symm hab hba

/-- A tournament `D` on `Ω` is transitive if and only if it has no directed 3-cycle. -/
theorem isTrans_iff_no_three_cycle {Ω : Type*} {D : Digraph Ω} (hD : D.IsTournament) :
    IsTrans Ω D.Adj ↔
      ¬ ∃ a b c : Ω, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ D.Adj a b ∧ D.Adj b c ∧ D.Adj c a := by
  refine ⟨fun htrans ⟨a, b, c, _, _, _, hab, hbc, hca⟩ ↦
    hD.isOriented.not_adj_symm (htrans.trans a b c hab hbc) hca,
    fun hno ↦ ⟨fun a b c hab hbc ↦ ?_⟩⟩
  have hac_ne : a ≠ c := fun heq ↦ hD.isOriented.not_adj_symm hab (heq ▸ hbc)
  exact (hD.adj_or_adj hac_ne).resolve_right fun hca ↦
    hno ⟨a, b, c, hD.isLoopless.ne_of_adj hab,
      hD.isLoopless.ne_of_adj hbc, hac_ne, hab, hbc, hca⟩

/-- Any tournament `D` has a directed cycle if and only if it has a directed 3-cycle. -/
theorem exists_cycle_iff_exists_three_cycle {Ω : Type*} {D : Digraph Ω} (hD : D.IsTournament) :
    (∃ v : Ω, TransGen D.Adj v v) ↔
      ∃ a b c : Ω, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ D.Adj a b ∧ D.Adj b c ∧ D.Adj c a := by
  have h₁ := hD.isTrans_iff_irrefl_transGen.symm.trans (isTrans_iff_no_three_cycle hD)
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun h3 ↦ ?_⟩
  · by_contra hno; exact (h₁.mpr hno) v hv
  · by_contra hnocyc; push Not at hnocyc; exact (h₁.mp hnocyc) h3

/-! ### 2. Pairwise Preference Variables, Skew-Symmetry, and Preference Tournaments -/

section PreferenceVariables
variable {ι Ω : Type*}

/-- Directed pairwise preference variable $y^i_{\omega_1, \omega_2}$ (`ω₁ ≠ ω₂`); `true` encodes
$\omega_1 \succ_i \omega_2$, i.e., `(pref i).lt ω₂ ω₁`. -/
abbrev DirectedPrefVar (ι Ω : Type*) : Type _ := ι × {p : Ω × Ω // p.1 ≠ p.2}

/-- Skew-symmetry condition $y^i_{\omega_1, \omega_2} = \bar{y}^i_{\omega_2, \omega_1}$. -/
def IsAntisymmPrefAssignment (σ : DirectedPrefVar ι Ω → Bool) : Prop :=
  ∀ (i : ι) (ω₁ ω₂ : Ω) (hne : ω₁ ≠ ω₂), σ ⟨i, ⟨(ω₁, ω₂), hne⟩⟩ = !σ ⟨i, ⟨(ω₂, ω₁), hne.symm⟩⟩
theorem isAntisymmPrefAssignment_def (σ : DirectedPrefVar ι Ω → Bool) :
    IsAntisymmPrefAssignment σ = ∀ (i : ι) (ω₁ ω₂ : Ω) (hne : ω₁ ≠ ω₂),
      σ ⟨i, ⟨(ω₁, ω₂), hne⟩⟩ = !σ ⟨i, ⟨(ω₂, ω₁), hne.symm⟩⟩ := by rfl
@[simp, grind =] theorem isAntisymmPrefAssignment_iff {σ : DirectedPrefVar ι Ω → Bool} :
    IsAntisymmPrefAssignment σ ↔ ∀ (i : ι) (ω₁ ω₂ : Ω) (hne : ω₁ ≠ ω₂),
      σ ⟨i, ⟨(ω₁, ω₂), hne⟩⟩ = !σ ⟨i, ⟨(ω₂, ω₁), hne.symm⟩⟩ := by rfl

/-- Unconstrained Boolean variable carrier over players and unordered distinct outcome pairs. -/
abbrev UnorderedPrefVar (ι Ω : Type*) : Type _ := ι × {s : Sym2 Ω // ¬ s.IsDiag}

/-- `UnorderedPrefVar ι Ω` has `Fintype.card ι * (Fintype.card Ω).choose 2` variables. -/
theorem card_unorderedPrefVar_eq_mul_choose_two (ι Ω : Type*) [Fintype ι] [Fintype Ω]
    [DecidableEq Ω] :
    Fintype.card (UnorderedPrefVar ι Ω) = Fintype.card ι * (Fintype.card Ω).choose 2 := by
  rw [Fintype.card_prod, Sym2.card_subtype_not_diag]

/-- Exact variable count $2 \cdot |\mathrm{UnorderedPrefVar}| = n k (k - 1)$. -/
theorem two_mul_card_unorderedPrefVar (ι Ω : Type*) [Fintype ι] [Fintype Ω] [DecidableEq Ω] :
    2 * Fintype.card (UnorderedPrefVar ι Ω) =
      Fintype.card ι * Fintype.card Ω * (Fintype.card Ω - 1) := by
  rw [card_unorderedPrefVar_eq_mul_choose_two]
  have hchoose : 2 * (Fintype.card Ω).choose 2 = Fintype.card Ω * (Fintype.card Ω - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (Fintype.card Ω)))
  calc 2 * (Fintype.card ι * (Fintype.card Ω).choose 2)
      = Fintype.card ι * (2 * (Fintype.card Ω).choose 2) := by ring
    _ = Fintype.card ι * Fintype.card Ω * (Fintype.card Ω - 1) := by rw [hchoose]; ring

private theorem out_fst_ne_snd (s : {s : Sym2 Ω // ¬ s.IsDiag}) :
    (Quot.out s.1).1 ≠ (Quot.out s.1).2 := fun heq ↦ by
  have hout : s((Quot.out s.1).1, (Quot.out s.1).2) = s.1 := Quot.out_eq s.1
  exact s.2 (hout ▸ Sym2.mk_isDiag_iff.mpr heq)

/-- Lift an unconstrained assignment on `UnorderedPrefVar ι Ω` to a skew-symmetric assignment on
`DirectedPrefVar ι Ω`. -/
noncomputable def unorderedToDirectedAssignment (τ : UnorderedPrefVar ι Ω → Bool) :
    DirectedPrefVar ι Ω → Bool := fun v ↦
  let s : {s : Sym2 Ω // ¬ s.IsDiag} := ⟨s(v.2.1.1, v.2.1.2), Sym2.mk_isDiag_iff.not.mpr v.2.2⟩
  @ite _ (Quot.out s.1 = v.2.1) (Classical.propDecidable _) (τ (v.1, s)) (!(τ (v.1, s)))

/-- Every lifted assignment `unorderedToDirectedAssignment τ` is skew-symmetric. -/
theorem isAntisymmPrefAssignment_unorderedToDirectedAssignment (τ : UnorderedPrefVar ι Ω → Bool) :
    IsAntisymmPrefAssignment (unorderedToDirectedAssignment τ) := by
  intro i ω₁ ω₂ hne
  let s₁ : {s : Sym2 Ω // ¬ s.IsDiag} := ⟨s(ω₁, ω₂), Sym2.mk_isDiag_iff.not.mpr hne⟩
  let s₂ : {s : Sym2 Ω // ¬ s.IsDiag} := ⟨s(ω₂, ω₁), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩
  change @ite _ (Quot.out s₁.1 = (ω₁, ω₂)) (Classical.propDecidable _) (τ (i, s₁)) (!(τ (i, s₁))) =
    !(@ite _ (Quot.out s₂.1 = (ω₂, ω₁)) (Classical.propDecidable _) (τ (i, s₂)) (!(τ (i, s₂))))
  rw [show s₂ = s₁ from Subtype.ext Sym2.eq_swap]
  have hout : s((Quot.out s₁.1).1, (Quot.out s₁.1).2) = s(ω₁, ω₂) := Quot.out_eq s₁.1
  rcases Sym2.eq_iff.mp hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hp : Quot.out s₁.1 = (ω₁, ω₂) := Prod.ext h₁ h₂; simp [hp, hne]
  · have hp : Quot.out s₁.1 = (ω₂, ω₁) := Prod.ext h₁ h₂; simp [hp, hne.symm]

/-- Bijection between unconstrained Boolean assignments on `UnorderedPrefVar ι Ω` and
skew-symmetric assignments on `DirectedPrefVar ι Ω`. -/
noncomputable def unorderedPrefAssignmentEquiv (ι Ω : Type*) :
    (UnorderedPrefVar ι Ω → Bool) ≃
      {σ : DirectedPrefVar ι Ω → Bool // IsAntisymmPrefAssignment σ} where
  toFun τ := ⟨unorderedToDirectedAssignment τ,
    isAntisymmPrefAssignment_unorderedToDirectedAssignment τ⟩
  invFun σ v := σ.1 ⟨v.1, ⟨Quot.out v.2.1, out_fst_ne_snd v.2⟩⟩
  left_inv τ := by
    funext ⟨i, s⟩; let p := Quot.out s.1
    let s' : {z : Sym2 Ω // ¬ z.IsDiag} :=
      ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr (out_fst_ne_snd s)⟩
    change @ite _ (Quot.out s'.1 = p) (Classical.propDecidable _) (τ (i, s')) (!(τ (i, s'))) =
      τ (i, s)
    rw [show s' = s from Subtype.ext (Quot.out_eq s.1)]; simp [p]
  right_inv := by
    rintro ⟨σ, hσ⟩; ext ⟨i, ⟨⟨ω₁, ω₂⟩, hne⟩⟩
    let s : {z : Sym2 Ω // ¬ z.IsDiag} := ⟨s(ω₁, ω₂), Sym2.mk_isDiag_iff.not.mpr hne⟩
    have hp_ne : (Quot.out s.1).1 ≠ (Quot.out s.1).2 := out_fst_ne_snd s
    change @ite _ (Quot.out s.1 = (ω₁, ω₂)) (Classical.propDecidable _)
      (σ ⟨i, ⟨Quot.out s.1, hp_ne⟩⟩) (!(σ ⟨i, ⟨Quot.out s.1, hp_ne⟩⟩)) = σ ⟨i, ⟨(ω₁, ω₂), hne⟩⟩
    rcases Sym2.eq_iff.mp (Quot.out_eq s.1 : s((Quot.out s.1).1, (Quot.out s.1).2) = _) with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hp : Quot.out s.1 = (ω₁, ω₂) := Prod.ext h₁ h₂
      rw [show (⟨Quot.out s.1, hp_ne⟩ : {p : Ω × Ω // p.1 ≠ p.2}) = ⟨(ω₁, ω₂), hne⟩ from
        Subtype.ext hp]; simp [hp]
    · have hp : Quot.out s.1 = (ω₂, ω₁) := Prod.ext h₁ h₂
      rw [show (⟨Quot.out s.1, hp_ne⟩ : {p : Ω × Ω // p.1 ≠ p.2}) = ⟨(ω₂, ω₁), hne.symm⟩ from
        Subtype.ext hp, ← hσ i ω₁ ω₂ hne]; simp [hp, hne.symm]

@[simp] theorem unorderedPrefAssignmentEquiv_apply_coe (τ : UnorderedPrefVar ι Ω → Bool) :
    ((unorderedPrefAssignmentEquiv ι Ω τ :
      {σ : DirectedPrefVar ι Ω → Bool // IsAntisymmPrefAssignment σ}) :
        DirectedPrefVar ι Ω → Bool) = unorderedToDirectedAssignment τ := by rfl

/-- Boolean pairwise preference assignment induced by `pref : ι → LinearOrder Ω`, setting
$y^i_{\omega_1, \omega_2} = \mathrm{true}$ iff `(pref i).lt ω₂ ω₁`. -/
def prefAssignment (pref : ι → LinearOrder Ω) : DirectedPrefVar ι Ω → Bool :=
  fun v ↦ @decide ((pref v.1).lt v.2.1.2 v.2.1.1) ((pref v.1).toDecidableLT _ _)
theorem prefAssignment_def (pref : ι → LinearOrder Ω) :
    prefAssignment pref =
      fun v ↦ @decide ((pref v.1).lt v.2.1.2 v.2.1.1) ((pref v.1).toDecidableLT _ _) := by rfl
@[simp] theorem prefAssignment_eq_true_iff (pref : ι → LinearOrder Ω) (i : ι) (ω₁ ω₂ : Ω)
    (hne : ω₁ ≠ ω₂) :
    prefAssignment pref ⟨i, ⟨(ω₁, ω₂), hne⟩⟩ = true ↔ (pref i).lt ω₂ ω₁ :=
  @decide_eq_true_iff _ ((pref i).toDecidableLT ω₂ ω₁)
@[simp] theorem prefAssignment_eq_false_iff (pref : ι → LinearOrder Ω) (i : ι) (ω₁ ω₂ : Ω)
    (hne : ω₁ ≠ ω₂) :
    prefAssignment pref ⟨i, ⟨(ω₁, ω₂), hne⟩⟩ = false ↔ (pref i).lt ω₁ ω₂ := by
  let _ := pref i
  rw [prefAssignment, @decide_eq_false_iff_not _ (inferInstance : Decidable (ω₂ < ω₁)), not_lt]
  exact ⟨fun hle ↦ lt_of_le_of_ne hle hne, le_of_lt⟩

/-- Every assignment induced by strict linear preference orders is skew-symmetric. -/
theorem isAntisymmPrefAssignment_prefAssignment (pref : ι → LinearOrder Ω) :
    IsAntisymmPrefAssignment (prefAssignment pref) := by
  intro i ω₁ ω₂ hne
  rcases Bool.eq_false_or_eq_true (prefAssignment pref ⟨i, ⟨(ω₂, ω₁), hne.symm⟩⟩) with h | h
  · rw [h, Bool.not_true, prefAssignment_eq_false_iff]
    exact (prefAssignment_eq_true_iff pref i ω₂ ω₁ hne.symm).mp h
  · rw [h, Bool.not_false, prefAssignment_eq_true_iff]
    exact (prefAssignment_eq_false_iff pref i ω₂ ω₁ hne.symm).mp h

/-- Distinct strict linear preference profiles induce distinct Boolean assignments. -/
theorem prefAssignment_injective : Function.Injective (@prefAssignment ι Ω) := by
  intro pref₁ pref₂ heq; funext i; refine LinearOrder.ext_lt fun ω₁ ω₂ ↦ ?_
  by_cases hne : ω₂ = ω₁
  · subst hne; exact ⟨fun h ↦ (@lt_irrefl Ω (pref₁ i).toPreorder ω₂ h).elim,
      fun h ↦ (@lt_irrefl Ω (pref₂ i).toPreorder ω₂ h).elim⟩
  · rw [← prefAssignment_eq_true_iff pref₁ i ω₂ ω₁ hne, heq,
      prefAssignment_eq_true_iff pref₂ i ω₂ ω₁ hne]

/-- Strict comparison digraph of player `i` under `σ`: arc `ω₁ → ω₂` means `ω₁ <ᵢ ω₂`
($\omega_2 \succ_i \omega_1$, i.e., $y^i_{\omega_2, \omega_1} = 1$). -/
def prefTournament (σ : DirectedPrefVar ι Ω → Bool) (i : ι) : Digraph Ω where
  Adj ω₁ ω₂ := ∃ h : ω₁ ≠ ω₂, σ ⟨i, ⟨(ω₂, ω₁), h.symm⟩⟩ = true
theorem prefTournament_def (σ : DirectedPrefVar ι Ω → Bool) (i : ι) :
    prefTournament σ i = ⟨fun ω₁ ω₂ ↦ ∃ h : ω₁ ≠ ω₂, σ ⟨i, ⟨(ω₂, ω₁), h.symm⟩⟩ = true⟩ := by rfl
@[simp] theorem prefTournament_adj (σ : DirectedPrefVar ι Ω → Bool) (i : ι) (ω₁ ω₂ : Ω) :
    (prefTournament σ i).Adj ω₁ ω₂ ↔ ∃ h : ω₁ ≠ ω₂, σ ⟨i, ⟨(ω₂, ω₁), h.symm⟩⟩ = true := by rfl
theorem prefTournament_adj_of_ne (σ : DirectedPrefVar ι Ω → Bool) (i : ι) {ω₁ ω₂ : Ω}
    (hne : ω₁ ≠ ω₂) :
    (prefTournament σ i).Adj ω₁ ω₂ ↔ σ ⟨i, ⟨(ω₂, ω₁), hne.symm⟩⟩ = true :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hne, h⟩⟩

/-- Every skew-symmetric assignment `σ` induces a tournament `prefTournament σ i` for each `i`. -/
theorem isTournament_prefTournament {σ : DirectedPrefVar ι Ω → Bool}
    (hσ : IsAntisymmPrefAssignment σ) (i : ι) : (prefTournament σ i).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun ω ⟨hne, _⟩ ↦ hne rfl, fun ω₁ ω₂ hne ↦ ?_⟩
  rw [prefTournament_adj_of_ne σ i hne, prefTournament_adj_of_ne σ i hne.symm,
    hσ i ω₂ ω₁ hne.symm]
  cases σ ⟨i, ⟨(ω₁, ω₂), hne⟩⟩ <;> decide

@[simp] theorem prefTournament_prefAssignment (pref : ι → LinearOrder Ω) (i : ι) :
    prefTournament (prefAssignment pref) i = Digraph.ofLinearOrder (pref i) := by
  ext ω₁ ω₂; rw [prefTournament_adj, Digraph.ofLinearOrder_adj]
  refine ⟨fun ⟨hne, h⟩ ↦ (prefAssignment_eq_true_iff pref i ω₂ ω₁ hne.symm).mp h, fun hlt ↦ ?_⟩
  have hne : ω₁ ≠ ω₂ := fun heq ↦ @lt_irrefl Ω (pref i).toPreorder ω₁ (heq ▸ hlt)
  exact ⟨hne, (prefAssignment_eq_true_iff pref i ω₂ ω₁ hne.symm).mpr hlt⟩

end PreferenceVariables

/-! ### 3. Bipolar CNF Syntax and Semantics -/

section BipolarCNFSyntax
variable {ι Ω : Type*}

/-- Propositional literal `(v, pol)` over `DirectedPrefVar ι Ω`. -/
abbrev BipolarLiteral (ι Ω : Type*) : Type _ := DirectedPrefVar ι Ω × Bool
/-- Disjunctive clause of literals over `DirectedPrefVar ι Ω`. -/
abbrev BipolarClause (ι Ω : Type*) : Type _ := Finset (BipolarLiteral ι Ω)
/-- Conjunctive normal form formula over `DirectedPrefVar ι Ω`. -/
abbrev BipolarCNF (ι Ω : Type*) : Type _ := Finset (BipolarClause ι Ω)

/-- Truth value of a literal `l` under assignment `σ`. -/
def evalLit (l : BipolarLiteral ι Ω) (σ : DirectedPrefVar ι Ω → Bool) : Bool :=
  if l.2 then σ l.1 else !(σ l.1)
theorem evalLit_def (l : BipolarLiteral ι Ω) (σ : DirectedPrefVar ι Ω → Bool) :
    evalLit l σ = if l.2 then σ l.1 else !(σ l.1) := by rfl
@[simp] theorem evalLit_pos (v : DirectedPrefVar ι Ω) (σ : DirectedPrefVar ι Ω → Bool) :
    evalLit (v, true) σ = σ v := by rfl
@[simp] theorem evalLit_neg (v : DirectedPrefVar ι Ω) (σ : DirectedPrefVar ι Ω → Bool) :
    evalLit (v, false) σ = !(σ v) := by rfl

/-- Disjunctive evaluation of a clause `C` under `σ`. -/
def evalClause (C : BipolarClause ι Ω) (σ : DirectedPrefVar ι Ω → Bool) : Bool :=
  decide (∃ l ∈ C, evalLit l σ = true)
theorem evalClause_def (C : BipolarClause ι Ω) (σ : DirectedPrefVar ι Ω → Bool) :
    evalClause C σ = decide (∃ l ∈ C, evalLit l σ = true) := by rfl
@[simp] theorem evalClause_eq_true_iff {C : BipolarClause ι Ω} {σ : DirectedPrefVar ι Ω → Bool} :
    evalClause C σ = true ↔ ∃ l ∈ C, evalLit l σ = true := decide_eq_true_iff
@[simp] theorem evalClause_eq_false_iff {C : BipolarClause ι Ω} {σ : DirectedPrefVar ι Ω → Bool} :
    evalClause C σ = false ↔ ∀ l ∈ C, evalLit l σ = false := by simp [evalClause]

/-- Conjunctive evaluation of a CNF formula `F` under `σ`. -/
def evalCNF (F : BipolarCNF ι Ω) (σ : DirectedPrefVar ι Ω → Bool) : Bool :=
  decide (∀ C ∈ F, evalClause C σ = true)
theorem evalCNF_def (F : BipolarCNF ι Ω) (σ : DirectedPrefVar ι Ω → Bool) :
    evalCNF F σ = decide (∀ C ∈ F, evalClause C σ = true) := by rfl
@[simp] theorem evalCNF_eq_true_iff {F : BipolarCNF ι Ω} {σ : DirectedPrefVar ι Ω → Bool} :
    evalCNF F σ = true ↔ ∀ C ∈ F, evalClause C σ = true := decide_eq_true_iff
@[simp] theorem evalCNF_union [DecidableEq ι] [DecidableEq Ω] (F₁ F₂ : BipolarCNF ι Ω)
    (σ : DirectedPrefVar ι Ω → Bool) :
    evalCNF (F₁ ∪ F₂) σ = (evalCNF F₁ σ && evalCNF F₂ σ) := by
  apply Bool.eq_iff_iff.mpr; simp only [evalCNF_eq_true_iff, Finset.mem_union, Bool.and_eq_true]
  exact ⟨fun h ↦ ⟨fun C hC ↦ h C (.inl hC), fun C hC ↦ h C (.inr hC)⟩,
    fun ⟨h₁, h₂⟩ C hC ↦ hC.elim (h₁ C) (h₂ C)⟩

/-- Equivalence between unconstrained satisfiability on `UnorderedPrefVar ι Ω` and skew-symmetric
satisfiability on `DirectedPrefVar ι Ω` for any CNF formula `F`. -/
theorem exists_unordered_evalCNF_iff (F : BipolarCNF ι Ω) :
    (∃ τ : UnorderedPrefVar ι Ω → Bool, evalCNF F (unorderedToDirectedAssignment τ) = true) ↔
      ∃ σ : DirectedPrefVar ι Ω → Bool, IsAntisymmPrefAssignment σ ∧ evalCNF F σ = true := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨_, isAntisymmPrefAssignment_unorderedToDirectedAssignment τ, hτ⟩,
    fun ⟨σ, hσ, heval⟩ ↦ ⟨(unorderedPrefAssignmentEquiv ι Ω).symm ⟨σ, hσ⟩, ?_⟩⟩
  have hcoe : unorderedToDirectedAssignment ((unorderedPrefAssignmentEquiv ι Ω).symm ⟨σ, hσ⟩) = σ :=
    congrArg Subtype.val ((unorderedPrefAssignmentEquiv ι Ω).apply_symm_apply ⟨σ, hσ⟩)
  rwa [hcoe]

/-- Purely positive clause: every literal has polarity `true`. -/
def IsPositiveClause (C : BipolarClause ι Ω) : Prop := ∀ l ∈ C, l.2 = true
theorem isPositiveClause_def (C : BipolarClause ι Ω) :
    IsPositiveClause C = ∀ l ∈ C, l.2 = true := by rfl
@[simp, grind =] theorem isPositiveClause_iff {C : BipolarClause ι Ω} :
    IsPositiveClause C ↔ ∀ l ∈ C, l.2 = true := by rfl

/-- Purely negative clause: every literal has polarity `false`. -/
def IsNegativeClause (C : BipolarClause ι Ω) : Prop := ∀ l ∈ C, l.2 = false
theorem isNegativeClause_def (C : BipolarClause ι Ω) :
    IsNegativeClause C = ∀ l ∈ C, l.2 = false := by rfl
@[simp, grind =] theorem isNegativeClause_iff {C : BipolarClause ι Ω} :
    IsNegativeClause C ↔ ∀ l ∈ C, l.2 = false := by rfl

/-- Bipolar CNF: every clause is either purely positive or purely negative. -/
def IsBipolarCNF (F : BipolarCNF ι Ω) : Prop :=
  ∀ C ∈ F, IsPositiveClause C ∨ IsNegativeClause C
theorem isBipolarCNF_def (F : BipolarCNF ι Ω) :
    IsBipolarCNF F = ∀ C ∈ F, IsPositiveClause C ∨ IsNegativeClause C := by rfl
@[simp, grind =] theorem isBipolarCNF_iff {F : BipolarCNF ι Ω} :
    IsBipolarCNF F ↔ ∀ C ∈ F, IsPositiveClause C ∨ IsNegativeClause C := by rfl
theorem isBipolarCNF_of_union [DecidableEq ι] [DecidableEq Ω] {F₁ F₂ : BipolarCNF ι Ω}
    (h₁ : ∀ C ∈ F₁, IsNegativeClause C) (h₂ : ∀ C ∈ F₂, IsPositiveClause C) :
    IsBipolarCNF (F₁ ∪ F₂) :=
  fun C hC ↦ (Finset.mem_union.mp hC).elim (fun h ↦ .inr (h₁ C h)) (fun h ↦ .inl (h₂ C h))

end BipolarCNFSyntax

/-! ### 4. Negative 3-CNF $C_-$ and Acyclic Linear Preferences -/

section NegativeThreeCNF

/-- Negative 3-clause $\bar{y}^i_{\omega_1, \omega_2} \vee \bar{y}^i_{\omega_2, \omega_3} \vee
\bar{y}^i_{\omega_3, \omega_1}$ for player `i` and pairwise distinct outcomes `ω₁, ω₂, ω₃`. -/
def negThreeClause {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω] (i : ι) (ω₁ ω₂ ω₃ : Ω)
    (h₁₂ : ω₁ ≠ ω₂) (h₂₃ : ω₂ ≠ ω₃) (h₃₁ : ω₃ ≠ ω₁) : BipolarClause ι Ω :=
  {(⟨i, ⟨(ω₁, ω₂), h₁₂⟩⟩, false), (⟨i, ⟨(ω₂, ω₃), h₂₃⟩⟩, false), (⟨i, ⟨(ω₃, ω₁), h₃₁⟩⟩, false)}
theorem negThreeClause_def {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω] (i : ι) (ω₁ ω₂ ω₃ : Ω)
    (h₁₂ : ω₁ ≠ ω₂) (h₂₃ : ω₂ ≠ ω₃) (h₃₁ : ω₃ ≠ ω₁) :
    negThreeClause i ω₁ ω₂ ω₃ h₁₂ h₂₃ h₃₁ =
      {(⟨i, ⟨(ω₁, ω₂), h₁₂⟩⟩, false), (⟨i, ⟨(ω₂, ω₃), h₂₃⟩⟩, false),
       (⟨i, ⟨(ω₃, ω₁), h₃₁⟩⟩, false)} := by rfl

/-- Every `negThreeClause` is purely negative. -/
theorem isNegativeClause_negThreeClause {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω]
    (i : ι) (ω₁ ω₂ ω₃ : Ω) (h₁₂ : ω₁ ≠ ω₂) (h₂₃ : ω₂ ≠ ω₃) (h₃₁ : ω₃ ≠ ω₁) :
    IsNegativeClause (negThreeClause i ω₁ ω₂ ω₃ h₁₂ h₂₃ h₃₁) := by
  intro l hl; simp only [negThreeClause, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

/-- Every `negThreeClause` has exact width `3`. -/
theorem card_negThreeClause {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω]
    (i : ι) (ω₁ ω₂ ω₃ : Ω) (h₁₂ : ω₁ ≠ ω₂) (h₂₃ : ω₂ ≠ ω₃) (h₃₁ : ω₃ ≠ ω₁) :
    (negThreeClause i ω₁ ω₂ ω₃ h₁₂ h₂₃ h₃₁).card = 3 := by
  dsimp only [negThreeClause]
  rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₃₁.symm]),
    Finset.card_insert_of_notMem (by simp [h₂₃]), Finset.card_singleton]

private theorem evalClause_negThreeClause_eq_true_iff {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω]
    (i : ι) (ω₁ ω₂ ω₃ : Ω) (h₁₂ : ω₁ ≠ ω₂) (h₂₃ : ω₂ ≠ ω₃) (h₃₁ : ω₃ ≠ ω₁)
    (σ : DirectedPrefVar ι Ω → Bool) :
    evalClause (negThreeClause i ω₁ ω₂ ω₃ h₁₂ h₂₃ h₃₁) σ = true ↔
      ¬ (σ ⟨i, ⟨(ω₁, ω₂), h₁₂⟩⟩ = true ∧ σ ⟨i, ⟨(ω₂, ω₃), h₂₃⟩⟩ = true ∧
         σ ⟨i, ⟨(ω₃, ω₁), h₃₁⟩⟩ = true) := by
  simp only [evalClause_eq_true_iff, negThreeClause, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, evalLit_neg]
  cases σ ⟨i, ⟨(ω₁, ω₂), h₁₂⟩⟩ <;> cases σ ⟨i, ⟨(ω₂, ω₃), h₂₃⟩⟩ <;>
    cases σ ⟨i, ⟨(ω₃, ω₁), h₃₁⟩⟩ <;> decide

/-- Ordered triple of pairwise distinct outcomes in `Ω`. -/
abbrev DistinctOutcomeTriplet (Ω : Type*) : Type _ :=
  {t : Ω × Ω × Ω // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1}

/-- Negative 3-CNF $C_-$ over all players `i : ι` and pairwise distinct triplets `(ω₁, ω₂, ω₃)`. -/
def negThreeCNF (ι Ω : Type*) [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] :
    BipolarCNF ι Ω :=
  (Finset.univ : Finset (ι × DistinctOutcomeTriplet Ω)).image
    fun x ↦ negThreeClause x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2
theorem negThreeCNF_def (ι Ω : Type*) [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] :
    negThreeCNF ι Ω = (Finset.univ : Finset (ι × DistinctOutcomeTriplet Ω)).image
      fun x ↦ negThreeClause x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  rfl

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]

private theorem mem_negThreeCNF_iff {C : BipolarClause ι Ω} :
    C ∈ negThreeCNF ι Ω ↔
      ∃ (i : ι) (ω₁ ω₂ ω₃ : Ω) (h₁₂ : ω₁ ≠ ω₂) (h₂₃ : ω₂ ≠ ω₃) (h₃₁ : ω₃ ≠ ω₁),
        C = negThreeClause i ω₁ ω₂ ω₃ h₁₂ h₂₃ h₃₁ := by
  simp only [negThreeCNF, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨i, ⟨⟨ω₁, ω₂, ω₃⟩, h₁₂, h₂₃, h₃₁⟩⟩, hC⟩ ↦ ⟨i, ω₁, ω₂, ω₃, h₁₂, h₂₃, h₃₁, hC.symm⟩,
    fun ⟨i, ω₁, ω₂, ω₃, h₁₂, h₂₃, h₃₁, hC⟩ ↦ ⟨⟨i, ⟨⟨ω₁, ω₂, ω₃⟩, h₁₂, h₂₃, h₃₁⟩⟩, hC.symm⟩⟩

/-- Every clause of `negThreeCNF ι Ω` is negative and has width `3`. -/
theorem isNegativeClause_of_mem_negThreeCNF {C : BipolarClause ι Ω} (hC : C ∈ negThreeCNF ι Ω) :
    IsNegativeClause C ∧ C.card = 3 := by
  obtain ⟨i, ω₁, ω₂, ω₃, h₁₂, h₂₃, h₃₁, rfl⟩ := mem_negThreeCNF_iff.mp hC
  exact ⟨isNegativeClause_negThreeClause i ω₁ ω₂ ω₃ h₁₂ h₂₃ h₃₁,
    card_negThreeClause i ω₁ ω₂ ω₃ h₁₂ h₂₃ h₃₁⟩

/-- For skew-symmetric `σ`, `negThreeCNF ι Ω` is satisfied if and only if `prefTournament σ i` is
transitive for every player `i`. -/
theorem negThreeCNF_satisfied_iff_acyclic {σ : DirectedPrefVar ι Ω → Bool}
    (hσ : IsAntisymmPrefAssignment σ) :
    evalCNF (negThreeCNF ι Ω) σ = true ↔ ∀ i : ι, IsTrans Ω (prefTournament σ i).Adj := by
  rw [evalCNF_eq_true_iff]
  refine ⟨fun hsat i ↦ ?_, fun htrans C hC ↦ ?_⟩
  · rw [isTrans_iff_no_three_cycle (isTournament_prefTournament hσ i)]
    rintro ⟨a, b, c, hab, hbc, hac, hadj_ab, hadj_bc, hadj_ca⟩
    exact (evalClause_negThreeClause_eq_true_iff _ _ _ _ _ _ _ σ).mp
      (hsat _ (mem_negThreeCNF_iff.mpr ⟨i, b, a, c, hab.symm, hac, hbc.symm, rfl⟩))
      ⟨(prefTournament_adj_of_ne σ i hab).mp hadj_ab,
        (prefTournament_adj_of_ne σ i hac.symm).mp hadj_ca,
        (prefTournament_adj_of_ne σ i hbc).mp hadj_bc⟩
  · obtain ⟨i, ω₁, ω₂, ω₃, h₁₂, h₂₃, h₃₁, rfl⟩ := mem_negThreeCNF_iff.mp hC
    rw [evalClause_negThreeClause_eq_true_iff]; rintro ⟨h₁, h₂, h₃⟩
    exact (isTrans_iff_no_three_cycle (isTournament_prefTournament hσ i)).mp (htrans i)
      ⟨ω₂, ω₁, ω₃, h₁₂.symm, h₃₁.symm, h₂₃, (prefTournament_adj_of_ne σ i h₁₂.symm).mpr h₁,
        (prefTournament_adj_of_ne σ i h₃₁.symm).mpr h₃,
        (prefTournament_adj_of_ne σ i h₂₃.symm).mpr h₂⟩

/-- Acyclicity form of `negThreeCNF_satisfied_iff_acyclic`. -/
theorem negThreeCNF_satisfied_iff_irrefl_transGen {σ : DirectedPrefVar ι Ω → Bool}
    (hσ : IsAntisymmPrefAssignment σ) :
    evalCNF (negThreeCNF ι Ω) σ = true ↔
      ∀ (i : ι) (ω : Ω), ¬ TransGen (prefTournament σ i).Adj ω ω :=
  (negThreeCNF_satisfied_iff_acyclic hσ).trans <|
    forall_congr' fun i ↦ (isTournament_prefTournament hσ i).isTrans_iff_irrefl_transGen

@[simp] theorem evalCNF_negThreeCNF_prefAssignment (pref : ι → LinearOrder Ω) :
    evalCNF (negThreeCNF ι Ω) (prefAssignment pref) = true := by
  rw [negThreeCNF_satisfied_iff_acyclic (isAntisymmPrefAssignment_prefAssignment pref)]
  intro i; rw [prefTournament_prefAssignment]; exact Digraph.isTrans_ofLinearOrder (pref i)

/-- A skew-symmetric assignment `σ` satisfies `negThreeCNF ι Ω` if and only if `σ` comes via
`prefAssignment` from a unique strict linear preference profile `pref : ι → LinearOrder Ω`. -/
theorem negThreeCNF_satisfied_iff_existsUnique_pref {σ : DirectedPrefVar ι Ω → Bool}
    (hσ : IsAntisymmPrefAssignment σ) :
    evalCNF (negThreeCNF ι Ω) σ = true ↔
      ∃! pref : ι → LinearOrder Ω, prefAssignment pref = σ := by
  refine ⟨fun hsat ↦ ?_, fun ⟨pref, h, _⟩ ↦ h ▸ evalCNF_negThreeCNF_prefAssignment pref⟩
  have htrans := (negThreeCNF_satisfied_iff_acyclic hσ).mp hsat
  let pref : ι → LinearOrder Ω := fun i ↦
    (isTournament_prefTournament hσ i).toLinearOrder (htrans i)
  have hpref : prefAssignment pref = σ := by
    ext ⟨i, ⟨⟨ω₁, ω₂⟩, hne⟩⟩
    exact Bool.eq_iff_iff.mpr <| (prefAssignment_eq_true_iff pref i ω₁ ω₂ hne).trans <|
      (Digraph.IsTournament.toLinearOrder_lt (isTournament_prefTournament hσ i)
        (htrans i) ω₂ ω₁).trans (prefTournament_adj_of_ne σ i hne.symm)
  exact ⟨pref, hpref, fun pref' hpref' ↦ prefAssignment_injective (hpref'.trans hpref.symm)⟩

end NegativeThreeCNF

/-! ### 5. Positive Deviation CNF $C_+$, Bipolar CNF $C_- \wedge C_+$, and SAT Equivalence -/

section PositiveAndBipolarGameCNF

section StrategicForm
variable {ι : Type*} {X : ι → Type*} {Ω : Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [DecidableEq Ω]

/-- Positive deviation clause at profile `x` for game form `g`, collecting positive literals
$y^i_{g(x_{-i}, x'_i),\, g(x)}$ over unilateral outcome-changing deviations. -/
def posDeviationClause (g : (∀ j, X j) → Ω) (x : ∀ j, X j) : BipolarClause ι Ω :=
  (Finset.univ : Finset {p : Σ i : ι, X i // g (Function.update x p.1 p.2) ≠ g x}).image
    fun d ↦ (⟨d.1.1, ⟨(g (Function.update x d.1.1 d.1.2), g x), d.2⟩⟩, true)
theorem posDeviationClause_def (g : (∀ j, X j) → Ω) (x : ∀ j, X j) :
    posDeviationClause g x =
      (Finset.univ : Finset {p : Σ i : ι, X i // g (Function.update x p.1 p.2) ≠ g x}).image
        fun d ↦ (⟨d.1.1, ⟨(g (Function.update x d.1.1 d.1.2), g x), d.2⟩⟩, true) := by rfl

theorem isPositiveClause_posDeviationClause (g : (∀ j, X j) → Ω) (x : ∀ j, X j) :
    IsPositiveClause (posDeviationClause g x) := by
  intro l hl; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hl; rfl

/-- `posDeviationClause g x` holds under `prefAssignment pref` iff `x` is not a preference NE. -/
theorem evalClause_posDeviationClause_prefAssignment_iff (g : (∀ j, X j) → Ω)
    (pref : ι → LinearOrder Ω) (x : ∀ j, X j) :
    evalClause (posDeviationClause g x) (prefAssignment pref) = true ↔
      ¬ IsNashEquilibriumPref g pref x := by
  simp only [evalClause_eq_true_iff, posDeviationClause, Finset.mem_image, Finset.mem_univ,
    true_and, isNashEquilibriumPref_iff]
  refine ⟨?_, fun hnot ↦ ?_⟩
  · rintro ⟨_, ⟨⟨⟨i, x'⟩, _⟩, rfl⟩, heval⟩ hne_eq
    rw [evalLit_pos, prefAssignment_eq_true_iff] at heval
    let _ := pref i; exact not_le_of_gt heval (hne_eq i x')
  · push Not at hnot; obtain ⟨i, x', hlt⟩ := hnot
    let _ := pref i; have hne : g (Function.update x i x') ≠ g x := ne_of_gt hlt
    exact ⟨(⟨i, ⟨(g (Function.update x i x'), g x), hne⟩⟩, true), ⟨⟨⟨i, x'⟩, hne⟩, rfl⟩,
      by rwa [evalLit_pos, prefAssignment_eq_true_iff]⟩

/-- Positive CNF $C_+$ collecting `posDeviationClause g x` over all strategy profiles `x`. -/
def posGameCNF (g : (∀ j, X j) → Ω) : BipolarCNF ι Ω :=
  (Finset.univ : Finset (∀ j, X j)).image (posDeviationClause g)
theorem posGameCNF_def (g : (∀ j, X j) → Ω) :
    posGameCNF g = (Finset.univ : Finset (∀ j, X j)).image (posDeviationClause g) := by rfl

theorem isPositiveClause_of_mem_posGameCNF {g : (∀ j, X j) → Ω} {C : BipolarClause ι Ω}
    (hC : C ∈ posGameCNF g) : IsPositiveClause C := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC; exact isPositiveClause_posDeviationClause g x

/-- Under `prefAssignment pref`, `posGameCNF g` holds iff `(g, pref)` has no pure Nash
equilibrium. -/
theorem evalCNF_posGameCNF_prefAssignment_iff (g : (∀ j, X j) → Ω) (pref : ι → LinearOrder Ω) :
    evalCNF (posGameCNF g) (prefAssignment pref) = true ↔
      ∀ x : ∀ j, X j, ¬ IsNashEquilibriumPref g pref x := by
  simp only [evalCNF_eq_true_iff, posGameCNF, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, evalClause_posDeviationClause_prefAssignment_iff]

/-- Full bipolar CNF $C_- \wedge C_+$ of a strategic game form `g`. -/
def bipolarGameCNF [Fintype Ω] (g : (∀ j, X j) → Ω) : BipolarCNF ι Ω :=
  negThreeCNF ι Ω ∪ posGameCNF g
theorem bipolarGameCNF_def [Fintype Ω] (g : (∀ j, X j) → Ω) :
    bipolarGameCNF g = negThreeCNF ι Ω ∪ posGameCNF g := by rfl

/-- `bipolarGameCNF g` is syntactically bipolar. -/
theorem isBipolarCNF_bipolarGameCNF [Fintype Ω] (g : (∀ j, X j) → Ω) :
    IsBipolarCNF (bipolarGameCNF g) :=
  isBipolarCNF_of_union (fun _ hC ↦ (isNegativeClause_of_mem_negThreeCNF hC).1)
    fun _ hC ↦ isPositiveClause_of_mem_posGameCNF hC

theorem evalCNF_bipolarGameCNF_prefAssignment_iff [Fintype Ω] (g : (∀ j, X j) → Ω)
    (pref : ι → LinearOrder Ω) :
    evalCNF (bipolarGameCNF g) (prefAssignment pref) = true ↔
      ∀ x : ∀ j, X j, ¬ IsNashEquilibriumPref g pref x := by
  rw [bipolarGameCNF, evalCNF_union, evalCNF_negThreeCNF_prefAssignment, Bool.true_and,
    evalCNF_posGameCNF_prefAssignment_iff]

/-- **Bipolar SAT Equivalence (Preference Form)**: `bipolarGameCNF g` admits a skew-symmetric
satisfying assignment if and only if `g` admits an NE-free strict linear preference profile. -/
theorem bipolarGameCNF_satisfiable_iff_exists_ne_free_pref [Fintype Ω] (g : (∀ j, X j) → Ω) :
    (∃ σ : DirectedPrefVar ι Ω → Bool,
      IsAntisymmPrefAssignment σ ∧ evalCNF (bipolarGameCNF g) σ = true) ↔
      ∃ pref : ι → LinearOrder Ω, ∀ x : ∀ j, X j, ¬ IsNashEquilibriumPref g pref x := by
  refine ⟨fun ⟨σ, hσ, heval⟩ ↦ ?_, fun ⟨pref, hne_free⟩ ↦
    ⟨prefAssignment pref, isAntisymmPrefAssignment_prefAssignment pref,
      (evalCNF_bipolarGameCNF_prefAssignment_iff g pref).mpr hne_free⟩⟩
  rw [bipolarGameCNF, evalCNF_union, Bool.and_eq_true] at heval
  obtain ⟨pref, rfl, _⟩ := (negThreeCNF_satisfied_iff_existsUnique_pref hσ).mp heval.1
  exact ⟨pref, (evalCNF_posGameCNF_prefAssignment_iff g pref).mp heval.2⟩

/-- **Bipolar SAT Equivalence (Nash-Solvability Form)**: `bipolarGameCNF g` admits a
skew-symmetric satisfying assignment if and only if `g` is not Nash-solvable. -/
theorem bipolarGameCNF_satisfiable_iff_not_isNashSolvable [Fintype Ω] (g : (∀ j, X j) → Ω) :
    (∃ σ : DirectedPrefVar ι Ω → Bool,
      IsAntisymmPrefAssignment σ ∧ evalCNF (bipolarGameCNF g) σ = true) ↔
      ¬ IsNashSolvable g := by
  rw [bipolarGameCNF_satisfiable_iff_exists_ne_free_pref, isNashSolvable_iff_forall_linearOrder]
  push Not; rfl

/-- Unconstrained-variable form on the $\frac{1}{2} n k (k - 1)$ variables `UnorderedPrefVar ι Ω`.
-/
theorem bipolarGameCNF_unordered_satisfiable_iff_not_isNashSolvable [Fintype Ω]
    (g : (∀ j, X j) → Ω) :
    (∃ τ : UnorderedPrefVar ι Ω → Bool,
      evalCNF (bipolarGameCNF g) (unorderedToDirectedAssignment τ) = true) ↔
      ¬ IsNashSolvable g :=
  (exists_unordered_evalCNF_iff _).trans (bipolarGameCNF_satisfiable_iff_not_isNashSolvable g)

end StrategicForm

section GraphicalGameForm
variable {ι V : Type*} [Quiver V] [Fintype ι] [DecidableEq ι] [Fintype V]
  [∀ u v : V, Finite (u ⟶ v)]

@[instance_reducible]
private noncomputable def instFintypeStrategy (G : GraphicalGame ι V) (i : ι) :
    Fintype (G.Strategy i) := by
  have _ : ∀ v : {v : {v : V // Nonempty (Σ w : V, v ⟶ w)} // G.playerOf v = i},
      Finite (Σ' w : V, v.1.1 ⟶ w) :=
    fun v ↦ Finite.of_equiv (Σ w : V, v.1.1 ⟶ w) (Equiv.psigmaEquivSigma _).symm
  exact Fintype.ofFinite (G.Strategy i)

/-- Bipolar CNF $C_- \wedge C_+$ associated to `G.normalForm` of a finite $n$-person DG game `G`. -/
noncomputable def dgBipolarCNF (G : GraphicalGame ι V) : BipolarCNF ι G.Outcome :=
  @bipolarGameCNF ι G.Strategy G.Outcome _ _ (instFintypeStrategy G)
    (Classical.decEq G.Outcome) (Fintype.ofFinite G.Outcome) G.normalForm

/-- Every `dgBipolarCNF G` is syntactically bipolar. -/
theorem isBipolarCNF_dgBipolarCNF (G : GraphicalGame ι V) : IsBipolarCNF (dgBipolarCNF G) :=
  @isBipolarCNF_bipolarGameCNF ι G.Strategy G.Outcome _ _ (instFintypeStrategy G)
    (Classical.decEq G.Outcome) (Fintype.ofFinite G.Outcome) G.normalForm

/-- `dgBipolarCNF G` is satisfiable by a skew-symmetric assignment iff `G.normalForm` admits an
NE-free strict linear preference profile. -/
theorem dgBipolarCNF_satisfiable_iff_exists_ne_free_pref (G : GraphicalGame ι V) :
    (∃ σ : DirectedPrefVar ι G.Outcome → Bool,
      IsAntisymmPrefAssignment σ ∧ evalCNF (dgBipolarCNF G) σ = true) ↔
      ∃ pref : ι → LinearOrder G.Outcome,
        ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x :=
  @bipolarGameCNF_satisfiable_iff_exists_ne_free_pref ι G.Strategy G.Outcome _ _
    (instFintypeStrategy G) (Classical.decEq G.Outcome) (Fintype.ofFinite G.Outcome) G.normalForm

/-- **Bipolar SAT Theorem for DG Games**: `dgBipolarCNF G` admits a skew-symmetric satisfying
assignment if and only if `G.normalForm` is not Nash-solvable. -/
theorem dgBipolarCNF_satisfiable_iff_not_isNashSolvable (G : GraphicalGame ι V) :
    (∃ σ : DirectedPrefVar ι G.Outcome → Bool,
      IsAntisymmPrefAssignment σ ∧ evalCNF (dgBipolarCNF G) σ = true) ↔
      ¬ IsNashSolvable G.normalForm :=
  @bipolarGameCNF_satisfiable_iff_not_isNashSolvable ι G.Strategy G.Outcome _ _
    (instFintypeStrategy G) (Classical.decEq G.Outcome) (Fintype.ofFinite G.Outcome) G.normalForm

/-- Unconstrained-variable form of `dgBipolarCNF_satisfiable_iff_not_isNashSolvable`. -/
theorem dgBipolarCNF_unordered_satisfiable_iff_not_isNashSolvable (G : GraphicalGame ι V) :
    (∃ τ : UnorderedPrefVar ι G.Outcome → Bool,
      evalCNF (dgBipolarCNF G) (unorderedToDirectedAssignment τ) = true) ↔
      ¬ IsNashSolvable G.normalForm :=
  (exists_unordered_evalCNF_iff _).trans (dgBipolarCNF_satisfiable_iff_not_isNashSolvable G)

end GraphicalGameForm
end PositiveAndBipolarGameCNF

/-! ### 6. Concrete Non-Vacuity Witnesses -/

/-- Two-player dictatorial game form `(x₀, x₁) ↦ x₀` on `Bool`, which is Nash-solvable. -/
def dictatorialGameForm (x : Fin 2 → Bool) : Bool := x 0

/-- `dictatorialGameForm` is Nash-solvable, so `bipolarGameCNF dictatorialGameForm` has no
skew-symmetric satisfying assignment. -/
theorem not_satisfiable_bipolarGameCNF_dictatorialGameForm :
    IsNashSolvable dictatorialGameForm ∧
      ¬ ∃ σ : DirectedPrefVar (Fin 2) Bool → Bool,
        IsAntisymmPrefAssignment σ ∧ evalCNF (bipolarGameCNF dictatorialGameForm) σ = true := by
  have hsol : IsNashSolvable dictatorialGameForm := by
    rw [isNashSolvable_iff_forall_linearOrder]; intro pref
    rcases (pref 0).le_total false true with hft | htf
    · refine ⟨fun _ ↦ true, isNashEquilibriumPref_iff.mpr fun i y ↦ ?_⟩
      fin_cases i
      · change (pref 0).le (Function.update (fun _ : Fin 2 ↦ true) 0 y 0) true
        rw [Function.update_self]; cases y; exacts [hft, (pref 0).le_refl true]
      · change (pref 1).le (Function.update (fun _ : Fin 2 ↦ true) 1 y 0) true
        rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; exact (pref 1).le_refl true
    · refine ⟨fun _ ↦ false, isNashEquilibriumPref_iff.mpr fun i y ↦ ?_⟩
      fin_cases i
      · change (pref 0).le (Function.update (fun _ : Fin 2 ↦ false) 0 y 0) false
        rw [Function.update_self]; cases y; exacts [(pref 0).le_refl false, htf]
      · change (pref 1).le (Function.update (fun _ : Fin 2 ↦ false) 1 y 0) false
        rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; exact (pref 1).le_refl false
  exact ⟨hsol, fun hsat ↦
    (bipolarGameCNF_satisfiable_iff_not_isNashSolvable dictatorialGameForm).mp hsat hsol⟩

/-- Matching Pennies strategic game form `(x₀, x₁) ↦ (x₀ == x₁)` into `Bool`. -/
def matchingPenniesGameForm (x : Fin 2 → Bool) : Bool := x 0 == x 1

/-- `matchingPenniesGameForm` is not Nash-solvable, and `bipolarGameCNF matchingPenniesGameForm`
admits a skew-symmetric satisfying assignment. -/
theorem satisfiable_bipolarGameCNF_matchingPenniesGameForm :
    ¬ IsNashSolvable matchingPenniesGameForm ∧
      ∃ σ : DirectedPrefVar (Fin 2) Bool → Bool,
        IsAntisymmPrefAssignment σ ∧
          evalCNF (bipolarGameCNF matchingPenniesGameForm) σ = true := by
  let notEquiv : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let L₀ : LinearOrder Bool := inferInstance
  let L₁ : LinearOrder Bool := transferLinearOrder notEquiv L₀
  let pref : Fin 2 → LinearOrder Bool := fun i ↦ if i = 0 then L₀ else L₁
  have hne_free : ∀ x : Fin 2 → Bool, ¬ IsNashEquilibriumPref matchingPenniesGameForm pref x := by
    intro x hx; rw [isNashEquilibriumPref_iff] at hx
    by_cases hmatch : x 0 = x 1
    · have h := hx 1 (!(x 1))
      have hp₁ : pref 1 = L₁ := rfl; rw [hp₁, transferLinearOrder_le_iff] at h
      change (!((Function.update x 1 (!(x 1)) 0) == (Function.update x 1 (!(x 1)) 1))) ≤
        (!(x 0 == x 1)) at h
      rw [Function.update_of_ne (by decide), Function.update_self, hmatch] at h
      revert h; cases x 1 <;> decide
    · have h := hx 0 (x 1)
      have hp₀ : pref 0 = L₀ := rfl; rw [hp₀] at h
      change ((Function.update x 0 (x 1) 0) == (Function.update x 0 (x 1) 1)) ≤ (x 0 == x 1) at h
      rw [Function.update_self, Function.update_of_ne (by decide)] at h
      revert hmatch h; cases x 0 <;> cases x 1 <;> decide
  have hsat :=
    (bipolarGameCNF_satisfiable_iff_exists_ne_free_pref matchingPenniesGameForm).mpr
      ⟨pref, hne_free⟩
  exact ⟨(bipolarGameCNF_satisfiable_iff_not_isNashSolvable matchingPenniesGameForm).mp hsat, hsat⟩

/-- Non-vacuity of `negThreeCNF` on 3 outcomes: a cyclic skew-symmetric assignment falsifies
`negThreeCNF Unit (Fin 3)`, while transitive preferences satisfy it. -/
theorem exists_antisymm_falsifying_and_satisfying_negThreeCNF :
    (∃ σ : DirectedPrefVar Unit (Fin 3) → Bool,
      IsAntisymmPrefAssignment σ ∧ evalCNF (negThreeCNF Unit (Fin 3)) σ = false) ∧
      evalCNF (negThreeCNF Unit (Fin 3)) (prefAssignment (fun _ ↦ inferInstance)) = true := by
  let σ : DirectedPrefVar Unit (Fin 3) → Bool := fun v ↦
    decide ((v.2.1.1 = 0 ∧ v.2.1.2 = 1) ∨ (v.2.1.1 = 1 ∧ v.2.1.2 = 2) ∨
      (v.2.1.1 = 2 ∧ v.2.1.2 = 0))
  have hσ : IsAntisymmPrefAssignment σ := by intro ⟨⟩ a b hne; revert a b hne; decide
  have hfalse : evalCNF (negThreeCNF Unit (Fin 3)) σ = false := by
    apply Bool.eq_false_iff.mpr fun htrue ↦ ?_
    have hclause := (evalCNF_eq_true_iff.mp htrue)
      (negThreeClause () 0 1 2 (by decide) (by decide) (by decide))
      (mem_negThreeCNF_iff.mpr ⟨(), 0, 1, 2, by decide, by decide, by decide, rfl⟩)
    exact (evalClause_negThreeClause_eq_true_iff _ _ _ _ _ _ _ σ).mp hclause
      ⟨by decide, by decide, by decide⟩
  exact ⟨⟨σ, hσ, hfalse⟩, evalCNF_negThreeCNF_prefAssignment _⟩

end Papers.arxiv_2406_14587

end
