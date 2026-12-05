module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesTori
public import Papers.arxiv_2408_02550.PredicatesLabelsSat

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex Labeling $\mathrm{Cold}$ and Edge-Constraint $\mathrm{Sat}$ Predicates

Formalization of the vertex labeling predicate $\mathrm{Cold}$ (`predCold`), satisfiability
predicates $\mathrm{Sat}_{\ne 1/2}$ (`predSatNeHalf`), $\mathrm{Sat}_{\le 1/2}$ (`predSatLeHalf`),
$\mathrm{Sat}_{\le 3/4}$ (`predSatLeThreeQuarters`), fiber count `satCount`, and the counting
soundness ("only if") directions of Lemmas `\label{lemma:cold1}`, and
`\label{lemma:cold3}` (both in fixed-encoding `*_with` form and existential form) from
Section 4.4 of Michał Makowski's paper *On the Complexity of the Conditional Independence
Implication Problem With Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- **Vertex labeling (`Section 4.4`)**: `predCold`, `predCold_def`, `predCold_comp_map`,
  `predCold_comp_inj`, `predCold_mutualInfoBits_X_F`.
- **Satisfiability constraints**: `predSatBase`, `predSatBase_def`, `predSatNeHalf`,
  `predSatLeHalf`, `predSatLeThreeQuarters`, `predSatBase_comp_map`, `predSatBase_comp_inj`,
  `satCount`, `satCount_def`, `satCount_eq_card_filter`.
- **Counting soundness**: `lemma_cold_count_eq_with`, `lemma_cold_count_eq`,
  `lemma_cold1_only_if_with`, `lemma_cold2_only_if_with`, `lemma_cold3_only_if_with`,
  `lemma_cold1_only_if`, `lemma_cold2_only_if`, `lemma_cold3_only_if`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.4 (`\label{section:edges}`,
  lines 768–845): $\mathrm{Cold}$, $a_e$, $\mathrm{Sat}_{\ne 1/2}$, $\mathrm{Sat}_{\le 1/2}$,
  $\mathrm{Sat}_{\le 3/4}$, and Lemmas `\label{lemma:cold1}`,
  `\label{lemma:cold3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Section 1: $\mathrm{Cold}$ Predicate (`Section 4.4`, line 771) -/

section ColdPredicateSection

/-- Vertex labeling predicate $\mathrm{Cold}(X, W^{k+1}, V^{k+1}, \bar{V}^{k+1}, F)$
(`Section 4.4`, line 771): enforces `predCol'`, `H(W | X) = 0`, and
`I(V, \bar{V}, F; X | W) = 0`. -/
def predCold {Ω β γ αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (X : Ω → γ) (W : Ω → Fin (k + 1) → αW)
    (V : Ω → Fin (k + 1) → αV) (Vb : Ω → Fin (k + 1) → αVb) (F : Ω → αF) : Prop :=
  predCol' p B W V Vb F ∧
  condEntropyBits p W X = 0 ∧
  condMutualInfoBits p (fun ω ↦ (V ω, Vb ω, F ω)) X W = 0

/-- Definitional unfolding of `predCold`. -/
lemma predCold_def {Ω β γ αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (X : Ω → γ) (W : Ω → Fin (k + 1) → αW)
    (V : Ω → Fin (k + 1) → αV) (Vb : Ω → Fin (k + 1) → αVb) (F : Ω → αF) :
    predCold p B X W V Vb F =
      (predCol' p B W V Vb F ∧
        condEntropyBits p W X = 0 ∧
        condMutualInfoBits p (fun ω ↦ (V ω, Vb ω, F ω)) X W = 0) := by
  unfold predCold; rfl

/-- Measure-preserving pullback invariance of `predCold`. -/
theorem predCold_comp_map {Ω Ω' β γ αW αV αVb αF : Type*} [Fintype Ω] [Fintype Ω']
    [Fintype β] [Fintype γ] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {B : Ω → β} {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (h : predCold p B X W V Vb F) :
    predCold p' (B ∘ π) (X ∘ π) (W ∘ π) (V ∘ π) (Vb ∘ π) (F ∘ π) := by
  rw [predCold_def] at h ⊢
  rcases h with ⟨hCol, hWX, hCMI⟩
  exact ⟨predCol'_comp_map hπ hle hCol,
    (condEntropyBits_comp_map_eq_zero hπ W X).2 hWX,
    (condMutualInfoBits_comp_map_eq_zero hπ (fun ω ↦ (V ω, Vb ω, F ω)) X W).2 hCMI⟩

/-- Coordinatewise injective post-composition invariance of `predCold`. -/
theorem predCold_comp_inj {Ω β β' γ γ' αW αW' αV αV' αVb αVb' αF αF' : Type*}
    [Fintype Ω] [Fintype β] [Fintype β'] [Fintype γ] [Fintype γ']
    [Fintype αW] [Fintype αW'] [Fintype αV] [Fintype αV']
    [Fintype αVb] [Fintype αVb'] [Fintype αF] [Fintype αF'] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} {X : Ω → γ} {W : Ω → Fin (k + 1) → αW}
    {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF}
    (h : predCold p B X W V Vb F) {fB : β → β'} {fX : γ → γ'}
    {fW : αW → αW'} {fV : αV → αV'} {fVb : αVb → αVb'} {fF : αF → αF'}
    (hfB : Function.Injective fB) (hfX : Function.Injective fX) (hfW : Function.Injective fW)
    (hfV : Function.Injective fV) (hfVb : Function.Injective fVb)
    (hfF : Function.Injective fF) :
    predCold p (fB ∘ B) (fX ∘ X) (fun ω i ↦ fW (W ω i)) (fun ω i ↦ fV (V ω i))
      (fun ω i ↦ fVb (Vb ω i)) (fF ∘ F) := by
  rw [predCold_def] at h ⊢
  rcases h with ⟨hCol, hWX, hCMI⟩
  have hinjW : Function.Injective (fun (w : Fin (k + 1) → αW) i ↦ fW (w i)) :=
    fun _ _ heq ↦ funext fun i ↦ hfW (congrFun heq i)
  have hinjV : Function.Injective (fun (v : Fin (k + 1) → αV) i ↦ fV (v i)) :=
    fun _ _ heq ↦ funext fun i ↦ hfV (congrFun heq i)
  have hinjVb : Function.Injective (fun (vb : Fin (k + 1) → αVb) i ↦ fVb (vb i)) :=
    fun _ _ heq ↦ funext fun i ↦ hfVb (congrFun heq i)
  refine ⟨predCol'_comp_inj hCol hfB hfW hfV hfVb hfF,
    (condEntropyBits_comp_inj_left p W (fX ∘ X) hinjW).2
      ((condEntropyBits_comp_inj_right p W X hfX).2 hWX), ?_⟩
  exact (condMutualInfoBits_comp_inj_left p (fun ω ↦ (V ω, Vb ω, F ω)) (fX ∘ X)
      (fun ω i ↦ fW (W ω i)) (hinjV.prodMap (hinjVb.prodMap hfF))).2 <|
    (condMutualInfoBits_comp_inj_right p _ X (fun ω i ↦ fW (W ω i)) hfX).2 <|
    (condMutualInfoBits_comp_inj_cond p _ X W hinjW).2 hCMI

/-- Under `predCold p B X W V Vb F`, `X` is independent of `F` (`I(X; F) = 0`), deduced from
`I(W; F) = 0` and `I((V, \bar{V}, F); X | W) = 0`. -/
theorem predCold_mutualInfoBits_X_F {Ω β γ αW αV αVb αF : Type*} [Fintype Ω] [Fintype β]
    [Fintype γ] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (h : predCold p B X W V Vb F) :
    mutualInfoBits p X F = 0 := by
  rcases h with ⟨hCol, _, hCMI⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMI_WF, _, _⟩ := predCol'_sound hBc hCol
  have hFXW : condMutualInfoBits p F X W = 0 := by
    have hle : condMutualInfoBits p X F W ≤
        condMutualInfoBits p X (fun ω ↦ (V ω, Vb ω, F ω)) W := by
      have h1 : condEntropyBits p (fun ω ↦ (F ω, (V ω, Vb ω)))
          (fun ω ↦ (V ω, Vb ω, F ω)) = 0 :=
        (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
          ⟨fun t ↦ (t.2.2, (t.1, t.2.1)), fun _ _ ↦ rfl⟩
      have h2 : condEntropyBits p (fun ω ↦ (V ω, Vb ω, F ω))
          (fun ω ↦ (F ω, (V ω, Vb ω))) = 0 :=
        (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
          ⟨fun t ↦ (t.2.1, t.2.2, t.1), fun _ _ ↦ rfl⟩
      rw [condMutualInfoBits_comm p X (fun ω ↦ (V ω, Vb ω, F ω)) W,
        ← condMutualInfoBits_congr_func_left h1 h2 X W,
        condMutualInfoBits_comm p (fun ω ↦ (F ω, (V ω, Vb ω))) X W]
      exact condMutualInfoBits_mono_right p X F (fun ω ↦ (V ω, Vb ω)) W
    have h0 := condMutualInfoBits_nonneg p X F W
    rw [condMutualInfoBits_comm] at hCMI ⊢
    linarith
  have hXW_F : mutualInfoBits p (fun ω ↦ (X ω, W ω)) F = 0 := by
    rw [mutualInfoBits_def, condMutualInfoBits_chain_rule p X W F (fun _ ↦ ()),
      ← mutualInfoBits_def]
    have hcond_eq : condMutualInfoBits p X F (fun ω ↦ (W ω, ())) =
        condMutualInfoBits p X F W := by
      have h1 : condEntropyBits p (fun ω ↦ (W ω, ())) W = 0 :=
        (condEntropyBits_eq_zero_iff_exists_fun p _ _).2 ⟨fun w ↦ (w, ()), fun _ _ ↦ rfl⟩
      have h2 : condEntropyBits p W (fun ω ↦ (W ω, ())) = 0 :=
        (condEntropyBits_eq_zero_iff_exists_fun p _ _).2 ⟨Prod.fst, fun _ _ ↦ rfl⟩
      exact condMutualInfoBits_congr_func_cond h1 h2 X F
    rw [hMI_WF, hcond_eq, condMutualInfoBits_comm p X F W, hFXW, add_zero]
  have hle : mutualInfoBits p F X ≤ mutualInfoBits p (fun ω ↦ (X ω, W ω)) F := by
    rw [mutualInfoBits_def, mutualInfoBits_def,
      condMutualInfoBits_comm p (fun ω ↦ (X ω, W ω)) F]
    exact condMutualInfoBits_mono_right p F X W (fun _ ↦ ())
  have h0 : 0 ≤ mutualInfoBits p F X := by
    rw [mutualInfoBits_def]; exact condMutualInfoBits_nonneg p F X (fun _ ↦ ())
  rw [mutualInfoBits_def, condMutualInfoBits_comm, ← mutualInfoBits_def]
  linarith

end ColdPredicateSection

/-! ### Section 2: Edge-Constraint $\mathrm{Sat}$ Predicates and `satCount` (`Section 4.4`) -/

section SatPredicateSection

/-- Generic satisfiability predicate $\mathrm{Sat}_{k_U, S, \bar{S}}(E, V^k, \bar{V}^k, F)$
(`Section 4.4`, lines 791–798): there exists `U ~ Unif(k_U)` independent of
`(E, V_S, \bar{V}_{\bar{S}})` such that `H(F | V_S, \bar{V}_{\bar{S}}, E, U) = 0`. -/
def predSatBase {Ω β αE αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αE]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (kU : ℕ) (rk : UnifRatParams kU) (rk1 : UnifRatParams (kU + 1))
    (S Sbar : Finset (Fin k))
    (E : Ω → αE) (V : Ω → Fin k → αV) (Vb : Ω → Fin k → αVb) (F : Ω → αF) : Prop :=
  ∃ U : Ω → Fin (Fintype.card Ω),
    supportCardRV p U ≤ kU ∧
    predUnifK p B kU rk rk1 U ∧
    mutualInfoBits p U (fun ω ↦ (E ω, maskRV V S ω, maskRV Vb Sbar ω)) = 0 ∧
    condEntropyBits p F (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, E ω, U ω)) = 0

/-- Definitional unfolding of `predSatBase`. -/
lemma predSatBase_def {Ω β αE αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αE]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (kU : ℕ) (rk : UnifRatParams kU) (rk1 : UnifRatParams (kU + 1))
    (S Sbar : Finset (Fin k))
    (E : Ω → αE) (V : Ω → Fin k → αV) (Vb : Ω → Fin k → αVb) (F : Ω → αF) :
    predSatBase p B kU rk rk1 S Sbar E V Vb F =
      (∃ U : Ω → Fin (Fintype.card Ω),
        supportCardRV p U ≤ kU ∧
        predUnifK p B kU rk rk1 U ∧
        mutualInfoBits p U (fun ω ↦ (E ω, maskRV V S ω, maskRV Vb Sbar ω)) = 0 ∧
        condEntropyBits p F (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, E ω, U ω)) = 0) := by
  unfold predSatBase; rfl

/-- Predicate $\mathrm{Sat}_{\ne 1/2, S, \bar{S}}$ (`k_U = 2`, `Section 4.4`, line 791). -/
abbrev predSatNeHalf {Ω β αE αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αE]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (S Sbar : Finset (Fin k))
    (E : Ω → αE) (V : Ω → Fin k → αV) (Vb : Ω → Fin k → αVb) (F : Ω → αF) : Prop :=
  predSatBase p B 2 unifRat2 unifRat3 S Sbar E V Vb F

/-- Predicate $\mathrm{Sat}_{\le 1/2, S, \bar{S}}$ (`k_U = 3`, `Section 4.4`, line 793). -/
abbrev predSatLeHalf {Ω β αE αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αE]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (S Sbar : Finset (Fin k))
    (E : Ω → αE) (V : Ω → Fin k → αV) (Vb : Ω → Fin k → αVb) (F : Ω → αF) : Prop :=
  predSatBase p B 3 unifRat3 unifRat4 S Sbar E V Vb F

/-- Predicate $\mathrm{Sat}_{\le 3/4, S, \bar{S}}$ (`k_U = 105`, `Section 4.4`, line 796). -/
abbrev predSatLeThreeQuarters {Ω β αE αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αE]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (S Sbar : Finset (Fin k))
    (E : Ω → αE) (V : Ω → Fin k → αV) (Vb : Ω → Fin k → αVb) (F : Ω → αF) : Prop :=
  predSatBase p B 105 unifRat105 unifRat106 S Sbar E V Vb F

/-- Measure-preserving pullback invariance of `predSatBase`. -/
theorem predSatBase_comp_map {Ω Ω' β αE αV αVb αF : Type*} [Fintype Ω] [Fintype Ω']
    [Fintype β] [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {B : Ω → β} {kU : ℕ}
    {rk : UnifRatParams kU} {rk1 : UnifRatParams (kU + 1)} {S Sbar : Finset (Fin k)}
    {E : Ω → αE} {V : Ω → Fin k → αV} {Vb : Ω → Fin k → αVb} {F : Ω → αF}
    (h : predSatBase p B kU rk rk1 S Sbar E V Vb F) :
    predSatBase p' (B ∘ π) kU rk rk1 S Sbar (E ∘ π) (V ∘ π) (Vb ∘ π) (F ∘ π) := by
  rw [predSatBase_def] at h ⊢
  rcases h with ⟨U, hcU, hUK, hMI, hCE⟩
  let e : Fin (Fintype.card Ω) → Fin (Fintype.card Ω') := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  have hmV : maskRV (V ∘ π) S = maskRV V S ∘ π := by ext ω' i; simp
  have hmVb : maskRV (Vb ∘ π) Sbar = maskRV Vb Sbar ∘ π := by ext ω' i; simp
  refine ⟨e ∘ U ∘ π, ?_, predUnifK_comp_inj (predUnifK_comp_map hπ hle hUK)
      Function.injective_id he, ?_, ?_⟩
  · simpa [supportCardRV_comp_inj_map p' (U ∘ π) he, supportCardRV_comp_map hπ] using hcU
  · rw [hmV, hmVb, mutualInfoBits_def]
    refine (condMutualInfoBits_comp_inj_left p' (U ∘ π) _ _ he).2 ?_
    rw [← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ U
      (fun ω ↦ (E ω, maskRV V S ω, maskRV Vb Sbar ω))).2 hMI
  · rw [hmV, hmVb]
    have he4 : Function.Injective (fun t : (Fin k → Option αV) ×
        (Fin k → Option αVb) × αE × Fin (Fintype.card Ω) ↦
        (t.1, t.2.1, t.2.2.1, e t.2.2.2)) :=
      Function.injective_id.prodMap
        (Function.injective_id.prodMap (Function.injective_id.prodMap he))
    refine (condEntropyBits_comp_inj_right p' (F ∘ π)
      (fun ω' ↦ (maskRV V S (π ω'), maskRV Vb Sbar (π ω'), E (π ω'), U (π ω'))) he4).2 ?_
    exact (condEntropyBits_comp_map_eq_zero hπ F
      (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, E ω, U ω))).2 hCE

/-- Coordinatewise injective post-composition invariance of `predSatBase`. -/
theorem predSatBase_comp_inj {Ω β β' αE αE' αV αV' αVb αVb' αF αF' : Type*}
    [Fintype Ω] [Fintype β] [Fintype β'] [Fintype αE] [Fintype αE']
    [Fintype αV] [Fintype αV'] [Fintype αVb] [Fintype αVb'] [Fintype αF] [Fintype αF']
    {k : ℕ} {p : PMF Ω} {B : Ω → β} {kU : ℕ} {rk : UnifRatParams kU}
    {rk1 : UnifRatParams (kU + 1)} {S Sbar : Finset (Fin k)} {E : Ω → αE}
    {V : Ω → Fin k → αV} {Vb : Ω → Fin k → αVb} {F : Ω → αF}
    (h : predSatBase p B kU rk rk1 S Sbar E V Vb F)
    {fB : β → β'} {fE : αE → αE'} {fV : αV → αV'} {fVb : αVb → αVb'} {fF : αF → αF'}
    (hfB : Function.Injective fB) (hfE : Function.Injective fE)
    (hfV : Function.Injective fV) (hfVb : Function.Injective fVb)
    (hfF : Function.Injective fF) :
    predSatBase p (fB ∘ B) kU rk rk1 S Sbar (fE ∘ E) (fun ω i ↦ fV (V ω i))
      (fun ω i ↦ fVb (Vb ω i)) (fF ∘ F) := by
  rw [predSatBase_def] at h ⊢
  rcases h with ⟨U, hcU, hUK, hMI, hCE⟩
  have hinjMaskV : Function.Injective (fun (m : Fin k → Option αV) i ↦ Option.map fV (m i)) :=
    fun _ _ heq ↦ funext fun i ↦ Option.map_injective hfV (congrFun heq i)
  have hinjMaskVb : Function.Injective (fun (m : Fin k → Option αVb) i ↦
      Option.map fVb (m i)) :=
    fun _ _ heq ↦ funext fun i ↦ Option.map_injective hfVb (congrFun heq i)
  let g₁ := fun t : αE × (Fin k → Option αV) × (Fin k → Option αVb) ↦
    (fE t.1, (fun i ↦ Option.map fV (t.2.1 i)), (fun i ↦ Option.map fVb (t.2.2 i)))
  have hg₁ : Function.Injective g₁ := hfE.prodMap (hinjMaskV.prodMap hinjMaskVb)
  have hc₁ : (fun ω ↦ ((fE ∘ E) ω, maskRV (fun ω i ↦ fV (V ω i)) S ω,
      maskRV (fun ω i ↦ fVb (Vb ω i)) Sbar ω)) =
      g₁ ∘ (fun ω ↦ (E ω, maskRV V S ω, maskRV Vb Sbar ω)) := by
    ext ω : 1
    refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · by_cases hi : i ∈ S <;> simp [g₁, hi]
    · by_cases hi : i ∈ Sbar <;> simp [g₁, hi]
  let g₂ := fun t : (Fin k → Option αV) × (Fin k → Option αVb) × αE × Fin (Fintype.card Ω) ↦
    ((fun i ↦ Option.map fV (t.1 i)), (fun i ↦ Option.map fVb (t.2.1 i)), fE t.2.2.1, t.2.2.2)
  have hg₂ : Function.Injective g₂ :=
    hinjMaskV.prodMap (hinjMaskVb.prodMap (hfE.prodMap Function.injective_id))
  have hc₂ : (fun ω ↦ (maskRV (fun ω i ↦ fV (V ω i)) S ω,
      maskRV (fun ω i ↦ fVb (Vb ω i)) Sbar ω, (fE ∘ E) ω, U ω)) =
      g₂ ∘ (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, E ω, U ω)) := by
    ext ω : 1
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl)
    · by_cases hi : i ∈ S <;> simp [g₂, hi]
    · by_cases hi : i ∈ Sbar <;> simp [g₂, hi]
  refine ⟨U, hcU, predUnifK_comp_inj hUK hfB Function.injective_id, ?_, ?_⟩
  · rw [hc₁, mutualInfoBits_def, condMutualInfoBits_comp_inj_right p U _ _ hg₁,
      ← mutualInfoBits_def]
    exact hMI
  · rw [hc₂, condEntropyBits_comp_inj_right p (fF ∘ F) _ hg₂,
      condEntropyBits_comp_inj_left p F _ hfF]
    exact hCE

/-- Number `a_e` of `x` in the fiber `E = e` satisfying `sat(wFun x, S, Sbar) = 1`
(`Section 4.4`, line 785). -/
noncomputable def satCount {Ω γ αE : Type*} [Fintype γ] {k : ℕ}
    (p : PMF Ω) (X : Ω → γ) (E : Ω → αE) (wFun : γ → Fin k → Fin 2)
    (S Sbar : Finset (Fin k)) (e : αE) : ℕ :=
  (@Finset.filter γ (fun x : γ ↦
    p.map (fun ω ↦ (X ω, E ω)) (x, e) ≠ 0 ∧ satIndicator (wFun x) S Sbar = true)
    (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `satCount`. -/
lemma satCount_def {Ω γ αE : Type*} [Fintype γ] {k : ℕ}
    (p : PMF Ω) (X : Ω → γ) (E : Ω → αE) (wFun : γ → Fin k → Fin 2)
    (S Sbar : Finset (Fin k)) (e : αE) :
    satCount p X E wFun S Sbar e =
      (@Finset.filter γ (fun x : γ ↦
        p.map (fun ω ↦ (X ω, E ω)) (x, e) ≠ 0 ∧ satIndicator (wFun x) S Sbar = true)
        (Classical.decPred _) Finset.univ).card := by
  unfold satCount; rfl

/-- Rewrites `satCount` using any `DecidablePred` instance. -/
lemma satCount_eq_card_filter {Ω γ αE : Type*} [Fintype γ] {k : ℕ}
    (p : PMF Ω) (X : Ω → γ) (E : Ω → αE) (wFun : γ → Fin k → Fin 2)
    (S Sbar : Finset (Fin k)) (e : αE)
    (dec : DecidablePred fun x : γ ↦
      p.map (fun ω ↦ (X ω, E ω)) (x, e) ≠ 0 ∧ satIndicator (wFun x) S Sbar = true) :
    satCount p X E wFun S Sbar e =
      (@Finset.filter γ (fun x : γ ↦
        p.map (fun ω ↦ (X ω, E ω)) (x, e) ≠ 0 ∧ satIndicator (wFun x) S Sbar = true)
        dec Finset.univ).card := by
  rw [satCount_def]
  congr 1
  ext x
  simp

end SatPredicateSection

/-! ### Section 3: Counting Equation and Soundness Lemmas (`Section 4.4`, lines 802–845) -/

section ColdCountingSection

private lemma fin_two_cases_edge (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma support_map_of_mem_edges {Ω α : Type*} {p : PMF Ω} (X : Ω → α) {ω : Ω}
    (hω : ω ∈ p.support) : X ω ∈ (p.map X).support :=
  (PMF.mem_support_map_iff X p (X ω)).2 ⟨ω, hω, rfl⟩

private lemma support_mem_of_map_ne_zero_edges {Ω α : Type*} {p : PMF Ω} {X : Ω → α} {x : α}
    (hx : p.map X x ≠ 0) : ∃ ω ∈ p.support, X ω = x :=
  (PMF.mem_support_map_iff X p x).1 (((p.map X).mem_support_iff x).2 hx)

private lemma pmf_map_proj_sum_left_edges {Ω α β : Type*} [Fintype α] [Finite β]
    (p : PMF Ω) (A : Ω → α) (B : Ω → β) (b : β) :
    (∑ a : α, p.map (fun ω ↦ (A ω, B ω)) (a, b)) = p.map B b := by
  let _ : Fintype β := Fintype.ofFinite β
  have hcomp : p.map B = (p.map fun ω ↦ (A ω, B ω)).map Prod.snd := by rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb'.symm]
  · intro hm; exact absurd (Finset.mem_univ b) hm

private lemma supportCardRV_eq_card_support_edges {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    supportCardRV p X = (Finset.univ.filter fun x : α ↦ p.map X x ≠ 0).card := by
  classical
  rw [supportCardRV_def]
  congr 1; ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨ω, hω, hxeq⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hxeq
    exact ((p.map X).mem_support_iff (X ω)).1
      (support_map_of_mem_edges X ((p.mem_support_iff ω).2 hω))
  · obtain ⟨ω, hω, hxeq⟩ := support_mem_of_map_ne_zero_edges hx
    exact ⟨ω, (p.mem_support_iff ω).1 hω, hxeq⟩

/-- Fixed-encoding counting equation (`Section 4.4`, lines 821–844): given fixed encodings
`(φF, φW, φV, φVb)` and map `wFun` witnessing `predCold`, every `predSatBase` constraint yields an
integer `r ≤ kU` such that `satCount * kU = r * (l + satCount)`. Sharing the parameters
`(φF, φW, φV, φVb, wFun)` allows combining multiple `predSatBase` constraints on one labeling. -/
theorem lemma_cold_count_eq_with {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β]
    [Fintype γ] [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F)
    {φF : αF → Fin 2} {φW : Fin (k + 1) → αW → Fin 2}
    {φV : Fin (k + 1) → αV → Fin 2} {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    {E : Ω → αE} {l : ℕ} (hSplit : SplitsUniformly p X E l)
    {kU : ℕ} [NeZero kU] {rk : UnifRatParams kU} {rk1 : UnifRatParams (kU + 1)}
    {S Sbar : Finset (Fin (k + 1))} (hSat : predSatBase p B kU rk rk1 S Sbar E V Vb F) :
    ∀ e ∈ (p.map E).support, ∃ r ≤ kU,
      satCount p X E wFun S Sbar e * kU = r * (l + satCount p X E wFun S Sbar e) := by
  classical
  have hMI_XF := predCold_mutualInfoBits_X_F hBc hCold
  let Wφ : Ω → Fin (k + 1) → Fin 2 := fun ω i ↦ φW i (W ω i)
  let Vφ : Ω → Fin (k + 1) → Fin 2 := fun ω i ↦ φV i (V ω i)
  let Vbφ : Ω → Fin (k + 1) → Fin 2 := fun ω i ↦ φVb i (Vb ω i)
  let Fφ : Ω → Fin 2 := φF ∘ F
  have hF_half : ∀ b : Fin 2, p.map Fφ b = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [show Fφ = φF ∘ F from rfl, hF_law, PMF.uniformFintype_apply, Fintype.card_fin]
    rfl
  have hXF_law : ∀ x b, p.map (fun ω ↦ (X ω, Fφ ω)) (x, b) = p.map X x * (2 : ℝ≥0∞)⁻¹ :=
    fun x b ↦ by
      have hmi : mutualInfoBits p X Fφ = 0 := by
        have h1 : condEntropyBits p Fφ F = 0 := condEntropyBits_comp_self p φF F
        have h2 : condEntropyBits p F Fφ = 0 := by
          refine (condEntropyBits_eq_zero_iff_exists_fun p F Fφ).2 ?_
          obtain ⟨ω₀, _⟩ := p.support_nonempty
          refine ⟨fun y ↦ if hy : ∃ a ∈ (p.map F).support, φF a = y then
            Classical.choose hy else F ω₀, fun ω hω ↦ ?_⟩
          have hex : ∃ a ∈ (p.map F).support, φF a = Fφ ω :=
            ⟨F ω, (PMF.mem_support_map_iff F p (F ω)).2 ⟨ω, hω, rfl⟩, rfl⟩
          dsimp only
          rw [dite_eq_left hex]
          have hspec := Classical.choose_spec hex
          exact (iF _ hspec.1 _ ((PMF.mem_support_map_iff F p (F ω)).2 ⟨ω, hω, rfl⟩)
            hspec.2).symm
        rw [mutualInfoBits_def, condMutualInfoBits_comm,
          condMutualInfoBits_congr_func_left h1 h2 X (fun _ ↦ ()),
          condMutualInfoBits_comm, ← mutualInfoBits_def]
        exact hMI_XF
      rw [(mutualInfoBits_eq_zero_iff p X Fφ).1 hmi x b, hF_half b]
  rcases hSat with ⟨U, _, hUK, hMI_U, hCE_F⟩
  obtain ⟨hUu, hUc⟩ := predUnifK_sound hBc hUK
  rw [splitsUniformly_def] at hSplit
  rcases hSplit with ⟨_, hCE_EX, hE_fib⟩
  obtain ⟨gE, hgE⟩ := (condEntropyBits_eq_zero_iff_exists_fun p E X).1 hCE_EX
  have hEX_F : ∀ x e b, p.map (fun ω ↦ (X ω, E ω, Fφ ω)) (x, e, b) =
      p.map (fun ω ↦ (X ω, E ω)) (x, e) * (2 : ℝ≥0∞)⁻¹ := fun x e b ↦ by
    by_cases hxe : gE x = e
    · have heq1 : p.map (fun ω ↦ (X ω, E ω, Fφ ω)) (x, e, b) =
          p.map (fun ω ↦ (X ω, Fφ ω)) (x, b) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases hω0 : p ω = 0
        · simp [hω0]
        · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
          by_cases hxb : (x, b) = (X ω, Fφ ω)
          · obtain ⟨hxω, hbω⟩ := Prod.mk.inj hxb
            have heω : e = E ω := by rw [← hxe, hxω, ← hgE ω hω]
            simp [hxω, heω, hbω]
          · have hne : (x, e, b) ≠ (X ω, E ω, Fφ ω) := fun h ↦ hxb
              (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
            simp [hxb, hne]
      have heq2 : p.map (fun ω ↦ (X ω, E ω)) (x, e) = p.map X x := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases hω0 : p ω = 0
        · simp [hω0]
        · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
          by_cases hxω : x = X ω
          · have heω : e = E ω := by rw [← hxe, hxω, ← hgE ω hω]
            simp [hxω, heω]
          · have hne : (x, e) ≠ (X ω, E ω) := fun h ↦ hxω (Prod.mk.inj h).1
            simp [hxω, hne]
      rw [heq1, heq2, hXF_law x b]
    · have h1 : p.map (fun ω ↦ (X ω, E ω, Fφ ω)) (x, e, b) = 0 := by
        by_contra hnz
        obtain ⟨ω, hω, hωeq⟩ := support_mem_of_map_ne_zero_edges hnz
        exact hxe (by
          rw [← (Prod.mk.inj hωeq).1, ← hgE ω hω]
          exact (Prod.mk.inj (Prod.mk.inj hωeq).2).1)
      have h2 : p.map (fun ω ↦ (X ω, E ω)) (x, e) = 0 := by
        by_contra hnz
        obtain ⟨ω, hω, hωeq⟩ := support_mem_of_map_ne_zero_edges hnz
        exact hxe (by
          rw [← (Prod.mk.inj hωeq).1, ← hgE ω hω]
          exact (Prod.mk.inj hωeq).2)
      rw [h1, h2, zero_mul]
  let φMaskV : (Fin (k + 1) → Option αV) → (Fin (k + 1) → Option (Fin 2)) :=
    fun m i ↦ Option.map (φV i) (m i)
  let φMaskVb : (Fin (k + 1) → Option αVb) → (Fin (k + 1) → Option (Fin 2)) :=
    fun m i ↦ Option.map (φVb i) (m i)
  have hMaskV_eq : ∀ ω, φMaskV (maskRV V S ω) = maskRV Vφ S ω := fun ω ↦ funext fun i ↦ by
    by_cases hi : i ∈ S <;> simp [φMaskV, Vφ, hi]
  have hMaskVb_eq : ∀ ω, φMaskVb (maskRV Vb Sbar ω) = maskRV Vbφ Sbar ω :=
    fun ω ↦ funext fun i ↦ by by_cases hi : i ∈ Sbar <;> simp [φMaskVb, Vbφ, hi]
  have hZeroMask : ∀ ω ∈ p.support,
      (maskRV Vφ S ω = maskZero S ∧ maskRV Vbφ Sbar ω = maskZero Sbar) ↔
      (Fφ ω = 0 ∨ (Fφ ω = 1 ∧ satIndicator (wFun (X ω)) S Sbar = true)) := fun ω hω ↦ by
    have hV_cond : maskRV Vφ S ω = maskZero S ↔
        (Fφ ω = 0 ∨ ∀ i ∈ S, Wφ ω i = 1) := by
      constructor
      · intro hm
        rcases fin_two_cases_edge (Fφ ω) with hf0 | hf1
        · exact Or.inl hf0
        · right; intro i hi
          have hvi := congrFun hm i
          simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def, Option.some.injEq] at hvi
          have hrel_i := (hrel ω hω i).1
          change Vφ ω i = (1 - Wφ ω i) * Fφ ω at hrel_i
          rw [hf1, mul_one, hvi] at hrel_i
          rcases fin_two_cases_edge (Wφ ω i) with hw0 | hw1
          · rw [hw0] at hrel_i; cases hrel_i
          · exact hw1
      · rintro (hf0 | h1)
        · funext i; by_cases hi : i ∈ S
          · simp only [maskRV_apply, maskZero_def, hi, ↓reduceIte, Option.some.injEq]
            change φV i (V ω i) = 0; rw [(hrel ω hω i).1, show φF (F ω) = 0 from hf0, mul_zero]
          · simp [maskRV_apply, maskZero_def, hi]
        · funext i; by_cases hi : i ∈ S
          · simp only [maskRV_apply, maskZero_def, hi, ↓reduceIte, Option.some.injEq]
            change φV i (V ω i) = 0
            rw [(hrel ω hω i).1, show φW i (W ω i) = 1 from h1 i hi]; simp
          · simp [maskRV_apply, maskZero_def, hi]
    have hVb_cond : maskRV Vbφ Sbar ω = maskZero Sbar ↔
        (Fφ ω = 0 ∨ ∀ i ∈ Sbar, Wφ ω i = 0) := by
      constructor
      · intro hm
        rcases fin_two_cases_edge (Fφ ω) with hf0 | hf1
        · exact Or.inl hf0
        · right; intro i hi
          have hvbi := congrFun hm i
          simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def, Option.some.injEq] at hvbi
          have hrel_i := (hrel ω hω i).2
          change Vbφ ω i = Wφ ω i * Fφ ω at hrel_i
          rw [hf1, mul_one, hvbi] at hrel_i
          rcases fin_two_cases_edge (Wφ ω i) with hw0 | hw1
          · exact hw0
          · rw [hw1] at hrel_i; cases hrel_i
      · rintro (hf0 | h0)
        · funext i; by_cases hi : i ∈ Sbar
          · simp only [maskRV_apply, maskZero_def, hi, ↓reduceIte, Option.some.injEq]
            change φVb i (Vb ω i) = 0; rw [(hrel ω hω i).2, show φF (F ω) = 0 from hf0, mul_zero]
          · simp [maskRV_apply, maskZero_def, hi]
        · funext i; by_cases hi : i ∈ Sbar
          · simp only [maskRV_apply, maskZero_def, hi, ↓reduceIte, Option.some.injEq]
            change φVb i (Vb ω i) = 0
            rw [(hrel ω hω i).2, show φW i (W ω i) = 0 from h0 i hi]; simp
          · simp [maskRV_apply, maskZero_def, hi]
    rw [hV_cond, hVb_cond, ← hW_fun ω hω, satIndicator_eq_true_iff]
    rcases fin_two_cases_edge (Fφ ω) with hf0 | hf1
    · simp [hf0]
    · simp [hf1, Wφ]
  intro e he
  obtain ⟨Se, _, hSe_supp, hSe_mass⟩ := hE_fib e he
  have hmask_injV : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      maskRV Vφ S ω₁ = maskRV Vφ S ω₂ → maskRV V S ω₁ = maskRV V S ω₂ :=
    fun ω₁ h1 ω₂ h2 heq ↦ by
      funext i; by_cases hi : i ∈ S
      · simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq]
        have := congrFun heq i
        simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq] at this
        exact iV i _ (support_map_of_mem_edges (fun ω' ↦ V ω' i) h1)
          _ (support_map_of_mem_edges (fun ω' ↦ V ω' i) h2) this
      · simp [maskRV_apply, hi]
  have hmask_injVb : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      maskRV Vbφ Sbar ω₁ = maskRV Vbφ Sbar ω₂ → maskRV Vb Sbar ω₁ = maskRV Vb Sbar ω₂ :=
    fun ω₁ h1 ω₂ h2 heq ↦ by
      funext i; by_cases hi : i ∈ Sbar
      · simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq]
        have := congrFun heq i
        simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq] at this
        exact iVb i _ (support_map_of_mem_edges (fun ω' ↦ Vb ω' i) h1)
          _ (support_map_of_mem_edges (fun ω' ↦ Vb ω' i) h2) this
      · simp [maskRV_apply, hi]
  let Yφ := fun ω ↦ (maskRV Vφ S ω, maskRV Vbφ Sbar ω, E ω)
  have hMI_Uφ : mutualInfoBits p U Yφ = 0 := by
    have h1 : condEntropyBits p (fun ω ↦ (E ω, maskRV V S ω, maskRV Vb Sbar ω)) Yφ = 0 := by
      refine (condEntropyBits_eq_zero_iff_exists_fun p _ _).2 ?_
      obtain ⟨ω₀, _⟩ := p.support_nonempty
      refine ⟨fun y ↦ if hy : ∃ ω ∈ p.support, Yφ ω = y then
        let ω' := Classical.choose hy
        (E ω', maskRV V S ω', maskRV Vb Sbar ω') else
        (E ω₀, maskRV V S ω₀, maskRV Vb Sbar ω₀), fun ω hω ↦ ?_⟩
      have hex : ∃ ω' ∈ p.support, Yφ ω' = Yφ ω := ⟨ω, hω, rfl⟩
      dsimp only
      rw [dite_eq_left hex]
      obtain ⟨hω', hY'⟩ := Classical.choose_spec hex
      have hm1 := hmask_injV _ hω' _ hω (Prod.mk.inj hY').1
      have hm2 := hmask_injVb _ hω' _ hω (Prod.mk.inj (Prod.mk.inj hY').2).1
      have hm3 := (Prod.mk.inj (Prod.mk.inj hY').2).2
      exact Prod.ext hm3.symm (Prod.ext hm1.symm hm2.symm)
    have h2 : condEntropyBits p Yφ (fun ω ↦ (E ω, maskRV V S ω, maskRV Vb Sbar ω)) = 0 :=
      (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
        ⟨fun t ↦ (φMaskV t.2.1, φMaskVb t.2.2, t.1), fun ω _ ↦
          Prod.ext (hMaskV_eq ω).symm (Prod.ext (hMaskVb_eq ω).symm rfl)⟩
    rw [mutualInfoBits_def, condMutualInfoBits_comm,
      ← condMutualInfoBits_congr_func_left h1 h2 U (fun _ ↦ ()), condMutualInfoBits_comm,
      ← mutualInfoBits_def]
    exact hMI_U
  obtain ⟨gF, hgF⟩ := (condEntropyBits_eq_zero_iff_exists_fun p F
    (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, E ω, U ω))).1 hCE_F
  have hFφ_det : ∃ gFφ : (((Fin (k + 1) → Option (Fin 2)) ×
      (Fin (k + 1) → Option (Fin 2)) × αE) × Fin (Fintype.card Ω)) → Fin 2,
      ∀ ω ∈ p.support, Fφ ω = gFφ (Yφ ω, U ω) := by
    obtain ⟨ω₀, _⟩ := p.support_nonempty
    refine ⟨fun y ↦ if hy : ∃ ω ∈ p.support, (Yφ ω, U ω) = y then
      Fφ (Classical.choose hy) else Fφ ω₀, fun ω hω ↦ ?_⟩
    have hex : ∃ ω' ∈ p.support, (Yφ ω', U ω') = (Yφ ω, U ω) := ⟨ω, hω, rfl⟩
    dsimp only
    rw [dite_eq_left hex]
    obtain ⟨hω', hYU⟩ := Classical.choose_spec hex
    have hY' := (Prod.mk.inj hYU).1
    have hU' := (Prod.mk.inj hYU).2
    have hm1 := hmask_injV _ hω' _ hω (Prod.mk.inj hY').1
    have hm2 := hmask_injVb _ hω' _ hω (Prod.mk.inj (Prod.mk.inj hY').2).1
    have hm3 := (Prod.mk.inj (Prod.mk.inj hY').2).2
    have hm4 : (maskRV V S (Classical.choose hex), maskRV Vb Sbar (Classical.choose hex),
        E (Classical.choose hex), U (Classical.choose hex)) =
        (maskRV V S ω, maskRV Vb Sbar ω, E ω, U ω) :=
      Prod.ext hm1 (Prod.ext hm2 (Prod.ext hm3 hU'))
    have hFg : F (Classical.choose hex) = F ω :=
      (hgF _ hω').trans (by rw [hm4]; exact (hgF ω hω).symm)
    exact congrArg φF hFg.symm
  obtain ⟨gFφ, hgFφ⟩ := hFφ_det
  let y₀ : (Fin (k + 1) → Option (Fin 2)) × (Fin (k + 1) → Option (Fin 2)) × αE :=
    (maskZero S, maskZero Sbar, e)
  have hp_F0 : p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 0) = p.map E e * (2 : ℝ≥0∞)⁻¹ := by
    have h1 : p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 0) = p.map (fun ω ↦ (E ω, Fφ ω)) (e, 0) := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases he0 : (e, 0) = (E ω, Fφ ω)
        · obtain ⟨heω, hfω⟩ := Prod.mk.inj he0
          have hm := (hZeroMask ω hω).2 (Or.inl hfω.symm)
          have hy : y₀ = Yφ ω := Prod.ext hm.1.symm (Prod.ext hm.2.symm heω)
          simp [heω, hfω, hy]
        · have hne : (y₀, 0) ≠ (Yφ ω, Fφ ω) := fun h ↦ he0 <| by
            obtain ⟨hy, hf⟩ := Prod.mk.inj h
            exact Prod.ext (Prod.mk.inj (Prod.mk.inj hy).2).2 hf
          simp [he0, hne]
    rw [h1, ← pmf_map_proj_sum_left_edges p X (fun ω ↦ (E ω, Fφ ω)) (e, 0)]
    have hsum : (∑ x : γ, p.map (fun ω ↦ (X ω, (E ω, Fφ ω))) (x, (e, 0))) =
        (∑ x : γ, p.map (fun ω ↦ (X ω, E ω)) (x, e)) * (2 : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ hEX_F x e 0
    rw [hsum, pmf_map_proj_sum_left_edges p X E e]
  let Ae := Finset.univ.filter fun x : γ ↦
    p.map (fun ω ↦ (X ω, E ω)) (x, e) ≠ 0 ∧ satIndicator (wFun x) S Sbar = true
  have hae_def : satCount p X E wFun S Sbar e = Ae.card :=
    satCount_eq_card_filter p X E wFun S Sbar e _
  have hAe_sub : Ae ⊆ Se := fun x hx ↦
    (hSe_supp x).1 (Finset.mem_filter.1 hx).2.1
  have hp_F1 : p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 1) * (l : ℝ≥0∞) =
      (satCount p X E wFun S Sbar e : ℝ≥0∞) * (p.map E e * (2 : ℝ≥0∞)⁻¹) := by
    have h1 : p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 1) =
        ∑ x ∈ Ae, p.map (fun ω ↦ (X ω, E ω, Fφ ω)) (x, e, 1) := by
      rw [PMF.map_apply, tsum_fintype]
      simp_rw [PMF.map_apply, tsum_fintype]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases hcond : (y₀, 1) = (Yφ ω, Fφ ω)
        · rw [ite_eq_left hcond]
          obtain ⟨hy, hf⟩ := Prod.mk.inj hcond
          have heω : E ω = e := (Prod.mk.inj (Prod.mk.inj hy).2).2.symm
          have hmask : maskRV Vφ S ω = maskZero S ∧ maskRV Vbφ Sbar ω = maskZero Sbar :=
            ⟨(Prod.mk.inj hy).1.symm, (Prod.mk.inj (Prod.mk.inj hy).2).1.symm⟩
          have hsatX : satIndicator (wFun (X ω)) S Sbar = true := by
            rcases (hZeroMask ω hω).1 hmask with hf0 | ⟨_, hs⟩
            · exact absurd (hf.trans hf0) (by decide)
            · exact hs
          have hX_mem : X ω ∈ Ae := Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ((p.map fun ω' ↦ (X ω', E ω')).mem_support_iff _).1
              ((PMF.mem_support_map_iff _ p _).2 ⟨ω, hω, Prod.ext rfl heω⟩), hsatX⟩
          rw [Finset.sum_eq_single (X ω)]
          · simp [heω, hf]
          · intro x _ hxne; simp [hxne]
          · intro hm; exact absurd hX_mem hm
        · rw [ite_eq_right hcond]
          refine (Finset.sum_eq_zero fun x hxA ↦ ?_).symm
          have hne : (x, e, 1) ≠ (X ω, E ω, Fφ ω) := fun hxeq ↦ by
            obtain ⟨hxω, he1⟩ := Prod.mk.inj hxeq
            obtain ⟨heω, hfω⟩ := Prod.mk.inj he1
            have hsatX : satIndicator (wFun (X ω)) S Sbar = true := by
              rw [← hxω]; exact (Finset.mem_filter.1 hxA).2.2
            have hmask := (hZeroMask ω hω).2 (Or.inr ⟨hfω.symm, hsatX⟩)
            exact hcond (Prod.ext (Prod.ext hmask.1.symm (Prod.ext hmask.2.symm heω)) hfω)
          rw [ite_eq_right hne]
    rw [h1, Finset.sum_mul, hae_def]
    calc (∑ x ∈ Ae, p.map (fun ω ↦ (X ω, E ω, Fφ ω)) (x, e, 1) * (l : ℝ≥0∞))
        = ∑ x ∈ Ae, p.map (fun ω ↦ (X ω, E ω)) (x, e) * (l : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hEX_F x e 1]; ring
      _ = ∑ x ∈ Ae, p.map E e * (2 : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [hSe_mass x (hAe_sub hx)]
      _ = (Ae.card : ℝ≥0∞) * (p.map E e * (2 : ℝ≥0∞)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hp_Y₀ : p.map Yφ y₀ * (l : ℝ≥0∞) =
      ((l + satCount p X E wFun S Sbar e : ℕ) : ℝ≥0∞) * (p.map E e * (2 : ℝ≥0∞)⁻¹) := by
    have hsum : p.map Yφ y₀ = p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 0) +
        p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 1) := by
      have hm := pmf_map_proj_sum_left_edges p Fφ Yφ y₀
      have hswap : ∀ b : Fin 2, p.map (fun ω ↦ (Fφ ω, Yφ ω)) (b, y₀) =
          p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, b) := fun b ↦ by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases h1 : (b, y₀) = (Fφ ω, Yφ ω)
        · obtain ⟨hb, hy⟩ := Prod.mk.inj h1; simp [hb, hy]
        · have h2 : (y₀, b) ≠ (Yφ ω, Fφ ω) := fun h ↦ h1
            (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          simp [h1, h2]
      rw [← hm, Fin.sum_univ_two, hswap 0, hswap 1]
    rw [hsum, add_mul, hp_F0, hp_F1, Nat.cast_add, add_mul]
    ring
  let SU := Finset.univ.filter fun u : Fin (Fintype.card Ω) ↦ p.map U u ≠ 0
  have hSU_card : SU.card = kU := by
    rw [← supportCardRV_eq_card_support_edges p U]; exact hUc
  let R := SU.filter fun u ↦ gFφ (y₀, u) = 1
  have hR_le : R.card ≤ kU := (Finset.card_filter_le _ _).trans hSU_card.le
  have hu_const : ∀ u ∈ SU, p.map U u = (kU : ℝ≥0∞)⁻¹ := fun u hu ↦ by
    have hunz : p.map U u ≠ 0 := (Finset.mem_filter.1 hu).2
    have hreal := isUniformOnSupport_const_value hUu hunz; rw [hUc] at hreal
    refine (ENNReal.toReal_eq_toReal_iff' ((p.map U).apply_ne_top u)
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne kU)))).1 ?_
    simpa [one_div] using hreal
  have hp_F1_U : p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 1) * (kU : ℝ≥0∞) =
      (R.card : ℝ≥0∞) * p.map Yφ y₀ := by
    have hsumU : p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 1) =
        ∑ u ∈ SU, p.map (fun ω ↦ (Yφ ω, U ω, Fφ ω)) (y₀, u, 1) := by
      have hm := pmf_map_proj_sum_left_edges p U (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 1)
      have hswap : ∀ u, p.map (fun ω ↦ (U ω, Yφ ω, Fφ ω)) (u, y₀, 1) =
          p.map (fun ω ↦ (Yφ ω, U ω, Fφ ω)) (y₀, u, 1) := fun u ↦ by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases h1 : (u, y₀, 1) = (U ω, Yφ ω, Fφ ω)
        · obtain ⟨hu, h2⟩ := Prod.mk.inj h1; obtain ⟨hy, hf⟩ := Prod.mk.inj h2; simp [hu, hy, hf]
        · have h2 : (y₀, u, 1) ≠ (Yφ ω, U ω, Fφ ω) := fun h ↦ h1 <| by
            obtain ⟨hy, h3⟩ := Prod.mk.inj h; obtain ⟨hu, hf⟩ := Prod.mk.inj h3
            exact Prod.ext hu (Prod.ext hy hf)
          simp [h1, h2]
      rw [← hm]
      simp_rw [hswap]
      rw [← Finset.sum_subset (Finset.subset_univ SU)]
      intro u _ hu
      by_contra hne
      obtain ⟨ω, hω, hωeq⟩ := support_mem_of_map_ne_zero_edges hne
      have huω : U ω = u := (Prod.mk.inj (Prod.mk.inj hωeq).2).1
      exact hu (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        huω ▸ ((p.map U).mem_support_iff _).1 (support_map_of_mem_edges U hω)⟩)
    have hterm : ∀ u ∈ SU, p.map (fun ω ↦ (Yφ ω, U ω, Fφ ω)) (y₀, u, 1) =
        if gFφ (y₀, u) = 1 then p.map (fun ω ↦ (U ω, Yφ ω)) (u, y₀) else 0 := fun u _ ↦ by
      rw [PMF.map_apply, PMF.map_apply]
      by_cases hg : gFφ (y₀, u) = 1
      · rw [ite_eq_left hg]
        refine tsum_congr fun ω ↦ ?_
        by_cases hω0 : p ω = 0
        · simp [hω0]
        · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
          by_cases h1 : (u, y₀) = (U ω, Yφ ω)
          · obtain ⟨huω, hyω⟩ := Prod.mk.inj h1
            have hf1 : (1 : Fin 2) = Fφ ω := by rw [← hg, hgFφ ω hω, ← hyω, ← huω]
            simp [huω, hyω, hf1]
          · have h2 : (y₀, u, 1) ≠ (Yφ ω, U ω, Fφ ω) := fun h ↦ h1 <| by
              obtain ⟨hy, h3⟩ := Prod.mk.inj h; exact Prod.ext (Prod.mk.inj h3).1 hy
            simp [h1, h2]
      · rw [ite_eq_right hg, tsum_fintype]
        refine Finset.sum_eq_zero fun ω _ ↦ ?_
        by_cases hω0 : p ω = 0
        · simp [hω0]
        · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
          have hne : (y₀, u, 1) ≠ (Yφ ω, U ω, Fφ ω) := fun h ↦ by
            obtain ⟨hy, h3⟩ := Prod.mk.inj h; obtain ⟨hu, hf⟩ := Prod.mk.inj h3
            have := hgFφ ω hω; rw [← hy, ← hu, ← hf] at this; exact hg this.symm
          simp [hne]
    rw [hsumU, Finset.sum_congr rfl hterm]
    have hind : ∀ u ∈ SU,
        (if gFφ (y₀, u) = 1 then p.map (fun ω ↦ (U ω, Yφ ω)) (u, y₀) else 0) * (kU : ℝ≥0∞) =
        if gFφ (y₀, u) = 1 then p.map Yφ y₀ else 0 := fun u hu ↦ by
      by_cases hg : gFφ (y₀, u) = 1
      · rw [ite_eq_left hg, ite_eq_left hg, (mutualInfoBits_eq_zero_iff p U Yφ).1 hMI_Uφ u y₀,
          hu_const u hu, mul_comm ((kU : ℝ≥0∞)⁻¹) _, mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne kU)) (ENNReal.natCast_ne_top _),
          mul_one]
      · simp [hg]
    rw [Finset.sum_mul, Finset.sum_congr rfl hind, ← Finset.sum_filter]
    change ∑ _ ∈ R, p.map Yφ y₀ = _
    rw [Finset.sum_const, nsmul_eq_mul]
  have hlhs_eq : (satCount p X E wFun S Sbar e * kU : ℕ) * (p.map E e * (2 : ℝ≥0∞)⁻¹) =
      ((R.card * (l + satCount p X E wFun S Sbar e) : ℕ) : ℝ≥0∞) *
        (p.map E e * (2 : ℝ≥0∞)⁻¹) := by
    have heq : (satCount p X E wFun S Sbar e : ℝ≥0∞) * (p.map E e * (2 : ℝ≥0∞)⁻¹) *
        (kU : ℝ≥0∞) = (R.card : ℝ≥0∞) * (p.map Yφ y₀ * (l : ℝ≥0∞)) := by
      calc (satCount p X E wFun S Sbar e : ℝ≥0∞) * (p.map E e * (2 : ℝ≥0∞)⁻¹) * (kU : ℝ≥0∞)
          = (p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 1) * (l : ℝ≥0∞)) * (kU : ℝ≥0∞) := by rw [hp_F1]
        _ = (p.map (fun ω ↦ (Yφ ω, Fφ ω)) (y₀, 1) * (kU : ℝ≥0∞)) * (l : ℝ≥0∞) := by ring
        _ = ((R.card : ℝ≥0∞) * p.map Yφ y₀) * (l : ℝ≥0∞) := by rw [hp_F1_U]
        _ = (R.card : ℝ≥0∞) * (p.map Yφ y₀ * (l : ℝ≥0∞)) := by ring
    rw [hp_Y₀] at heq
    push_cast at heq ⊢
    calc (satCount p X E wFun S Sbar e : ℝ≥0∞) * (kU : ℝ≥0∞) * (p.map E e * (2 : ℝ≥0∞)⁻¹)
        = (satCount p X E wFun S Sbar e : ℝ≥0∞) * (p.map E e * (2 : ℝ≥0∞)⁻¹) *
            (kU : ℝ≥0∞) := by ring
      _ = (R.card : ℝ≥0∞) * (((l : ℝ≥0∞) + (satCount p X E wFun S Sbar e : ℝ≥0∞)) *
            (p.map E e * (2 : ℝ≥0∞)⁻¹)) := heq
      _ = (R.card : ℝ≥0∞) * ((l : ℝ≥0∞) + (satCount p X E wFun S Sbar e : ℝ≥0∞)) *
            (p.map E e * (2 : ℝ≥0∞)⁻¹) := by ring
  have hpe_pos : p.map E e * (2 : ℝ≥0∞)⁻¹ ≠ 0 :=
    mul_ne_zero ((p.map E).mem_support_iff e |>.1 he) (by simp)
  have hpe_ntop : p.map E e * (2 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ((p.map E).apply_ne_top e) (by simp)
  have hsimp : ∀ a : ℝ≥0∞,
      a * (p.map E e * (2 : ℝ≥0∞)⁻¹) * (p.map E e * (2 : ℝ≥0∞)⁻¹)⁻¹ = a :=
    fun a ↦ by rw [mul_assoc, ENNReal.mul_inv_cancel hpe_pos hpe_ntop, mul_one]
  have hmul := congrArg (· * (p.map E e * (2 : ℝ≥0∞)⁻¹)⁻¹) hlhs_eq
  rw [hsimp, hsimp] at hmul
  exact ⟨R.card, hR_le, Nat.cast_injective hmul⟩

/-- Core counting equation (`Section 4.4`, lines 821–827 and 830–844): existential version
obtaining a consistent `(φW, wFun)` pair from `predCold` and `SplitsUniformly`. -/
theorem lemma_cold_count_eq {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β]
    [Fintype γ] [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F)
    {E : Ω → αE} {l : ℕ} (hSplit : SplitsUniformly p X E l)
    {kU : ℕ} [NeZero kU] {rk : UnifRatParams kU} {rk1 : UnifRatParams (kU + 1)}
    {S Sbar : Finset (Fin (k + 1))} (hSat : predSatBase p B kU rk rk1 S Sbar E V Vb F) :
    ∃ (φW : Fin (k + 1) → αW → Fin 2) (wFun : γ → Fin (k + 1) → Fin 2),
      (∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂) ∧
      (∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω)) ∧
      ∀ e ∈ (p.map E).support, ∃ r ≤ kU,
        satCount p X E wFun S Sbar e * kU = r * (l + satCount p X E wFun S Sbar e) := by
  classical
  obtain ⟨φF, φW, φV, φVb, iF, iW, iV, iVb, hF_law, _, _, hrel, _⟩ :=
    predCol'_sound hBc hCold.1
  obtain ⟨gW, hgW⟩ := (condEntropyBits_eq_zero_iff_exists_fun p W X).1 hCold.2.1
  let wFun : γ → Fin (k + 1) → Fin 2 := fun x i ↦ φW i (gW x i)
  have hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω) := fun ω hω ↦ by
    funext i; exact congrArg (φW i) (congrFun (hgW ω hω) i)
  exact ⟨φW, wFun, iW, hW_fun,
    lemma_cold_count_eq_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun hSplit hSat⟩

/-- Fixed-encoding "only if" direction of Lemma `\label{lemma:cold1}` (`Section 4.4`, line 803). -/
theorem lemma_cold1_only_if_with {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β]
    [Fintype γ] [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F)
    {φF : αF → Fin 2} {φW : Fin (k + 1) → αW → Fin 2}
    {φV : Fin (k + 1) → αV → Fin 2} {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 2)
    {S Sbar : Finset (Fin (k + 1))} (hSat : predSatNeHalf p B S Sbar E V Vb F) :
    ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≠ 1 := fun e he h1 ↦ by
  obtain ⟨r, _, hr⟩ :=
    lemma_cold_count_eq_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun hSplit hSat e he
  rw [h1] at hr
  omega

/-- Fixed-encoding "only if" direction of Lemma `\label{lemma:cold2}` (`Section 4.4`, line 808). -/
theorem lemma_cold2_only_if_with {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β]
    [Fintype γ] [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F)
    {φF : αF → Fin 2} {φW : Fin (k + 1) → αW → Fin 2}
    {φV : Fin (k + 1) → αV → Fin 2} {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 2)
    {S Sbar : Finset (Fin (k + 1))} (hSat : predSatLeHalf p B S Sbar E V Vb F) :
    ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≤ 1 := by
  classical
  intro e he
  have hSp := hSplit
  rw [splitsUniformly_def] at hSp
  obtain ⟨Se, hSe_card, hSe_supp, _⟩ := hSp.2.2 e he
  have hle2 : satCount p X E wFun S Sbar e ≤ 2 := by
    rw [satCount_def, ← hSe_card]
    refine Finset.card_le_card fun x hx ↦ (hSe_supp x).1 ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hx
    exact hx.2.1
  obtain ⟨r, _, hr⟩ :=
    lemma_cold_count_eq_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun hSplit hSat e he
  by_contra hgt
  have h2 : satCount p X E wFun S Sbar e = 2 := by omega
  rw [h2] at hr
  omega

/-- Fixed-encoding "only if" direction of Lemma `\label{lemma:cold3}` (`Section 4.4`, line 813). -/
theorem lemma_cold3_only_if_with {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β]
    [Fintype γ] [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F)
    {φF : αF → Fin 2} {φW : Fin (k + 1) → αW → Fin 2}
    {φV : Fin (k + 1) → αV → Fin 2} {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 4)
    {S Sbar : Finset (Fin (k + 1))} (hSat : predSatLeThreeQuarters p B S Sbar E V Vb F) :
    ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≤ 3 := by
  classical
  intro e he
  have hSp := hSplit
  rw [splitsUniformly_def] at hSp
  obtain ⟨Se, hSe_card, hSe_supp, _⟩ := hSp.2.2 e he
  have hle4 : satCount p X E wFun S Sbar e ≤ 4 := by
    rw [satCount_def, ← hSe_card]
    refine Finset.card_le_card fun x hx ↦ (hSe_supp x).1 ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hx
    exact hx.2.1
  obtain ⟨r, _, hr⟩ :=
    lemma_cold_count_eq_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun hSplit hSat e he
  by_contra hgt
  have h4 : satCount p X E wFun S Sbar e = 4 := by omega
  rw [h4] at hr
  omega

/-- "Only if" direction of Lemma `\label{lemma:cold1}` (`Section 4.4`, line 803):
for `l = 2`, `predSatNeHalf` forbids `satCount = 1` on every fiber `e ∈ (p.map E).support`. -/
theorem lemma_cold1_only_if {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β]
    [Fintype γ] [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F)
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 2)
    {S Sbar : Finset (Fin (k + 1))} (hSat : predSatNeHalf p B S Sbar E V Vb F) :
    ∃ (φW : Fin (k + 1) → αW → Fin 2) (wFun : γ → Fin (k + 1) → Fin 2),
      (∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂) ∧
      (∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω)) ∧
      ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≠ 1 := by
  obtain ⟨φW, wFun, iW, hW_fun, hcnt⟩ := lemma_cold_count_eq hBc hCold hSplit hSat
  refine ⟨φW, wFun, iW, hW_fun, fun e he h1 ↦ ?_⟩
  obtain ⟨r, _, hr⟩ := hcnt e he
  rw [h1] at hr
  omega

/-- "Only if" direction of Lemma `\label{lemma:cold2}` (`Section 4.4`, line 808):
for `l = 2`, `predSatLeHalf` enforces `satCount ≤ 1` on every fiber `e ∈ (p.map E).support`. -/
theorem lemma_cold2_only_if {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β]
    [Fintype γ] [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F)
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 2)
    {S Sbar : Finset (Fin (k + 1))} (hSat : predSatLeHalf p B S Sbar E V Vb F) :
    ∃ (φW : Fin (k + 1) → αW → Fin 2) (wFun : γ → Fin (k + 1) → Fin 2),
      (∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂) ∧
      (∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω)) ∧
      ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≤ 1 := by
  classical
  obtain ⟨φW, wFun, iW, hW_fun, hcnt⟩ := lemma_cold_count_eq hBc hCold hSplit hSat
  refine ⟨φW, wFun, iW, hW_fun, fun e he ↦ ?_⟩
  rw [splitsUniformly_def] at hSplit
  obtain ⟨Se, hSe_card, hSe_supp, _⟩ := hSplit.2.2 e he
  have hle2 : satCount p X E wFun S Sbar e ≤ 2 := by
    rw [satCount_def, ← hSe_card]
    refine Finset.card_le_card fun x hx ↦ (hSe_supp x).1 ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hx
    exact hx.2.1
  obtain ⟨r, _, hr⟩ := hcnt e he
  by_contra hgt
  have h2 : satCount p X E wFun S Sbar e = 2 := by omega
  rw [h2] at hr
  omega

/-- "Only if" direction of Lemma `\label{lemma:cold3}` (`Section 4.4`, line 813):
for `l = 4`, `predSatLeThreeQuarters` enforces `satCount ≤ 3` on every fiber
`e ∈ (p.map E).support`. -/
theorem lemma_cold3_only_if {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β]
    [Fintype γ] [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F)
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 4)
    {S Sbar : Finset (Fin (k + 1))} (hSat : predSatLeThreeQuarters p B S Sbar E V Vb F) :
    ∃ (φW : Fin (k + 1) → αW → Fin 2) (wFun : γ → Fin (k + 1) → Fin 2),
      (∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂) ∧
      (∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω)) ∧
      ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≤ 3 := by
  classical
  obtain ⟨φW, wFun, iW, hW_fun, hcnt⟩ := lemma_cold_count_eq hBc hCold hSplit hSat
  refine ⟨φW, wFun, iW, hW_fun, fun e he ↦ ?_⟩
  rw [splitsUniformly_def] at hSplit
  obtain ⟨Se, hSe_card, hSe_supp, _⟩ := hSplit.2.2 e he
  have hle4 : satCount p X E wFun S Sbar e ≤ 4 := by
    rw [satCount_def, ← hSe_card]
    refine Finset.card_le_card fun x hx ↦ (hSe_supp x).1 ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hx
    exact hx.2.1
  obtain ⟨r, _, hr⟩ := hcnt e he
  by_contra hgt
  have h4 : satCount p X E wFun S Sbar e = 4 := by omega
  rw [h4] at hr
  omega

end ColdCountingSection

end Papers.arxiv_2408_02550
