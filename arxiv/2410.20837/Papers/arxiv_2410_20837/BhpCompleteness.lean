module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Gruszczyński, Zhiguang Zhao, "Hybrid
   logic for strict betweenness", arXiv:2410.20837 (v1), https://arxiv.org/abs/2410.20837v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20837.Betweenness
public import Papers.arxiv_2410_20837.HybridSyntax
public import Papers.arxiv_2410_20837.BhCalculus
public import Papers.arxiv_2410_20837.BhCompleteness
public import Papers.arxiv_2410_20837.BhpSoundness

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Zorn

/-!
# Soundness and Completeness of `Bh+` over `CDLBWE` and the Real Line

This module formalizes the second half of Section 7.4 of Gruszczyński--Zhao (`arXiv:2410.20837v1`),
establishing soundness and completeness of the Dedekind-complete hybrid betweenness logic `Bh+`
with respect to `CDLBWE` and the real betweenness frame `(ℝ, betweenOfLt)`, together with the
frame-logic coincidence `L(CDLBWE) = L(ℝ)`, hybrid non-definability of separability (`SCDLBWE`),
and Section 7.4 counterexamples, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `BhpProvable.validOnFrame_of_isCDLBWE`, `BhpProvable.validOnReal`, `not_bhpProvable_bot`:
  soundness and consistency of `Bh+` on `CDLBWE` and `(ℝ, betweenOfLt)`.
- `Consistent.exists_isMaxConsistent`: Zorn Lindenbaum lemma for arbitrary `P`, `Ω`, and `Ax`
  (Remark 7.20).
- `ratMCS`, `ratPropVal`, `ratNomVal`, `ratMCS_truth_iff`, `isSoundWrtModel_ratModel`,
  `realMCS`, `realPropVal`, `realNomVal`, `nom_mem_realMCS_iff`, `realMCS_truth_iff`:
  Dedekind completion $\mathfrak{M}^\Gamma_+$ over `ℝ` and Truth Lemma 7.21 (`lem:truth-lemma+`).
- `bhp_satisfiable_on_real_of_consistent`, `bhp_completeness`, `bhpProvable_iff_validOnReal`,
  `bhpProvable_iff_validOnCDLBWE`, `polyFormula_validOnReal_iff_bhpProvable`:
  Completeness Theorem 7.22 (`th:completeness-for-Bhp`) and Corollary 7.23.
- `bhFormula_validOnCDLBWE_iff_validOnReal`, `validOnFrame_cdlbwe_iff_validOnReal`,
  `validOnReal_imp_validOnLexRealUnit`, `not_relatively_definable_scdlbwe_in_cdlbwe`,
  `not_definable_scdlbwe`: `L(CDLBWE) = L(ℝ)` and non-definability of `SCDLBWE` in
  $\mathcal{H}_\beta(@, \mathsf{E})$.
- `piSetLiteral`, `errataPropVal`, `errataNomVal`, `isSoundWrtModel_errata`,
  `bmod_nom_mem_lambdaSet_sqrt_two`, `bmod_nom_notMem_sigmaSetLiteral_sqrt_two`,
  `errata_not_lemma_7_18_literal`, `errata_not_consistent_lambdaSet_union_piSetLiteral`,
  `betweenOfLtTypo`, `not_isB2_betweenOfLtTypo`, `not_isB4_betweenOfLtTypo`:
  Section 7.4 counterexamples on `(ℚ, betweenOfLt)` and `ℝ`.
-/

public section

namespace Papers.arxiv_2410_20837

universe u v v' w w₁ w₂

/-! ### Full soundness of `Bh+` on `CDLBWE` and `(ℝ, betweenOfLt)` -/

section BhpSoundnessOnCDLBWE

variable {P : Type u} {Ω : Type v} {W : Type w}

/-- Every theorem of `Bh+` (`BhpProvable p₀ q₀ φ`) is valid on every `CDLBWE` frame. -/
theorem BhpProvable.validOnFrame_of_isCDLBWE {B : W → W → W → Prop} (hB : IsCDLBWE B)
    {p₀ q₀ : P} {φ : BhFormula P Ω} (hd : BhpProvable p₀ q₀ φ) : φ.ValidOnFrame B := by
  refine BhDerives.validOnFrame_of_isDLBWE hB.toIsDLBWE (fun ψ hψ ↦ ?_)
    ((bhpProvable_iff p₀ q₀ φ).mp hd)
  rw [bhpAx_def, Set.mem_singleton_iff] at hψ
  subst hψ
  exact validOnFrame_axD_of_isCDLBWE hB p₀ q₀

/-- Every theorem of `Bh+` is valid on the real betweenness frame `(ℝ, betweenOfLt)`. -/
theorem BhpProvable.validOnReal {p₀ q₀ : P} {φ : BhFormula P Ω}
    (hd : BhpProvable p₀ q₀ φ) : φ.ValidOnFrame (betweenOfLt : ℝ → ℝ → ℝ → Prop) :=
  hd.validOnFrame_of_isCDLBWE isSCDLBWE_real.toIsCDLBWE

/-- Syntactic consistency of `Bh+`: falsum is not provable in `Bh+`. -/
theorem not_bhpProvable_bot (p₀ q₀ : P) :
    ¬ BhpProvable p₀ q₀ (BhFormula.bot : BhFormula P Ω) := fun hbot ↦
  BhFormula.satisfies_bot ((BhFormula.validOnFrame_iff _ _).mp
    hbot.validOnReal (fun _ ↦ ∅) (fun _ ↦ (0 : ℝ)) (0 : ℝ))

end BhpSoundnessOnCDLBWE

/-! ### Standard Zorn Lindenbaum Lemma (Remark 7.20, `main.tex:1242-1245`) -/

section ZornLindenbaum

variable {P : Type u} {Ω : Type v}

private lemma exists_mem_chain_of_list_mem_sUnion {c : Set (Set (BhFormula P Ω))}
    (hc : IsChain (· ⊆ ·) c) (hcne : c.Nonempty) (l : List (BhFormula P Ω))
    (hl : ∀ ψ ∈ l, ψ ∈ ⋃₀ c) :
    ∃ t ∈ c, ∀ ψ ∈ l, ψ ∈ t := by
  induction l with
  | nil =>
      obtain ⟨s₀, hs₀⟩ := hcne
      exact ⟨s₀, hs₀, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons ψ tl ih =>
      obtain ⟨t₁, ht₁, hψ⟩ := Set.mem_sUnion.mp (hl ψ List.mem_cons_self)
      obtain ⟨t₂, ht₂, htl⟩ := ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ)
      rcases hc.total ht₁ ht₂ with hsub | hsub
      · refine ⟨t₂, ht₂, fun χ hχ ↦ ?_⟩
        rcases List.mem_cons.mp hχ with rfl | hmem
        · exact hsub hψ
        · exact htl χ hmem
      · refine ⟨t₁, ht₁, fun χ hχ ↦ ?_⟩
        rcases List.mem_cons.mp hχ with rfl | hmem
        · exact hψ
        · exact hsub (htl χ hmem)

/-- Standard Zorn Lindenbaum lemma (Remark 7.20, `main.tex:1242-1245`): every `Ax`-consistent set
`Φ` over arbitrary propositional variables `P` and nominals `Ω` extends to a maximally
`Ax`-consistent set `Γ`. -/
theorem Consistent.exists_isMaxConsistent {Ax Φ : Set (BhFormula P Ω)}
    (hΦ : Consistent Ax Φ) :
    ∃ Γ : Set (BhFormula P Ω), Φ ⊆ Γ ∧ IsMaxConsistent Ax Γ := by
  let S : Set (Set (BhFormula P Ω)) := { Δ | Φ ⊆ Δ ∧ Consistent Ax Δ }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hcne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s₀, hs₀⟩ := hcne
      exact (hcS hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
    · rw [consistent_iff, setDerives_iff]
      rintro ⟨l, hl, hd⟩
      obtain ⟨t, htc, hlt⟩ := exists_mem_chain_of_list_mem_sUnion hc hcne l hl
      exact ((consistent_iff Ax t).mp (hcS htc).2) ((setDerives_iff Ax t _).mpr ⟨l, hlt, hd⟩)
  obtain ⟨Γ, hΦΓ, hmax⟩ := zorn_subset_nonempty S hchain Φ ⟨Set.Subset.rfl, hΦ⟩
  refine ⟨Γ, hΦΓ, (isMaxConsistent_iff Ax Γ).mpr ⟨hmax.1.2, fun Δ hΔ hsub ↦ ?_⟩⟩
  have hΔS : Δ ∈ S := ⟨hΦΓ.trans hsub, hΔ⟩
  exact Set.Subset.antisymm (hmax.2 hΔS hsub) hsub

end ZornLindenbaum

/-! ### Completion $\mathfrak{M}^\Gamma_+$ over `ℝ` and Truth Lemma 7.21 (`main.tex:1249-1293`) -/

section CompletedModelAndTruthLemma

variable {P : Type u} {Ω : Type v}

private lemma betweenOfLt_coe_rat_iff {a b c : ℚ} :
    betweenOfLt (a : ℝ) (b : ℝ) (c : ℝ) ↔ betweenOfLt a b c := by
  simp only [betweenOfLt_iff, Rat.cast_lt]

/-- Rational-indexed maximally consistent set $\Gamma_a := (e^{-1}(a)).1$ induced by a
betweenness isomorphism `e : CanonicalWorld Γ ≃ ℚ` (`main.tex:1139`, `1249`). -/
def ratMCS (Γ : Set (BhFormula P Ω)) (e : CanonicalWorld Γ ≃ ℚ) (a : ℚ) :
    Set (BhFormula P Ω) :=
  (e.symm a).1

theorem ratMCS_def (Γ : Set (BhFormula P Ω)) (e : CanonicalWorld Γ ≃ ℚ) (a : ℚ) :
    ratMCS Γ e a = (e.symm a).1 := by rfl

@[simp] theorem ratMCS_apply_equiv (Γ : Set (BhFormula P Ω)) (e : CanonicalWorld Γ ≃ ℚ)
    (u : CanonicalWorld Γ) : ratMCS Γ e (e u) = u.1 := by
  simp [ratMCS]

theorem isMaxConsistent_ratMCS {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    (e : CanonicalWorld Γ ≃ ℚ) (a : ℚ) :
    IsMaxConsistent Ax (ratMCS Γ e a) :=
  isMaxConsistent_canonicalWorld hΓ (e.symm a)

/-- Propositional valuation `V(p) = { a : ℚ | p ∈ Γ_a }` of the rational-tagged canonical model. -/
def ratPropVal (Γ : Set (BhFormula P Ω)) (e : CanonicalWorld Γ ≃ ℚ) (p : P) : Set ℚ :=
  { a : ℚ | BhFormula.var p ∈ ratMCS Γ e a }

theorem ratPropVal_def (Γ : Set (BhFormula P Ω)) (e : CanonicalWorld Γ ≃ ℚ) (p : P) :
    ratPropVal Γ e p = { a : ℚ | BhFormula.var p ∈ ratMCS Γ e a } := by rfl

@[simp, grind =] theorem mem_ratPropVal_iff {Γ : Set (BhFormula P Ω)}
    {e : CanonicalWorld Γ ≃ ℚ} {p : P} {a : ℚ} :
    a ∈ ratPropVal Γ e p ↔ BhFormula.var p ∈ ratMCS Γ e a := by rfl

/-- Nominal valuation `V(i) = e(Δ_i)` of the rational-tagged canonical model. -/
def ratNomVal (Γ : Set (BhFormula P Ω)) (e : CanonicalWorld Γ ≃ ℚ) (i : Ω) : ℚ :=
  e (canonicalNomVal Γ i)

theorem ratNomVal_def (Γ : Set (BhFormula P Ω)) (e : CanonicalWorld Γ ≃ ℚ) (i : Ω) :
    ratNomVal Γ e i = e (canonicalNomVal Γ i) := by rfl

@[simp] theorem ratMCS_ratNomVal (Γ : Set (BhFormula P Ω)) (e : CanonicalWorld Γ ≃ ℚ)
    (i : Ω) : ratMCS Γ e (ratNomVal Γ e i) = yieldedSet Γ i := by
  simp [ratMCS, ratNomVal]

/-- Existence Lemma transported to the rational-tagged canonical model `(ℚ, betweenOfLt)`. -/
theorem ratMCS_existence {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    (hpaste : IsPastedMCS Γ) (e : CanonicalWorld Γ ≃ ℚ)
    (he : ∀ u v w : CanonicalWorld Γ,
      canonicalBetweenness Γ u v w ↔ betweenOfLt (e u) (e v) (e w))
    {q : ℚ} {φ ψ : BhFormula P Ω} (h : BhFormula.bmod φ ψ ∈ ratMCS Γ e q) :
    ∃ a b : ℚ, betweenOfLt a q b ∧ φ ∈ ratMCS Γ e a ∧ ψ ∈ ratMCS Γ e b := by
  obtain ⟨v, w, hvw, hφ, hψ⟩ := canonical_existence hΓ hpaste (u := e.symm q) h
  refine ⟨e v, e w, ?_, by simpa using hφ, by simpa using hψ⟩
  have hbt := (he v (e.symm q) w).mp hvw
  simpa using hbt

/-- Truth Lemma transported to the rational-tagged canonical model `(ℚ, betweenOfLt)`. -/
theorem ratMCS_truth_iff {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    (hpaste : IsPastedMCS Γ) (e : CanonicalWorld Γ ≃ ℚ)
    (he : ∀ u v w : CanonicalWorld Γ,
      canonicalBetweenness Γ u v w ↔ betweenOfLt (e u) (e v) (e w))
    (a : ℚ) (φ : BhFormula P Ω) :
    φ.Satisfies (betweenOfLt : ℚ → ℚ → ℚ → Prop) (ratPropVal Γ e) (ratNomVal Γ e) a ↔
      φ ∈ ratMCS Γ e a := by
  have hpV : (fun p : P ↦ { q : ℚ | e.symm q ∈ canonicalPropVal Γ p }) = ratPropVal Γ e := by
    ext p q
    simp [ratPropVal_def, ratMCS_def]
  have hnV : (fun i : Ω ↦ e (canonicalNomVal Γ i)) = ratNomVal Γ e := rfl
  have htr := BhFormula.satisfies_equiv_iff e he (canonicalPropVal Γ) (canonicalNomVal Γ)
    (e.symm a) φ
  rw [e.apply_symm_apply, hpV, hnV] at htr
  exact htr.symm.trans (canonical_truth_iff hΓ hpaste (e.symm a) φ)

/-- Soundness of `Bh+` with respect to the rational-tagged canonical model of any pasted
`BhpAx p₀ q₀`-MCS (`main.tex:1135`, `1301`). -/
theorem isSoundWrtModel_ratModel {p₀ q₀ : P} {Γ : Set (BhFormula P Ω)}
    (hΓ : IsMaxConsistent (BhpAx p₀ q₀) Γ) (hpaste : IsPastedMCS Γ)
    (e : CanonicalWorld Γ ≃ ℚ)
    (he : ∀ u v w : CanonicalWorld Γ,
      canonicalBetweenness Γ u v w ↔ betweenOfLt (e u) (e v) (e w)) :
    IsSoundWrtModel p₀ q₀ (betweenOfLt : ℚ → ℚ → ℚ → Prop) (ratPropVal Γ e) (ratNomVal Γ e) := by
  rw [isSoundWrtModel_iff]
  intro θ hd a
  rw [ratMCS_truth_iff hΓ hpaste e he a θ]
  exact (isMaxConsistent_ratMCS hΓ e a).mem_of_derives ((bhpProvable_iff p₀ q₀ θ).mp hd)

/-- Real-indexed family of `BhpAx p₀ q₀`-maximally consistent sets $\Gamma_x$
(`main.tex:1243-1251`): agrees with `ratMCS Γ e a` at each rational `x = (a : ℝ)` and extends
`Λ_x ∪ Π_x` via Zorn's lemma at each irrational `x`. -/
noncomputable def realMCS {p₀ q₀ : P} (hpq : p₀ ≠ q₀) {Γ : Set (BhFormula P Ω)}
    (hΓ : IsMaxConsistent (BhpAx p₀ q₀) Γ) (hpaste : IsPastedMCS Γ)
    (e : CanonicalWorld Γ ≃ ℚ)
    (he : ∀ u v w : CanonicalWorld Γ,
      canonicalBetweenness Γ u v w ↔ betweenOfLt (e u) (e v) (e w))
    (x : ℝ) : Set (BhFormula P Ω) := by
  classical
  exact if hrat : ∃ a : ℚ, (a : ℝ) = x then
    ratMCS Γ e hrat.choose
  else
    have hx : Irrational x := fun ⟨a, ha⟩ ↦ hrat ⟨a, ha⟩
    have hcon := consistent_lambdaSet_union_piSet hpq
      (isSoundWrtModel_ratModel hΓ hpaste e he) hx
    hcon.exists_isMaxConsistent.choose

section FixedCompletedModel

variable {p₀ q₀ : P} (hpq : p₀ ≠ q₀) {Γ : Set (BhFormula P Ω)}
  (hΓ : IsMaxConsistent (BhpAx p₀ q₀) Γ) (hpaste : IsPastedMCS Γ)
  (e : CanonicalWorld Γ ≃ ℚ)
  (he : ∀ u v w : CanonicalWorld Γ,
    canonicalBetweenness Γ u v w ↔ betweenOfLt (e u) (e v) (e w))

@[simp] theorem realMCS_coe_rat (a : ℚ) :
    realMCS hpq hΓ hpaste e he (a : ℝ) = ratMCS Γ e a := by
  classical
  unfold realMCS
  split_ifs with hrat
  · exact congrArg (ratMCS Γ e) (Rat.cast_injective hrat.choose_spec)
  · exact False.elim (hrat ⟨a, rfl⟩)

theorem isMaxConsistent_realMCS (x : ℝ) :
    IsMaxConsistent (BhpAx p₀ q₀) (realMCS hpq hΓ hpaste e he x) := by
  classical
  by_cases hrat : ∃ a : ℚ, (a : ℝ) = x
  · obtain ⟨a, rfl⟩ := hrat
    rw [realMCS_coe_rat]
    exact isMaxConsistent_ratMCS hΓ e a
  · unfold realMCS
    split_ifs
    have hx : Irrational x := fun ⟨a, ha⟩ ↦ hrat ⟨a, ha⟩
    exact (consistent_lambdaSet_union_piSet hpq
      (isSoundWrtModel_ratModel hΓ hpaste e he) hx).exists_isMaxConsistent.choose_spec.2

theorem lambdaSet_subset_realMCS_of_irrational {x : ℝ} (hx : Irrational x) :
    lambdaSet (ratPropVal Γ e) (ratNomVal Γ e) x ⊆ realMCS hpq hΓ hpaste e he x := by
  classical
  unfold realMCS
  split_ifs with hrat
  · obtain ⟨a, ha⟩ := hrat
    exact False.elim (hx ⟨a, ha⟩)
  · exact Set.subset_union_left.trans
      (consistent_lambdaSet_union_piSet hpq
        (isSoundWrtModel_ratModel hΓ hpaste e he) hx).exists_isMaxConsistent.choose_spec.1

theorem piSet_subset_realMCS_of_irrational {x : ℝ} (hx : Irrational x) :
    piSet (ratPropVal Γ e) (ratNomVal Γ e) x ⊆ realMCS hpq hΓ hpaste e he x := by
  classical
  unfold realMCS
  split_ifs with hrat
  · obtain ⟨a, ha⟩ := hrat
    exact False.elim (hx ⟨a, ha⟩)
  · exact Set.subset_union_right.trans
      (consistent_lambdaSet_union_piSet hpq
        (isSoundWrtModel_ratModel hΓ hpaste e he) hx).exists_isMaxConsistent.choose_spec.1

theorem sigmaSet_subset_realMCS_of_irrational {x : ℝ} (hx : Irrational x) :
    sigmaSet (ratPropVal Γ e) (ratNomVal Γ e) x ⊆ realMCS hpq hΓ hpaste e he x :=
  (sigmaSet_subset_lambdaSet (ratPropVal Γ e) (ratNomVal Γ e) x).trans
    (lambdaSet_subset_realMCS_of_irrational hpq hΓ hpaste e he hx)

/-- Propositional valuation $V^\Gamma_+(p) = \{ x \in \mathbb{R} \mid p \in \Gamma_x \}$ of the
completed model $\mathfrak{M}^\Gamma_+$ (`main.tex:1256`). -/
def realPropVal (p : P) : Set ℝ :=
  { x : ℝ | BhFormula.var p ∈ realMCS hpq hΓ hpaste e he x }

theorem realPropVal_def (p : P) :
    realPropVal hpq hΓ hpaste e he p =
      { x : ℝ | BhFormula.var p ∈ realMCS hpq hΓ hpaste e he x } := by rfl

@[simp, grind =] theorem mem_realPropVal_iff {p : P} {x : ℝ} :
    x ∈ realPropVal hpq hΓ hpaste e he p ↔ BhFormula.var p ∈ realMCS hpq hΓ hpaste e he x := by rfl

theorem coe_rat_mem_realPropVal_iff (p : P) (a : ℚ) :
    (a : ℝ) ∈ realPropVal hpq hΓ hpaste e he p ↔ a ∈ ratPropVal Γ e p := by
  simp

/-- Nominal valuation $V^\Gamma_+(i) = (V^\Gamma(i) : \mathbb{R})$ of the completed model
$\mathfrak{M}^\Gamma_+$ (`main.tex:1258`). -/
def realNomVal (Γ : Set (BhFormula P Ω)) (e : CanonicalWorld Γ ≃ ℚ) (i : Ω) : ℝ :=
  (ratNomVal Γ e i : ℝ)

theorem realNomVal_def (i : Ω) : realNomVal Γ e i = (ratNomVal Γ e i : ℝ) := by rfl

/-- Nominal membership characterization in $\mathfrak{M}^\Gamma_+$ (`main.tex:1259-1261`):
nominal `i` belongs to `realMCS ... x` if and only if `x = realNomVal Γ e i`. -/
theorem nom_mem_realMCS_iff (i : Ω) (x : ℝ) :
    BhFormula.nom i ∈ realMCS hpq hΓ hpaste e he x ↔ x = realNomVal Γ e i := by
  by_cases hrat : ∃ a : ℚ, (a : ℝ) = x
  · obtain ⟨a, rfl⟩ := hrat
    rw [realMCS_coe_rat, ratMCS_def, ← canonicalNomVal_eq_iff_nom_mem hΓ (e.symm a) i,
      realNomVal_def, ratNomVal_def, Rat.cast_inj]
    exact ⟨fun h ↦ by simpa using congrArg e h, fun h ↦ by simpa using congrArg e.symm h⟩
  · have hx : Irrational x := fun ⟨a, ha⟩ ↦ hrat ⟨a, ha⟩
    have hne : x ≠ realNomVal Γ e i := hx.ne_rat (ratNomVal Γ e i)
    have hneg : (BhFormula.nom i).neg ∈ realMCS hpq hΓ hpaste e he x :=
      lambdaSet_subset_realMCS_of_irrational hpq hΓ hpaste e he hx
        (neg_nom_mem_lambdaSet (ratPropVal Γ e) (ratNomVal Γ e) hx i)
    have hnot : BhFormula.nom i ∉ realMCS hpq hΓ hpaste e he x :=
      ((isMaxConsistent_realMCS hpq hΓ hpaste e he x).neg_mem_iff (.nom i)).mp hneg
    exact ⟨fun h ↦ False.elim (hnot h), fun h ↦ False.elim (hne h)⟩

/-- Explicit rational-indexed nominal characterization (`main.tex:1260`). -/
theorem nom_mem_realMCS_iff_rat (i : Ω) (x : ℝ) :
    x = realNomVal Γ e i ↔
      (∃ a : ℚ, (a : ℝ) = x) ∧ BhFormula.nom i ∈ realMCS hpq hΓ hpaste e he x := by
  rw [nom_mem_realMCS_iff]
  exact ⟨fun h ↦ ⟨⟨ratNomVal Γ e i, h.symm⟩, h⟩, fun h ↦ h.2⟩

private lemma at_mem_ratMCS_iff {Ax : Set (BhFormula P Ω)} (hΓ' : IsMaxConsistent Ax Γ)
    (i : Ω) (φ : BhFormula P Ω) (b : ℚ) :
    BhFormula.at i φ ∈ ratMCS Γ e b ↔ BhFormula.at i φ ∈ Γ := by
  obtain ⟨j, hj⟩ := (e.symm b).2
  rw [ratMCS_def, hj]
  exact at_mem_yieldedSet_iff hΓ' i j φ

private lemma mem_lambdaSet_of_forall_rat {θ : BhFormula P Ω}
    (h : ∀ b : ℚ, θ.Satisfies (betweenOfLt : ℚ → ℚ → ℚ → Prop) (ratPropVal Γ e) (ratNomVal Γ e) b)
    (x : ℝ) :
    θ ∈ lambdaSet (ratPropVal Γ e) (ratNomVal Γ e) x := by
  rw [mem_lambdaSet_iff, isLocalAt_iff]
  obtain ⟨q₁, _, hq₁x⟩ := exists_rat_btwn (sub_one_lt x)
  obtain ⟨q₂, hxq₂, _⟩ := exists_rat_btwn (lt_add_one x)
  exact ⟨q₁, q₂, hq₁x, hxq₂, fun b _ _ ↦ h b⟩

private lemma at_mem_realMCS_iff (i : Ω) (φ : BhFormula P Ω) (x : ℝ) :
    BhFormula.at i φ ∈ realMCS hpq hΓ hpaste e he x ↔ BhFormula.at i φ ∈ Γ := by
  by_cases hrat : ∃ b : ℚ, (b : ℝ) = x
  · obtain ⟨b, rfl⟩ := hrat
    rw [realMCS_coe_rat]
    exact at_mem_ratMCS_iff e hΓ i φ b
  · have hx : Irrational x := fun ⟨b, hb⟩ ↦ hrat ⟨b, hb⟩
    refine ⟨fun hmem ↦ by_contra fun hnot ↦ ?_, fun hmem ↦ ?_⟩
    · have hneg_all : ∀ b : ℚ, ((BhFormula.at i φ).neg).Satisfies
          (betweenOfLt : ℚ → ℚ → ℚ → Prop) (ratPropVal Γ e) (ratNomVal Γ e) b := by
        intro b
        rw [ratMCS_truth_iff hΓ hpaste e he b, (isMaxConsistent_ratMCS hΓ e b).neg_mem_iff,
          at_mem_ratMCS_iff e hΓ i φ b]
        exact hnot
      have hneg_mem : (BhFormula.at i φ).neg ∈ realMCS hpq hΓ hpaste e he x :=
        lambdaSet_subset_realMCS_of_irrational hpq hΓ hpaste e he hx
          (mem_lambdaSet_of_forall_rat e hneg_all x)
      exact (((isMaxConsistent_realMCS hpq hΓ hpaste e he x).neg_mem_iff _).mp hneg_mem) hmem
    · have hall : ∀ b : ℚ, (BhFormula.at i φ).Satisfies
          (betweenOfLt : ℚ → ℚ → ℚ → Prop) (ratPropVal Γ e) (ratNomVal Γ e) b := by
        intro b
        rw [ratMCS_truth_iff hΓ hpaste e he b, at_mem_ratMCS_iff e hΓ i φ b]
        exact hmem
      exact lambdaSet_subset_realMCS_of_irrational hpq hΓ hpaste e he hx
        (mem_lambdaSet_of_forall_rat e hall x)

private lemma exists_rat_lt_mem_ratMCS_of_lt_mem_realMCS {y x : ℝ} {θ : BhFormula P Ω}
    (hyx : y < x) (hθ : θ ∈ realMCS hpq hΓ hpaste e he y) :
    ∃ a : ℚ, (a : ℝ) < x ∧ θ ∈ ratMCS Γ e a := by
  by_cases hrat : ∃ a : ℚ, (a : ℝ) = y
  · obtain ⟨a, rfl⟩ := hrat
    rw [realMCS_coe_rat] at hθ
    exact ⟨a, hyx, hθ⟩
  · by_contra! hno
    have hy : Irrational y := fun ⟨a, ha⟩ ↦ hrat ⟨a, ha⟩
    obtain ⟨q₁, _, hq₁y⟩ := exists_rat_btwn (sub_one_lt y)
    obtain ⟨q₂, hyq₂, hq₂x⟩ := exists_rat_btwn hyx
    have hloc : θ.neg ∈ lambdaSet (ratPropVal Γ e) (ratNomVal Γ e) y := by
      rw [mem_lambdaSet_iff, isLocalAt_iff]
      refine ⟨q₁, q₂, hq₁y, hyq₂, fun b _ hbq₂ ↦ ?_⟩
      rw [ratMCS_truth_iff hΓ hpaste e he b θ.neg,
        (isMaxConsistent_ratMCS hΓ e b).neg_mem_iff]
      exact hno b ((Rat.cast_lt.mpr hbq₂).trans hq₂x)
    have hneg : θ.neg ∈ realMCS hpq hΓ hpaste e he y :=
      lambdaSet_subset_realMCS_of_irrational hpq hΓ hpaste e he hy hloc
    exact (((isMaxConsistent_realMCS hpq hΓ hpaste e he y).neg_mem_iff θ).mp hneg) hθ

private lemma exists_rat_gt_mem_ratMCS_of_gt_mem_realMCS {x z : ℝ} {θ : BhFormula P Ω}
    (hxz : x < z) (hθ : θ ∈ realMCS hpq hΓ hpaste e he z) :
    ∃ b : ℚ, x < (b : ℝ) ∧ θ ∈ ratMCS Γ e b := by
  by_cases hrat : ∃ b : ℚ, (b : ℝ) = z
  · obtain ⟨b, rfl⟩ := hrat
    rw [realMCS_coe_rat] at hθ
    exact ⟨b, hxz, hθ⟩
  · by_contra! hno
    have hz : Irrational z := fun ⟨b, hb⟩ ↦ hrat ⟨b, hb⟩
    obtain ⟨q₁, hxq₁, hq₁z⟩ := exists_rat_btwn hxz
    obtain ⟨q₂, hzq₂, _⟩ := exists_rat_btwn (lt_add_one z)
    have hloc : θ.neg ∈ lambdaSet (ratPropVal Γ e) (ratNomVal Γ e) z := by
      rw [mem_lambdaSet_iff, isLocalAt_iff]
      refine ⟨q₁, q₂, hq₁z, hzq₂, fun b hq₁b _ ↦ ?_⟩
      rw [ratMCS_truth_iff hΓ hpaste e he b θ.neg,
        (isMaxConsistent_ratMCS hΓ e b).neg_mem_iff]
      exact hno b (hxq₁.trans (Rat.cast_lt.mpr hq₁b))
    have hneg : θ.neg ∈ realMCS hpq hΓ hpaste e he z :=
      lambdaSet_subset_realMCS_of_irrational hpq hΓ hpaste e he hz hloc
    exact (((isMaxConsistent_realMCS hpq hΓ hpaste e he z).neg_mem_iff θ).mp hneg) hθ

/-- **Lemma 7.21** (`lem:truth-lemma+`, `main.tex:1264-1293`): Truth Lemma for the Dedekind
completion $\mathfrak{M}^\Gamma_+$ over `(ℝ, betweenOfLt)`. -/
theorem realMCS_truth_iff (φ : BhFormula P Ω) (x : ℝ) :
    φ.Satisfies (betweenOfLt : ℝ → ℝ → ℝ → Prop)
      (realPropVal hpq hΓ hpaste e he) (realNomVal Γ e) x ↔
      φ ∈ realMCS hpq hΓ hpaste e he x := by
  induction φ generalizing x with
  | top =>
      simp only [BhFormula.satisfies_top, true_iff]
      exact (isMaxConsistent_realMCS hpq hΓ hpaste e he x).top_mem
  | var p => simp
  | nom i =>
      rw [BhFormula.satisfies_nom, nom_mem_realMCS_iff hpq hΓ hpaste e he i x]
  | neg ψ ih =>
      rw [BhFormula.satisfies_neg, ih x,
        (isMaxConsistent_realMCS hpq hΓ hpaste e he x).neg_mem_iff]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      rw [BhFormula.satisfies_and, ih₁ x, ih₂ x,
        (isMaxConsistent_realMCS hpq hΓ hpaste e he x).and_mem_iff]
  | «at» i ψ ih =>
      rw [BhFormula.satisfies_at, ih (realNomVal Γ e i), realNomVal_def, realMCS_coe_rat,
        ratMCS_ratNomVal, mem_yieldedSet_iff, at_mem_realMCS_iff hpq hΓ hpaste e he i ψ x]
  | bmod ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [BhFormula.satisfies_bmod, ih₁, ih₂]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, z, hψ₁, hψ₂, hbt⟩
        have hrat_wit : ∃ a b : ℚ, ψ₁ ∈ ratMCS Γ e a ∧ ψ₂ ∈ ratMCS Γ e b ∧
            betweenOfLt (a : ℝ) x (b : ℝ) := by
          rcases (betweenOfLt_iff y x z).mp hbt with ⟨hyx, hxz⟩ | ⟨hzx, hxy⟩
          · obtain ⟨a, hax, ha⟩ :=
              exists_rat_lt_mem_ratMCS_of_lt_mem_realMCS hpq hΓ hpaste e he hyx hψ₁
            obtain ⟨b, hxb, hb⟩ :=
              exists_rat_gt_mem_ratMCS_of_gt_mem_realMCS hpq hΓ hpaste e he hxz hψ₂
            exact ⟨a, b, ha, hb, (betweenOfLt_iff _ _ _).mpr (Or.inl ⟨hax, hxb⟩)⟩
          · obtain ⟨b, hbx, hb⟩ :=
              exists_rat_lt_mem_ratMCS_of_lt_mem_realMCS hpq hΓ hpaste e he hzx hψ₂
            obtain ⟨a, hxa, ha⟩ :=
              exists_rat_gt_mem_ratMCS_of_gt_mem_realMCS hpq hΓ hpaste e he hxy hψ₁
            exact ⟨a, b, ha, hb, (betweenOfLt_iff _ _ _).mpr (Or.inr ⟨hbx, hxa⟩)⟩
        obtain ⟨a, b, ha, hb, habx⟩ := hrat_wit
        by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
        · obtain ⟨q, rfl⟩ := hrat
          rw [realMCS_coe_rat]
          have habq : betweenOfLt a q b := betweenOfLt_coe_rat_iff.mp habx
          have hcan : canonicalBetweenness Γ (e.symm a) (e.symm q) (e.symm b) := by
            rw [he]; simpa using habq
          exact (canonicalBetweenness_iff.mp hcan) ψ₁ ψ₂ ha hb
        · have hx : Irrational x := fun ⟨q, hq⟩ ↦ hrat ⟨q, hq⟩
          have hsig : ψ₁.bmod ψ₂ ∈ sigmaSet (ratPropVal Γ e) (ratNomVal Γ e) x :=
            bmod_mem_sigmaSet_iff.mpr ⟨a, b,
              (ratMCS_truth_iff hΓ hpaste e he a ψ₁).mpr ha,
              (ratMCS_truth_iff hΓ hpaste e he b ψ₂).mpr hb, habx⟩
          exact sigmaSet_subset_realMCS_of_irrational hpq hΓ hpaste e he hx hsig
      · intro hmem
        by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
        · obtain ⟨q, rfl⟩ := hrat
          rw [realMCS_coe_rat] at hmem
          obtain ⟨a, b, habq, ha, hb⟩ := ratMCS_existence hΓ hpaste e he hmem
          refine ⟨(a : ℝ), (b : ℝ), ?_, ?_, betweenOfLt_coe_rat_iff.mpr habq⟩
          · rwa [realMCS_coe_rat]
          · rwa [realMCS_coe_rat]
        · have hx : Irrational x := fun ⟨q, hq⟩ ↦ hrat ⟨q, hq⟩
          have hsig : ψ₁.bmod ψ₂ ∈ sigmaSet (ratPropVal Γ e) (ratNomVal Γ e) x := by
            by_contra hnsig
            have hpi : (ψ₁.bmod ψ₂).neg ∈ piSet (ratPropVal Γ e) (ratNomVal Γ e) x :=
              neg_bmod_mem_piSet_iff.mpr hnsig
            have hneg : (ψ₁.bmod ψ₂).neg ∈ realMCS hpq hΓ hpaste e he x :=
              piSet_subset_realMCS_of_irrational hpq hΓ hpaste e he hx hpi
            exact (((isMaxConsistent_realMCS hpq hΓ hpaste e he x).neg_mem_iff _).mp hneg) hmem
          obtain ⟨a, b, ha, hb, habx⟩ := bmod_mem_sigmaSet_iff.mp hsig
          refine ⟨(a : ℝ), (b : ℝ), ?_, ?_, habx⟩
          · rw [realMCS_coe_rat]; exact (ratMCS_truth_iff hΓ hpaste e he a ψ₁).mp ha
          · rw [realMCS_coe_rat]; exact (ratMCS_truth_iff hΓ hpaste e he b ψ₂).mp hb

end FixedCompletedModel

end CompletedModelAndTruthLemma

/-! ### Completeness of `Bh+` (Theorem 7.22 & Corollary 7.23, `main.tex:1297-1309`) -/

section BhpCompletenessAndCorollaries

variable {P : Type u} {Ω : Type v}

private theorem isCDLBWE_of_equiv' {W₁ : Type w₁} {W₂ : Type w₂}
    {B₁ : W₁ → W₁ → W₁ → Prop} {B₂ : W₂ → W₂ → W₂ → Prop}
    (e : W₁ ≃ W₂) (hB : ∀ x y z : W₁, B₁ x y z ↔ B₂ (e x) (e y) (e z))
    (h : IsCDLBWE B₂) : IsCDLBWE B₁ := by
  simp only [isCDLBWE_iff, isDLBWE_iff, isLBWE_iff, isB1_iff, isB2_iff, isB3_iff, isB4_iff,
    isB5_iff, isB6_iff, isB7_iff, isB8_iff, isB9_iff, pairwiseDistinct_iff] at h ⊢
  rcases h with ⟨⟨⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩, hb8⟩, hb9⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y z hxyz
    obtain ⟨h1, h2, h3⟩ := hb1 _ _ _ ((hB x y z).mp hxyz)
    exact ⟨fun q ↦ h1 (congrArg e q), fun q ↦ h2 (congrArg e q), fun q ↦ h3 (congrArg e q)⟩
  · exact fun x y z hxyz ↦ (hB z y x).mpr (hb2 _ _ _ ((hB x y z).mp hxyz))
  · exact fun x y z h1 h2 ↦ hb3 _ _ _ ((hB x y z).mp h1) ((hB x z y).mp h2)
  · exact fun x y z u h1 h2 ↦ (hB x y u).mpr (hb4 _ _ _ _ ((hB x y z).mp h1) ((hB y z u).mp h2))
  · exact fun x y z u h1 h2 ↦ (hB x y u).mpr (hb5 _ _ _ _ ((hB x y z).mp h1) ((hB y u z).mp h2))
  · intro x y z ⟨h1, h2, h3⟩
    rcases hb6 (e x) (e y) (e z) ⟨e.injective.ne h1, e.injective.ne h2, e.injective.ne h3⟩ with
      hb | hb | hb
    · exact Or.inl ((hB x y z).mpr hb)
    · exact Or.inr (Or.inl ((hB x z y).mpr hb))
    · exact Or.inr (Or.inr ((hB y x z).mpr hb))
  · intro y
    obtain ⟨x', z', hxz'⟩ := hb7 (e y)
    exact ⟨e.symm x', e.symm z', (hB _ _ _).mpr (by simpa using hxz')⟩
  · intro x z hxz
    obtain ⟨y', hy'⟩ := hb8 (e x) (e z) (e.injective.ne hxz)
    exact ⟨e.symm y', (hB _ _ _).mpr (by simpa using hy')⟩
  · intro X Y ⟨w₀, hw₀⟩
    obtain ⟨u', hu'⟩ := hb9 (e '' X) (e '' Y) ⟨e w₀, by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hB w₀ x y).mp (hw₀ x hx y hy)⟩
    refine ⟨e.symm u', fun x hx y hy hxu hyu ↦ (hB x (e.symm u') y).mpr ?_⟩
    simpa using hu' (e x) ⟨x, hx, rfl⟩ (e y) ⟨y, hy, rfl⟩
      (fun q ↦ hxu (by simp [← q])) (fun q ↦ hyu (by simp [← q]))

/-- Strong satisfiability of `Bh+` over `(ℝ, betweenOfLt)` (`main.tex:1297-1302`): in a countable
language with infinitely many nominals and `p₀ ≠ q₀`, every `BhpAx p₀ q₀`-consistent set `Φ` is
simultaneously satisfiable at a rational point of `(ℝ, betweenOfLt)`. -/
theorem bhp_satisfiable_on_real_of_consistent [Countable P] [Countable Ω] [Infinite Ω]
    {p₀ q₀ : P} (hpq : p₀ ≠ q₀) {Φ : Set (BhFormula P Ω)}
    (hΦ : Consistent (BhpAx p₀ q₀) Φ) :
    ∃ (propVal : P → Set ℝ) (nomVal : Ω → ℝ) (x₀ : ℝ),
      ∀ φ ∈ Φ, φ.Satisfies (betweenOfLt : ℝ → ℝ → ℝ → Prop) propVal nomVal x₀ := by
  obtain ⟨Γ, hsub, hΓ, hnamed, hpaste⟩ := exists_named_pasted_mcs_bhpAx ℕ hΦ
  obtain ⟨u₀, hu₀⟩ := exists_canonicalWorld_eq_of_isNamedMCS hΓ hnamed
  have hDLBWE : IsDLBWE (canonicalBetweenness Γ) := canonicalBetweenness_isDLBWE hΓ hpaste
  obtain ⟨e, he⟩ := exists_equiv_rat_of_countable_isDLBWE hDLBWE
  refine ⟨realPropVal hpq hΓ hpaste e he, realNomVal Γ e ∘ Sum.inl, (e u₀ : ℝ), fun φ hφ ↦ ?_⟩
  rw [← BhFormula.satisfies_mapNom,
    realMCS_truth_iff hpq hΓ hpaste e he (φ.mapNom Sum.inl) (e u₀ : ℝ),
    realMCS_coe_rat, ratMCS_apply_equiv, hu₀]
  exact hsub ⟨φ, hφ, rfl⟩

/-- **Theorem 7.22** (`th:completeness-for-Bhp`, `main.tex:1297-1302`): Completeness Theorem for
`Bh+` with respect to `CDLBWE`. Every `Bh+`-consistent set of formulas in a countable language
with infinitely many nominals (`p₀ ≠ q₀`) has a model based on a frame in `CDLBWE`. -/
theorem bhp_completeness [Countable P] [Countable Ω] [Infinite Ω]
    {p₀ q₀ : P} (hpq : p₀ ≠ q₀) {Φ : Set (BhFormula P Ω)}
    (hΦ : Consistent (BhpAx p₀ q₀) Φ) :
    ∃ (W : Type) (_ : Nonempty W) (B : W → W → W → Prop)
      (propVal : P → Set W) (nomVal : Ω → W) (w₀ : W),
      IsCDLBWE B ∧ ∀ φ ∈ Φ, φ.Satisfies B propVal nomVal w₀ := by
  obtain ⟨pV, nV, x₀, hsat⟩ := bhp_satisfiable_on_real_of_consistent hpq hΦ
  exact ⟨ℝ, inferInstance, betweenOfLt, pV, nV, x₀, isSCDLBWE_real.toIsCDLBWE, hsat⟩

private theorem consistent_singleton_neg_of_not_bhpProvable {p₀ q₀ : P} {φ : BhFormula P Ω}
    (h : ¬ BhpProvable p₀ q₀ φ) : Consistent (BhpAx p₀ q₀) {φ.neg} := by
  have heq : ({φ.neg} : Set (BhFormula P Ω)) = insert φ.neg ∅ := by ext; simp
  rw [heq, consistent_insert_iff, setDerives_iff]
  rintro ⟨l, hl, hd⟩
  have hnil : l = [] := by
    cases l with
    | nil => rfl
    | cons ψ _ => exact False.elim (hl ψ List.mem_cons_self)
  subst hnil
  rw [bhpProvable_def] at h
  refine h (BhDerives.taut_mp hd ((BhFormula.isPropositionalTautology_iff _).mpr fun v ↦ ?_))
  simp only [BhFormula.conjList_nil, BhFormula.propEval_imp, BhFormula.propEval_top,
    BhFormula.propEval_neg]
  tauto

/-- **Corollary 7.23** (`main.tex:1304-1309`): in a countable language with infinitely many
nominals and `p₀ ≠ q₀`, a formula is provable in `Bh+` if and only if it is valid on the real
betweenness frame `(ℝ, betweenOfLt)`. -/
theorem bhpProvable_iff_validOnReal [Countable P] [Countable Ω] [Infinite Ω]
    {p₀ q₀ : P} (hpq : p₀ ≠ q₀) (φ : BhFormula P Ω) :
    BhpProvable p₀ q₀ φ ↔ φ.ValidOnFrame (betweenOfLt : ℝ → ℝ → ℝ → Prop) := by
  refine ⟨fun hd ↦ hd.validOnReal, fun hval ↦ ?_⟩
  by_contra hnot
  obtain ⟨pV, nV, x₀, hsat⟩ :=
    bhp_satisfiable_on_real_of_consistent hpq (consistent_singleton_neg_of_not_bhpProvable hnot)
  exact (BhFormula.satisfies_neg φ).mp (hsat φ.neg (Set.mem_singleton _))
    ((BhFormula.validOnFrame_iff _ _).mp hval pV nV x₀)

/-- Soundness and completeness of `Bh+` with respect to the class `CDLBWE` in any world universe
`w`. -/
theorem bhpProvable_iff_validOnCDLBWE [Countable P] [Countable Ω] [Infinite Ω]
    {p₀ q₀ : P} (hpq : p₀ ≠ q₀) (φ : BhFormula P Ω) :
    BhpProvable p₀ q₀ φ ↔ ∀ (W : Type w) [Nonempty W] (B : W → W → W → Prop),
      IsCDLBWE B → φ.ValidOnFrame B := by
  refine ⟨fun hd _ _ _ hB ↦ hd.validOnFrame_of_isCDLBWE hB, fun hval ↦ ?_⟩
  rw [bhpProvable_iff_validOnReal hpq]
  let B' : ULift.{w} ℝ → ULift.{w} ℝ → ULift.{w} ℝ → Prop :=
    fun x y z ↦ betweenOfLt x.down y.down z.down
  have hCD : IsCDLBWE B' :=
    isCDLBWE_of_equiv' Equiv.ulift (fun _ _ _ ↦ Iff.rfl) isSCDLBWE_real.toIsCDLBWE
  exact (BhFormula.validOnFrame_equiv_iff Equiv.ulift (fun _ _ _ ↦ Iff.rfl) φ).mp
    (hval (ULift.{w} ℝ) B' hCD)

/-- Corollary 7.23 stated directly for $\mathcal{H}_\beta(@)$ formulas in
`PolyFormula betaType P Ω`. -/
theorem polyFormula_validOnReal_iff_bhpProvable [Countable P] [Countable Ω] [Infinite Ω]
    {p₀ q₀ : P} (hpq : p₀ ≠ q₀) {φ : PolyFormula betaType P Ω} (hφ : φ.IsHybridAt) :
    ValidOnFrame (Frame.ofBetweenness (betweenOfLt : ℝ → ℝ → ℝ → Prop)) φ ↔
      BhpProvable p₀ q₀ (φ.toBh hφ) := by
  rw [← PolyFormula.validOnFrame_toBh_iff (betweenOfLt : ℝ → ℝ → ℝ → Prop) hφ,
    bhpProvable_iff_validOnReal hpq]

end BhpCompletenessAndCorollaries

/-! ### `L(CDLBWE) = L(ℝ)` and Non-definability of `SCDLBWE` (`main.tex:1313-1330`) -/

section LogicCoincidenceAndNonDefinability

private def elimExBhp {P : Type v} {Ω : Type v'} :
    PolyFormula betaType P Ω → PolyFormula betaType P Ω
  | .top => .top
  | .var p => .var p
  | .nom i => .nom i
  | .neg φ => .neg (elimExBhp φ)
  | .and φ ψ => .and (elimExBhp φ) (elimExBhp ψ)
  | .modal Δ args => .modal Δ (fun j ↦ elimExBhp (args j))
  | .at i φ => .at i (elimExBhp φ)
  | .ex φ => PolyFormula.or (PolyFormula.bmod (elimExBhp φ) .top) (elimExBhp φ)

private theorem elimExBhp_isHybridAt {P : Type v} {Ω : Type v'}
    (φ : PolyFormula betaType P Ω) : (elimExBhp φ).IsHybridAt := by
  induction φ <;> simp [elimExBhp, *]

private theorem satisfies_elimExBhp_iff_of_isLBWE {P : Type v} {Ω : Type v'}
    {W : Type w} [Nonempty W] {B : W → W → W → Prop} (h : IsLBWE B)
    (V : Valuation (Frame.ofBetweenness B) P Ω) (w : W) (φ : PolyFormula betaType P Ω) :
    PolyFormula.Satisfies ⟨Frame.ofBetweenness B, V⟩ w (elimExBhp φ) ↔
      PolyFormula.Satisfies ⟨Frame.ofBetweenness B, V⟩ w φ := by
  induction φ generalizing w with
  | top | var | nom => rfl
  | neg _ ih => simp [elimExBhp, ih w]
  | and _ _ ih₁ ih₂ => simp [elimExBhp, ih₁ w, ih₂ w]
  | modal _ _ ih =>
      simp only [elimExBhp, PolyFormula.satisfies_modal]
      exact ⟨fun ⟨xs, hr, hxs⟩ ↦ ⟨xs, hr, fun j ↦ (ih j (xs j)).mp (hxs j)⟩,
        fun ⟨xs, hr, hxs⟩ ↦ ⟨xs, hr, fun j ↦ (ih j (xs j)).mpr (hxs j)⟩⟩
  | «at» i _ ih => simp [elimExBhp, ih (V.nomVal i)]
  | ex ψ ih =>
      simp only [elimExBhp, PolyFormula.satisfies_or, PolyFormula.satisfies_bmod_ofBetweenness,
        PolyFormula.satisfies_top, and_true, PolyFormula.satisfies_ex, ih]
      refine ⟨?_, ?_⟩
      · rintro (⟨x, _, _, hx⟩ | hw)
        · exact ⟨x, hx⟩
        · exact ⟨w, hw⟩
      · rintro ⟨u, hu⟩
        by_cases hwu : w = u
        · subst hwu; exact Or.inr hu
        · obtain ⟨y, hwy⟩ := (h.exists_to_one_side hwu).1
          exact Or.inl ⟨u, y, hwy, hu⟩

private theorem validOnFrame_elimExBhp_iff_of_isLBWE {P : Type v} {Ω : Type v'}
    {W : Type w} [Nonempty W] {B : W → W → W → Prop} (h : IsLBWE B)
    (φ : PolyFormula betaType P Ω) :
    ValidOnFrame (Frame.ofBetweenness B) (elimExBhp φ) ↔
      ValidOnFrame (Frame.ofBetweenness B) φ := by
  simp only [validOnFrame_iff, satisfies_elimExBhp_iff_of_isLBWE h]

private theorem exists_injOn_nat_of_finite {β : Type*} {s : Set β} (hs : s.Finite) :
    ∃ f : β → ℕ, Set.InjOn f s := by
  classical
  have _ : Countable s := hs.countable.to_subtype
  obtain ⟨g, hg⟩ := exists_injective_nat s
  refine ⟨fun x ↦ if hx : x ∈ s then g ⟨x, hx⟩ else 0, fun x hx y hy hxy ↦ ?_⟩
  simp only [hx, hy, ↓reduceDIte] at hxy
  exact congrArg Subtype.val (hg hxy)

/-- Coincidence of `L(CDLBWE)` and `L(ℝ)` for the FULL hybrid language
$\mathcal{H}_\beta(@, \mathsf{E})$ (`main.tex:1326-1327`), with zero cardinality hypotheses on
`P` or `Ω` and in any world universe `w`. -/
theorem validOnFrame_cdlbwe_iff_validOnReal {P : Type v} {Ω : Type v'}
    (φ : PolyFormula betaType P Ω) :
    (∀ (W : Type w) [Nonempty W] (B : W → W → W → Prop),
      IsCDLBWE B → ValidOnFrame (Frame.ofBetweenness B) φ) ↔
      ValidOnFrame (Frame.ofBetweenness (betweenOfLt : ℝ → ℝ → ℝ → Prop)) φ := by
  have hR_lbwe : IsLBWE (betweenOfLt : ℝ → ℝ → ℝ → Prop) :=
    isSCDLBWE_real.toIsCDLBWE.toIsDLBWE.toIsLBWE
  refine ⟨fun hall ↦ ?_, fun hR W _ B hB ↦ ?_⟩
  · let B' : ULift.{w} ℝ → ULift.{w} ℝ → ULift.{w} ℝ → Prop :=
      fun x y z ↦ betweenOfLt x.down y.down z.down
    have hCD : IsCDLBWE B' :=
      isCDLBWE_of_equiv' Equiv.ulift (fun _ _ _ ↦ Iff.rfl) isSCDLBWE_real.toIsCDLBWE
    have hB'_val : ValidOnFrame (Frame.ofBetweenness B') (elimExBhp φ) :=
      (validOnFrame_elimExBhp_iff_of_isLBWE hCD.toIsDLBWE.toIsLBWE φ).mpr
        (hall (ULift.{w} ℝ) B' hCD)
    have hBh' := (PolyFormula.validOnFrame_toBh_iff B' (elimExBhp_isHybridAt φ)).mpr hB'_val
    have hBhR :=
      (BhFormula.validOnFrame_equiv_iff Equiv.ulift (fun _ _ _ ↦ Iff.rfl) _).mp hBh'
    have hR_elim := (PolyFormula.validOnFrame_toBh_iff (betweenOfLt : ℝ → ℝ → ℝ → Prop)
      (elimExBhp_isHybridAt φ)).mp hBhR
    exact (validOnFrame_elimExBhp_iff_of_isLBWE hR_lbwe φ).mp hR_elim
  · have hR_elim : ValidOnFrame (Frame.ofBetweenness (betweenOfLt : ℝ → ℝ → ℝ → Prop))
        (elimExBhp φ) := (validOnFrame_elimExBhp_iff_of_isLBWE hR_lbwe φ).mpr hR
    obtain ⟨fP, hP⟩ := exists_injOn_nat_of_finite (elimExBhp φ).finite_vars
    obtain ⟨fΩ, hΩ⟩ := exists_injOn_nat_of_finite (elimExBhp φ).finite_noms
    let ψ : PolyFormula betaType ℕ ℕ := (elimExBhp φ).mapSymbols fP fΩ
    have hψ_hyb : ψ.IsHybridAt :=
      (PolyFormula.isHybridAt_mapSymbols fP fΩ).mpr (elimExBhp_isHybridAt φ)
    have hψ_R : ValidOnFrame (Frame.ofBetweenness (betweenOfLt : ℝ → ℝ → ℝ → Prop)) ψ :=
      (validOnFrame_mapSymbols_of_injOn hP hΩ).mpr hR_elim
    have hprov : BhpProvable 0 1 (ψ.toBh hψ_hyb) :=
      (polyFormula_validOnReal_iff_bhpProvable (by decide : (0 : ℕ) ≠ 1) hψ_hyb).mp hψ_R
    have hψ_B : ValidOnFrame (Frame.ofBetweenness B) ψ :=
      (PolyFormula.validOnFrame_toBh_iff B hψ_hyb).mp (hprov.validOnFrame_of_isCDLBWE hB)
    have hB_elim : ValidOnFrame (Frame.ofBetweenness B) (elimExBhp φ) :=
      (validOnFrame_mapSymbols_of_injOn hP hΩ).mp hψ_B
    exact (validOnFrame_elimExBhp_iff_of_isLBWE hB.toIsDLBWE.toIsLBWE φ).mp hB_elim

/-- Specialization of `L(CDLBWE) = L(ℝ)` directly on `BhFormula` ($\mathcal{H}_\beta(@)$)
(`main.tex:1327`). -/
theorem bhFormula_validOnCDLBWE_iff_validOnReal {P : Type v} {Ω : Type v'}
    (φ : BhFormula P Ω) :
    (∀ (W : Type w) [Nonempty W] (B : W → W → W → Prop),
      IsCDLBWE B → φ.ValidOnFrame B) ↔
      φ.ValidOnFrame (betweenOfLt : ℝ → ℝ → ℝ → Prop) :=
  (forall_congr' fun W ↦ forall_congr' fun hW ↦ forall_congr' fun B ↦
    imp_congr_right fun _ ↦ (@BhFormula.validOnFrame_toPoly_iff _ _ W hW B φ).symm).trans
    ((validOnFrame_cdlbwe_iff_validOnReal.{v, v', w} φ.toPoly).trans
      (BhFormula.validOnFrame_toPoly_iff (betweenOfLt : ℝ → ℝ → ℝ → Prop) φ))

/-- Inclusion $L(\mathfrak{R}) \subseteq L((\mathfrak{R} \times \mathfrak{I})^\ast)$ in the full
hybrid language $\mathcal{H}_\beta(@, \mathsf{E})$ (`main.tex:1329`). -/
theorem validOnReal_imp_validOnLexRealUnit {P : Type v} {Ω : Type v'}
    {φ : PolyFormula betaType P Ω}
    (hR : ValidOnFrame (Frame.ofBetweenness (betweenOfLt : ℝ → ℝ → ℝ → Prop)) φ) :
    ValidOnFrame (Frame.ofBetweenness
      (betweenOfLt : LexRealUnit → LexRealUnit → LexRealUnit → Prop)) φ :=
  (validOnFrame_cdlbwe_iff_validOnReal.{v, v', 0} φ).mpr hR
    LexRealUnit betweenOfLt isCDLBWE_lexRealUnit

private theorem isSeparableBetweenness_equiv_iff {W₁ : Type w₁} {W₂ : Type w₂}
    {B₁ : W₁ → W₁ → W₁ → Prop} {B₂ : W₂ → W₂ → W₂ → Prop}
    (e : W₁ ≃ W₂) (hB : ∀ x y z : W₁, B₁ x y z ↔ B₂ (e x) (e y) (e z)) :
    IsSeparableBetweenness B₁ ↔ IsSeparableBetweenness B₂ := by
  simp only [isSeparableBetweenness_iff]
  refine ⟨fun ⟨D, hDc, hDd⟩ ↦ ⟨e '' D, hDc.image e, fun x z hxz ↦ ?_⟩,
    fun ⟨D, hDc, hDd⟩ ↦ ⟨e.symm '' D, hDc.image e.symm, fun x z hxz ↦ ?_⟩⟩
  · obtain ⟨y, hyD, hy⟩ := hDd (e.symm.injective.ne hxz)
    exact ⟨e y, ⟨y, hyD, rfl⟩, by simpa using (hB (e.symm x) y (e.symm z)).mp hy⟩
  · obtain ⟨y, hyD, hy⟩ := hDd (e.injective.ne hxz)
    exact ⟨e.symm y, ⟨y, hyD, rfl⟩, (hB x (e.symm y) z).mpr (by simpa using hy)⟩

/-- Separability (`SCDLBWE`) is not even relatively definable within `CDLBWE` by any set of
formulas of the full hybrid language $\mathcal{H}_\beta(@, \mathsf{E})$ (`main.tex:1323-1330`),
for arbitrary `P`, `Ω`, and world universe `w`. -/
theorem not_relatively_definable_scdlbwe_in_cdlbwe (P : Type v) (Ω : Type v') :
    ¬ ∃ Φ : Set (PolyFormula betaType P Ω),
      ∀ (W : Type w) [Nonempty W] (B : W → W → W → Prop),
        IsCDLBWE B → (IsSCDLBWE B ↔ ValidOnFrameSet (Frame.ofBetweenness B) Φ) := by
  rintro ⟨Φ, hΦ⟩
  let BR : ULift.{w} ℝ → ULift.{w} ℝ → ULift.{w} ℝ → Prop :=
    fun x y z ↦ betweenOfLt x.down y.down z.down
  let BL : ULift.{w} LexRealUnit → ULift.{w} LexRealUnit → ULift.{w} LexRealUnit → Prop :=
    fun x y z ↦ betweenOfLt x.down y.down z.down
  have hCD_R : IsCDLBWE BR :=
    isCDLBWE_of_equiv' Equiv.ulift (fun _ _ _ ↦ Iff.rfl) isSCDLBWE_real.toIsCDLBWE
  have hS_R : IsSCDLBWE BR :=
    ⟨hCD_R, (isSeparableBetweenness_equiv_iff Equiv.ulift (fun _ _ _ ↦ Iff.rfl)).mpr
      isSCDLBWE_real.separable⟩
  have hCD_L : IsCDLBWE BL :=
    isCDLBWE_of_equiv' Equiv.ulift (fun _ _ _ ↦ Iff.rfl) isCDLBWE_lexRealUnit
  have hnS_L : ¬ IsSCDLBWE BL := fun hS ↦
    not_isSCDLBWE_lexRealUnit ⟨isCDLBWE_lexRealUnit,
      (isSeparableBetweenness_equiv_iff Equiv.ulift (fun _ _ _ ↦ Iff.rfl)).mp hS.separable⟩
  have hval_BR : ValidOnFrameSet (Frame.ofBetweenness BR) Φ := (hΦ (ULift.{w} ℝ) BR hCD_R).mp hS_R
  have hval_BL : ValidOnFrameSet (Frame.ofBetweenness BL) Φ := by
    rw [validOnFrameSet_iff] at hval_BR ⊢
    intro φ hφ
    have hR : ValidOnFrame (Frame.ofBetweenness (betweenOfLt : ℝ → ℝ → ℝ → Prop)) φ := by
      have hBR_elim : ValidOnFrame (Frame.ofBetweenness BR) (elimExBhp φ) :=
        (validOnFrame_elimExBhp_iff_of_isLBWE hCD_R.toIsDLBWE.toIsLBWE φ).mpr (hval_BR φ hφ)
      have hBh := (BhFormula.validOnFrame_equiv_iff Equiv.ulift (fun _ _ _ ↦ Iff.rfl) _).mp
        ((PolyFormula.validOnFrame_toBh_iff BR (elimExBhp_isHybridAt φ)).mpr hBR_elim)
      exact (validOnFrame_elimExBhp_iff_of_isLBWE
        isSCDLBWE_real.toIsCDLBWE.toIsDLBWE.toIsLBWE φ).mp
        ((PolyFormula.validOnFrame_toBh_iff (betweenOfLt : ℝ → ℝ → ℝ → Prop)
          (elimExBhp_isHybridAt φ)).mp hBh)
    exact (validOnFrame_cdlbwe_iff_validOnReal.{v, v', w} φ).mpr hR
      (ULift.{w} LexRealUnit) BL hCD_L
  exact hnS_L ((hΦ (ULift.{w} LexRealUnit) BL hCD_L).mpr hval_BL)

/-- The class `SCDLBWE` is not definable by any set of formulas in the full hybrid language
$\mathcal{H}_\beta(@, \mathsf{E})$ (`main.tex:1323-1330`), for arbitrary `P`, `Ω`, and world
universe `w`. -/
theorem not_definable_scdlbwe (P : Type v) (Ω : Type v') :
    ¬ ∃ Φ : Set (PolyFormula betaType P Ω),
      ∀ (W : Type w) [Nonempty W] (B : W → W → W → Prop),
        IsSCDLBWE B ↔ ValidOnFrameSet (Frame.ofBetweenness B) Φ := by
  rintro ⟨Φ, hΦ⟩
  exact not_relatively_definable_scdlbwe_in_cdlbwe.{v, v', w} P Ω ⟨Φ, fun W _ B _ ↦ hΦ W B⟩

end LogicCoincidenceAndNonDefinability

/-! ### Section 7.4 Counterexamples (`sigmaSetLiteral` at `√2` & `betweenOfLtTypo`) -/

section Section74ErrataCounterexamples

/-- Literal negated-betweenness set `Π_x` formed from the ordered set `sigmaSetLiteral`
(`main.tex:1152-1153`). -/
def piSetLiteral {P : Type u} {Ω : Type v} (propVal : P → Set ℚ) (nomVal : Ω → ℚ)
    (x : ℝ) : Set (BhFormula P Ω) :=
  { θ : BhFormula P Ω | ∃ φ ψ : BhFormula P Ω,
      θ = (φ.bmod ψ).neg ∧ φ.bmod ψ ∉ sigmaSetLiteral propVal nomVal x }

theorem piSetLiteral_def {P : Type u} {Ω : Type v} (propVal : P → Set ℚ) (nomVal : Ω → ℚ)
    (x : ℝ) :
    piSetLiteral propVal nomVal x =
      { θ : BhFormula P Ω | ∃ φ ψ : BhFormula P Ω,
          θ = (φ.bmod ψ).neg ∧ φ.bmod ψ ∉ sigmaSetLiteral propVal nomVal x } := by rfl

@[simp, grind =] theorem mem_piSetLiteral_iff {P : Type u} {Ω : Type v}
    {propVal : P → Set ℚ} {nomVal : Ω → ℚ} {x : ℝ} {θ : BhFormula P Ω} :
    θ ∈ piSetLiteral propVal nomVal x ↔
      ∃ φ ψ : BhFormula P Ω,
        θ = (φ.bmod ψ).neg ∧ φ.bmod ψ ∉ sigmaSetLiteral propVal nomVal x := by rfl

@[simp high, grind =] theorem neg_bmod_mem_piSetLiteral_iff {P : Type u} {Ω : Type v}
    {propVal : P → Set ℚ} {nomVal : Ω → ℚ} {x : ℝ} {φ ψ : BhFormula P Ω} :
    (φ.bmod ψ).neg ∈ piSetLiteral propVal nomVal x ↔
      φ.bmod ψ ∉ sigmaSetLiteral propVal nomVal x := by
  rw [mem_piSetLiteral_iff]
  refine ⟨?_, fun h ↦ ⟨φ, ψ, rfl, h⟩⟩
  rintro ⟨φ', ψ', heq, h⟩
  have hbmod : φ.bmod ψ = φ'.bmod ψ' := BhFormula.neg.injEq _ _ ▸ heq
  exact hbmod ▸ h

/-- Empty propositional valuation on `ℚ` for the Section 7.4 ordered-`Σ_x` counterexample. -/
def errataPropVal : Bool → Set ℚ := fun _ ↦ ∅

theorem errataPropVal_def : errataPropVal = fun _ ↦ (∅ : Set ℚ) := by rfl

/-- Two-point nominal valuation on `ℚ` mapping `false ↦ 1` and `true ↦ 2`. -/
def errataNomVal : Bool → ℚ := fun b ↦ if b then 2 else 1

theorem errataNomVal_def : errataNomVal = fun b ↦ if b then (2 : ℚ) else 1 := by rfl

private def errataRealPropVal : Bool → Set ℝ := fun _ ↦ ∅

private def errataRealNomVal : Bool → ℝ := fun b ↦ (errataNomVal b : ℝ)

private noncomputable def errataCell (r : ℝ) : Fin 5 := by
  classical
  exact if r < 1 then 0
    else if r = 1 then 1
    else if r < 2 then 2
    else if r = 2 then 3
    else 4

private lemma errataCell_eq_zero_iff {r : ℝ} : errataCell r = 0 ↔ r < 1 := by
  classical
  unfold errataCell
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (h1 hr)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (h1 hr)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (h1 hr)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (h1 hr)⟩

private lemma errataCell_eq_one_iff {r : ℝ} : errataCell r = 1 ↔ r = 1 := by
  classical
  unfold errataCell
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (h1.ne hr)⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (h2 hr)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (h2 hr)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (h2 hr)⟩

private lemma errataCell_eq_two_iff {r : ℝ} : errataCell r = 2 ↔ 1 < r ∧ r < 2 := by
  classical
  unfold errataCell
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hr, _⟩ ↦ False.elim (lt_asymm h1 hr)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hr, _⟩ ↦ False.elim (hr.ne' h2)⟩
  · exact ⟨fun _ ↦ ⟨lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2), h3⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, hr⟩ ↦ False.elim (h3 hr)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, hr⟩ ↦ False.elim (h3 hr)⟩

private lemma errataCell_eq_three_iff {r : ℝ} : errataCell r = 3 ↔ r = 2 := by
  classical
  unfold errataCell
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (by linarith)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (by linarith)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (h3.ne hr)⟩
  · exact ⟨fun _ ↦ h4, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (h4 hr)⟩

private lemma errataCell_eq_four_iff {r : ℝ} : errataCell r = 4 ↔ 2 < r := by
  classical
  unfold errataCell
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (by linarith)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (by linarith)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (lt_asymm h3 hr)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun hr ↦ False.elim (hr.ne' h4)⟩
  · exact ⟨fun _ ↦ lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm h4), fun _ ↦ rfl⟩

private lemma errataCell_lt_one_iff {r₁ r₂ : ℝ} (h : errataCell r₁ = errataCell r₂) :
    r₁ < 1 ↔ r₂ < 1 := by
  rw [← errataCell_eq_zero_iff, ← errataCell_eq_zero_iff, h]

private lemma errataCell_gt_one_iff {r₁ r₂ : ℝ} (h : errataCell r₁ = errataCell r₂) :
    1 < r₁ ↔ 1 < r₂ := by
  have h0 := errataCell_lt_one_iff h
  have h1 : r₁ = 1 ↔ r₂ = 1 := by rw [← errataCell_eq_one_iff, ← errataCell_eq_one_iff, h]
  exact ⟨fun hr ↦ lt_of_le_of_ne (le_of_not_gt (mt h0.mpr (not_lt_of_gt hr)))
      (Ne.symm (mt h1.mpr hr.ne')),
    fun hr ↦ lt_of_le_of_ne (le_of_not_gt (mt h0.mp (not_lt_of_gt hr)))
      (Ne.symm (mt h1.mp hr.ne'))⟩

private lemma errataCell_lt_two_iff {r₁ r₂ : ℝ} (h : errataCell r₁ = errataCell r₂) :
    r₁ < 2 ↔ r₂ < 2 := by
  have h4 : 2 < r₁ ↔ 2 < r₂ := by rw [← errataCell_eq_four_iff, ← errataCell_eq_four_iff, h]
  have h3 : r₁ = 2 ↔ r₂ = 2 := by rw [← errataCell_eq_three_iff, ← errataCell_eq_three_iff, h]
  exact ⟨fun hr ↦ lt_of_le_of_ne (le_of_not_gt (mt h4.mpr (not_lt_of_gt hr)))
      (mt h3.mpr hr.ne),
    fun hr ↦ lt_of_le_of_ne (le_of_not_gt (mt h4.mp (not_lt_of_gt hr)))
      (mt h3.mp hr.ne)⟩

private lemma errataCell_gt_two_iff {r₁ r₂ : ℝ} (h : errataCell r₁ = errataCell r₂) :
    2 < r₁ ↔ 2 < r₂ := by
  rw [← errataCell_eq_four_iff, ← errataCell_eq_four_iff, h]

private lemma exists_rat_lt_same_cell {x y y' : ℝ} (hxy : x < y)
    (hy : errataCell y' = errataCell y) :
    ∃ a : ℚ, errataCell (a : ℝ) = errataCell x ∧ (a : ℝ) < y' := by
  rcases hxc : errataCell x with ⟨_ | _ | _ | _ | _ | _, hfin⟩
  · by_cases hy1 : y < 1
    · have hy'1 : y' < 1 := (errataCell_lt_one_iff hy).mpr hy1
      obtain ⟨a, _, hay'⟩ := exists_rat_btwn (sub_one_lt y')
      exact ⟨a, errataCell_eq_zero_iff.mpr (hay'.trans hy'1), hay'⟩
    · have hy'1 : 1 ≤ y' := le_of_not_gt (mt (errataCell_lt_one_iff hy).mp hy1)
      exact ⟨0, errataCell_eq_zero_iff.mpr (by norm_num), by push_cast; linarith⟩
  · have hx1 : x = 1 := errataCell_eq_one_iff.mp hxc
    have hy'1 : 1 < y' := (errataCell_gt_one_iff hy).mpr (hx1 ▸ hxy)
    exact ⟨1, errataCell_eq_one_iff.mpr (by norm_num), by simpa using hy'1⟩
  · obtain ⟨hx1, _⟩ := errataCell_eq_two_iff.mp hxc
    have hy'1 : 1 < y' := (errataCell_gt_one_iff hy).mpr (hx1.trans hxy)
    by_cases hy2 : y < 2
    · have hy'2 : y' < 2 := (errataCell_lt_two_iff hy).mpr hy2
      obtain ⟨a, h1a, hay'⟩ := exists_rat_btwn hy'1
      exact ⟨a, errataCell_eq_two_iff.mpr ⟨h1a, hay'.trans hy'2⟩, hay'⟩
    · have hy'2 : 2 ≤ y' := le_of_not_gt (mt (errataCell_lt_two_iff hy).mp hy2)
      refine ⟨3 / 2, errataCell_eq_two_iff.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
      push_cast; linarith
  · have hx2 : x = 2 := errataCell_eq_three_iff.mp hxc
    have hy'2 : 2 < y' := (errataCell_gt_two_iff hy).mpr (hx2 ▸ hxy)
    exact ⟨2, errataCell_eq_three_iff.mpr (by norm_num), by simpa using hy'2⟩
  · have hx2 : 2 < x := errataCell_eq_four_iff.mp hxc
    have hy'2 : 2 < y' := (errataCell_gt_two_iff hy).mpr (hx2.trans hxy)
    obtain ⟨a, h2a, hay'⟩ := exists_rat_btwn hy'2
    exact ⟨a, errataCell_eq_four_iff.mpr h2a, hay'⟩
  · omega

private lemma exists_rat_gt_same_cell {y z y' : ℝ} (hyz : y < z)
    (hy : errataCell y' = errataCell y) :
    ∃ b : ℚ, errataCell (b : ℝ) = errataCell z ∧ y' < (b : ℝ) := by
  rcases hzc : errataCell z with ⟨_ | _ | _ | _ | _ | _, hfin⟩
  · have hz1 : z < 1 := errataCell_eq_zero_iff.mp hzc
    have hy'1 : y' < 1 := (errataCell_lt_one_iff hy).mpr (hyz.trans hz1)
    obtain ⟨b, hy'b, hb1⟩ := exists_rat_btwn hy'1
    exact ⟨b, errataCell_eq_zero_iff.mpr hb1, hy'b⟩
  · have hz1 : z = 1 := errataCell_eq_one_iff.mp hzc
    have hy'1 : y' < 1 := (errataCell_lt_one_iff hy).mpr (hz1 ▸ hyz)
    exact ⟨1, errataCell_eq_one_iff.mpr (by norm_num), by simpa using hy'1⟩
  · obtain ⟨_, hz2⟩ := errataCell_eq_two_iff.mp hzc
    have hy'2 : y' < 2 := (errataCell_lt_two_iff hy).mpr (hyz.trans hz2)
    by_cases hy1 : 1 < y
    · have hy'1 : 1 < y' := (errataCell_gt_one_iff hy).mpr hy1
      obtain ⟨b, hy'b, hb2⟩ := exists_rat_btwn hy'2
      exact ⟨b, errataCell_eq_two_iff.mpr ⟨hy'1.trans hy'b, hb2⟩, hy'b⟩
    · have hy'1 : y' ≤ 1 := le_of_not_gt (mt (errataCell_gt_one_iff hy).mp hy1)
      refine ⟨3 / 2, errataCell_eq_two_iff.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
      push_cast; linarith
  · have hz2 : z = 2 := errataCell_eq_three_iff.mp hzc
    have hy'2 : y' < 2 := (errataCell_lt_two_iff hy).mpr (hz2 ▸ hyz)
    exact ⟨2, errataCell_eq_three_iff.mpr (by norm_num), by simpa using hy'2⟩
  · by_cases hy2 : 2 < y
    · have hy'2 : 2 < y' := (errataCell_gt_two_iff hy).mpr hy2
      obtain ⟨b, hy'b, _⟩ := exists_rat_btwn (lt_add_one y')
      exact ⟨b, errataCell_eq_four_iff.mpr (hy'2.trans hy'b), hy'b⟩
    · have hy'2 : y' ≤ 2 := le_of_not_gt (mt (errataCell_gt_two_iff hy).mp hy2)
      refine ⟨3, errataCell_eq_four_iff.mpr (by norm_num), ?_⟩
      push_cast; linarith
  · omega

private theorem errata_cell_and_rat_transfer (φ : BhFormula Bool Bool) :
    (∀ r₁ r₂ : ℝ, errataCell r₁ = errataCell r₂ →
      (φ.Satisfies betweenOfLt errataRealPropVal errataRealNomVal r₁ ↔
        φ.Satisfies betweenOfLt errataRealPropVal errataRealNomVal r₂)) ∧
    (∀ q : ℚ, φ.Satisfies betweenOfLt errataPropVal errataNomVal q ↔
      φ.Satisfies betweenOfLt errataRealPropVal errataRealNomVal (q : ℝ)) := by
  induction φ with
  | top => simp
  | var p => simp [errataPropVal, errataRealPropVal]
  | nom b =>
      refine ⟨fun r₁ r₂ hc ↦ ?_, fun q ↦ ?_⟩
      · cases b
        · simp only [BhFormula.satisfies_nom, errataRealNomVal, errataNomVal]
          push_cast
          rw [← errataCell_eq_one_iff, ← errataCell_eq_one_iff, hc]
        · simp only [BhFormula.satisfies_nom, errataRealNomVal, errataNomVal]
          push_cast
          rw [← errataCell_eq_three_iff, ← errataCell_eq_three_iff, hc]
      · simp [errataRealNomVal, Rat.cast_inj]
  | neg ψ ih =>
      refine ⟨fun r₁ r₂ hc ↦ ?_, fun q ↦ ?_⟩
      · simp only [BhFormula.satisfies_neg]; exact not_congr (ih.1 r₁ r₂ hc)
      · simp only [BhFormula.satisfies_neg]; exact not_congr (ih.2 q)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      refine ⟨fun r₁ r₂ hc ↦ ?_, fun q ↦ ?_⟩
      · simp only [BhFormula.satisfies_and]; exact and_congr (ih₁.1 r₁ r₂ hc) (ih₂.1 r₁ r₂ hc)
      · simp only [BhFormula.satisfies_and]; exact and_congr (ih₁.2 q) (ih₂.2 q)
  | «at» b ψ ih =>
      refine ⟨fun _ _ _ ↦ ?_, fun _ ↦ ?_⟩
      · simp only [BhFormula.satisfies_at]
      · simp only [BhFormula.satisfies_at, errataRealNomVal]; exact ih.2 (errataNomVal b)
  | bmod ψ₁ ψ₂ ih₁ ih₂ =>
      have hstep : ∀ {y y' : ℝ}, errataCell y' = errataCell y →
          (ψ₁.bmod ψ₂).Satisfies betweenOfLt errataRealPropVal errataRealNomVal y →
          ∃ a b : ℚ, betweenOfLt (a : ℝ) y' (b : ℝ) ∧
            ψ₁.Satisfies betweenOfLt errataRealPropVal errataRealNomVal (a : ℝ) ∧
            ψ₂.Satisfies betweenOfLt errataRealPropVal errataRealNomVal (b : ℝ) := by
        intro y y' hy hsat
        obtain ⟨x, z, hx, hz, hbt⟩ := (BhFormula.satisfies_bmod ψ₁ ψ₂).mp hsat
        rcases (betweenOfLt_iff x y z).mp hbt with ⟨hxy, hyz⟩ | ⟨hzy, hyx⟩
        · obtain ⟨a, hca, hay'⟩ := exists_rat_lt_same_cell hxy hy
          obtain ⟨b, hcb, hy'b⟩ := exists_rat_gt_same_cell hyz hy
          exact ⟨a, b, (betweenOfLt_iff _ _ _).mpr (Or.inl ⟨hay', hy'b⟩),
            (ih₁.1 (a : ℝ) x hca).mpr hx, (ih₂.1 (b : ℝ) z hcb).mpr hz⟩
        · obtain ⟨b, hcb, hby'⟩ := exists_rat_lt_same_cell hzy hy
          obtain ⟨a, hca, hy'a⟩ := exists_rat_gt_same_cell hyx hy
          exact ⟨a, b, (betweenOfLt_iff _ _ _).mpr (Or.inr ⟨hby', hy'a⟩),
            (ih₁.1 (a : ℝ) x hca).mpr hx, (ih₂.1 (b : ℝ) z hcb).mpr hz⟩
      refine ⟨fun r₁ r₂ hc ↦ ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩, fun q ↦ ⟨fun hq ↦ ?_, fun hr ↦ ?_⟩⟩
      · obtain ⟨a, b, hab, ha, hb⟩ := hstep hc.symm h₁
        exact (BhFormula.satisfies_bmod ψ₁ ψ₂).mpr ⟨(a : ℝ), (b : ℝ), ha, hb, hab⟩
      · obtain ⟨a, b, hab, ha, hb⟩ := hstep hc h₂
        exact (BhFormula.satisfies_bmod ψ₁ ψ₂).mpr ⟨(a : ℝ), (b : ℝ), ha, hb, hab⟩
      · obtain ⟨a, b, ha, hb, hab⟩ := (BhFormula.satisfies_bmod ψ₁ ψ₂).mp hq
        exact (BhFormula.satisfies_bmod ψ₁ ψ₂).mpr
          ⟨(a : ℝ), (b : ℝ), (ih₁.2 a).mp ha, (ih₂.2 b).mp hb, betweenOfLt_coe_rat_iff.mpr hab⟩
      · obtain ⟨a, b, hab, ha, hb⟩ := hstep (y' := (q : ℝ)) rfl hr
        exact (BhFormula.satisfies_bmod ψ₁ ψ₂).mpr
          ⟨a, b, (ih₁.2 a).mpr ha, (ih₂.2 b).mpr hb, betweenOfLt_coe_rat_iff.mp hab⟩

/-- `Bh+` (`p₀ = false`, `q₀ = true`) is sound with respect to the rational model
`(ℚ, betweenOfLt, errataPropVal, errataNomVal)`. -/
theorem isSoundWrtModel_errata :
    IsSoundWrtModel false true (betweenOfLt : ℚ → ℚ → ℚ → Prop) errataPropVal errataNomVal := by
  rw [isSoundWrtModel_iff]
  intro θ hd q
  exact (errata_cell_and_rat_transfer θ).2 q |>.mpr
    ((BhFormula.validOnFrame_iff _ _).mp hd.validOnReal errataRealPropVal errataRealNomVal (q : ℝ))

/-- Bounds `1 < √2 < 2` on the irrational cut point `Real.sqrt 2`. -/
theorem one_lt_sqrt_two_and_sqrt_two_lt_two :
    (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  refine ⟨?_, ?_⟩
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The formula `⟨B⟩(true, false)` (`⟨B⟩(2, 1)`) is local at `√2` in `(ℚ, errataNomVal)` because
every rational `b ∈ (1, 2)` lies strictly between `2` and `1` by outer symmetry. -/
theorem bmod_nom_mem_lambdaSet_sqrt_two :
    (BhFormula.bmod (.nom true) (.nom false) : BhFormula Bool Bool) ∈
      lambdaSet errataPropVal errataNomVal (Real.sqrt 2) := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_two_and_sqrt_two_lt_two
  rw [mem_lambdaSet_iff, isLocalAt_iff]
  refine ⟨1, 2, by simp [h1], by simp [h2], fun b hb1 hb2 ↦ ?_⟩
  rw [BhFormula.satisfies_bmod]
  exact ⟨2, 1, by simp [errataNomVal], by simp [errataNomVal],
    (betweenOfLt_iff 2 b 1).mpr (Or.inr ⟨hb1, hb2⟩)⟩

/-- Yet `⟨B⟩(true, false)` does NOT belong to the literal ordered set `sigmaSetLiteral` at `√2`
(`main.tex:1152`), since `2 < √2 < 1` is impossible. -/
theorem bmod_nom_notMem_sigmaSetLiteral_sqrt_two :
    (BhFormula.bmod (.nom true) (.nom false) : BhFormula Bool Bool) ∉
      sigmaSetLiteral errataPropVal errataNomVal (Real.sqrt 2) := by
  rw [bmod_mem_sigmaSetLiteral_iff]
  rintro ⟨a, a', ha, ha', hax, hxa'⟩
  simp only [BhFormula.satisfies_nom, errataNomVal, ↓reduceIte, Bool.false_eq_true] at ha ha'
  subst ha ha'
  push_cast at hax hxa'
  linarith

/-- Counterexample refuting Lemma 7.18 (`lem:for-completeness-of-R`, `main.tex:1197-1202`) under
the literal ordered reading `sigmaSetLiteral` at `n = 1` and `x = √2`. -/
theorem errata_not_lemma_7_18_literal :
    IsSoundWrtModel false true (betweenOfLt : ℚ → ℚ → ℚ → Prop) errataPropVal errataNomVal ∧
    Irrational (Real.sqrt 2) ∧
    IsLocalAt errataPropVal errataNomVal (Real.sqrt 2)
      (BhFormula.disjList
        (([(.nom true, .nom false)] : List (BhFormula Bool Bool × BhFormula Bool Bool)).map
          fun p ↦ p.1.bmod p.2)) ∧
    ¬ ∃ p ∈ ([(.nom true, .nom false)] : List (BhFormula Bool Bool × BhFormula Bool Bool)),
        p.1.bmod p.2 ∈ sigmaSetLiteral errataPropVal errataNomVal (Real.sqrt 2) := by
  refine ⟨isSoundWrtModel_errata, irrational_sqrt_two, ?_, ?_⟩
  · obtain ⟨a, a', ha, ha', hsat⟩ :=
      (isLocalAt_iff _ _ _ _).mp (mem_lambdaSet_iff.mp bmod_nom_mem_lambdaSet_sqrt_two)
    rw [isLocalAt_iff]
    refine ⟨a, a', ha, ha', fun b hb1 hb2 ↦ ?_⟩
    simp [hsat b hb1 hb2]
  · rintro ⟨p, hp, hmem⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact bmod_nom_notMem_sigmaSetLiteral_sqrt_two hmem

/-- Counterexample refuting the first claim of Corollary 7.19 (`main.tex:1235-1237`) under
`piSetLiteral` at `x = √2`. -/
theorem errata_bhpProvable_imp_disjBmod_piSetLiteral :
    let φ : BhFormula Bool Bool := BhFormula.bmod (.nom true) (.nom false)
    let pairs : List (BhFormula Bool Bool × BhFormula Bool Bool) := [(.nom true, .nom false)]
    φ ∈ lambdaSet errataPropVal errataNomVal (Real.sqrt 2) ∧
    (∀ p ∈ pairs, (p.1.bmod p.2).neg ∈ piSetLiteral errataPropVal errataNomVal (Real.sqrt 2)) ∧
    BhpProvable false true (φ.imp (BhFormula.disjList (pairs.map fun p ↦ p.1.bmod p.2))) := by
  refine ⟨bmod_nom_mem_lambdaSet_sqrt_two, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact neg_bmod_mem_piSetLiteral_iff.mpr bmod_nom_notMem_sigmaSetLiteral_sqrt_two
  · rw [bhpProvable_iff]
    refine BhDerives.ct ((BhFormula.isPropositionalTautology_iff _).mpr fun v ↦ ?_)
    simp

/-- Counterexample refuting the second claim of Corollary 7.19 (`main.tex:1237`) under
`piSetLiteral`: `Λ_{√2} ∪ Π^{lit}_{√2}` is `Bh+`-inconsistent despite soundness of the rational
model. -/
theorem errata_not_consistent_lambdaSet_union_piSetLiteral :
    ¬ Consistent (BhpAx false true)
        (lambdaSet errataPropVal errataNomVal (Real.sqrt 2) ∪
          piSetLiteral errataPropVal errataNomVal (Real.sqrt 2)) := by
  rw [consistent_iff]
  intro hcon
  let φ : BhFormula Bool Bool := BhFormula.bmod (.nom true) (.nom false)
  have hφ : φ ∈ lambdaSet errataPropVal errataNomVal (Real.sqrt 2) ∪
      piSetLiteral errataPropVal errataNomVal (Real.sqrt 2) :=
    Or.inl bmod_nom_mem_lambdaSet_sqrt_two
  have hnφ : φ.neg ∈ lambdaSet errataPropVal errataNomVal (Real.sqrt 2) ∪
      piSetLiteral errataPropVal errataNomVal (Real.sqrt 2) :=
    Or.inr (neg_bmod_mem_piSetLiteral_iff.mpr bmod_nom_notMem_sigmaSetLiteral_sqrt_two)
  exact hcon ((SetDerives.of_mem hnφ).bot_of_neg (SetDerives.of_mem hφ))

/-- Literal printed relation `x < y < z ∨ z < x < y` in `main.tex:1252` (typo for `z < y < x`). -/
def betweenOfLtTypo (x y z : ℝ) : Prop := (x < y ∧ y < z) ∨ (z < x ∧ x < y)

theorem betweenOfLtTypo_def :
    betweenOfLtTypo = fun x y z : ℝ ↦ (x < y ∧ y < z) ∨ (z < x ∧ x < y) := by rfl

@[simp, grind =] theorem betweenOfLtTypo_iff (x y z : ℝ) :
    betweenOfLtTypo x y z ↔ (x < y ∧ y < z) ∨ (z < x ∧ x < y) := by rfl

/-- The literal formula `betweenOfLtTypo` at `main.tex:1252` violates outer symmetry `IsB2`
(witnessed on `x = 0, y = 1, z = 2`). -/
theorem not_isB2_betweenOfLtTypo : ¬ IsB2 betweenOfLtTypo := by
  rw [isB2_iff]
  intro h2
  have h012 : betweenOfLtTypo 0 1 2 := Or.inl ⟨by norm_num, by norm_num⟩
  rcases h2 0 1 2 h012 with ⟨h1, _⟩ | ⟨_, h2'⟩ <;> linarith

/-- The literal formula `betweenOfLtTypo` at `main.tex:1252` also violates outer transitivity
`IsB4` (witnessed on `x = 0, y = 1, z = 2, u = 1 / 2`). -/
theorem not_isB4_betweenOfLtTypo : ¬ IsB4 betweenOfLtTypo := by
  rw [isB4_iff]
  intro h4
  have h1 : betweenOfLtTypo 0 1 2 := Or.inl ⟨by norm_num, by norm_num⟩
  have h2 : betweenOfLtTypo 1 2 (1 / 2) := Or.inr ⟨by norm_num, by norm_num⟩
  rcases h4 0 1 2 (1 / 2) h1 h2 with ⟨_, hlt⟩ | ⟨hlt, _⟩ <;> linarith

/-- Consequently, `betweenOfLtTypo` is neither an `LBWE` nor a `CDLBWE` betweenness relation. -/
theorem not_isLBWE_betweenOfLtTypo : ¬ IsLBWE betweenOfLtTypo :=
  fun h ↦ not_isB2_betweenOfLtTypo h.b2

theorem not_isCDLBWE_betweenOfLtTypo : ¬ IsCDLBWE betweenOfLtTypo :=
  fun h ↦ not_isLBWE_betweenOfLtTypo h.toIsDLBWE.toIsLBWE

end Section74ErrataCounterexamples

end Papers.arxiv_2410_20837

end
