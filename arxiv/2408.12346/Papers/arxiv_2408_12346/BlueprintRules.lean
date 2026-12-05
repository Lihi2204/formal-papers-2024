module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Baldi, Esther Anna Corsi, Hykel
   Hosni, "A logical framework for data-driven reasoning", arXiv:2408.12346,
   https://arxiv.org/abs/2408.12346. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12346.Defs

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

/-!
# Rules and Counterexamples for Blueprint RJ-Consequence (`arXiv:2408.12346v1`, Section 2)

Structural inference rules, non-monotonicity counterexamples, literal-additivity counterexamples,
repaired additive soundness results, supraclassicality, and a three-hypothesis model for blueprint
RJ-consequence formalized under standard Lean axioms from Section 2 of Paolo Baldi, Esther Anna
Corsi, and Hykel Hosni, *A logical framework for data-driven reasoning* (`arXiv:2408.12346v1`,
<https://arxiv.org/abs/2408.12346>).

## Main declarations

* `Papers.«arxiv-2408.12346».rj_rwe`, `Papers.«arxiv-2408.12346».rj_and`,
  `Papers.«arxiv-2408.12346».rj_lle_singleton`, `Papers.«arxiv-2408.12346».rj_lle`,
  `Papers.«arxiv-2408.12346».exists_isDegreeOfRejection_not_lle`,
  `Papers.«arxiv-2408.12346».rj_satisfies_systemRJ_repaired`.
* `Papers.«arxiv-2408.12346».rj_not_amon_and_not_mmon`, `Papers.«arxiv-2408.12346».rj_ref`,
  `Papers.«arxiv-2408.12346».exists_isDegreeOfRejection_not_cut`,
  `Papers.«arxiv-2408.12346».exists_isDegreeOfRejection_not_rmo`,
  `Papers.«arxiv-2408.12346».exists_isDegreeOfRejection_not_cmo`.
* `Papers.«arxiv-2408.12346».rj_rmo_repaired`, `Papers.«arxiv-2408.12346».rj_cut_repaired`,
  `Papers.«arxiv-2408.12346».rj_cmo_repaired`,
  `Papers.«arxiv-2408.12346».rj_satisfies_addRules_repaired`,
  `Papers.«arxiv-2408.12346».rj_supraclassical`,
  `Papers.«arxiv-2408.12346».fin3_intended_domain_witness`.

## Source correspondence

* `main.tex` (`\label{tab:mr}`, `\label{lemma:rj-soundness}`):
  `rj_rwe`, `rj_and`, `rj_lle_singleton`, `exists_isDegreeOfRejection_not_lle`, `rj_lle`,
  `rj_satisfies_systemRJ_repaired`.
* `main.tex` (`\label{genmon}`):
  `rj_not_amon_and_not_mmon`.
* `main.tex` (`\label{tab:rjaddrules}`, `\label{prop:rjaddrules}`):
  `rj_ref`, `exists_isDegreeOfRejection_not_cut`, `exists_isDegreeOfRejection_not_rmo`,
  `exists_isDegreeOfRejection_not_cmo`, `rj_rmo_repaired`, `rj_cut_repaired`, `rj_cmo_repaired`,
  `rj_satisfies_addRules_repaired`.
* `main.tex` (Corollary after `\label{prop:rjaddrules}`):
  `rj_supraclassical`.
-/

public section

namespace Papers.arxiv_2408_12346

open scoped ENNReal

universe u

section PerturbationAndFiniteHelpers

private lemma entails_var_self {α : Type u} (T : PropForm α) (H : α) :
    PropForm.SemanticEntails {T, PropForm.var H} (PropForm.var H) :=
  PropForm.semanticEntails_iff.mpr fun _ hv ↦
    (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma not_entails_var_of_ne {α : Type u} {ℋ : Finset α} {H₁ H₂ : α}
    (h₁ : H₁ ∈ ℋ) (hne : H₁ ≠ H₂) :
    ¬ PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H₁} (PropForm.var H₂) := by
  intro h
  have hv := (PropForm.semanticEntails_iff.mp h) (hypValuation H₁)
    (satisfiesTheory_hypValuation h₁)
  rw [PropForm.eval_var, hypValuation_apply_eq_true_iff] at hv; exact hne hv.symm

private lemma canonicalReject_var_self {α : Type u} {ℋ : Finset α} {H : α} (hH : H ∈ ℋ) :
    canonicalReject ℋ {PropForm.var H} H = 0 :=
  (canonicalReject_isAdditiveDegreeOfRejection ℋ ℋ).zero_of_entails (inLang_var hH) H hH
    (entails_var_self _ H)

private lemma canonicalReject_var_ne {α : Type u} {ℋ : Finset α} {H₁ H₂ : α}
    (h₁ : H₁ ∈ ℋ) (h₂ : H₂ ∈ ℋ) (hne : H₁ ≠ H₂) :
    canonicalReject ℋ {PropForm.var H₁} H₂ = 1 := by
  classical
  rw [canonicalReject_singleton]
  simp only [not_entails_neg_of_entails h₁ (entails_var_self _ H₁),
    not_entails_var_of_ne h₂ hne.symm, ↓reduceIte]

private noncomputable def perturbTopAt {α : Type u}
    (r : Multiset (PropForm α) → α → ℝ≥0∞) (Δ₀ : Multiset (PropForm α)) (H₀ : α)
    (Δ : Multiset (PropForm α)) (H : α) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (Δ = Δ₀ ∧ H = H₀) (Classical.propDecidable _) ⊤ (r Δ H)

private lemma perturbTopAt_self {α : Type u}
    (r : Multiset (PropForm α) → α → ℝ≥0∞) (Δ₀ : Multiset (PropForm α)) (H₀ : α) :
    perturbTopAt r Δ₀ H₀ Δ₀ H₀ = ⊤ := by simp [perturbTopAt]

private lemma perturbTopAt_of_not {α : Type u}
    (r : Multiset (PropForm α) → α → ℝ≥0∞) {Δ₀ : Multiset (PropForm α)} {H₀ : α}
    {Δ : Multiset (PropForm α)} {H : α} (hnot : ¬ (Δ = Δ₀ ∧ H = H₀)) :
    perturbTopAt r Δ₀ H₀ Δ H = r Δ H := by simp [perturbTopAt, hnot]

private lemma perturbTopAt_singleton {α : Type u}
    (r : Multiset (PropForm α) → α → ℝ≥0∞) {Δ₀ : Multiset (PropForm α)} (hcard : 1 < Δ₀.card)
    (H₀ : α) (δ : PropForm α) (H : α) :
    perturbTopAt r Δ₀ H₀ {δ} H = r {δ} H :=
  perturbTopAt_of_not r fun hp ↦ by rw [← hp.1, Multiset.card_singleton] at hcard; omega

private lemma perturbTopAt_isDegreeOfRejection {α : Type u} {ℋ 𝒟 : Finset α}
    {r : Multiset (PropForm α) → α → ℝ≥0∞} [hr : IsDegreeOfRejection ℋ 𝒟 r]
    {Δ₀ : Multiset (PropForm α)} (hcard : 1 < Δ₀.card) (H₀ : α) :
    IsDegreeOfRejection ℋ 𝒟 (perturbTopAt r Δ₀ H₀) where
  antitone_mod hγ hδ hent H hH := by
    simp only [perturbTopAt_singleton r hcard H₀]; exact hr.antitone_mod hγ hδ hent H hH
  zero_of_entails hδ H hH hent := by
    rw [perturbTopAt_singleton r hcard H₀]; exact hr.zero_of_entails hδ H hH hent
  pos_of_entails_neg hδ H hH hent := by
    rw [perturbTopAt_singleton r hcard H₀]; exact hr.pos_of_entails_neg hδ H hH hent
  sum_of_ne_top {Δ} hΔ H hH hne := by
    have heq := perturbTopAt_of_not r fun (hp : Δ = Δ₀ ∧ H = H₀) ↦
      hne (by rw [hp.1, hp.2, perturbTopAt_self])
    rw [heq, hr.sum_of_ne_top hΔ H hH (heq ▸ hne)]
    exact congrArg Multiset.sum
      (Multiset.map_congr rfl fun δ _ ↦ (perturbTopAt_singleton r hcard H₀ δ H).symm)

private lemma perturbTopAt_isBotInfinite {α : Type u} {ℋ 𝒟 : Finset α}
    {r : Multiset (PropForm α) → α → ℝ≥0∞} (hbot : IsBotInfinite ℋ 𝒟 r)
    {Δ₀ : Multiset (PropForm α)} (hcard : 1 < Δ₀.card) (H₀ : α) :
    IsBotInfinite ℋ 𝒟 (perturbTopAt r Δ₀ H₀) :=
  isBotInfinite_iff.mpr fun δ hδ hent H hH ↦ by
    rw [perturbTopAt_singleton r hcard H₀]; exact isBotInfinite_iff.mp hbot δ hδ hent H hH

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma fin2_univ_eq : ({0, 1} : Finset (Fin 2)) = Finset.univ := by
  ext x; rcases fin2_cases x with rfl | rfl <;> simp

private lemma fin2_or_entails (i : Fin 2) :
    PropForm.SemanticEntails {partitionTheory (Finset.univ : Finset (Fin 2)), PropForm.var i}
      ((PropForm.var 0).or (PropForm.var 1)) := by
  rw [PropForm.semanticEntails_iff]; intro v hv
  obtain ⟨H, ⟨_, hH⟩, _⟩ := (eval_partitionTheory_iff Finset.univ v).mp
    ((PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert _ _))
  rw [PropForm.eval_or, PropForm.eval_var, PropForm.eval_var, Bool.or_eq_true]
  rcases fin2_cases H with rfl | rfl <;> simp [hH]

private lemma maxh_fin2_singleton (r : Multiset (PropForm (Fin 2)) → Fin 2 → ℝ≥0∞)
    (Δ : Multiset (PropForm (Fin 2))) (h0 : r Δ 0 = 0) (h1 : 0 < r Δ 1) :
    maxh (Finset.univ : Finset (Fin 2)) r Δ = {0} := by
  ext H; rw [mem_maxh_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, _, hmin⟩ ↦ ?_,
    fun hEq ↦ hEq ▸ ⟨Finset.mem_univ 0, by simp [h0], fun _ _ _ ↦ by simp [h0]⟩⟩
  rcases fin2_cases H with rfl | rfl
  · rfl
  · have hle := hmin 0 (Finset.mem_univ 0) (by simp [h0])
    rw [h0] at hle; exact False.elim ((not_le_of_gt h1) hle)

private lemma maxh_fin2_perturbed (r : Multiset (PropForm (Fin 2)) → Fin 2 → ℝ≥0∞)
    (Δ₀ : Multiset (PropForm (Fin 2))) (h0 : r Δ₀ 0 = ⊤) (h1 : r Δ₀ 1 ≠ ⊤) :
    maxh (Finset.univ : Finset (Fin 2)) r Δ₀ = {1} := by
  ext H; rw [mem_maxh_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hne, _⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨Finset.mem_univ 1, h1, fun H' _ hne' ↦ ?_⟩⟩
  · rcases fin2_cases H with rfl | rfl
    · exact False.elim (hne h0)
    · rfl
  · rcases fin2_cases H' with rfl | rfl
    · exact False.elim (hne' h0)
    · exact le_rfl

end PerturbationAndFiniteHelpers

section SystemRJRules

variable {α : Type u}

/-- Right weakening `(RWE)` for blueprint RJ-consequence: valid for any rejection function. -/
theorem rj_rwe {ℋ : Finset α} {r : Multiset (PropForm α) → α → ℝ≥0∞}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (h₁ : rjConseq ℋ r Δ φ) (h₂ : PropForm.SemanticEntails {φ} ψ) :
    rjConseq ℋ r Δ ψ :=
  rjConseq_iff.mpr fun H hH ↦
    entails_trans_theory (rjConseq_iff.mp h₁ H hH) (entails_mono_singleton h₂)

/-- Right conjunction introduction `(AND)` for blueprint RJ-consequence. -/
theorem rj_and {ℋ : Finset α} {r : Multiset (PropForm α) → α → ℝ≥0∞}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (h₁ : rjConseq ℋ r Δ φ) (h₂ : rjConseq ℋ r Δ ψ) :
    rjConseq ℋ r Δ (φ.and ψ) := by
  refine rjConseq_iff.mpr fun H hH ↦ PropForm.semanticEntails_iff.mpr fun v hv ↦ ?_
  rw [PropForm.eval_and, Bool.and_eq_true]
  exact ⟨(PropForm.semanticEntails_iff.mp (rjConseq_iff.mp h₁ H hH)) v hv,
    (PropForm.semanticEntails_iff.mp (rjConseq_iff.mp h₂ H hH)) v hv⟩

/-- Singleton left logical equivalence `(LLE)` under `IsDegreeOfRejection` (the `Δ = 0` case). -/
theorem rj_lle_singleton (ℋ 𝒟 : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    [hr : IsDegreeOfRejection ℋ 𝒟 r] {γ δ φ : PropForm α}
    (hγ : InLang ↑𝒟 γ) (hδ : InLang ↑𝒟 δ)
    (hγδ : PropForm.SemanticEntails {γ} δ) (hδγ : PropForm.SemanticEntails {δ} γ)
    (h : rjConseq ℋ r {γ} φ) : rjConseq ℋ r {δ} φ := by
  have hmax : maxh ℋ r {δ} = maxh ℋ r {γ} :=
    maxh_eq_of_eq fun H hH ↦ le_antisymm
      (hr.antitone_mod hδ hγ (entails_mono_singleton hδγ) H hH)
      (hr.antitone_mod hγ hδ (entails_mono_singleton hγδ) H hH)
  exact (rjConseq_iff_of_maxh_eq hmax φ).mpr h

private noncomputable def llePerturbedReject :
    Multiset (PropForm (Fin 2)) → Fin 2 → ℝ≥0∞ :=
  perturbTopAt (canonicalReject (Finset.univ : Finset (Fin 2)))
    {PropForm.var 0, PropForm.var 0} 0

/-- For non-empty context `Δ ≠ 0`, general left logical equivalence `(LLE)` fails under
`IsDegreeOfRejection` (even with `IsBotInfinite`) on `ℋ = 𝒟 = {0, 1} : Finset (Fin 2)`. -/
theorem exists_isDegreeOfRejection_not_lle :
    ∃ (ℋ 𝒟 : Finset (Fin 2)) (r : Multiset (PropForm (Fin 2)) → Fin 2 → ℝ≥0∞)
      (Δ : Multiset (PropForm (Fin 2))) (γ δ φ : PropForm (Fin 2)),
      ℋ = {0, 1} ∧ 𝒟 = {0, 1} ∧ IsDegreeOfRejection ℋ 𝒟 r ∧ IsBotInfinite ℋ 𝒟 r ∧
      Δ ≠ 0 ∧ MultisetIn ↑𝒟 Δ ∧ InLang ↑𝒟 γ ∧ InLang ↑𝒟 δ ∧ InLang ↑ℋ φ ∧
      PropForm.SemanticEntails {γ} δ ∧ PropForm.SemanticEntails {δ} γ ∧
      rjConseq ℋ r (δ ::ₘ Δ) φ ∧ ¬ rjConseq ℋ r (γ ::ₘ Δ) φ := by
  let γ : PropForm (Fin 2) := PropForm.var 0
  let δ : PropForm (Fin 2) := (PropForm.var 0).neg.neg
  let Δ : Multiset (PropForm (Fin 2)) := {PropForm.var 0}
  let Δ₀ : Multiset (PropForm (Fin 2)) := {PropForm.var 0, PropForm.var 0}
  have hcard : 1 < Δ₀.card := by simp [Δ₀]
  have hadd0 :=
    canonicalReject_isAdditiveDegreeOfRejection (Finset.univ : Finset (Fin 2)) Finset.univ
  have hr : IsDegreeOfRejection (Finset.univ : Finset (Fin 2)) Finset.univ llePerturbedReject :=
    @perturbTopAt_isDegreeOfRejection (Fin 2) Finset.univ Finset.univ
      (canonicalReject Finset.univ)
      (IsAdditiveDegreeOfRejection.toIsDegreeOfRejection _ _ _ (h := hadd0)) _ hcard 0
  have hbot : IsBotInfinite (Finset.univ : Finset (Fin 2)) Finset.univ llePerturbedReject :=
    perturbTopAt_isBotInfinite (canonicalReject_isBotInfinite Finset.univ Finset.univ) hcard 0
  have hγδ : PropForm.SemanticEntails {γ} δ := PropForm.semanticEntails_iff.mpr fun v hv ↦ by
    simp [δ, γ, (PropForm.satisfiesTheory_iff.mp hv) γ (Set.mem_singleton _)]
  have hδγ : PropForm.SemanticEntails {δ} γ := PropForm.semanticEntails_iff.mpr fun v hv ↦ by
    simpa [δ, γ] using (PropForm.satisfiesTheory_iff.mp hv) δ (Set.mem_singleton _)
  have hδΔ_ne : δ ::ₘ Δ ≠ Δ₀ := fun hEq ↦ by
    have hmem : δ ∈ Δ₀ := hEq ▸ Multiset.mem_cons_self δ Δ
    simp only [Δ₀, δ, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with h | h <;> cases h
  have hv0_0 := canonicalReject_var_self (Finset.mem_univ (0 : Fin 2))
  have hv0_1 :=
    canonicalReject_var_ne (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ 1) (by decide)
  have heq_sing : ∀ H ∈ (Finset.univ : Finset (Fin 2)),
      canonicalReject Finset.univ {δ} H = canonicalReject Finset.univ {γ} H := fun H hH ↦
    le_antisymm
      (hadd0.antitone_mod (inLang_var (Finset.mem_univ 0))
        (inLang_neg (inLang_neg (inLang_var (Finset.mem_univ 0))))
        (entails_mono_singleton hγδ) H hH)
      (hadd0.antitone_mod (inLang_neg (inLang_neg (inLang_var (Finset.mem_univ 0))))
        (inLang_var (Finset.mem_univ 0)) (entails_mono_singleton hδγ) H hH)
  have hδΔ_0 : llePerturbedReject (δ ::ₘ Δ) 0 = 0 := by
    rw [show llePerturbedReject (δ ::ₘ Δ) 0 = canonicalReject Finset.univ (δ ::ₘ Δ) 0 from
      perturbTopAt_of_not _ fun hp ↦ hδΔ_ne hp.1,
      canonicalReject_cons, heq_sing 0 (Finset.mem_univ 0), hv0_0, zero_add]
  have hδΔ_1 : 0 < llePerturbedReject (δ ::ₘ Δ) 1 := by
    rw [show llePerturbedReject (δ ::ₘ Δ) 1 = canonicalReject Finset.univ (δ ::ₘ Δ) 1 from
      perturbTopAt_of_not _ fun hp ↦ absurd hp.2 (by decide),
      canonicalReject_cons, heq_sing 1 (Finset.mem_univ 1), hv0_1]; norm_num
  have hmax_δΔ := maxh_fin2_singleton llePerturbedReject (δ ::ₘ Δ) hδΔ_0 hδΔ_1
  have hΔ₀_1 : llePerturbedReject Δ₀ 1 ≠ ⊤ := by
    rw [show llePerturbedReject Δ₀ 1 = canonicalReject Finset.univ Δ₀ 1 from
      perturbTopAt_of_not _ fun hp ↦ absurd hp.2 (by decide)]
    simp only [Δ₀, Multiset.insert_eq_cons, canonicalReject_cons, hv0_1]; norm_num
  have hmax_Δ₀ := maxh_fin2_perturbed llePerturbedReject Δ₀ (perturbTopAt_self _ Δ₀ 0) hΔ₀_1
  refine ⟨{0, 1}, {0, 1}, llePerturbedReject, Δ, γ, δ, PropForm.var 0, rfl, rfl, ?_, ?_,
    by simp [Δ], ?_, ?_, ?_, ?_, hγδ, hδγ, ?_, ?_⟩
  · rwa [fin2_univ_eq]
  · rwa [fin2_univ_eq]
  · rw [fin2_univ_eq]; exact multisetIn_singleton.mpr (inLang_var (Finset.mem_univ 0))
  · rw [fin2_univ_eq]; exact inLang_var (Finset.mem_univ 0)
  · rw [fin2_univ_eq]; exact inLang_neg (inLang_neg (inLang_var (Finset.mem_univ 0)))
  · rw [fin2_univ_eq]; exact inLang_var (Finset.mem_univ 0)
  · rw [fin2_univ_eq]; refine rjConseq_iff.mpr fun H hH ↦ ?_
    rw [hmax_δΔ, Finset.mem_singleton] at hH; rw [hH]; exact entails_var_self _ 0
  · rw [fin2_univ_eq]
    exact fun hcon ↦ not_entails_var_of_ne (Finset.mem_univ 1) (by decide : (1 : Fin 2) ≠ 0)
      (rjConseq_iff.mp hcon 1
        (by rw [show γ ::ₘ Δ = Δ₀ from rfl, hmax_Δ₀]; exact Finset.mem_singleton_self 1))

/-- Repaired general left logical equivalence `(LLE)` under `IsAdditiveDegreeOfRejection`. -/
theorem rj_lle (ℋ 𝒟 : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    [hr : IsAdditiveDegreeOfRejection ℋ 𝒟 r] {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α}
    (hΔ : MultisetIn ↑𝒟 Δ) (hγ : InLang ↑𝒟 γ) (hδ : InLang ↑𝒟 δ)
    (hγδ : PropForm.SemanticEntails {γ} δ) (hδγ : PropForm.SemanticEntails {δ} γ)
    (h : rjConseq ℋ r (γ ::ₘ Δ) φ) : rjConseq ℋ r (δ ::ₘ Δ) φ := by
  have hsing : ∀ H ∈ ℋ, r {γ} H = r {δ} H := fun H hH ↦
    le_antisymm
      (hr.antitone_mod hδ hγ (entails_mono_singleton hδγ) H hH)
      (hr.antitone_mod hγ hδ (entails_mono_singleton hγδ) H hH)
  have hmax : maxh ℋ r (δ ::ₘ Δ) = maxh ℋ r (γ ::ₘ Δ) := maxh_eq_of_eq fun H hH ↦ by
    rw [hr.sum_eq (γ ::ₘ Δ) (multisetIn_cons.mpr ⟨hγ, hΔ⟩) H hH,
      hr.sum_eq (δ ::ₘ Δ) (multisetIn_cons.mpr ⟨hδ, hΔ⟩) H hH,
      Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, hsing H hH]
  exact (rjConseq_iff_of_maxh_eq hmax φ).mpr h

/-- Repaired System RJ soundness: every `IsAdditiveDegreeOfRejection` satisfies `(RWE)`, `(LLE)`,
and `(AND)`. -/
theorem rj_satisfies_systemRJ_repaired (ℋ 𝒟 : Finset α)
    (r : Multiset (PropForm α) → α → ℝ≥0∞) [IsAdditiveDegreeOfRejection ℋ 𝒟 r] :
    (∀ {Δ : Multiset (PropForm α)} {φ ψ : PropForm α},
      rjConseq ℋ r Δ φ → PropForm.SemanticEntails {φ} ψ → rjConseq ℋ r Δ ψ) ∧
    (∀ {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α},
      MultisetIn ↑𝒟 Δ → InLang ↑𝒟 γ → InLang ↑𝒟 δ →
      PropForm.SemanticEntails {γ} δ → PropForm.SemanticEntails {δ} γ →
      rjConseq ℋ r (γ ::ₘ Δ) φ → rjConseq ℋ r (δ ::ₘ Δ) φ) ∧
    (∀ {Δ : Multiset (PropForm α)} {φ ψ : PropForm α},
      rjConseq ℋ r Δ φ → rjConseq ℋ r Δ ψ → rjConseq ℋ r Δ (φ.and ψ)) :=
  ⟨fun h₁ h₂ ↦ rj_rwe h₁ h₂,
   fun hΔ hγ hδ hγδ hδγ h ↦ rj_lle ℋ 𝒟 r hΔ hγ hδ hγδ hδγ h,
   fun h₁ h₂ ↦ rj_and h₁ h₂⟩

end SystemRJRules

section MonotonicityFailure

private noncomputable def amonFin2Single (δ : PropForm (Fin 2)) (H : Fin 2) : ℝ≥0∞ :=
  @ite ℝ≥0∞
    (PropForm.SemanticEntails {partitionTheory (Finset.univ : Finset (Fin 2))} δ.neg)
    (Classical.propDecidable _) (if H = 0 then 2 else 1)
    (@ite ℝ≥0∞
      (PropForm.SemanticEntails
        {partitionTheory (Finset.univ : Finset (Fin 2)), PropForm.var H} δ)
      (Classical.propDecidable _) 0 1)

private noncomputable def amonFin2Reject
    (Δ : Multiset (PropForm (Fin 2))) (H : Fin 2) : ℝ≥0∞ :=
  (Δ.map fun δ ↦ amonFin2Single δ H).sum

private lemma amonFin2Reject_singleton (δ : PropForm (Fin 2)) (H : Fin 2) :
    amonFin2Reject {δ} H = amonFin2Single δ H := by simp [amonFin2Reject]

private lemma amonFin2Reject_isAdditive :
    IsAdditiveDegreeOfRejection (Finset.univ : Finset (Fin 2)) Finset.univ amonFin2Reject where
  antitone_mod {γ δ} _ _ hγδ H _ := by
    rw [amonFin2Reject_singleton, amonFin2Reject_singleton]; dsimp only [amonFin2Single]
    by_cases hγbot :
        PropForm.SemanticEntails {partitionTheory (Finset.univ : Finset (Fin 2))} γ.neg
    · simp only [hγbot, ↓reduceIte]; split_ifs <;> norm_num
    · have hδbot : ¬ PropForm.SemanticEntails
          {partitionTheory (Finset.univ : Finset (Fin 2))} δ.neg :=
        fun h ↦ hγbot (entails_neg_of_entails hγδ h)
      simp only [hγbot, ↓reduceIte, hδbot]
      by_cases hγH : PropForm.SemanticEntails
          {partitionTheory (Finset.univ : Finset (Fin 2)), PropForm.var H} γ
      · simp only [hγH, entails_trans_theory hγH hγδ, ↓reduceIte, le_rfl]
      · simp only [hγH, ↓reduceIte]; split_ifs <;> simp
  zero_of_entails {δ} _ H hH hδ := by
    rw [amonFin2Reject_singleton]
    simp only [amonFin2Single, not_entails_neg_of_entails hH hδ, ↓reduceIte, hδ]
  pos_of_entails_neg {δ} _ H hH hδ := by
    rw [amonFin2Reject_singleton]; dsimp only [amonFin2Single]
    by_cases hbot :
        PropForm.SemanticEntails {partitionTheory (Finset.univ : Finset (Fin 2))} δ.neg
    · simp only [hbot, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hbot, not_entails_of_entails_neg hH hδ, ↓reduceIte, zero_lt_one]
  sum_eq Δ _ H _ := by simp [amonFin2Reject]

private lemma amonFin2Reject_var (i j : Fin 2) (hne : i ≠ j) :
    amonFin2Reject {PropForm.var i} i = 0 ∧ amonFin2Reject {PropForm.var i} j = 1 := by
  have hii : amonFin2Reject {PropForm.var i} i = 0 :=
    amonFin2Reject_isAdditive.zero_of_entails (inLang_var (Finset.mem_univ i))
      i (Finset.mem_univ i) (entails_var_self _ i)
  have hij : amonFin2Reject {PropForm.var i} j = 1 := by
    rw [amonFin2Reject_singleton]
    simp only [amonFin2Single,
      not_entails_neg_of_entails (Finset.mem_univ i) (entails_var_self _ i),
      not_entails_var_of_ne (Finset.mem_univ j) hne.symm, ↓reduceIte]
  exact ⟨hii, hij⟩

/-- Failure of both additive monotonicity `(AMON)` and multiset monotonicity `(MMON)` for an
additive degree of rejection on `ℋ = 𝒟 = {0, 1} : Finset (Fin 2)`. -/
theorem rj_not_amon_and_not_mmon :
    ∃ (ℋ 𝒟 : Finset (Fin 2)) (r : Multiset (PropForm (Fin 2)) → Fin 2 → ℝ≥0∞),
      ℋ = {0, 1} ∧ 𝒟 = {0, 1} ∧ IsAdditiveDegreeOfRejection ℋ 𝒟 r ∧
      (∃ γ δ φ : PropForm (Fin 2),
        InLang ↑𝒟 γ ∧ InLang ↑𝒟 δ ∧ InLang ↑ℋ φ ∧
        rjConseq ℋ r {γ} φ ∧ ¬ rjConseq ℋ r {γ.and δ} φ) ∧
      (∃ Δ Δ' : Multiset (PropForm (Fin 2)), ∃ φ : PropForm (Fin 2),
        MultisetIn ↑𝒟 Δ ∧ MultisetIn ↑𝒟 Δ' ∧ InLang ↑ℋ φ ∧
        rjConseq ℋ r Δ φ ∧ ¬ rjConseq ℋ r (Δ + Δ') φ) := by
  have hv0 := amonFin2Reject_var 0 1 (by decide)
  have hv1 := amonFin2Reject_var 1 0 (by decide)
  have hmax0 := maxh_fin2_singleton amonFin2Reject {PropForm.var 0} hv0.1
    (by rw [hv0.2]; exact zero_lt_one)
  have hrj0 : rjConseq (Finset.univ : Finset (Fin 2)) amonFin2Reject
      {PropForm.var 0} (PropForm.var 0) := rjConseq_iff.mpr fun H hH ↦ by
    rw [hmax0, Finset.mem_singleton] at hH; rw [hH]; exact entails_var_self _ 0
  have hand_bot : PropForm.SemanticEntails {partitionTheory (Finset.univ : Finset (Fin 2))}
      ((PropForm.var 0).and (PropForm.var 1)).neg := by
    rw [PropForm.semanticEntails_iff]; intro v hv
    obtain ⟨H, _, huniq⟩ := (eval_partitionTheory_iff Finset.univ v).mp
      ((PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_singleton _))
    rw [PropForm.eval_neg, PropForm.eval_and, Bool.not_eq_true', Bool.and_eq_false_iff]
    by_contra hboth; push Not at hboth; simp only [PropForm.eval_var, Bool.not_eq_false] at hboth
    exact absurd ((huniq 0 ⟨Finset.mem_univ 0, hboth.1⟩).trans
      (huniq 1 ⟨Finset.mem_univ 1, hboth.2⟩).symm) (by decide)
  have hand_0 : amonFin2Reject {(PropForm.var 0).and (PropForm.var 1)} 0 = 2 := by
    rw [amonFin2Reject_singleton]; simp only [amonFin2Single, hand_bot, ↓reduceIte]
  have hand_1 : amonFin2Reject {(PropForm.var 0).and (PropForm.var 1)} 1 = 1 := by
    rw [amonFin2Reject_singleton]
    simp only [amonFin2Single, hand_bot, show (1 : Fin 2) ≠ 0 from by decide, ↓reduceIte]
  have h1_mem_and :
      (1 : Fin 2) ∈ maxh Finset.univ amonFin2Reject {(PropForm.var 0).and (PropForm.var 1)} := by
    rw [mem_maxh_iff]; refine ⟨Finset.mem_univ 1, by simp [hand_1], fun H' _ _ ↦ ?_⟩
    rcases fin2_cases H' with rfl | rfl
    · rw [hand_1, hand_0]; norm_num
    · exact le_rfl
  have hsum : ∀ i : Fin 2, amonFin2Reject ({PropForm.var 0} + {PropForm.var 1}) i = 1 :=
    fun i ↦ by
      have hadd_i : amonFin2Reject ({PropForm.var 0} + {PropForm.var 1}) i =
          amonFin2Reject {PropForm.var 0} i + amonFin2Reject {PropForm.var 1} i := by
        simp [amonFin2Reject]
      rw [hadd_i]; rcases fin2_cases i with rfl | rfl <;> simp [hv0.1, hv0.2, hv1.1, hv1.2]
  have h1_mem_sum :
      (1 : Fin 2) ∈ maxh Finset.univ amonFin2Reject ({PropForm.var 0} + {PropForm.var 1}) :=
    mem_maxh_iff.mpr
      ⟨Finset.mem_univ 1, by rw [hsum 1]; simp, fun H' _ _ ↦ by rw [hsum 1, hsum H']⟩
  refine ⟨{0, 1}, {0, 1}, amonFin2Reject, rfl, rfl, ?_, ?_, ?_⟩
  · rw [fin2_univ_eq]; exact amonFin2Reject_isAdditive
  · rw [fin2_univ_eq]
    exact ⟨PropForm.var 0, PropForm.var 1, PropForm.var 0, inLang_var (Finset.mem_univ 0),
      inLang_var (Finset.mem_univ 1), inLang_var (Finset.mem_univ 0), hrj0,
      fun hcon ↦ not_entails_var_of_ne (Finset.mem_univ 1) (by decide : (1 : Fin 2) ≠ 0)
        (rjConseq_iff.mp hcon 1 h1_mem_and)⟩
  · rw [fin2_univ_eq]
    exact ⟨{PropForm.var 0}, {PropForm.var 1}, PropForm.var 0,
      multisetIn_singleton.mpr (inLang_var (Finset.mem_univ 0)),
      multisetIn_singleton.mpr (inLang_var (Finset.mem_univ 1)),
      inLang_var (Finset.mem_univ 0), hrj0,
      fun hcon ↦ not_entails_var_of_ne (Finset.mem_univ 1) (by decide : (1 : Fin 2) ≠ 0)
        (rjConseq_iff.mp hcon 1 h1_mem_sum)⟩

end MonotonicityFailure

section AdditionalRulesAndSupraclassicality

variable {α : Type u}

/-- Reflexivity `(REF)` holds under `IsDegreeOfRejection` together with `IsBotInfinite`. -/
theorem rj_ref (ℋ 𝒟 : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    [hr : IsDegreeOfRejection ℋ 𝒟 r] (hbot : IsBotInfinite ℋ 𝒟 r)
    {φ : PropForm α} (hφ𝒟 : InLang ↑𝒟 φ) (hφℋ : InLang ↑ℋ φ) :
    rjConseq ℋ r {φ} φ := by
  have hvar : φ.varSet ⊆ ↑ℋ := (inLang_iff.mp hφℋ).1
  by_cases hex : ∃ H ∈ ℋ, PropForm.SemanticEntails {partitionTheory ℋ, .var H} φ
  · rcases hex with ⟨H₀, hH₀, hent₀⟩
    have hr₀ : r {φ} H₀ = 0 := hr.zero_of_entails hφ𝒟 H₀ hH₀ hent₀
    refine rjConseq_iff.mpr fun H hH ↦ ?_
    obtain ⟨hHmem, _, hmin⟩ := mem_maxh_iff.mp hH
    have hrH : r {φ} H = 0 := le_antisymm (hr₀ ▸ hmin H₀ hH₀ (by simp [hr₀])) zero_le
    rcases t_entails_or_neg_of_varSet_subset hHmem hvar with hpos | hneg
    · exact hpos
    · have hlt := hr.pos_of_entails_neg hφ𝒟 H hHmem (entails_neg_swap.mp hneg)
      rw [hrH] at hlt
      exact False.elim ((lt_self_iff_false 0).mp hlt)
  · push Not at hex
    have hTneg : PropForm.SemanticEntails {partitionTheory ℋ} φ.neg := by
      rw [PropForm.semanticEntails_iff]; intro v hv
      have hT := (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_singleton _)
      obtain ⟨H, ⟨hH, hvH⟩, _⟩ := (eval_partitionTheory_iff ℋ v).mp hT
      rcases t_entails_or_neg_of_varSet_subset hH hvar with hpos | hneg
      · exact False.elim (hex H hH hpos)
      · exact (PropForm.semanticEntails_iff.mp hneg) v (satisfies_pair hT hvH)
    exact rjConseq_of_maxh_eq_empty
      (maxh_eq_empty_iff.mpr fun H hH ↦ isBotInfinite_iff.mp hbot φ hφ𝒟 hTneg H hH) φ

private noncomputable def fin2PerturbedReject :
    Multiset (PropForm (Fin 2)) → Fin 2 → ℝ≥0∞ :=
  perturbTopAt (canonicalReject (Finset.univ : Finset (Fin 2)))
    (((PropForm.var 0).or (PropForm.var 1)) ::ₘ {PropForm.var 0}) 0

private lemma fin2_perturbed_counterexample_bundle :
    IsDegreeOfRejection ({0, 1} : Finset (Fin 2)) {0, 1} fin2PerturbedReject ∧
      IsBotInfinite ({0, 1} : Finset (Fin 2)) {0, 1} fin2PerturbedReject ∧
      MultisetIn (↑({0, 1} : Finset (Fin 2)) : Set (Fin 2)) {PropForm.var 0} ∧
      InLang (↑({0, 1} : Finset (Fin 2)) : Set (Fin 2)) ((PropForm.var 0).or (PropForm.var 1)) ∧
      rjConseq ({0, 1} : Finset (Fin 2)) fin2PerturbedReject
        {PropForm.var 0} ((PropForm.var 0).or (PropForm.var 1)) ∧
      rjConseq ({0, 1} : Finset (Fin 2)) fin2PerturbedReject {PropForm.var 0} (PropForm.var 0) ∧
      ¬ rjConseq ({0, 1} : Finset (Fin 2)) fin2PerturbedReject {PropForm.var 0} (PropForm.var 1) ∧
      ¬ rjConseq ({0, 1} : Finset (Fin 2)) fin2PerturbedReject {PropForm.var 0}
        ((PropForm.var 0).or (PropForm.var 1)).neg ∧
      rjConseq ({0, 1} : Finset (Fin 2)) fin2PerturbedReject
        (((PropForm.var 0).or (PropForm.var 1)) ::ₘ {PropForm.var 0}) (PropForm.var 1) ∧
      ¬ rjConseq ({0, 1} : Finset (Fin 2)) fin2PerturbedReject
        (((PropForm.var 0).or (PropForm.var 1)) ::ₘ {PropForm.var 0}) (PropForm.var 0) := by
  let Δ : Multiset (PropForm (Fin 2)) := {PropForm.var 0}
  let φ : PropForm (Fin 2) := (PropForm.var 0).or (PropForm.var 1)
  have hcard : 1 < (φ ::ₘ Δ).card := by simp [Δ]
  have hadd0 :=
    canonicalReject_isAdditiveDegreeOfRejection (Finset.univ : Finset (Fin 2)) Finset.univ
  have hr : IsDegreeOfRejection (Finset.univ : Finset (Fin 2)) Finset.univ fin2PerturbedReject :=
    @perturbTopAt_isDegreeOfRejection (Fin 2) Finset.univ Finset.univ
      (canonicalReject Finset.univ)
      (IsAdditiveDegreeOfRejection.toIsDegreeOfRejection _ _ _ (h := hadd0))
      (φ ::ₘ Δ) hcard 0
  have hbot : IsBotInfinite (Finset.univ : Finset (Fin 2)) Finset.univ fin2PerturbedReject :=
    perturbTopAt_isBotInfinite (canonicalReject_isBotInfinite Finset.univ Finset.univ) hcard 0
  have hv0_0 := canonicalReject_var_self (Finset.mem_univ (0 : Fin 2))
  have hv0_1 :=
    canonicalReject_var_ne (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ 1) (by decide)
  have hmaxΔ : maxh Finset.univ fin2PerturbedReject Δ = {0} := maxh_fin2_singleton _ Δ
    (by dsimp only [fin2PerturbedReject]; rw [perturbTopAt_singleton _ hcard 0]; exact hv0_0)
    (by dsimp only [fin2PerturbedReject]; rw [perturbTopAt_singleton _ hcard 0, hv0_1]; norm_num)
  have hΔ₀_1 : fin2PerturbedReject (φ ::ₘ Δ) 1 ≠ ⊤ := by
    have hr1 : fin2PerturbedReject (φ ::ₘ Δ) 1 = canonicalReject Finset.univ (φ ::ₘ Δ) 1 :=
      perturbTopAt_of_not _ fun hp ↦ absurd hp.2 (by decide)
    have hφ𝒟 :=
      inLang_or (inLang_var (Finset.mem_univ (0 : Fin 2))) (inLang_var (Finset.mem_univ 1))
    rw [hr1, canonicalReject_cons,
      hadd0.zero_of_entails hφ𝒟 1 (Finset.mem_univ 1) (fin2_or_entails 1), hv0_1, zero_add]
    exact ENNReal.one_ne_top
  have hmaxΔ₀ :=
    maxh_fin2_perturbed fin2PerturbedReject (φ ::ₘ Δ) (perturbTopAt_self _ (φ ::ₘ Δ) 0) hΔ₀_1
  rw [fin2_univ_eq]
  refine ⟨hr, hbot, multisetIn_singleton.mpr (inLang_var (Finset.mem_univ 0)),
    inLang_or (inLang_var (Finset.mem_univ 0)) (inLang_var (Finset.mem_univ 1)),
    rjConseq_iff.mpr fun H hH ↦ ?_, rjConseq_iff.mpr fun H hH ↦ ?_,
    fun hcon ↦ not_entails_var_of_ne (Finset.mem_univ 0) (by decide : (0 : Fin 2) ≠ 1)
      (rjConseq_iff.mp hcon 0 (by rw [hmaxΔ]; exact Finset.mem_singleton_self 0)),
    fun hcon ↦ ?_, rjConseq_iff.mpr fun H hH ↦ ?_,
    fun hcon ↦ not_entails_var_of_ne (Finset.mem_univ 1) (by decide : (1 : Fin 2) ≠ 0)
      (rjConseq_iff.mp hcon 1 (by rw [hmaxΔ₀]; exact Finset.mem_singleton_self 1))⟩
  · rw [hmaxΔ, Finset.mem_singleton] at hH; rw [hH]; exact fin2_or_entails 0
  · rw [hmaxΔ, Finset.mem_singleton] at hH; rw [hH]; exact entails_var_self _ 0
  · have hv := (PropForm.semanticEntails_iff.mp
      (rjConseq_iff.mp hcon 0 (by rw [hmaxΔ]; exact Finset.mem_singleton_self 0)))
      (hypValuation 0) (satisfiesTheory_hypValuation (Finset.mem_univ 0))
    simp at hv
  · rw [hmaxΔ₀, Finset.mem_singleton] at hH; rw [hH]; exact entails_var_self _ 1

/-- The cut rule `(CUT)` fails under `IsDegreeOfRejection` together with `IsBotInfinite` on
`ℋ = 𝒟 = {0, 1} : Finset (Fin 2)`. -/
theorem exists_isDegreeOfRejection_not_cut :
    ∃ (ℋ 𝒟 : Finset (Fin 2)) (r : Multiset (PropForm (Fin 2)) → Fin 2 → ℝ≥0∞)
      (Δ : Multiset (PropForm (Fin 2))) (φ ψ : PropForm (Fin 2)),
      ℋ = {0, 1} ∧ 𝒟 = {0, 1} ∧ IsDegreeOfRejection ℋ 𝒟 r ∧ IsBotInfinite ℋ 𝒟 r ∧
      MultisetIn ↑𝒟 Δ ∧ InLang ↑𝒟 φ ∧ InLang ↑ℋ φ ∧ InLang ↑ℋ ψ ∧
      rjConseq ℋ r (φ ::ₘ Δ) ψ ∧ rjConseq ℋ r Δ φ ∧ ¬ rjConseq ℋ r Δ ψ := by
  obtain ⟨hr, hbot, hΔ, hφ, hΔφ, _, hnotΔ1, _, hcons1, _⟩ := fin2_perturbed_counterexample_bundle
  exact ⟨{0, 1}, {0, 1}, fin2PerturbedReject, {PropForm.var 0},
    (PropForm.var 0).or (PropForm.var 1), PropForm.var 1, rfl, rfl,
    hr, hbot, hΔ, hφ, hφ, inLang_var (by simp), hcons1, hΔφ, hnotΔ1⟩

/-- Rational monotonicity `(RMO)` fails under `IsDegreeOfRejection` together with `IsBotInfinite`
on `ℋ = 𝒟 = {0, 1} : Finset (Fin 2)`. -/
theorem exists_isDegreeOfRejection_not_rmo :
    ∃ (ℋ 𝒟 : Finset (Fin 2)) (r : Multiset (PropForm (Fin 2)) → Fin 2 → ℝ≥0∞)
      (Δ : Multiset (PropForm (Fin 2))) (φ ψ : PropForm (Fin 2)),
      ℋ = {0, 1} ∧ 𝒟 = {0, 1} ∧ IsDegreeOfRejection ℋ 𝒟 r ∧ IsBotInfinite ℋ 𝒟 r ∧
      MultisetIn ↑𝒟 Δ ∧ InLang ↑𝒟 φ ∧ InLang ↑ℋ φ ∧ InLang ↑ℋ ψ ∧
      rjConseq ℋ r Δ ψ ∧ ¬ rjConseq ℋ r Δ φ.neg ∧ ¬ rjConseq ℋ r (φ ::ₘ Δ) ψ := by
  obtain ⟨hr, hbot, hΔ, hφ, _, hΔ0, _, hnotΔneg, _, hnotcons0⟩ :=
    fin2_perturbed_counterexample_bundle
  exact ⟨{0, 1}, {0, 1}, fin2PerturbedReject, {PropForm.var 0},
    (PropForm.var 0).or (PropForm.var 1), PropForm.var 0, rfl, rfl,
    hr, hbot, hΔ, hφ, hφ, inLang_var (by simp), hΔ0, hnotΔneg, hnotcons0⟩

/-- Cautious monotonicity `(CMO)` fails under `IsDegreeOfRejection` together with `IsBotInfinite`
on `ℋ = 𝒟 = {0, 1} : Finset (Fin 2)`. -/
theorem exists_isDegreeOfRejection_not_cmo :
    ∃ (ℋ 𝒟 : Finset (Fin 2)) (r : Multiset (PropForm (Fin 2)) → Fin 2 → ℝ≥0∞)
      (Δ : Multiset (PropForm (Fin 2))) (φ ψ : PropForm (Fin 2)),
      ℋ = {0, 1} ∧ 𝒟 = {0, 1} ∧ IsDegreeOfRejection ℋ 𝒟 r ∧ IsBotInfinite ℋ 𝒟 r ∧
      MultisetIn ↑𝒟 Δ ∧ InLang ↑𝒟 φ ∧ InLang ↑ℋ φ ∧ InLang ↑ℋ ψ ∧
      rjConseq ℋ r Δ ψ ∧ rjConseq ℋ r Δ φ ∧ ¬ rjConseq ℋ r (φ ::ₘ Δ) ψ := by
  obtain ⟨hr, hbot, hΔ, hφ, hΔφ, hΔ0, _, _, _, hnotcons0⟩ := fin2_perturbed_counterexample_bundle
  exact ⟨{0, 1}, {0, 1}, fin2PerturbedReject, {PropForm.var 0},
    (PropForm.var 0).or (PropForm.var 1), PropForm.var 0, rfl, rfl,
    hr, hbot, hΔ, hφ, hφ, inLang_var (by simp), hΔ0, hΔφ, hnotcons0⟩

private lemma add_sum_cons {ℋ 𝒟 : Finset α}
    (r : Multiset (PropForm α) → α → ℝ≥0∞) [hr : IsAdditiveDegreeOfRejection ℋ 𝒟 r]
    {Δ : Multiset (PropForm α)} {φ : PropForm α} (hΔ : MultisetIn ↑𝒟 Δ) (hφ𝒟 : InLang ↑𝒟 φ)
    {H : α} (hH : H ∈ ℋ) : r (φ ::ₘ Δ) H = r {φ} H + r Δ H := by
  rw [hr.sum_eq (φ ::ₘ Δ) (multisetIn_cons.mpr ⟨hφ𝒟, hΔ⟩) H hH, Multiset.map_cons,
    Multiset.sum_cons, hr.sum_eq Δ hΔ H hH]

private lemma add_sum_cons_zero {ℋ 𝒟 : Finset α}
    (r : Multiset (PropForm α) → α → ℝ≥0∞) [hr : IsAdditiveDegreeOfRejection ℋ 𝒟 r]
    {Δ : Multiset (PropForm α)} {φ : PropForm α} (hΔ : MultisetIn ↑𝒟 Δ) (hφ𝒟 : InLang ↑𝒟 φ)
    {H : α} (hH : H ∈ ℋ) (hent : PropForm.SemanticEntails {partitionTheory ℋ, .var H} φ) :
    r (φ ::ₘ Δ) H = r Δ H := by
  rw [add_sum_cons r hΔ hφ𝒟 hH, hr.zero_of_entails hφ𝒟 H hH hent, zero_add]

private lemma maxh_cons_subset_of_entails {ℋ 𝒟 : Finset α}
    (r : Multiset (PropForm α) → α → ℝ≥0∞) [IsAdditiveDegreeOfRejection ℋ 𝒟 r]
    {Δ : Multiset (PropForm α)} {φ : PropForm α} (hΔ : MultisetIn ↑𝒟 Δ) (hφ𝒟 : InLang ↑𝒟 φ)
    {H' : α} (hH'max : H' ∈ maxh ℋ r Δ)
    (hH'φ : PropForm.SemanticEntails {partitionTheory ℋ, .var H'} φ) :
    maxh ℋ r (φ ::ₘ Δ) ⊆ maxh ℋ r Δ := fun H hH ↦ by
  obtain ⟨hH'mem, hH'ne, hH'min⟩ := mem_maxh_iff.mp hH'max
  obtain ⟨hHmem, hHne, hHmin⟩ := mem_maxh_iff.mp hH
  have haddH' := add_sum_cons_zero r hΔ hφ𝒟 hH'mem hH'φ
  have haddH := add_sum_cons r hΔ hφ𝒟 hHmem
  have hΔHne : r Δ H ≠ ⊤ := fun htop ↦ hHne (by simp [haddH, htop])
  have hΔle : r Δ H ≤ r Δ H' := le_add_self.trans
    (haddH.symm ▸ (hHmin H' hH'mem (haddH' ▸ hH'ne)).trans haddH'.le)
  exact mem_maxh_iff.mpr ⟨hHmem, hΔHne, fun H'' hH'' hne'' ↦ hΔle.trans (hH'min H'' hH'' hne'')⟩

/-- Repaired rational monotonicity `(RMO)` under `IsAdditiveDegreeOfRejection`. -/
theorem rj_rmo_repaired (ℋ 𝒟 : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    [IsAdditiveDegreeOfRejection ℋ 𝒟 r] {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hΔ : MultisetIn ↑𝒟 Δ) (hφ𝒟 : InLang ↑𝒟 φ) (hφℋ : InLang ↑ℋ φ)
    (h₁ : rjConseq ℋ r Δ ψ) (h₂ : ¬ rjConseq ℋ r Δ φ.neg) :
    rjConseq ℋ r (φ ::ₘ Δ) ψ := by
  have ⟨H', hH'max, hnotneg⟩ : ∃ H' ∈ maxh ℋ r Δ,
      ¬ PropForm.SemanticEntails {partitionTheory ℋ, .var H'} φ.neg := by
    by_contra hnot; push Not at hnot; exact h₂ (rjConseq_iff.mpr hnot)
  have hH'φ := (t_entails_or_neg_of_varSet_subset (mem_maxh_iff.mp hH'max).1
    (inLang_iff.mp hφℋ).1).resolve_right hnotneg
  exact rjConseq_iff.mpr fun H hH ↦
    rjConseq_iff.mp h₁ H (maxh_cons_subset_of_entails r hΔ hφ𝒟 hH'max hH'φ hH)

/-- Repaired cut rule `(CUT)` under `IsAdditiveDegreeOfRejection`. -/
theorem rj_cut_repaired (ℋ 𝒟 : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    [IsAdditiveDegreeOfRejection ℋ 𝒟 r] {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hΔ : MultisetIn ↑𝒟 Δ) (hφ𝒟 : InLang ↑𝒟 φ)
    (h₁ : rjConseq ℋ r (φ ::ₘ Δ) ψ) (h₂ : rjConseq ℋ r Δ φ) :
    rjConseq ℋ r Δ ψ := by
  refine rjConseq_iff.mpr fun H hH ↦ ?_
  obtain ⟨hHmem, hHne, hHmin⟩ := mem_maxh_iff.mp hH
  have haddH := add_sum_cons_zero r hΔ hφ𝒟 hHmem (rjConseq_iff.mp h₂ H hH)
  refine rjConseq_iff.mp h₁ H (mem_maxh_iff.mpr ⟨hHmem, haddH ▸ hHne, fun H' hH' hne' ↦ ?_⟩)
  have haddH' := add_sum_cons r hΔ hφ𝒟 hH'
  exact haddH.le.trans ((hHmin H' hH' fun htop ↦ hne' (by simp [haddH', htop])).trans
    (le_add_self.trans haddH'.symm.le))

/-- Repaired cautious monotonicity `(CMO)` under `IsAdditiveDegreeOfRejection`. -/
theorem rj_cmo_repaired (ℋ 𝒟 : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    [IsAdditiveDegreeOfRejection ℋ 𝒟 r] {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hΔ : MultisetIn ↑𝒟 Δ) (hφ𝒟 : InLang ↑𝒟 φ)
    (h₁ : rjConseq ℋ r Δ ψ) (h₂ : rjConseq ℋ r Δ φ) :
    rjConseq ℋ r (φ ::ₘ Δ) ψ := by
  refine rjConseq_iff.mpr fun H hH ↦ ?_
  obtain ⟨hHmem, hHne, _⟩ := mem_maxh_iff.mp hH
  have hΔHne : r Δ H ≠ ⊤ := fun htop ↦ hHne (by simp [add_sum_cons r hΔ hφ𝒟 hHmem, htop])
  obtain ⟨H', hH'max⟩ :=
    exists_mem_maxh_of_finHyp_nonempty ⟨H, mem_finHyp_iff.mpr ⟨hHmem, hΔHne⟩⟩
  exact rjConseq_iff.mp h₁ H
    (maxh_cons_subset_of_entails r hΔ hφ𝒟 hH'max (rjConseq_iff.mp h₂ H' hH'max) hH)

/-- Repaired additional rules `(REF)`, `(RMO)`, `(CUT)`, and `(CMO)` under
`IsAdditiveDegreeOfRejection` and `IsBotInfinite`, paired with a reflexivity instance from
`hne : ({φ | InLang ↑𝒟 φ} ∩ {φ | InLang ↑ℋ φ}).Nonempty`. -/
theorem rj_satisfies_addRules_repaired (ℋ 𝒟 : Finset α)
    (r : Multiset (PropForm α) → α → ℝ≥0∞) [IsAdditiveDegreeOfRejection ℋ 𝒟 r]
    (hbot : IsBotInfinite ℋ 𝒟 r)
    (hne : ({φ | InLang (↑𝒟 : Set α) φ} ∩ {φ | InLang (↑ℋ : Set α) φ}).Nonempty) :
    (∃ φ ∈ {φ | InLang (↑𝒟 : Set α) φ} ∩ {φ | InLang (↑ℋ : Set α) φ}, rjConseq ℋ r {φ} φ) ∧
    (∀ {φ : PropForm α}, InLang ↑𝒟 φ → InLang ↑ℋ φ → rjConseq ℋ r {φ} φ) ∧
    (∀ {Δ : Multiset (PropForm α)} {φ ψ : PropForm α},
      MultisetIn ↑𝒟 Δ → InLang ↑𝒟 φ → InLang ↑ℋ φ →
      rjConseq ℋ r Δ ψ → ¬ rjConseq ℋ r Δ φ.neg → rjConseq ℋ r (φ ::ₘ Δ) ψ) ∧
    (∀ {Δ : Multiset (PropForm α)} {φ ψ : PropForm α},
      MultisetIn ↑𝒟 Δ → InLang ↑𝒟 φ →
      rjConseq ℋ r (φ ::ₘ Δ) ψ → rjConseq ℋ r Δ φ → rjConseq ℋ r Δ ψ) ∧
    (∀ {Δ : Multiset (PropForm α)} {φ ψ : PropForm α},
      MultisetIn ↑𝒟 Δ → InLang ↑𝒟 φ →
      rjConseq ℋ r Δ ψ → rjConseq ℋ r Δ φ → rjConseq ℋ r (φ ::ₘ Δ) ψ) :=
  let ⟨φ₀, hφ₀𝒟, hφ₀ℋ⟩ := hne
  ⟨⟨φ₀, ⟨hφ₀𝒟, hφ₀ℋ⟩, rj_ref ℋ 𝒟 r hbot hφ₀𝒟 hφ₀ℋ⟩,
   fun hφ𝒟 hφℋ ↦ rj_ref ℋ 𝒟 r hbot hφ𝒟 hφℋ,
   fun hΔ hφ𝒟 hφℋ h₁ h₂ ↦ rj_rmo_repaired ℋ 𝒟 r hΔ hφ𝒟 hφℋ h₁ h₂,
   fun hΔ hφ𝒟 h₁ h₂ ↦ rj_cut_repaired ℋ 𝒟 r hΔ hφ𝒟 h₁ h₂,
   fun hΔ hφ𝒟 h₁ h₂ ↦ rj_cmo_repaired ℋ 𝒟 r hΔ hφ𝒟 h₁ h₂⟩

/-- Supraclassicality of blueprint RJ-consequence: for `φ` in `InLang ↑𝒟` and `InLang ↑ℋ`,
if `{φ} ⊨ ψ` then `rjConseq ℋ r {φ} ψ`. -/
theorem rj_supraclassical (ℋ 𝒟 : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    [IsDegreeOfRejection ℋ 𝒟 r] (hbot : IsBotInfinite ℋ 𝒟 r)
    {φ ψ : PropForm α} (hφ𝒟 : InLang ↑𝒟 φ) (hφℋ : InLang ↑ℋ φ)
    (hφψ : PropForm.SemanticEntails {φ} ψ) : rjConseq ℋ r {φ} ψ :=
  rj_rwe (rj_ref ℋ 𝒟 r hbot hφ𝒟 hφℋ) hφψ

end AdditionalRulesAndSupraclassicality

section IntendedDomainModel

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  match i with
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl) | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma fin3_univ_eq : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by
  ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp

private lemma fin3_mem (i : Fin 3) : i ∈ ({0, 1, 2} : Finset (Fin 3)) := by
  rw [fin3_univ_eq]; exact Finset.mem_univ i

private lemma fin3_canonicalReject_neg_self (i : Fin 3) :
    canonicalReject ({0, 1, 2} : Finset (Fin 3)) {(PropForm.var i).neg} i = 1 := by
  classical
  let j : Fin 3 := if i = 0 then 1 else 0
  have hji : j ≠ i := by rcases fin3_cases i with rfl | rfl | rfl <;> simp [j]
  have hnb := not_entails_neg_of_entails (fin3_mem j)
    (t_entails_neg_of_ne (fin3_mem j) (fin3_mem i) hji)
  have hne_self : ¬ PropForm.SemanticEntails
      {partitionTheory ({0, 1, 2} : Finset (Fin 3)), PropForm.var i} (PropForm.var i).neg :=
    fun h ↦ by
      have hv := (PropForm.semanticEntails_iff.mp h) (hypValuation i)
        (satisfiesTheory_hypValuation (fin3_mem i))
      simp at hv
  rw [canonicalReject_singleton]; simp only [hnb, hne_self, ↓reduceIte]

private lemma fin3_canonicalReject_neg_ne (i j : Fin 3) (hne : i ≠ j) :
    canonicalReject ({0, 1, 2} : Finset (Fin 3)) {(PropForm.var i).neg} j = 0 :=
  (canonicalReject_isAdditiveDegreeOfRejection
    ({0, 1, 2} : Finset (Fin 3)) {0, 1, 2}).zero_of_entails
    (inLang_neg (inLang_var (fin3_mem i))) j (fin3_mem j)
    (t_entails_neg_of_ne (fin3_mem j) (fin3_mem i) hne.symm)

/-- Concrete three-hypothesis model on `Fin 3` with `ℋ = {0, 1, 2}` and strict data subalphabet
`𝒟 = {0, 1}`: `canonicalReject ℋ` satisfies `IsAdditiveDegreeOfRejection ℋ 𝒟` and
`IsBotInfinite ℋ 𝒟`, eliminates falsified hypotheses under negative data in `𝒟`, infers the
remaining disjunctive or third hypothesis `2 ∈ ℋ \ 𝒟`, and refutes unentailed alternatives. -/
theorem fin3_intended_domain_witness :
    let ℋ : Finset (Fin 3) := {0, 1, 2}
    let 𝒟 : Finset (Fin 3) := {0, 1}
    let r := canonicalReject ℋ
    IsAdditiveDegreeOfRejection ℋ 𝒟 r ∧
    IsBotInfinite ℋ 𝒟 r ∧
    MultisetIn (↑𝒟 : Set (Fin 3)) {(PropForm.var 0).neg, (PropForm.var 1).neg} ∧
    rjConseq ℋ r {(PropForm.var 0).neg} ((PropForm.var 1).or (PropForm.var 2)) ∧
    ¬ rjConseq ℋ r {(PropForm.var 0).neg} (PropForm.var 1) ∧
    rjConseq ℋ r {(PropForm.var 0).neg, (PropForm.var 1).neg} (PropForm.var 2) ∧
    ¬ rjConseq ℋ r {(PropForm.var 0).neg, (PropForm.var 1).neg} (PropForm.var 0) := by
  let ℋ : Finset (Fin 3) := {0, 1, 2}
  let 𝒟 : Finset (Fin 3) := {0, 1}
  let r := canonicalReject ℋ
  let Δ₂ : Multiset (PropForm (Fin 3)) := {(PropForm.var 0).neg, (PropForm.var 1).neg}
  have hΔ𝒟 : MultisetIn (↑𝒟 : Set (Fin 3)) Δ₂ := multisetIn_cons.mpr
    ⟨inLang_neg (inLang_var (by simp [𝒟])),
     multisetIn_singleton.mpr (inLang_neg (inLang_var (by simp [𝒟])))⟩
  have hr0_0 : r {(PropForm.var 0).neg} 0 = 1 := fin3_canonicalReject_neg_self 0
  have hr0_1 : r {(PropForm.var 0).neg} 1 = 0 := fin3_canonicalReject_neg_ne 0 1 (by decide)
  have hr0_2 : r {(PropForm.var 0).neg} 2 = 0 := fin3_canonicalReject_neg_ne 0 2 (by decide)
  have hr1_0 : r {(PropForm.var 1).neg} 0 = 0 := fin3_canonicalReject_neg_ne 1 0 (by decide)
  have hr1_1 : r {(PropForm.var 1).neg} 1 = 1 := fin3_canonicalReject_neg_self 1
  have hr1_2 : r {(PropForm.var 1).neg} 2 = 0 := fin3_canonicalReject_neg_ne 1 2 (by decide)
  have hmax_neg0 : maxh ℋ r {(PropForm.var 0).neg} = {1, 2} := by
    ext H; rw [mem_maxh_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, hmin⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · rcases fin3_cases H with rfl | rfl | rfl
      · have hle := hmin 1 (fin3_mem 1) (by simp [hr0_1])
        rw [hr0_0, hr0_1] at hle; exact False.elim (not_le_of_gt zero_lt_one hle)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hEq with rfl | rfl
      · exact ⟨fin3_mem 1, by simp [hr0_1], fun _ _ _ ↦ by simp [hr0_1]⟩
      · exact ⟨fin3_mem 2, by simp [hr0_2], fun _ _ _ ↦ by simp [hr0_2]⟩
  have hsum : ∀ i : Fin 3, r Δ₂ i = r {(PropForm.var 0).neg} i + r {(PropForm.var 1).neg} i :=
    fun i ↦ by dsimp only [r, Δ₂]; rw [Multiset.insert_eq_cons, canonicalReject_cons]
  have hsum0 : r Δ₂ 0 = 1 := by rw [hsum 0, hr0_0, hr1_0, add_zero]
  have hsum1 : r Δ₂ 1 = 1 := by rw [hsum 1, hr0_1, hr1_1, zero_add]
  have hsum2 : r Δ₂ 2 = 0 := by rw [hsum 2, hr0_2, hr1_2, add_zero]
  have h2_mem : (2 : Fin 3) ∈ maxh ℋ r Δ₂ :=
    mem_maxh_iff.mpr ⟨fin3_mem 2, by simp [hsum2], fun _ _ _ ↦ by simp [hsum2]⟩
  have hmax_both : maxh ℋ r Δ₂ = {2} := by
    ext H; rw [mem_maxh_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, hmin⟩ ↦ ?_, fun hEq ↦ hEq ▸ mem_maxh_iff.mp h2_mem⟩
    rcases fin3_cases H with rfl | rfl | rfl
    · have hle := hmin 2 (fin3_mem 2) (by simp [hsum2])
      rw [hsum0, hsum2] at hle; exact False.elim (not_le_of_gt zero_lt_one hle)
    · have hle := hmin 2 (fin3_mem 2) (by simp [hsum2])
      rw [hsum1, hsum2] at hle; exact False.elim (not_le_of_gt zero_lt_one hle)
    · rfl
  refine ⟨canonicalReject_isAdditiveDegreeOfRejection ℋ 𝒟, canonicalReject_isBotInfinite ℋ 𝒟,
    hΔ𝒟, ?_, ?_, ?_, ?_⟩
  · refine rjConseq_iff.mpr fun H hH ↦ PropForm.semanticEntails_iff.mpr fun v hv ↦ ?_
    rw [hmax_neg0, Finset.mem_insert, Finset.mem_singleton] at hH
    have hvH := (PropForm.satisfiesTheory_iff.mp hv) (.var H)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [PropForm.eval_or, PropForm.eval_var, PropForm.eval_var, Bool.or_eq_true]
    exact hH.elim (fun h1 ↦ Or.inl (h1 ▸ hvH)) (fun h2 ↦ Or.inr (h2 ▸ hvH))
  · exact fun hcon ↦ not_entails_var_of_ne (fin3_mem 2) (by decide)
      (rjConseq_iff.mp hcon 2 (by rw [hmax_neg0]; simp))
  · refine rjConseq_iff.mpr fun H hH ↦ ?_
    rw [hmax_both, Finset.mem_singleton] at hH; rw [hH]; exact entails_var_self _ 2
  · exact fun hcon ↦ not_entails_var_of_ne (fin3_mem 2) (by decide)
      (rjConseq_iff.mp hcon 2 h2_mem)

end IntendedDomainModel

end Papers.arxiv_2408_12346
