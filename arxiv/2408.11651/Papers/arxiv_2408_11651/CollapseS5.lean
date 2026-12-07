module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Dietrich Kuske,
   Christian Schwarz, "Boolean basis, formula size, and number of modal operators",
   arXiv:2408.11651, https://arxiv.org/abs/2408.11651v4, DOI:
   https://doi.org/10.46298/lmcs-21(3:10)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11651.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FinCases

/-!
# $\mathrm{S5}$ Formula Balancing and Succinctness Collapse

Counterexample to the odd-norm half-leaf split claim in the proof of Lemma 4.5, the repaired
balanced-tree split and modal-scope decomposition, logarithmic-depth formula balancing over
`classS5` and `PropBasisFormula`, and polynomial translation from `extDeMorganBasis` into
`deMorganBasis` over `classS5`, formalized under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2408_11651.not_exists_half_leaf_split_three`: `m = 3` counterexample showing
  that a split `φ = α(β)` with `‖β‖ > 3 / 2` and binary children `‖βᵢ‖ ≤ 3 / 2` cannot also
  satisfy `‖α‖ ≤ 3 / 2`.
* `Papers.arxiv_2408_11651.exists_balanced_leaf_split`: repaired leaf-balancing split over
  `Option W` with `2 * ‖α‖ ≤ ‖φ‖ + 1`, `‖φ‖ < 2 * ‖β‖`, and `2 * ‖βᵢ‖ ≤ ‖φ‖`.
* `Papers.arxiv_2408_11651.exists_balanced_classS5_pow`,
  `Papers.arxiv_2408_11651.exists_balanced_classS5`,
  `Papers.arxiv_2408_11651.exists_balanced_propBasis`: $\mathrm{S5}$ and propositional
  formula balancing (`depth ≤ 8 * (1 + log₂ ‖φ‖)`).
* `Papers.arxiv_2408_11651.hasKappaTranslations_extDeMorgan_deMorgan_classS5`,
  `Papers.arxiv_2408_11651.hasPolyTranslations_extDeMorgan_deMorgan_classS5`: polynomial
  (`2 ^ 25 * n ^ 24`) translation from `ML[extDeMorganBasis]` into `ML[deMorganBasis]` over
  `classS5`.

## Source correspondence
* `final.tex` (`arXiv:2408.11651v4`), Section 4.2 (`Just one
  succinctness class`, lines 2227–2488): Lemma 4.5, Remark 4.6, and Lemma 4.7.

## Formalization Notes
* In the proof of Lemma 4.5 (`final.tex`, lines 2321–2330 and 2344–2346, `arXiv:2408.11651v4`),
  the inequality `‖α‖ < m / 2 + 1` is rounded down to `‖α‖ ≤ m / 2` for every `m ≥ 2`. For
  `m = 3` (`φ = (p₁ ∧ p₂) ∧ p₃`), `‖β₁‖, ‖β₂‖ ≤ 3 / 2` forces `‖β‖ = 2` and `‖α‖ = 2 > 3 / 2`
  (`not_exists_half_leaf_split_three`). Using the true bound `2 * ‖α‖ ≤ m + 1` together with an
  explicit inductive invariant for `1 ≤ m ≤ 5` and `(m + 1) ^ 8 ≤ 4 * m ^ 8` for `m ≥ 6` yields
  the stated bound `d(φ') ≤ 8 * (1 + log₂ ‖φ‖)`.
-/

public section

universe w u

namespace Papers.arxiv_2408_11651

open BooleanOp PointedKripke

private abbrev dmExt {f : BooleanOp} (hf : f ∈ deMorganBasis) : f ∈ extDeMorganBasis :=
  deMorganBasis_subset_extDeMorganBasis hf
private abbrev negExt : neg ∈ extDeMorganBasis := dmExt neg_mem_deMorganBasis
private abbrev conjExt : conj ∈ extDeMorganBasis := dmExt conj_mem_deMorganBasis
private abbrev disjExt : disj ∈ extDeMorganBasis := dmExt disj_mem_deMorganBasis
private abbrev verumExt : verum ∈ extDeMorganBasis := dmExt verum_mem_deMorganBasis
private abbrev falsumExt : falsum ∈ extDeMorganBasis := dmExt falsum_mem_deMorganBasis

/-! ### Odd-Norm Split Counterexample (Erratum in Proof of Lemma 4.5) -/

/-- Counterexample for `final.tex:2321–2330, 2344–2346` (`m = 3`): for `φ = (p₁ ∧ p₂) ∧ p₃`, no
single-occurrence split `φ = α[x := β]` with `‖β‖ = ‖β₁‖ + ‖β₂‖ > 3 / 2` and
`‖β₁‖, ‖β₂‖ ≤ 3 / 2` can also satisfy `‖α‖ ≤ 3 / 2`. -/
theorem not_exists_half_leaf_split_three {V : Type u} (p₁ p₂ p₃ : V) :
    let φ : ModalBasisFormula extDeMorganBasis V :=
      .conj (deMorganBasis_subset_extDeMorganBasis conj_mem_deMorganBasis)
        (.conj (deMorganBasis_subset_extDeMorganBasis conj_mem_deMorganBasis)
          (.var p₁) (.var p₂))
        (.var p₃)
    ¬ ∃ (x : V) (α β β₁ β₂ : ModalBasisFormula extDeMorganBasis V) (f : BooleanOp),
        f ∈ ({conj, disj, biimp} : Set BooleanOp) ∧
        α.varCount x = 1 ∧ α.substSingle x β = φ ∧
        2 * α.leafCount ≤ φ.leafCount ∧ φ.leafCount < 2 * β.leafCount ∧
        β.leafCount = β₁.leafCount + β₂.leafCount ∧
        2 * β₁.leafCount ≤ φ.leafCount ∧ 2 * β₂.leafCount ≤ φ.leafCount := by
  intro φ ⟨x, α, β, β₁, β₂, _, _, hx, hsub, hα, hβ, hβsum, hβ₁, hβ₂⟩
  have hleaf : φ.leafCount = 3 := by simp [φ]
  have hsum := ModalBasisFormula.leafCount_substSingle_eq hx β
  rw [hsub, hleaf] at hsum; omega

/-! ### Repaired Balanced-Tree Split and Modal-Scope Decomposition -/

private lemma varCount_mapVar_some_none {F : Set BooleanOp} {W : Type u}
    (φ : ModalBasisFormula F W) : (φ.mapVar (some : W → Option W)).varCount none = 0 := by
  rw [ModalBasisFormula.varCount_eq_zero_iff, ModalBasisFormula.vars_mapVar]
  rintro ⟨_, _, h⟩; exact Option.some_ne_none _ h

private lemma bindVar_option_elim_mapVar_some {F : Set BooleanOp} {W : Type u}
    (β φ : ModalBasisFormula F W) :
    (φ.mapVar (some : W → Option W)).bindVar (fun r ↦ r.elim β .var) = φ := by
  rw [← ModalBasisFormula.bindVar_eq_mapVar, ModalBasisFormula.bindVar_comp]
  exact ModalBasisFormula.bindVar_var_left φ

private def SplitGoal {W : Type u} (M : ℕ) (ψ : ModalBasisFormula extDeMorganBasis W) : Prop :=
  ∃ (α : ModalBasisFormula extDeMorganBasis (Option W))
    (β β₁ β₂ : ModalBasisFormula extDeMorganBasis W),
    ((∃ h, β = .conj h β₁ β₂) ∨ (∃ h, β = .disj h β₁ β₂) ∨ (∃ h, β = .biimp h β₁ β₂)) ∧
    α.varCount none = 1 ∧ α.bindVar (fun r ↦ r.elim β .var) = ψ ∧
    M < 2 * β.leafCount ∧ 2 * β₁.leafCount ≤ M ∧ 2 * β₂.leafCount ≤ M ∧
    α.leafCount + β.leafCount = ψ.leafCount + 1 ∧
    (ψ.diaCount = 0 → α.diaCount = 0 ∧ β₁.diaCount = 0 ∧ β₂.diaCount = 0)

private lemma sum_fin_two_eq {n : ℕ} (hn : n = 2) {j k : Fin n} (hjk : j ≠ k) (g : Fin n → ℕ) :
    (∑ i, g i) = g j + g k := by
  have heq : (Finset.univ : Finset (Fin n)) = {j, k} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      true_iff]; omega
  rw [heq, Finset.sum_insert (by simp [hjk]), Finset.sum_singleton]

private lemma splitGoal_binary {W : Type u} (M : ℕ) {f : BooleanOp} (hf : f ∈ extDeMorganBasis)
    (har : f.arity = 2) (a : Fin f.arity → ModalBasisFormula extDeMorganBasis W)
    (hbin : (∃ h, ModalBasisFormula.app f hf a = .conj h (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)) ∨
      (∃ h, ModalBasisFormula.app f hf a = .disj h (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)) ∨
      (∃ h, ModalBasisFormula.app f hf a = .biimp h (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)))
    (hψM : M < 2 * (ModalBasisFormula.app f hf a).leafCount)
    (ih₀ : M < 2 * (a ⟨0, by omega⟩).leafCount → SplitGoal M (a ⟨0, by omega⟩))
    (ih₁ : M < 2 * (a ⟨1, by omega⟩).leafCount → SplitGoal M (a ⟨1, by omega⟩)) :
    SplitGoal M (ModalBasisFormula.app f hf a) := by
  let i₀ : Fin f.arity := ⟨0, by omega⟩; let i₁ : Fin f.arity := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  have hleaf_eq : (ModalBasisFormula.app f hf a).leafCount = (a i₀).leafCount + (a i₁).leafCount :=
    by rw [ModalBasisFormula.leafCount_app, ite_eq_right_iff.mpr fun h0 ↦ by omega,
      sum_fin_two_eq har hij]
  have hdia_eq : (ModalBasisFormula.app f hf a).diaCount = (a i₀).diaCount + (a i₁).diaCount :=
    sum_fin_two_eq har hij _
  by_cases h01 : 2 * (a i₀).leafCount ≤ M ∧ 2 * (a i₁).leafCount ≤ M
  · refine ⟨.var none, .app f hf a, a i₀, a i₁, hbin, by simp, rfl, hψM, h01.1, h01.2,
      by simp [Nat.add_comm], fun h0 ↦ ?_⟩
    rw [hdia_eq, Nat.add_eq_zero_iff] at h0; exact ⟨rfl, h0⟩
  · have hstep : ∀ (j k : Fin f.arity), j ≠ k → M < 2 * (a j).leafCount → SplitGoal M (a j) →
        SplitGoal M (ModalBasisFormula.app f hf a) := by
      intro j k hjk _ hsplit
      classical
      obtain ⟨α₀, β, β₁, β₂, hβop, hvc, hbind, hβM, hβ₁M, hβ₂M, hleaf, hdia⟩ := hsplit
      let args : Fin f.arity → ModalBasisFormula extDeMorganBasis (Option W) :=
        fun i ↦ if i = j then α₀ else (a i).mapVar some
      have hvc_arg : args j = α₀ := by simp [args]
      have hvc_oth : args k = (a k).mapVar some := by simp [args, hjk.symm]
      refine ⟨.app f hf args, β, β₁, β₂, hβop, ?_, ?_, hβM, hβ₁M, hβ₂M, ?_, fun hd ↦ ?_⟩
      · rw [ModalBasisFormula.varCount_app, sum_fin_two_eq har hjk, hvc_arg, hvc_oth,
          varCount_mapVar_some_none, hvc, Nat.add_zero]
      · rw [ModalBasisFormula.bindVar_app]; congr 1; funext i
        rcases (by omega : i = j ∨ i = k) with rfl | rfl
        · rw [hvc_arg, hbind]
        · rw [hvc_oth, bindVar_option_elim_mapVar_some]
      · rw [ModalBasisFormula.leafCount_app, ite_eq_right_iff.mpr fun h0 ↦ by omega,
          sum_fin_two_eq har hjk, hvc_arg, hvc_oth, ModalBasisFormula.leafCount_mapVar,
          ModalBasisFormula.leafCount_app, ite_eq_right_iff.mpr fun h0 ↦ by omega,
          sum_fin_two_eq har hjk]
        omega
      · rw [ModalBasisFormula.diaCount_app, sum_fin_two_eq har hjk, Nat.add_eq_zero_iff] at hd
        obtain ⟨hd0, hd1, hd2⟩ := hdia hd.1
        refine ⟨?_, hd1, hd2⟩
        rw [ModalBasisFormula.diaCount_app, sum_fin_two_eq har hjk, hvc_arg, hvc_oth,
          ModalBasisFormula.diaCount_mapVar, hd0, hd.2]
    by_cases h0 : M < 2 * (a i₀).leafCount
    · exact hstep i₀ i₁ hij h0 (ih₀ h0)
    · have h1 : M < 2 * (a i₁).leafCount := by omega
      exact hstep i₁ i₀ hij.symm h1 (ih₁ h1)

private lemma exists_balanced_leaf_split_aux {W : Type u} (M : ℕ) (hM2 : 2 ≤ M)
    (ψ : ModalBasisFormula extDeMorganBasis W) (hψM : M < 2 * ψ.leafCount) : SplitGoal M ψ := by
  induction ψ with
  | var _ => simp only [ModalBasisFormula.leafCount_var] at hψM; omega
  | dia _ ih =>
    obtain ⟨α₀, β, β₁, β₂, hβop, hvc, hbind, hβM, hβ₁M, hβ₂M, hleaf, hdia⟩ := ih hψM
    exact ⟨.dia α₀, β, β₁, β₂, hβop, hvc, by simp [hbind], hβM, hβ₁M, hβ₂M, hleaf,
      fun h ↦ by simp at h⟩
  | app f hf a ih =>
    rcases mem_extDeMorganBasis_iff.mp hf with hdm | rfl
    · rcases mem_deMorganBasis_iff.mp hdm with rfl | rfl | rfl | rfl | rfl
      · let i₀ : Fin neg.arity := ⟨0, by decide⟩
        have hψeq : ModalBasisFormula.app neg hf a = .neg hf (a i₀) :=
          congrArg _ (funext fun i ↦ by fin_cases i; rfl)
        have hψ0 : M < 2 * (a i₀).leafCount := by
          rw [hψeq, ModalBasisFormula.leafCount_neg] at hψM; exact hψM
        obtain ⟨α₀, β, β₁, β₂, hβop, hvc, hbind, hβM, hβ₁M, hβ₂M, hleaf, hdia⟩ := ih i₀ hψ0
        refine ⟨.neg hf α₀, β, β₁, β₂, hβop, by simpa using hvc, ?_, hβM, hβ₁M, hβ₂M, ?_, ?_⟩
        · rw [hψeq]; exact congrArg (ModalBasisFormula.neg hf) hbind
        · rw [hψeq, ModalBasisFormula.leafCount_neg]; simpa using hleaf
        · intro h0; rw [hψeq, ModalBasisFormula.diaCount_neg] at h0; simpa using hdia h0
      · exact splitGoal_binary M hf arity_conj a
          (Or.inl ⟨hf, congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)⟩)
          hψM (ih ⟨0, by decide⟩) (ih ⟨1, by decide⟩)
      · exact splitGoal_binary M hf arity_disj a
          (Or.inr (Or.inl ⟨hf, congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)⟩))
          hψM (ih ⟨0, by decide⟩) (ih ⟨1, by decide⟩)
      · simp only [ModalBasisFormula.leafCount_app, arity_verum, ↓reduceIte] at hψM; omega
      · simp only [ModalBasisFormula.leafCount_app, arity_falsum, ↓reduceIte] at hψM; omega
    · exact splitGoal_binary M hf arity_biimp a
        (Or.inr (Or.inr ⟨hf, congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)⟩))
        hψM (ih ⟨0, by decide⟩) (ih ⟨1, by decide⟩)

/-- Repaired balanced-tree split lemma: every `φ : ModalBasisFormula extDeMorganBasis W` with
`2 ≤ ‖φ‖` splits as `φ = α[none := β]` with `β = f⟨β₁, β₂⟩` (`f ∈ {conj, disj, biimp}`),
`‖φ‖ < 2 * ‖β‖`, `2 * ‖β₁‖ ≤ ‖φ‖`, `2 * ‖β₂‖ ≤ ‖φ‖`, and `2 * ‖α‖ ≤ ‖φ‖ + 1`. -/
theorem exists_balanced_leaf_split {W : Type u}
    (φ : ModalBasisFormula extDeMorganBasis W) (hleaf : 2 ≤ φ.leafCount) :
    ∃ (α : ModalBasisFormula extDeMorganBasis (Option W))
      (β β₁ β₂ : ModalBasisFormula extDeMorganBasis W),
      ((∃ h, β = .conj h β₁ β₂) ∨ (∃ h, β = .disj h β₁ β₂) ∨ (∃ h, β = .biimp h β₁ β₂)) ∧
      α.varCount none = 1 ∧ α.bindVar (fun r ↦ r.elim β .var) = φ ∧
      φ.leafCount < 2 * β.leafCount ∧ 2 * β₁.leafCount ≤ φ.leafCount ∧
      2 * β₂.leafCount ≤ φ.leafCount ∧ 2 * α.leafCount ≤ φ.leafCount + 1 ∧
      (φ.diaCount = 0 → α.diaCount = 0 ∧ β₁.diaCount = 0 ∧ β₂.diaCount = 0) := by
  obtain ⟨α, β, β₁, β₂, hβop, hvc, hbind, hβM, hβ₁M, hβ₂M, hsum, hdia⟩ :=
    exists_balanced_leaf_split_aux φ.leafCount hleaf φ (by omega)
  exact ⟨α, β, β₁, β₂, hβop, hvc, hbind, hβM, hβ₁M, hβ₂M, by omega, hdia⟩

private def varUnderDia {F : Set BooleanOp} {W : Type u} (q : W) :
    ModalBasisFormula F W → Prop
  | .var _ => False | .app _ _ args => ∃ i, varUnderDia q (args i) | .dia φ => q ∈ φ.vars

private lemma not_varUnderDia_of_diaCount_eq_zero {F : Set BooleanOp} {W : Type u} (q : W)
    {φ : ModalBasisFormula F W} (hd : φ.diaCount = 0) : ¬ varUnderDia q φ := by
  induction φ with
  | var _ => simp [varUnderDia]
  | dia _ _ => simp at hd
  | app _ _ args ih =>
    intro ⟨i, hi⟩
    exact ih i (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (by simpa using hd : ∑ j, (args j).diaCount = 0).le)) hi

private lemma mem_vars_of_varUnderDia {F : Set BooleanOp} {W : Type u} {q : W}
    {φ : ModalBasisFormula F W} (h : varUnderDia q φ) : q ∈ φ.vars := by
  induction φ with
  | var _ => exact False.elim h
  | dia _ _ => exact h
  | app _ _ _ ih => obtain ⟨i, hi⟩ := h; exact Set.mem_iUnion.mpr ⟨i, ih i hi⟩

private lemma bindVar_option_elim_of_notMem {F : Set BooleanOp} {W : Type u}
    {φ : ModalBasisFormula F (Option W)} (hnone : none ∉ φ.vars)
    (σ₁ σ₂ : ModalBasisFormula F W) :
    φ.bindVar (fun r ↦ r.elim σ₁ .var) = φ.bindVar (fun r ↦ r.elim σ₂ .var) := by
  refine ModalBasisFormula.bindVar_congr fun r hr ↦ ?_
  cases r with | none => exact absurd hr hnone | some _ => rfl

private lemma satisfiesAt_bindVar_of_not_varUnderDia {W : Type u}
    (S : PointedKripke.{w, u} W) (v : S.World)
    (α : ModalBasisFormula extDeMorganBasis (Option W)) (hnd : ¬ varUnderDia none α)
    (β γ : ModalBasisFormula extDeMorganBasis W) (hβγ : S.SatisfiesAt v β ↔ S.SatisfiesAt v γ) :
    S.SatisfiesAt v (α.bindVar (fun r ↦ r.elim β .var)) ↔
      S.SatisfiesAt v (α.bindVar (fun r ↦ r.elim γ .var)) := by
  induction α with
  | var r => cases r with | none => simpa using hβγ | some _ => rfl
  | dia ψ _ =>
    rw [ModalBasisFormula.bindVar_dia, ModalBasisFormula.bindVar_dia,
      bindVar_option_elim_of_notMem hnd β γ]
  | app f hf a ih =>
    simp only [ModalBasisFormula.bindVar_app, satisfiesAt_app]
    classical
    exact iff_of_eq (congrArg (f · = true) (funext fun i ↦
      decide_eq_decide.mpr (ih i fun hi ↦ hnd ⟨i, hi⟩)))

private def muxFormula {W : Type u} (α : ModalBasisFormula extDeMorganBasis (Option W))
    (γ : ModalBasisFormula extDeMorganBasis W) : ModalBasisFormula extDeMorganBasis W :=
  .disj disjExt
    (.conj conjExt (α.bindVar (fun r ↦ r.elim (.falsum falsumExt) .var)) (.neg negExt γ))
    (.conj conjExt (α.bindVar (fun r ↦ r.elim (.verum verumExt) .var)) γ)

private lemma equivIn_classK_bindVar_of_not_varUnderDia {W : Type u}
    (α : ModalBasisFormula extDeMorganBasis (Option W)) (hnd : ¬ varUnderDia none α)
    (β : ModalBasisFormula extDeMorganBasis W) :
    EquivIn (classK : Set (PointedKripke.{w, u} W))
      (α.bindVar (fun r ↦ r.elim β .var)) (muxFormula α β) := by
  rw [equivIn_iff]; intro S _
  simp only [muxFormula, models_iff, satisfiesAt_disj, satisfiesAt_conj, satisfiesAt_neg]
  by_cases hβ : S.SatisfiesAt S.init β
  · have := satisfiesAt_bindVar_of_not_varUnderDia S S.init α hnd β (.verum verumExt)
      (by simp [hβ])
    tauto
  · have := satisfiesAt_bindVar_of_not_varUnderDia S S.init α hnd β (.falsum falsumExt)
      (by simp [hβ])
    tauto

private lemma exists_last_dia_split {F : Set BooleanOp} {W : Type u}
    (α : ModalBasisFormula F (Option W)) (hvc : α.varCount none = 1)
    (hud : varUnderDia none α) :
    ∃ α₁ α₂ : ModalBasisFormula F (Option W),
      α₁.varCount none = 1 ∧ α₂.varCount none = 1 ∧ ¬ varUnderDia none α₂ ∧
      α₁.leafCount ≤ α.leafCount ∧ α₂.leafCount ≤ α.leafCount ∧
      α = α₁.bindVar (fun r ↦ r.elim (.dia α₂) (.var ∘ some)) := by
  induction α with
  | var _ => exact False.elim hud
  | dia ψ ih =>
    by_cases hψud : varUnderDia none ψ
    · obtain ⟨α₁₀, α₂, h1, h2, hnd, hl1, hl2, hbind⟩ := ih hvc hψud
      exact ⟨.dia α₁₀, α₂, h1, h2, hnd, hl1, hl2, by simp [hbind]⟩
    · exact ⟨.var none, ψ, by simp, hvc, hψud, ModalBasisFormula.one_le_leafCount ψ, le_rfl, rfl⟩
  | app f hf a ih =>
    classical
    obtain ⟨i₀, hi₀⟩ := hud
    have hpos : 0 < (a i₀).varCount none :=
      ModalBasisFormula.mem_vars_iff_varCount_pos.mp (mem_vars_of_varUnderDia hi₀)
    have hsum : ∑ i : Fin f.arity, (a i).varCount none = 1 := by simpa using hvc
    have hle : (a i₀).varCount none ≤ 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans hsum.le
    have hother : ∀ i : Fin f.arity, i ≠ i₀ → (a i).varCount none = 0 := fun i hne ↦ by
      have := Finset.add_le_sum (f := fun j ↦ (a j).varCount none)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ i₀) hne
      omega
    obtain ⟨α₁₀, α₂, hc1, hc2, hnd, hl1, hl2, hbind⟩ := ih i₀ (by omega) hi₀
    let α₁ : ModalBasisFormula F (Option W) :=
      .app f hf (fun i ↦ if i = i₀ then α₁₀ else a i)
    have har0 : f.arity ≠ 0 := fun h0 ↦ absurd i₀.isLt (by omega)
    have hlc : ∀ b : Fin f.arity → ModalBasisFormula F (Option W),
        (ModalBasisFormula.app f hf b).leafCount = ∑ i, (b i).leafCount := fun b ↦ by
      simp [ModalBasisFormula.leafCount_app, har0]
    refine ⟨α₁, α₂, ?_, hc2, hnd, ?_, ?_, ?_⟩
    · simp only [α₁, ModalBasisFormula.varCount_app]
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [hne, hother i hne])
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
      simp [hc1]
    · rw [hlc, hlc]
      exact Finset.sum_le_sum fun i _ ↦ by split_ifs with hi; exacts [hi ▸ hl1, le_rfl]
    · exact hl2.trans ((hlc a).symm ▸ Finset.single_le_sum
        (f := fun j ↦ (a j).leafCount) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    · simp only [α₁, ModalBasisFormula.bindVar_app, ModalBasisFormula.app.injEq,
        heq_eq_eq, true_and]
      funext i; split_ifs with hi
      · subst hi; exact hbind
      · exact (ModalBasisFormula.bindVar_congr fun r hr ↦ by
          cases r with
          | none => exact absurd hr (ModalBasisFormula.varCount_eq_zero_iff.mp (hother i hi))
          | some _ => rfl).trans (ModalBasisFormula.bindVar_var_left (a i)) |>.symm

private lemma satisfiesAt_bindVar_dia_of_mem_rel {W : Type u}
    {S : PointedKripke.{w, u} W} (hS : S ∈ classS5)
    (α₁ : ModalBasisFormula extDeMorganBasis (Option W))
    (χ γ : ModalBasisFormula extDeMorganBasis W)
    (hγ : ∀ v : S.World, (S.init, v) ∈ S.rel → (S.SatisfiesAt S.init (.dia χ) ↔ S.SatisfiesAt v γ))
    {v : S.World} (hv : (S.init, v) ∈ S.rel) :
    S.SatisfiesAt v (α₁.bindVar (fun r ↦ r.elim (.dia χ) .var)) ↔
      S.SatisfiesAt v (α₁.bindVar (fun r ↦ r.elim γ .var)) := by
  have : S.rel.IsTrans := hS.2.2
  induction α₁ generalizing v with
  | var r =>
    cases r with
    | none => exact (satisfiesAt_dia_iff_of_mem_rel hS hv χ).symm.trans (hγ v hv)
    | some _ => rfl
  | dia _ ih =>
    simp only [ModalBasisFormula.bindVar_dia, satisfiesAt_dia]
    exact exists_congr fun u ↦ and_congr_right fun hvu ↦ ih (v := u) (S.rel.trans hv hvu)
  | app f hf _ ih =>
    simp only [ModalBasisFormula.bindVar_app, satisfiesAt_app]
    classical
    exact iff_of_eq (congrArg (f · = true) (funext fun i ↦ decide_eq_decide.mpr (ih i hv)))

private lemma equivIn_classS5_bindVar_dia {W : Type u}
    (α₁ : ModalBasisFormula extDeMorganBasis (Option W))
    (χ : ModalBasisFormula extDeMorganBasis W) :
    EquivIn (classS5 : Set (PointedKripke.{w, u} W))
      (α₁.bindVar (fun r ↦ r.elim (.dia χ) .var)) (muxFormula α₁ (.dia χ)) := by
  rw [equivIn_iff]; intro S hS
  have : S.rel.IsRefl := hS.1
  have hrefl : (S.init, S.init) ∈ S.rel := S.rel.refl S.init
  simp only [muxFormula, models_iff, satisfiesAt_disj, satisfiesAt_conj, satisfiesAt_neg]
  by_cases hχ : S.SatisfiesAt S.init (.dia χ)
  · have := satisfiesAt_bindVar_dia_of_mem_rel hS α₁ χ (.verum verumExt)
      (fun _ _ ↦ by simp [hχ]) hrefl
    tauto
  · have := satisfiesAt_bindVar_dia_of_mem_rel hS α₁ χ (.falsum falsumExt)
      (fun _ _ ↦ by simp [hχ]) hrefl
    tauto

/-! ### Balancing over `classS5` and `PropBasisFormula` (Lemma 4.5 and Remark 4.6) -/

private lemma equivIn_classS5_bindVar_left {W : Type u}
    {α' α : ModalBasisFormula extDeMorganBasis (Option W)}
    (hα : EquivIn (classS5 : Set (PointedKripke.{w, u} (Option W))) α' α)
    (σ : Option W → ModalBasisFormula extDeMorganBasis W) :
    EquivIn (classS5 : Set (PointedKripke.{w, u} W)) (α'.bindVar σ) (α.bindVar σ) := by
  rw [equivIn_iff] at hα ⊢
  intro S hS; rw [models_bindVar, models_bindVar]
  exact hα (S.withVal fun p ↦ {v | S.SatisfiesAt v (σ p)}) hS

private lemma equivIn_classS5_bindVar_right {W : Type u}
    (α : ModalBasisFormula extDeMorganBasis (Option W))
    {σ₁ σ₂ : Option W → ModalBasisFormula extDeMorganBasis W}
    (hσ : ∀ r, EquivIn (classS5 : Set (PointedKripke.{w, u} W)) (σ₁ r) (σ₂ r)) :
    EquivIn (classS5 : Set (PointedKripke.{w, u} W)) (α.bindVar σ₁) (α.bindVar σ₂) := by
  rw [equivIn_iff_forall_satisfiesAt isWorldClosed_classS5]
  intro S hS v; simp only [satisfiesAt_bindVar]
  exact satisfiesAt_withVal_congr S (fun r _ ↦ Set.ext fun u ↦
    (equivIn_iff_forall_satisfiesAt isWorldClosed_classS5).mp (hσ r) S hS u) v

private lemma depth_bindVar_option_elim_const {W : Type u}
    (α : ModalBasisFormula extDeMorganBasis (Option W))
    {c : ModalBasisFormula extDeMorganBasis W} (hc : c.depth = 0) :
    (α.bindVar (fun r ↦ r.elim c .var)).depth = α.depth := by
  induction α with
  | var r => cases r <;> simp [hc]
  | dia _ ih => simp [ih]
  | app f hf a ih =>
    simp only [ModalBasisFormula.bindVar_app, ModalBasisFormula.depth_app]
    split_ifs with h0
    · rfl
    · congr 1; exact Finset.sup_congr rfl fun i _ ↦ ih i

private lemma diaCount_bindVar_option_elim_const {W : Type u}
    (α : ModalBasisFormula extDeMorganBasis (Option W))
    {c : ModalBasisFormula extDeMorganBasis W} (hc : c.diaCount = 0) :
    (α.bindVar (fun r ↦ r.elim c .var)).diaCount = α.diaCount := by
  induction α with
  | var r => cases r <;> simp [hc]
  | dia _ ih => simp [ih]
  | app _ _ _ ih =>
    simp only [ModalBasisFormula.bindVar_app, ModalBasisFormula.diaCount_app]
    exact Finset.sum_congr rfl fun i _ ↦ ih i

private lemma muxFormula_equiv {W : Type u}
    {α' α : ModalBasisFormula extDeMorganBasis (Option W)}
    {γ' γ : ModalBasisFormula extDeMorganBasis W}
    (hα : EquivIn (classS5 : Set (PointedKripke.{w, u} (Option W))) α' α)
    (hγ : EquivIn (classS5 : Set (PointedKripke.{w, u} W)) γ' γ) :
    EquivIn (classS5 : Set (PointedKripke.{w, u} W)) (muxFormula α' γ') (muxFormula α γ) := by
  refine EquivIn.app isWorldClosed_classS5 _ _ fun i ↦ ?_
  fin_cases i <;> refine EquivIn.app isWorldClosed_classS5 _ _ fun j ↦ ?_ <;> fin_cases j <;>
    first | exact equivIn_classS5_bindVar_left hα _ |
      exact EquivIn.app isWorldClosed_classS5 _ _ fun _ ↦ hγ | exact hγ

private lemma muxFormula_depth {W : Type u}
    (α : ModalBasisFormula extDeMorganBasis (Option W)) (γ : ModalBasisFormula extDeMorganBasis W) :
    (muxFormula α γ).depth = max (2 + α.depth) (3 + γ.depth) := by
  have hff := depth_bindVar_option_elim_const α (ModalBasisFormula.depth_falsum falsumExt)
  have htt := depth_bindVar_option_elim_const α (ModalBasisFormula.depth_verum verumExt)
  simp only [muxFormula, ModalBasisFormula.depth_disj, ModalBasisFormula.depth_conj,
    ModalBasisFormula.depth_neg, hff, htt]
  omega

private lemma muxFormula_diaCount_zero {W : Type u}
    {α : ModalBasisFormula extDeMorganBasis (Option W)} {γ : ModalBasisFormula extDeMorganBasis W}
    (hα : α.diaCount = 0) (hγ : γ.diaCount = 0) : (muxFormula α γ).diaCount = 0 := by
  have hff := diaCount_bindVar_option_elim_const α (ModalBasisFormula.diaCount_falsum falsumExt)
  have htt := diaCount_bindVar_option_elim_const α (ModalBasisFormula.diaCount_verum verumExt)
  simp [muxFormula, hff, htt, hα, hγ]

private def BalancedBound (m d : ℕ) : Prop :=
  (m = 1 → d ≤ 3) ∧ (m = 2 → d ≤ 11) ∧ (m = 3 → d ≤ 17) ∧
    (m = 4 → d ≤ 19) ∧ (m = 5 → d ≤ 23) ∧ 2 ^ d ≤ 256 * m ^ 8

private lemma pos_of_balancedBound {k d : ℕ} (hB : BalancedBound k d) : 1 ≤ k := by
  by_contra h
  have hpow := hB.2.2.2.2.2
  have h1 := Nat.one_le_pow d 2 (by decide)
  rw [(by omega : k = 0), zero_pow (by decide), mul_zero] at hpow; omega

private lemma m_add_one_pow_eight_le {m : ℕ} (hm : 6 ≤ m) : (m + 1) ^ 8 ≤ 4 * m ^ 8 := by
  have h1 : 6 * (m + 1) ≤ 7 * m := by omega
  have h4 : 6 ^ 8 * (m + 1) ^ 8 ≤ 6 ^ 8 * (4 * m ^ 8) :=
    calc 6 ^ 8 * (m + 1) ^ 8 = (6 * (m + 1)) ^ 8 := by ring
      _ ≤ (7 * m) ^ 8 := Nat.pow_le_pow_left h1 8
      _ = 7 ^ 8 * m ^ 8 := by ring
      _ ≤ (4 * 6 ^ 8) * m ^ 8 := Nat.mul_le_mul_right _ (by decide)
      _ = 6 ^ 8 * (4 * m ^ 8) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by decide)

private lemma balancedBound_step {m d₁ d₂ d₃ d₄ a₁ a₂ b₁ b₂ : ℕ} (hm2 : 2 ≤ m)
    (ha₁ : 2 * a₁ ≤ m + 1) (ha₂ : 2 * a₂ ≤ m + 1) (hb₁ : 2 * b₁ ≤ m) (hb₂ : 2 * b₂ ≤ m)
    (hB₁ : BalancedBound a₁ d₁) (hB₂ : BalancedBound a₂ d₂)
    (hB₃ : BalancedBound b₁ d₃) (hB₄ : BalancedBound b₂ d₄) :
    BalancedBound m (max (2 + d₁) (max (6 + d₂) (8 + max d₃ d₄))) := by
  have hm_small : ∀ {k d : ℕ}, BalancedBound k d →
      (k ≤ 1 → d ≤ 3) ∧ (k ≤ 2 → d ≤ 11) ∧ (k ≤ 3 → d ≤ 17) := fun {k d} hB ↦ by
    have := pos_of_balancedBound hB
    refine ⟨fun hk ↦ hB.1 (by omega), fun hk ↦ ?_, fun hk ↦ ?_⟩ <;>
      · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
          first | exact (hB.1 rfl).trans (by omega) | exact (hB.2.1 rfl).trans (by omega) |
            exact hB.2.2.1 rfl | omega
  have h1s := hm_small hB₁; have h2s := hm_small hB₂
  have h3s := hm_small hB₃; have h4s := hm_small hB₄
  have hb2 : m = 2 → max (2 + d₁) (max (6 + d₂) (8 + max d₃ d₄)) ≤ 11 := fun h ↦ by
    subst h; have := h1s.1 (by omega); have := h2s.1 (by omega)
    have := h3s.1 (by omega); have := h4s.1 (by omega); omega
  have hb3 : m = 3 → max (2 + d₁) (max (6 + d₂) (8 + max d₃ d₄)) ≤ 17 := fun h ↦ by
    subst h; have := h1s.2.1 (by omega); have := h2s.2.1 (by omega)
    have := h3s.1 (by omega); have := h4s.1 (by omega); omega
  have hb4 : m = 4 → max (2 + d₁) (max (6 + d₂) (8 + max d₃ d₄)) ≤ 19 := fun h ↦ by
    subst h; have := h1s.2.1 (by omega); have := h2s.2.1 (by omega)
    have := h3s.2.1 (by omega); have := h4s.2.1 (by omega); omega
  have hb5 : m = 5 → max (2 + d₁) (max (6 + d₂) (8 + max d₃ d₄)) ≤ 23 := fun h ↦ by
    subst h; have := h1s.2.2 (by omega); have := h2s.2.2 (by omega)
    have := h3s.2.1 (by omega); have := h4s.2.1 (by omega); omega
  refine ⟨fun _ ↦ by omega, hb2, hb3, hb4, hb5, ?_⟩
  by_cases hm6 : m ≤ 5
  · rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl <;>
      exact (Nat.pow_le_pow_right (by decide)
        (by first | exact hb2 rfl | exact hb3 rfl | exact hb4 rfl | exact hb5 rfl)).trans
        (by decide)
  · have hpow6 : (m + 1) ^ 8 ≤ 4 * m ^ 8 := m_add_one_pow_eight_le (by omega)
    have h64 : ∀ a d, 2 * a ≤ m + 1 → 2 ^ d ≤ 256 * a ^ 8 → 2 ^ (6 + d) ≤ 256 * m ^ 8 :=
      fun a d ha hd ↦ by
        have h28 : 4 * (64 * a ^ 8) ≤ 4 * m ^ 8 :=
          calc 4 * (64 * a ^ 8) = (2 * a) ^ 8 := by ring
            _ ≤ (m + 1) ^ 8 := Nat.pow_le_pow_left ha 8
            _ ≤ 4 * m ^ 8 := hpow6
        calc 2 ^ (6 + d) = 64 * 2 ^ d := by rw [pow_add]; norm_num
          _ ≤ 64 * (256 * a ^ 8) := Nat.mul_le_mul_left 64 hd
          _ = 256 * (64 * a ^ 8) := by ring
          _ ≤ 256 * m ^ 8 := Nat.mul_le_mul_left 256 (by omega)
    have hp1 : 2 ^ (2 + d₁) ≤ 256 * m ^ 8 :=
      (Nat.pow_le_pow_right (by decide) (by omega : 2 + d₁ ≤ 6 + d₁)).trans
        (h64 a₁ d₁ ha₁ hB₁.2.2.2.2.2)
    have hp34 : ∀ b d, 2 * b ≤ m → 2 ^ d ≤ 256 * b ^ 8 → 2 ^ (8 + d) ≤ 256 * m ^ 8 :=
      fun b d hb hd ↦
        calc 2 ^ (8 + d) = 256 * 2 ^ d := by rw [pow_add]; norm_num
          _ ≤ 256 * (256 * b ^ 8) := Nat.mul_le_mul_left 256 hd
          _ = 256 * (2 * b) ^ 8 := by ring
          _ ≤ 256 * m ^ 8 := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hb 8)
    have h2max : ∀ x y : ℕ, 2 ^ x ≤ 256 * m ^ 8 → 2 ^ y ≤ 256 * m ^ 8 →
        2 ^ max x y ≤ 256 * m ^ 8 := fun x y hx hy ↦ by
      rcases le_total x y with h | h <;> [rwa [max_eq_right h]; rwa [max_eq_left h]]
    rw [(by omega : 8 + max d₃ d₄ = max (8 + d₃) (8 + d₄))]
    exact h2max _ _ hp1 (h2max _ _ (h64 a₂ d₂ ha₂ hB₂.2.2.2.2.2) (h2max _ _
      (hp34 b₁ d₃ hb₁ hB₃.2.2.2.2.2) (hp34 b₂ d₄ hb₂ hB₄.2.2.2.2.2)))

private lemma balancedBound_mono_le {m d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (hB : BalancedBound m d₂) :
    BalancedBound m d₁ :=
  ⟨fun h ↦ hle.trans (hB.1 h), fun h ↦ hle.trans (hB.2.1 h), fun h ↦ hle.trans (hB.2.2.1 h),
    fun h ↦ hle.trans (hB.2.2.2.1 h), fun h ↦ hle.trans (hB.2.2.2.2.1 h),
    (Nat.pow_le_pow_right (by decide) hle).trans hB.2.2.2.2.2⟩

private lemma exists_balanced_classS5_ind :
    ∀ m : ℕ, 1 ≤ m → ∀ {W : Type u} (φ : ModalBasisFormula extDeMorganBasis W),
      φ.leafCount = m →
      ∃ φ' : ModalBasisFormula extDeMorganBasis W,
        EquivIn (classS5 : Set (PointedKripke.{w, u} W)) φ' φ ∧
        BalancedBound m φ'.depth ∧ (φ.diaCount = 0 → φ'.diaCount = 0) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm W φ hleaf
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · obtain ⟨ψ, heq, hdp, _, hdia0⟩ :=
        ModalBasisFormula.exists_equivIn_classS5_depth_le_three.{w, u} φ hleaf
      have hd3 : (ψ.castLE deMorganBasis_subset_extDeMorganBasis).depth ≤ 3 := by simpa using hdp
      exact ⟨ψ.castLE deMorganBasis_subset_extDeMorganBasis, heq,
        ⟨fun _ ↦ hd3, by omega, by omega, by omega, by omega,
          (Nat.pow_le_pow_right (by decide) hd3).trans (by decide)⟩,
        fun h0 ↦ by simpa using (hdia0 h0).1⟩
    · obtain ⟨α, β, β₁, β₂, hβop, hvc, hbind, _, hβ₁M, hβ₂M, hαM, hdia⟩ :=
        exists_balanced_leaf_split φ (by omega)
      obtain ⟨β₁', heqβ₁, hBβ₁, hdiaβ₁⟩ :=
        ih β₁.leafCount (by omega) (ModalBasisFormula.one_le_leafCount β₁) β₁ rfl
      obtain ⟨β₂', heqβ₂, hBβ₂, hdiaβ₂⟩ :=
        ih β₂.leafCount (by omega) (ModalBasisFormula.one_le_leafCount β₂) β₂ rfl
      obtain ⟨β', heqβ', hdβ', hdiaβ'⟩ : ∃ β' : ModalBasisFormula extDeMorganBasis W,
          EquivIn (classS5 : Set (PointedKripke.{w, u} W)) β' β ∧
          β'.depth = 1 + max β₁'.depth β₂'.depth ∧ β'.diaCount = β₁'.diaCount + β₂'.diaCount := by
        rcases hβop with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact ⟨.conj h β₁' β₂', EquivIn.app isWorldClosed_classS5 h h fun i ↦ by
            fin_cases i <;> assumption, ModalBasisFormula.depth_conj _ _ _,
            ModalBasisFormula.diaCount_conj _ _ _⟩
        · exact ⟨.disj h β₁' β₂', EquivIn.app isWorldClosed_classS5 h h fun i ↦ by
            fin_cases i <;> assumption, ModalBasisFormula.depth_disj _ _ _,
            ModalBasisFormula.diaCount_disj _ _ _⟩
        · exact ⟨.biimp h β₁' β₂', EquivIn.app isWorldClosed_classS5 h h fun i ↦ by
            fin_cases i <;> assumption, ModalBasisFormula.depth_biimp _ _ _,
            ModalBasisFormula.diaCount_biimp _ _ _⟩
      by_cases hud : varUnderDia none α
      · obtain ⟨α₁, α₂, _, _, hnd2, hl1, hl2, hαbind⟩ := exists_last_dia_split α hvc hud
        obtain ⟨α₁', heqα₁, hBα₁, _⟩ :=
          ih α₁.leafCount (by omega) (ModalBasisFormula.one_le_leafCount α₁) α₁ rfl
        obtain ⟨α₂', heqα₂, hBα₂, _⟩ :=
          ih α₂.leafCount (by omega) (ModalBasisFormula.one_le_leafCount α₂) α₂ rfl
        let ψ' := muxFormula α₂' β'
        let φ' := muxFormula α₁' (.dia ψ')
        have hψ'_equiv : EquivIn (classS5 : Set (PointedKripke.{w, u} W))
            ψ' (α₂.bindVar (fun r ↦ r.elim β .var)) :=
          (muxFormula_equiv heqα₂ heqβ').trans
            ((equivIn_classK_bindVar_of_not_varUnderDia α₂ hnd2 β).symm.anti_class
              (classS5_subset_classT.trans classT_subset_classK))
        have hφ'_equiv : EquivIn (classS5 : Set (PointedKripke.{w, u} W)) φ' φ := by
          have h3 : EquivIn (classS5 : Set (PointedKripke.{w, u} W))
              (α₁.bindVar (fun r ↦ r.elim (.dia ψ') .var)) φ := by
            have h4 : α₁.bindVar (fun r ↦
                r.elim (.dia (α₂.bindVar (fun s ↦ s.elim β .var))) .var) = φ := by
              rw [← hbind, hαbind, ModalBasisFormula.bindVar_comp]
              exact ModalBasisFormula.bindVar_congr fun r _ ↦ by cases r <;> rfl
            rw [← h4]
            exact equivIn_classS5_bindVar_right α₁ fun r ↦ by
              cases r with
              | none => exact EquivIn.dia isWorldClosed_classS5 hψ'_equiv
              | some _ => exact EquivIn.refl _ _
          exact (muxFormula_equiv heqα₁ (EquivIn.refl _ _)).trans
            ((equivIn_classS5_bindVar_dia α₁ ψ').symm.trans h3)
        have hφ'_depth : φ'.depth =
            max (2 + α₁'.depth) (max (6 + α₂'.depth) (8 + max β₁'.depth β₂'.depth)) := by
          simp only [φ', ψ', muxFormula_depth, ModalBasisFormula.depth_dia, hdβ']; omega
        refine ⟨φ', hφ'_equiv, ?_, fun h0 ↦
          absurd hud (not_varUnderDia_of_diaCount_eq_zero none (hdia h0).1)⟩
        rw [hφ'_depth]
        exact balancedBound_step hm2 (by omega) (by omega) (by omega) (by omega)
          hBα₁ hBα₂ hBβ₁ hBβ₂
      · obtain ⟨α', heqα, hBα, hdiaα⟩ :=
          ih α.leafCount (by omega) (ModalBasisFormula.one_le_leafCount α) α rfl
        let φ' := muxFormula α' β'
        have hφ'_equiv : EquivIn (classS5 : Set (PointedKripke.{w, u} W)) φ' φ :=
          (muxFormula_equiv heqα heqβ').trans (hbind ▸
            ((equivIn_classK_bindVar_of_not_varUnderDia α hud β).symm.anti_class
              (classS5_subset_classT.trans classT_subset_classK)))
        have hφ'_depth : φ'.depth ≤
            max (2 + α'.depth) (max (6 + α'.depth) (8 + max β₁'.depth β₂'.depth)) := by
          rw [muxFormula_depth, hdβ']; omega
        refine ⟨φ', hφ'_equiv, balancedBound_mono_le hφ'_depth (balancedBound_step hm2
          (by omega) (by omega) (by omega) (by omega) hBα hBα hBβ₁ hBβ₂), fun h0 ↦ ?_⟩
        obtain ⟨hdα, hd1, hd2⟩ := hdia h0
        exact muxFormula_diaCount_zero (hdiaα hdα) (by rw [hdiaβ', hdiaβ₁ hd1, hdiaβ₂ hd2])

/-- Exponential depth bound for `classS5`-balancing: every `φ` in `ML[extDeMorganBasis]` is
`classS5`-equivalent to some `φ'` with `2 ^ d(φ') ≤ 256 * ‖φ‖ ^ 8` (and `|φ'|_◇ = 0` when
`|φ|_◇ = 0`). -/
theorem exists_balanced_classS5_pow {V : Type u} (φ : ModalBasisFormula extDeMorganBasis V) :
    ∃ φ' : ModalBasisFormula extDeMorganBasis V,
      EquivIn (classS5 : Set (PointedKripke.{w, u} V)) φ' φ ∧
      2 ^ φ'.depth ≤ 256 * φ.leafCount ^ 8 ∧ (φ.diaCount = 0 → φ'.diaCount = 0) := by
  obtain ⟨φ', heq, hB, hdia⟩ :=
    exists_balanced_classS5_ind.{w, u} φ.leafCount (ModalBasisFormula.one_le_leafCount φ) φ rfl
  exact ⟨φ', heq, hB.2.2.2.2.2, hdia⟩

private lemma depth_le_eight_one_add_logb_of_pow_le {d m : ℕ} (hm : 1 ≤ m)
    (hpow : 2 ^ d ≤ 256 * m ^ 8) : (d : ℝ) ≤ 8 * (1 + Real.logb 2 (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hpow_real : (2 : ℝ) ^ d ≤ (2 * (m : ℝ)) ^ 8 := by
    exact_mod_cast hpow.trans_eq (by ring)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2d_pos hpow_real
  rw [Real.logb_pow, Real.logb_pow, Real.logb_mul (by norm_num) hm_pos.ne',
    Real.logb_self_eq_one (by norm_num)] at hlog
  simpa using hlog

/-- Every `φ : ML[extDeMorganBasis]` is `classS5`-equivalent to some `φ'` of depth at most
`8 * (1 + log₂ ‖φ‖)`. -/
theorem exists_balanced_classS5 {V : Type u} (φ : ModalBasisFormula extDeMorganBasis V) :
    ∃ φ' : ModalBasisFormula extDeMorganBasis V,
      EquivIn (classS5 : Set (PointedKripke.{w, u} V)) φ' φ ∧
      (φ'.depth : ℝ) ≤ 8 * (1 + Real.logb 2 (φ.leafCount : ℝ)) := by
  obtain ⟨φ', heq, hpow, _⟩ := exists_balanced_classS5_pow.{w, u} φ
  exact ⟨φ', heq, depth_le_eight_one_add_logb_of_pow_le (ModalBasisFormula.one_le_leafCount φ) hpow⟩

private def toPropOfDiaZero {F : Set BooleanOp} {V : Type u} :
    (ψ : ModalBasisFormula F V) → ψ.diaCount = 0 → PropBasisFormula F V
  | .var p, _ => .var p
  | .app f hf args, h =>
      .app f hf fun i ↦ toPropOfDiaZero (args i) (Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa using h : ∑ j, (args j).diaCount = 0).le))
  | .dia _, h => False.elim (by simp at h)

private lemma ofProp_toPropOfDiaZero {F : Set BooleanOp} {V : Type u}
    (ψ : ModalBasisFormula F V) (h : ψ.diaCount = 0) :
    ModalBasisFormula.ofProp (toPropOfDiaZero ψ h) = ψ := by
  induction ψ with
  | var _ => rfl
  | dia _ _ => simp at h
  | app _ _ _ ih =>
    simp only [toPropOfDiaZero, ModalBasisFormula.ofProp_app, ModalBasisFormula.app.injEq,
      heq_eq_eq, true_and]
    exact funext fun i ↦ ih i _

/-- Every propositional formula `φ : PL[extDeMorganBasis]` is equivalent to some
`φ' : PL[extDeMorganBasis]` of depth at most `8 * (1 + log₂ ‖φ‖)`. -/
theorem exists_balanced_propBasis {V : Type u} (φ : PropBasisFormula extDeMorganBasis V) :
    ∃ φ' : PropBasisFormula extDeMorganBasis V,
      PropBasisFormula.Equiv φ' φ ∧
      (φ'.depth : ℝ) ≤ 8 * (1 + Real.logb 2 (φ.leafCount : ℝ)) := by
  obtain ⟨ψ, heq, hpow, hdia⟩ := exists_balanced_classS5_pow.{0, u} (ModalBasisFormula.ofProp φ)
  have hψ0 : ψ.diaCount = 0 := hdia (ModalBasisFormula.diaCount_ofProp φ)
  let φ' : PropBasisFormula extDeMorganBasis V := toPropOfDiaZero ψ hψ0
  have hof : ModalBasisFormula.ofProp φ' = ψ := ofProp_toPropOfDiaZero ψ hψ0
  refine ⟨φ', PropBasisFormula.equiv_iff.mpr fun I ↦ ?_, ?_⟩
  · let S : PointedKripke.{0, u} V :=
      ⟨PUnit, Set.univ, fun p ↦ if I p then {PUnit.unit} else ∅, PUnit.unit⟩
    have hS : S ∈ (classS5 : Set (PointedKripke.{0, u} V)) :=
      ⟨⟨fun _ ↦ trivial⟩, ⟨fun _ _ _ ↦ trivial⟩, ⟨fun _ _ _ _ _ ↦ trivial⟩⟩
    have hmod := equivIn_iff.mp heq S hS
    rw [← hof, models_ofProp, models_ofProp] at hmod
    have hval : (fun p ↦ by classical exact decide (S.init ∈ S.val p)) = I := by
      funext p; classical cases hp : I p <;> simp [S, hp]
    rw [hval] at hmod; exact Bool.eq_iff_iff.mpr hmod
  · rw [← ModalBasisFormula.depth_ofProp φ', hof, ← ModalBasisFormula.leafCount_ofProp φ]
    exact depth_le_eight_one_add_logb_of_pow_le
      (ModalBasisFormula.one_le_leafCount (ModalBasisFormula.ofProp φ)) hpow

/-! ### Polynomial Translation of Bi-Implication over `classS5` (Lemma 4.7) -/

private lemma mem_deMorganBasis_of_ne_biimp {f : BooleanOp} (hf : f ∈ extDeMorganBasis)
    (hne : f ≠ biimp) : f ∈ deMorganBasis := by
  rcases mem_extDeMorganBasis_iff.mp hf with hdm | rfl
  · exact hdm
  · exact absurd rfl hne

private def expandBiimp {V : Type u} :
    ModalBasisFormula extDeMorganBasis V → ModalBasisFormula deMorganBasis V
  | .var p => .var p
  | .dia φ => .dia (expandBiimp φ)
  | .app f hf args =>
      if h : f = biimp then
        .disj disj_mem_deMorganBasis
          (.conj conj_mem_deMorganBasis
            (expandBiimp (args ⟨0, by rw [h]; decide⟩))
            (expandBiimp (args ⟨1, by rw [h]; decide⟩)))
          (.conj conj_mem_deMorganBasis
            (.neg neg_mem_deMorganBasis (expandBiimp (args ⟨0, by rw [h]; decide⟩)))
            (.neg neg_mem_deMorganBasis (expandBiimp (args ⟨1, by rw [h]; decide⟩))))
      else
        .app f (mem_deMorganBasis_of_ne_biimp hf h) (fun i ↦ expandBiimp (args i))

private lemma app_biimp_eq {V : Type u} (hf : biimp ∈ extDeMorganBasis)
    (a : Fin biimp.arity → ModalBasisFormula extDeMorganBasis V) :
    ModalBasisFormula.app biimp hf a = .biimp hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

private lemma expandBiimp_equiv {V : Type u} (ψ : ModalBasisFormula extDeMorganBasis V) :
    EquivIn (classK : Set (PointedKripke.{w, u} V)) (expandBiimp ψ) ψ := by
  rw [equivIn_iff_forall_satisfiesAt isWorldClosed_classK]
  intro S _ v
  induction ψ generalizing v with
  | var _ => rfl
  | dia _ ih => exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih u
  | app f hf a ih =>
    by_cases h : f = biimp
    · subst h
      simp only [expandBiimp, ↓reduceDIte]
      rw [app_biimp_eq hf a, satisfiesAt_biimp, satisfiesAt_disj, satisfiesAt_conj,
        satisfiesAt_conj, satisfiesAt_neg, satisfiesAt_neg, ih ⟨0, by decide⟩ v,
        ih ⟨1, by decide⟩ v]
      tauto
    · simp only [expandBiimp, h, ↓reduceDIte, satisfiesAt_app]; classical
      exact iff_of_eq (congrArg (f · = true) (funext fun i ↦ decide_eq_decide.mpr (ih i v)))

private lemma expandBiimp_depth_le {V : Type u} (ψ : ModalBasisFormula extDeMorganBasis V) :
    (expandBiimp ψ).depth ≤ 3 * ψ.depth := by
  induction ψ with
  | var _ => simp [expandBiimp]
  | dia _ ih => simp only [expandBiimp, ModalBasisFormula.depth_dia]; omega
  | app f hf a ih =>
    by_cases h : f = biimp
    · subst h
      have h0 := ih ⟨0, by decide⟩; have h1 := ih ⟨1, by decide⟩
      simp only [expandBiimp, ↓reduceDIte]
      rw [app_biimp_eq hf a, ModalBasisFormula.depth_disj, ModalBasisFormula.depth_conj,
        ModalBasisFormula.depth_conj, ModalBasisFormula.depth_neg, ModalBasisFormula.depth_neg,
        ModalBasisFormula.depth_biimp]
      omega
    · simp only [expandBiimp, h, ↓reduceDIte, ModalBasisFormula.depth_app]
      split_ifs with h0
      · exact Nat.zero_le _
      · have hsup : Finset.univ.sup (fun i ↦ (expandBiimp (a i)).depth) ≤
            3 * Finset.univ.sup (fun i ↦ (a i).depth) :=
          Finset.sup_le fun i _ ↦ (ih i).trans (Nat.mul_le_mul_left 3
            (Finset.le_sup (f := fun i ↦ (a i).depth) (Finset.mem_univ i)))
        omega

/-- Explicit `2 ^ 25 * n ^ 24`-translation from `ML[extDeMorganBasis]` into `ML[deMorganBasis]`
over `classS5`. -/
theorem hasKappaTranslations_extDeMorgan_deMorgan_classS5 (V : Type u) :
    HasKappaTranslations V (classS5 : Set (PointedKripke.{w, u} V))
      extDeMorganBasis deMorganBasis (fun n ↦ 2 ^ 25 * n ^ 24) := by
  rw [hasKappaTranslations_iff]
  intro φ
  obtain ⟨ψ, heqψ, hpow, _⟩ := exists_balanced_classS5_pow.{w, u} φ
  refine ⟨expandBiimp ψ, heqψ.symm.trans ((expandBiimp_equiv ψ).symm.anti_class
    (classS5_subset_classT.trans classT_subset_classK)), ?_⟩
  have hdp := expandBiimp_depth_le ψ
  calc (expandBiimp ψ).size
      ≤ 2 ^ ((expandBiimp ψ).depth + 1) - 1 := ModalBasisFormula.size_le_two_pow_depth_succ_sub_one
          (fun _ hg ↦ arity_le_two_of_mem_deMorganBasis hg) (expandBiimp ψ)
    _ ≤ 2 ^ (3 * ψ.depth + 1) :=
        (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 * (2 ^ ψ.depth) ^ 3 := by rw [pow_succ', Nat.mul_comm 3, pow_mul]
    _ ≤ 2 * (256 * φ.leafCount ^ 8) ^ 3 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hpow 3)
    _ = 2 ^ 25 * φ.leafCount ^ 24 := by ring
    _ ≤ 2 ^ 25 * φ.size ^ 24 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ModalBasisFormula.leafCount_le_size φ) 24)

/-- `ML[extDeMorganBasis]` has polynomial translations with respect to `classS5` in
`ML[deMorganBasis]`. -/
theorem hasPolyTranslations_extDeMorgan_deMorgan_classS5 (V : Type u) :
    HasPolyTranslations V (classS5 : Set (PointedKripke.{w, u} V))
      extDeMorganBasis deMorganBasis :=
  HasPolyTranslations.of_exists_mul_pow (hasKappaTranslations_extDeMorgan_deMorgan_classS5 V)

end Papers.arxiv_2408_11651
