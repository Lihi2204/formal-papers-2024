module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "QuAK: Quantitative Automata Kit", arXiv:2409.03569,
   https://arxiv.org/abs/2409.03569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Papers.arxiv_2409_03569.DecisionProblems

import Cslib.Computability.Automata.NA.Basic
import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# ω-Regularity of Threshold Languages and Lasso Completeness

This module connects quantitative automata threshold languages to `Cslib.ωLanguage.IsRegular` and
`Cslib.Automata.NA.Buchi`, establishing the two ω-regular lasso-word theorems used in Section 3.2
of *QuAK: Quantitative Automata Kit* (`arXiv:2409.03569`):

* `thresholdLang_valLimSup_isRegular` and `thresholdLang_valLimInf_isRegular`: threshold languages
  of `LimSup` and `LimInf` automata are ω-regular (via direct `Cslib.Automata.NA.Buchi`
  constructions).
* `exists_lasso_of_isRegular_nonempty`: every nonempty ω-regular language contains a lasso word
  `u v^ω` (derived from `Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow`).
* `exists_lasso_of_not_universal_valLimInf`: non-universality of a `LimInf` automaton is witnessed
  by a lasso word (`main.tex:729-730`).
* `isIncluded_valLimSup_iff_lasso`: inclusion between `LimSup` automata reduces to inclusion on
  lasso words (`main.tex:631`).
-/

public section

namespace Papers.arxiv_2409_03569

open Cslib Cslib.Automata Filter

section OmegaRegularHelpers

variable {α β : Type*}

/-- Transporting an ω-regular language along a bijection on the alphabet preserves ω-regularity. -/
theorem isRegular_map_equiv (e : α ≃ β) {p : ωLanguage α} (hp : p.IsRegular) :
    (p.map e).IsRegular := by
  obtain ⟨State, hfin, na, hlang⟩ := hp
  let na' : NA.Buchi State β := {
    Tr s b s' := na.Tr s (e.symm b) s'
    start := na.start
    accept := na.accept
  }
  refine ⟨State, hfin, na', ?_⟩
  apply ωLanguage.mem_ext
  intro w
  have hrun : ∀ ss : ωSequence State, na'.Run w ss ↔ na.Run (w.map e.symm) ss := fun ss ↦ by
    constructor <;> intro h <;> exact ⟨h.start, fun i ↦ h.trans i⟩
  have hmem_acc : w ∈ ωAcceptor.language na' ↔ w.map e.symm ∈ ωAcceptor.language na := by
    simp only [ωAcceptor.mem_language, ωAcceptor.Accepts]
    exact ⟨fun ⟨ss, hr, hf⟩ ↦ ⟨ss, (hrun ss).mp hr, hf⟩,
      fun ⟨ss, hr, hf⟩ ↦ ⟨ss, (hrun ss).mpr hr, hf⟩⟩
  rw [hmem_acc, hlang, ωLanguage.mem_def, ωLanguage.map_def]
  constructor
  · intro h
    refine ⟨w.map e.symm, h, ?_⟩
    ext i
    simp
  · rintro ⟨w', hw', rfl⟩
    have heq : (w'.map e).map e.symm = w' := by
      ext i
      simp
    rwa [heq]

/-- Universe-polymorphic complementation of ω-regular languages over any finite nonempty alphabet,
derived from `Cslib.ωLanguage.IsRegular.compl`. -/
theorem isRegular_compl_of_finite [Finite α] [Nonempty α] {p : ωLanguage α} (hp : p.IsRegular) :
    (pᶜ).IsRegular := by
  have := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have : Inhabited (Fin (Fintype.card α)) := ⟨e (Classical.arbitrary α)⟩
  have h1 : (p.map e).IsRegular := isRegular_map_equiv e hp
  have h2 : ((p.map e)ᶜ).IsRegular := ωLanguage.IsRegular.compl h1
  have h3 : (((p.map e)ᶜ).map e.symm).IsRegular := isRegular_map_equiv e.symm h2
  have heq : ((p.map e)ᶜ).map e.symm = pᶜ := by
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_def, ωLanguage.map_def, ωLanguage.compl_def, Set.mem_image,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨w', hw', rfl⟩ hw_mem
      apply hw'
      refine ⟨w'.map e.symm, hw_mem, ?_⟩
      ext i
      simp
    · intro hnot
      refine ⟨w.map e, fun hmem ↦ ?_, ?_⟩
      · rcases hmem with ⟨w₀, hw₀, heqw⟩
        have hEq : w₀ = w := by
          ext i
          have hi : e (w₀ i) = e (w i) :=
            congrArg (fun s : ωSequence (Fin (Fintype.card α)) ↦ s i) heqw
          exact e.injective hi
        exact hnot (hEq ▸ hw₀)
      · ext i
        simp
  rwa [heq] at h3

/-- Every nonempty ω-regular language contains a lasso word `u v^ω`. -/
theorem exists_lasso_of_isRegular_nonempty [Nonempty α] {p : ωLanguage α} (hp : p.IsRegular)
    (hne : ∃ w : ωSequence α, w ∈ p) :
    ∃ (u v : List α) (hv : v ≠ []), lasso u v hv ∈ p := by
  have : Inhabited α := ⟨Classical.arbitrary α⟩
  obtain ⟨n, l, m, _, rfl⟩ := (ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow p).mp hp
  obtain ⟨w, hw⟩ := hne
  rw [ωLanguage.mem_iSup] at hw
  obtain ⟨i, hi⟩ := hw
  rw [ωLanguage.mem_hmul] at hi
  obtain ⟨u, hu, t, ht, _⟩ := hi
  rw [ωLanguage.mem_def, ωLanguage.omegaPow_def] at ht
  obtain ⟨xs, _, hxs⟩ := ht
  have hv_mem : xs 0 ∈ m i - 1 := hxs 0
  have hv_ne : xs 0 ≠ [] := fun hnil ↦ hv_mem.2 (show xs 0 ∈ (1 : Language α) from hnil)
  refine ⟨u, xs 0, hv_ne, ?_⟩
  rw [ωLanguage.mem_iSup]
  refine ⟨i, ?_⟩
  rw [ωLanguage.mem_hmul]
  have hlasso_eq : u ++ω periodicWord (xs 0) hv_ne = lasso u (xs 0) hv_ne := by
    ext k
    by_cases hk : k < u.length
    · rw [ωSequence.get_append_left (h := hk), lasso_apply_lt _ _ _ hk]
    · push Not at hk
      rw [ωSequence.get_append_right' hk, lasso_apply_ge _ _ _ hk]
  refine ⟨u, hu, periodicWord (xs 0) hv_ne, ?_, hlasso_eq⟩
  rw [ωLanguage.mem_def, ωLanguage.omegaPow_def]
  exact ⟨ωSequence.const (xs 0), (periodicWord_eq_flatten_const (xs 0) hv_ne).symm,
    fun _ ↦ hv_mem⟩

end OmegaRegularHelpers

namespace QuantAutomaton

variable {α Q : Type*}

/-- The threshold ω-language `L_{≥ v}(A)` of a `LimSup` automaton is ω-regular. -/
theorem thresholdLang_valLimSup_isRegular [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) (v : ℚ) :
    (A.thresholdLang valLimSup v).IsRegular := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  classical
  rw [ωLanguage.isRegular_iff]
  let na : NA.Buchi (Q × Bool) α := {
    Tr s a s' := ∃ x, (x, s'.1) ∈ A.delta s.1 a ∧ (s'.2 = true ↔ v ≤ x)
    start := {(A.init, false)}
    accept := {s | s.2 = true}
  }
  refine ⟨Q × Bool, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [mem_thresholdLang]
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts]
  constructor
  · rintro ⟨ss, hrun, hfreq⟩
    have hstep : ∀ i, ∃ x, (x, (ss (i + 1)).1) ∈ A.delta (ss i).1 (w i) ∧
        ((ss (i + 1)).2 = true ↔ v ≤ x) := fun i ↦ hrun.trans i
    have hstart : (ss 0).1 = A.init := by
      have h0 : ss 0 = (A.init, false) := hrun.start
      exact congrArg Prod.fst h0
    let ρ : A.Run w := {
      states := fun i ↦ (ss i).1
      weights := fun i ↦ (hstep i).choose
      start := hstart
      step := fun i ↦ (hstep i).choose_spec.1
    }
    have hge : (v : ℝ) ≤ valLimSup ρ.weights := by
      rw [le_valLimSup_iff_of_finite_range (A.run_weights_mem ρ), Filter.frequently_atTop]
      intro N
      obtain ⟨k, hk, hacc⟩ := (Filter.frequently_atTop.mp hfreq) (N + 1)
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      refine ⟨i, by omega, Rat.cast_le.mpr ?_⟩
      exact (hstep i).choose_spec.2.mp hacc
    exact hge.trans (A.le_eval_of_run valBounded_valLimSup ρ)
  · intro hge
    obtain ⟨ρ, _, _, hρeq, hweq⟩ :=
      A.eval_attained_of_val_mem_weights valLimSup A.valLimSup_run_mem_weights w
    have hvρ : (v : ℝ) ≤ valLimSup ρ.weights := by rwa [hweq, ← hρeq] at hge
    have hfreq_w : ∃ᶠ i in atTop, (v : ℝ) ≤ (ρ.weights i : ℝ) :=
      (le_valLimSup_iff_of_finite_range (A.run_weights_mem ρ) (v : ℝ)).mp hvρ
    let ss : ωSequence (Q × Bool) := ωSequence.mk fun i ↦ match i with
      | 0 => (A.init, false)
      | j + 1 => (ρ.states (j + 1), decide (v ≤ ρ.weights j))
    refine ⟨ss, ⟨rfl, fun i ↦ ?_⟩, ?_⟩
    · refine ⟨ρ.weights i, ?_, by simp [ss]⟩
      cases i with
      | zero => simpa [ss, ρ.start] using ρ.step 0
      | succ j => simpa [ss] using ρ.step (j + 1)
    · rw [Filter.frequently_atTop]
      intro N
      obtain ⟨i, hiN, hi⟩ := (Filter.frequently_atTop.mp hfreq_w) N
      refine ⟨i + 1, by omega, ?_⟩
      change decide (v ≤ ρ.weights i) = true
      exact decide_eq_true (Rat.cast_le.mp hi)

/-- The threshold ω-language `L_{≥ v}(A)` of a `LimInf` automaton is ω-regular. -/
theorem thresholdLang_valLimInf_isRegular [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) (v : ℚ) :
    (A.thresholdLang valLimInf v).IsRegular := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  classical
  rw [ωLanguage.isRegular_iff]
  let na : NA.Buchi (Q ⊕ Q) α := {
    Tr s a s' := match s, s' with
      | Sum.inl q, Sum.inl q' => ∃ x, (x, q') ∈ A.delta q a
      | Sum.inl q, Sum.inr q' => ∃ x, (x, q') ∈ A.delta q a ∧ v ≤ x
      | Sum.inr _, Sum.inl _ => False
      | Sum.inr q, Sum.inr q' => ∃ x, (x, q') ∈ A.delta q a ∧ v ≤ x
    start := {Sum.inl A.init}
    accept := Set.range Sum.inr
  }
  refine ⟨Q ⊕ Q, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [mem_thresholdLang]
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts]
  constructor
  · rintro ⟨ss, hrun, hfreq⟩
    let proj : Q ⊕ Q → Q := Sum.elim id id
    have hstep : ∀ i, ∃ x, (x, proj (ss (i + 1))) ∈ A.delta (proj (ss i)) (w i) ∧
        (∀ q, ss i = Sum.inr q → v ≤ x) := by
      intro i
      have htr := hrun.trans i
      cases hs1 : ss i with
      | inl q =>
        cases hs2 : ss (i + 1) with
        | inl q' =>
          rw [hs1, hs2] at htr
          obtain ⟨x, hx⟩ := htr
          exact ⟨x, hx, fun _ h ↦ nomatch h⟩
        | inr q' =>
          rw [hs1, hs2] at htr
          obtain ⟨x, hx, _⟩ := htr
          exact ⟨x, hx, fun _ h ↦ nomatch h⟩
      | inr q =>
        cases hs2 : ss (i + 1) with
        | inl q' =>
          rw [hs1, hs2] at htr
          exact False.elim htr
        | inr q' =>
          rw [hs1, hs2] at htr
          obtain ⟨x, hx, hvx⟩ := htr
          exact ⟨x, hx, fun _ _ ↦ hvx⟩
    have hstart : proj (ss 0) = A.init := by
      have h0 : ss 0 = Sum.inl A.init := hrun.start
      rw [h0]; rfl
    let ρ : A.Run w := {
      states := fun i ↦ proj (ss i)
      weights := fun i ↦ (hstep i).choose
      start := hstart
      step := fun i ↦ (hstep i).choose_spec.1
    }
    obtain ⟨N, _, qN, hqN⟩ := (Filter.frequently_atTop.mp hfreq) 0
    have hinr : ∀ n ≥ N, ∃ q, ss n = Sum.inr q := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact ⟨qN, hqN.symm⟩
      | succ k _ ih =>
        obtain ⟨qk, hqk⟩ := ih
        have htr := hrun.trans k
        rw [hqk] at htr
        cases hs : ss (k + 1) with
        | inl _ => rw [hs] at htr; exact False.elim htr
        | inr q' => exact ⟨q', rfl⟩
    have hge : (v : ℝ) ≤ valLimInf ρ.weights := by
      rw [le_valLimInf_iff_of_finite_range (A.run_weights_mem ρ), Filter.eventually_atTop]
      refine ⟨N, fun i hi ↦ Rat.cast_le.mpr ?_⟩
      obtain ⟨qi, hqi⟩ := hinr i hi
      exact (hstep i).choose_spec.2 qi hqi
    exact hge.trans (A.le_eval_of_run valBounded_valLimInf ρ)
  · intro hge
    obtain ⟨ρ, _, _, hρeq, hweq⟩ :=
      A.eval_attained_of_val_mem_weights valLimInf A.valLimInf_run_mem_weights w
    have hvρ : (v : ℝ) ≤ valLimInf ρ.weights := by rwa [hweq, ← hρeq] at hge
    have hev_w : ∀ᶠ i in atTop, (v : ℝ) ≤ (ρ.weights i : ℝ) :=
      (le_valLimInf_iff_of_finite_range (A.run_weights_mem ρ) (v : ℝ)).mp hvρ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_w
    let ss : ωSequence (Q ⊕ Q) := ωSequence.mk fun i ↦
      if i ≤ N then Sum.inl (ρ.states i) else Sum.inr (ρ.states i)
    refine ⟨ss, ⟨by simp [ss, ρ.start, na], fun i ↦ ?_⟩, ?_⟩
    · by_cases hi : i < N
      · have h1 : i ≤ N := hi.le
        have h2 : i + 1 ≤ N := hi
        change na.Tr (if i ≤ N then Sum.inl (ρ.states i) else Sum.inr (ρ.states i)) (w i)
          (if i + 1 ≤ N then Sum.inl (ρ.states (i + 1)) else Sum.inr (ρ.states (i + 1)))
        simp only [h1, h2, ↓reduceIte, na]
        exact ⟨ρ.weights i, ρ.step i⟩
      · push Not at hi
        by_cases heq : i = N
        · subst heq
          have h1 : i ≤ i := le_rfl
          have h2 : ¬ i + 1 ≤ i := by omega
          change na.Tr (if i ≤ i then Sum.inl (ρ.states i) else Sum.inr (ρ.states i)) (w i)
            (if i + 1 ≤ i then Sum.inl (ρ.states (i + 1)) else Sum.inr (ρ.states (i + 1)))
          simp only [h1, h2, ↓reduceIte, na]
          exact ⟨ρ.weights i, ρ.step i, Rat.cast_le.mp (hN i le_rfl)⟩
        · have h1 : ¬ i ≤ N := by omega
          have h2 : ¬ i + 1 ≤ N := by omega
          change na.Tr (if i ≤ N then Sum.inl (ρ.states i) else Sum.inr (ρ.states i)) (w i)
            (if i + 1 ≤ N then Sum.inl (ρ.states (i + 1)) else Sum.inr (ρ.states (i + 1)))
          simp only [h1, h2, ↓reduceIte, na]
          exact ⟨ρ.weights i, ρ.step i, Rat.cast_le.mp (hN i hi)⟩
    · rw [Filter.frequently_atTop]
      intro K
      refine ⟨max K (N + 1), le_max_left _ _, ?_⟩
      have hgt : ¬ max K (N + 1) ≤ N := by omega
      change (if max K (N + 1) ≤ N then Sum.inl (ρ.states (max K (N + 1)))
        else Sum.inr (ρ.states (max K (N + 1)))) ∈ Set.range Sum.inr
      simp only [hgt, ↓reduceIte]
      exact ⟨ρ.states (max K (N + 1)), rfl⟩

/-- Non-universality of a `LimInf` automaton is always witnessed by a lasso word
(`main.tex:729-730`). -/
theorem exists_lasso_of_not_universal_valLimInf [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) (v : ℚ) (hnot : ¬ A.IsUniversal valLimInf v) :
    ∃ (u p : List α) (hp : p ≠ []), A.eval valLimInf (lasso u p hp) < (v : ℝ) := by
  rw [isUniversal_iff] at hnot
  push Not at hnot
  obtain ⟨w, hw⟩ := hnot
  have hreg : ((A.thresholdLang valLimInf v)ᶜ).IsRegular :=
    isRegular_compl_of_finite (A.thresholdLang_valLimInf_isRegular v)
  have hmem : w ∈ (A.thresholdLang valLimInf v)ᶜ := by
    rw [ωLanguage.mem_compl, mem_thresholdLang]
    exact not_le.mpr hw
  obtain ⟨u, p, hp, hlasso⟩ := exists_lasso_of_isRegular_nonempty hreg ⟨w, hmem⟩
  rw [ωLanguage.mem_compl, mem_thresholdLang] at hlasso
  exact ⟨u, p, hp, not_le.mp hlasso⟩

/-- Inclusion of `LimSup` automata reduces to inclusion on lasso words (`main.tex:631`). -/
theorem isIncluded_valLimSup_iff_lasso {Q₁ Q₂ : Type*} [Finite Q₁] [Finite Q₂]
    [Finite α] [Nonempty α] (A : QuantAutomaton α Q₁) (B : QuantAutomaton α Q₂) :
    A.IsIncluded B valLimSup ↔
      ∀ (u v : List α) (hv : v ≠ []),
        A.eval valLimSup (lasso u v hv) ≤ B.eval valLimSup (lasso u v hv) := by
  have := Fintype.ofFinite Q₁
  have := Fintype.ofFinite Q₂
  have := Fintype.ofFinite α
  constructor
  · intro h u v hv
    exact (isIncluded_iff.mp h) (lasso u v hv)
  · intro hlasso
    rw [isIncluded_valLimSup_iff_thresholdLang]
    intro x _
    by_contra hnot
    rw [ωLanguage.le_def, Set.not_subset] at hnot
    obtain ⟨w, hwA, hwB⟩ := hnot
    have hreg : (A.thresholdLang valLimSup x ⊓ (B.thresholdLang valLimSup x)ᶜ).IsRegular :=
      ωLanguage.IsRegular.inf (A.thresholdLang_valLimSup_isRegular x)
        (isRegular_compl_of_finite (B.thresholdLang_valLimSup_isRegular x))
    have hmem : w ∈ A.thresholdLang valLimSup x ⊓ (B.thresholdLang valLimSup x)ᶜ := ⟨hwA, hwB⟩
    obtain ⟨u, v, hv, hmem_lasso⟩ := exists_lasso_of_isRegular_nonempty hreg ⟨w, hmem⟩
    rw [ωLanguage.mem_inf, ωLanguage.mem_compl, mem_thresholdLang, mem_thresholdLang] at hmem_lasso
    exact hmem_lasso.2 (hmem_lasso.1.trans (hlasso u v hv))

end QuantAutomaton

end Papers.arxiv_2409_03569
