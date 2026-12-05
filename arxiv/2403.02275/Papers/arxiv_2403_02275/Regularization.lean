module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Navid Talebanfard,
   "Bounded-Depth Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions",
   arXiv:2403.02275, https://arxiv.org/abs/2403.02275. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02275.RegularizationSigma
public import Papers.arxiv_2403_02275.FregeUnification
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proof Regularization and the Quantitative Regularization Lemma

Formalizes Section 3.4 and Section 4 (`lm:main lemma`, Claims 18–24) of S. Gryaznov and
N. Talebanfard, *Bounded-Depth Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions*
(`arXiv:2403.02275`, `new1.tex:335-533`):

* **Definition 18 (`$d$-regular proofs`, `new1.tex:341-343`)**: `IsLevelDRegular` and threshold
  products `prodD d j = d_1 ⋯ d_j`, with the variable-width bound `card_vars_restrict_le_prodD`.
* **Greedy Phase Loop (`Claims 18–22`, `new1.tex:397-495`)**: `regularize_phase_greedy`, combining
  double counting on live children (`phaseStepBound s d_i`), Fact 21 (`card_extension_le`),
  Lemma 14 (`isWeakExpander_deleteRight_extension`), and Lemma 15 (`closure_step_by_step`).
* **Quantitative Regularization Lemma (`lm:main lemma`, `new1.tex:347-358`)**: finite-budget form
  `regularization_lemma_quantitative` exposing the witness set `𝒥` and the extension bound
  `card_extension_restrictOnV_le`. The asymptotic specialization to `m = n^{1/(2^k+1)}` lives in
  `RegularizationAsymptotic.lean`.
-/

public section

namespace Papers.arxiv_2403_02275

open Cslib Cslib.Logic.PL Finset FormulaAssignment

/-! ### Structural helpers for merged subformulas, `prodD`, and `$d$-regularity` -/

section LevelRegularity

variable {V : Type*}

/-- Cumulative fan-in product `prodD d j = d 1 * ⋯ * d j` (with `prodD d 0 = 1`). -/
@[expose] def prodD (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => prodD d j * d (j + 1)

@[simp] theorem prodD_zero (d : ℕ → ℕ) : prodD d 0 = 1 := rfl
@[simp] theorem prodD_succ (d : ℕ → ℕ) (j : ℕ) : prodD d (j + 1) = prodD d j * d (j + 1) := rfl

theorem prodD_pos {d : ℕ → ℕ} (hd : ∀ j, 1 ≤ d j) (j : ℕ) : 1 ≤ prodD d j := by
  induction j with
  | zero => simp [prodD]
  | succ j ih =>
    simp only [prodD]
    have h := hd (j + 1)
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

theorem prodD_mono {d : ℕ → ℕ} (hd : ∀ j, 1 ≤ d j) {a b : ℕ} (hab : a ≤ b) :
    prodD d a ≤ prodD d b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ih.trans (Nat.le_mul_of_pos_right _ (hd (m + 1)))

/-- Every subformula of a normal merged formula is normal. -/
theorem isNormal_of_mem_subformulas [DecidableEq V] {X Y : MFormula V}
    (hX : X.IsNormal) (hY : Y ∈ X.subformulas) : Y.IsNormal := by
  by_cases hnc : X.isConst = false
  · exact (isNormal_and_not_const_of_mem_subformulas hX hnc hY).1
  · cases X with
    | const b =>
      simp only [MFormula.subformulas_const, Finset.mem_singleton] at hY
      subst hY; exact MFormula.IsNormal.const b
    | var _ | neg _ | disj _ => simp at hnc

/-- Every merged formula of `orDepth = 0` has at most `1` variable. -/
theorem card_vars_le_one_of_orDepth_zero [DecidableEq V] {C : MFormula V}
    (h0 : C.orDepth = 0) : #C.vars ≤ 1 := by
  match C with
  | .const _ => simp
  | .var _ => simp
  | .neg a =>
    simpa using
      card_vars_le_one_of_orDepth_zero (C := a) (by simpa using h0)
  | .disj cs => simp at h0

/-- Every child of a disjunction has strictly smaller `orDepth`. -/
theorem orDepth_lt_disj {cs : List (MFormula V)} {c : MFormula V} (hc : c ∈ cs) :
    c.orDepth < (MFormula.disj cs).orDepth := by
  suffices h : c.orDepth ≤ cs.foldr (fun x acc => max x.orDepth acc) 0 by
    simp only [MFormula.orDepth_disj]; omega
  induction cs with
  | nil => simp at hc
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact le_max_left _ _
    · exact (ih hc').trans (le_max_right _ _)

/-- Variables of a disjunction equal the `biUnion` of variables of its children. -/
theorem vars_disj_eq_biUnion [DecidableEq V] (cs : List (MFormula V)) :
    (MFormula.disj cs).vars = cs.toFinset.biUnion MFormula.vars := by
  ext v
  rw [MFormula.mem_vars_disj, Finset.mem_biUnion]
  simp only [List.mem_toFinset]

/-- `restrict σ C` can be a disjunction only when `C` itself is a disjunction. -/
theorem restrict_eq_disj_imp_src_disj [DecidableEq V] (σ : FormulaAssignment V)
    {C : MFormula V} {us : List (MFormula V)} (heq : restrict σ C = .disj us) :
    ∃ cs, C = .disj cs := by
  cases C with
  | const b => rw [restrict_const] at heq; simp at heq
  | var v =>
    by_cases hex : ∃ b, (MFormula.var v, b) ∈ σ.pairs
    · obtain ⟨b, hb⟩ := hex; rw [restrict_var_of_mem σ hb] at heq; simp at heq
    · push Not at hex; rw [restrict_var_of_notMem σ hex] at heq; simp at heq
  | neg a =>
    rw [restrict_neg] at heq
    cases h : restrict σ a <;> simp [h] at heq
  | disj cs => exact ⟨cs, rfl⟩

/-- If restricting a normal disjunction yields an atomic-or-negated formula `x`, then `x` is the
restriction of some child `c ∈ cs`. -/
theorem restrict_disj_atomicOrNeg_exists_child [DecidableEq V] (σ : FormulaAssignment V)
    {cs : List (MFormula V)} (hC : (MFormula.disj cs).IsNormal)
    {x : MFormula V} (hx : x.isAtomicOrNeg = true)
    (heq : restrict σ (.disj cs) = x) :
    ∃ c ∈ cs, restrict σ c = x := by
  rw [restrict_disj_eq] at heq
  have hsub := biUnion_disjuncts_image_restrict_subset σ fun c hc => (hC.disj_mem hc).2
  set S := cs.toFinset.image (restrict σ)
  have hSnorm : ∀ s ∈ S, s.IsNormal := by
    intro s hs; obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict σ c
  have hmk_eq : MFormula.mkOr S = x := by
    cases hc' : MFormula.mkOr S with
    | const _ | var _ | neg _ =>
      rw [hc'] at heq; dsimp only [applyWeakening] at heq; exact heq
    | disj vs =>
      rw [hc'] at heq; dsimp only [applyWeakening] at heq
      by_cases hwk : ∃ ds, (MFormula.disj ds, true) ∈ σ.pairs ∧ ds.toFinset ⊆ vs.toFinset
      · simp only [hwk, ↓reduceIte] at heq; rw [← heq] at hx; simp at hx
      · simp only [hwk, ↓reduceIte] at heq; rw [← heq] at hx; simp at hx
  have hnt : MFormula.const true ∉ S.biUnion MFormula.disjuncts := by
    intro ht
    have h1 : MFormula.mkOr S = .const true := by
      exact MFormula.mkOr_eq_const_true ht
    rw [hmk_eq] at h1; rw [h1] at hx; simp at hx
  have hdisj := MFormula.disjuncts_mkOr_of_not_mem hSnorm hnt
  rw [hmk_eq] at hdisj
  have hx_mem : x ∈ x.disjuncts := by
    cases x <;> simp at hx ⊢
  have hxS : x ∈ S := hsub (hdisj ▸ hx_mem)
  obtain ⟨c, hc, hcx⟩ := Finset.mem_image.1 hxS
  exact ⟨c, List.mem_toFinset.1 hc, hcx⟩

/-- Combined child traceability for `restrict σ (ρ.restrictFormula D) = .disj us`. -/
theorem mem_disj_restrict_var_formula [DecidableEq V] (ρ : VarAssign V)
    (σ : FormulaAssignment V) {D : MFormula V} (hD : D.IsNormal)
    {us : List (MFormula V)} (heq : restrict σ (ρ.restrictFormula D) = .disj us) :
    ∃ cs, D = .disj cs ∧ ∀ u ∈ us, ∃ c ∈ cs, restrict σ (ρ.restrictFormula c) = u := by
  obtain ⟨vs, hvs⟩ := restrict_eq_disj_imp_src_disj σ heq
  obtain ⟨cs, rfl⟩ := restrict_eq_disj_imp_src_disj ρ.toFormulaAssignment hvs
  refine ⟨cs, rfl, fun u hu => ?_⟩
  have hvs_norm : (MFormula.disj vs).IsNormal := hvs ▸ isNormal_restrict _ _
  obtain ⟨v, hv, hvu⟩ := mem_disj_restrict_exists_child σ hvs_norm (hvs ▸ heq) hu
  obtain ⟨c, hc, hcv⟩ := mem_disj_restrict_exists_child ρ.toFormulaAssignment hD hvs hv
  exact ⟨c, hc, by rw [VarAssign.restrictFormula_eq, hcv, hvu]⟩

/-- Combined atomic-or-negated child traceability for
`restrict σ (ρ.restrictFormula (.disj cs))`. -/
theorem restrict_var_formula_disj_atomicOrNeg [DecidableEq V] (ρ : VarAssign V)
    (σ : FormulaAssignment V) {cs : List (MFormula V)} (hD : (MFormula.disj cs).IsNormal)
    {x : MFormula V} (hx : x.isAtomicOrNeg = true)
    (heq : restrict σ (ρ.restrictFormula (.disj cs)) = x) :
    ∃ c ∈ cs, restrict σ (ρ.restrictFormula c) = x := by
  cases hρ : ρ.restrictFormula (.disj cs) with
  | const b =>
    rw [hρ, restrict_const] at heq; rw [← heq] at hx; simp at hx
  | var v =>
    have hv_at : (MFormula.var v).isAtomicOrNeg = true := rfl
    obtain ⟨c, hc, hcv⟩ :=
      restrict_disj_atomicOrNeg_exists_child ρ.toFormulaAssignment hD hv_at hρ
    exact ⟨c, hc, by rw [VarAssign.restrictFormula_eq, hcv, ← hρ, heq]⟩
  | neg a =>
    have ha_at : (MFormula.neg a).isAtomicOrNeg = true := rfl
    obtain ⟨c, hc, hca⟩ :=
      restrict_disj_atomicOrNeg_exists_child ρ.toFormulaAssignment hD ha_at hρ
    exact ⟨c, hc, by rw [VarAssign.restrictFormula_eq, hca, ← hρ, heq]⟩
  | disj vs =>
    have hvs_norm : (MFormula.disj vs).IsNormal := hρ ▸ isNormal_restrict _ _
    obtain ⟨v, hv, hvx⟩ := restrict_disj_atomicOrNeg_exists_child σ hvs_norm hx (hρ ▸ heq)
    obtain ⟨c, hc, hcv⟩ := mem_disj_restrict_exists_child ρ.toFormulaAssignment hD hρ hv
    exact ⟨c, hc, by rw [VarAssign.restrictFormula_eq, hcv, hvx]⟩

/-- All merged subformulas of a binary proof `π`. -/
@[expose] noncomputable def proofMSubformulas [DecidableEq V] (π : List (BFormula V)) :
    Finset (MFormula V) :=
  (π.map MFormula.merge).toFinset.biUnion MFormula.subformulas

theorem isNormal_of_mem_proofMSubformulas [DecidableEq V] {π : List (BFormula V)}
    {D : MFormula V} (hD : D ∈ proofMSubformulas π) : D.IsNormal := by
  obtain ⟨M, hM, hDM⟩ := Finset.mem_biUnion.1 hD
  obtain ⟨f, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hM)
  exact isNormal_of_mem_subformulas (MFormula.isNormal_merge f) hDM

theorem subformulas_subset_proofMSubformulas [DecidableEq V] {π : List (BFormula V)}
    {D : MFormula V} (hD : D ∈ proofMSubformulas π) : D.subformulas ⊆ proofMSubformulas π := by
  obtain ⟨M, hM, hDM⟩ := Finset.mem_biUnion.1 hD
  intro x hx
  exact Finset.mem_biUnion.2 ⟨M, hM, MFormula.subformulas_trans hx hDM⟩

/-- The number of non-constant merged subformulas of `π` is at most `proofSubformulaCount π`. -/
theorem card_nonconst_proofMSubformulas_le [DecidableEq V] (π : List (BFormula V)) :
    #((proofMSubformulas π).filter fun C => C.isConst = false) ≤ proofSubformulaCount π := by
  have hsub : ((proofMSubformulas π).filter fun C => C.isConst = false) ⊆
      (proofSubformulas π).image MFormula.merge := by
    intro x hx
    obtain ⟨hxM, hxnc⟩ := Finset.mem_filter.1 hx
    obtain ⟨M, hM, hxsub⟩ := Finset.mem_biUnion.1 hxM
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hM)
    obtain ⟨g, hgf, hgx⟩ := MFormula.mem_subformulas_merge hxsub hxnc
    exact Finset.mem_image.2 ⟨g, Finset.mem_biUnion.2 ⟨f, List.mem_toFinset.2 hf, hgf⟩, hgx⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Definition 18 (`$d$-regularity` up to level `k`, `new1.tex:341-343, 395`)**:
every formula `D ∈ ℱ` at level `D.orDepth ≤ k` restricts under `(ρ, σ)` to a formula of top
in-degree at most `d D.orDepth`. -/
@[expose] def IsLevelDRegular [DecidableEq V] (d : ℕ → ℕ) (k : ℕ) (ℱ : Finset (MFormula V))
    (ρ : VarAssign V) (σ : FormulaAssignment V) : Prop :=
  ∀ D ∈ ℱ, D.orDepth ≤ k → (restrict σ (ρ.restrictFormula D)).inDegree ≤ d D.orDepth

/-- Every formula at level `≤ j` in a level-`d`-regular restricted family depends on at most
`prodD d D.orDepth` variables (`new1.tex:362, 436`). -/
theorem card_vars_restrict_le_prodD [DecidableEq V] {d : ℕ → ℕ} (hd0 : d 0 = 1)
    (hd_pos : ∀ m, 1 ≤ d m) {k : ℕ} {ℱ : Finset (MFormula V)}
    (hℱ_norm : ∀ D ∈ ℱ, D.IsNormal) (hℱ_sub : ∀ D ∈ ℱ, D.subformulas ⊆ ℱ)
    {ρ : VarAssign V} {σ : FormulaAssignment V}
    (hreg : IsLevelDRegular d k ℱ ρ σ)
    {D : MFormula V} (hD : D ∈ ℱ) (hDlev : D.orDepth ≤ k) :
    #(restrict σ (ρ.restrictFormula D)).vars ≤ prodD d D.orDepth := by
  have hDn : D.IsNormal := hℱ_norm D hD
  match D with
  | .const b =>
    rw [VarAssign.restrictFormula_eq, restrict_const, restrict_const]
    simp
  | .var v =>
    have h1 : (ρ.restrictFormula (.var v)).vars ⊆ {v} := by
      rw [VarAssign.restrictFormula_eq]
      simpa using vars_restrict_subset ρ.toFormulaAssignment (.var v)
    have hle : #(restrict σ (ρ.restrictFormula (.var v))).vars ≤ #({v} : Finset V) :=
      Finset.card_le_card ((vars_restrict_subset σ _).trans h1)
    simpa [prodD] using hle
  | .neg a =>
    have ha_mem : a ∈ ℱ :=
      hℱ_sub (.neg a) hD
        (by rw [MFormula.subformulas_neg]; exact Finset.mem_insert_of_mem a.self_mem_subformulas)
    have ha_lev : a.orDepth ≤ k := by simpa using hDlev
    have hIH := card_vars_restrict_le_prodD hd0 hd_pos hℱ_norm hℱ_sub hreg ha_mem ha_lev
    rw [VarAssign.restrictFormula_eq, restrict_neg, restrict_mkNeg, MFormula.vars_mkNeg,
      MFormula.orDepth_neg, ← VarAssign.restrictFormula_eq]
    exact hIH
  | .disj cs =>
    cases hres : restrict σ (ρ.restrictFormula (.disj cs)) with
    | const _ => simp
    | var _ =>
      simp only [MFormula.vars_var, Finset.card_singleton]
      exact prodD_pos hd_pos _
    | neg a =>
      have hat : (MFormula.neg a).isAtomicOrNeg = true := rfl
      obtain ⟨c, hc, hceq⟩ := restrict_var_formula_disj_atomicOrNeg ρ σ hDn hat hres
      have hc_mem : c ∈ ℱ :=
        hℱ_sub (.disj cs) hD
          (MFormula.mem_subformulas_disj.2 (Or.inr ⟨c, hc, c.self_mem_subformulas⟩))
      have hclt : c.orDepth < (MFormula.disj cs).orDepth := orDepth_lt_disj hc
      have hIH := card_vars_restrict_le_prodD hd0 hd_pos hℱ_norm hℱ_sub hreg hc_mem
        (le_trans hclt.le hDlev)
      rw [← hceq]
      exact hIH.trans (prodD_mono hd_pos hclt.le)
    | disj us =>
      have hdeg : us.length ≤ d (MFormula.disj cs).orDepth := by
        have h := hreg (.disj cs) hD hDlev
        rwa [hres, MFormula.inDegree_disj] at h
      have hchild : ∀ u ∈ us, #u.vars ≤ prodD d ((MFormula.disj cs).orDepth - 1) := by
        intro u hu
        obtain ⟨cs', hcs_eq, htr⟩ := mem_disj_restrict_var_formula ρ σ hDn hres
        rcases MFormula.disj.inj hcs_eq with rfl
        obtain ⟨c, hc, hcu⟩ := htr u hu
        have hc_mem : c ∈ ℱ :=
          hℱ_sub (.disj cs) hD
            (MFormula.mem_subformulas_disj.2 (Or.inr ⟨c, hc, c.self_mem_subformulas⟩))
        have hclt : c.orDepth < (MFormula.disj cs).orDepth := orDepth_lt_disj hc
        have hIH := card_vars_restrict_le_prodD hd0 hd_pos hℱ_norm hℱ_sub hreg hc_mem
          (le_trans hclt.le hDlev)
        rw [← hcu]
        exact hIH.trans (prodD_mono hd_pos (by omega))
      have hpos : 1 ≤ (MFormula.disj cs).orDepth := by simp
      have hprod_eq : prodD d (MFormula.disj cs).orDepth =
          prodD d ((MFormula.disj cs).orDepth - 1) * d (MFormula.disj cs).orDepth := by
        cases hm : (MFormula.disj cs).orDepth with
        | zero => omega
        | succ m => simp [prodD]
      rw [vars_disj_eq_biUnion, hprod_eq]
      calc #(us.toFinset.biUnion MFormula.vars)
          ≤ ∑ u ∈ us.toFinset, #u.vars := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ us.toFinset, prodD d ((MFormula.disj cs).orDepth - 1) :=
            Finset.sum_le_sum fun u hu => hchild u (List.mem_toFinset.1 hu)
        _ = #us.toFinset * prodD d ((MFormula.disj cs).orDepth - 1) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ us.length * prodD d ((MFormula.disj cs).orDepth - 1) :=
            Nat.mul_le_mul_right _ (List.toFinset_card_le us)
        _ ≤ d (MFormula.disj cs).orDepth * prodD d ((MFormula.disj cs).orDepth - 1) :=
            Nat.mul_le_mul_right _ hdeg
        _ = prodD d ((MFormula.disj cs).orDepth - 1) * d (MFormula.disj cs).orDepth :=
          Nat.mul_comm _ _
termination_by sizeOf D
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem hc
    simp_wf; omega
  · have hlt := List.sizeOf_lt_of_mem hc
    simp_wf; omega

end LevelRegularity

/-! ### Step-count bound and greedy Phase-`i` loop (`Claims 18–22`) -/

section GreedyPhase

variable {L V : Type*}

/-- Elementary step bound `Q(s, d_i)` for Phase `i` (`Claim 20`, `new1.tex:446-460`):
`0` if `s ≤ d_i`, and `⌊(s / d_i) * log s⌋₊ + 1` otherwise. -/
@[expose] noncomputable def phaseStepBound (s d_i : ℕ) : ℕ :=
  if s ≤ d_i then 0 else Nat.floor (((s : ℝ) / (d_i : ℝ)) * Real.log (s : ℝ)) + 1

theorem phaseStepBound_eq_zero {s d_i : ℕ} (h : s ≤ d_i) : phaseStepBound s d_i = 0 := by
  simp [phaseStepBound, h]

theorem phaseStepBound_eq_of_lt {s d_i : ℕ} (h : d_i < s) :
    phaseStepBound s d_i = Nat.floor (((s : ℝ) / (d_i : ℝ)) * Real.log (s : ℝ)) + 1 := by
  have hnot : ¬ s ≤ d_i := by omega
  simp [phaseStepBound, hnot]

/-- For `1 ≤ d_i < s`, `(1 - d_i / s) ^ (phaseStepBound s d_i) * s < 1`. -/
theorem pow_one_sub_div_mul_lt_one {s d_i : ℕ} (hd : 1 ≤ d_i) (hlt : d_i < s) :
    (1 - (d_i : ℝ) / (s : ℝ)) ^ (phaseStepBound s d_i) * (s : ℝ) < 1 := by
  have hnot : ¬ s ≤ d_i := by omega
  simp only [phaseStepBound, hnot, ↓reduceIte]
  set Q := Nat.floor (((s : ℝ) / (d_i : ℝ)) * Real.log (s : ℝ)) + 1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hd_pos : (0 : ℝ) < (d_i : ℝ) := by exact_mod_cast (show 0 < d_i by omega)
  have hds_lt : (d_i : ℝ) / (s : ℝ) < 1 := (div_lt_one hs_pos).2 (by exact_mod_cast hlt)
  have hbase_pos : 0 ≤ 1 - (d_i : ℝ) / (s : ℝ) := by linarith
  have hexp_base : 1 - (d_i : ℝ) / (s : ℝ) ≤ Real.exp (-((d_i : ℝ) / (s : ℝ))) := by
    linarith [Real.add_one_le_exp (-((d_i : ℝ) / (s : ℝ)))]
  have hpow : (1 - (d_i : ℝ) / (s : ℝ)) ^ Q ≤ Real.exp (-((d_i : ℝ) / (s : ℝ)) * (Q : ℝ)) := by
    calc (1 - (d_i : ℝ) / (s : ℝ)) ^ Q
        ≤ (Real.exp (-((d_i : ℝ) / (s : ℝ)))) ^ Q := pow_le_pow_left₀ hbase_pos hexp_base Q
      _ = Real.exp ((Q : ℝ) * -((d_i : ℝ) / (s : ℝ))) := (Real.exp_nat_mul _ Q).symm
      _ = Real.exp (-((d_i : ℝ) / (s : ℝ)) * (Q : ℝ)) := by ring_nf
  have hQ_gt : ((s : ℝ) / (d_i : ℝ)) * Real.log (s : ℝ) < (Q : ℝ) := by
    have h := Nat.lt_floor_add_one (((s : ℝ) / (d_i : ℝ)) * Real.log (s : ℝ))
    simpa [Q] using h
  have hlog_lt : Real.log (s : ℝ) < ((d_i : ℝ) / (s : ℝ)) * (Q : ℝ) := by
    have hmul : (d_i : ℝ) / (s : ℝ) * (((s : ℝ) / (d_i : ℝ)) * Real.log (s : ℝ)) <
        (d_i : ℝ) / (s : ℝ) * (Q : ℝ) :=
      mul_lt_mul_of_pos_left hQ_gt (div_pos hd_pos hs_pos)
    have hcancel : (d_i : ℝ) / (s : ℝ) * ((s : ℝ) / (d_i : ℝ)) = 1 := by
      field_simp [hs_pos.ne', hd_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  calc (1 - (d_i : ℝ) / (s : ℝ)) ^ Q * (s : ℝ)
      ≤ Real.exp (-((d_i : ℝ) / (s : ℝ)) * (Q : ℝ)) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hpow hs_pos.le
    _ = Real.exp (-((d_i : ℝ) / (s : ℝ)) * (Q : ℝ)) * Real.exp (Real.log (s : ℝ)) := by
        rw [Real.exp_log hs_pos]
    _ = Real.exp (Real.log (s : ℝ) - ((d_i : ℝ) / (s : ℝ)) * (Q : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
    _ < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

/-- The live children of `C` w.r.t. `S|_ρ` (empty unless `C` is a disjunction). -/
private noncomputable def liveChildren [Fintype L] [Fintype V] [DecidableEq V]
    (S : LinearSystem L V) (r : ℝ) (ρ : VarAssign V) : MFormula V → Finset (MFormula V)
  | .disj vs => by
    classical exact vs.toFinset.filter fun v => (S.restrictOnV ρ).IsLive r v
  | _ => ∅

/-- Bad level-`i` formulas in `ℱ` (`ℋ_{i,q}`, `new1.tex:401`): those `D ∈ ℱ` with `D.orDepth = i`
whose restricted form `D|_{ρ_{i-1}}|_{σ_{i-1}}|_ρ` has strictly more than `d_i` live children w.r.t.
`S|_ρ`. -/
private noncomputable def badSet [Fintype L] [Fintype V] [DecidableEq V]
    (S : LinearSystem L V) (r : ℝ) (i d_i : ℕ) (ℱ : Finset (MFormula V))
    (ρ_prev : VarAssign V) (σ_prev : FormulaAssignment V) (ρ : VarAssign V) :
    Finset (MFormula V) := by
  classical
  exact ℱ.filter fun D =>
    D.orDepth = i ∧
      d_i < #(liveChildren S r ρ (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D))))

/-- Helper: every live child `u` of `ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D))`
traces back to a non-constant strict subformula `c ∈ D.subformulas` with `c.orDepth < D.orDepth`. -/
private theorem liveChild_trace [Fintype L] [Fintype V] [DecidableEq V]
    (S : LinearSystem L V) (r : ℝ) (ρ_prev ρ : VarAssign V) (σ_prev : FormulaAssignment V)
    {D : MFormula V} (hD : D.IsNormal) {u : MFormula V}
    (hu : u ∈ liveChildren S r ρ (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D)))) :
    ∃ cs, D = .disj cs ∧ ∃ c ∈ cs, c.isConst = false ∧ c.orDepth < D.orDepth ∧
      ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula c)) = u ∧
      (S.restrictOnV ρ).IsLive r u ∧ Disjoint u.vars ρ.dom := by
  classical
  cases hA : ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D)) with
  | const _ | var _ | neg _ => simp [liveChildren, hA] at hu
  | disj vs =>
    rw [hA, liveChildren, Finset.mem_filter] at hu
    have hu_mem : u ∈ vs := List.mem_toFinset.1 hu.1
    have hu_live : (S.restrictOnV ρ).IsLive r u := hu.2
    obtain ⟨ws, hws⟩ := restrict_eq_disj_imp_src_disj ρ.toFormulaAssignment hA
    have hws_norm : (MFormula.disj ws).IsNormal := hws ▸ isNormal_restrict _ _
    obtain ⟨w, hw, hwu⟩ := mem_disj_restrict_exists_child ρ.toFormulaAssignment hws_norm (hws ▸ hA)
      hu_mem
    obtain ⟨cs, rfl, htr⟩ := mem_disj_restrict_var_formula ρ_prev σ_prev hD hws
    obtain ⟨c, hc, hcw⟩ := htr w hw
    have hc_nc : c.isConst = false := by
      have hat := (hD.disj_mem hc).2
      cases c <;> simp at hat ⊢
    have hu_disj : Disjoint u.vars ρ.dom := by
      have hsub1 : u.vars ⊆ (MFormula.disj vs).vars := fun x hx =>
        MFormula.mem_vars_disj.2 ⟨u, hu_mem, hx⟩
      have hsub2 : (MFormula.disj vs).vars ⊆
          (restrict σ_prev (ρ_prev.restrictFormula (.disj cs))).vars \ ρ.dom :=
        hA ▸ VarAssign.vars_restrictFormula_subset ρ _
      exact Finset.disjoint_left.2 fun x hx => (Finset.mem_sdiff.1 (hsub2 (hsub1 hx))).2
    exact ⟨cs, rfl, c, hc, hc_nc, orDepth_lt_disj hc,
      by rw [hcw, VarAssign.restrictFormula_eq, hwu], hu_live, hu_disj⟩

/-- **Claim 19 (`cl:main-lemma-2`, `new1.tex:439-444`)**:
`badSet` shrinks monotonically under any safe extension `ρ'` of `ρ`. -/
private theorem badSet_subset_of_extends [Fintype L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hc : 0 < c) (hr : 0 ≤ r)
    {i d_i W_prev : ℕ} {ℱ : Finset (MFormula V)}
    (hℱ_norm : ∀ D ∈ ℱ, D.IsNormal) (hℱ_sub : ∀ D ∈ ℱ, D.subformulas ⊆ ℱ)
    {ρ_prev ρ ρ' : VarAssign V} (hext : ρ'.Extends ρ) (hDNF' : S.DoesNotFalsify ρ')
    (hSρ : (S.restrictOnV ρ).IsWeaklyExpanding r Δ (c / 2))
    (hSρ' : (S.restrictOnV ρ').IsWeaklyExpanding r Δ (c / 2))
    {σ_prev : FormulaAssignment V}
    (hW_prev : ∀ D ∈ ℱ, D.orDepth < i → #(restrict σ_prev (ρ_prev.restrictFormula D)).vars ≤ W_prev)
    (hW_le : (W_prev : ℝ) ≤ (c / 2) * r / 2) :
    badSet S r i d_i ℱ ρ_prev σ_prev ρ' ⊆ badSet S r i d_i ℱ ρ_prev σ_prev ρ := by
  classical
  intro D hD
  rw [badSet, Finset.mem_filter] at hD ⊢
  refine ⟨hD.1, hD.2.1, ?_⟩
  set B := restrict σ_prev (ρ_prev.restrictFormula D)
  have hBn : B.IsNormal := isNormal_restrict _ _
  have hstep : ρ'.restrictFormula B = ρ'.restrictFormula (ρ.restrictFormula B) :=
    (VarAssign.restrictFormula_restrictFormula_of_extends hext hBn).symm
  cases hA' : ρ'.restrictFormula B with
  | const _ | var _ | neg _ =>
    have hlt : d_i < #(liveChildren S r ρ' (ρ'.restrictFormula B)) := hD.2.2
    rw [hA'] at hlt
    simp [liveChildren] at hlt
  | disj vs' =>
    have hA'_eq : ρ'.restrictFormula (ρ.restrictFormula B) = .disj vs' := hstep ▸ hA'
    obtain ⟨vs, hA⟩ := restrict_eq_disj_imp_src_disj ρ'.toFormulaAssignment hA'_eq
    have hvs_norm : (MFormula.disj vs).IsNormal := hA ▸ isNormal_restrict _ _
    -- Map each live child `v' ∈ vs'` back to a live child `v ∈ vs` via `ρ'.restrictFormula v = v'`.
    have hback : ∀ v' ∈ liveChildren S r ρ' (ρ'.restrictFormula B),
        ∃ v ∈ liveChildren S r ρ (ρ.restrictFormula B), ρ'.restrictFormula v = v' := by
      intro v' hv'
      rw [hA', liveChildren, Finset.mem_filter] at hv'
      obtain ⟨v, hv_mem, hvv'⟩ :=
        mem_disj_restrict_exists_child ρ'.toFormulaAssignment hvs_norm (hA ▸ hA'_eq)
          (List.mem_toFinset.1 hv'.1)
      change ρ'.restrictFormula v = v' at hvv'
      -- Bound `#v.vars ≤ W_prev` by tracing `v` back to a child of `D`.
      obtain ⟨ws, hws⟩ := restrict_eq_disj_imp_src_disj ρ.toFormulaAssignment hA
      have hws_norm : (MFormula.disj ws).IsNormal := hws ▸ isNormal_restrict _ _
      obtain ⟨w, hw, hwv⟩ := mem_disj_restrict_exists_child ρ.toFormulaAssignment hws_norm
        (hws ▸ hA) hv_mem
      obtain ⟨cs, hDeq, htr⟩ := mem_disj_restrict_var_formula ρ_prev σ_prev (hℱ_norm D hD.1) hws
      obtain ⟨c0, hc0, hc0w⟩ := htr w hw
      have hc0_mem : c0 ∈ ℱ :=
        hℱ_sub D hD.1
          (hDeq ▸ MFormula.mem_subformulas_disj.2 (Or.inr ⟨c0, hc0, c0.self_mem_subformulas⟩))
      have hc0_lt : c0.orDepth < i := hD.2.1 ▸ hDeq ▸ orDepth_lt_disj hc0
      have hv_w : (#v.vars : ℝ) ≤ (c / 2) * r / 2 := by
        have h1 : #v.vars ≤ #w.vars := by
          rw [← hwv]; exact Finset.card_le_card (vars_restrict_subset _ w)
        have h2 : #w.vars ≤ W_prev := hc0w ▸ hW_prev c0 hc0_mem hc0_lt
        exact (Nat.cast_le.2 (h1.trans h2)).trans hW_le
      have hv'_w : (#(ρ'.restrictFormula v).vars : ℝ) ≤ (c / 2) * r / 2 :=
        (Nat.cast_le.2 (Finset.card_le_card (vars_restrict_subset _ v))).trans hv_w
      have hv_live : (S.restrictOnV ρ).IsLive r v := by
        constructor <;> intro hf
        · exact hv'.2.1 (hvv' ▸ isForced_restrictOnV_of_extends hext hDNF' hSρ (by positivity) hr
            hSρ' (by positivity) hv_w hf hv'_w)
        · exact hv'.2.2 (hvv' ▸ isForced_restrictOnV_of_extends hext hDNF' hSρ (by positivity) hr
            hSρ' (by positivity) hv_w hf hv'_w)
      exact ⟨v, by rw [hA, liveChildren, Finset.mem_filter]; exact ⟨List.mem_toFinset.2 hv_mem,
        hv_live⟩,
        hvv'⟩
    choose f hf_mem hf_eq using hback
    have hcard_le : #(liveChildren S r ρ' (ρ'.restrictFormula B)) ≤
        #(liveChildren S r ρ (ρ.restrictFormula B)) := by
      refine Finset.card_le_card_of_injOn
        (fun x => if hx : x ∈ liveChildren S r ρ' (ρ'.restrictFormula B)
        then f x hx else x) ?_ ?_
      · intro x hx
        have hx' : x ∈ liveChildren S r ρ' (ρ'.restrictFormula B) := Finset.mem_coe.1 hx
        simp only [Finset.mem_coe, hx', ↓reduceDIte]
        exact hf_mem x hx'
      · intro x hx y hy hxy
        have hx' : x ∈ liveChildren S r ρ' (ρ'.restrictFormula B) := Finset.mem_coe.1 hx
        have hy' : y ∈ liveChildren S r ρ' (ρ'.restrictFormula B) := Finset.mem_coe.1 hy
        simp only [hx', hy', ↓reduceDIte] at hxy
        rw [← hf_eq x hx', ← hf_eq y hy', hxy]
    exact lt_of_lt_of_le hD.2.2 hcard_le

/-- **Phase-`i` Greedy Loop (`Claims 18–22`, `new1.tex:399-494`)**:
starting from `(𝒥_prev, ρ_prev, σ_prev)`, greedily sets live children of `badSet` to `true` via
their closures, terminating in at most `phaseStepBound s d_i` steps with `badSet = ∅`. -/
private theorem regularize_phase_greedy [Fintype L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsBoundaryExpanding r Δ c) (hc : 0 < c) (hr : 1 ≤ r) (hcΔ : c ≤ Δ)
    {i d_i W_prev : ℕ} (hd_i : 1 ≤ d_i)
    {ℱ : Finset (MFormula V)}
    (hℱ_norm : ∀ D ∈ ℱ, D.IsNormal) (hℱ_sub : ∀ D ∈ ℱ, D.subformulas ⊆ ℱ)
    {𝒥_prev : Finset V} {ρ_prev : VarAssign V} {σ_prev : FormulaAssignment V}
    (hdom_prev : ρ_prev.dom = S.incidenceGraph.extension r 𝒥_prev)
    (hsat_prev : S.SatisfiesOn (S.incidenceGraph.closure r 𝒥_prev) ρ_prev.val)
    (hW_prev : ∀ D ∈ ℱ, D.orDepth < i → #(restrict σ_prev (ρ_prev.restrictFormula D)).vars ≤ W_prev)
    (hW_le : (W_prev : ℝ) ≤ (c / 2) * r / 2)
    (hBudget : ((1 + (Δ : ℝ) / c) / 2) *
      ((#𝒥_prev + phaseStepBound (#(ℱ.filter fun C => C.isConst = false)) d_i * W_prev : ℕ) : ℝ) ≤
      c * r / 4) :
    ∃ (𝒥 : Finset V) (ρ : VarAssign V),
      𝒥_prev ⊆ 𝒥 ∧
      #𝒥 ≤ #𝒥_prev + phaseStepBound (#(ℱ.filter fun C => C.isConst = false)) d_i * W_prev ∧
      ρ.Extends ρ_prev ∧
      ρ.dom = S.incidenceGraph.extension r 𝒥 ∧
      S.SatisfiesOn (S.incidenceGraph.closure r 𝒥) ρ.val ∧
      S.DoesNotFalsify ρ ∧
      (S.restrictOnV ρ).IsWeaklyExpanding r Δ (c / 2) ∧
      badSet S r i d_i ℱ ρ_prev σ_prev ρ = ∅ := by
  classical
  set s := #(ℱ.filter fun C => C.isConst = false)
  set Q := phaseStepBound s d_i
  have hr0 : 0 ≤ r := by linarith
  have hfact_coeff : (1 : ℝ) ≤ (1 + (Δ : ℝ) / c) / 2 := by
    have : (1 : ℝ) ≤ (Δ : ℝ) / c := (one_le_div hc).2 hcΔ
    linarith
  have hExt_of_card : ∀ 𝒥' : Finset V, #𝒥' ≤ #𝒥_prev + Q * W_prev →
      (#(S.incidenceGraph.extension r 𝒥') : ℝ) ≤ c * r / 4 := by
    intro 𝒥' hle
    have hleR : (#𝒥' : ℝ) ≤ ((#𝒥_prev + Q * W_prev : ℕ) : ℝ) := by exact_mod_cast hle
    have hJ'half : (#𝒥' : ℝ) ≤ c * r / 2 := by
      have h1 : (#𝒥' : ℝ) ≤ ((1 + (Δ : ℝ) / c) / 2) * (#𝒥' : ℝ) := by nlinarith
      have h2 : ((1 + (Δ : ℝ) / c) / 2) * (#𝒥' : ℝ) ≤ c * r / 4 :=
        (mul_le_mul_of_nonneg_left hleR (by positivity)).trans hBudget
      linarith
    exact (hS.card_extension_le hc hr0 hcΔ hJ'half).trans
      ((mul_le_mul_of_nonneg_left hleR (by positivity)).trans hBudget)
  -- Helper: double counting on any nonempty `badSet` shows `d_i < s` and yields a frequent live
  -- child.
  have hdouble_count : ∀ (ρ : VarAssign V),
      let H := badSet S r i d_i ℱ ρ_prev σ_prev ρ
      H.Nonempty →
      d_i < s ∧ ∃ u₀ : MFormula V,
        (S.restrictOnV ρ).IsLive r u₀ ∧ Disjoint u₀.vars ρ.dom ∧ #u₀.vars ≤ W_prev ∧
        (d_i : ℝ) * (#H : ℝ) < (s : ℝ) *
          (#(H.filter fun D => u₀ ∈ liveChildren S r ρ
            (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D)))) : ℝ) := by
    intro ρ H hHne
    let ℒ : Finset (MFormula V) := H.biUnion fun D =>
      liveChildren S r ρ (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D)))
    have hℒ_sub : ℒ ⊆ (ℱ.filter fun C => C.isConst = false).image
        (fun c0 => ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula c0))) := by
      intro u hu
      obtain ⟨D, hDH, huD⟩ := Finset.mem_biUnion.1 hu
      have hDF : D ∈ ℱ := (Finset.mem_filter.1 hDH).1
      obtain ⟨cs, hDeq, c0, hc0, hc0nc, -, hcu, -, -⟩ :=
        liveChild_trace S r ρ_prev ρ σ_prev (hℱ_norm D hDF) huD
      have hc0F : c0 ∈ ℱ :=
        hℱ_sub D hDF (hDeq ▸ MFormula.mem_subformulas_disj.2 (Or.inr ⟨c0, hc0,
          c0.self_mem_subformulas⟩))
      exact Finset.mem_image.2 ⟨c0, Finset.mem_filter.2 ⟨hc0F, hc0nc⟩, hcu⟩
    have hℒ_card : #ℒ ≤ s := (Finset.card_le_card hℒ_sub).trans Finset.card_image_le
    have hℒ_ne : ℒ.Nonempty := by
      obtain ⟨D, hDH⟩ := hHne
      have hgt : d_i < #(liveChildren S r ρ
          (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D)))) :=
        (Finset.mem_filter.1 hDH).2.2
      have hpos : 0 < #(liveChildren S r ρ
          (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D)))) := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
      exact ⟨u, Finset.mem_biUnion.2 ⟨D, hDH, hu⟩⟩
    let cnt : MFormula V → ℕ := fun u =>
      #(H.filter fun D => u ∈ liveChildren S r ρ
        (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D))))
    obtain ⟨u₀, hu₀ℒ, hu₀max⟩ := Finset.exists_max_image ℒ cnt hℒ_ne
    have hsum_eq : ∑ D ∈ H, #(liveChildren S r ρ
        (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D)))) =
        ∑ u ∈ ℒ, cnt u := by
      simp only [cnt, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D hDH => ?_
      have hsubD : liveChildren S r ρ
          (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D))) ⊆ ℒ :=
        Finset.subset_biUnion_of_mem
          (fun D' => liveChildren S r ρ
            (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D')))) hDH
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsubD]
    have hlow : d_i * #H < ∑ D ∈ H, #(liveChildren S r ρ
        (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D)))) := by
      have h1 : d_i * #H = ∑ _D ∈ H, d_i := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1]
      exact Finset.sum_lt_sum_of_nonempty hHne fun D hDH => (Finset.mem_filter.1 hDH).2.2
    have hup : ∑ u ∈ ℒ, cnt u ≤ s * cnt u₀ := by
      calc ∑ u ∈ ℒ, cnt u ≤ ∑ _u ∈ ℒ, cnt u₀ := Finset.sum_le_sum hu₀max
        _ = #ℒ * cnt u₀ := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ s * cnt u₀ := Nat.mul_le_mul_right _ hℒ_card
    have hkey : d_i * #H < s * cnt u₀ := hlow.trans_le (hsum_eq ▸ hup)
    have hcnt_le : cnt u₀ ≤ #H := Finset.card_filter_le _ _
    have hlt_s : d_i < s := by
      by_contra hge; push Not at hge
      have h1 : s * cnt u₀ ≤ d_i * #H := Nat.mul_le_mul hge hcnt_le
      omega
    obtain ⟨D₀, hD₀H, hu₀D₀⟩ := Finset.mem_biUnion.1 hu₀ℒ
    have hD₀F : D₀ ∈ ℱ := (Finset.mem_filter.1 hD₀H).1
    have hD₀lev : D₀.orDepth = i := (Finset.mem_filter.1 hD₀H).2.1
    obtain ⟨cs, hD₀eq, c0, hc0, -, hc0lt, hcu₀, hu₀live, hu₀disj⟩ :=
      liveChild_trace S r ρ_prev ρ σ_prev (hℱ_norm D₀ hD₀F) hu₀D₀
    have hc0F : c0 ∈ ℱ :=
      hℱ_sub D₀ hD₀F (hD₀eq ▸ MFormula.mem_subformulas_disj.2 (Or.inr ⟨c0, hc0,
        c0.self_mem_subformulas⟩))
    have hu₀w : #u₀.vars ≤ W_prev := by
      rw [← hcu₀]
      exact (Finset.card_le_card (vars_restrict_subset _ _)).trans
        (hW_prev c0 hc0F (hD₀lev ▸ hc0lt))
    refine ⟨hlt_s, u₀, hu₀live, hu₀disj, hu₀w, ?_⟩
    exact_mod_cast hkey
  -- Inductive loop over remaining steps `rem = Q - q`.
  have hloop : ∀ (rem q : ℕ) (𝒥 : Finset V) (ρ : VarAssign V),
      q + rem = Q →
      𝒥_prev ⊆ 𝒥 →
      #𝒥 ≤ #𝒥_prev + q * W_prev →
      ρ.Extends ρ_prev →
      ρ.dom = S.incidenceGraph.extension r 𝒥 →
      S.SatisfiesOn (S.incidenceGraph.closure r 𝒥) ρ.val →
      (d_i < s → (#(badSet S r i d_i ℱ ρ_prev σ_prev ρ) : ℝ) ≤
        (1 - (d_i : ℝ) / (s : ℝ)) ^ q * (s : ℝ)) →
      ∃ (𝒥_f : Finset V) (ρ_f : VarAssign V),
        𝒥_prev ⊆ 𝒥_f ∧ #𝒥_f ≤ #𝒥_prev + Q * W_prev ∧ ρ_f.Extends ρ_prev ∧
        ρ_f.dom = S.incidenceGraph.extension r 𝒥_f ∧
        S.SatisfiesOn (S.incidenceGraph.closure r 𝒥_f) ρ_f.val ∧
        S.DoesNotFalsify ρ_f ∧ (S.restrictOnV ρ_f).IsWeaklyExpanding r Δ (c / 2) ∧
        badSet S r i d_i ℱ ρ_prev σ_prev ρ_f = ∅ := by
    intro rem
    induction rem with
    | zero =>
      intro q 𝒥 ρ hqQ h𝒥sub h𝒥card hext hdom hsat hHbound
      have hqeq : q = Q := by omega
      subst hqeq
      have hExtJ : (#(S.incidenceGraph.extension r 𝒥) : ℝ) ≤ c * r / 4 := hExt_of_card 𝒥 h𝒥card
      have hDNF : S.DoesNotFalsify ρ :=
        S.doesNotFalsify_of_satisfiesOn_closure (hS.isWeakExpander hc) hc hr
          (by linarith) hdom hsat
      have hSρ : (S.restrictOnV ρ).IsWeaklyExpanding r Δ (c / 2) := by
        rw [S.isWeaklyExpanding_restrictOnV_iff, hdom]
        exact hS.isWeakExpander_deleteRight_extension hc hr hExtJ
      have hempty : badSet S r i d_i ℱ ρ_prev σ_prev ρ = ∅ := by
        by_contra hne
        have hHne : (badSet S r i d_i ℱ ρ_prev σ_prev ρ).Nonempty :=
          Finset.nonempty_iff_ne_empty.2 hne
        have hlt_s := (hdouble_count ρ hHne).1
        have h1 : (1 : ℝ) ≤ (#(badSet S r i d_i ℱ ρ_prev σ_prev ρ) : ℝ) := by
          exact_mod_cast Finset.card_pos.2 hHne
        have h2 := hHbound hlt_s
        have h3 := pow_one_sub_div_mul_lt_one hd_i hlt_s
        linarith
      exact ⟨𝒥, ρ, h𝒥sub, h𝒥card, hext, hdom, hsat, hDNF, hSρ, hempty⟩
    | succ rem ih =>
      intro q 𝒥 ρ hqQ h𝒥sub h𝒥card hext hdom hsat hHbound
      have hExtJ : (#(S.incidenceGraph.extension r 𝒥) : ℝ) ≤ c * r / 4 :=
        hExt_of_card 𝒥 (h𝒥card.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
      have hDNF : S.DoesNotFalsify ρ :=
        S.doesNotFalsify_of_satisfiesOn_closure (hS.isWeakExpander hc) hc hr
          (by linarith) hdom hsat
      have hSρ : (S.restrictOnV ρ).IsWeaklyExpanding r Δ (c / 2) := by
        rw [S.isWeaklyExpanding_restrictOnV_iff, hdom]
        exact hS.isWeakExpander_deleteRight_extension hc hr hExtJ
      by_cases hempty : badSet S r i d_i ℱ ρ_prev σ_prev ρ = ∅
      · exact ⟨𝒥, ρ, h𝒥sub,
        h𝒥card.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _),
          hext, hdom, hsat, hDNF, hSρ, hempty⟩
      · have hHne : (badSet S r i d_i ℱ ρ_prev σ_prev ρ).Nonempty :=
          Finset.nonempty_iff_ne_empty.2 hempty
        obtain ⟨hlt_s, u₀, hu₀live, hu₀disj, hu₀w, hu₀freq⟩ := hdouble_count ρ hHne
        -- Since `u₀` is live w.r.t. `S|_ρ`, pick `x₀` satisfying `(S|_ρ)^{Cl(u₀)}` with `u₀.eval x₀
        -- = true`.
        have hx₀_ex : ∃ x₀ : V → Bool,
            (S.restrictOnV ρ).SatisfiesOn
              ((S.restrictOnV ρ).incidenceGraph.closure r u₀.vars) x₀ ∧
            u₀.eval x₀ = true := by
          have hnf := hu₀live.1
          simp only [LinearSystem.isForced_iff, not_forall] at hnf
          obtain ⟨x₀, hx₀sat, hx₀ne⟩ := hnf
          exact ⟨x₀, hx₀sat, by cases h : u₀.eval x₀ <;> simp_all⟩
        obtain ⟨x₀, hx₀sat, hx₀true⟩ := hx₀_ex
        -- Define `𝒥' := 𝒥 ∪ u₀.vars` and `ρ' := ⟨Ext_G(𝒥'), ρ.patch x₀⟩`.
        let 𝒥' : Finset V := 𝒥 ∪ u₀.vars
        let ρ' : VarAssign V := ⟨S.incidenceGraph.extension r 𝒥', ρ.patch x₀⟩
        have h𝒥'_card : #𝒥' ≤ #𝒥_prev + (q + 1) * W_prev := by
          calc #𝒥' ≤ #𝒥 + #u₀.vars := Finset.card_union_le _ _
            _ ≤ (#𝒥_prev + q * W_prev) + W_prev := Nat.add_le_add h𝒥card hu₀w
            _ = #𝒥_prev + (q + 1) * W_prev := by ring
        have hExtJ' : (#(S.incidenceGraph.extension r 𝒥') : ℝ) ≤ c * r / 4 :=
          hExt_of_card 𝒥'
            (h𝒥'_card.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
        -- Lift `u₀.vars ⊆ V \ Ext_G(𝒥)` to apply Lemma 15 (`closure_step_by_step`).
        let J' : Finset
            {v : V // v ∈ BipartiteRel.rightRemaining (S.incidenceGraph.extension r 𝒥)} :=
          u₀.vars.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
        have hliftJ' : liftRight J' = u₀.vars := by
          ext v
          rw [mem_liftRight]
          simp only [J', Finset.mem_preimage]
          exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨hdom ▸ Finset.disjoint_left.1 hu₀disj hv, hv⟩⟩
        have hstep := hS.closure_step_by_step hc hr hExtJ J' (hliftJ'.symm ▸ hExtJ')
        rw [hliftJ'] at hstep
        have hext_step : ρ'.Extends ρ := by
          refine ⟨?_, fun v hv => by simp [ρ', hv]⟩
          change ρ.dom ⊆ S.incidenceGraph.extension r 𝒥'
          rw [hdom, hstep.2]
          exact Finset.subset_union_left
        have hsat' : S.SatisfiesOn (S.incidenceGraph.closure r 𝒥') ρ'.val := by
          intro idx hidx
          rw [hstep.1, Finset.mem_union] at hidx
          rcases hidx with h1 | h2
          · have hsub_dom : (S.eqs idx).vars ⊆ ρ.dom := by
              rw [hdom]
              intro v hv
              exact S.incidenceGraph.neighbors_closure_subset_extension r 𝒥
                (S.incidenceGraph.mem_neighbors.2 ⟨idx, h1, hv⟩)
            have hcongr : parityOn (S.eqs idx).vars (ρ.patch x₀) =
              parityOn (S.eqs idx).vars ρ.val :=
              parityOn_congr fun v hv => by simp [hsub_dom hv]
            simpa [ρ', hcongr] using hsat idx h1
          · obtain ⟨idx', hidx', rfl⟩ := Finset.mem_map.1 h2
            have hcl_eq := S.closure_restrictOnV_eq ρ r u₀.vars
            have hidx_rem : idx'.1 ∈ S.incidenceGraph.leftRemaining ρ.dom := by
              rw [hdom]; exact idx'.2
            have hmem_cl : (⟨idx'.1, hidx_rem⟩ :
                {j : L // j ∈ S.incidenceGraph.leftRemaining ρ.dom}) ∈
                (S.restrictOnV ρ).incidenceGraph.closure r u₀.vars := by
              rw [hcl_eq]
              have hcast : ∀ (E : Finset V) (hE : ρ.dom = E)
                  (a : {j : L // j ∈ S.incidenceGraph.leftRemaining E}),
                  a ∈ (S.incidenceGraph.deleteRight E).closure r
                    (u₀.vars.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)) →
                  (⟨a.1, hE.symm ▸ a.2⟩ : {j : L // j ∈ S.incidenceGraph.leftRemaining ρ.dom}) ∈
                    (S.incidenceGraph.deleteRight ρ.dom).closure r
                      (u₀.vars.preimage Subtype.val
                        (Set.injOn_of_injective Subtype.val_injective)) := by
                rintro _ rfl a ha; exact ha
              exact hcast _ hdom idx' hidx'
            exact (S.eq_restrictOnV_iff ρ ⟨idx'.1, hidx_rem⟩ x₀).1 (hx₀sat _ hmem_cl)
        have hDNF' : S.DoesNotFalsify ρ' :=
          S.doesNotFalsify_of_satisfiesOn_closure (hS.isWeakExpander hc) hc hr
            (by linarith) rfl hsat'
        have hSρ' : (S.restrictOnV ρ').IsWeaklyExpanding r Δ (c / 2) := by
          rw [S.isWeaklyExpanding_restrictOnV_iff]
          exact hS.isWeakExpander_deleteRight_extension hc hr hExtJ'
        -- Show `ρ'.restrictFormula u₀ = .const true`.
        have hu₀_const : ρ'.restrictFormula u₀ = .const true := by
          have hsub : u₀.vars ⊆ ρ'.dom :=
            Finset.subset_union_right.trans (S.incidenceGraph.subset_extension r 𝒥')
          rw [ρ'.restrictFormula_eq_const_of_vars_subset hsub]
          have hcongr : u₀.eval ρ'.val = u₀.eval x₀ := MFormula.eval_congr fun v hv => by
            simp [ρ', Finset.disjoint_left.1 hu₀disj hv]
          rw [hcongr, hx₀true]
        -- Show every `D` with `u₀` as a live child disappears from `badSet` under `ρ'`.
        set H := badSet S r i d_i ℱ ρ_prev σ_prev ρ
        set H' := badSet S r i d_i ℱ ρ_prev σ_prev ρ'
        set K := H.filter fun D => u₀ ∈ liveChildren S r ρ
          (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D)))
        have hH'_sub : H' ⊆ H \ K := by
          have hmono := badSet_subset_of_extends (d_i := d_i) hc hr0 hℱ_norm hℱ_sub hext_step hDNF'
            hSρ hSρ' hW_prev hW_le
          intro D hDH'
          refine Finset.mem_sdiff.2 ⟨hmono hDH', fun hDK => ?_⟩
          have hu₀_in : u₀ ∈ liveChildren S r ρ
              (ρ.restrictFormula (restrict σ_prev (ρ_prev.restrictFormula D))) :=
            (Finset.mem_filter.1 hDK).2
          set B := restrict σ_prev (ρ_prev.restrictFormula D)
          cases hA : ρ.restrictFormula B with
          | const _ | var _ | neg _ => simp [liveChildren, hA] at hu₀_in
          | disj vs =>
            have hu₀_vs : u₀ ∈ vs := by
              rw [hA, liveChildren, Finset.mem_filter] at hu₀_in
              exact List.mem_toFinset.1 hu₀_in.1
            have hstepD : ρ'.restrictFormula B = ρ'.restrictFormula (.disj vs) := by
              rw [← hA]
              exact (VarAssign.restrictFormula_restrictFormula_of_extends hext_step
                (isNormal_restrict _ _)).symm
            have hA'_true : ρ'.restrictFormula (.disj vs) = .const true := by
              rw [VarAssign.restrictFormula_eq, restrict_disj_eq]
              have hct : MFormula.const true ∈
                  (vs.toFinset.image (restrict ρ'.toFormulaAssignment)).biUnion
                    MFormula.disjuncts := by
                refine Finset.mem_biUnion.2 ⟨.const true,
                  Finset.mem_image.2 ⟨u₀, List.mem_toFinset.2 hu₀_vs, hu₀_const⟩, ?_⟩
                simp
              have hmk : MFormula.mkOr (vs.toFinset.image (restrict ρ'.toFormulaAssignment)) =
                  .const true := by
                exact MFormula.mkOr_eq_const_true hct
              rw [hmk]; rfl
            have hbad := (Finset.mem_filter.1 hDH').2.2
            simp only [B] at hstepD
            rw [hstepD, hA'_true] at hbad
            simp [liveChildren] at hbad
        have hH'_bound : (#H' : ℝ) ≤ (1 - (d_i : ℝ) / (s : ℝ)) ^ (q + 1) * (s : ℝ) := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
          have hcard1 : #H' + #K ≤ #H := by
            have h1 : #H' ≤ #(H \ K) := Finset.card_le_card hH'_sub
            have h2 : #(H \ K) + #K = #H :=
              Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
            omega
          have hcardR : (#H' : ℝ) ≤ (#H : ℝ) - (#K : ℝ) := by
            have : (#H' : ℝ) + (#K : ℝ) ≤ (#H : ℝ) := by exact_mod_cast hcard1
            linarith
          have hK_ge : (d_i : ℝ) / (s : ℝ) * (#H : ℝ) ≤ (#K : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
            linarith
          have hstep_le : (#H' : ℝ) ≤ (1 - (d_i : ℝ) / (s : ℝ)) * (#H : ℝ) := by linarith
          have hbase_nn : 0 ≤ 1 - (d_i : ℝ) / (s : ℝ) := by
            have : (d_i : ℝ) / (s : ℝ) ≤ 1 := (div_le_one hs_pos).2 (by exact_mod_cast hlt_s.le)
            linarith
          calc (#H' : ℝ) ≤ (1 - (d_i : ℝ) / (s : ℝ)) * (#H : ℝ) := hstep_le
            _ ≤ (1 - (d_i : ℝ) / (s : ℝ)) * ((1 - (d_i : ℝ) / (s : ℝ)) ^ q * (s : ℝ)) :=
                mul_le_mul_of_nonneg_left (hHbound hlt_s) hbase_nn
            _ = (1 - (d_i : ℝ) / (s : ℝ)) ^ (q + 1) * (s : ℝ) := by rw [pow_succ']; ring
        have hext_comp : ρ'.Extends ρ_prev :=
          ⟨hext.1.trans hext_step.1,
            fun v hv => (hext_step.2 v (hext.1 hv)).trans (hext.2 v hv)⟩
        exact ih (q + 1) 𝒥' ρ' (by omega) (h𝒥sub.trans Finset.subset_union_left) h𝒥'_card
          hext_comp rfl hsat' (fun _ => hH'_bound)
  -- Launch the loop at `q = 0`, `rem = Q`.
  refine hloop Q 0 𝒥_prev ρ_prev (by omega) Subset.rfl (by simp)
    ⟨Subset.rfl, fun _ _ => rfl⟩ hdom_prev hsat_prev ?_
  intro _
  simp only [pow_zero, one_mul]
  have hsub : badSet S r i d_i ℱ ρ_prev σ_prev ρ_prev ⊆ ℱ.filter fun C => C.isConst = false := by
    intro D hD
    obtain ⟨hDF, hDlev, hDgt⟩ := Finset.mem_filter.1 hD
    have hDnc : D.isConst = false := by
      cases D with
      | const _ =>
        simp [VarAssign.restrictFormula_eq, restrict_const, liveChildren] at hDgt
      | var _ | neg _ | disj _ => rfl
    exact Finset.mem_filter.2 ⟨hDF, hDnc⟩
  exact_mod_cast Finset.card_le_card hsub

end GreedyPhase

/-! ### Quantitative and asymptotic Regularization Lemma (`lm:main lemma`) -/

section MainRegularization

variable {L V : Type*}

/-- **Quantitative Regularization Lemma (`lm:main lemma`, finite-budget form)**:
given an `(r, Δ, c)`-boundary-expanding linear system `S` (`c > 0`, `1 ≤ r`, `c ≤ Δ`),
thresholds `d` (`d 0 = 1`, `∀ j, 1 ≤ d j`), and a subformula-closed normal family `ℱ`, if the
phase step budget and `prodD d k` lie below `c * r / 4`, then there exist `𝒥`, `ρ`, and `σ`
satisfying all four conclusions of Lemma 18 plus explicit cardinality bounds on `𝒥` and on every
closure extension `Ext_{S|_ρ}(vars D)` for `(D, α) ∈ σ`. -/
theorem regularization_lemma_quantitative [Fintype L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsBoundaryExpanding r Δ c) (hc : 0 < c) (hr : 1 ≤ r) (hcΔ : c ≤ Δ)
    (k : ℕ) (d : ℕ → ℕ) (hd0 : d 0 = 1) (hd_pos : ∀ j, 1 ≤ d j)
    (ℱ : Finset (MFormula V))
    (hℱ_norm : ∀ D ∈ ℱ, D.IsNormal) (hℱ_sub : ∀ D ∈ ℱ, D.subformulas ⊆ ℱ)
    (hBudget : ((1 + (Δ : ℝ) / c) / 2) *
      ((∑ j ∈ Finset.Icc 1 k,
          phaseStepBound (#(ℱ.filter fun C => C.isConst = false)) (d j) * prodD d (j - 1) : ℕ) : ℝ)
      ≤ c * r / 4)
    (hProd : (prodD d k : ℝ) ≤ (c / 2) * r / 2) :
    ∃ (𝒥 : Finset V) (ρ : VarAssign V) (σ : FormulaAssignment V),
      #𝒥 ≤ ∑ j ∈ Finset.Icc 1 k,
        phaseStepBound (#(ℱ.filter fun C => C.isConst = false)) (d j) * prodD d (j - 1) ∧
      ρ.dom = S.incidenceGraph.extension r 𝒥 ∧
      (#ρ.dom : ℝ) ≤ c * r / 4 ∧
      S.SatisfiesOn (S.incidenceGraph.closure r 𝒥) ρ.val ∧
      S.DoesNotFalsify ρ ∧
      (S.restrictOnV ρ).IsWeaklyExpanding r Δ (c / 2) ∧
      (∀ p ∈ σ.pairs, Disjoint p.1.vars ρ.dom ∧ #p.1.vars ≤ prodD d k ∧
        (S.restrictOnV ρ).IsMinForced r p.1 p.2) ∧
      IsLevelDRegular d k ℱ ρ σ ∧
      (∀ D ∈ ℱ, D.orDepth ≤ k → #(restrict σ (ρ.restrictFormula D)).vars ≤ prodD d D.orDepth) := by
  classical
  set s := #(ℱ.filter fun C => C.isConst = false)
  have hr0 : 0 ≤ r := by linarith
  -- Induction on `m ≤ k`, maintaining the stronger invariant that all non-constant subformulas
  -- at level `< m` are live w.r.t. `S|_{ρ_m}` and every `(D, α) ∈ σ_m` has `#D.vars ≤ prodD d m`.
  suffices hind : ∀ m ≤ k,
      ∃ (𝒥 : Finset V) (ρ : VarAssign V) (σ : FormulaAssignment V),
        #𝒥 ≤ ∑ j ∈ Finset.Icc 1 m, phaseStepBound s (d j) * prodD d (j - 1) ∧
        ρ.dom = S.incidenceGraph.extension r 𝒥 ∧
        S.SatisfiesOn (S.incidenceGraph.closure r 𝒥) ρ.val ∧
        S.DoesNotFalsify ρ ∧
        (S.restrictOnV ρ).IsWeaklyExpanding r Δ (c / 2) ∧
        (∀ p ∈ σ.pairs, Disjoint p.1.vars ρ.dom ∧ #p.1.vars ≤ prodD d m ∧
          (S.restrictOnV ρ).IsMinForced r p.1 p.2) ∧
        IsLevelDRegular d m ℱ ρ σ ∧
        (∀ D ∈ ℱ, D.orDepth ≤ m → #(restrict σ (ρ.restrictFormula D)).vars ≤ prodD d D.orDepth) by
    obtain ⟨𝒥, ρ, σ, h𝒥, hdom, hsat, hDNF, hSw, hσ, hreg, hvars⟩ := hind k le_rfl
    have hfact_coeff : (1 : ℝ) ≤ (1 + (Δ : ℝ) / c) / 2 := by
      have : (1 : ℝ) ≤ (Δ : ℝ) / c := (one_le_div hc).2 hcΔ
      linarith
    have h𝒥R : (#𝒥 : ℝ) ≤
        ((∑ j ∈ Finset.Icc 1 k, phaseStepBound s (d j) * prodD d (j - 1) : ℕ) : ℝ) := by
      exact_mod_cast h𝒥
    have h𝒥half : (#𝒥 : ℝ) ≤ c * r / 2 := by
      have h1 : (#𝒥 : ℝ) ≤ ((1 + (Δ : ℝ) / c) / 2) * (#𝒥 : ℝ) := by nlinarith
      have h2 := (mul_le_mul_of_nonneg_left h𝒥R (by positivity)).trans hBudget
      linarith
    have hdom_le : (#ρ.dom : ℝ) ≤ c * r / 4 := by
      rw [hdom]
      exact (hS.card_extension_le hc hr0 hcΔ h𝒥half).trans
        ((mul_le_mul_of_nonneg_left h𝒥R (by positivity)).trans hBudget)
    exact ⟨𝒥, ρ, σ, h𝒥, hdom, hdom_le, hsat, hDNF, hSw, hσ, hreg, hvars⟩
  intro m
  induction m with
  | zero =>
    intro _
    -- Base case `m = 0`: `𝒥 = ∅`, `ρ = ⟨Ext_G(∅), fun _ => false⟩`, `σ = ∅`.
    have hcl_empty : S.incidenceGraph.closure r ∅ = ∅ := by
      have hsub := hS.card_le_of_isContained hc (S.incidenceGraph.isClosure_closure hr0 ∅).1
      simp only [Finset.card_empty, Nat.cast_zero, zero_div] at hsub
      have : #(S.incidenceGraph.closure r ∅) = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (#(S.incidenceGraph.closure r ∅) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hne
        linarith
      exact Finset.card_eq_zero.1 this
    have hext_empty : S.incidenceGraph.extension r ∅ = ∅ := by
      have hnb : S.incidenceGraph.neighbors ∅ = ∅ := by
        ext v; simp
      simp [BipartiteRel.extension_eq_union, hcl_empty, hnb]
    let ρ₀ : VarAssign V := ⟨∅, fun _ => false⟩
    let σ₀ : FormulaAssignment V := ⟨∅, by simp, by simp, by simp⟩
    have hdom₀ : ρ₀.dom = S.incidenceGraph.extension r ∅ := hext_empty.symm
    have hsat₀ : S.SatisfiesOn (S.incidenceGraph.closure r ∅) ρ₀.val := by
      rw [hcl_empty]; intro _ h; simp at h
    have hDNF₀ : S.DoesNotFalsify ρ₀ :=
      S.doesNotFalsify_of_satisfiesOn_closure (hS.isWeakExpander hc) hc hr
        (by rw [hext_empty]; simp only [Finset.card_empty, Nat.cast_zero]; positivity) hdom₀ hsat₀
    have hSw₀ : (S.restrictOnV ρ₀).IsWeaklyExpanding r Δ (c / 2) := by
      rw [S.isWeaklyExpanding_restrictOnV_iff, hdom₀]
      exact hS.isWeakExpander_deleteRight_extension hc hr
        (by rw [hext_empty]; simp only [Finset.card_empty, Nat.cast_zero]; positivity)
    have hreg₀ : IsLevelDRegular d 0 ℱ ρ₀ σ₀ := by
      intro D _ hD0
      have hD0' : D.orDepth = 0 := Nat.eq_zero_of_le_zero hD0
      have hres0 : (restrict σ₀ (ρ₀.restrictFormula D)).orDepth = 0 := by
        have h1 := orDepth_restrict_le σ₀ (ρ₀.restrictFormula D)
        have h2 : (ρ₀.restrictFormula D).orDepth ≤ D.orDepth :=
          orDepth_restrict_le ρ₀.toFormulaAssignment D
        omega
      cases hres : restrict σ₀ (ρ₀.restrictFormula D) with
      | const _ => simp
      | var _ => simp
      | neg _ => simp [hD0', hd0]
      | disj cs => rw [hres, MFormula.orDepth_disj] at hres0; omega
    refine ⟨∅, ρ₀, σ₀, by simp, hdom₀, hsat₀, hDNF₀, hSw₀, by simp [σ₀], hreg₀, ?_⟩
    exact fun D hD hD0 => card_vars_restrict_le_prodD hd0 hd_pos hℱ_norm hℱ_sub hreg₀ hD hD0
  | succ m ih =>
    intro hmk
    obtain ⟨𝒥₁, ρ₁, σ₁, h𝒥₁, hdom₁, hsat₁, hDNF₁, hSw₁, hσ₁, hreg₁, hvars₁⟩ := ih (by omega)
    have hW_prev_le : (prodD d m : ℝ) ≤ (c / 2) * r / 2 :=
      (Nat.cast_le.2 (prodD_mono hd_pos (by omega))).trans hProd
    have hsum_split :
        (∑ j ∈ Finset.Icc 1 (m + 1), phaseStepBound s (d j) * prodD d (j - 1)) =
        (∑ j ∈ Finset.Icc 1 m, phaseStepBound s (d j) * prodD d (j - 1)) +
          phaseStepBound s (d (m + 1)) * prodD d m := by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel, add_comm]
    have hsum_le_k :
        (∑ j ∈ Finset.Icc 1 (m + 1), phaseStepBound s (d j) * prodD d (j - 1)) ≤
        (∑ j ∈ Finset.Icc 1 k, phaseStepBound s (d j) * prodD d (j - 1)) :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hmk)
    have hBudget_m : ((1 + (Δ : ℝ) / c) / 2) *
        ((#𝒥₁ + phaseStepBound s (d (m + 1)) * prodD d m : ℕ) : ℝ) ≤ c * r / 4 := by
      have hleNat : #𝒥₁ + phaseStepBound s (d (m + 1)) * prodD d m ≤
          ∑ j ∈ Finset.Icc 1 k, phaseStepBound s (d j) * prodD d (j - 1) := by
        have h1 := Nat.add_le_add_right h𝒥₁ (phaseStepBound s (d (m + 1)) * prodD d m)
        exact (h1.trans_eq hsum_split.symm).trans hsum_le_k
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hleNat) (by positivity)).trans hBudget
    -- Step 1: Greedy phase `(m + 1)` eliminates all high-live-degree level-`(m+1)` formulas.
    obtain ⟨𝒥₂, ρ₂, -, h𝒥₂card, hext, hdom₂, hsat₂, hDNF₂, hSw₂, hbad_empty⟩ :=
      regularize_phase_greedy (i := m + 1) hS hc hr hcΔ (hd_pos (m + 1)) hℱ_norm hℱ_sub
        hdom₁ hsat₁
        (fun D hD hDlt => (hvars₁ D hD (by omega)).trans (prodD_mono hd_pos (by omega)))
        hW_prev_le hBudget_m
    have h𝒥₂_bound : #𝒥₂ ≤
      ∑ j ∈ Finset.Icc 1 (m + 1), phaseStepBound s (d j) * prodD d (j - 1) := by
      rw [hsum_split]
      exact h𝒥₂card.trans (Nat.add_le_add_right h𝒥₁ _)
    -- Step 2: Construct `σ₂` via `buildSigma_exists` on `ℱ_{≤ m}` (with width bound `W = prodD d
    -- m`).
    have hσ₁_forced : ∀ p ∈ σ₁.pairs,
        #p.1.vars ≤ prodD d m ∧ (S.restrictOnV ρ₂).IsForced r (ρ₂.restrictFormula p.1) p.2 := by
      intro p hp
      have hp1 := hσ₁ p hp
      have hpw : (#p.1.vars : ℝ) ≤ (c / 2) * r / 2 := (Nat.cast_le.2 hp1.2.1).trans hW_prev_le
      have hp'w : (#(ρ₂.restrictFormula p.1).vars : ℝ) ≤ (c / 2) * r / 2 :=
        (Nat.cast_le.2 (Finset.card_le_card (vars_restrict_subset _ p.1))).trans hpw
      exact ⟨hp1.2.1, isForced_restrictOnV_of_extends hext hDNF₂ hSw₁ (by positivity) hr0
        hSw₂ (by positivity) hpw hp1.2.2.2.2.1 hp'w⟩
    let ℱ_le : Finset (MFormula V) := ℱ.filter fun D => D.orDepth ≤ m
    have hℱ_le : ∀ D ∈ ℱ_le,
        D.IsNormal ∧ #(restrict σ₁ (ρ₁.restrictFormula D)).vars ≤ prodD d m := by
      intro D hD
      obtain ⟨hDF, hDm⟩ := Finset.mem_filter.1 hD
      exact ⟨hℱ_norm D hDF, (hvars₁ D hDF hDm).trans (prodD_mono hd_pos hDm)⟩
    obtain ⟨σ₂, hσ₂_inv, hσ₂_cons, hσ₂_live⟩ :=
      buildSigma_exists hSw₂ (by positivity) hr0 hW_prev_le hext hσ₁_forced ℱ_le hℱ_le
    -- Step 3: Verify `IsLevelDRegular d (m + 1) ℱ ρ₂ σ₂`!
    have hreg₂ : IsLevelDRegular d (m + 1) ℱ ρ₂ σ₂ := by
      intro D hDF hDlev
      have hDn := hℱ_norm D hDF
      by_cases hlt : D.orDepth ≤ m
      · -- Levels `≤ m`: by Claim 23 + `inDegree_restrict_le`.
        rw [← restrict_consistent_of_extends hext hσ₂_cons hDn]
        exact (inDegree_restrict_le σ₂ (isNormal_restrict _ _)).trans
          ((inDegree_restrict_le ρ₂.toFormulaAssignment (isNormal_restrict _ _)).trans
            (hreg₁ D hDF hlt))
      · -- Level `m + 1`: every child in `D|_{ρ₂}|_{σ₂}` comes from a live child in
        -- `D|_{ρ₁}|_{σ₁}|_{ρ₂}`!
        have hDeq : D.orDepth = m + 1 := by omega
        rw [hDeq]
        cases hres : restrict σ₂ (ρ₂.restrictFormula D) with
        | const _ => simp
        | var _ => simp
        | neg _ => simpa using hd_pos (m + 1)
        | disj us =>
          rw [MFormula.inDegree_disj]
          have hconsD : restrict σ₂ (ρ₂.restrictFormula D) =
              restrict σ₂ (ρ₂.restrictFormula (restrict σ₁ (ρ₁.restrictFormula D))) :=
            (restrict_consistent_of_extends hext hσ₂_cons hDn).symm
          have hres' : restrict σ₂ (ρ₂.restrictFormula (restrict σ₁ (ρ₁.restrictFormula D))) =
              .disj us := hconsD ▸ hres
          obtain ⟨vs, hA⟩ := restrict_eq_disj_imp_src_disj σ₂ hres'
          have hvs_norm : (MFormula.disj vs).IsNormal := hA ▸ isNormal_restrict _ _
          have hus_norm : (MFormula.disj us).IsNormal := hres ▸ isNormal_restrict _ _
          have hσ₂_forced : ∀ p ∈ σ₂.pairs, (S.restrictOnV ρ₂).IsForced r p.1 p.2 :=
            fun p hp => (hσ₂_inv p hp).2.2.2.2.1
          -- Each `u ∈ us` has a preimage `v ∈ vs` with `restrict σ₂ v = u`, and `v` MUST be live!
          have hpre : ∀ u ∈ us.toFinset,
              ∃ v ∈ liveChildren S r ρ₂ (ρ₂.restrictFormula (restrict σ₁ (ρ₁.restrictFormula D))),
                restrict σ₂ v = u := by
            intro u hu
            obtain ⟨v, hv_mem, hvu⟩ :=
              mem_disj_restrict_exists_child σ₂ hvs_norm (hA ▸ hres') (List.mem_toFinset.1 hu)
            -- Trace `v` to a child `c0` of `D` (with `c0.orDepth ≤ m`) so `u` is live and `#v.vars
            -- ≤ prodD d m`.
            obtain ⟨ws, hws⟩ := restrict_eq_disj_imp_src_disj ρ₂.toFormulaAssignment hA
            have hws_norm : (MFormula.disj ws).IsNormal := hws ▸ isNormal_restrict _ _
            obtain ⟨w, hw, hwv⟩ := mem_disj_restrict_exists_child ρ₂.toFormulaAssignment hws_norm
              (hws ▸ hA) hv_mem
            obtain ⟨cs, hDdisj, htr⟩ := mem_disj_restrict_var_formula ρ₁ σ₁ hDn hws
            obtain ⟨c0, hc0, hc0w⟩ := htr w hw
            have hc0F : c0 ∈ ℱ := hℱ_sub D hDF
              (hDdisj ▸ MFormula.mem_subformulas_disj.2 (Or.inr ⟨c0, hc0, c0.self_mem_subformulas⟩))
            have hc0_le : c0.orDepth ≤ m := by
              have := hDdisj ▸ orDepth_lt_disj hc0; omega
            have hu_eq_c0 : restrict σ₂ (ρ₂.restrictFormula c0) = u := by
              rw [← restrict_consistent_of_extends hext hσ₂_cons (hℱ_norm c0 hc0F), hc0w,
                VarAssign.restrictFormula_eq, hwv, hvu]
            have hu_nc : u.isConst = false := by
              have hat := (hus_norm.disj_mem (List.mem_toFinset.1 hu)).2
              cases u <;> simp at hat ⊢
            have hu_live : (S.restrictOnV ρ₂).IsLive r u :=
              hσ₂_live c0 (Finset.mem_filter.2 ⟨hc0F, hc0_le⟩) u
                (hu_eq_c0 ▸ u.self_mem_subformulas) hu_nc
            have hv_w : (#v.vars : ℝ) ≤ (c / 2) * r / 2 := by
              have h1 : #v.vars ≤ #w.vars := by
                rw [← hwv]; exact Finset.card_le_card (vars_restrict_subset _ w)
              have h2 : #w.vars ≤ prodD d m :=
                hc0w ▸ (hvars₁ c0 hc0F hc0_le).trans (prodD_mono hd_pos hc0_le)
              exact (Nat.cast_le.2 (h1.trans h2)).trans hW_prev_le
            have hv_live : (S.restrictOnV ρ₂).IsLive r v := by
              constructor <;> intro hf
              · exact hu_live.1 (hvu ▸ isForced_restrict_of_all_forced hSw₂ (by positivity) hr0
                  hv_w hf hσ₂_forced)
              · exact hu_live.2 (hvu ▸ isForced_restrict_of_all_forced hSw₂ (by positivity) hr0
                  hv_w hf hσ₂_forced)
            refine ⟨v, ?_, hvu⟩
            rw [hA, liveChildren, Finset.mem_filter]
            exact ⟨List.mem_toFinset.2 hv_mem, hv_live⟩
          choose g hg_mem hg_eq using hpre
          have hus_card : us.length = #us.toFinset := by
            conv_lhs => rw [hus_norm.disj_canon]
            exact Finset.length_toList _
          have hcard_le : #us.toFinset ≤
              #(liveChildren S r ρ₂ (ρ₂.restrictFormula (restrict σ₁ (ρ₁.restrictFormula D)))) := by
            refine Finset.card_le_card_of_injOn
              (fun u => if hu : u ∈ us.toFinset then g u hu else u) ?_ ?_
            · intro u hu
              have hu' : u ∈ us.toFinset := Finset.mem_coe.1 hu
              simp only [Finset.mem_coe, hu', ↓reduceDIte]
              exact hg_mem u hu'
            · intro u₁ hu₁ u₂ hu₂ heq
              have hu₁' : u₁ ∈ us.toFinset := Finset.mem_coe.1 hu₁
              have hu₂' : u₂ ∈ us.toFinset := Finset.mem_coe.1 hu₂
              simp only [hu₁', hu₂', ↓reduceDIte] at heq
              rw [← hg_eq u₁ hu₁', ← hg_eq u₂ hu₂', heq]
          have hnot_bad : D ∉ badSet S r (m + 1) (d (m + 1)) ℱ ρ₁ σ₁ ρ₂ := by
            rw [hbad_empty]; exact Finset.notMem_empty D
          rw [badSet, Finset.mem_filter] at hnot_bad
          push Not at hnot_bad
          have hle_d := hnot_bad hDF hDeq
          omega
    refine ⟨𝒥₂, ρ₂, σ₂, h𝒥₂_bound, hdom₂, hsat₂, hDNF₂, hSw₂, ?_, hreg₂, ?_⟩
    · intro p hp
      have hp2 := hσ₂_inv p hp
      exact ⟨hp2.2.1, hp2.1.trans (prodD_mono hd_pos (Nat.le_succ m)), hp2.2.2⟩
    · exact fun D hD hDlev => card_vars_restrict_le_prodD hd0 hd_pos hℱ_norm hℱ_sub hreg₂ hD hDlev

/-- Helper: extension size of `D.vars` inside `S.restrictOnV ρ` is bounded by
`((1 + Δ / c) / 2) * (#𝒥 + #D.vars)` via Lemma 15 + Fact 21. -/
theorem card_extension_restrictOnV_le [Fintype L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsBoundaryExpanding r Δ c) (hc : 0 < c) (hr : 1 ≤ r) (hcΔ : c ≤ Δ)
    {𝒥 : Finset V} {ρ : VarAssign V} (hdom : ρ.dom = S.incidenceGraph.extension r 𝒥)
    {D : MFormula V} (hdisj : Disjoint D.vars ρ.dom)
    (hBound : ((1 + (Δ : ℝ) / c) / 2) * ((#𝒥 + #D.vars : ℕ) : ℝ) ≤ c * r / 4) :
    (#((S.restrictOnV ρ).incidenceGraph.extension r D.vars) : ℝ) ≤
      ((1 + (Δ : ℝ) / c) / 2) * ((#𝒥 + #D.vars : ℕ) : ℝ) := by
  classical
  have hr0 : 0 ≤ r := by linarith
  have hfact_coeff : (1 : ℝ) ≤ (1 + (Δ : ℝ) / c) / 2 := by
    have : (1 : ℝ) ≤ (Δ : ℝ) / c := (one_le_div hc).2 hcΔ
    linarith
  have hJcard_le : (#𝒥 : ℝ) ≤ ((#𝒥 + #D.vars : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right #𝒥 #D.vars
  have hExtJ : (#(S.incidenceGraph.extension r 𝒥) : ℝ) ≤ c * r / 4 := by
    have hJhalf : (#𝒥 : ℝ) ≤ c * r / 2 := by nlinarith
    exact (hS.card_extension_le hc hr0 hcΔ hJhalf).trans
      ((mul_le_mul_of_nonneg_left hJcard_le (by positivity)).trans hBound)
  let J' : Finset {v : V // v ∈ BipartiteRel.rightRemaining (S.incidenceGraph.extension r 𝒥)} :=
    D.vars.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
  have hliftJ' : liftRight J' = D.vars := by
    ext v
    rw [mem_liftRight]
    simp only [J', Finset.mem_preimage]
    exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨hdom ▸ Finset.disjoint_left.1 hdisj hv, hv⟩⟩
  have hU_card : (#(𝒥 ∪ D.vars) : ℝ) ≤ ((#𝒥 + #D.vars : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_union_le 𝒥 D.vars
  have hU_half : (#(𝒥 ∪ D.vars) : ℝ) ≤ c * r / 2 := by nlinarith
  have hExtU : (#(S.incidenceGraph.extension r (𝒥 ∪ D.vars)) : ℝ) ≤
      ((1 + (Δ : ℝ) / c) / 2) * ((#𝒥 + #D.vars : ℕ) : ℝ) :=
    (hS.card_extension_le hc hr0 hcΔ hU_half).trans
      (mul_le_mul_of_nonneg_left hU_card (by positivity))
  have hstep := hS.closure_step_by_step hc hr hExtJ J' (hliftJ'.symm ▸ hExtU.trans hBound)
  rw [hliftJ'] at hstep
  -- Show `(S.restrictOnV ρ).incidenceGraph.extension r D.vars ⊆ S.incidenceGraph.extension r (𝒥 ∪
  -- D.vars)`.
  have hsub : (S.restrictOnV ρ).incidenceGraph.extension r D.vars ⊆
      S.incidenceGraph.extension r (𝒥 ∪ D.vars) := by
    intro v hv
    rw [BipartiteRel.extension_eq_union, Finset.mem_union] at hv
    rcases hv with hvD | hvN
    · exact S.incidenceGraph.subset_extension r (𝒥 ∪ D.vars) (Finset.mem_union_right _ hvD)
    · rw [S.neighbors_restrictOnV, S.closure_restrictOnV_eq] at hvN
      obtain ⟨w, hwN, rfl⟩ := Finset.mem_map.1 hvN
      have hw_ext : w.1 ∈
          liftRight ((S.incidenceGraph.deleteRight (S.incidenceGraph.extension r 𝒥)).extension r
            J') := by
        have hcast : ∀ (E : Finset V) (hE : ρ.dom = E)
            (u : {x : V // x ∈ BipartiteRel.rightRemaining ρ.dom}),
            u ∈ (S.incidenceGraph.deleteRight ρ.dom).neighbors
              ((S.incidenceGraph.deleteRight ρ.dom).closure r
                (D.vars.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective))) →
            u.1 ∈ liftRight ((S.incidenceGraph.deleteRight E).extension r
              (D.vars.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective))) := by
          rintro _ rfl u hu
          exact Finset.mem_map.2 ⟨u, Finset.mem_union_right _ hu, rfl⟩
        exact hcast _ hdom w hwN
      rw [hstep.2]
      exact Finset.mem_union_right _ hw_ext
  exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hExtU


end MainRegularization

end Papers.arxiv_2403_02275
