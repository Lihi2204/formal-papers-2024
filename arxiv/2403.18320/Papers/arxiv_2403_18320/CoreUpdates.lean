/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenting Luan, Defeng Sun, Haoning Wang,
   Liping Zhang, "Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor
   Tucker Decomposition", arXiv:2403.18320, https://arxiv.org/abs/2403.18320. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18320.Defs

/-!
# Core Tensor $\mathcal{G}_t$-Subproblem Updates and Future-Coupling Analysis (`arXiv:2403.18320`)

This module formalizes the core tensor $\mathcal{G}_t$-subproblem `(14)` and compares its exact
closed-form solution with the printed update formulas `(15)–(16)` from Section 3.1 of Zhenting
Luan, Defeng Sun, Haoning Wang, and Liping Zhang,
*Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor Tucker
Decomposition* (`arXiv:2403.18320`):

* Ambient sweep series `stageCoresAtStep`, local proximal objective `updateGSubproblemObj`, and
  future AR coupling window `futureCouplingRange`.
* Exact closed-form denominator `exactCoreUpdateDenom`, numerator `exactCoreUpdateNumer`, and
  global minimizer `exactCoreTensorUpdate` accounting for both current and future AR residual
  terms.
* Exact quadratic expansion `updateGSubproblemObj_sub_exact_eq` and strict global optimality
  `exactCoreTensorUpdate_isGlobalMin`.
* Printed updates `printedCoreTensorUpdate` (eqs. `(15)–(16)`), exact coincidence when future
  coupling vanishes (`exactCoreTensorUpdate_eq_printed_of_no_future`), and an explicit
  future-coupling counterexample (`erratum_update_g_future_coupling_counterexample`).
-/

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix

public section

namespace Papers.arxiv_2403_18320

/-! ### Core Tensor $\mathcal{G}_t$-Subproblem `(14)`, Exact Update vs Eqs. `(15)–(16)` -/

/-- Ambient core tensor series at time $t$ combining already-updated cores
$\mathcal{G}_{s,\mathrm{next}}$ for $s < t$ and previous cores $\mathcal{G}_{s,\mathrm{prev}}$
for $s \ge t$. -/
def stageCoresAtStep {T₀ M : ℕ} {R : Fin M → ℕ}
    (G_next G_prev : TensorSeries T₀ M R) (t : Fin T₀) (s : Fin T₀) : Tensor M R :=
  if s.1 < t.1 then G_next s else G_prev s

/-- Definitional expansion of `stageCoresAtStep`. -/
theorem stageCoresAtStep_def {T₀ M : ℕ} {R : Fin M → ℕ}
    (G_next G_prev : TensorSeries T₀ M R) (t : Fin T₀) (s : Fin T₀) :
    stageCoresAtStep G_next G_prev t s = if s.1 < t.1 then G_next s else G_prev s := by
  unfold stageCoresAtStep; rfl

/-- Local proximal objective for the $\mathcal{G}_t$-subproblem (eq. `(14)` /
`\label{update_g}`). -/
noncomputable def updateGSubproblemObj {T₀ p M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I)
    (G_next G_prev : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (t : Fin T₀) (Y : Tensor M R) : ℝ :=
  stageOneObj phi X (Function.update (stageCoresAtStep G_next G_prev t) t Y) alpha U +
    (lam / 2) * tensorNormSq (Y - G_prev t)

/-- Definitional expansion of `updateGSubproblemObj`. -/
theorem updateGSubproblemObj_def {T₀ p M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I)
    (G_next G_prev : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (t : Fin T₀) (Y : Tensor M R) :
    updateGSubproblemObj phi lam X G_next G_prev alpha U t Y =
      stageOneObj phi X (Function.update (stageCoresAtStep G_next G_prev t) t Y) alpha U +
        (lam / 2) * tensorNormSq (Y - G_prev t) := by
  unfold updateGSubproblemObj; rfl

/-- Index set of future AR residual terms $s \in [\max(p, t+1), \min(T_0, t+p+1))$ in which
$\mathcal{G}_t$ appears as a lag. -/
def futureCouplingRange (T₀ p t : ℕ) : Finset ℕ :=
  Finset.Ico (max p (t + 1)) (min T₀ (t + p + 1))

private def futureLagIndex {T₀ p t s : ℕ} (hs : s ∈ futureCouplingRange T₀ p t) : Fin p :=
  ⟨s - (t + 1), by have hmem := Finset.mem_Ico.mp hs; omega⟩

/-- Exact scalar denominator $c_t$ for the quadratic $\mathcal{G}_t$-subproblem `(14)`. -/
noncomputable def exactCoreUpdateDenom {p : ℕ} (phi lam : ℝ) (alpha : Fin p → ℂ)
    (T₀ t : ℕ) : ℝ :=
  (if p ≤ t then 1 else 0) + phi + lam / 2 +
    ∑ hs ∈ (futureCouplingRange T₀ p t).attach,
      Complex.normSq (alpha (futureLagIndex hs.2))

/-- Exact numerator tensor $\mathcal{B}_t$ for the quadratic $\mathcal{G}_t$-subproblem `(14)`. -/
noncomputable def exactCoreUpdateNumer {T₀ p M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I)
    (G_next G_prev : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (t : Fin T₀) : Tensor M R :=
  let G_amb := stageCoresAtStep G_next G_prev t
  let G_zero := Function.update G_amb t 0
  (if p ≤ t.1 then arPredict alpha (extendSeries G_amb) t.1 else 0) +
  (phi : ℂ) • tuckerContract (fun m ↦ (U m)ᴴ) (X t) +
  ((lam / 2 : ℝ) : ℂ) • G_prev t +
  ∑ hs ∈ (futureCouplingRange T₀ p t.1).attach,
    starRingEnd ℂ (alpha (futureLagIndex hs.2)) •
      (extendSeries G_amb hs.1 - arPredict alpha (extendSeries G_zero) hs.1)

/-- Exact closed-form global minimizer of the $\mathcal{G}_t$-subproblem `(14)` accounting for
both current and future AR coupling terms. -/
noncomputable def exactCoreTensorUpdate {T₀ p M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I)
    (G_next G_prev : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (t : Fin T₀) : Tensor M R :=
  ((exactCoreUpdateDenom phi lam alpha T₀ t.1)⁻¹ : ℂ) •
    exactCoreUpdateNumer phi lam X G_next G_prev alpha U t

private lemma exactCoreUpdateDenom_pos {p : ℕ} {phi lam : ℝ} (hphi : 0 < phi) (hlam : 0 < lam)
    (alpha : Fin p → ℂ) (T₀ t : ℕ) :
    0 < exactCoreUpdateDenom phi lam alpha T₀ t := by
  unfold exactCoreUpdateDenom
  have h1 : 0 ≤ (if p ≤ t then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h2 : 0 ≤ ∑ hs ∈ (futureCouplingRange T₀ p t).attach,
      Complex.normSq (alpha (futureLagIndex hs.2)) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  linarith [half_pos hlam]

private lemma extendSeries_of_not_lt {L M : ℕ} {R : Fin M → ℕ} (G : TensorSeries L M R) {s : ℕ}
    (hs : ¬ s < L) : extendSeries G s = 0 :=
  dite_eq_right hs

private lemma extendSeries_update_apply {T₀ M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) (t : Fin T₀) (Y : Tensor M R) (s : ℕ) :
    extendSeries (Function.update G t Y) s =
      if s = t.1 then Y else extendSeries G s := by
  by_cases hst : s = t.1
  · subst hst; simp [t.2]
  · by_cases hs : s < T₀
    · have hne : (⟨s, hs⟩ : Fin T₀) ≠ t := fun h ↦ hst (congrArg Fin.val h)
      simp [hs, hst, Function.update_of_ne hne]
    · simp [extendSeries_of_not_lt, hs, hst]

private lemma arPredict_update_eq {T₀ p M : ℕ} {R : Fin M → ℕ}
    (alpha : Fin p → ℂ) (G : TensorSeries T₀ M R) (t : Fin T₀) (Y : Tensor M R)
    (s : ℕ) (hs_ge : p ≤ s) :
    arPredict alpha (extendSeries (Function.update G t Y)) s =
      if hs : s ∈ Finset.Ico (t.1 + 1) (t.1 + p + 1) then
        arPredict alpha (extendSeries (Function.update G t 0)) s +
          alpha ⟨s - (t.1 + 1), by have h := Finset.mem_Ico.mp hs; omega⟩ • Y
      else
        arPredict alpha (extendSeries G) s := by
  by_cases hs : s ∈ Finset.Ico (t.1 + 1) (t.1 + p + 1)
  · simp only [hs, ↓reduceDIte]
    let i₀ : Fin p := ⟨s - (t.1 + 1), by have h := Finset.mem_Ico.mp hs; omega⟩
    have hi₀_eq : ∀ i : Fin p, s - (i.1 + 1) = t.1 ↔ i = i₀ := by
      intro i; have h := Finset.mem_Ico.mp hs; have hip := i.2
      constructor
      · intro hsub; apply Fin.ext; dsimp [i₀]; omega
      · intro hi; subst hi; dsimp [i₀]; omega
    ext idx
    simp only [arPredict_def, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hhead : alpha i₀ * extendSeries (Function.update G t Y) (s - (i₀.1 + 1)) idx =
        alpha i₀ * extendSeries (Function.update G t 0) (s - (i₀.1 + 1)) idx +
          alpha i₀ * Y idx := by
      have hsub : s - (i₀.1 + 1) = t.1 := (hi₀_eq i₀).mpr rfl
      rw [hsub, extendSeries_update_apply]; simp
    have htail : ∑ i ∈ Finset.univ.erase i₀,
        alpha i * extendSeries (Function.update G t Y) (s - (i.1 + 1)) idx =
        ∑ i ∈ Finset.univ.erase i₀,
          alpha i * extendSeries (Function.update G t 0) (s - (i.1 + 1)) idx := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : s - (i.1 + 1) ≠ t.1 := fun h ↦ Finset.ne_of_mem_erase hi ((hi₀_eq i).mp h)
      simp [extendSeries_update_apply, hne]
    rw [hhead, htail]; ring
  · simp only [hs, ↓reduceDIte]
    ext idx; simp only [arPredict_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : s - (i.1 + 1) ≠ t.1 := by
      intro hsub; apply hs; rw [Finset.mem_Ico]; have hip := i.2; omega
    simp [extendSeries_update_apply, hne]

private lemma tensorInner_sum_right {ι : Type*} (s : Finset ι) {M : ℕ} {I : Fin M → ℕ}
    (A : Tensor M I) (B : ι → Tensor M I) :
    tensorInner A (∑ i ∈ s, B i) = ∑ i ∈ s, tensorInner A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorInner_add_right, ih]

private lemma tensorNormSq_sub_sub_zero {M : ℕ} {I : Fin M → ℕ} (Z A : Tensor M I) :
    tensorNormSq (Z - A) - tensorNormSq (0 - A) =
      tensorNormSq Z - 2 * RCLike.re (tensorInner Z A) := by
  rw [tensorNormSq_sub, tensorNormSq_sub]; simp [tensorNormSq_zero, tensorInner_def]

private lemma updateG_ar_sum_diff {T₀ p M : ℕ} {R : Fin M → ℕ}
    (alpha : Fin p → ℂ) (G_amb : TensorSeries T₀ M R) (t : Fin T₀) (Z : Tensor M R) :
    (∑ x ∈ (Finset.Ico p T₀).attach,
      tensorNormSq (Function.update G_amb t Z ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ -
        arPredict alpha (extendSeries (Function.update G_amb t Z)) x.1)) -
    (∑ x ∈ (Finset.Ico p T₀).attach,
      tensorNormSq (Function.update G_amb t 0 ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ -
        arPredict alpha (extendSeries (Function.update G_amb t 0)) x.1)) =
    (if p ≤ t.1 then
      tensorNormSq (Z - arPredict alpha (extendSeries G_amb) t.1) -
        tensorNormSq (0 - arPredict alpha (extendSeries G_amb) t.1) else 0) +
    ∑ hs ∈ (futureCouplingRange T₀ p t.1).attach,
      (tensorNormSq (extendSeries G_amb hs.1 -
          arPredict alpha (extendSeries (Function.update G_amb t 0)) hs.1 -
          alpha (futureLagIndex hs.2) • Z) -
        tensorNormSq (extendSeries G_amb hs.1 -
          arPredict alpha (extendSeries (Function.update G_amb t 0)) hs.1)) := by
  rw [← Finset.sum_sub_distrib]
  let curTerm : ℝ := tensorNormSq (Z - arPredict alpha (extendSeries G_amb) t.1) -
    tensorNormSq (0 - arPredict alpha (extendSeries G_amb) t.1)
  let futTerm : (s : ℕ) → s ∈ futureCouplingRange T₀ p t.1 → ℝ := fun s hs ↦
    tensorNormSq (extendSeries G_amb s -
        arPredict alpha (extendSeries (Function.update G_amb t 0)) s -
        alpha (futureLagIndex hs) • Z) -
      tensorNormSq (extendSeries G_amb s -
        arPredict alpha (extendSeries (Function.update G_amb t 0)) s)
  have hterm : ∀ x ∈ (Finset.Ico p T₀).attach,
      tensorNormSq (Function.update G_amb t Z ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ -
        arPredict alpha (extendSeries (Function.update G_amb t Z)) x.1) -
      tensorNormSq (Function.update G_amb t 0 ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ -
        arPredict alpha (extendSeries (Function.update G_amb t 0)) x.1) =
      if x.1 = t.1 then curTerm else if hs : x.1 ∈ futureCouplingRange T₀ p t.1 then
        futTerm x.1 hs else 0 := by
    intro x _
    have hx_ge : p ≤ x.1 := (Finset.mem_Ico.mp x.2).1
    have hx_lt : x.1 < T₀ := (Finset.mem_Ico.mp x.2).2
    by_cases hxt : x.1 = t.1
    · have hx_fin : (⟨x.1, hx_lt⟩ : Fin T₀) = t := Fin.ext hxt
      have hnot_fut : t.1 ∉ Finset.Ico (t.1 + 1) (t.1 + p + 1) := by rw [Finset.mem_Ico]; omega
      rw [arPredict_update_eq alpha G_amb t Z x.1 hx_ge,
        arPredict_update_eq alpha G_amb t 0 x.1 hx_ge]
      simp only [hxt, ↓reduceIte, Function.update_self, curTerm, hnot_fut, ↓reduceDIte]
    · simp only [hxt, ↓reduceIte]
      have hx_ne : (⟨x.1, hx_lt⟩ : Fin T₀) ≠ t := fun h ↦ hxt (congrArg Fin.val h)
      rw [Function.update_of_ne hx_ne, Function.update_of_ne hx_ne]
      by_cases hfut : x.1 ∈ futureCouplingRange T₀ p t.1
      · have hfut' : x.1 ∈ Finset.Ico (t.1 + 1) (t.1 + p + 1) := by
          have hm := Finset.mem_Ico.mp hfut; rw [Finset.mem_Ico]; omega
        have h1_upd : arPredict alpha (extendSeries (Function.update G_amb t Z)) x.1 =
            arPredict alpha (extendSeries (Function.update G_amb t 0)) x.1 +
              alpha (futureLagIndex hfut) • Z := by
          rw [arPredict_update_eq alpha G_amb t Z x.1 hx_ge]; simp only [hfut', ↓reduceDIte]; rfl
        simp only [hfut, ↓reduceDIte, futTerm, h1_upd, ← extendSeries_of_lt G_amb hx_lt]
        congr 2; rw [sub_add_eq_sub_sub]
      · have hnot_fut : x.1 ∉ Finset.Ico (t.1 + 1) (t.1 + p + 1) := by
          intro hm; apply hfut; have hm2 := Finset.mem_Ico.mp hm
          rw [futureCouplingRange, Finset.mem_Ico]; omega
        simp only [hfut, ↓reduceDIte,
          arPredict_update_eq alpha G_amb t _ x.1 hx_ge, hnot_fut, ↓reduceDIte, sub_self]
  rw [Finset.sum_congr rfl hterm]
  have hsplit1 : (∑ x ∈ (Finset.Ico p T₀).attach,
      if x.1 = t.1 then curTerm else if hs : x.1 ∈ futureCouplingRange T₀ p t.1 then
        futTerm x.1 hs else 0) =
      (∑ x ∈ (Finset.Ico p T₀).attach, if x.1 = t.1 then curTerm else 0) +
      ∑ x ∈ (Finset.Ico p T₀).attach,
        if hs : x.1 ∈ futureCouplingRange T₀ p t.1 then futTerm x.1 hs else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxt : x.1 = t.1
    · have hnot_fut : t.1 ∉ futureCouplingRange T₀ p t.1 := by
        rw [futureCouplingRange, Finset.mem_Ico]; omega
      simp only [hxt, ↓reduceIte, hnot_fut, ↓reduceDIte, add_zero]
    · simp only [hxt, ↓reduceIte, zero_add]
  rw [hsplit1]; congr 1
  · by_cases hpt : p ≤ t.1
    · have ht_mem : t.1 ∈ Finset.Ico p T₀ := Finset.mem_Ico.mpr ⟨hpt, t.2⟩
      simp only [hpt, ↓reduceIte]; rw [Finset.sum_eq_single ⟨t.1, ht_mem⟩]
      · simp [curTerm]
      · intro x _ hx; have hne : x.1 ≠ t.1 := fun h ↦ hx (Subtype.ext h); simp [hne]
      · intro h; exact False.elim (h (Finset.mem_attach _ _))
    · simp only [hpt, ↓reduceIte]; rw [Finset.sum_eq_zero]; intro x _
      have hx_ge : p ≤ x.1 := (Finset.mem_Ico.mp x.2).1
      have hne : x.1 ≠ t.1 := fun h ↦ hpt (h ▸ hx_ge); simp [hne]
  · let S₁ := (Finset.Ico p T₀).attach.filter (fun y ↦ y.1 ∈ futureCouplingRange T₀ p t.1)
    have hsub : (∑ x ∈ (Finset.Ico p T₀).attach,
        if hs : x.1 ∈ futureCouplingRange T₀ p t.1 then futTerm x.1 hs else 0) =
        ∑ x ∈ S₁, if hs : x.1 ∈ futureCouplingRange T₀ p t.1 then futTerm x.1 hs else 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_).symm
      have hnot : x.1 ∉ futureCouplingRange T₀ p t.1 :=
        fun hm ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hm⟩)
      simp [hnot]
    rw [hsub]
    refine Finset.sum_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun y _ ↦ ⟨⟨y.1, by have hm := Finset.mem_Ico.mp y.2; rw [Finset.mem_Ico]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, y.2⟩, rfl⟩)
      (fun x hx ↦ ?_)
    simp only [(Finset.mem_filter.mp hx).2, ↓reduceDIte, futTerm]

/-- Exact quadratic expansion of `updateGSubproblemObj` (eq. `(14)`) around
`exactCoreTensorUpdate`. -/
theorem updateGSubproblemObj_sub_exact_eq {T₀ p M : ℕ} {I R : Fin M → ℕ}
    {phi lam : ℝ} (hphi : 0 < phi) (hlam : 0 < lam)
    (X : TensorSeries T₀ M I) (G_next G_prev : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (t : Fin T₀) (Y : Tensor M R) :
    let Y_star := exactCoreTensorUpdate phi lam X G_next G_prev alpha U t
    updateGSubproblemObj phi lam X G_next G_prev alpha U t Y -
      updateGSubproblemObj phi lam X G_next G_prev alpha U t Y_star =
      exactCoreUpdateDenom phi lam alpha T₀ t.1 * tensorNormSq (Y - Y_star) := by
  intro Y_star
  let G_amb := stageCoresAtStep G_next G_prev t
  let G_zero := Function.update G_amb t 0
  let c := exactCoreUpdateDenom phi lam alpha T₀ t.1
  let B := exactCoreUpdateNumer phi lam X G_next G_prev alpha U t
  have hc_pos : 0 < c := exactCoreUpdateDenom_pos hphi hlam alpha T₀ t.1
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hquad_form : ∀ Z : Tensor M R,
      updateGSubproblemObj phi lam X G_next G_prev alpha U t Z -
      updateGSubproblemObj phi lam X G_next G_prev alpha U t 0 =
        c * tensorNormSq Z - 2 * RCLike.re (tensorInner Z B) := by
    intro Z
    have htuck_diff : (∑ s : Fin T₀,
        tensorNormSq (Function.update G_amb t Z s - tuckerContract (fun m ↦ (U m)ᴴ) (X s))) -
        (∑ s : Fin T₀,
          tensorNormSq (Function.update G_amb t 0 s - tuckerContract (fun m ↦ (U m)ᴴ) (X s))) =
        tensorNormSq (Z - tuckerContract (fun m ↦ (U m)ᴴ) (X t)) -
          tensorNormSq (0 - tuckerContract (fun m ↦ (U m)ᴴ) (X t)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t]
      · simp
      · intro s _ hs; simp [Function.update_of_ne hs]
      · intro h; exact False.elim (h (Finset.mem_univ t))
    have hsplit : updateGSubproblemObj phi lam X G_next G_prev alpha U t Z -
        updateGSubproblemObj phi lam X G_next G_prev alpha U t 0 =
        ((∑ x ∈ (Finset.Ico p T₀).attach,
          tensorNormSq (Function.update G_amb t Z ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ -
            arPredict alpha (extendSeries (Function.update G_amb t Z)) x.1)) -
        (∑ x ∈ (Finset.Ico p T₀).attach,
          tensorNormSq (Function.update G_amb t 0 ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ -
            arPredict alpha (extendSeries (Function.update G_amb t 0)) x.1))) +
        phi * ((∑ s : Fin T₀, tensorNormSq (Function.update G_amb t Z s -
            tuckerContract (fun m ↦ (U m)ᴴ) (X s))) -
          (∑ s : Fin T₀, tensorNormSq (Function.update G_amb t 0 s -
            tuckerContract (fun m ↦ (U m)ᴴ) (X s)))) +
        (lam / 2) * (tensorNormSq (Z - G_prev t) - tensorNormSq (0 - G_prev t)) := by
      rw [updateGSubproblemObj_def, updateGSubproblemObj_def, stageOneObj_def, stageOneObj_def]
      ring
    rw [hsplit, updateG_ar_sum_diff, htuck_diff]
    have h1 : (if p ≤ t.1 then
        tensorNormSq (Z - arPredict alpha (extendSeries G_amb) t.1) -
          tensorNormSq (0 - arPredict alpha (extendSeries G_amb) t.1) else 0) =
        (if p ≤ t.1 then (1 : ℝ) else 0) * tensorNormSq Z -
        2 * RCLike.re (tensorInner Z
          (if p ≤ t.1 then arPredict alpha (extendSeries G_amb) t.1 else 0)) := by
      by_cases hpt : p ≤ t.1
      · simp only [hpt, ↓reduceIte, tensorNormSq_sub_sub_zero]; ring
      · simp [hpt, tensorInner_def]
    have h2 : (∑ hs ∈ (futureCouplingRange T₀ p t.1).attach,
        (tensorNormSq (extendSeries G_amb hs.1 -
            arPredict alpha (extendSeries G_zero) hs.1 -
            alpha (futureLagIndex hs.2) • Z) -
          tensorNormSq (extendSeries G_amb hs.1 -
            arPredict alpha (extendSeries G_zero) hs.1))) =
        (∑ hs ∈ (futureCouplingRange T₀ p t.1).attach,
          Complex.normSq (alpha (futureLagIndex hs.2))) * tensorNormSq Z -
        2 * RCLike.re (tensorInner Z (∑ hs ∈ (futureCouplingRange T₀ p t.1).attach,
          starRingEnd ℂ (alpha (futureLagIndex hs.2)) •
            (extendSeries G_amb hs.1 - arPredict alpha (extendSeries G_zero) hs.1))) := by
      rw [Finset.sum_mul, tensorInner_sum_right, map_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun hs _ ↦ ?_
      set D := extendSeries G_amb hs.1 - arPredict alpha (extendSeries G_zero) hs.1
      set a := alpha (futureLagIndex hs.2)
      rw [tensorNormSq_sub]
      have hnorm_smul : tensorNormSq (a • Z) = Complex.normSq a * tensorNormSq Z := by
        simp only [tensorNormSq_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      have hre_smul : RCLike.re (tensorInner D (a • Z)) =
          RCLike.re (tensorInner Z (starRingEnd ℂ a • D)) := by
        simp only [tensorInner_smul_right, RCLike.re_to_complex]
        have hconj := Complex.conj_re (a * tensorInner D Z)
        rw [map_mul, tensorInner_conj_symm] at hconj; exact hconj.symm
      rw [hnorm_smul, hre_smul]; ring
    have hB_inner : RCLike.re (tensorInner Z B) =
        RCLike.re (tensorInner Z
          (if p ≤ t.1 then arPredict alpha (extendSeries G_amb) t.1 else 0)) +
        phi * RCLike.re (tensorInner Z (tuckerContract (fun m ↦ (U m)ᴴ) (X t))) +
        (lam / 2) * RCLike.re (tensorInner Z (G_prev t)) +
        RCLike.re (tensorInner Z (∑ hs ∈ (futureCouplingRange T₀ p t.1).attach,
          starRingEnd ℂ (alpha (futureLagIndex hs.2)) •
            (extendSeries G_amb hs.1 - arPredict alpha (extendSeries G_zero) hs.1))) := by
      change RCLike.re (tensorInner Z
        ((if p ≤ t.1 then arPredict alpha (extendSeries G_amb) t.1 else 0) +
          (phi : ℂ) • tuckerContract (fun m ↦ (U m)ᴴ) (X t) +
          ((lam / 2 : ℝ) : ℂ) • G_prev t +
          ∑ hs ∈ (futureCouplingRange T₀ p t.1).attach,
            starRingEnd ℂ (alpha (futureLagIndex hs.2)) •
              (extendSeries G_amb hs.1 - arPredict alpha (extendSeries G_zero) hs.1))) = _
      rw [tensorInner_add_right, tensorInner_add_right, tensorInner_add_right,
        tensorInner_smul_right, tensorInner_smul_right, map_add, map_add, map_add]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    rw [h1, h2, tensorNormSq_sub_sub_zero, tensorNormSq_sub_sub_zero, hB_inner]
    dsimp [c, exactCoreUpdateDenom]; ring
  have hB_eq : B = (c : ℂ) • Y_star := by
    have hsmul : (c : ℂ) • ((c : ℂ)⁻¹ • B) = B := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    exact hsmul.symm
  have hdiff : updateGSubproblemObj phi lam X G_next G_prev alpha U t Y -
      updateGSubproblemObj phi lam X G_next G_prev alpha U t Y_star =
      (updateGSubproblemObj phi lam X G_next G_prev alpha U t Y -
        updateGSubproblemObj phi lam X G_next G_prev alpha U t 0) -
      (updateGSubproblemObj phi lam X G_next G_prev alpha U t Y_star -
        updateGSubproblemObj phi lam X G_next G_prev alpha U t 0) := by ring
  rw [hdiff, hquad_form Y, hquad_form Y_star, hB_eq, tensorInner_smul_right,
    tensorInner_smul_right, tensorInner_self_eq_tensorNormSq, tensorNormSq_sub]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.ofReal_re]; ring

/-- Global optimality and strict uniqueness of `exactCoreTensorUpdate` for the
$\mathcal{G}_t$-subproblem `(14)` whenever $\varphi > 0$ and $\lambda > 0$. -/
theorem exactCoreTensorUpdate_isGlobalMin {T₀ p M : ℕ} {I R : Fin M → ℕ}
    {phi lam : ℝ} (hphi : 0 < phi) (hlam : 0 < lam)
    (X : TensorSeries T₀ M I) (G_next G_prev : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (t : Fin T₀) :
    let Y_star := exactCoreTensorUpdate phi lam X G_next G_prev alpha U t
    (∀ Y : Tensor M R,
      updateGSubproblemObj phi lam X G_next G_prev alpha U t Y_star ≤
        updateGSubproblemObj phi lam X G_next G_prev alpha U t Y) ∧
    (∀ Y : Tensor M R, Y ≠ Y_star →
      updateGSubproblemObj phi lam X G_next G_prev alpha U t Y_star <
        updateGSubproblemObj phi lam X G_next G_prev alpha U t Y) := by
  intro Y_star
  have hc_pos := exactCoreUpdateDenom_pos hphi hlam alpha T₀ t.1
  refine ⟨fun Y ↦ ?_, fun Y hne ↦ ?_⟩
  · have hdiff := updateGSubproblemObj_sub_exact_eq hphi hlam X G_next G_prev alpha U t Y
    nlinarith [tensorNormSq_nonneg (Y - Y_star)]
  · have hdiff := updateGSubproblemObj_sub_exact_eq hphi hlam X G_next G_prev alpha U t Y
    have hnorm_pos : 0 < tensorNormSq (Y - Y_star) := lt_of_le_of_ne (tensorNormSq_nonneg _)
      (fun h ↦ hne (sub_eq_zero.mp (tensorNormSq_eq_zero_iff.mp h.symm)))
    nlinarith

/-- Printed core tensor update formulas (eqs. `(15)` for $t < p$ and `(16)` for $t \ge p$),
which omit the future AR residual terms $s > t$. -/
noncomputable def printedCoreTensorUpdate {T₀ p M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I)
    (G_next G_prev : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (t : Fin T₀) : Tensor M R :=
  let G_amb := stageCoresAtStep G_next G_prev t
  if t.1 < p then
    ((phi + lam / 2 : ℝ)⁻¹ : ℂ) •
      ((phi : ℂ) • tuckerContract (fun m ↦ (U m)ᴴ) (X t) + ((lam / 2 : ℝ) : ℂ) • G_prev t)
  else
    ((1 + phi + lam / 2 : ℝ)⁻¹ : ℂ) •
      (arPredict alpha (extendSeries G_amb) t.1 +
        (phi : ℂ) • tuckerContract (fun m ↦ (U m)ᴴ) (X t) + ((lam / 2 : ℝ) : ℂ) • G_prev t)

/-- Whenever there is no active future AR coupling from time $t$ (in particular at the final
step $t + 1 = T_0$ or when all future coupling coefficients $\alpha_{s - (t + 1)}$ vanish),
`exactCoreTensorUpdate` and `printedCoreTensorUpdate` agree identically. -/
theorem exactCoreTensorUpdate_eq_printed_of_no_future {T₀ p M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I)
    (G_next G_prev : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (t : Fin T₀)
    (hnofut : ∀ s (_hs1 : t.1 < s) (_hs2 : s < T₀) (hsp : s - (t.1 + 1) < p),
      alpha ⟨s - (t.1 + 1), hsp⟩ = 0) :
    exactCoreTensorUpdate phi lam X G_next G_prev alpha U t =
      printedCoreTensorUpdate phi lam X G_next G_prev alpha U t := by
  have halpha_zero : ∀ hs ∈ (futureCouplingRange T₀ p t.1).attach,
      alpha (futureLagIndex hs.2) = 0 := fun hs _ ↦ by
    have hm := Finset.mem_Ico.mp hs.2; exact hnofut hs.1 (by omega) (by omega) (by omega)
  have hdenom : exactCoreUpdateDenom phi lam alpha T₀ t.1 =
      if t.1 < p then phi + lam / 2 else 1 + phi + lam / 2 := by
    unfold exactCoreUpdateDenom
    rw [Finset.sum_eq_zero fun hs hmem ↦ by simp [halpha_zero hs hmem], add_zero]
    by_cases hlt : t.1 < p <;> simp [hlt, not_le.mpr]
  have hnumer : exactCoreUpdateNumer phi lam X G_next G_prev alpha U t =
      if t.1 < p then
        (phi : ℂ) • tuckerContract (fun m ↦ (U m)ᴴ) (X t) + ((lam / 2 : ℝ) : ℂ) • G_prev t
      else
        arPredict alpha (extendSeries (stageCoresAtStep G_next G_prev t)) t.1 +
          (phi : ℂ) • tuckerContract (fun m ↦ (U m)ᴴ) (X t) +
          ((lam / 2 : ℝ) : ℂ) • G_prev t := by
    have hsum0 : (∑ hs ∈ (futureCouplingRange T₀ p t.1).attach,
        starRingEnd ℂ (alpha (futureLagIndex hs.2)) •
          (extendSeries (stageCoresAtStep G_next G_prev t) hs.1 -
            arPredict alpha
              (extendSeries (Function.update (stageCoresAtStep G_next G_prev t) t 0)) hs.1)) = 0 :=
      Finset.sum_eq_zero fun hs hmem ↦ by simp [halpha_zero hs hmem]
    unfold exactCoreUpdateNumer; dsimp only; rw [hsum0, add_zero]
    by_cases hlt : t.1 < p <;> simp [hlt, not_le.mpr]
  unfold exactCoreTensorUpdate printedCoreTensorUpdate
  rw [hdenom, hnumer]; by_cases hlt : t.1 < p <;> simp [hlt]

/-- Future-coupling counterexample for the $\mathcal{G}_t$-subproblem `(14)` vs printed eq.
`(15)`: at $T_0 = 2, p = 1, t = 0$, `printedCoreTensorUpdate` ignores the $s = 1$ AR term
and produces $0$ (objective $1$), whereas `exactCoreTensorUpdate` produces $1/3$ (objective
$2/3 < 1$). -/
theorem erratum_update_g_future_coupling_counterexample :
    let I : Fin 1 → ℕ := fun _ ↦ 1; let R : Fin 1 → ℕ := fun _ ↦ 1
    let phi : ℝ := 1; let lam : ℝ := 2; let alpha : Fin 1 → ℂ := ![1]
    let X : TensorSeries 2 1 I := ![0, fun _ ↦ 1]
    let G_prev : TensorSeries 2 1 R := ![0, fun _ ↦ 1]
    let U : (j : Fin 1) → Matrix (Fin (I j)) (Fin (R j)) ℂ := fun _ ↦ 1
    let Y_print := printedCoreTensorUpdate phi lam X G_prev G_prev alpha U 0
    let Y_exact := exactCoreTensorUpdate phi lam X G_prev G_prev alpha U 0
    Y_print = 0 ∧ Y_exact = (fun _ ↦ (1 : ℂ) / 3) ∧
    updateGSubproblemObj phi lam X G_prev G_prev alpha U 0 Y_print = 1 ∧
    updateGSubproblemObj phi lam X G_prev G_prev alpha U 0 Y_exact = 2 / 3 ∧
    updateGSubproblemObj phi lam X G_prev G_prev alpha U 0 Y_exact <
      updateGSubproblemObj phi lam X G_prev G_prev alpha U 0 Y_print := by
  intro I R phi lam alpha X G_prev U Y_print Y_exact
  have hprint : Y_print = 0 := by
    ext idx; simp [Y_print, printedCoreTensorUpdate, X, G_prev, phi, lam]
  have h1_fut : 1 ∈ futureCouplingRange 2 1 0 := by decide
  have hexact : Y_exact = (fun _ ↦ (1 : ℂ) / 3) := by
    ext idx
    have hdenom : exactCoreUpdateDenom phi lam alpha 2 0 = 3 := by
      unfold exactCoreUpdateDenom; rw [Finset.sum_eq_single ⟨1, h1_fut⟩]
      · simp [phi, lam, alpha]; norm_num
      · intro x _ hx; exfalso; apply hx; apply Subtype.ext
        have hm := Finset.mem_Ico.mp x.2; dsimp; omega
      · intro h; exact False.elim (h (Finset.mem_attach _ _))
    have hnumer : exactCoreUpdateNumer phi lam X G_prev G_prev alpha U 0 idx = 1 := by
      unfold exactCoreUpdateNumer; rw [Finset.sum_eq_single ⟨1, h1_fut⟩]
      · simp [phi, lam, alpha, X, G_prev, stageCoresAtStep, arPredict_def]
      · intro x _ hx; exfalso; apply hx; apply Subtype.ext
        have hm := Finset.mem_Ico.mp x.2; dsimp; omega
      · intro h; exact False.elim (h (Finset.mem_attach _ _))
    simp [Y_exact, exactCoreTensorUpdate, hdenom, hnumer]
  have h1_mem : 1 ∈ Finset.Ico 1 2 := by decide
  have hobj_print : updateGSubproblemObj phi lam X G_prev G_prev alpha U 0 Y_print = 1 := by
    rw [hprint, updateGSubproblemObj_def, stageOneObj_def]
    rw [Finset.sum_eq_single ⟨1, h1_mem⟩]
    · simp only [Fin.sum_univ_two, Fin.isValue, phi, lam, alpha, X, G_prev, U,
        arPredict_def, tensorNormSq_def]
      rw [Fintype.sum_unique]; simp [stageCoresAtStep]
    · intro x _ hx; exfalso; apply hx; apply Subtype.ext
      have hm := Finset.mem_Ico.mp x.2; dsimp; omega
    · intro h; exact False.elim (h (Finset.mem_attach _ _))
  have hobj_exact : updateGSubproblemObj phi lam X G_prev G_prev alpha U 0 Y_exact = 2 / 3 := by
    rw [hexact, updateGSubproblemObj_def, stageOneObj_def]
    rw [Finset.sum_eq_single ⟨1, h1_mem⟩]
    · simp only [Fin.sum_univ_two, Fin.isValue, phi, lam, alpha, X, G_prev, U,
        arPredict_def, tensorNormSq_def]
      rw [Fintype.sum_unique]; simp [stageCoresAtStep]; norm_num [Complex.normSq]
    · intro x _ hx; exfalso; apply hx; apply Subtype.ext
      have hm := Finset.mem_Ico.mp x.2; dsimp; omega
    · intro h; exact False.elim (h (Finset.mem_attach _ _))
  refine ⟨hprint, hexact, hobj_print, hobj_exact, ?_⟩; rw [hobj_print, hobj_exact]; norm_num

end Papers.arxiv_2403_18320
