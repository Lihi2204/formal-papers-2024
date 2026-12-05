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

public import Papers.arxiv_2408_02550.PredicatesLabelsSat

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Product PMFs and Fiberwise Markov-Kernel Coupling

Constructive Markov-kernel coupling machinery used in the satisfiability ("if") proof for edge
and face constraints ($\mathrm{Sat}_{\ne 1/2}$, $\mathrm{Sat}_{\le 1/2}$, $\mathrm{Sat}_{\le 3/4}$)
in Sections 4.4–4.6 of Michał Makowski's paper *On the Complexity of the Conditional Independence
Implication Problem With Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- `piPMF`, `piPMF_apply`, `piPMF_map_eval`: finite independent product of probability mass
  functions over `∀ m : M, α m`.
- `filterUnifPMF`, `filterUnifPMF_apply`: uniform distribution on a nonempty decidable subset
  of `Fin k`.
- `satKernel`, `satKernel_coupling`: fiberwise Markov kernel coupling `(W, F)` with an auxiliary
  uniform variable `U ~ Unif(k)` satisfying `U ⊥ (E, V_S, \bar{V}_{\bar{S}})` and
  `H(F | V_S, \bar{V}_{\bar{S}}, E, U) = 0`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.4 (`\label{section:edges}`,
  lines 785–845): satisfiability Markov kernel for $\mathrm{Sat}_{\ne 1/2}$,
  $\mathrm{Sat}_{\le 1/2}$, and $\mathrm{Sat}_{\le 3/4}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section KernelCoupling

private lemma fin_two_cases_coupling (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Independent finite product of discrete probability mass functions `κ : ∀ m, PMF (α m)`. -/
noncomputable def piPMF {M : Type*} [Fintype M] {α : M → Type*}
    [∀ m, Fintype (α m)] (κ : ∀ m, PMF (α m)) : PMF (∀ m, α m) :=
  ⟨fun f ↦ ∏ m : M, κ m (f m), by
    classical
    have hsum : (∑ f : ∀ m, α m, ∏ m : M, κ m (f m)) = 1 := by
      calc ∑ f : ∀ m, α m, ∏ m : M, κ m (f m)
          = ∏ m : M, ∑ a : α m, κ m a := (Fintype.prod_sum fun m a ↦ κ m a).symm
        _ = ∏ _m : M, (1 : ℝ≥0∞) := Finset.prod_congr rfl fun m _ ↦ by
            simpa [tsum_fintype] using (κ m).tsum_coe
        _ = 1 := Finset.prod_const_one
    rw [← hsum]
    exact hasSum_fintype _⟩

lemma piPMF_apply {M : Type*} [Fintype M] {α : M → Type*}
    [∀ m, Fintype (α m)] (κ : ∀ m, PMF (α m)) (f : ∀ m, α m) :
    piPMF κ f = ∏ m : M, κ m (f m) := by
  unfold piPMF; rfl

/-- Evaluating `piPMF κ` at a single coordinate `m₀ : M` yields `κ m₀`. -/
theorem piPMF_map_eval {M : Type*} [Fintype M] {α : M → Type*}
    [∀ m, Fintype (α m)] (κ : ∀ m, PMF (α m)) (m₀ : M) :
    (piPMF κ).map (fun f ↦ f m₀) = κ m₀ := by
  classical
  ext u₀
  rw [PMF.map_apply, tsum_fintype]
  let g : ∀ m : M, α m → ℝ≥0∞ := fun m a ↦
    if h : m = m₀ then (if a = h ▸ u₀ then κ m a else 0) else κ m a
  have hsum : (∑ f : ∀ m, α m, if u₀ = f m₀ then piPMF κ f else 0) =
      ∑ f : ∀ m, α m, ∏ m : M, g m (f m) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : u₀ = f m₀
    · rw [ite_eq_left hf, piPMF_apply]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      by_cases hm : m = m₀
      · subst hm; simp [g, hf]
      · simp [g, hm]
    · rw [ite_eq_right hf]
      exact (Finset.prod_eq_zero (Finset.mem_univ m₀) (by
        simp [g, show f m₀ ≠ u₀ from fun h ↦ hf h.symm])).symm
  rw [hsum, ← Fintype.prod_sum g, Finset.prod_eq_single m₀]
  · simp only [g, ↓reduceDIte]
    rw [Finset.sum_eq_single u₀]
    · simp
    · intro a _ ha; simp [ha]
    · intro hm; exact absurd (Finset.mem_univ u₀) hm
  · intro m _ hm
    simp only [g, dite_eq_right hm]
    simpa [tsum_fintype] using (κ m).tsum_coe
  · intro hm; exact absurd (Finset.mem_univ m₀) hm

/-- Uniform probability mass function supported on `{u : Fin k | P u}` when nonempty. -/
noncomputable def filterUnifPMF {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (hP : (Finset.univ.filter P).Nonempty) : PMF (Fin k) :=
  ⟨fun u ↦ if P u then ((Finset.univ.filter P).card : ℝ≥0∞)⁻¹ else 0, by
    have hc : (Finset.univ.filter P).card ≠ 0 := hP.card_pos.ne'
    have hsum : (∑ u : Fin k, if P u then ((Finset.univ.filter P).card : ℝ≥0∞)⁻¹ else 0) = 1 := by
      calc ∑ u : Fin k, (if P u then ((Finset.univ.filter P).card : ℝ≥0∞)⁻¹ else 0)
          = ∑ _u ∈ Finset.univ.filter P, ((Finset.univ.filter P).card : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_filter]
        _ = ((Finset.univ.filter P).card : ℝ≥0∞) * ((Finset.univ.filter P).card : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hc) (ENNReal.natCast_ne_top _)
    rw [← hsum]
    exact hasSum_fintype _⟩

lemma filterUnifPMF_apply {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (hP : (Finset.univ.filter P).Nonempty) (u : Fin k) :
    filterUnifPMF P hP u = if P u then ((Finset.univ.filter P).card : ℝ≥0∞)⁻¹ else 0 := by
  unfold filterUnifPMF; rfl

private lemma card_filter_lt {k r : ℕ} (hr : r ≤ k) :
    (Finset.univ.filter fun u : Fin k ↦ u.1 < r).card = r := by
  let emb : Fin r ↪ Fin k :=
    ⟨fun i ↦ ⟨i.1, i.2.trans_le hr⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩
  have hbij : Finset.univ.filter (fun u : Fin k ↦ u.1 < r) =
      (Finset.univ : Finset (Fin r)).map emb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hu; exact ⟨⟨u.1, hu⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.2
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_ge {k r : ℕ} (hr : r ≤ k) :
    (Finset.univ.filter fun u : Fin k ↦ r ≤ u.1).card = k - r := by
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun u ↦ u.1 < r)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hc
  rw [card_filter_lt hr] at hc
  omega

/-- Single-constraint Markov kernel `κ : T × Fin 2 → PMF (Fin k)` coupling `(W, F)` with `U`
on the ambiguous `maskZero` fiber of `E` (`Section 4.4`, lines 785–845). -/
noncomputable def satKernel {T αE : Type*} {k lblLen : ℕ} [NeZero k]
    (S Sbar : Finset (Fin lblLen)) (W : T → Fin lblLen → Fin 2)
    (E : T → αE) (rFun : αE → ℕ) (hr_lt : ∀ e, rFun e < k)
    (hpos : ∀ t, satIndicator (W t) S Sbar = true → 0 < rFun (E t)) :
    T × Fin 2 → PMF (Fin k)
  | (t, 0) =>
    filterUnifPMF (fun u : Fin k ↦ rFun (E t) ≤ u.1)
      (show (Finset.univ.filter fun u : Fin k ↦ rFun (E t) ≤ u.1).Nonempty from
        ⟨⟨rFun (E t), hr_lt (E t)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩)
  | (t, 1) =>
    if hs : satIndicator (W t) S Sbar = true then
      filterUnifPMF (fun u : Fin k ↦ u.1 < rFun (E t))
        (show (Finset.univ.filter fun u : Fin k ↦ u.1 < rFun (E t)).Nonempty from
          ⟨⟨0, NeZero.pos k⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos t hs⟩⟩)
    else
      PMF.uniformFintype (Fin k)

private lemma satKernel_zero_apply {T αE : Type*} {k lblLen : ℕ} [NeZero k]
    (S Sbar : Finset (Fin lblLen)) (W : T → Fin lblLen → Fin 2)
    (E : T → αE) (rFun : αE → ℕ) (hr_lt : ∀ e, rFun e < k)
    (hpos : ∀ t, satIndicator (W t) S Sbar = true → 0 < rFun (E t)) (t : T) (u : Fin k) :
    satKernel S Sbar W E rFun hr_lt hpos (t, 0) u =
      if rFun (E t) ≤ u.1 then ((k - rFun (E t) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  dsimp only [satKernel]
  rw [filterUnifPMF_apply, card_filter_ge (hr_lt (E t)).le]

private lemma satKernel_one_pos_apply {T αE : Type*} {k lblLen : ℕ} [NeZero k]
    (S Sbar : Finset (Fin lblLen)) (W : T → Fin lblLen → Fin 2)
    (E : T → αE) (rFun : αE → ℕ) (hr_lt : ∀ e, rFun e < k)
    (hpos : ∀ t, satIndicator (W t) S Sbar = true → 0 < rFun (E t)) (t : T)
    (hs : satIndicator (W t) S Sbar = true) (u : Fin k) :
    satKernel S Sbar W E rFun hr_lt hpos (t, 1) u =
      if u.1 < rFun (E t) then ((rFun (E t) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  dsimp only [satKernel]
  rw [dite_eq_left hs, filterUnifPMF_apply, card_filter_lt (hr_lt (E t)).le]

private lemma satKernel_one_neg_apply {T αE : Type*} {k lblLen : ℕ} [NeZero k]
    (S Sbar : Finset (Fin lblLen)) (W : T → Fin lblLen → Fin 2)
    (E : T → αE) (rFun : αE → ℕ) (hr_lt : ∀ e, rFun e < k)
    (hpos : ∀ t, satIndicator (W t) S Sbar = true → 0 < rFun (E t)) (t : T)
    (hns : satIndicator (W t) S Sbar ≠ true) (u : Fin k) :
    satKernel S Sbar W E rFun hr_lt hpos (t, 1) u = (k : ℝ≥0∞)⁻¹ := by
  dsimp only [satKernel]
  rw [dite_eq_right hns, PMF.uniformFintype_apply, Fintype.card_fin]

private lemma ennreal_mul_inv_eq_of_mul_eq {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) :
    (a : ℝ≥0∞) * (b : ℝ≥0∞)⁻¹ = (c : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ := by
  have hb0 : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hb
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hd
  have heq : (a : ℝ≥0∞) * (d : ℝ≥0∞) = (c : ℝ≥0∞) * (b : ℝ≥0∞) := by exact_mod_cast h
  calc (a : ℝ≥0∞) * (b : ℝ≥0∞)⁻¹
      = (a : ℝ≥0∞) * ((d : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) * (b : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hd0 (ENNReal.natCast_ne_top _), mul_one]
    _ = ((a : ℝ≥0∞) * (d : ℝ≥0∞)) * ((d : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹) := by ring
    _ = ((c : ℝ≥0∞) * (b : ℝ≥0∞)) * ((d : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹) := by rw [heq]
    _ = (c : ℝ≥0∞) * ((b : ℝ≥0∞) * (b : ℝ≥0∞)⁻¹) * (d : ℝ≥0∞)⁻¹ := by ring
    _ = (c : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hb0 (ENNReal.natCast_ne_top _), mul_one]

/-- Exact coupling verification for `satKernel`: on `(T × Fin 2, unif)`, any kernel component
using `satKernel` yields `U ~ Unif(k)`, `U ⊥ (E, V_S, Vb_{Sbar})`, and
`H(F | V_S, Vb_{Sbar}, E, U) = 0`. -/
theorem satKernel_coupling {T αE Aux : Type*} [Fintype T] [Fintype αE] [DecidableEq αE]
    [Finite Aux] {k lblLen : ℕ} [NeZero k] (hTpos : 0 < Fintype.card T)
    (S Sbar : Finset (Fin lblLen)) (W : T → Fin lblLen → Fin 2) (E : T → αE)
    (l : ℕ) (rFun : αE → ℕ) (hr_lt : ∀ e, rFun e < k)
    (hfib : ∀ e : αE,
      (Finset.univ.filter fun t : T ↦ E t = e).card = 0 ∨
      ((Finset.univ.filter fun t : T ↦ E t = e).card = l ∧
       (Finset.univ.filter fun t : T ↦ E t = e ∧ satIndicator (W t) S Sbar = true).card * k =
         rFun e * (l + (Finset.univ.filter fun t : T ↦ E t = e ∧
           satIndicator (W t) S Sbar = true).card)))
    (hpos : ∀ t, satIndicator (W t) S Sbar = true → 0 < rFun (E t))
    (κ : T × Fin 2 → PMF Aux) (proj : Aux → Fin k)
    (hproj : ∀ tf, (κ tf).map proj = satKernel S Sbar W E rFun hr_lt hpos tf) :
    let _ : Nonempty T := Fintype.card_pos_iff.1 hTpos
    let Ω₀ := T × Fin 2
    let p₀ : PMF Ω₀ := PMF.uniformFintype Ω₀
    let q : PMF (Ω₀ × Aux) := p₀.bind fun tf ↦ (κ tf).map fun a ↦ (tf, a)
    let V : Ω₀ → Fin lblLen → Fin 2 := fun tf i ↦ (1 - W tf.1 i) * tf.2
    let Vb : Ω₀ → Fin lblLen → Fin 2 := fun tf i ↦ W tf.1 i * tf.2
    let U : Ω₀ × Aux → Fin k := fun z ↦ proj z.2
    q.map U = PMF.uniformFintype (Fin k) ∧
    mutualInfoBits q U (fun z ↦ (E z.1.1, maskRV V S z.1, maskRV Vb Sbar z.1)) = 0 ∧
    condEntropyBits q (fun z ↦ z.1.2)
      (fun z ↦ (maskRV V S z.1, maskRV Vb Sbar z.1, E z.1.1, U z)) = 0 := by
  classical
  have := Fintype.ofFinite Aux
  intro _ Ω₀ p₀ q V Vb U
  let Y : Ω₀ → αE × (Fin lblLen → Option (Fin 2)) × (Fin lblLen → Option (Fin 2)) :=
    fun tf ↦ (E tf.1, maskRV V S tf, maskRV Vb Sbar tf)
  have hY_f0 : ∀ t : T, maskRV V S (t, 0) = maskZero S ∧
      maskRV Vb Sbar (t, 0) = maskZero Sbar := fun t ↦ by
    constructor <;> funext i <;>
      by_cases hi : i ∈ S <;> by_cases hib : i ∈ Sbar <;>
      simp [V, Vb, maskZero_def, hi, hib]
  have hY_f1_sat : ∀ t : T,
      (maskRV V S (t, 1) = maskZero S ∧ maskRV Vb Sbar (t, 1) = maskZero Sbar) ↔
      satIndicator (W t) S Sbar = true := fun t ↦ by
    rw [satIndicator_eq_true_iff]
    constructor
    · rintro ⟨hV, hVb⟩
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have := congrFun hV i
        simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def, Option.some.injEq, V, mul_one]
          at this
        rcases fin_two_cases_coupling (W t i) with h0 | h1
        · rw [h0] at this; cases this
        · exact h1
      · have := congrFun hVb i
        simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def, Option.some.injEq, Vb, mul_one]
          at this
        rcases fin_two_cases_coupling (W t i) with h0 | h1
        · exact h0
        · rw [h1] at this; cases this
    · rintro ⟨h1, h0⟩
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · by_cases hi : i ∈ S <;> simp [V, maskZero_def, hi, h1]
      · by_cases hi : i ∈ Sbar <;> simp [Vb, maskZero_def, hi, h0]
  have hmarg_pair : ∀ y u,
      q.map (fun z ↦ (Y z.1, U z)) (y, u) = (p₀.map Y y) * (k : ℝ≥0∞)⁻¹ := by
    intro ⟨e, mV, mVb⟩ u
    have hq_map : q.map (fun z ↦ (Y z.1, U z)) ((e, mV, mVb), u) =
        ∑ tf : Ω₀, p₀ tf * (if (e, mV, mVb) = Y tf then
          satKernel S Sbar W E rFun hr_lt hpos tf u else 0) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      have hbind : ∀ tf : Ω₀, ∀ a : Aux,
          q (tf, a) = p₀ tf * (κ tf a) := fun tf a ↦ by
        dsimp only [q]
        rw [PMF.bind_apply, tsum_eq_single tf]
        · rw [PMF.map_apply, tsum_eq_single a]
          · simp
          · intro a' ha'
            have hne : (tf, a) ≠ (tf, a') := fun h ↦ ha' (congrArg Prod.snd h).symm
            simp [hne]
        · intro tf' htf'
          have h0 : (κ tf').map (fun a' ↦ (tf', a')) (tf, a) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun a' _ ↦ ?_
            have hne : (tf, a) ≠ (tf', a') := fun h ↦ htf' (congrArg Prod.fst h).symm
            simp [hne]
          simp [h0]
      simp_rw [hbind]
      refine Finset.sum_congr rfl fun tf _ ↦ ?_
      by_cases hy : (e, mV, mVb) = Y tf
      · rw [ite_eq_left hy, ← hproj tf, PMF.map_apply, tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : u = proj a
        · simp [ha, hy, U]
        · have hne : ((e, mV, mVb), u) ≠ (Y tf, U (tf, a)) := fun h ↦ ha
            (congrArg Prod.snd h)
          simp [ha, hne]
      · rw [ite_eq_right hy, mul_zero]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : ((e, mV, mVb), u) ≠ (Y tf, U (tf, a)) := fun h ↦ hy
          (congrArg Prod.fst h)
        simp [hne]
    have hp0_const : ∀ tf : Ω₀, p₀ tf = (Fintype.card Ω₀ : ℝ≥0∞)⁻¹ := fun tf ↦ by
      dsimp only [p₀]; rw [PMF.uniformFintype_apply]
    have hΩpos : 0 < Fintype.card Ω₀ := by
      rw [Fintype.card_prod, Fintype.card_fin]; omega
    have hp_val : p₀.map Y (e, mV, mVb) =
        ((Finset.univ.filter fun tf : Ω₀ ↦ Y tf = (e, mV, mVb)).card : ℝ≥0∞) *
          (Fintype.card Ω₀ : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype]
      trans (∑ tf ∈ Finset.univ.filter (fun tf : Ω₀ ↦ Y tf = (e, mV, mVb)),
          (Fintype.card Ω₀ : ℝ≥0∞)⁻¹)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun tf _ ↦ ?_
        by_cases h : Y tf = (e, mV, mVb) <;> simp [eq_comm, hp0_const, h]
      · rw [Finset.sum_const, nsmul_eq_mul]
    rw [hq_map, hp_val]
    by_cases hm : mV = maskZero S ∧ mVb = maskZero Sbar
    · rcases hm with ⟨rfl, rfl⟩
      rcases hfib e with hzero | ⟨hcard_e, hmul_ae⟩
      · have hno : ∀ tf : Ω₀, Y tf ≠ (e, maskZero S, maskZero Sbar) := fun tf heq ↦ by
          have hEt : E tf.1 = e := congrArg Prod.fst heq
          have hmem : tf.1 ∈ Finset.univ.filter fun t : T ↦ E t = e :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hEt⟩
          rw [Finset.card_eq_zero.1 hzero] at hmem
          exact Finset.notMem_empty _ hmem
        have hLHS : (∑ tf : Ω₀, p₀ tf * if (e, maskZero S, maskZero Sbar) = Y tf then
            satKernel S Sbar W E rFun hr_lt hpos tf u else 0) = 0 :=
          Finset.sum_eq_zero fun tf _ ↦ by simp [(hno tf).symm]
        have hRHS : (Finset.univ.filter fun tf : Ω₀ ↦
            Y tf = (e, maskZero S, maskZero Sbar)).card = 0 :=
          Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun tf _ ↦ hno tf)
        rw [hLHS, hRHS]; simp
      · let E₀ := Finset.univ.filter fun t : T ↦ E t = e
        let A₀ := Finset.univ.filter fun t : T ↦ E t = e ∧ satIndicator (W t) S Sbar = true
        have hE₀ : E₀.card = l := hcard_e
        change A₀.card * k = rFun e * (l + A₀.card) at hmul_ae
        have hsum_split : (∑ tf : Ω₀, p₀ tf * if (e, maskZero S, maskZero Sbar) = Y tf then
            satKernel S Sbar W E rFun hr_lt hpos tf u else 0) =
            (Fintype.card Ω₀ : ℝ≥0∞)⁻¹ *
              ((∑ t ∈ E₀, satKernel S Sbar W E rFun hr_lt hpos (t, 0) u) +
               (∑ t ∈ A₀, satKernel S Sbar W E rFun hr_lt hpos (t, 1) u)) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fin.sum_univ_two, hp0_const]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add,
            Finset.sum_filter, Finset.sum_filter]
          congr 2
          · refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases het : E t = e
            · have hy0 : Y (t, 0) = (e, maskZero S, maskZero Sbar) :=
                Prod.ext het (Prod.ext (hY_f0 t).1 (hY_f0 t).2)
              simp [het, hy0]
            · have hy0 : (e, maskZero S, maskZero Sbar) ≠ Y (t, 0) :=
                fun h ↦ het (congrArg Prod.fst h).symm
              simp [het, hy0]
          · refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases het : E t = e ∧ satIndicator (W t) S Sbar = true
            · have hm1 := (hY_f1_sat t).2 het.2
              have hy1 : Y (t, 1) = (e, maskZero S, maskZero Sbar) :=
                Prod.ext het.1 (Prod.ext hm1.1 hm1.2)
              simp [het, hy1]
            · have hy1 : (e, maskZero S, maskZero Sbar) ≠ Y (t, 1) := fun h ↦ het
                ⟨(congrArg Prod.fst h).symm,
                 (hY_f1_sat t).1 ⟨(congrArg (fun x ↦ x.2.1) h).symm,
                   (congrArg (fun x ↦ x.2.2) h).symm⟩⟩
              rw [ite_eq_right het, ite_eq_right hy1]
        have hcard_filt :
            (Finset.univ.filter fun tf : Ω₀ ↦ Y tf = (e, maskZero S, maskZero Sbar)).card =
              l + A₀.card := by
          have hsub : (Finset.univ.filter fun tf : Ω₀ ↦
              Y tf = (e, maskZero S, maskZero Sbar)) =
              (E₀.image fun t ↦ (t, (0 : Fin 2))) ∪ (A₀.image fun t ↦ (t, (1 : Fin 2))) := by
            ext ⟨t, f⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, E₀, A₀]
            rcases fin_two_cases_coupling f with rfl | rfl
            · constructor
              · intro hy; left; exact ⟨t, congrArg Prod.fst hy, rfl⟩
              · rintro (⟨t', ht', h⟩ | ⟨_, _, h⟩)
                · rcases Prod.mk.inj h with ⟨rfl, _⟩
                  exact Prod.ext ht' (Prod.ext (hY_f0 t').1 (hY_f0 t').2)
                · cases h
            · constructor
              · intro hy; right
                exact ⟨t, ⟨congrArg Prod.fst hy, (hY_f1_sat t).1
                  ⟨congrArg (fun x ↦ x.2.1) hy, congrArg (fun x ↦ x.2.2) hy⟩⟩, rfl⟩
              · rintro (⟨_, _, h⟩ | ⟨t', ht', h⟩)
                · cases h
                · rcases Prod.mk.inj h with ⟨rfl, _⟩
                  have hm1 := (hY_f1_sat t').2 ht'.2
                  exact Prod.ext ht'.1 (Prod.ext hm1.1 hm1.2)
          rw [hsub, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
              (fun _ _ h ↦ (Prod.mk.inj h).1),
            Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hE₀]
          rw [Finset.disjoint_left]
          rintro ⟨t, f⟩ h1 h2
          obtain ⟨_, _, h1'⟩ := Finset.mem_image.1 h1
          obtain ⟨_, _, h2'⟩ := Finset.mem_image.1 h2
          cases h1'.trans h2'.symm
        rw [hsum_split, hcard_filt]
        have hr_lt_e := hr_lt e
        have hsum_E₀ : (∑ t ∈ E₀, satKernel S Sbar W E rFun hr_lt hpos (t, 0) u) =
            if rFun e ≤ u.1 then (l : ℝ≥0∞) * ((k - rFun e : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
          have hterm : ∀ t ∈ E₀, satKernel S Sbar W E rFun hr_lt hpos (t, 0) u =
              if rFun e ≤ u.1 then ((k - rFun e : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun t ht ↦ by
            have het : E t = e := (Finset.mem_filter.1 ht).2
            rw [satKernel_zero_apply, het]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hE₀, nsmul_eq_mul]
          by_cases hu : rFun e ≤ u.1 <;> simp [hu]
        have hsum_A₀ : (∑ t ∈ A₀, satKernel S Sbar W E rFun hr_lt hpos (t, 1) u) =
            if u.1 < rFun e then (A₀.card : ℝ≥0∞) * ((rFun e : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
          have hterm : ∀ t ∈ A₀, satKernel S Sbar W E rFun hr_lt hpos (t, 1) u =
              if u.1 < rFun e then ((rFun e : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun t ht ↦ by
            have hmem := Finset.mem_filter.1 ht
            have het : E t = e := hmem.2.1
            have hst : satIndicator (W t) S Sbar = true := hmem.2.2
            rw [satKernel_one_pos_apply _ _ _ _ _ _ _ t hst, het]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          by_cases hu : u.1 < rFun e <;> simp [hu]
        rw [hsum_E₀, hsum_A₀]
        by_cases hu : u.1 < rFun e
        · have hge : ¬ (rFun e ≤ u.1) := not_le.2 hu
          rw [ite_eq_right hge, ite_eq_left hu, zero_add]
          have hr_pos : 0 < rFun e := lt_of_le_of_lt (Nat.zero_le _) hu
          have heq := ennreal_mul_inv_eq_of_mul_eq hr_pos.ne' (NeZero.ne k)
            (hmul_ae.trans (Nat.mul_comm _ _))
          rw [heq]; ring
        · have hge : rFun e ≤ u.1 := not_lt.1 hu
          rw [ite_eq_left hge, ite_eq_right hu, add_zero]
          have hsub_pos : 0 < k - rFun e := by omega
          have hmul_sub : l * k = (l + A₀.card) * (k - rFun e) := by
            have hsum_nat : (k - rFun e) * (l + A₀.card) + rFun e * (l + A₀.card) =
                k * (l + A₀.card) := by
              rw [← add_mul, Nat.sub_add_cancel hr_lt_e.le]
            nlinarith
          have heq := ennreal_mul_inv_eq_of_mul_eq hsub_pos.ne' (NeZero.ne k) hmul_sub
          rw [heq]; ring
    · have hsum_other : (∑ tf : Ω₀, p₀ tf * if (e, mV, mVb) = Y tf then
          satKernel S Sbar W E rFun hr_lt hpos tf u else 0) =
          ∑ tf : Ω₀, if Y tf = (e, mV, mVb) then
            (Fintype.card Ω₀ : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun tf _ ↦ ?_
        by_cases hy : Y tf = (e, mV, mVb)
        · rw [ite_eq_left hy.symm, ite_eq_left hy, hp0_const]
          rcases tf with ⟨t, f⟩
          rcases fin_two_cases_coupling f with rfl | rfl
          · exfalso; apply hm
            have hmV := congrArg (fun x ↦ x.2.1) hy
            have hmVb := congrArg (fun x ↦ x.2.2) hy
            exact ⟨hmV.symm.trans (hY_f0 t).1, hmVb.symm.trans (hY_f0 t).2⟩
          · have hnsat : satIndicator (W t) S Sbar ≠ true := fun hs ↦ hm <| by
              have hs' := (hY_f1_sat t).2 hs
              have hmV := congrArg (fun x ↦ x.2.1) hy
              have hmVb := congrArg (fun x ↦ x.2.2) hy
              exact ⟨hmV.symm.trans hs'.1, hmVb.symm.trans hs'.2⟩
            rw [satKernel_one_neg_apply _ _ _ _ _ _ _ t hnsat]
        · rw [ite_eq_right (fun h ↦ hy h.symm), ite_eq_right hy, mul_zero]
      rw [hsum_other, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
  have hU_law : q.map U = PMF.uniformFintype (Fin k) := by
    ext u
    have hprojU : q.map U = (q.map fun z ↦ (Y z.1, U z)).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hprojU, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans (∑ x : αE × (Fin lblLen → Option (Fin 2)) × (Fin lblLen → Option (Fin 2)),
        (p₀.map Y x) * (k : ℝ≥0∞)⁻¹)
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single u]
      · simp [hmarg_pair y u]
      · intro u' _ hu'; simp [hu'.symm]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    · rw [← Finset.sum_mul]
      have htsumY : (∑ y : αE × (Fin lblLen → Option (Fin 2)) × (Fin lblLen → Option (Fin 2)),
          p₀.map Y y) = 1 := by
        simpa [tsum_fintype] using (p₀.map Y).tsum_coe
      rw [htsumY, one_mul, PMF.uniformFintype_apply, Fintype.card_fin]
  have hMI_UY : mutualInfoBits q U (fun z ↦ Y z.1) = 0 := by
    rw [mutualInfoBits_eq_zero_iff]
    intro u y
    have hswap : q.map (fun z ↦ (U z, Y z.1)) (u, y) =
        q.map (fun z ↦ (Y z.1, U z)) (y, u) := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun z ↦ ?_
      by_cases h1 : (u, y) = (U z, Y z.1)
      · obtain ⟨hu, hy⟩ := Prod.mk.inj h1; simp [hu, hy]
      · have h2 : (y, u) ≠ (Y z.1, U z) := fun h ↦ h1
          (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        simp [h1, h2]
    have hY_marg : q.map (fun z ↦ Y z.1) y = p₀.map Y y := by
      have hqfst : q.map Prod.fst = p₀ := by
        dsimp only [q]; rw [PMF.map_bind]
        have hf : (fun tf : Ω₀ ↦ ((κ tf).map fun a ↦ (tf, a)).map Prod.fst) = PMF.pure := by
          ext tf; rw [PMF.map_comp]
          change ((κ tf).map (Function.const Aux tf)) _ = _
          rw [PMF.map_const]
        rw [hf, PMF.bind_pure]
      rw [show (fun z : Ω₀ × Aux ↦ Y z.1) = Y ∘ Prod.fst from rfl, ← PMF.map_comp, hqfst]
    rw [hswap, hmarg_pair y u, hU_law, PMF.uniformFintype_apply, Fintype.card_fin, hY_marg,
      mul_comm]
  have hCE_F : condEntropyBits q (fun z ↦ z.1.2)
      (fun z ↦ (maskRV V S z.1, maskRV Vb Sbar z.1, E z.1.1, U z)) = 0 := by
    let decMask : (Fin lblLen → Option (Fin 2)) × (Fin lblLen → Option (Fin 2)) ×
        αE × Fin k → Fin 2 := fun y ↦
      if y.1 = maskZero S ∧ y.2.1 = maskZero Sbar then
        if y.2.2.2.1 < rFun y.2.2.1 then 1 else 0
      else 1
    refine (condEntropyBits_eq_zero_iff_exists_fun q _ _).2 ⟨decMask, fun z hz ↦ ?_⟩
    rcases z with ⟨⟨t, f⟩, a⟩
    have hq_nz : q ((t, f), a) ≠ 0 := (q.mem_support_iff _).1 hz
    have hκ_nz : κ (t, f) a ≠ 0 := by
      intro h0
      have hval : q ((t, f), a) = p₀ (t, f) * κ (t, f) a := by
        dsimp only [q]; rw [PMF.bind_apply, tsum_eq_single (t, f)]
        · rw [PMF.map_apply, tsum_eq_single a]
          · simp
          · intro a' ha'
            have : ((t, f), a) ≠ ((t, f), a') := fun h ↦ ha' (congrArg Prod.snd h).symm
            simp [this]
        · intro tf' htf'
          have : ((κ tf').map fun a' ↦ (tf', a')) ((t, f), a) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun a' _ ↦ ?_
            have hne : ((t, f), a) ≠ (tf', a') := fun h ↦ htf' (congrArg Prod.fst h).symm
            simp [hne]
          simp [this]
      rw [hval, h0, mul_zero] at hq_nz
      exact hq_nz rfl
    have hsat_nz : satKernel S Sbar W E rFun hr_lt hpos (t, f) (proj a) ≠ 0 := by
      rw [← hproj (t, f)]
      exact ((PMF.map proj (κ (t, f))).mem_support_iff _).1
        ((PMF.mem_support_map_iff proj (κ (t, f)) (proj a)).2
          ⟨a, (κ (t, f)).mem_support_iff _ |>.2 hκ_nz, rfl⟩)
    rcases fin_two_cases_coupling f with rfl | rfl
    · have hm0 := hY_f0 t
      dsimp only [decMask, U]
      rw [ite_eq_left hm0]
      rw [satKernel_zero_apply] at hsat_nz
      have hge : rFun (E t) ≤ (proj a).1 := by
        by_contra hlt; rw [ite_eq_right hlt] at hsat_nz; exact hsat_nz rfl
      rw [ite_eq_right (not_lt.2 hge)]
    · by_cases hs : satIndicator (W t) S Sbar = true
      · have hm1 := (hY_f1_sat t).2 hs
        dsimp only [decMask, U]
        rw [ite_eq_left hm1]
        rw [satKernel_one_pos_apply _ _ _ _ _ _ _ t hs] at hsat_nz
        have hlt : (proj a).1 < rFun (E t) := by
          by_contra hge; rw [ite_eq_right hge] at hsat_nz; exact hsat_nz rfl
        rw [ite_eq_left hlt]
      · have hnm : ¬ (maskRV V S (t, 1) = maskZero S ∧
            maskRV Vb Sbar (t, 1) = maskZero Sbar) :=
          fun h ↦ hs ((hY_f1_sat t).1 h)
        dsimp only [decMask, U]
        rw [ite_eq_right hnm]
  exact ⟨hU_law, hMI_UY, hCE_F⟩

end KernelCoupling

end Papers.arxiv_2408_02550
